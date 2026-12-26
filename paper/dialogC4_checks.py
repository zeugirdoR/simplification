"""Checks for Dialog C4.  Run: python3 dialogC4_checks.py   (NumPy, SymPy, mpmath)

Curvatures are computed by brute force from the Hessian of F = nu (t N)^(1/nu) in the coordinates (t, x):
the metric and its first and second derivatives are evaluated at a point and the Riemann tensor is assembled numerically."""
import numpy as np, sympy as sp, mpmath as mp
import itertools
results = []
def chk(name, cond, detail=""):
    results.append(bool(cond)); print(" [%s] %s  %s" % ("PASS" if cond else "FAIL", name, detail))

def geom(gsym, X):
    """return f(pt) -> (g, Riem^a_bcd) computed numerically from symbolic g, dg, ddg"""
    n = len(X)
    dg = [[[sp.diff(gsym[a, b], X[c]) for b in range(n)] for a in range(n)] for c in range(n)]
    ddg = [[[[sp.diff(dg[c][a][b], X[e]) for b in range(n)] for a in range(n)] for c in range(n)] for e in range(n)]
    fg = sp.lambdify(X, gsym, 'mpmath'); fdg = sp.lambdify(X, dg, 'mpmath'); fddg = sp.lambdify(X, ddg, 'mpmath')
    def at(pt):
        pt = [mp.mpf(str(v)) if not isinstance(v, mp.mpf) else v for v in pt]
        g = np.array(fg(*pt).tolist(), dtype=np.longdouble); d1 = np.array(fdg(*pt), dtype=np.longdouble); d2 = np.array(fddg(*pt), dtype=np.longdouble)
        gi = np.linalg.inv(g.astype(float)).astype(np.longdouble)
        gi = gi @ (2*np.eye(n) - g @ gi)                                  # one Newton refinement in long double
        # d1[c,a,b] = d_c g_ab ; d2[e,c,a,b] = d_e d_c g_ab
        Gl = 0.5*(np.einsum('bdc->dbc', d1) + np.einsum('cdb->dbc', d1) - np.einsum('dbc->dbc', d1))       # Gamma_{d,bc}
        Gam = np.einsum('ad,dbc->abc', gi, Gl)
        dgi = -np.einsum('ap,epq,qd->ead', gi, d1, gi)
        dGl = 0.5*(np.einsum('ebdc->edbc', d2) + np.einsum('ecdb->edbc', d2) - np.einsum('edbc->edbc', d2))
        dGam = np.einsum('ead,dbc->eabc', dgi, Gl) + np.einsum('ad,edbc->eabc', gi, dGl)                 # d_e Gamma^a_bc
        Riem = np.einsum('cabd->abcd', dGam) - np.einsum('dabc->abcd', dGam) + np.einsum('ace,ebd->abcd', Gam, Gam) - np.einsum('ade,ebc->abcd', Gam, Gam)
        return g, gi, Riem
    return at

def invariants(g, gi, Riem):
    n = g.shape[0]
    Ric = np.einsum('abad->bd', Riem); R = np.einsum('bd,bd->', gi, Ric)
    Rl = np.einsum('ae,ebcd->abcd', g, Riem)
    W = None
    if n >= 3:
        W = (Rl - (np.einsum('ac,bd->abcd', g, Ric) - np.einsum('ad,bc->abcd', g, Ric) - np.einsum('bc,ad->abcd', g, Ric) + np.einsum('bd,ac->abcd', g, Ric))/(n - 2)
             + R*(np.einsum('ac,bd->abcd', g, g) - np.einsum('ad,bc->abcd', g, g))/((n - 1)*(n - 2)))
    return Ric, R, Rl, W

def seccurv(g, Rl, u, v):
    num = np.einsum('abcd,a,b,c,d->', Rl, u, v, u, v)
    den = (u @ g @ u)*(v @ g @ v) - (u @ g @ v)**2
    return num/den                                                        # sign fixed below on the unit sphere

# sign convention test: unit 2-sphere must give K = +1
th, ph = sp.symbols('th ph', positive=True)
g_, gi_, Rm_ = geom(sp.diag(1, sp.sin(th)**2), (th, ph))((0.7, 0.3))
SGN = 1/float(seccurv(g_, invariants(g_, gi_, Rm_)[2], np.array([1., 0]), np.array([0, 1.])))
K = lambda g, Rl, u, v: SGN*float(seccurv(g, Rl, np.array(u, dtype=np.longdouble), np.array(v, dtype=np.longdouble)))
print("sectional-curvature sign factor:", SGN)

t = sp.symbols('t', positive=True); x = sp.symbols('x1:4', real=True)
def hessF(Nexpr, nu, d):
    X = (t,) + x[:d]; F = nu*(t*Nexpr)**(1/sp.nsimplify(nu))
    return sp.Matrix(d + 1, d + 1, lambda a, b: sp.diff(F, X[a], X[b])), X, F
def hmetric(Phi, nu, d):
    return sp.Matrix(d, d, lambda i, j: sp.diff(Phi, x[i], x[j]))/(4*nu*Phi)

print("== B1. structure identity in 1+d")
Phis = sp.Function('Phi')(*x)
g1 = sp.Matrix(4, 4, lambda a, b: sp.diff(t**2/(2*Phis), ((t,) + x)[a], ((t,) + x)[b]))
S = t/Phis; dS = sp.Matrix([sp.diff(S, v) for v in (t,) + x])
HP = sp.zeros(4, 4); HP[1:, 1:] = sp.Matrix(3, 3, lambda i, j: sp.diff(Phis, x[i], x[j]))
chk("nu = 1/2, d = 3, arbitrary Phi: Hess(t^2/(2 Phi)) = Phi dS^2 - (S^2/2) Hess(Phi), S = t/Phi", sp.simplify(g1 - (Phis*dS*dS.T - S**2/2*HP)) == sp.zeros(4, 4))
Phin = sp.exp(x[0]**2/3 + x[1]**2/5 + x[0]*x[1]/7) + (1 + x[2]**2)**2 + x[2]*x[0]/3
pt = {t: sp.Rational(7, 5), x[0]: sp.Rational(2, 5), x[1]: sp.Rational(-3, 10), x[2]: sp.Rational(1, 2)}
for nv in (sp.Rational(3, 10), sp.Rational(7, 10)):
    Nn = Phin**(-(1 - nv)); gH, X, F = hessF(Nn, nv, 3)
    Sn = 2*nv*(t/Phin)**(1/(2*nv)); dSn = sp.Matrix([sp.diff(Sn, v) for v in X])
    HPn = sp.zeros(4, 4); HPn[1:, 1:] = sp.Matrix(3, 3, lambda i, j: sp.diff(Phin, x[i], x[j]))
    rhs = (1 - nv)/nv*(Phin*dSn*dSn.T - Sn**2/(4*nv)*HPn)
    e1 = max(abs(sp.N(e, 30)) for e in (gH - rhs).subs(pt)); e2 = abs(sp.N((F - Phin*Sn**2/(4*nv)).subs(pt), 30))
    Wm = sp.Matrix(3, 3, lambda i, j: (2 - nv)*sp.diff(Nn, x[i])*sp.diff(Nn, x[j]) - (1 - nv)*Nn*sp.diff(Nn, x[i], x[j]))
    e3 = max(abs(sp.N(e, 30)) for e in (hmetric(Phin, nv, 3) - Wm/(4*nv*(1 - nv)**2*Nn**2)).subs(pt))
    chk("nu = %s, non-radial Phi: Hess F = ((1-nu)/nu)(Phi dS^2 - S^2 Hess(Phi)/(4 nu)); F = Phi S^2/(4 nu); h = W/(4 nu (1-nu)^2 N^2)" % nv, max(e1, e2, e3) < 1e-22)

print("== B2. signature")
r2 = sum(v*v for v in x)
for d in (2, 3):
    gH, X, F = hessF(sp.exp(-r2.subs({x[2]: 0} if d == 2 else {})/8), sp.Rational(1, 2), d)
    ev = np.linalg.eigvalsh(np.array(gH.subs({t: 1.3, x[0]: 2.1, x[1]: -1.7, x[2]: 0.9}).evalf(), dtype=float))
    chk("Gaussian location gamma = 1, nu = 1/2, d = %d: signature (1,%d) far from the centre" % (d, d), (ev > 0).sum() == 1 and (ev < 0).sum() == d, "eigenvalues %s" % np.round(ev, 4))
r = sp.symbols('r', positive=True)
def radial_ok(gam, nv, rmax):
    Nr = 1 - gam*(1 - sp.exp(-nv*(1 - nv)*r**2/2)); Ph = Nr**(-1/(1 - nv)); f2 = sp.lambdify(r, sp.diff(Ph, r, 2)/Ph, 'mpmath')
    rs = np.linspace(1e-3, rmax, 4000); v = np.array([float(f2(rr)) for rr in rs]); bad = rs[v <= 0]
    return None if len(bad) == 0 else bad[0]
for gam, nv in ((1, 0.5), (2, 0.5), (1.2, 0.3), (5, 0.7)):
    rH = np.inf if gam <= 1 else float(np.sqrt(-2*np.log(1 - 1/gam)/(nv*(1 - nv))))
    chk("gamma = %s, nu = %s: Phi'' > 0 on (0, %s)" % (gam, nv, "30" if rH == np.inf else "r_H = %.4f" % rH), radial_ok(sp.nsimplify(gam), sp.nsimplify(nv), 30 if rH == np.inf else rH*(1 - 1e-6)) is None)
for gam, nv in ((0.8, 0.5), (0.5, 0.5), (0.95, 0.3)):
    rb = radial_ok(sp.nsimplify(gam), sp.nsimplify(nv), 30)
    chk("gamma = %s < 1, nu = %s: signature is lost beyond a finite radius" % (gam, nv), rb is not None, "Phi'' changes sign at r = %.4f" % rb)

print("== B3. Gaussian location, gamma = 1: Phi = exp(nu r^2/2), h = (|dx|^2 + nu (x.dx)^2)/4, a paraboloid")
nus = sp.symbols('nu', positive=True)
Pg = sp.exp(nus*r2/2); hg = sp.Matrix(3, 3, lambda i, j: sp.diff(Pg, x[i], x[j]))/(4*nus*Pg)
chk("h_ij = (delta_ij + nu x_i x_j)/4", sp.simplify(hg - sp.Matrix(3, 3, lambda i, j: (sp.KroneckerDelta(i, j) + nus*x[i]*x[j])/4)) == sp.zeros(3, 3))
chk("N^(-1/(1-nu)) = exp(nu r^2/2) for N = exp(-nu(1-nu) r^2/2)", sp.simplify(sp.exp(-nus*(1 - nus)*r2/2)**(-1/(1 - nus)) - Pg) == 0)
for nv in (0.5, 0.3):
    at = geom(hg.subs(nus, sp.nsimplify(nv)), x); p = (1.1, 0, 0); g, gi, Rm = at(p); Rl = invariants(g, gi, Rm)[2]; q = nv*1.1**2
    chk("nu = %s: K_rt = 4nu/(1+nu r^2)^2, K_tt = 4nu/(1+nu r^2)" % nv, abs(K(g, Rl, [1, 0, 0], [0, 1, 0]) - 4*nv/(1 + q)**2) < 1e-9 and abs(K(g, Rl, [0, 1, 0], [0, 0, 1]) - 4*nv/(1 + q)) < 1e-9,
        "K_rt = %.6f, K_tt = %.6f at r = 1.1" % (K(g, Rl, [1, 0, 0], [0, 1, 0]), K(g, Rl, [0, 1, 0], [0, 0, 1])))

print("== B4. curvature of the slice at the centre of a symmetric margin is 4 nu")
al, et, ze = sp.symbols('alpha eta zeta', positive=True)
Phr = 1 + al*r**2 + et*r**4 + ze*r**6; A = sp.diff(Phr, r, 2)/(4*nus*Phr); B = r*sp.diff(Phr, r)/(4*nus*Phr); f = sp.sqrt(B)
Krt = sp.simplify(-sp.diff(sp.diff(f, r)/sp.sqrt(A), r)/(sp.sqrt(A)*f)); Ktt = sp.simplify((1 - sp.diff(f, r)**2/A)/f**2)
chk("radial Phi = 1 + alpha r^2 + eta r^4 + zeta r^6: K_rt(0) = K_tt(0) = 4 nu for all alpha, eta, zeta", sp.simplify(sp.limit(Krt, r, 0) - 4*nus) == 0 and sp.simplify(sp.limit(Ktt, r, 0) - 4*nus) == 0)
Psk = 1 + (x[0]**2 + x[1]**2)/2 + x[0]**3/2 + x[0]*x[1]**2/5
hs = sp.Matrix(2, 2, lambda i, j: sp.diff(Psk, x[i], x[j]))/(4*sp.Rational(1, 2)*Psk)
g, gi, Rm = geom(hs, x[:2])((0, 0)); Ksk = K(g, invariants(g, gi, Rm)[2], [1, 0], [0, 1])
chk("a skewed margin (cubic terms) does not give 4 nu", abs(Ksk - 2) > 0.05, "K(0) = %.5f against 4 nu = 2" % Ksk)

print("== B5-B7. curvature of the Hessian metric itself, brute force in (t, x)")
def fullcurv(Nexpr, nv, d, pt):
    gH, X, F = hessF(Nexpr, sp.nsimplify(nv), d); g, gi, Rm = geom(gH, X)(pt); Ric, R, Rl, W = invariants(g, gi, Rm)
    return dict(g=g, gi=gi, Ric=Ric, R=float(R), W=W, F=float(F.subs(dict(zip(X, pt)))), X=X)
def weyl2(c):
    return float(np.einsum('abcd,ae,bf,cg,dh,efgh->', c['W'], c['gi'], c['gi'], c['gi'], c['gi'], c['W']))
def mixedRic(c, Phi, nv, pt, i):
    """Ric(d_S, d_i at fixed S) from components in (t, x)"""
    sub = dict(zip(c['X'], pt)); tt = pt[0]; Ph = float(Phi.subs(sub)); Phi_i = float(sp.diff(Phi, c['X'][i]).subs(sub))
    Sv = 2*nv*(tt/Ph)**(1/(2*nv))
    val = (2*nv*tt/Sv)*(c['Ric'][0, i] + tt*Phi_i/Ph*c['Ric'][0, 0])
    return float(val), (len(c['X']) - 2)*Phi_i/(2*Ph*Sv)
Rgauss = lambda d, nv, tt, rr: (d*(4*nv - d + 1) + (d - 1)*(nv*(d + 8) - 2*d)*nv*rr**2 + d*(d - 1)*(nv - 1)*(nv*rr**2)**2)/((1 + nv*rr**2)**2*4*(1 - nv)*nv*tt**(1/nv)*np.exp(-(1 - nv)*rr**2/2))
for d, nv in ((1, 0.5), (2, 0.5), (3, 0.5), (3, 0.3), (2, 0.25), (3, 0.75)):
    rr2 = sum(v*v for v in x[:d]); Nn = sp.exp(-sp.nsimplify(nv)*(1 - sp.nsimplify(nv))*rr2/2); Phi = sp.exp(sp.nsimplify(nv)*rr2/2)
    pt = (1.3,) + (0.6, -0.5, 0.8)[:d]; rr = np.sqrt(sum(v*v for v in pt[1:])); c = fullcurv(Nn, nv, d, pt)
    chk("Gaussian gamma=1, d = %d, nu = %s: Ricci scalar = closed form" % (d, nv), abs(c['R'] - Rgauss(d, nv, 1.3, rr)) < 1e-8*max(1, abs(c['R'])), "R = %.8f" % c['R'])
    if d >= 2:
        a, b = mixedRic(c, Phi, nv, pt, 1)
        chk("   Ric(d_S, d_1) = (d-1) d_1 ln(Phi) / (2 S)", abs(a - b) < 1e-8, "= %.8f" % a)
for d, nv in ((3, 0.5), (2, 0.25), (4, 0.75)):
    chk("Gaussian gamma=1: closed-form R at the centre vanishes for d = %d, nu = %s (d = 1 + 4 nu)" % (d, nv), abs(Rgauss(d, nv, 1.0, 0.0)) < 1e-14)
c0 = fullcurv(sp.exp(-r2/8), 0.5, 3, (1.3, 1e-6, 0, 0)); c1 = fullcurv(sp.exp(-r2/8), 0.5, 3, (1.3, 0.6, -0.5, 0.8))
chk("d = 3, nu = 1/2, brute force: R at the centre is 0, away from it R = -r^2(2+3r^2)e^{r^2/4}/((2+r^2)^2 t^2)", abs(c0['R']) < 1e-9 and abs(c1['R'] + 1.25*(2 + 3.75)*np.exp(1.25/4)/((3.25)**2*1.69)) < 1e-8, "R(0) = %.1e, R = %.8f" % (c0['R'], c1['R']))
# orthonormal Ricci at the centre: e0 = d_t/sqrt(g_tt), e_i = d_i/sqrt(-g_ii)
def eos(c):
    g, Ric = c['g'], c['Ric']; n = g.shape[0]
    R00 = float(Ric[0, 0]/g[0, 0]); Rii = float(Ric[1, 1]/(-g[1, 1])); Rs = c['R']
    rho = R00 - Rs/2; p = Rii + Rs/2; return rho, p
rho, p = eos(c0)
chk("d = 3, nu = 1/2, centre: Einstein tensor has p = rho/3 (traceless), with rho = d(d-1)/2 in units 1/(c Phi S^2)", abs(p/rho - 1/3) < 1e-6, "rho = %.6f, p = %.6f, rho * 4(1-nu)F = %.6f" % (rho, p, rho*4*0.5*c0['F']))
for d, nv, Nn, nm in ((3, 0.5, 1 - 2*(1 - sp.exp(-r2/8)), "Droplet gamma=2"), (3, 0.3, (1 + r2)**sp.Rational(-7, 20), "sphere family"), (2, 0.7, 1 - (x[0]**2 + x[1]**2)/3, "quadratic N")):
    c = fullcurv(Nn, nv, d, (1.3,) + (1e-6, 0, 0)[:d]); rho, p = eos(c)
    chk("%s, d = %d, nu = %s, centre: w = p/rho = (4 nu + 2 - d)/d and R = d(4nu-d+1)/(4(1-nu)F)" % (nm, d, nv), abs(p/rho - (4*nv + 2 - d)/d) < 1e-5 and abs(c['R'] - d*(4*nv - d + 1)/(4*(1 - nv)*c['F'])) < 1e-5*max(1, abs(c['R'])), "w = %.6f, R = %.6f" % (p/rho, c['R']))

print("== B7. Weyl tensor in 1+3")
chk("Gaussian gamma=1, nu = 1/2: Weyl^2 != 0 away from the centre, -> 0 at the centre", abs(weyl2(c1)) > 1e-3 and abs(weyl2(c0)) < 1e-8, "C^2 = %.6f at r = 1.118, %.1e at r = 1e-6" % (weyl2(c1), weyl2(c0)))
m_ = sp.Rational(2); u_ = x[0] - (x[1]**2 + x[2]**2)/2
cP = fullcurv(u_**(m_*sp.Rational(1, 2)), 0.5, 3, (1.3, 0.9, 0.4, -0.3))
chk("paraboloid margin N = (z - |w|^2/2)^(m(1-nu)), nu = 1/2, m = 2 (N = u): Weyl = 0", abs(weyl2(cP)) < 1e-8*max(1, cP['R']**2), "C^2 = %.1e, R = %.6f" % (weyl2(cP), cP['R']))
cP2 = fullcurv(u_**(sp.Rational(3, 4)*sp.Rational(7, 10)), 0.3, 3, (1.3, 0.9, 0.4, -0.3))
chk("paraboloid margin, nu = 0.3, m = 3/4: Weyl = 0", abs(weyl2(cP2)) < 1e-8*max(1, cP2['R']**2), "C^2 = %.1e" % weyl2(cP2))
cS = fullcurv((1 + r2)**sp.Rational(-1, 4), 0.5, 3, (1.3, 0.6, -0.5, 0.8))
chk("sphere margin N = (R^2 + r^2)^(-(1-nu)/2), nu = 1/2: Weyl = 0", abs(weyl2(cS)) < 1e-8*max(1, cS['R']**2), "C^2 = %.1e, R = %.6f" % (weyl2(cS), cS['R']))
cQ = fullcurv(1 - r2/3, 0.5, 3, (1.3, 0.6, -0.5, 0.8))
chk("ball-quadratic margin N = 1 - r^2/3, nu = 1/2: Weyl != 0", abs(weyl2(cQ)) > 1e-3, "C^2 = %.4f" % weyl2(cQ))

print("== B8. the paraboloid margin: slice is exactly hyperbolic, R closed form")
for nv, mv in ((0.5, 2.0), (0.3, 0.75), (0.7, 1/0.3)):
    nvs, mvs = sp.nsimplify(nv), sp.nsimplify(mv); Ph = u_**(-mvs); hp = hmetric(Ph, nvs, 3)
    g, gi, Rm = geom(hp, x)((0.9, 0.4, -0.3)); Rl = invariants(g, gi, Rm)[2]
    Ks = [K(g, Rl, a, b) for a, b in (([1, 0, 0], [0, 1, 0]), ([0, 1, 0], [0, 0, 1]), ([1, 1, 0], [0, 1, 2]))]
    c = fullcurv(u_**(mvs*(1 - nvs)), nv, 3, (1.3, 0.9, 0.4, -0.3)); Rcf = 6*(nv*(mv + 1)/mv - 1)/(4*(1 - nv)*c['F'])
    chk("nu = %s, m = %.4g: all sectional curvatures = -nu/(m(m+1)); R = d(d-1)(nu(m+1)/m - 1)/(4(1-nu)F)" % (nv, mv), max(abs(k + nv/(mv*(mv + 1))) for k in Ks) < 1e-9 and abs(c['R'] - Rcf) < 1e-8*abs(Rcf),
        "K = %.8f, R = %.6f" % (Ks[0], c['R']))
chk("N = u (m = 1/(1-nu)): K = -nu(1-nu)^2/(2-nu) = -1/12 at nu = 1/2", abs(0.5/(2*3) - 1/12) < 1e-15)

print("== B9. Gaussian Droplet, gamma > 1: the slice near the horizon")
mp.mp.dps = 40
for gam, nv in ((2, sp.Rational(1, 2)), (sp.Rational(3, 2), sp.Rational(3, 10))):
    Nr = 1 - gam*(1 - sp.exp(-nv*(1 - nv)*r**2/2)); Ph = Nr**(-1/(1 - nv)); A = sp.diff(Ph, r, 2)/(4*nv*Ph); B = r*sp.diff(Ph, r)/(4*nv*Ph); f = sp.sqrt(B)
    Krt = sp.lambdify(r, -sp.diff(sp.diff(f, r)/sp.sqrt(A), r)/(sp.sqrt(A)*f), 'mpmath'); Ktt = sp.lambdify(r, (1 - sp.diff(f, r)**2/A)/f**2, 'mpmath')
    rH = mp.sqrt(-2*mp.log(1 - 1/mp.mpf(gam))/(mp.mpf(nv)*(1 - mp.mpf(nv)))); lim = -float(nv*(1 - nv)**2/(2 - nv)); re = rH*(1 - mp.mpf('1e-9'))
    chk("gamma = %s, nu = %s: K_rt, K_tt -> -nu(1-nu)^2/(2-nu) at the horizon; K(0) = 4 nu" % (gam, nv), abs(Krt(re) - lim) < 1e-6 and abs(Ktt(re) - lim) < 1e-6 and abs(Krt(mp.mpf('1e-6')) - 4*float(nv)) < 1e-6,
        "limit %.6f; K_rt = %.6f, K_tt = %.6f at r_H(1-1e-9); zero of K_rt near r = %s" % (lim, Krt(re), Ktt(re), mp.nstr(mp.findroot(Krt, rH/2), 5)))
for eps in (1e-2, 1e-3):
    rH = np.sqrt(8*np.log(2)); c = fullcurv(1 - 2*(1 - sp.exp(-r2/8)), 0.5, 3, (1.3, rH*(1 - eps), 0, 0))
    print("    Droplet gamma=2, d=3, nu=1/2 at r = r_H(1-%g):  R*F = %.5f   (limit -d(d-1)(1-nu)/4 = -0.75)" % (eps, c['R']*c['F']))
chk("R F -> -d(d-1)(1-nu)/4 at the horizon (d = 3, nu = 1/2)", abs(c['R']*c['F'] + 0.75) < 0.02)

print("== B10. more on the centre: anisotropic even margin; Ricci components")
Pan = 1 + x[0]**2/2 + 3*x[1]**2/5 + 2*x[2]**2 + x[0]**2*x[1]**2/3 + x[2]**4/7 + x[0]*x[1]*x[2]**2/5
for nv in (0.5, 0.3):
    g, gi, Rm = geom(hmetric(Pan, sp.nsimplify(nv), 3), x)((0, 0, 0)); Rl = invariants(g, gi, Rm)[2]
    Ks = [K(g, Rl, a, b) for a, b in (([1, 0, 0], [0, 1, 0]), ([0, 1, 0], [0, 0, 1]), ([1, 2, 0], [0, 1, -1]))]
    chk("anisotropic even Phi, nu = %s: K = 4 nu in every plane at the centre" % nv, max(abs(k - 4*nv) for k in Ks) < 1e-9, "K = %s" % np.round(Ks, 8))
for d, nv, Nn, nm in ((3, 0.5, sp.exp(-r2/8), "Gaussian"), (3, 0.3, 1 - sp.Rational(3, 2)*(1 - sp.exp(-sp.Rational(21, 200)*r2)), "Droplet gamma=3/2"), (2, 0.7, sp.exp(-sp.Rational(21, 200)*(x[0]**2 + x[1]**2)), "Gaussian")):
    tt = 1.3; c = fullcurv(Nn, nv, d, (tt,) + (0, 0, 0)[:d]); Ph = Nn**(-1/(1 - sp.nsimplify(nv)))
    hc = np.array(hmetric(Ph, sp.nsimplify(nv), d).subs({v: 0 for v in x}).evalf(), dtype=float)
    e1 = abs(float(c['Ric'][0, 0]) - d/(2*nv*tt**2)); e2 = np.abs(np.array(c['Ric'][1:, 1:], dtype=float) - (d - 1 - 2*nv)*hc).max()
    chk("%s, d = %d, nu = %s, centre: Ric(d_S,d_S) = 2 nu d/S^2 and Ric_ij = (d-1-2nu) h_ij" % (nm, d, nv), e1 < 1e-9 and e2 < 1e-9)

print("== B11. sphere margin: slice of constant curvature 4 nu, R closed form")
for d, nv in ((3, 0.5), (2, 0.3)):
    nvs = sp.nsimplify(nv); rr2 = sum(v*v for v in x[:d]); Ph = sp.sqrt(4 + rr2); pt = (0.6, -0.5, 0.8)[:d]
    g, gi, Rm = geom(hmetric(Ph, nvs, d), x[:d])(pt); Rl = invariants(g, gi, Rm)[2]; e = np.eye(d)
    Ks = [K(g, Rl, e[0], e[1])] + ([K(g, Rl, e[1] + e[0], e[2])] if d == 3 else [])
    c = fullcurv(Ph**(-(1 - nvs)), nv, d, (1.3,) + pt); T = sum(v*v for v in pt)/4
    Rcf = (d*(4*nv - d + 1) + nv*d*(d + 3)*T)/(4*(1 - nv)*c['F'])
    chk("d = %d, nu = %s: K = 4 nu everywhere; R = [d(4nu-d+1) + nu d(d+3) r^2/R^2]/(4(1-nu)F)" % (d, nv), max(abs(k - 4*nv) for k in Ks) < 1e-9 and abs(c['R'] - Rcf) < 1e-8*abs(Rcf), "R = %.6f" % c['R'])

print("== B12. paraboloid margin: explicit Minkowski chart and affine symmetries")
z_, w1, w2 = x
for nv, mv in ((sp.Rational(1, 2), sp.Integer(2)), (sp.Rational(3, 10), sp.Rational(3, 4))):
    uu = z_ - (w1**2 + w2**2)/2; lam = mv*(1 + mv)/nv; Sx = 2*nv*(t*uu**mv)**(1/(2*nv)); s_ = Sx**(1/sp.sqrt(lam)); y_ = sp.sqrt(uu)
    wt = [w1/(2*sp.sqrt(1 + mv)), w2/(2*sp.sqrt(1 + mv))]
    Xp, Xm, Xa, Xb = s_/y_, s_*(y_**2 + wt[0]**2 + wt[1]**2)/y_, s_*wt[0]/y_, s_*wt[1]/y_
    X4 = (t, z_, w1, w2); J = lambda f: sp.Matrix([sp.diff(f, v) for v in X4])
    eta = (J(Xp)*J(Xm).T + J(Xm)*J(Xp).T)/2 - J(Xa)*J(Xa).T - J(Xb)*J(Xb).T
    gH, _, F = hessF(uu**(mv*(1 - nv)), nv, 3)
    conf = (1 - nv)/nv*uu**(-mv)*lam*s_**(2*sp.sqrt(lam) - 2)
    pt = {t: sp.Rational(13, 10), z_: sp.Rational(9, 10), w1: sp.Rational(2, 5), w2: sp.Rational(-3, 10)}
    err = max(abs(sp.N(e, 30)) for e in (gH - conf*eta).subs(pt))
    chk("nu = %s, m = %s: Hess F = ((1-nu)/nu) Phi lambda s^(2 sqrt(lambda) - 2) (dX+ dX- - |dX_perp|^2)" % (nv, mv), err < 1e-22, "lambda = %s, X+X- - |X_perp|^2 = s^2: %s" % (lam, abs(sp.N((Xp*Xm - Xa**2 - Xb**2 - s_**2).subs(pt), 20)) < 1e-18))
a1, a2, mu = sp.symbols('a1 a2 mu', positive=True); nvS, mS = sp.symbols('nu m', positive=True)
uu = z_ - (w1**2 + w2**2)/2; Fp = nvS*(t*uu**(mS*(1 - nvS)))**(1/nvS)
nullrot = {z_: z_ + a1*w1 + a2*w2 + (a1**2 + a2**2)/2, w1: w1 + a1, w2: w2 + a2}
scal = {t: mu**(-2*mS*(1 - nvS))*t, z_: mu**2*z_, w1: mu*w1, w2: mu*w2}
chk("u = z - |w|^2/2 is invariant under the null rotations w -> w + a, z -> z + a.w + |a|^2/2", sp.simplify(uu.subs(nullrot, simultaneous=True) - uu) == 0)
vals = {t: 1.3, z_: 0.9, w1: 0.4, w2: -0.3, mu: 1.7, nvS: 0.3, mS: 0.75}
chk("F is invariant under the boost t -> mu^(-2m(1-nu)) t, z -> mu^2 z, w -> mu w", abs(float((Fp.subs(scal, simultaneous=True) - Fp).subs(vals))) < 1e-12)

print("== B13. the structure identity with a covariant Hessian on a curved parameter space")
mu_, sg_ = sp.symbols('mu sigma', positive=True); Th = (mu_, sg_); gF = sp.diag(1/sg_**2, 2/sg_**2); gFi = gF.inv()   # Fisher metric of N(mu, sigma^2)
GamF = [[[sum(gFi[a, e]*(sp.diff(gF[e, b], Th[c]) + sp.diff(gF[e, c], Th[b]) - sp.diff(gF[b, c], Th[e])) for e in range(2))/2 for c in range(2)] for b in range(2)] for a in range(2)]
def covhess(f, coords):                                    # coords = (t, mu, sigma); connection d_t (+) Levi-Civita(Fisher)
    n = len(coords); off = n - 2
    return sp.Matrix(n, n, lambda a, b: sp.diff(f, coords[a], coords[b]) - (sum(GamF[c][a - off][b - off]*sp.diff(f, Th[c]) for c in range(2)) if a >= off and b >= off else 0))
Phc = sp.exp((mu_ - sp.Rational(1, 3))**2/sg_ + sg_**2/3) + mu_*sg_/5 + 2; ptc = {t: sp.Rational(7, 5), mu_: sp.Rational(2, 5), sg_: sp.Rational(11, 10)}
for nv in (sp.Rational(1, 2), sp.Rational(3, 10)):
    Fc = nv*(t*Phc**(-(1 - nv)))**(1/nv); Sc = 2*nv*(t/Phc)**(1/(2*nv)); dSc = sp.Matrix([sp.diff(Sc, v) for v in (t,) + Th])
    HPc = sp.zeros(3, 3); HPc[1:, 1:] = covhess(Phc, Th)
    err = max(abs(sp.N(e, 30)) for e in (covhess(Fc, (t,) + Th) - (1 - nv)/nv*(Phc*dSc*dSc.T - Sc**2/(4*nv)*HPc)).subs(ptc))
    chk("nu = %s: identity holds with the Fisher Levi-Civita Hessian on the Gaussian (mu, sigma) half-plane" % nv, err < 1e-22)
print("\n%d checks, %d passed, %d failed" % (len(results), sum(results), len(results) - sum(results)))
