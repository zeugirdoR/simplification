"""Numeric checks for Dialog C5.  Run: python3 dialogC5_checks.py   (NumPy, SymPy, mpmath)

Curvatures are computed by brute force: the metric and its first and second derivatives are evaluated at a point and the
Riemann tensor is assembled numerically (as in dialogC4_checks.py), or, for surfaces at a single point, the Brioschi formula
is fed with numerical derivatives of the metric.  The symbolic derivations and their Simmy simplifications are in
dialogC5_simmy.py; the algebra is certified in DialogC5.lean."""
import numpy as np, sympy as sp, mpmath as mp
results = []
def chk(name, cond, detail=""):
    results.append(bool(cond)); print(" [%s] %s  %s" % ("PASS" if cond else "FAIL", name, detail))

# ----------------------------------------------------------------------------------------------------- geometry helpers
def geom(gsym, X):
    """return f(pt) -> (g, g^-1, Riem^a_bcd) computed numerically from symbolic g, dg, ddg"""
    n = len(X)
    dg = [[[sp.diff(gsym[a, b], X[c]) for b in range(n)] for a in range(n)] for c in range(n)]
    ddg = [[[[sp.diff(dg[c][a][b], X[e]) for b in range(n)] for a in range(n)] for c in range(n)] for e in range(n)]
    fg = sp.lambdify(X, gsym, 'mpmath'); fdg = sp.lambdify(X, dg, 'mpmath'); fddg = sp.lambdify(X, ddg, 'mpmath')
    def at(pt):
        pt = [mp.mpf(str(v)) if not isinstance(v, mp.mpf) else v for v in pt]
        g = np.array(fg(*pt).tolist(), dtype=np.longdouble); d1 = np.array(fdg(*pt), dtype=np.longdouble); d2 = np.array(fddg(*pt), dtype=np.longdouble)
        gi = np.linalg.inv(g.astype(float)).astype(np.longdouble)
        gi = gi @ (2*np.eye(n) - g @ gi)                                  # one Newton refinement in long double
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
    return np.einsum('abcd,a,b,c,d->', Rl, u, v, u, v)/((u @ g @ u)*(v @ g @ v) - (u @ g @ v)**2)

th, ph = sp.symbols('theta phi', positive=True)
g_, gi_, Rm_ = geom(sp.diag(1, sp.sin(th)**2), (th, ph))((0.7, 0.3))
SGN = 1/float(seccurv(g_, invariants(g_, gi_, Rm_)[2], np.array([1., 0]), np.array([0, 1.])))       # unit sphere must give +1
K = lambda g, Rl, u, v: SGN*float(seccurv(g, Rl, np.array(u, dtype=np.longdouble), np.array(v, dtype=np.longdouble)))

def brioschi(E, F, G, Ex, Ey, Fx, Fy, Gx, Gy, Eyy, Fxy, Gxx):
    M1 = mp.matrix([[-Eyy/2 + Fxy - Gxx/2, Ex/2, Fx - Ey/2], [Fy - Gx/2, E, F], [Gy/2, F, G]])
    M2 = mp.matrix([[0, Ey/2, Gx/2], [Ey/2, E, F], [Gx/2, F, G]])
    return (mp.det(M1) - mp.det(M2))/(E*G - F**2)**2

def K_point(hsym, X, pt):
    """Gaussian curvature of a surface metric at a point: Brioschi formula with numerical derivatives (mpmath, 40 digits)"""
    f = [sp.lambdify(X, hsym[i, j], 'mpmath') for (i, j) in ((0, 0), (0, 1), (1, 1))]
    d = lambda k, o: mp.diff(f[k], tuple(pt), o)
    return brioschi(f[0](*pt), f[1](*pt), f[2](*pt), d(0, (1, 0)), d(0, (0, 1)), d(1, (1, 0)), d(1, (0, 1)), d(2, (1, 0)), d(2, (0, 1)),
                    d(0, (0, 2)), d(1, (1, 1)), d(2, (2, 0)))

# ----------------------------------------------------------------------------------------------------- models
t = sp.symbols('t', positive=True); sg = sp.symbols('sigma', positive=True); mm = sp.symbols('mu1:5', real=True); nu = sp.symbols('nu', positive=True)

def model(n=None, Th=None, gF=None, H=None):
    """n: Gaussian location-scale N(mu, sigma^2 I_n), anchor (0, 1).  Otherwise a model given by (Th, gF, H)."""
    if Th is None:
        mus = mm[:n]; Th = mus + (sg,); gF = sp.diag(*([1/sg**2]*n + [2*n/sg**2]))
        den = (1 - nu) + nu*sg**2; H = (sg**nu/sp.sqrt(den))**n*sp.exp(-nu*(1 - nu)*sum(v*v for v in mus)/(2*den))
    d = len(Th)
    gFi = gF.inv() if (d > 2 or gF.is_diagonal()) else sp.Matrix([[gF[1, 1], -gF[0, 1]], [-gF[0, 1], gF[0, 0]]])/(gF[0, 0]*gF[1, 1] - gF[0, 1]**2)
    Gam = [[[sum(gFi[a, e]*(sp.diff(gF[e, b], Th[c]) + sp.diff(gF[e, c], Th[b]) - sp.diff(gF[b, c], Th[e])) for e in range(d))/2 for c in range(d)] for b in range(d)] for a in range(d)]
    chess = lambda f: sp.Matrix(d, d, lambda a, b: sp.diff(f, Th[a], Th[b]) - sum(Gam[c][a][b]*sp.diff(f, Th[c]) for c in range(d)))
    return dict(n=n, d=d, Th=Th, gF=gF, H=H, chess=chess, Gam=Gam)

def hslice(M, nv, gv):
    N = 1 - gv*(1 - M['H'].subs(nu, nv)); Phi = N**(-1/(1 - nv)); return M['chess'](Phi)/(4*nv*Phi), Phi, N

def gfull(M, nv, gv):
    """covariant Hessian of F = nu (t N)^(1/nu) on (t, Theta): the 1+d metric"""
    d = M['d']; Th = M['Th']; N = 1 - gv*(1 - M['H'].subs(nu, nv)); F = nv*(t*N)**(1/nv); X = (t,) + Th
    G = sp.Matrix(d + 1, d + 1, lambda a, b: sp.diff(F, X[a], X[b]) - (sum(M['Gam'][c][a - 1][b - 1]*sp.diff(F, Th[c]) for c in range(d)) if a >= 1 and b >= 1 else 0))
    return G, X, F

R_ = sp.Rational
Kpred = lambda n, nv, gv: 4*nv - (8 + (1 - 2*nv)**2)/(2*n*gv)
mp.mp.dps = 40

# ===================================================================================================== N1
print("== N1. the model: affinity and Fisher curvature")
M1, M2, M3 = model(1), model(2), model(3)
Hn = sp.lambdify((mm[0], sg, nu), M1['H'], 'mpmath')
f7, f16, f3, f4 = mp.mpf('0.7'), mp.mpf('1.6'), mp.mpf('0.3'), mp.mpf('0.4')
aff = lambda m_, s_: mp.quad(lambda u: mp.npdf(u, m_, s_)**(1 - f3)*mp.npdf(u, 0, 1)**f3, [-mp.inf, -5, 0, 5, mp.inf])
quad = aff(f7, f16)
chk("H = int p_theta^(1-nu) p_0^nu closed form against quadrature (n = 1, mu = 0.7, sigma = 1.6, nu = 0.3)", abs(Hn(f7, f16, f3) - quad) < 1e-20, "H = %.12f" % float(quad))
H2n = sp.lambdify((mm[0], mm[1], sg, nu), M2['H'], 'mpmath')
chk("n = 2: closed form = product of two one-dimensional quadratures", abs(H2n(f7, -f4, f16, f3) - quad*aff(-f4, f16)) < 1e-20)
for M in (M1, M2, M3):
    g, gi, Rm = geom(M['gF'], M['Th'])([0.3]*M['n'] + [1.7]); Rl = invariants(g, gi, Rm)[2]; e = np.eye(M['d'])
    Ks = [K(g, Rl, e[0], e[M['d'] - 1])] + ([K(g, Rl, e[0], e[1]), K(g, Rl, e[0] + e[1], e[1] - 2*e[M['d'] - 1])] if M['n'] > 1 else [])
    chk("n = %d: Fisher metric (|dmu|^2 + 2n dsigma^2)/sigma^2 has curvature -1/(2n) in every plane tested" % M['n'], all(abs(k + 1/(2*M['n'])) < 1e-12 for k in Ks), "K_F = %.6f" % Ks[0])

# ===================================================================================================== N2
print("== N2. the centre of the Gaussian location-scale family")
for M, cases in ((M1, ((R_(1, 2), 1), (R_(1, 2), 2), (R_(3, 10), 1), (R_(7, 10), R_(3, 2)))), (M2, ((R_(1, 2), 1), (R_(1, 2), 2), (R_(3, 10), 1), (R_(3, 4), 1))), (M3, ((R_(1, 2), 1), (R_(3, 10), 2)))):
    n, d = M['n'], M['d']; c0 = dict(zip(M['Th'], [0]*n + [1])); e = np.eye(d)
    for nv, gv in cases:
        h, Phi, N = hslice(M, nv, gv)
        hc = np.array(h.subs(c0).evalf(30), dtype=float); gc = np.array(M['gF'].subs(c0).evalf(30), dtype=float)
        g, gi, Rm = geom(h, M['Th'])([0]*n + [1]); Rl = invariants(g, gi, Rm)[2]
        planes = [(e[0], e[d - 1])] + ([(e[0], e[1]), (e[0] + e[d - 1], e[1] - 2*e[d - 1])] if n > 1 else [])
        Ks = [K(g, Rl, u, v) for u, v in planes]; pred = float(Kpred(n, nv, gv))
        chk("n = %d, nu = %s, gamma = %s: h(centre) = gamma g_F/4 and K_h = 4nu - (8+(1-2nu)^2)/(2 n gamma) in %d plane(s)" % (n, nv, gv, len(Ks)),
            np.allclose(hc, float(gv)*gc/4, atol=1e-12) and all(abs(k - pred) < 1e-9 for k in Ks), "K_h = %.6f" % Ks[0])

# ===================================================================================================== N3
print("== N3. the general centre formula K_h = 4nu + (8 K_F + (1-2nu)^2 Q/4)/gamma on other models")
def frameQ(gFc, Tc):
    L = np.linalg.cholesky(np.array(gFc, dtype=float)); E = np.linalg.inv(L).T
    To = np.einsum('abc,ai,bj,ck->ijk', np.array(Tc, dtype=float), E, E, E)
    return sum(To[0, 1, m]**2 - To[0, 0, m]*To[1, 1, m] for m in range(2))
def finite_model(yvec, Th, c0):
    """outcomes with probabilities p_i = y_i^2, y on the unit sphere; anchor at c0"""
    pvec = [v**2 for v in yvec]
    gF = sp.Matrix(2, 2, lambda a, b: sum(4*sp.diff(v, Th[a])*sp.diff(v, Th[b]) for v in yvec))
    T = [[[sum(sp.diff(p, Th[a])*sp.diff(p, Th[b])*sp.diff(p, Th[c])/p**2 for p in pvec) for c in range(2)] for b in range(2)] for a in range(2)]
    H = sum(sp.exp(2*(1 - nu)*sp.log(v))*sp.exp(2*nu*sp.log(v.subs(dict(zip(Th, c0))))) for v in yvec)
    return model(None, Th=Th, gF=gF, H=H), T
def test_model(name, M, T, c0, cases, tol=1e-12):
    Th = M['Th']; sub = dict(zip(Th, c0)); pt = [mp.mpf(sp.N(v, 40)) for v in c0]
    gFc = np.array(M['gF'].subs(sub).evalf(30), dtype=float)
    KF = float(K_point(M['gF'], Th, pt))
    Tc = [[[float(sp.sympify(T[a][b][c]).subs(sub).evalf(30)) for c in range(2)] for b in range(2)] for a in range(2)]; Q = frameQ(gFc, Tc)
    for nv, gv in cases:
        h, Phi, N = hslice(M, nv, gv); Kh = float(K_point(h, Th, pt)); al = 1 - 2*float(nv)
        pred = 4*float(nv) + (8*KF + al*al*Q/4)/float(gv)
        chk("%s, nu = %s, gamma = %s" % (name, nv, gv), abs(Kh - pred) < tol, "K_F = %.6f, Q = %.6f, K_h = %.6f, formula %.6f" % (KF, Q, Kh, pred))
    return KF, Q
c0 = (R_(9, 10), R_(7, 10))
y3 = [sp.sin(th)*sp.cos(ph), sp.sin(th)*sp.sin(ph), sp.cos(th)]
KF, Q = test_model("trinomial (exponential family, sphere of curvature 1/4)", *finite_model(y3, (th, ph), c0), c0, ((R_(3, 10), 1), (R_(7, 10), 2), (R_(1, 2), 1)))
chk("trinomial: K_F = 1/4 and Q = 4 K_F", abs(KF - 0.25) < 1e-12 and abs(Q - 1) < 1e-12)
gfun = R_(3, 10)*th*ph + R_(1, 2)*sp.sin(2*ph)
y4 = [sp.sin(th)*sp.cos(ph), sp.sin(th)*sp.sin(ph), sp.cos(th)*sp.cos(gfun), sp.cos(th)*sp.sin(gfun)]
KF, Q = test_model("curved surface in the 4-outcome simplex (not an exponential family)", *finite_model(y4, (th, ph), c0), c0, ((R_(3, 10), 1), (R_(7, 10), 2), (R_(1, 2), 1), (R_(1, 5), R_(3, 2))))
chk("curved surface: Q differs from 4 K_F, so the skewness term is tested independently of the curvature term", abs(Q - 4*KF) > 0.1, "K_F - Q/4 = %.6f" % (KF - Q/4))
# gamma family, shape alpha and rate beta, with the true polygamma functions
al_, be_ = sp.symbols('alpha beta', positive=True); a0, b0 = R_(5, 2), R_(3, 2)
alb = (1 - nu)*al_ + nu*a0; beb = (1 - nu)*be_ + nu*b0
Hg = sp.exp(sp.loggamma(alb) - (1 - nu)*sp.loggamma(al_) - nu*sp.loggamma(a0) + al_*(1 - nu)*sp.log(be_) + a0*nu*sp.log(b0) - alb*sp.log(beb))
Mg = model(None, Th=(al_, be_), gF=sp.Matrix([[sp.polygamma(1, al_), -1/be_], [-1/be_, al_/be_**2]]), H=Hg)
a0m, b0m = mp.mpf(5)/2, mp.mpf(3)/2
Hq = mp.quad(lambda u: (mp.mpf(2)**3*u**2*mp.exp(-2*u)/mp.gamma(3))**(1 - f3)*(b0m**a0m*u**(a0m - 1)*mp.exp(-b0m*u)/mp.gamma(a0m))**f3, [0, 1, 5, mp.inf])
chk("gamma family: affinity closed form against quadrature (alpha = 3, beta = 2 against alpha0 = 5/2, beta0 = 3/2, nu = 0.3)",
    abs(sp.lambdify((al_, be_, nu), Hg, 'mpmath')(3, 2, f3) - Hq) < 1e-20, "H = %.10f" % float(Hq))
ptg = [mp.mpf(a0), mp.mpf(b0)]; p1v, p2v = mp.psi(1, ptg[0]), mp.psi(2, ptg[0])
KFg = float(K_point(Mg['gF'], (al_, be_), ptg)); KFg_formula = float((p1v + ptg[0]*p2v)/(4*(ptg[0]*p1v - 1)**2))
chk("gamma family: K_F = (psi_1 + alpha psi_2)/(4(alpha psi_1 - 1)^2)", abs(KFg - KFg_formula) < 1e-15, "K_F = %.8f" % KFg)
# skewness by quadrature: T_abc = E[l_a l_b l_c]
dens = lambda u: b0m**a0m*u**(a0m - 1)*mp.exp(-b0m*u)/mp.gamma(a0m)
la = lambda u: mp.log(b0m) + mp.log(u) - mp.psi(0, a0m); lb = lambda u: a0m/b0m - u
Tq = [mp.quad(lambda u: dens(u)*la(u)**(3 - j)*lb(u)**j, [0, 1, 5, 20, mp.inf]) for j in range(4)]
chk("gamma family: skewness by quadrature = (psi_2, 0, 1/beta^2, -2 alpha/beta^3)",
    max(abs(Tq[0] - p2v), abs(Tq[1]), abs(Tq[2] - 1/ptg[1]**2), abs(Tq[3] + 2*ptg[0]/ptg[1]**3)) < 1e-15)
for nv, gv in ((R_(1, 2), 1), (R_(3, 10), 1), (R_(7, 10), 2)):
    h, Phi, N = hslice(Mg, nv, gv); Kh = float(K_point(h, (al_, be_), ptg)); pred = 4*float(nv) + (8 + (1 - 2*float(nv))**2)*KFg/float(gv)
    chk("gamma family, nu = %s, gamma = %s: K_h(centre) = 4nu + (8+(1-2nu)^2) K_F/gamma with the true polygammas" % (nv, gv), abs(Kh - pred) < 1e-12, "K_h = %.8f" % Kh)
chk("gamma family: K_F runs from -1/4 (alpha -> 0) to -1/2 (alpha -> infinity)",
    all(-0.5 < float((mp.psi(1, a) + a*mp.psi(2, a))/(4*(a*mp.psi(1, a) - 1)**2)) < -0.25 for a in (mp.mpf('0.001'), mp.mpf('0.1'), 1, 5, 100, 10000))
    and abs(float((mp.psi(1, mp.mpf('1e-6')) + mp.mpf('1e-6')*mp.psi(2, mp.mpf('1e-6')))/(4*(mp.mpf('1e-6')*mp.psi(1, mp.mpf('1e-6')) - 1)**2)) + 0.25) < 1e-5
    and abs(float((mp.psi(1, mp.mpf('1e6')) + mp.mpf('1e6')*mp.psi(2, mp.mpf('1e6')))/(4*(mp.mpf('1e6')*mp.psi(1, mp.mpf('1e6')) - 1)**2)) + 0.5) < 1e-5)

# ===================================================================================================== N4
print("== N4. the 1+d metric at the centre: R u, rho u, p u with u = 4(1-nu)F")
def centre_full(n, nv, gv):
    M = model(n); G, X, F = gfull(M, nv, gv); pt = [1.3] + [0]*n + [1]
    g, gi, Rm = geom(G, X)(pt); Ric, R, Rl, W = invariants(g, gi, Rm); d = n + 1; Fv = float(F.subs(dict(zip(X, pt)))); u = 4*(1 - float(nv))*Fv
    rho = (float(Ric[0, 0]/g[0, 0]) - float(R)/2)*u; ps = [(float(Ric[i, i]/(-g[i, i])) + float(R)/2)*u for i in (1, d)]
    cc = Rl - (float(R)/(d*(d + 1)))*(np.einsum('ac,bd->abcd', g, g) - np.einsum('ad,bc->abcd', g, g))
    sig = np.sign(np.linalg.eigvalsh(np.array(g, dtype=float)))
    W2 = float(np.einsum('abcd,ae,bf,cg,dh,efgh->', W, gi, gi, gi, gi, W))*Fv**2
    return dict(Ru=float(R)*u, rho=rho, p=ps, const=float(np.abs(cc).max())*u, sig=((sig > 0).sum(), (sig < 0).sum()), W2=W2, d=d)
for n, nv, gv in ((1, R_(1, 2), 1), (2, R_(1, 2), 1), (2, R_(1, 2), 2), (2, R_(1, 2), 4), (2, R_(3, 10), 1), (1, R_(7, 10), R_(3, 2)), (3, R_(1, 2), 1)):
    c = centre_full(n, nv, gv); d = c['d']; Kc = float(Kpred(n, nv, gv)); v = float(nv)
    pr = (d*(4*v*d - (d - 1)*(Kc + 1)), d*(d - 1)*(Kc + 1 - 4*v)/2, (d - 1)*((Kc + 1)*(2 - d)/2 + 2*v*(d - 1)))
    chk("n = %d, nu = %s, gamma = %s: signature (1,%d); R u, rho u, p u match the formulas; pressure isotropic; Weyl = 0 at the centre" % (n, nv, gv, d),
        c['sig'] == (1, d) and abs(c['Ru'] - pr[0]) < 1e-8 and abs(c['rho'] - pr[1]) < 1e-8 and all(abs(p - pr[2]) < 1e-8 for p in c['p']) and abs(c['W2']) < 1e-18,
        "R u = %.5f, rho u = %.5f, p u = %.5f" % (c['Ru'], c['rho'], c['p'][0]))
for n, nv, gv in ((2, R_(1, 4), R_(33, 8)), (4, R_(1, 2), 2), (3, R_(1, 2), 4)):
    c = centre_full(n, nv, gv)
    chk("R = 0 at the centre for n = %d, nu = %s, gamma = %s  (n = 4nu + (8+(1-2nu)^2)/(2 gamma))" % (n, nv, gv), abs(c['Ru']) < 1e-9, "R u = %.1e" % c['Ru'])
for n, nv, gv in ((2, R_(1, 2), 1), (1, R_(1, 2), 2), (2, R_(3, 10), R_(51, 40))):
    c = centre_full(n, nv, gv)
    chk("constant curvature at the centre for n = %d, nu = %s, gamma = %s  (2 n gamma (2nu+1) = 8 + (1-2nu)^2); density negative" % (n, nv, gv),
        c['const'] < 1e-10 and c['rho'] < 0 and abs(c['Ru'] - 2*float(nv)*c['d']*(c['d'] + 1)) < 1e-8, "|Riem - const| u = %.1e, R u = %.5f, rho u = %.5f" % (c['const'], c['Ru'], c['rho']))
c = centre_full(2, R_(1, 2), 2)
chk("1+3, nu = 1/2, gamma = 2: rho = 0 at the centre", abs(c['rho']) < 1e-9, "rho u = %.1e, p u = %.5f" % (c['rho'], c['p'][0]))

# ===================================================================================================== N5
print("== N5. away from the centre (gamma = 1, nu = 1/2)")
G, X, F = gfull(M2, R_(1, 2), 1); atg = geom(G, X); vals = []
for p in ((1.3, 0, 0, 2.0), (1.3, 1.0, 0.5, 1.0), (1.3, 2.0, -1.0, 1.7)):
    g, gi, Rm = atg(list(p)); Ric, R, Rl, W = invariants(g, gi, Rm); Fv = float(F.subs(dict(zip(X, p))))
    vals.append((float(R)*2*Fv, float(np.einsum('abcd,ae,bf,cg,dh,efgh->', W, gi, gi, gi, gi, W))*Fv**2))
chk("n = 2: the Weyl tensor is nonzero away from the centre and R u is not constant", all(w > 1e-4 for _, w in vals) and max(abs(r - 12) for r, _ in vals) > 1,
    "R u = " + ", ".join("%.4f" % r for r, _ in vals) + "; Weyl^2 F^2 = " + ", ".join("%.2e" % w for _, w in vals))
h, Phi, N = hslice(M1, R_(1, 2), 1); at = geom(h, M1['Th']); Kax = []; Koff = []
for p in ((0, 1), (0, 2.5), (0, 0.3), (0, 6.0)):
    g, gi, Rm = at(list(p)); Kax.append(K(g, invariants(g, gi, Rm)[2], [1, 0], [0, 1]))
for p in ((1.5, 1), (3, 1), (2, 2)):
    g, gi, Rm = at(list(p)); Koff.append(K(g, invariants(g, gi, Rm)[2], [1, 0], [0, 1]))
chk("n = 1: the slice curvature is -2 along the whole scale axis mu = 0 (exact: item S9b of dialogC5_simmy.py) and is not constant off the axis",
    all(abs(k + 2) < 1e-9 for k in Kax) and all(abs(k + 2) > 0.5 for k in Koff), "off axis: " + ", ".join("%.5f" % k for k in Koff))

# ===================================================================================================== N6
print("== N6. the horizon for gamma = 2, nu = 1/2: slice curvature -> -1/12 and R F -> -d(d-1)/8")
for M in (M1, M2):
    n, d = M['n'], M['d']; h, Phi, N = hslice(M, R_(1, 2), 2); at = geom(h, M['Th']); G, X, F = gfull(M, R_(1, 2), 2); atg = geom(G, X)
    sH = float(mp.acosh(2**(2.0/n))); muH = float(np.sqrt(8*np.log(2))); e = np.eye(d)
    for name, base in (("scale axis", lambda eps: [0]*n + [float(np.exp(sH*(1 - eps)))]), ("location axis", lambda eps: [muH*(1 - eps)] + [0]*(n - 1) + [1.0])):
        p = base(1e-4); g, gi, Rm = at(p); Ks = K(g, invariants(g, gi, Rm)[2], e[0], e[d - 1])
        g2, gi2, Rm2 = atg([1.3] + p); R = invariants(g2, gi2, Rm2)[1]; RF = float(R)*float(F.subs(dict(zip(X, [1.3] + p))))
        chk("n = %d, %s, relative distance 1e-4 from the horizon" % (n, name), abs(Ks + 1/12) < 1e-4 and abs(RF + d*(d - 1)/8) < 2e-3, "K_h = %.6f, R F = %.5f" % (Ks, RF))

# ===================================================================================================== N7
print("== N7. signature of the slice metric h on the support")
m1 = mm[0]; gam = sp.symbols('gamma', positive=True)
def build(n):
    """entries of sigma^2 * Hess(Phi)/Phi in the (mu_1, sigma) block and in a transverse mu direction, at mu = (mu_1, 0, ..)"""
    den = (1 - nu) + nu*sg**2; H = (sg**nu/sp.sqrt(den))**n*sp.exp(-nu*(1 - nu)*m1**2/(2*den))
    N = 1 - gam*(1 - H); Phi = N**(-1/(1 - nu)); c = 2*n
    P_m, P_s = sp.diff(Phi, m1), sp.diff(Phi, sg)
    A = sp.Matrix([[sp.diff(Phi, m1, 2) - P_s/(c*sg), sp.diff(Phi, m1, sg) + P_m/sg], [sp.diff(Phi, m1, sg) + P_m/sg, sp.diff(Phi, sg, 2) + P_s/sg]])/Phi
    Aperp = ((P_m/m1) - P_s/(c*sg))/Phi
    exprs = [A[0, 0]*sg**2, A[0, 1]*sg**2, A[1, 1]*sg**2, Aperp*sg**2, N]
    return sp.lambdify((m1, sg, nu, gam), exprs, 'numpy'), sp.lambdify((m1, sg, nu, gam), exprs, 'mpmath')
def nbad(f, n, nv, gv, grid=(161, 201)):
    bad = tot = 0
    for s in np.linspace(-8.0, 8.0, grid[1]):
        sv = np.exp(s); mus = np.linspace(1e-6, 60, grid[0])*max(1.0, 1/sv if s < 0 else sv)
        with np.errstate(all='ignore'):
            a, b, c_, p, N = f(mus, sv, nv, gv)
        ok = np.isfinite(N) & (N > 1e-9) & np.isfinite(a) & np.isfinite(b) & np.isfinite(c_) & np.isfinite(a*c_ - b*b)
        cond = (a > 0) & (a*c_ - b*b > 0) & ((p > 0) if n > 1 else True)
        tot += ok.sum(); bad += (ok & ~cond).sum()
    return int(bad), int(tot)
F1, F1mp = build(1); F2, F2mp = build(2)
b, tt = nbad(F1, 1, 0.5, 0.8); chk("gamma = 0.8 < 1 (n = 1, nu = 1/2): signature lost on part of the half-plane", b > 0, "%d of %d grid points" % (b, tt))
for n, f, lo, hi in ((1, F1, 0.31, 0.35), (2, F2, 0.18, 0.22)):
    chk("gamma = 1, n = %d: lost at nu = %.2f, kept at nu = %.2f  (threshold 1/(2n+1) = %.4f)" % (n, lo, hi, 1/(2*n + 1)), nbad(f, n, lo, 1.0)[0] > 0 and nbad(f, n, hi, 1.0)[0] == 0)
TH = {1: ((1.01, 0.25, 0.29), (1.1, 0.18, 0.22), (1.5, 0.10, 0.125), (2.0, 0.065, 0.085), (4.0, 0.028, 0.038)),
      2: ((1.01, 0.14, 0.17), (1.1, 0.10, 0.12), (1.5, 0.052, 0.066), (2.0, 0.034, 0.044), (4.0, 0.014, 0.019))}
for n, f in ((1, F1), (2, F2)):
    ok = all(nbad(f, n, lo, gv)[0] > 0 and nbad(f, n, hi, gv)[0] == 0 for gv, lo, hi in TH[n])
    chk("gamma > 1, n = %d: signature lost below and kept above the tabulated nu, for gamma = 1.01, 1.1, 1.5, 2, 4" % n, ok, "  ".join("%s:(%s,%s)" % r for r in TH[n]))
for n, f in ((1, F1), (2, F2)):
    chk("n = %d: no failure on the scanned support for nu = 0.5, 0.7, 0.9 and gamma = 1, 1.5, 4" % n, all(nbad(f, n, nv, gv)[0] == 0 for nv in (0.5, 0.7, 0.9) for gv in (1.0, 1.5, 4.0)))
# gamma = 1: ln Phi is elementary and 4 nu h = Hess(ln Phi) + d ln Phi d ln Phi is a rational function of (mu, sigma): no overflow
def build_g1(n):
    den = (1 - nu) + nu*sg**2; psi = (n/(1 - nu))*(sp.log(den)/2 - nu*sp.log(sg)) + nu*m1**2/(2*den); c = 2*n
    ps_m, ps_s = sp.diff(psi, m1), sp.diff(psi, sg)
    A = sp.Matrix([[sp.diff(psi, m1, 2) - ps_s/(c*sg) + ps_m**2, sp.diff(psi, m1, sg) + ps_m/sg + ps_m*ps_s],
                   [sp.diff(psi, m1, sg) + ps_m/sg + ps_m*ps_s, sp.diff(psi, sg, 2) + ps_s/sg + ps_s**2]])
    return sp.lambdify((m1, sg, nu), [sg**2*A[0, 0], sg**2*A[0, 1], sg**2*A[1, 1], sg**2*(ps_m/m1 - ps_s/(c*sg))], 'numpy')
def nbad_g1(f, n, nv):
    bad = tot = 0
    for s_ in np.linspace(-9.0, 9.0, 241):
        sv = np.exp(s_); mus = np.linspace(1e-6, 80, 201)*max(1.0, 1/sv, sv)
        a, b, c_, p = f(mus, sv, nv)
        tot += len(mus); bad += int((~((a > 0) & (a*c_ - b*b > 0) & ((p > 0) if n > 1 else True))).sum())
    return bad, tot
G1 = {n: build_g1(n) for n in (1, 2, 3)}
a_, b_, c_, p_ = G1[2](1.3, 0.7, 0.3); a2, b2, c2, p2, N2 = F2(1.3, 0.7, 0.3, 1.0)
chk("gamma = 1: the rational form of Hess(Phi)/Phi agrees with the direct one", max(abs(a_ - a2), abs(b_ - b2), abs(c_ - c2), abs(p_ - p2)) < 1e-10)
for n in (1, 2, 3):
    res = [nbad_g1(G1[n], n, nv) for nv in (0.5, 0.7, 0.9, 0.95, 0.99)]
    chk("gamma = 1, n = %d: no failure on the half-space for nu = 0.5, 0.7, 0.9, 0.95, 0.99 (%d grid points each)" % (n, res[0][1]), all(r[0] == 0 for r in res))
    lo, hi = 1/(2*n + 1) - 0.01, 1/(2*n + 1) + 0.01
    chk("gamma = 1, n = %d: failure at nu = %.4f and none at nu = %.4f, 0.01 either side of 1/(2n+1)" % (n, lo, hi), nbad_g1(G1[n], n, lo)[0] > 0 and nbad_g1(G1[n], n, hi)[0] == 0)
# asymptotic determinant near sigma -> 0
for n in (1, 2, 3):
    for nv in (R_(1, 2*n + 1) - R_(1, 50), R_(1, 2*n + 1) + R_(1, 50)):
        M = model(n); h, Phi, N = hslice(M, nv, 1); hh = h.subs({v: 0 for v in mm[1:n]}); keep = [0, n] if n > 1 else [0, 1]
        hf = sp.lambdify((mm[0], sg), (4*nv*hh).extract(keep, keep), 'mpmath'); kap = n*nv/(1 - nv); worst = None
        for qv in np.linspace(0.02, 3, 150):
            mval = mp.sqrt(qv)*(1 - nv)/nv; sv = mp.mpf('1e-4'); A = hf(mval/sv, sv); dt = (A[0, 0]*A[1, 1] - A[0, 1]**2)*sv**4
            fa = qv*(2*kap - 1) + (kap + qv)*((kap + qv)**2 - 2*qv)/(2*n)
            if worst is None or dt < worst[0]: worst = (dt, fa, qv)
        chk("n = %d, nu = %.4f: min over q of sigma^4 det(4 nu h) at sigma = 1e-4 equals the limit formula and is %s" % (n, float(nv), "negative" if nv < R_(1, 2*n + 1) else "positive"),
            abs(worst[0] - worst[1]) < 1e-5 and (worst[0] < 0) == (nv < R_(1, 2*n + 1)), "min = %.6f at q = %.2f" % (float(worst[0]), worst[2]))
# nu = 1/2, gamma = 1: the determinant is positive for larger n as well
rng = np.random.default_rng(7); okp = True
for n in (1, 2, 3, 5, 8, 20):
    f = build_g1(n)
    mus = np.abs(rng.normal(size=4000))*10**rng.uniform(-2, 2, size=4000); sgs = 10**rng.uniform(-3, 3, size=4000)
    a, b, c_, p = f(mus, sgs, 0.5)
    okp &= bool(np.all((a > 0) & (a*c_ - b*b > 0) & (p > 0)))
chk("nu = 1/2, gamma = 1: h positive definite at 24000 random points for n = 1, 2, 3, 5, 8, 20", okp)

print("\n%d checks, %d passed, %d failed" % (len(results), sum(results), len(results) - sum(results)))
