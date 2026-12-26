"""Checks for Dialog C3.  Run: python3 dialogC3_checks.py   (NumPy, SciPy, SymPy, mpmath)"""
import numpy as np, sympy as sp, mpmath as mp
from scipy import integrate
from math import gcd, log, pi, sqrt
rng = np.random.default_rng(3)
results = []


def chk(name, cond, detail=""):
    results.append(bool(cond))
    print(" [%s] %s  %s" % ("PASS" if cond else "FAIL", name, detail))


# =====================================================================================
print("== A. Exchange 1: the Hessian metric against Bisognano-Wichmann")
# =====================================================================================
t, x = sp.symbols('t x', positive=True)
nu = sp.symbols('nu', positive=True)
Nf = sp.Function('N')(x); Np, Npp = sp.diff(Nf, x), sp.diff(Nf, x, 2)
hess = lambda F: sp.Matrix([[sp.diff(F, a, b) for b in (t, x)] for a in (t, x)])
outer = lambda u, v: sp.Matrix(2, 2, lambda i, j: u[i]*v[j])
grad = lambda f: [sp.diff(f, t), sp.diff(f, x)]


def ricci_raw(g):                       # Ricci scalar of a 2-D metric in (t, x), unsimplified
    X = (t, x); gi = g.inv()
    G = [[[sum(gi[a, d]*(sp.diff(g[d, b], X[c]) + sp.diff(g[d, c], X[b]) - sp.diff(g[b, c], X[d])) for d in range(2))/2
           for c in range(2)] for b in range(2)] for a in range(2)]
    Riem = lambda a, b, c, d: (sp.diff(G[a][b][d], X[c]) - sp.diff(G[a][b][c], X[d])
                               + sum(G[a][c][e]*G[e][b][d] - G[a][d][e]*G[e][b][c] for e in range(2)))
    Ric = sp.Matrix(2, 2, lambda b, d: sum(Riem(a, b, a, d) for a in range(2)))
    return sum(gi[b, d]*Ric[b, d] for b in range(2) for d in range(2))


print("-- A1. structure identity at nu = 1/2:  Hess(t^2 N^2 / 2) = N^-2 (dS^2 - S^2 dchi^2)")
S = t*Nf**2; chip = sp.sqrt(3*Np**2 - Nf*Npp)/Nf
g = hess(sp.Rational(1, 2)*t**2*Nf**2)
g2 = (outer(grad(S), grad(S)) - S**2*outer([0, chip], [0, chip]))/Nf**2
chk("symbolic difference is zero for arbitrary N(x)", sp.simplify(g - g2) == sp.zeros(2, 2))

print("-- A2. general nu:  Hess(nu (tN)^(1/nu)) = ((1-nu)/nu) N^(-1/(1-nu)) (dS^2 - S^2 dchi^2)")
gN = hess(nu*(t*Nf)**(1/nu))
Sg = 2*nu*(t*Nf**(1/(1-nu)))**(1/(2*nu))
chipg = sp.sqrt(nu*((2-nu)*Np**2 - (1-nu)*Nf*Npp))/(2*nu*(1-nu)*Nf)
g2N = ((1-nu)/nu)*Nf**(-1/(1-nu))*(outer(grad(Sg), grad(Sg)) - Sg**2*outer([0, chipg], [0, chipg]))
for nv, Nt in ((sp.Rational(3, 10), 1 - x**2/3), (sp.Rational(7, 10), sp.exp(-x**2/5)), (sp.Rational(1, 2), sp.cos(x))):
    D = (gN - g2N).subs(Nf, Nt).doit().subs({nu: nv, t: sp.Rational(7, 5), x: sp.Rational(2, 5)})
    chk("nu = %s, N = %s" % (nv, Nt), max(abs(complex(sp.N(e, 30))) for e in D) < 1e-25)

print("-- A3. rapidity per unit Fisher length at the centre, N = 1 - beta nu x^2/2")
b = sp.symbols('beta', positive=True)
c0 = sp.simplify(chipg.subs(Nf, 1 - b*nu*x**2/2).doit().subs(x, 0))
chk("chi'(0) = sqrt(gamma)/2 with gamma = beta/(1-nu)", all(abs(sp.N((c0 - sp.sqrt(b/(1-nu))/2).subs({b: bv, nu: nv}), 30)) < 1e-25 for bv, nv in ((sp.Rational(17, 10), sp.Rational(3, 10)), (sp.Rational(1, 3), sp.Rational(4, 5)))), "chi'(0) = %s" % c0)

print("-- A4. curvature at nu = 1/2:  R = 2 omega''(chi)/(tN)^2,  omega = -ln N")
mp.mp.dps = 40
pts = [(mp.mpf('1.3'), mp.mpf('0.7')), (mp.mpf('0.6'), mp.mpf('1.9'))]
def curv_pair(Nx):
    R = sp.lambdify((t, x), ricci_raw(hess(sp.Rational(1, 2)*t**2*Nx**2)), 'mpmath')
    N1, N2 = sp.diff(Nx, x), sp.diff(Nx, x, 2); cp = sp.sqrt(3*N1**2 - Nx*N2)/Nx
    om2 = sp.diff(sp.diff(-sp.log(Nx), x)/cp, x)/cp
    Rc = sp.lambdify((t, x), 2*om2/(t*Nx)**2, 'mpmath')
    return R, Rc
for name, Nx in (("N = x (linear)", x), ("N = exp(0.7 x)", sp.exp(sp.Rational(7, 10)*x)), ("N = x^3", x**3)):
    R, Rc = curv_pair(Nx)
    chk("flat: " + name, all(abs(R(*p)) < 1e-25 and abs(Rc(*p)) < 1e-25 for p in pts))
R, Rc = curv_pair(sp.exp(-x**2/8))
Rex = lambda tt, xx: 8*mp.exp(xx**2/4)/(tt**2*(xx**2 + 2)**2)
chk("gamma = 1 Gaussian location: R = 8 e^(x^2/4) / (t^2 (x^2+2)^2)",
    all(abs(R(*p) - Rex(*p)) < 1e-20 and abs(Rc(*p) - Rex(*p)) < 1e-20 for p in pts), "R(t=1, x=0) = %s" % mp.nstr(Rex(1, 0), 6))
for gam in (2, sp.Rational(3, 2)):
    Nd = 1 - gam*(1 - sp.exp(-x**2/8)); R, Rc = curv_pair(Nd)
    chk("Droplet gamma = %s: raw Ricci = closed form" % gam, abs(R(1, mp.mpf('1.3')) - Rc(1, mp.mpf('1.3'))) < 1e-20,
        "R(1, 1.3) = %s" % mp.nstr(R(1, mp.mpf('1.3')), 10))
    xH = mp.sqrt(-8*mp.log(1 - 1/mp.mpf(gam))); xe = xH - mp.mpf('1e-7')
    N0, N1, N2 = (sp.lambdify(x, e, 'mpmath') for e in (Nd, sp.diff(Nd, x), sp.diff(Nd, x, 2)))
    lim = -N2(xH)/(9*N1(xH)**2)
    chk("Droplet gamma = %s: t^2 N R -> -N''/(9 N'^2) at the horizon" % gam, abs(N0(xe)*Rc(1, xe) - lim) < 1e-5,
        "x_H = %s, limit = %s" % (mp.nstr(xH, 7), mp.nstr(lim, 8)))

print("-- A5. gamma = 1 Gaussian location has no Killing vector (dR ^ d|grad R|^2 != 0)")
gm = hess(sp.Rational(1, 2)*t**2*sp.exp(-x**2/4)); gmi = gm.inv()
Rs = 8*sp.exp(x**2/4)/(t**2*(x**2 + 2)**2); dR = sp.Matrix(grad(Rs)); Q = (dR.T*gmi*dR)[0]; dQ = grad(Q)
w = sp.lambdify((t, x), dR[0]*dQ[1] - dR[1]*dQ[0], 'mpmath')
chk("wedge product nonzero at two points", abs(w(1, 1)) > 1 and abs(w(2, 0.5)) > 0.1, "values %s, %s" % (mp.nstr(w(1, 1), 6), mp.nstr(w(2, 0.5), 6)))

print("-- A6. rapidity of gamma = 1 Gaussian location: chi = [x sqrt(1+x^2/2) + sqrt2 asinh(x/sqrt2)]/4")
chi = lambda xx: (xx*np.sqrt(1 + xx**2/2) + np.sqrt(2)*np.arcsinh(xx/np.sqrt(2)))/4
for xv in (1.0, 3.0):
    q = integrate.quad(lambda u: 0.5*np.sqrt(1 + u*u/2), 0, xv)[0]
    chk("chi(%g)" % xv, abs(q - chi(xv)) < 1e-10, "= %.8f" % q)

print("-- A7. linear margin N = xi: exact flat chart for every nu")
xi = x; lam = sp.Rational(17, 10)
for nv in (sp.Rational(3, 10), sp.Rational(1, 2), sp.Rational(7, 10)):
    k = sp.sqrt(nv/(2 - nv)); al, be = (1 - k)/(2*nv), (1 + k)/(2*nv)
    U = t**al*xi**be; V = t**be*xi**al; F = nv*(t*xi)**(1/nv)
    M = nv*(2 - nv)*(outer(grad(U), grad(V)) + outer(grad(V), grad(U)))
    pt = {t: sp.Rational(7, 5), x: sp.Rational(3, 5)}
    e1 = max(abs(sp.N(e, 30)) for e in (hess(F) - M).subs(pt))
    e2 = abs(sp.N((F - nv*U*V).subs(pt), 30))
    bo = {t: lam*t, x: x/lam}
    e3 = abs(sp.N((V.subs(bo, simultaneous=True)/V - lam**(k/nv)).subs(pt), 30)) + abs(sp.N((U.subs(bo, simultaneous=True)/U - lam**(-k/nv)).subs(pt), 30))
    chk("nu = %s: Hess F = nu(2-nu)(dU dV + dV dU), F = nu U V, boost t->lam t, xi->xi/lam" % nv, max(e1, e2, e3) < 1e-25,
        "k = %.6f, turn of arg t = %.4f x 2pi of imaginary rapidity" % (float(k), float(k/(2*nv))))

print("-- A8. Eguchi cone dT^2 - T^2 |dy|^2 over flat R^3 (Gaussian location, d = 3) is not flat")
T, y1, y2, y3 = sp.symbols('T y1 y2 y3', positive=True); X4 = (T, y1, y2, y3)
g4 = sp.diag(1, -T**2, -T**2, -T**2); g4i = g4.inv()
G4 = [[[sum(g4i[a, d]*(sp.diff(g4[d, bb], X4[c]) + sp.diff(g4[d, c], X4[bb]) - sp.diff(g4[bb, c], X4[d])) for d in range(4))/2
        for c in range(4)] for bb in range(4)] for a in range(4)]
Rm = lambda a, bb, c, d: sp.diff(G4[a][bb][d], X4[c]) - sp.diff(G4[a][bb][c], X4[d]) + sum(G4[a][c][e]*G4[e][bb][d] - G4[a][d][e]*G4[e][bb][c] for e in range(4))
Ric = [sp.simplify(sum(Rm(a, bb, a, bb) for a in range(4))) for bb in range(4)]
Rsc = sp.simplify(sum(g4i[i, i]*Ric[i] for i in range(4)))
chk("Ricci diagonal (0,2,2,2), |R| = 6/T^2", Ric == [0, 2, 2, 2] and sp.simplify(Rsc + 6/T**2) == 0, "Ricci = %s, R = %s" % (Ric, Rsc))

print("-- A9. sample side: Delta^z sqrt(q) is a coherent state at alpha = z theta;  F(z) = exp(-z(1-z) theta^2/2)")
u = np.linspace(-30, 30, 600001); du = u[1] - u[0]; th, dl, ss = 1.3, 0.3, 0.7; z = dl + 1j*ss
xi0 = (2*np.pi)**-0.25*np.exp(-u**2/4); psi = np.exp(z*(th*u - th**2/2))*xi0
nrm = (abs(psi)**2).sum()*du; mX = (u*abs(psi)**2).sum()*du/nrm
mP = ((psi.conj()*(-1j)*np.gradient(psi, du)).sum()*du/nrm).real
Fz = (np.exp(z*(th*u - th**2/2))*xi0**2).sum()*du
chk("<X> = 2 delta theta, <P> = s theta", abs(mX - 2*dl*th) < 1e-8 and abs(mP - ss*th) < 1e-6, "<X> = %.6f, <P> = %.6f" % (mX, mP))
chk("F(z) closed form", abs(Fz - np.exp(-z*(1 - z)*th**2/2)) < 1e-10, "F = %.8f%+.8fi" % (Fz.real, Fz.imag))

# =====================================================================================
print("== M. Exchange 2, Part 1: modular flow on matrices")
# =====================================================================================
n = 3
rnd = lambda: rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
Xm = rnd(); rho = Xm@Xm.conj().T; rho /= np.trace(rho)
wv, Vv = np.linalg.eigh(rho); rp = lambda c: (Vv*wv**c)@Vv.conj().T          # rho^c
Om = rp(0.5); A, B, Xv, Yv = rnd(), rnd(), rnd(), rnd()
ip = lambda X_, Y_: np.trace(X_.conj().T@Y_)                                 # <X|Y> = tr(X* Y)
Sop = lambda X_: rp(-0.5)@X_.conj().T@rp(0.5)                                # S X = rho^-1/2 X* rho^1/2
Dop = lambda X_, c=1: rp(c)@X_@rp(-c)                                        # Delta^c X = rho^c X rho^-c
Jop = lambda X_: X_.conj().T
sig = lambda A_, s_, r=None: (rp(1j*s_)@A_@rp(-1j*s_))
dist = lambda a_, b_: np.abs(a_ - b_).max()
chk("M1  <Omega|A Omega> = tr(rho A)", abs(ip(Om, A@Om) - np.trace(rho@A)) < 1e-12)
chk("M1  S(A Omega) = A* Omega", dist(Sop(A@Om), A.conj().T@Om) < 1e-11)
chk("M1  S = J Delta^(1/2)", dist(Jop(Dop(Xv, 0.5)), Sop(Xv)) < 1e-11)
chk("M1  Delta = S*S:  <X|Delta Y> = <SY|SX>", abs(ip(Xv, Dop(Yv)) - ip(Sop(Yv), Sop(Xv))) < 1e-9)
chk("M1  J is an antiunitary involution: <JX|JY> = <Y|X>", abs(ip(Jop(Xv), Jop(Yv)) - ip(Yv, Xv)) < 1e-12)
s0 = 0.83
chk("M2  Delta^(is)(A Omega) = sigma_s(A) Omega", dist(Dop(A@Om, 1j*s0), sig(A, s0)@Om) < 1e-11)
chk("M2  sigma_s(AB) = sigma_s(A) sigma_s(B)", dist(sig(A@B, s0), sig(A, s0)@sig(B, s0)) < 1e-11)
chk("M2  state invariant: tr(rho sigma_s(A)) = tr(rho A)", abs(np.trace(rho@sig(A, s0)) - np.trace(rho@A)) < 1e-12)
chk("M2  KMS: tr(rho A sigma_{-i}(B)) = tr(rho B A)", abs(np.trace(rho@A@sig(B, -1j)) - np.trace(rho@B@A)) < 1e-9)
chk("M3  J L_A J = R_{A*} (right multiplication)", dist(Jop(A@Jop(Xv)), Xv@A.conj().T) < 1e-12)
chk("M3  so J M J commutes with M:  B(X A*) = (BX) A*", dist(B@(Xv@A.conj().T), (B@Xv)@A.conj().T) < 1e-12)
p0 = 0.8; r2 = np.diag([p0, 1 - p0]).astype(complex); E01 = np.array([[0, 1], [0, 0]], complex)
out = np.diag(np.diag(r2)**(1j*s0))@E01@np.diag(np.diag(r2)**(-1j*s0))
chk("M4  qubit: sigma_s(|0><1|) = e^{i s logit(p)} |0><1|", abs(out[0, 1] - np.exp(1j*s0*np.log(p0/(1 - p0)))) < 1e-13, "logit(0.8) = %.6f" % np.log(p0/(1 - p0)))
nn = 40; bw = 0.9; a_ = np.diag(np.sqrt(np.arange(1, nn)), 1).astype(complex); e_ = np.exp(-bw*np.arange(nn))
ris = lambda c: np.diag(e_**c)
chk("M5  oscillator Gibbs state: sigma_s(a) = e^{i beta omega s} a", dist(ris(1j*s0)@a_@ris(-1j*s0), np.exp(1j*bw*s0)*a_) < 1e-12)
Dg = np.diag(rng.uniform(0.1, 1, n)).astype(complex); Ad = np.diag(rng.normal(size=n)).astype(complex)
chk("M6  commutative case: flow is trivial", dist(np.diag(np.diag(Dg)**(1j*s0))@Ad@np.diag(np.diag(Dg)**(-1j*s0)), Ad) < 1e-13)
Ym = rnd(); phi = Ym@Ym.conj().T; phi /= np.trace(phi); w2, V2 = np.linalg.eigh(phi); pp = lambda c: (V2*w2**c)@V2.conj().T
us = lambda s_: pp(1j*s_)@rp(-1j*s_); r0 = -0.41
chk("M7  Connes cocycle u_s = phi^{is} rho^{-is} is unitary", dist(us(s0)@us(s0).conj().T, np.eye(n)) < 1e-12)
chk("M7  sigma^phi_s(A) = u_s sigma^rho_s(A) u_s*", dist(pp(1j*s0)@A@pp(-1j*s0), us(s0)@sig(A, s0)@us(s0).conj().T) < 1e-11)
chk("M7  cocycle identity u_{s+r} = u_s sigma^rho_s(u_r)", dist(us(s0 + r0), us(s0)@sig(us(r0), s0)) < 1e-11)
a, bq, c, d = sp.symbols('a b c d', positive=True)
JL = sp.Matrix([c*a, c*bq + d]).jacobian([a, bq]).det(); JR = sp.Matrix([a*c, a*d + bq]).jacobian([a, bq]).det()
chk("M8  ax+b group: da db/a^2 is left invariant", sp.simplify(JL/(c*a)**2 - 1/a**2) == 0)
chk("M8  ax+b group: da db/a is right invariant", sp.simplify(JR/(a*c) - 1/a) == 0)
chk("M8  da db/a^2 is NOT right invariant (ratio = modular function 1/c)", sp.simplify(JR/(a*c)**2*a**2 - 1/c) == 0)
eta, rr = sp.symbols('eta rho', real=True)
chk("M9  boost by i*pi reflects the wedge; by 2*pi*i is the identity",
    sp.simplify(sp.cosh(eta + sp.I*sp.pi) + sp.cosh(eta)) == 0 and sp.simplify(sp.sinh(eta + sp.I*sp.pi) + sp.sinh(eta)) == 0
    and sp.simplify(sp.cosh(eta + 2*sp.I*sp.pi) - sp.cosh(eta)) == 0)

# =====================================================================================
print("== F. Exchange 2, Part 2: modular forms")
# =====================================================================================
mp.mp.dps = 30
NQ = 2000
sigma = lambda k, m: sum(dd**k for dd in range(1, m + 1) if m % dd == 0)
s1 = [0] + [sigma(1, m) for m in range(1, NQ + 1)]
tau_ = [0]*(NQ + 1); cf = [1] + [0]*NQ                    # cf = coefficients of prod (1-q^n)^24, by the log-derivative recurrence
for m in range(1, NQ + 1):
    cf[m] = -24*sum(s1[k]*cf[m - k] for k in range(1, m + 1))//m
for m in range(1, NQ + 1):
    tau_[m] = cf[m - 1]
s3 = [0] + [sigma(3, m) for m in range(1, 61)]; s5 = [0] + [sigma(5, m) for m in range(1, 61)]; s7 = [0] + [sigma(7, m) for m in range(1, 61)]
def qser(coefs, tau, c0=1):
    q = mp.exp(2j*mp.pi*tau); return c0 + sum(cm*q**m for m, cm in enumerate(coefs) if m >= 1)
c4 = [0] + [240*sigma(3, m) for m in range(1, 400)]; c6 = [0] + [-504*sigma(5, m) for m in range(1, 400)]
E4 = lambda tau: qser(c4, tau)
E6 = lambda tau: qser(c6, tau)
def Dl(tau):
    q = mp.exp(2j*mp.pi*tau); return q*mp.nprod(lambda m: (1 - q**m)**24, [1, mp.inf])
def theta(tau):
    return mp.nsum(lambda m: mp.exp(1j*mp.pi*m*m*tau), [-mp.inf, mp.inf])
tau0 = mp.mpc('0.31', '0.94')
print("-- F1. the modular group")
Sg_, Tg_ = sp.Matrix([[0, -1], [1, 0]]), sp.Matrix([[1, 1], [0, 1]])
gmat = Tg_*Sg_*Tg_**2*Sg_*Tg_**-1                           # the word T S T^2 S T^-1
(ga, gb), (gc, gd) = [[int(v) for v in gmat.row(i)] for i in range(2)]
gt = (ga*tau0 + gb)/(gc*tau0 + gd)
chk("the word T S T^2 S T^-1 has determinant 1", ga*gd - gb*gc == 1, "g = [[%d,%d],[%d,%d]]" % (ga, gb, gc, gd))
for nm, f, kk in (("E4", E4, 4), ("E6", E6, 6), ("Delta", Dl, 12)):
    lhs, rhs = f(gt), (gc*tau0 + gd)**kk*f(tau0)
    chk("%s(g tau) = (c tau + d)^%d %s(tau)" % (nm, kk, nm), abs(lhs - rhs) < 1e-18*max(1, abs(rhs)))
tr_ = mp.mpc('7.3', '0.02'); steps = 0
while True:                                               # reduction to the fundamental domain = Euclid's algorithm
    tr_ = tr_ - mp.nint(tr_.real)
    if abs(tr_) >= 1: break
    tr_ = -1/tr_; steps += 1
chk("reduction by S and T lands in |Re tau| <= 1/2, |tau| >= 1", abs(tr_.real) <= 0.5 and abs(tr_) >= 1, "tau = 7.3+0.02i -> %s in %d inversions" % (mp.nstr(tr_, 6), steps))
print("-- F2. Eisenstein series: lattice sum against q-series")
M_ = 500; mm, n2 = np.meshgrid(np.arange(-M_, M_ + 1), np.arange(-M_, M_ + 1)); lat = (mm + n2*complex(tau0)).ravel(); lat = lat[np.abs(lat) > 0]
for kk, Ek, tol in ((4, E4, 2e-4), (6, E6, 1e-9)):
    Gk = (lat**-kk).sum(); ref = 2*mp.zeta(kk)*Ek(tau0)
    chk("sum' (m + n tau)^-%d = 2 zeta(%d) E%d(tau)" % (kk, kk, kk), abs(Gk - complex(ref)) < tol, "|diff| = %.1e (lattice truncated at %d)" % (abs(Gk - complex(ref)), M_))
print("-- F3. the discriminant")
chk("q prod(1-q^n)^24 = (E4^3 - E6^2)/1728", abs(Dl(tau0) - (E4(tau0)**3 - E6(tau0)**2)/1728) < 1e-24)
chk("tau(1..6) = 1, -24, 252, -1472, 4830, -6048", tau_[1:7] == [1, -24, 252, -1472, 4830, -6048])
print("-- F4. theta: weight 1/2 for the group generated by S and T^2")
chk("theta(-1/tau) = sqrt(tau/i) theta(tau)", abs(theta(-1/tau0) - mp.sqrt(tau0/1j)*theta(tau0)) < 1e-24)
chk("theta(tau+2) = theta(tau), but theta(tau+1) != theta(tau)", abs(theta(tau0 + 2) - theta(tau0)) < 1e-24 and abs(theta(tau0 + 1) - theta(tau0)) > 0.1)
yv = mp.mpf('0.37')
chk("Poisson: sum e^{-pi n^2 y} = y^{-1/2} sum e^{-pi n^2/y}", abs(theta(1j*yv) - theta(1j/yv)/mp.sqrt(yv)) < 1e-24, "both = %s" % mp.nstr(theta(1j*yv).real, 12))
L4 = 60; r1 = [0]*(L4 + 1)
for m in range(-8, 9):
    if m*m <= L4: r1[m*m] += 1
conv = lambda p_, q_: [sum(p_[i]*q_[k - i] for i in range(k + 1)) for k in range(L4 + 1)]
r2_ = conv(r1, r1); r4 = conv(r2_, r2_)
chk("four squares: r4(n) = 8 sum_{d|n, 4 not| d} d for n <= 60", all(r4[m] == 8*sum(dd for dd in range(1, m + 1) if m % dd == 0 and dd % 4) for m in range(1, L4 + 1)), "r4(1..6) = %s" % r4[1:7])
print("-- F5. finite dimension forces identities")
chk("E4^2 = E8:  sigma7(n) = sigma3(n) + 120 sum sigma3(m) sigma3(n-m), n <= 60",
    all(s7[m] == s3[m] + 120*sum(s3[j]*s3[m - j] for j in range(1, m)) for m in range(1, 61)))
dimM = lambda k: 0 if k % 2 or k < 0 else (k//12 if k % 12 == 2 else k//12 + 1)
chk("dim M_k for k = 4..14 is 1,1,1,1,2,1", [dimM(k) for k in (4, 6, 8, 10, 12, 14)] == [1, 1, 1, 1, 2, 1])
print("-- F6. Hecke relations for Ramanujan's tau")
primes = [p for p in range(2, NQ + 1) if all(p % d_ for d_ in range(2, int(p**0.5) + 1))]
chk("tau(m) tau(n) = tau(mn) for coprime m, n with mn <= %d" % NQ, all(tau_[m]*tau_[k] == tau_[m*k] for m in range(2, 45) for k in range(2, NQ//m + 1) if gcd(m, k) == 1))
chk("tau(p^2) = tau(p)^2 - p^11 for p <= 43", all(tau_[p*p] == tau_[p]**2 - p**11 for p in primes if p*p <= NQ))
chk("|tau(p)| <= 2 p^(11/2) for p <= %d (Deligne's bound, illustrated)" % NQ, all(abs(tau_[p]) <= 2*p**5.5 for p in primes))
print("-- F7. the L-function of Delta: Dirichlet series, Euler product, Mellin transform")
sL = 10
Ld = mp.fsum(mp.mpf(tau_[m])/mp.mpf(m)**sL for m in range(1, NQ + 1))
Le = mp.fprod(1/(1 - mp.mpf(tau_[p])*mp.mpf(p)**-sL + mp.mpf(p)**(11 - 2*sL)) for p in primes)
chk("sum tau(n) n^-10 = prod_p (1 - tau(p) p^-10 + p^-9)^-1", abs(Ld - Le) < 1e-9, "L(Delta,10) = %s" % mp.nstr(Ld, 12))
Dy = lambda y: Dl(1j*y).real
Lam = lambda s_: mp.quad(lambda y: Dy(y)*(y**(s_ - 1) + y**(11 - s_)), [1, 2, 4, 12])         # uses Delta(i/y) = y^12 Delta(iy)
chk("Mellin: int_0^inf Delta(iy) y^(s-1) dy = (2 pi)^-s Gamma(s) L(Delta,s) at s = 10", abs(Lam(sL) - (2*mp.pi)**-sL*mp.gamma(sL)*Ld) < 1e-12*abs(Lam(sL)),
    "Lambda(10) = Lambda(2) = %s" % mp.nstr(Lam(sL), 10))
chk("Delta(i/y) = y^12 Delta(iy)", abs(Dy(1/mp.mpf('0.6')) - mp.mpf('0.6')**12*Dy(mp.mpf('0.6'))) < 1e-24)

# =====================================================================================
print("== X. Exchange 2, Part 3: where the two meet")
# =====================================================================================
mu0, sg0 = 0.4, 1.7
lp = lambda u_, m_, s_: -0.5*np.log(2*np.pi*s_*s_) - (u_ - m_)**2/(2*s_*s_)
h = 1e-5; ug = np.linspace(mu0 - 14*sg0, mu0 + 14*sg0, 400001); dug = ug[1] - ug[0]; pdf = np.exp(lp(ug, mu0, sg0))
sm = (lp(ug, mu0 + h, sg0) - lp(ug, mu0 - h, sg0))/(2*h); ssg = (lp(ug, mu0, sg0 + h) - lp(ug, mu0, sg0 - h))/(2*h)
I = np.array([[(pdf*sm*sm).sum(), (pdf*sm*ssg).sum()], [(pdf*sm*ssg).sum(), (pdf*ssg*ssg).sum()]])*dug
chk("X1  Fisher matrix of N(mu, sigma^2) = diag(1, 2)/sigma^2", np.abs(I - np.diag([1, 2])/sg0**2).max() < 1e-6, "sigma^2 I = %s" % np.round(I*sg0**2, 6).tolist())
m_s, s_s = sp.symbols('mu sigma', positive=True); E_, G_ = 1/s_s**2, 2/s_s**2; rt = sp.sqrt(E_*G_)
Kc = sp.simplify(-(sp.diff(sp.diff(G_, m_s)/rt, m_s) + sp.diff(sp.diff(E_, s_s)/rt, s_s))/(2*rt))
chk("X1  its Gaussian curvature is -1/2", Kc == sp.Rational(-1, 2))
chk("X1  its volume element sqrt(2)/sigma^2 is the left Haar measure of M8", sp.simplify(sp.sqrt(E_*G_) - sp.sqrt(2)/s_s**2) == 0)
Tc = sp.symbols('T', positive=True); X3 = (Tc, m_s, s_s)
def riem_max(g3):                                          # largest Riemann component (as a simplified expression list)
    gi3 = g3.inv(); n3 = 3
    G3 = [[[sum(gi3[a_, d_]*(sp.diff(g3[d_, b_], X3[c_]) + sp.diff(g3[d_, c_], X3[b_]) - sp.diff(g3[b_, c_], X3[d_])) for d_ in range(n3))/2
            for c_ in range(n3)] for b_ in range(n3)] for a_ in range(n3)]
    Rm3 = lambda a_, b_, c_, d_: sp.diff(G3[a_][b_][d_], X3[c_]) - sp.diff(G3[a_][b_][c_], X3[d_]) + sum(G3[a_][c_][e_]*G3[e_][b_][d_] - G3[a_][d_][e_]*G3[e_][b_][c_] for e_ in range(n3))
    return [sp.simplify(Rm3(a_, b_, c_, d_)) for a_ in range(n3) for b_ in range(n3) for c_ in range(n3) for d_ in range(n3)]
flat_half = riem_max(sp.diag(1, -Tc**2/(2*s_s**2), -Tc**2/s_s**2))            # dT^2 - (T^2/2) ds_F^2
flat_full = riem_max(sp.diag(1, -Tc**2/s_s**2, -2*Tc**2/s_s**2))              # dT^2 - T^2 ds_F^2
chk("X1  cone dT^2 - (T^2/2) ds_F^2 over the Gaussian (mu, sigma) family is flat; dT^2 - T^2 ds_F^2 is not",
    all(e == 0 for e in flat_half) and any(e != 0 for e in flat_full))
fd = lambda z1, z2: np.sqrt(2)*np.arccosh(1 + abs(z1 - z2)**2/(2*z1.imag*z2.imag))          # Fisher distance, tau = mu/sqrt2 + i sigma
z1, z2 = complex(0.3/np.sqrt(2), 1.1), complex(-1.2/np.sqrt(2), 0.4)
Mr = rng.normal(size=(2, 2)); Mr /= np.sqrt(abs(np.linalg.det(Mr))); Mr = Mr if np.linalg.det(Mr) > 0 else Mr[::-1]
mob = lambda z_: (Mr[0, 0]*z_ + Mr[0, 1])/(Mr[1, 0]*z_ + Mr[1, 1])
chk("X1  Fisher distance is invariant under a random element of SL(2,R)", abs(fd(z1, z2) - fd(mob(z1), mob(z2))) < 1e-10, "d = %.8f" % fd(z1, z2))
eps = 1e-4; zq = complex(mu0/np.sqrt(2), sg0); zq2 = complex((mu0 + 3*eps)/np.sqrt(2), sg0 - 2*eps)
chk("X1  the distance formula reproduces the Fisher quadratic form", abs(fd(zq, zq2)**2 - ((3*eps)**2 + 2*(2*eps)**2)/sg0**2)/eps**2 < 1e-2)
bet = 3.0; Zs = mp.nsum(lambda m: m**-bet, [1, mp.inf]); Zp = mp.fprod(1/(1 - mp.mpf(p)**-bet) for p in primes)
chk("X2  primon gas: sum n^-beta = zeta(beta) = prod_p (1 - p^-beta)^-1 at beta = 3", abs(Zs - mp.zeta(bet)) < 1e-20 and abs(Zp - mp.zeta(bet)) < 1e-6, "zeta(3) = %s" % mp.nstr(mp.zeta(3), 12))
En = np.log(np.arange(1, 7)); rb = np.diag(np.exp(-bet*En)).astype(complex); Emn = np.zeros((6, 6), complex); Emn[1, 4] = 1    # |2><5|
outb = np.diag(np.diag(rb)**(1j*s0))@Emn@np.diag(np.diag(rb)**(-1j*s0))
chk("X2  its modular flow: sigma_s(|m><n|) = (n/m)^{i beta s} |m><n|", abs(outb[1, 4] - (5/2)**(1j*bet*s0)) < 1e-13)
gh = np.array([[2, 1], [1, 1]]); lm = (3 + np.sqrt(5))/2; f1, f2 = (1 + np.sqrt(5))/2, (1 - np.sqrt(5))/2
zc = (f1 + f2)/2 + (f1 - f2)/2*np.exp(1j*0.9); zg = (2*zc + 1)/(zc + 1)
hd = np.arccosh(1 + abs(zc - zg)**2/(2*zc.imag*zg.imag))
chk("X3  closed geodesic of [[2,1],[1,1]] on the modular surface has length 2 ln((3+sqrt5)/2)", abs(hd - 2*np.log(lm)) < 1e-10 and abs(abs(zg - (f1 + f2)/2) - (f1 - f2)/2) < 1e-12, "length = %.8f" % hd)

print("\n%d checks, %d passed, %d failed" % (len(results), sum(results), len(results) - sum(results)))
