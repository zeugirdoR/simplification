#!/usr/bin/env python3
"""
dialogC5_simmy.py -- symbolic derivations for Dialog C5, simplified by Simmy.

Each task builds a RAW expression with SymPy by brute force (covariant Hessian, Taylor
coefficients at the centre, Brioschi formula for the Gaussian curvature), hands the raw
string to Simmy (the Rust Two-Part MDL simplifier of this repository, `sim-core` through
`python/sim_rs`), and then checks with SymPy that

    (i)  Simmy's output equals the raw expression        (cancel(raw - simmy) == 0)
    (ii) the raw expression equals the closed form claimed in the paper.

The closed forms are certified separately in bare-kernel Lean 4.36 (`DialogC5.lean`).

Run from anywhere:
    python3 dialogC5_simmy.py
Simmy is looked up at $SIMMY_ROOT, else at the parent directory of this file's directory
(the layout of zeugirdoR/simplification).  Writes dialogC5_simmy_report.json next to itself.
"""
import json, os, sys, time
from pathlib import Path
import sympy as sp

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("SIMMY_ROOT", HERE.parent))
sys.path.insert(0, str(ROOT / "python"))
try:
    from sim_rs import SimSession
except Exception as exc:                                             # pragma: no cover
    sys.exit("Simmy not found (set SIMMY_ROOT to a built checkout of zeugirdoR/simplification): %s" % exc)

REPORT, NFAIL = [], 0


def sstr(e):
    return sp.sstr(e).replace("**", "^")


def simmy(expr, positive=(), steps=2000):
    s = SimSession(include_ant=False)
    for p in positive:
        s.assume(str(p), positive=True)
    t0 = time.time()
    out = s.simplify(sstr(expr), steps=steps, replicas=6, two_part_mdl=False, seed=1)
    return out, time.time() - t0


def parse(out, syms):
    env = {str(v): v for v in syms}
    for k, v in out.dictionary.items():
        env[k.strip()] = sp.sympify(v.replace("^", "**"), locals=env)
    return sp.sympify(out.plain.replace("^", "**"), locals=env)


def task(tid, title, raw, claim, syms, positive=()):
    """Simmy-simplify `raw`; check Simmy == raw and raw == claim exactly."""
    global NFAIL
    out, dt = simmy(raw, positive)
    r1 = sp.cancel(sp.together(parse(out, syms) - raw))
    r2 = sp.cancel(sp.together(raw - claim))
    ok = (r1 == 0) and (r2 == 0)
    NFAIL += (not ok)
    print("[%s] %s  %s" % ("PASS" if ok else "FAIL", tid, title))
    print("        raw: %d chars, MDL %.1f -> %.1f in %.2fs" % (len(sstr(raw)), out.initial_energy, out.final_energy, dt))
    print("        Simmy: %s" % out.plain + ("".join("\n          where %s := %s" % kv for kv in out.dictionary.items())))
    print("        residuals: Simmy - raw = %s ;  raw - claim = %s" % (r1, r2))
    REPORT.append(dict(id=tid, title=title, raw=sstr(raw), raw_chars=len(sstr(raw)), simmy=out.plain, where=out.dictionary,
                       mdl_before=out.initial_energy, mdl_after=out.final_energy, seconds=round(dt, 3), claim=sstr(claim),
                       residual_simmy_raw=str(r1), residual_raw_claim=str(r2), ok=bool(ok)))


def check(tid, title, cond):
    """Exact SymPy check with no Simmy step."""
    global NFAIL
    NFAIL += (not cond)
    print("[%s] %s  %s" % ("PASS" if cond else "FAIL", tid, title))
    REPORT.append(dict(id=tid, title=title, ok=bool(cond), sympy_only=True))


# ----------------------------------------------------------------------------- tools
def brioschi(E, F, G, Ex, Ey, Fx, Fy, Gx, Gy, Eyy, Fxy, Gxx):
    """Gaussian curvature of E dx^2 + 2F dx dy + G dy^2 from its 2-jet (Brioschi formula)."""
    M1 = sp.Matrix([[-Eyy/2 + Fxy - Gxx/2, Ex/2, Fx - Ey/2], [Fy - Gx/2, E, F], [Gy/2, F, G]])
    M2 = sp.Matrix([[0, Ey/2, Gx/2], [Ey/2, E, F], [Gx/2, F, G]])
    return (M1.det(method='berkowitz') - M2.det(method='berkowitz'))/(E*G - F**2)**2


def jets(h, X, at, D=None):
    """the twelve jet entries Brioschi needs, evaluated at `at`"""
    d = D or (lambda f, i: sp.diff(f, X[i]))
    E, F, G = h[0, 0], h[0, 1], h[1, 1]
    lst = (E, F, G, d(E, 0), d(E, 1), d(F, 0), d(F, 1), d(G, 0), d(G, 1), d(d(E, 1), 1), d(d(F, 0), 1), d(d(G, 0), 0))
    return [e.subs(at) for e in lst]


def christoffel(g, X, D=None):
    d = D or (lambda f, i: sp.diff(f, X[i]))
    n = len(X); gi = g.inv()
    return [[[sum(gi[a, e]*(d(g[e, b], c) + d(g[e, c], b) - d(g[b, c], e)) for e in range(n))/2
              for c in range(n)] for b in range(n)] for a in range(n)]


def chess(f, g, X, D=None):
    """covariant Hessian of f for the Levi-Civita connection of g"""
    d = D or (lambda f_, i: sp.diff(f_, X[i]))
    n = len(X); Gam = christoffel(g, X, D)
    return sp.Matrix(n, n, lambda a, b: d(d(f, a), b) - sum(Gam[c][a][b]*d(f, c) for c in range(n)))


def riemann_brute(g, X):
    """R_{abcd} (lowered) by brute force; sectional curvature K(e_a, e_b) = R_{abab}/(g_aa g_bb - g_ab^2)"""
    n = len(X); Gam = christoffel(g, X)
    Rm = [[[[sp.diff(Gam[a][b][d_], X[c]) - sp.diff(Gam[a][b][c], X[d_]) + sum(Gam[a][c][e]*Gam[e][b][d_] - Gam[a][d_][e]*Gam[e][b][c] for e in range(n))
             for d_ in range(n)] for c in range(n)] for b in range(n)] for a in range(n)]
    return [[[[sum(g[a, e]*Rm[e][b][c][d_] for e in range(n)) for d_ in range(n)] for c in range(n)] for b in range(n)] for a in range(n)]


def riemann_at(g, X, at):
    """R_{abcd} (lowered) at the point `at`, assembled from g, dg, ddg there; same convention as riemann_brute"""
    n = len(X); S = lambda e_: sp.sympify(e_).subs(at)
    g0 = g.subs(at); gi = g0.inv()
    d1 = [[[S(sp.diff(g[a_, b], X[c])) for c in range(n)] for b in range(n)] for a_ in range(n)]            # d1[a][b][c] = d_c g_ab
    d2 = [[[[S(sp.diff(g[a_, b], X[c], X[e_])) for e_ in range(n)] for c in range(n)] for b in range(n)] for a_ in range(n)]
    Gl = lambda d_, b, c: (d1[d_][b][c] + d1[d_][c][b] - d1[b][c][d_])/2                                      # Gamma_{d,bc}
    dGl = lambda e_, d_, b, c: (d2[d_][b][c][e_] + d2[d_][c][b][e_] - d2[b][c][d_][e_])/2
    Gam = [[[sum(gi[a_, d_]*Gl(d_, b, c) for d_ in range(n)) for c in range(n)] for b in range(n)] for a_ in range(n)]
    dgi = [[[-sum(gi[a_, p]*d1[p][q][e_]*gi[q, d_] for p in range(n) for q in range(n)) for d_ in range(n)] for a_ in range(n)] for e_ in range(n)]
    dGam = lambda e_, a_, b, c: sum(dgi[e_][a_][d_]*Gl(d_, b, c) + gi[a_, d_]*dGl(e_, d_, b, c) for d_ in range(n))
    Rm = lambda a_, b, c, d_: dGam(c, a_, b, d_) - dGam(d_, a_, b, c) + sum(Gam[a_][c][e_]*Gam[e_][b][d_] - Gam[a_][d_][e_]*Gam[e_][b][c] for e_ in range(n))
    return [[[[sum(g0[a_, e_]*Rm(e_, b, c, d_) for e_ in range(n)) for d_ in range(n)] for c in range(n)] for b in range(n)] for a_ in range(n)]


x, y = sp.symbols('x y', real=True)
nu, gam, a, kap = sp.symbols('nu gamma a kap')
O = {x: 0, y: 0}

# ============================================================================= S1
print("== S1. the Brioschi formula against brute-force Riemann")
gt = sp.Matrix([[2 + x*y + sp.Rational(3, 2)*x**2 - y**3, sp.Rational(1, 3)*x - y**2 + x**2*y], [sp.Rational(1, 3)*x - y**2 + x**2*y, 3 + x - 2*y + x*y**2 + x**4]])
Rl = riemann_brute(gt, (x, y))
pt = {x: sp.Rational(1, 5), y: -sp.Rational(1, 7)}
Kb = (Rl[0][1][0][1]/(gt[0, 0]*gt[1, 1] - gt[0, 1]**2)).subs(pt)
check("S1", "Brioschi(2-jet) = R_1212/det g at a generic point of a generic metric", sp.simplify(brioschi(*jets(gt, (x, y), pt)) - Kb) == 0)
Ra = riemann_at(gt, (x, y), pt)
check("S1b", "the point-wise Riemann assembly agrees with the brute-force one", sp.simplify(Ra[0][1][0][1] - Rl[0][1][0][1].subs(pt)) == 0)

# ============================================================================= S2
print("== S2. general centre theorem, d = 2: generic 4-jet of Phi on a surface of curvature kap")
c30, c21, c12, c03, q40, q31, q22, q13, q04 = sp.symbols('c30 c21 c12 c03 q40 q31 q22 q13 q04')
e = sp.symbols('e1:9')
Phi = (1 + a*(x**2 + y**2)/2 + c30*x**3 + c21*x**2*y + c12*x*y**2 + c03*y**3
       + q40*x**4 + q31*x**3*y + q22*x**2*y**2 + q13*x*y**3 + q04*y**4 + e[4]*x**5 + e[5]*y**5 + e[6]*x**3*y**2)
# normal coordinates: g = delta - (kap/3)(y, -x)(y, -x)^T + arbitrary third-order terms
gN = sp.Matrix([[1 - kap*y**2/3 + e[0]*x**3 + e[1]*y**3, kap*x*y/3 + e[2]*x**2*y], [kap*x*y/3 + e[2]*x**2*y, 1 - kap*x**2/3 + e[3]*x**3 + e[7]*x*y**2]])
hN = chess(Phi, gN, (x, y))/(4*nu*Phi)
J2 = jets(hN, (x, y), O)
JET_NAMES = "E F G Ex Ey Fx Fy Gx Gy Eyy Fxy Gxx".split()
print("        jets of h at the centre: " + ", ".join("%s = %s" % (k, sp.factor(v)) for k, v in zip(JET_NAMES, J2)))
S2_syms = [a, nu, kap, c30, c21, c12, c03, q40, q31, q22, q13, q04] + list(e)
S2_claim = 4*nu*(1 + 2*kap/a) + (nu/a**3)*((2*c21)**2 + (2*c12)**2 - (6*c30)*(2*c12) - (2*c21)*(6*c03))
task("S2", "K_h(centre) = 4 nu (1 + 2 kap/a) + (nu/a^3) sum_m (Phi_12m^2 - Phi_11m Phi_22m)", brioschi(*J2), S2_claim, S2_syms)
LEAN_S2 = [a/(4*nu), 0, a/(4*nu), 3*c30/(2*nu), c21/(2*nu), c21/(2*nu), c12/(2*nu), c12/(2*nu), 3*c03/(2*nu),
           (-3*a*a - 4*a*kap + 12*q22)/(12*nu), (a*kap + 6*q22)/(6*nu), (-3*a*a - 4*a*kap + 12*q22)/(12*nu)]
check("S2c", "the jets equal the arguments of `centre_theorem` in DialogC5.lean", all(sp.simplify(u_ - v_) == 0 for u_, v_ in zip(J2, LEAN_S2)))
# d = 3: generic curvature tensor of the Fisher metric at the centre, generic cubic and quartic part of Phi
z = sp.symbols('z', real=True); X3n = (x, y, z)
r1212, r1313, r2323, r1213, r1223, r1323 = sp.symbols('r1212 r1313 r2323 r1213 r1223 r1323')
RF = {}
def setR(i, j, k, l, v):
    for (p, q, r_, s_, sg_) in ((i, j, k, l, 1), (j, i, k, l, -1), (i, j, l, k, -1), (j, i, l, k, 1), (k, l, i, j, 1), (l, k, i, j, -1), (k, l, j, i, -1), (l, k, j, i, 1)):
        RF[(p, q, r_, s_)] = sg_*v
for (i, j, k, l), v in (((0, 1, 0, 1), r1212), ((0, 2, 0, 2), r1313), ((1, 2, 1, 2), r2323), ((0, 1, 0, 2), r1213), ((0, 1, 1, 2), r1223), ((0, 2, 1, 2), r1323)):
    setR(i, j, k, l, v)
Rf = lambda i, j, k, l: RF.get((i, j, k, l), 0)
g3N = sp.Matrix(3, 3, lambda i, j: (1 if i == j else 0) - sum(Rf(i, k, j, l)*X3n[k]*X3n[l] for k in range(3) for l in range(3))/3)
cub = sp.symbols('k1:11'); qua = sp.symbols('w1:16')
mon3 = [x**i*y**j*z**(3 - i - j) for i in range(4) for j in range(4 - i)]; mon4 = [x**i*y**j*z**(4 - i - j) for i in range(5) for j in range(5 - i)]
Phi3 = 1 + a*(x**2 + y**2 + z**2)/2 + sum(c*m for c, m in zip(cub, mon3)) + sum(c*m for c, m in zip(qua, mon4))
# g = delta + O(x^2), so Gamma^k_ij = Gamma_{k,ij} + O(x^3): enough for the 2-jet of h
Gl3 = lambda k, i, j: (sp.diff(g3N[j, k], X3n[i]) + sp.diff(g3N[i, k], X3n[j]) - sp.diff(g3N[i, j], X3n[k]))/2
O3 = {x: 0, y: 0, z: 0}
h3N = sp.Matrix(3, 3, lambda i, j: (sp.diff(Phi3, X3n[i], X3n[j]) - sum(Gl3(k, i, j)*sp.diff(Phi3, X3n[k]) for k in range(3)))/(4*nu*Phi3))
Rh = riemann_at(h3N, X3n, O3)
P3 = lambda i, j, k: sp.diff(Phi3, X3n[i], X3n[j], X3n[k]).subs(O3)
dl = lambda i, j: 1 if i == j else 0
okd3 = True
for (i, j) in ((0, 1), (0, 2), (1, 2)):
    for (k, l) in ((0, 1), (0, 2), (1, 2)):
        pred = (a**2*(dl(i, k)*dl(j, l) - dl(i, l)*dl(j, k)) + 2*a*Rf(i, j, k, l)
                + sum(P3(i, l, m)*P3(j, k, m) - P3(i, k, m)*P3(j, l, m) for m in range(3))/(4*a))/(4*nu)
        okd3 &= sp.cancel(sp.together(Rh[i][j][k][l] - pred)) == 0
check("S2d", "d = 3, all components: 4 nu R^h_ijkl = a^2 (d_ik d_jl - d_il d_jk) + 2 a R^F_ijkl + (Phi_ilm Phi_jkm - Phi_ikm Phi_jlm)/(4a)", okd3)
check("S2b", "the jets of h do not involve the quartic coefficients except q22, nor any fifth-order or third-order-metric term",
      all(not (sp.simplify(v).free_symbols & set(e)) for v in J2))

# ============================================================================= S3
print("== S3. curvature of a Hessian metric g = Hess(psi) (exponential families): K = Q/4")
g11, g12, g22, t111, t112, t122, t222 = sp.symbols('g11 g12 g22 t111 t112 t122 t222')
u = sp.symbols('u40 u31 u22 u13 u04 u50 u05')
psi = (g11*x**2/2 + g12*x*y + g22*y**2/2 + t111*x**3/6 + t112*x**2*y/2 + t122*x*y**2/2 + t222*y**3/6
       + u[0]*x**4 + u[1]*x**3*y + u[2]*x**2*y**2 + u[3]*x*y**3 + u[4]*y**4 + u[5]*x**5 + u[6]*y**5)
gH = sp.hessian(psi, (x, y))
det = g11*g22 - g12**2
ginv = sp.Matrix([[g22, -g12], [-g12, g11]])/det
T = {(0, 0): (t111, t112), (0, 1): (t112, t122), (1, 1): (t122, t222)}
def Qform(T, ginv, det):
    """Q = g^{mn}(T_12m T_12n - T_11m T_22n)/det g  (equals sum_m (T_12m^2 - T_11m T_22m) in an orthonormal frame)"""
    return sum(ginv[m, n]*(T[(0, 1)][m]*T[(0, 1)][n] - T[(0, 0)][m]*T[(1, 1)][n]) for m in range(2) for n in range(2))/det
S3_claim = Qform(T, ginv, det)/4
task("S3", "K = (1/4) g^{mn}(T_12m T_12n - T_11m T_22n)/det g, fourth derivatives cancel", brioschi(*jets(gH, (x, y), O)), S3_claim,
     [g11, g12, g22, t111, t112, t122, t222] + list(u))

# ============================================================================= S4
print("== S4. third derivative of the affinity in normal coordinates: sym nabla^3 H = -nu(1-nu)(1-2nu) T/2")
q1, q2, q3 = sp.symbols('q1 q2 q3', positive=True)
mons = [x, y, x**2, x*y, y**2]                                       # cubic terms of u_i drop out of d^3 H because sum_i q_i u_i = 0
A = sp.symbols('A1:6'); B = sp.symbols('B1:6')
u1 = sum(c*m for c, m in zip(A, mons)); u2 = sum(c*m for c, m in zip(B, mons))
u3 = -(q1*u1 + q2*u2)/q3                                              # so that sum_i q_i u_i = 0: p_i = q_i (1 + u_i) is a model through q
US, QS, X2 = (u1, u2, u3), (q1, q2, q3), (x, y)
gFm = sp.Matrix(2, 2, lambda i, j: sum(q*sp.diff(uu, X2[i])*sp.diff(uu, X2[j])/(1 + uu) for q, uu in zip(QS, US)))    # Fisher metric, exact
f3 = lambda w: 1 + (1 - nu)*w - nu*(1 - nu)*w**2/2 + nu*(1 - nu)*(1 + nu)*w**3/6    # (1+w)^(1-nu) to third order
Haff = sum(q*f3(uu) for q, uu in zip(QS, US))
gF0 = gFm.subs(O)
dg0 = [[[sp.diff(gFm[i, j], X2[k]).subs(O) for k in range(2)] for j in range(2)] for i in range(2)]                    # d_k g_ij at the centre
Gl0 = lambda i, j, k: (dg0[j][k][i] + dg0[i][k][j] - dg0[i][j][k])/2                                                  # Gamma_{ij,k} at the centre
H2 = sp.Matrix(2, 2, lambda i, j: sp.diff(Haff, X2[i], X2[j]).subs(O))
check("S4a", "Hess H(centre) = -nu(1-nu) g_F in arbitrary coordinates", (H2 + nu*(1 - nu)*gF0).applyfunc(sp.expand) == sp.zeros(2, 2))
okS4 = True; S4_raw = None
for (i, j, k) in ((0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)):
    # sym nabla^3 H = H_ijk - Gamma^m_jk H_im - Gamma^m_ij H_mk - Gamma^m_ik H_jm, and H_im = -nu(1-nu) g_im by S4a
    n3 = sp.diff(Haff, X2[i], X2[j], X2[k]).subs(O) + nu*(1 - nu)*(Gl0(j, k, i) + Gl0(i, j, k) + Gl0(i, k, j))
    Tijk = sum(q*sp.diff(uu, X2[i]).subs(O)*sp.diff(uu, X2[j]).subs(O)*sp.diff(uu, X2[k]).subs(O) for q, uu in zip(QS, US))
    okS4 &= sp.expand(sp.cancel(sp.together(n3 + nu*(1 - nu)*(1 - 2*nu)*Tijk/2))) == 0
    if (i, j, k) == (0, 0, 1): S4_raw, S4_claim = n3, -nu*(1 - nu)*(1 - 2*nu)*Tijk/2
check("S4b", "all four components of sym nabla^3 H equal -nu(1-nu)(1-2nu) T_ijk/2 (generic 3-outcome model, generic coordinates)", okS4)
task("S4c", "component (1,1,2) of nabla^3 H through Simmy", S4_raw, S4_claim, [nu, q1, q2, q3] + list(A) + list(B), positive=(q1, q2, q3))

# ============================================================================= S5
print("== S5. Gaussian location-scale N(mu, sigma^2 I_n): Fisher curvature and K_h(centre) by brute force")
mu, sg, n = sp.symbols('mu sigma n', positive=True)
gG = sp.Matrix([[1/sg**2, 0], [0, 2*n/sg**2]])
task("S5a", "Fisher metric (dmu^2 + 2n dsigma^2)/sigma^2 has curvature -1/(2n)", brioschi(*jets(gG, (mu, sg), {})), -1/(2*n), [sg, n], positive=(sg, n))
den = (1 - nu) + nu*sg**2
HG = (sg**nu/sp.sqrt(den))**n*sp.exp(-nu*(1 - nu)*mu**2/(2*den))
PhiG = (1 - gam*(1 - HG))**(-1/(1 - nu))
hG = chess(PhiG, gG, (mu, sg))/(4*nu*PhiG)
C = {mu: 0, sg: 1}
JG = [sp.simplify(v) for v in jets(hG, (mu, sg), C)]
print("        jets of h at the centre: " + ", ".join("%s = %s" % (k, sp.factor(v)) for k, v in zip(JET_NAMES, JG)))
S5_claim = 4*nu - (8 + (1 - 2*nu)**2)/(2*n*gam)
task("S5b", "K_h(centre) = 4 nu - (8 + (1-2nu)^2)/(2 n gamma) in the (mu_1, sigma) plane, symbolic n, nu, gamma", brioschi(*JG), S5_claim, [nu, gam, n], positive=(n, gam))
LEAN_S5 = [gam/4, 0, gam*n/2, 0, -(gam*(2*nu + 1))/4, -(gam*(2*nu - 1))/4, 0, 0, -(2*gam*n*nu),
           -(gam*(2*gam*n*nu*nu - 2*gam*n*nu - 2*n*nu*nu + 2*n*nu - 8*nu*nu - 2*nu - 3))/4,
           -(gam*(2*gam*n*nu*nu - 4*gam*n*nu - 2*n*nu*nu + 2*n*nu - 8*nu*nu + 4*nu + 1))/4,
           -(gam*nu*(gam*n*nu - gam*n - n*nu + n - 4*nu + 2))/2]
check("S5e", "the jets equal the arguments of `gauss_centre_direct` in DialogC5.lean", all(sp.simplify(u_ - v_) == 0 for u_, v_ in zip(JG, LEAN_S5)))
check("S5c", "h(centre) = (gamma/4) g_Fisher", sp.simplify(JG[0] - gam/4) == 0 and JG[1] == 0 and sp.simplify(JG[2] - gam*2*n/4) == 0)
# transverse plane (mu_1, mu_2) for n >= 2, by brute-force 3D Riemann tensor at the centre with symbolic nu, gamma, n
mu2 = sp.symbols('mu2', real=True)
g3 = sp.diag(1/sg**2, 1/sg**2, 2*n/sg**2)
H3 = (sg**nu/sp.sqrt(den))**n*sp.exp(-nu*(1 - nu)*(mu**2 + mu2**2)/(2*den))
Phi3 = (1 - gam*(1 - H3))**(-1/(1 - nu))
h3 = chess(Phi3, g3, (mu, mu2, sg))/(4*nu*Phi3)
# only the 2-jet of h at the centre matters: replace h by its second-order Taylor polynomial before the Riemann computation
C3 = {mu: 0, mu2: 0, sg: 1}; X3 = (mu, mu2, sg); dX = (mu, mu2, sg - 1)
h3T = sp.Matrix(3, 3, lambda i, j: sp.simplify(h3[i, j].subs(C3)) + sum(sp.simplify(sp.diff(h3[i, j], X3[k]).subs(C3))*dX[k] for k in range(3))
                + sum(sp.simplify(sp.diff(h3[i, j], X3[k], X3[l]).subs(C3))*dX[k]*dX[l] for k in range(3) for l in range(3))/2)
R3 = riemann_at(h3T, X3, C3); h0 = h3T.subs(C3)
K12 = sp.simplify((R3[0][1][0][1]/(h0[0, 0]*h0[1, 1] - h0[0, 1]**2)).subs(C3))
K13 = sp.simplify((R3[0][2][0][2]/(h0[0, 0]*h0[2, 2] - h0[0, 2]**2)).subs(C3))
check("S5d", "3D brute force: K_h(mu1, mu2) = K_h(mu1, sigma) = 4 nu - (8 + (1-2nu)^2)/(2 n gamma), and R_1213 = R_1223 = 0",
      sp.simplify(K12 - S5_claim) == 0 and sp.simplify(K13 - S5_claim) == 0 and sp.simplify(R3[0][1][0][2].subs(C3)) == 0 and sp.simplify(R3[0][1][1][2].subs(C3)) == 0)

# ============================================================================= S6
print("== S6. gamma family (shape alpha, rate beta); polygammas psi_j(alpha) as indeterminates p_j")
al, be = sp.symbols('alpha beta', positive=True)
p1, p2, p3, p4, p5 = sp.symbols('p1 p2 p3 p4 p5')
PG = {p1: p2, p2: p3, p3: p4, p4: p5}
def Dg(f, i):                                                         # d/dalpha with the chain rule p_j -> p_{j+1}; d/dbeta
    if i == 0:
        return sp.diff(f, al) + sum(sp.diff(f, pj)*pn for pj, pn in PG.items())
    return sp.diff(f, be)
# (a) Fisher metric and skewness from the log-likelihood, with E[x] = alpha/beta, E[ln x] = psi(alpha) - ln beta, E over y = beta x ~ Gamma(alpha, 1)
xx = sp.symbols('xx', positive=True)
ell = al*sp.log(be) + (al - 1)*sp.log(xx) - be*xx - sp.loggamma(al)
gGam = sp.Matrix([[p1, -1/be], [-1/be, al/be**2]])
hess_ell = sp.hessian(ell, (al, be))                                  # does not depend on x except through nothing: constants
check("S6a", "Fisher metric of the gamma family = -Hess(log-likelihood) = [[psi_1, -1/beta], [-1/beta, alpha/beta^2]]",
      sp.simplify(-hess_ell.subs(sp.polygamma(1, al), p1) - gGam) == sp.zeros(2, 2))
# skewness T_abc = E[l_a l_b l_c] = third derivatives of the log-normaliser in natural parameters (alpha, -beta)
lognorm = sp.loggamma(al) - al*sp.log(be)
sgn = lambda idx: (-1)**sum(idx)                                      # each beta index carries d eta_2/d beta = -1 twice over: (-1)^k from d/d eta_2 = -d/d beta, times (-1)^k from the tensor law
Tg = {}
for idx in ((0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)):
    d3 = lognorm
    for i in idx: d3 = sp.diff(d3, (al, be)[i])
    Tg[idx] = sp.simplify(d3.subs(sp.polygamma(2, al), p2))           # the two signs cancel: T_abc = d_a d_b d_c (log-normaliser) in (alpha, beta)
check("S6b", "skewness tensor: T_aaa = psi_2, T_aab = 0, T_abb = 1/beta^2, T_bbb = -2 alpha/beta^3",
      Tg[(0, 0, 0)] == p2 and Tg[(0, 0, 1)] == 0 and sp.simplify(Tg[(0, 1, 1)] - 1/be**2) == 0 and sp.simplify(Tg[(1, 1, 1)] + 2*al/be**3) == 0)
KF_gamma = (p1 + al*p2)/(4*(al*p1 - 1)**2)
task("S6c", "Fisher curvature K_F = (psi_1 + alpha psi_2)/(4 (alpha psi_1 - 1)^2)", brioschi(*jets(gGam, (al, be), {}, Dg)), KF_gamma, [al, be, p1, p2, p3], positive=(al, be, p1))
detg = gGam.det(); ginvg = gGam.inv()
Tgd = {(0, 0): (Tg[(0, 0, 0)], Tg[(0, 0, 1)]), (0, 1): (Tg[(0, 0, 1)], Tg[(0, 1, 1)]), (1, 1): (Tg[(0, 1, 1)], Tg[(1, 1, 1)])}
task("S6d", "skewness invariant Q = 4 K_F (exponential family)", Qform(Tgd, ginvg, detg), 4*KF_gamma, [al, be, p1, p2], positive=(al, be, p1))
# (b) the affinity H = int p_theta^(1-nu) p_0^nu and K_h at the centre by brute force
al0, be0 = sp.symbols('alpha0 beta0', positive=True)
alb = (1 - nu)*al + nu*al0; beb = (1 - nu)*be + nu*be0
lnH = sp.loggamma(alb) - (1 - nu)*sp.loggamma(al) - nu*sp.loggamma(al0) + al*(1 - nu)*sp.log(be) + al0*nu*sp.log(be0) - alb*sp.log(beb)
Hgam = sp.exp(lnH); Phigam = (1 - gam*(1 - Hgam))**(-1/(1 - nu))
# Fisher metric as an explicit function (polygamma(1, alpha)), ordinary derivatives, then substitute the centre and name the polygammas
gGam_f = sp.Matrix([[sp.polygamma(1, al), -1/be], [-1/be, al/be**2]])
hgam = chess(Phigam, gGam_f, (al, be))/(4*nu*Phigam)
Cg = {al: al0, be: be0}
def at_centre(expr):
    v = expr.subs(Cg)
    # arguments such as alpha0*(1 - nu) + alpha0*nu must be collapsed to alpha0 before the polygammas can be named
    v = v.replace(lambda t: isinstance(t, (sp.polygamma, sp.loggamma)), lambda t: t.func(*[sp.simplify(sp.expand(w)) for w in t.args]))
    v = v.subs({sp.polygamma(j, al0): pj for j, pj in ((1, p1), (2, p2), (3, p3), (4, p4), (5, p5))})
    return sp.simplify(v)
Jg = [at_centre(v) for v in jets(hgam, (al, be), {})]
leftover = set().union(*[v.atoms(sp.polygamma, sp.loggamma) for v in Jg])
print("        jets of h at the centre: " + ", ".join("%s = %s" % (k, sp.factor(v)) for k, v in zip(JET_NAMES, Jg)))
check("S6e", "the centre jets of h involve only psi_1..psi_3 of alpha0 (digammas and log-gammas cancel)", not leftover)
S6_claim = 4*nu + (8 + (1 - 2*nu)**2)*(p1 + al0*p2)/(4*gam*(al0*p1 - 1)**2)
task("S6f", "K_h(centre) = 4 nu + (8 + (1-2nu)^2) K_F/gamma, brute force with symbolic nu, gamma, alpha0, beta0", brioschi(*Jg), S6_claim,
     [nu, gam, al0, be0, p1, p2, p3, p4, p5], positive=(al0, be0, p1, gam))
bq = 1/be0; Dq = 1/(al0*p1 - 1)
big1 = (2*al0*al0*gam*nu*p1*p1 - 2*al0*al0*gam*p1*p1 - 2*al0*al0*nu*p1*p1 + 2*al0*al0*p1*p1 + 2*al0*gam*nu*p1 - 6*al0*gam*p1
        - 2*al0*nu*p1 + 2*al0*p1 + al0*p2 - 4*gam*nu + 8*gam + 4*nu - 4)
big2 = (2*al0*al0*gam*nu*p1*p1 - 4*al0*al0*gam*p1*p1 - 2*al0*al0*nu*p1*p1 + 2*al0*al0*p1*p1 + 2*al0*gam*nu*p1 - 2*al0*gam*p1
        - 2*al0*nu*p1 + 2*al0*p1 - 4*gam*nu + 6*gam + 4*nu - p1 - 4)
LEAN_S6 = [2*gam*p1, -(2*gam*bq), 2*al0*gam*(bq*bq), -(gam*p2*(2*nu - 3)), 0, 0, -(gam*(2*nu - 3)*(bq*bq)), -(gam*(2*nu - 3)*(bq*bq)),
           2*al0*gam*(2*nu - 3)*(bq*bq*bq), -(gam*nu*big1*(bq*bq)*Dq), -(gam*nu*big2*(bq*bq)*Dq), -(gam*nu*big1*(bq*bq)*Dq)]
check("S6h", "8 x the jets equal the arguments of `gamma_centre_direct` in DialogC5.lean (b = 1/beta0, D = 1/(alpha0 psi_1 - 1))",
      all(sp.simplify(8*u_ - v_) == 0 for u_, v_ in zip(Jg, LEAN_S6)))
check("S6g", "h(centre) = (gamma/4) g_Fisher for the gamma family", all(sp.simplify(Jg[i] - gam*v/4) == 0 for i, v in ((0, p1), (1, -1/be0), (2, al0/be0**2))))

# ============================================================================= S7
print("== S7. signature at gamma = 1: asymptotic determinants and the nu = 1/2 polynomial")
m_, w_ = sp.symbols('m w', positive=True)
psiG = (n/(1 - nu))*(sp.log(den)/2 - nu*sp.log(sg)) + nu*mu**2/(2*den)       # ln Phi at gamma = 1
dps = sp.Matrix([sp.diff(psiG, mu), sp.diff(psiG, sg)])
AG = (chess(psiG, gG, (mu, sg)) + dps*dps.T).applyfunc(lambda t: sp.cancel(sp.together(t)))    # = 4 nu h at gamma = 1: rational in mu, sigma
kappa = n*nu/(1 - nu); qq = nu**2*m_**2/(1 - nu)**2
# sigma -> 0 with mu = m/sigma: every entry of sigma^2 A has a finite limit
L0 = (sg**2*AG).subs(mu, m_/sg).applyfunc(lambda t: sp.cancel(sp.together(t)).subs(sg, 0))
S7_claim0 = qq*(2*kappa - 1) + (kappa + qq)*((kappa + qq)**2 - 2*qq)/(2*n)
task("S7a", "sigma -> 0 at fixed m = mu sigma: sigma^4 det(4 nu h) -> q(2k-1) + (k+q)((k+q)^2 - 2q)/(2n), k = n nu/(1-nu), q = (nu m/(1-nu))^2",
     L0[0, 0]*L0[1, 1] - L0[0, 1]**2, S7_claim0, [n, nu, m_], positive=(n, m_))
check("S7a2", "limit entries: (k+q)/(2n) + q, sqrt(q)(1-k-q), (k+q)^2 - 2q",
      sp.simplify(L0[0, 0] - ((kappa + qq)/(2*n) + qq)) == 0 and sp.simplify(L0[0, 1]**2 - qq*(1 - kappa - qq)**2) == 0 and sp.simplify(L0[1, 1] - ((kappa + qq)**2 - 2*qq)) == 0)
sv = sp.symbols('s', positive=True)                                           # s = 1/sigma -> 0, mu = m sigma
Li = (sg**2*AG).subs(mu, m_*sg).subs(sg, 1/sv).applyfunc(lambda t: sp.cancel(sp.together(t)).subs(sv, 0))
S7_claimI = (n - w_)**2/2 + 2*n*w_ + (w_/(2*n))*(2*w_ + (n - w_)**2)
task("S7b", "sigma -> infinity at fixed m = mu/sigma: sigma^4 det(4 nu h) -> (n-w)^2/2 + 2nw + (w/2n)(2w + (n-w)^2) > 0, w = m^2",
     (Li[0, 0]*Li[1, 1] - Li[0, 1]**2).subs(m_, sp.sqrt(w_)), S7_claimI, [n, w_], positive=(n, w_))
Aperp = sp.cancel(sp.together(sp.diff(psiG, mu)/mu - sp.diff(psiG, sg)/(2*n*sg)))    # transverse entry of 4 nu h (n >= 2), no dpsi dpsi term
S7_perp = nu*(sg**2 + 1)/(2*sg**2*den) + nu**2*mu**2/(2*n*den**2)
check("S7c", "transverse entry of 4 nu h at gamma = 1 is nu(sigma^2+1)/(2 sigma^2 D) + nu^2 mu^2/(2 n D^2) > 0", sp.simplify(Aperp - S7_perp) == 0)
# nu = 1/2, gamma = 1, every n >= 1: det(4 nu h) = P/Q with Q > 0 and
#   P = M S^3 (M^2 - (n-2) S M + 3 n^2 S^2) + n^2 (S+1)^4 (n (S-1)^2 + 4 S) + Rem,   M = mu^2, S = sigma^2,
# where the quadratic in M has negative discriminant (n-2)^2 - 12 n^2 and Rem has non-negative coefficients for n >= 1.
n1, Mq, Sq = sp.symbols('n1 M S', positive=True)
AH = AG.subs(nu, sp.Rational(1, 2)).applyfunc(lambda t: sp.factor(sp.cancel(sp.together(t))))
numd, dend = sp.fraction(sp.factor(sp.cancel(sp.together(AH[0, 0]*AH[1, 1] - AH[0, 1]**2))))
P = sp.expand(numd.subs({mu: sp.sqrt(Mq), sg: sp.sqrt(Sq)}))
Rem = sp.expand(P - Mq*Sq**3*(Mq**2 - (n - 2)*Sq*Mq + 3*n**2*Sq**2) - n**2*(Sq + 1)**4*(n*(Sq - 1)**2 + 4*Sq))
S7_rem = Mq*Sq*(2*n*Mq*Sq**2 + (3*n - 2)*Mq*Sq + 4*n*(n + 2)*Sq**3 + 6*n*(n + 2)*Sq**2 + 12*n**2*Sq + n*(7*n - 4))
check("S7d", "nu = 1/2, gamma = 1: numerator of det(4 nu h) = M S^3 (M^2 - (n-2) S M + 3 n^2 S^2) + n^2 (S+1)^4 (n (S-1)^2 + 4S) + Rem, Rem >= 0 for n >= 1",
      sp.expand(Rem - S7_rem) == 0 and all(c > 0 for c in sp.Poly(sp.expand(S7_rem.subs(n, 1 + n1)), Mq, Sq, n1).coeffs()))
LEAN_P = (Mq**3*Sq**3 + Mq**2*((2 - n)*Sq**4 + 2*n*Sq**3 + (3*n - 2)*Sq**2)
          + Mq*(3*n*n*Sq**5 + 4*n*(n + 2)*Sq**4 + 6*n*(n + 2)*Sq**3 + 12*n*n*Sq**2 + n*(7*n - 4)*Sq)
          + n*n*(n*Sq**6 + 2*(n + 2)*Sq**5 - (n - 16)*Sq**4 - 4*(n - 6)*Sq**3 - (n - 16)*Sq**2 + 2*(n + 2)*Sq + n))
check("S7f", "the numerator equals `Pnum` of DialogC5.lean", sp.expand(P - LEAN_P) == 0)
check("S7e", "denominator of det(4 nu h) at nu = 1/2 is n sigma^4 (sigma^2+1)^6 up to a positive constant; (mu,mu) entry has positive coefficients",
      sp.simplify(dend/(n*sg**4*(sg**2 + 1)**6)).is_positive is True and all(c > 0 for c in sp.Poly(sp.fraction(AH[0, 0])[0], mu, sg, n).coeffs()))

# ============================================================================= S9
print("== S9. the slice curvature on the whole half-plane for n = 1, nu = 1/2, gamma = 1 (a larger job for Simmy)")
h1 = (AH.subs(n, 1)/2).applyfunc(lambda t: sp.cancel(sp.together(t)))          # h = (4 nu h)/(4 nu) at nu = 1/2
S9_raw = brioschi(*jets(h1, (mu, sg), {}))
S9_num = (4*mu**6*sg**6 + 11*mu**4*sg**12 + 12*mu**4*sg**10 - 6*mu**4*sg**8 - 4*mu**4*sg**6 + 3*mu**4*sg**4 + 6*mu**2*sg**14 + 24*mu**2*sg**12
          + 42*mu**2*sg**10 + 48*mu**2*sg**8 + 42*mu**2*sg**6 + 24*mu**2*sg**4 + 6*mu**2*sg**2 + (sg**2 + 1)**8)
S9_den = LEAN_P.subs({n: 1, Mq: mu**2, Sq: sg**2})
S9_claim = -2*(sg**2 + 1)**4*S9_num/S9_den**2
task("S9a", "K_h(mu, sigma) = -2 (1+sigma^2)^4 A(mu, sigma)/P(mu, sigma)^2 with P the determinant numerator of S7", S9_raw, S9_claim, [mu, sg], positive=(mu, sg))
check("S9b", "on the scale axis mu = 0 the slice curvature is exactly -2, the value at the centre", sp.simplify(S9_claim.subs(mu, 0) + 2) == 0)

# ============================================================================= S8
print("== S8. consequences at the centre (algebra only; d = n + 1, u = 4(1-nu)F)")
d_, K_ = sp.symbols('d K')
Ru = d_*(4*nu*d_ - (d_ - 1)*(K_ + 1)); rho = d_*(d_ - 1)*(K_ + 1 - 4*nu)/2; pr = (d_ - 1)*((K_ + 1)*(2 - d_)/2 + 2*nu*(d_ - 1))
check("S8a", "trace identity: (d-1) R = -2 (rho - d p)", sp.simplify((d_ - 1)*Ru + 2*(rho - d_*pr)) == 0)
Kg = 4*nu - (8 + (1 - 2*nu)**2)/(2*n*gam)
task("S8b", "Gaussian location-scale: R u = (n+1)(4 nu - n + (8 + (1-2nu)^2)/(2 gamma))", Ru.subs({d_: n + 1, K_: Kg}),
     (n + 1)*(4*nu - n + (8 + (1 - 2*nu)**2)/(2*gam)), [n, nu, gam], positive=(n, gam))
half = sp.Rational(1, 2)
task("S8c", "1+3 (n = 2), nu = 1/2: R u = 12/gamma", Ru.subs({d_: 3, K_: Kg.subs({n: 2, nu: half}), nu: half}), 12/gam, [gam], positive=(gam,))
task("S8d", "1+3, nu = 1/2: rho u = 3(1 - 2/gamma)", rho.subs({d_: 3, K_: Kg.subs({n: 2, nu: half}), nu: half}), 3*(1 - 2/gam), [gam], positive=(gam,))
task("S8e", "1+3, nu = 1/2: p u = 1 + 2/gamma", pr.subs({d_: 3, K_: Kg.subs({n: 2, nu: half}), nu: half}), 1 + 2/gam, [gam], positive=(gam,))
check("S8f", "Einstein at the centre (rho + p = 0) iff K = 2 nu - 1", sp.simplify((rho + pr) - (d_ - 1)*(K_ + 1 - 2*nu)) == 0)

# ============================================================================= L
print("== L. bare-kernel Lean 4.36 certificate DialogC5.lean")
import re, subprocess
LEAN = ROOT / ".toolchain" / "lean4" / "bin" / "lean"
if LEAN.exists() and (HERE / "DialogC5.lean").exists():
    pr = subprocess.run([str(LEAN), str(HERE / "DialogC5.lean")], capture_output=True, text=True)
    lout = pr.stdout + pr.stderr
    nthm = len(re.findall(r"^theorem ", (HERE / "DialogC5.lean").read_text(), flags=re.M))
    ver = subprocess.run([str(LEAN), "--version"], capture_output=True, text=True).stdout.strip()
    print("        " + ver)
    for ln in lout.strip().splitlines(): print("        " + ln)
    check("L1", "DialogC5.lean compiles: %d theorems, no error, no warning, no sorry" % nthm,
          pr.returncode == 0 and "error" not in lout and "warning" not in lout and "sorry" not in lout)
    axs = set(re.findall(r"depends on axioms: \[([^\]]*)\]", lout))
    check("L2", "axioms used are exactly propext, Classical.choice, Quot.sound", axs == {"propext, Classical.choice, Quot.sound"})
else:
    print("        Lean toolchain or DialogC5.lean not found; step skipped")

print("\n%d items, %d passed, %d failed" % (len(REPORT), len(REPORT) - NFAIL, NFAIL))
(HERE / "dialogC5_simmy_report.json").write_text(json.dumps(REPORT, indent=1) + "\n")
print("report written to", HERE / "dialogC5_simmy_report.json")
sys.exit(1 if NFAIL else 0)
