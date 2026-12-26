"""Checks for Dialog C2.  Run: python3 dialogC2_checks.py   (NumPy, SciPy, mpmath)"""
import numpy as np
from scipy import integrate
from scipy.linalg import expm, logm
from mpmath import mp, mpf, mpc, pi as mpi, gamma, zeta
mp.dps = 20
rng = np.random.default_rng(1)

print("== A1. complex affinity F(z) = sum p^z q^(1-z) on a random discrete pair")
p = rng.uniform(0.1, 2, 9); q = rng.uniform(0.1, 2, 9)
F = lambda z, p=p, q=q: (p**z*q**(1-z)).sum()
z = 0.37+1.9j; s = 1.9; a, b = 3.2, 0.7; lam = np.log(p/q)
print(" reflection   |F_PQ(z)-F_QP(1-z)| =", abs(F(z)-(q**(1-z)*p**z).sum()), abs(F(z) - (lambda w: (q**w*p**(1-w)).sum())(1-z)))
print(" boundary     |F(is)-sum q e^{is lam}| =", abs(F(1j*s)-(q*np.exp(1j*s*lam)).sum()), "  |F(1+is)-sum p e^{is lam}| =", abs(F(1+1j*s)-(p*np.exp(1j*s*lam)).sum()))
print(" scaling      |F_{aP,bQ}(z) - a^z b^(1-z) F(z)| =", abs(F(z, a*p, b*q) - a**z*b**(1-z)*F(z)))
print(" bound        |F(d+is)| <= F(d):", abs(F(0.37+1.9j)) <= F(0.37))
p2 = rng.uniform(0.1, 2, 5); q2 = rng.uniform(0.1, 2, 5)
print(" independence |F_prod - F1*F2| =", abs(F(z, np.outer(p, p2).ravel(), np.outer(q, q2).ravel()) - F(z)*F(z, p2, q2)))

print("== A2. modular flow: commutative trivial; KMS; qubit rate = 2 x rapidity")
d = 4; X = rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)); rho = X@X.conj().T; rho /= np.trace(rho)
w, V = np.linalg.eigh(rho); powr = lambda c: (V*w**c)@V.conj().T
A = rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)); B = rng.normal(size=(d, d))+1j*rng.normal(size=(d, d))
sig = lambda Bm, c: powr(1j*c)@Bm@powr(-1j*c)            # sigma_c(B) = rho^{ic} B rho^{-ic}
print(" KMS  |tr(rho A sigma_{-i}(B)) - tr(rho B A)| =", abs(np.trace(rho@A@sig(B, -1j)) - np.trace(rho@B@A)))
Dg = np.diag(rng.uniform(0.1, 1, d)); Ad = np.diag(rng.normal(size=d))
print(" commutative: |rho^{is} A rho^{-is} - A| =", np.abs(np.diag(np.diag(Dg)**(1j*s))@Ad@np.diag(np.diag(Dg)**(-1j*s)) - Ad).max())
sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.array([[1, 0], [0, -1]], complex)
t, x3 = 1.3, 0.8                                              # rho = (t + x3 sigma_z)/2, 4-vector (t,0,0,x3)
r2 = 0.5*(t*np.eye(2)+x3*sz); s0 = 0.4
U = np.diag(np.diag(r2)**(1j*s0)); out = U@sx@U.conj().T
ang = np.arctan2(np.trace(out@sy).real, np.trace(out@sx).real)
print(" qubit: rotation angle of sigma_x after modular time s =", ang, "  2*s*artanh(|x|/t) =", 2*s0*np.arctanh(x3/t))

print("== A3. Droplet modular Hamiltonian K = -(1/nu) ln(1 - beta nu D): eta = exp(-K)")
nu, beta, D = 0.5, 1.7, 0.9; print(" ", (1-beta*nu*D)**(1/nu), np.exp(-(-(1/nu)*np.log(1-beta*nu*D))))

print("== B1. dilation U f(y) = lam^d f(lam y) is an isometry of L^{1/d}(0,inf)")
f = lambda y: np.exp(-y)*(1+np.sin(3*y)**2)
for dd in (0.2, 0.5, 0.8):
    n0 = integrate.quad(lambda y: f(y)**(1/dd), 0, np.inf)[0]; n1 = integrate.quad(lambda y: (2.5**dd*f(2.5*y))**(1/dd), 0, np.inf)[0]
    print("  d =", dd, n0, n1)

print("== B2. theta experiment: q(y) = 4 sum_n (2 pi^2 n^4 y^3 - 3 pi n^2 y) exp(-pi n^2 y^2),  p = y q")
n = np.arange(1, 601)[:, None]
def qf(y):
    y = np.atleast_1d(np.asarray(y, float))[None, :]
    return 4*((2*np.pi**2*n**4*y**3 - 3*np.pi*n**2*y)*np.exp(-np.pi*n**2*y**2)).sum(0)
y = np.linspace(0.02, 9.0, 400001); qv = qf(y)
print("  int q = %.12f   int y q = %.12f   min q on grid = %.2e" % (integrate.simpson(qv, x=y), integrate.simpson(y*qv, x=y), qv.min()))
for yy in (0.4, 0.9, 1.7): print("  q(1/y) = %.10e   y^3 q(y) = %.10e" % (qf(1/yy)[0], yy**3*qf(yy)[0]))
xi = lambda s_: mpf(1)/2*s_*(s_-1)*mpi**(-s_/2)*gamma(s_/2)*zeta(s_)
for zz in (0.3+0j, 0.5+5j, 0.8+3j, 0.5+14.134725141734694j, 0.5+21.022039638771555j):
    Fz = integrate.simpson(y**zz*qv, x=y); Xz = complex(2*xi(mpc(zz.real, zz.imag)))
    print("  z=%s  F=% .10f%+.10fi  2xi=% .10f%+.10fi" % (zz, Fz.real, Fz.imag, Xz.real, Xz.imag))

print("== B3. three-outcome symmetric experiment L in {a, 1, 1/a}")
a = 4.0
for m in (0.0, 0.3, 0.7):
    c = (1-m)/(1+a); K = m/(2*c*np.sqrt(a)); Fz = lambda z_: c*a**z_ + c*a*a**(-z_) + m
    z0 = 0.5 + (1j*np.arccos(-K) if K <= 1 else np.arccosh(K)+1j*np.pi)/np.log(a)
    print("  m=%.1f  K=%.4f  F(1/2)=%.4f  zero z0=%s  |F(z0)|=%.1e" % (m, K, Fz(0.5), np.round(z0, 5), abs(Fz(z0))))

print("== B4. zeta as an affinity: sum_n (1/n)^z 1^(1-z), and the Euler factors")
zz = 2.5+1.2j; N = np.arange(1, 2000001)
print("  partial sum:", (N**(-zz)).sum(), "  zeta:", complex(zeta(mpc(zz.real, zz.imag))))
pr = [2, 3, 5, 7, 11, 13]; print("  geometric factor check:", [abs(sum(pp**(-k*zz) for k in range(200)) - 1/(1-pp**(-zz))) for pp in pr][:3])
