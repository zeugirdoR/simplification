import numpy as np, sympy as sp
from scipy import integrate, optimize
rng = np.random.default_rng(0)
print("== 1. sandwich = Pollard/(d(1-d)) ; coin example")
P = np.array([0.99,0.01]); X = np.array([0.,100.])
for d in (0.2,0.5,0.8):
    ket = P**d/d; bra = P**(1-d)/(1-d)
    print(d, (bra*X*ket).sum()*d*(1-d), (bra*X*ket).sum()/(bra*ket).sum())
print("linear pairing d=1/2:", (2*np.sqrt(P)*X).sum(), (2*np.sqrt(P)*X).sum()/(2*np.sqrt(P)).sum())

print("== 2. bra = grad Phi_d(ket), Euler")
u,dl = sp.symbols('u delta', positive=True)
Phi = (dl*u)**(1/dl)/(1-dl)
p = sp.symbols('p', positive=True)
print(sp.simplify(sp.diff(Phi,u).subs(u,p**dl/dl) - p**(1-dl)/(1-dl)))

print("== 3. I = (1-nu)<Pi|Pi> + nu<Pi0|Pi0> - <Pi|Pi0>, chain rule (discrete)")
nu=0.3; K=5; nx=7
eta = rng.uniform(0.1,2,K); pi0 = rng.uniform(0.1,2,K)
pth = rng.dirichlet(np.ones(nx),K); p0 = rng.dirichlet(np.ones(nx))
def I(a,b,nu): return (((1-nu)*a+nu*b-a**(1-nu)*b**nu).sum())/(nu*(1-nu))
br = lambda a: a**(1-nu)/(1-nu); kt = lambda a: a**nu/nu
lhs = I(eta,pi0,nu); rhs = (1-nu)*(br(eta)*kt(eta)).sum()+nu*(br(pi0)*kt(pi0)).sum()-(br(eta)*kt(pi0)).sum()
print(lhs, rhs)
J = I((pth*eta[:,None]).ravel(), (p0[None,:]*pi0[:,None]).ravel(), nu)
D = np.array([I(pth[k],p0,nu) for k in range(K)])
Hh = (pth**(1-nu)*p0**nu).sum(1)
print(J, lhs + (D*eta**(1-nu)*pi0**nu).sum(), (1-nu)*(br(eta)*kt(eta)).sum()+nu*(br(pi0)*kt(pi0)).sum()-(br(eta)*Hh*kt(pi0)).sum())
print("H = 1 - nu(1-nu) D :", np.abs(Hh-(1-nu*(1-nu)*D)).max())

print("== 4. Student-t stationary point with Pollard constraint")
b=0.7; Dv=1.3; pz=0.6
f = lambda e: ((1-nu)*e+nu*pz-e**(1-nu)*pz**nu)/(nu*(1-nu)) + b*Dv*e
r = optimize.minimize_scalar(f,bounds=(1e-9,5),method='bounded',options={'xatol':1e-12})
print(r.x, pz*(1+b*nu*Dv)**(-1/nu), "table-1 form:", pz*(1+b*nu*pz**(-nu)*Dv)**(-1/nu))

print("== 5. product affinity H^n and radial moment")
q1 = rng.dirichlet(np.ones(4)); q2 = rng.dirichlet(np.ones(4))
h1 = (q1**(1-nu)*q2**nu).sum(); 
Q1 = np.einsum('i,j,k->ijk',q1,q1,q1); Q2 = np.einsum('i,j,k->ijk',q2,q2,q2)
print(h1**3, (Q1**(1-nu)*Q2**nu).sum())
for Dm,a in ((4,2.0),(7,2.0),(3,4.0)):
    num = integrate.quad(lambda r: r**(Dm+1)*(1-r*r)**a,0,1)[0]; den = integrate.quad(lambda r: r**(Dm-1)*(1-r*r)**a,0,1)[0]
    print(Dm,a,num/den, Dm/(Dm+2*a+2))
print("beta(cov-match) nu=1/2:", [ (Dm, 2/(2+0.5*(Dm+2)), 4/(Dm+6)) for Dm in (1,4,10)])

print("== 6. profile-shape dependence: E[r^2]/r_H^2, D=4, nu=1/2, profile [1-g(1-exp(-s))]^2, s=s_H x^2")
Dm=4
for eps in (0.999,0.9,0.5,0.1,0.01):
    g = 1/(1-eps); sH = -np.log(eps)
    w = lambda x: max(1-g*(1-np.exp(-sH*x*x)),0.0)**2
    num = integrate.quad(lambda x: x**(Dm+1)*w(x),0,1)[0]; den = integrate.quad(lambda x: x**(Dm-1)*w(x),0,1)[0]
    print(eps, round(num/den,4))
print("pure droplet:", Dm/(Dm+6))

print("== 7. Hessian of F=nu (tN)^(1/nu): signature")
t,x,a,nus = sp.symbols('t x a nu', positive=True)
for name,N in (("gamma=1 Gaussian-location N=exp(-a x^2)", sp.exp(-a*x**2)), ("droplet N=1-a x^2", 1-a*x**2)):
    F = sp.Rational(1,2)*(t*N)**2
    Hm = sp.hessian(F,(t,x)); print(name, " det at nu=1/2:", sp.factor(sp.simplify(Hm.det())))
# general nu, N generic: det sign
Nf = sp.Function('N')(x)
F = nus*(t*Nf)**(1/nus); Hm = sp.hessian(F,(t,x))
print("general nu det:", sp.factor(sp.simplify(Hm.det()/((t*Nf)**(2/nus-2)))))
# null speed at centre for N = 1 - (b nu/2) x^2 (D = x^2/2)
bb = sp.symbols('beta', positive=True)
N = 1-bb*nus*x**2/2; F = nus*(t*N)**(1/nus); Hm = sp.hessian(F,(t,x)).subs(x,0)
print("centre: g_tt, g_xx:", sp.simplify(Hm[0,0]), sp.simplify(Hm[1,1]), " c^2=(dx/dln t)^2:", sp.simplify(-Hm[0,0]*t**2/Hm[1,1]))

print("== 8. Herm(2) cone")
tt,x1,x2,x3 = sp.symbols('t x1 x2 x3', real=True)
rho = sp.Rational(1,2)*sp.Matrix([[tt+x3, x1-sp.I*x2],[x1+sp.I*x2, tt-x3]])
print(sp.expand(rho.det()), rho.trace(), [sp.simplify(e) for e in rho.eigenvals()])
