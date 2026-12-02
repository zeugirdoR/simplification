qf = DiagonalQuadraticForm(SR,[1,1,1])
Cl.<e1,e2,e3> = CliffordAlgebra(qf)

def build_ga_term(a,b,c,d,e,f,g,h):
    return a + b*e1 + c*e2 + d*e3 + e*e2*e3 + f*e3*e1 + g*e1*e2 + h*e1*e2*e3
#var('alpha,beta1,beta2,beta3,gamma1,gamma2,gamma3,tau')

def my_coefficient_list(A):
    return [A.coefficient([]),
            A.coefficient([0]),
            A.coefficient([1]),
            A.coefficient([2]),
            A.coefficient([1,2]),
            -A.coefficient([0,2]),
            A.coefficient([0,1]),
            A.coefficient([0,1,2])
           ]


def lift(fxn):
    def fxn_aux(ga_term, *args):
        a,b,c,d,e,f,g,h = [fxn(x, *args) for x in my_coefficient_list(ga_term)]
        return build_ga_term(a,b,c,d,e,f,g,h)
    return fxn_aux
simp = lift(Expression.simplify_full)
#simp = lift(Sim(Expression))
#ga_diff = lift(diff)

#expr = 3*theta + (cos(theta)^2 + sin(theta)^2)*e1
# (cos(theta)^2 + sin(theta)^2)*e1 + 3*theta -> 
#simp(expr)
# d/d(theta) ((cos(theta)^2 + sin(theta)^2)*e1 + 3*theta):
#simp(expr),ga_diff(expr,theta)

def to_scalar(t): return t.dense_coefficient_list()[0]
#def norm(t): 
#    expr = sqrt(to_scalar(inner(t, t)))
#    return expr.canonicalize_radical().full_simplify()
def norm(t): # just squaring and adding all coeffs
    return sqrt(sum(map(lambda x: x^2, t.coefficients()))).canonicalize_radical()
def inv(t): return t / to_scalar(t^2)

def restrict(term, grade):
    a,b,c,d,e,f,g,h = my_coefficient_list(term)
    if grade == 0:
        return build_ga_term(a,0,0,0,0,0,0,0)
    elif grade == 1:
        return build_ga_term(0,b,c,d,0,0,0,0)
    elif grade == 2:
        return build_ga_term(0,0,0,0,e,f,g,0)
    elif grade == 3:
        return build_ga_term(0,0,0,0,0,0,0,h)
    return build_ga_term(0,0,0,0,0,0,0,0)

def outer_product(C,D):
    out = 0*e1
    for r in range(4):
        for s in range(4):
            out += restrict(restrict(C,r)*restrict(D,s), r+s)
    return out

def left_contraction(C,D):
    out = 0*e1
    for r in range(4):
        for s in range(4):
            out += restrict(restrict(C,r)*restrict(D,s), s-r)
    return out

def right_contraction(C,D):
    out = 0*e1
    for r in range(4):
        for s in range(4):
            out += restrict(restrict(C,r)*restrict(D,s), r-s)
    return out

def scalar_product(C,D):
    out = 0*e1
    for r in range(4):
        for s in range(4):
            out += restrict(restrict(C,r)*restrict(D,s), 0)
    return out

def get_gij(vector_list):
    n = len(vector_list)
    G = matrix(SR,n,n)
    for i in range(n):
        for j in range(n):
            dotij = scalar_product(vector_list[i],vector_list[j])
            if dotij == 0:
                G[i,j] = SR(0)
            else:
                G[i,j] = SR(dotij.coefficients()[0])
    return G

def skip_i_blade(vector_list,i=None):
    if i == None:
        v_no_i = vector_list
    else:
        v_no_i = vector_list[:i]+vector_list[i+1:]
    A0 = v_no_i[0]
    for a in v_no_i[1:] :
        A0 = outer_product(A0,a)
    return A0
        
def dual_basis(vector_list):
    An_inv = inv(skip_i_blade(vector_list))
    return [(-1)^j*skip_i_blade(vector_list,j)*An_inv for j in range(len(vector_list))]

