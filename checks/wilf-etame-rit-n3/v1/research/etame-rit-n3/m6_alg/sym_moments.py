import sympy as sp
q=sp.symbols('q', positive=True)
u,v=sp.symbols('u v')
def tri_sum(expr):
    return sp.simplify(sp.summation(sp.summation(expr,(v,0,q-1-u)),(u,0,q-1)))
a,b,c,i,j,k=sp.symbols('a b c i j k')
def sum_X(P):
    # plane i=0: variables (j,k)->(u,v)
    p_i0=sp.expand(P.subs({i:0,j:u,k:v}))
    # plane j=0: variables (i,k)->(u,v)
    p_j0=sp.expand(P.subs({j:0,i:u,k:v}))
    # axis i=j=0, k=u
    p_axis=sp.expand(P.subs({i:0,j:0,k:u}))
    s1=tri_sum(p_i0)
    s2=tri_sum(p_j0)
    saxis=sp.summation(p_axis,(u,0,q-1))
    extra=sp.expand(P.subs({i:1,j:1,k:0}))
    return sp.simplify(s1+s2-saxis+extra)
L=sum_X(a*i+b*j+c*k)
print('L=',sp.factor(L))
Q=sum_X((a*i+b*j+c*k)**2)
C3=sum_X((a*i+b*j+c*k)**3)
print('Q=',sp.factor(Q))
print('C3=',sp.factor(C3))
# also M4 for later
print('M4=',sp.factor(sum_X((a*i+b*j+c*k)**4)))
