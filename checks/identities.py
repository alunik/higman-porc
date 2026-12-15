"""Independent arithmetic checks for the assembled argument. Run only on Jones."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
from sympy import symbols,expand, factor, Rational, simplify
from functools import lru_cache
import json
m,k,a,al,be=symbols("m k a alpha beta")
B=lambda t:t*(t+1)/2
D,b=2*m+a-k,m+k
Ha=2*m**3+(2*a-4)*m**2+(B(a)-4*a)*m-a**2
La=(3*k**2-(5+2*a)*k)/2
ca=(k**3-5*k**2)/2-a*k**2+(B(a)+2*a)*k
assert not expand(b*B(D)-b**2-D**2+al*b+be*D-Ha+(La-al-2*be)*m-ca-(al-be)*k-be*a)
x=symbols('x')
opt=x**2*(1-x)/2+(1-2*x)**2/(8*(1-x))-Rational(1,16)
print('expanded shifts pass, gap polynomial',factor(opt))
modes=0
for p in (3,5,7,11,17):
    q=F(p)
    @lru_cache(None)
    def GL(n):return F(1)*prod(q**n-q**i for i in range(n))
    def mu(n):return (-1)**n*q**(n*(n-1)//2)
    def Phi(n):return GL(n)/q**(n*n)
    def tri(n):return n*(n+1)//2
    @lru_cache(None)
    def gauss(n,d):return F(1)*prod(q**n-q**i for i in range(d))/GL(d)
    for h,e,c in product(range(10),range(5),range(10)):
        actual=gauss(h,c)*q**(-c*e)
        alt=sum(q**((c-u)*(h-e))*mu(u)*q**(-u*(e+c-u))/(GL(c-u)*GL(u)) for u in range(c+1))
        assert actual==alt
        target=mu(c)*q**(c*(h-e))/GL(c)
        alt=sum(mu(c-u)*gauss(h,c-u)*mu(u)/GL(u) for u in range(c+1))*q**(-c*e)
        assert type(alt) is F and target==alt,(p,h,e,c,target,alt)
    for t,z,delta,s,c in product(range(4),range(3),range(2),range(5),range(6)):
        tau=t+delta-1
        d=t+s
        D=d+delta-1
        e0=t if delta else 1
        h0=t+z+1
        h=h0+t*s+s*(s-1)//2+2*delta*s
        e=e0+delta*s
        target=q**(-s*(t+z)-c*e)*gauss(h,c)/GL(s)
        alt=0
        for u in range(c+1):
            b=c-u
            pre=q**(b*tri(D)-b*b-D*D)/(Phi(b)*Phi(D+1))
            c0=(-1)**u*q**(-tri(u)-u*e0+u*delta*tau-tau*tau+tau*(t+z))/Phi(u)
            alt+=pre*c0*q**(b*(h0-e0-tri(tau)-u)-D*(t+z-2*tau+u*delta))*prod(1-q**(i-D) for i in range(-1,tau))
        assert type(alt) is F and target==alt,(p,h,e,c,target,alt)
        modes+=1
print('single-mark comparisons',modes,'Gaussian and correction tests',5*10*5*10*2)
# Enumerate all scalar maps defining a pair of points or lines up to choice of bases.
def cross(u,v):
    w=[(u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3])%p for i in range(3)]
    d=next((x for x in w if x),0)
    assert d
    return tuple(x*pow(d,-1,p)%p for x in w)
def dot(x,y):return sum(a*b for a,b in zip(x,y))%p
def meet(X,Y,Z,W):return cross(cross(X,Y),cross(Z,W))
for p in range(3,500,2):
    if any(p%i==0 for i in range(2,int(p**.5)+1)):continue
    O,U,V,W=(0,0,1),(1,0,1),(0,1,1),(1,1,1)
    A=meet(O,U,V,W)
    B=meet(O,V,U,W)
    D=meet(A,B,U,V)
    C=meet(W,D,O,V)
    roots=[]
    for z in range(p):
        X=(z,0,1)
        Y=meet(X,D,O,V)
        Q=meet(Y,A,U,W)
        R=meet(O,Q,X,B)
        S=meet(R,A,O,V)
        P=meet(S,D,O,U)
        Z=meet(P,B,O,Q)
        if not dot(Z,cross(C,A)):roots.append(z)
    assert roots==[z for z in range(p) if (z**3-2)%p==0]
    if p<=13:
        pts=[(1,i,j) for i in range(p) for j in range(p)]+[(0,1,i) for i in range(p)]+[(0,0,1)]
        on=0
        for point,line in product(pts,repeat=2):
            # Compute rank of the three Jacobi rows by a determinant with a basis of the two-plane.
            i=next(i for i,x in enumerate(line) if x)
            cols=[]
            for j in range(3):
                if i==j:continue
                v=[0,0,0];v[j]=1;v[i]=-line[j]*pow(line[i],-1,p)%p;cols.append(v)
            dim=int(dot(cross(*cols),point)==0)
            assert dim==int(dot(point,line)==0)
            on+=dim
        assert on==len(pts)*(p+1)
        print('projective rank tests',p,len(pts)**2,'incidences',on)
print('all normalized frames tested for every affine parameter at odd primes below 500')
print('PASS')

