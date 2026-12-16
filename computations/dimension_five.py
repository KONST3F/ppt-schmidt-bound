#!/usr/bin/env python3
"""Replay the dimension-five rational cover independently of Lean.

The dimension-five supplement derives the scalar tests from the matrix
hypotheses. This script checks the box subdivisions and terminal tests.
"""
from fractions import Fraction as F
from math import isqrt
from collections import Counter
from functools import cache

D=5
c=F(2,3)
nplus=15
S=10**9
a_opts=[F(a,100) for a in (25,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,50,55,60,65,70)]
def lo(q):
 q=F(q)
 if q<0:
  raise ArithmeticError(f"negative radicand: {q}")
 k=isqrt(S*S*q.numerator//q.denominator)
 return F(k,S)
def hi(q):return lo(q)+F(1,S)

@cache
def primitiveB(a):
 L=1-a*a
 s=lo(1-L/2)
 sh=hi(1-L/2)
 ans=max(F(7,16),hi(4*L+F(15,2))/(2*(1+s)**2))
 N=lambda x: L-2*x+2*x*x
 D=lambda x: L+2*x+2*x*x
 V=lambda x: 4*L/x-F(1,2)+8*x
 K=128
 for i in range(K):
  x=a+(sh-a)*i/K; y=a+(sh-a)*(i+1)/K
  B=max(N(x),N(y))/(3*L)*(1/(1+x)+1/D(x))*hi(max(V(x),V(y)))
  ans=max(ans,B)
 return F(-((-ans.numerator*1000)//ans.denominator),1000)

def f(beta,delta):
 h=delta/5
 return 1-2*beta+2*beta*beta-(1-2*beta)**2*(2*h-h*h)-c

def locate(v,b0,b1,d0,q,x0,x1,out=None):
 fp=f(b0,d0)
 if fp<0:return 'empty'
 m2=25*fp/((1-b1)*(c+lo(c*c+25*fp/15)))
 a=1-q
 t=lo(a)
 xlo=max(x0,v-1+t);xhi=min(x1,v+1-t,hi(m2))
 if xlo>xhi or m2<a:return 'empty'
 d=D; v=int(v); J=d*d+v*v; N=J+2*d; p=(d+v)//2
 u=1-b1/2
 g=(2*b0-b0*b0)*(1-(1-t)/(d*(1+t)))**2
 M=(1+a)/(2*a*t); 
 LHS=(4*u*u*F(J*J,N)-2*J)/d**2
 A=min(F(4),8*u*u*F(J,N)-2)
 def e(l):
  if l==0:return F(0)
  V=max((2-l)/(2*lo(1-l)),1/lo(1-l/2))
  return (V-1)*(4*V*(V+1)-2*A)
 cut=min(q,F(2,3))
 Z=F(0) if cut==0 else p*q*e(cut)/(d*d*cut)
 if q>cut:
  K=16
  for i in range(1,K+1):
   l=cut+(q-cut)*i/K;r=(q-cut)*(K-i+1)/K
   Z=max(Z,(hi(e(l))+hi((p-1)*e(r)))**2/d**2)
 room=LHS+g-Z-F(739,100)*b1*b1*M
 if room<=0:return None
 e=max(F(0),m2-xlo*xlo)
 r=min(hi(e)/d,hi(q/(2*d)))
 if v==1:r=min(r,hi(max(F(0),xhi*xhi-a)/d))
 Jd=hi(M*(1+11*r*r))+(1+F(14,5)*r)*(F(11,10)*q*hi(M)+2*hi(m2)/d/lo(t))**2/(d-2)
 det=2*b1*(F(d,d-2)**(d-2)*Jd-F(d-2,d)**2)
 if det<room: return 'det'
 K=2*d*q-q*q
 x2=max(F(0),xhi*xhi-a)
 w=min(b1*K,(xhi*hi((1-b0)*e)+hi(x2*((2*d-1)*b1+(1-b0)*e)))**2)
 T=F(d) if b0==0 else min(F(d),hi((1-b0)*e/b0))
 C=min(hi(K),xhi*T+hi(x2*(2*d-1+T*T)))
 best=F(10**9)
 ans=None
 for h in a_opts:
  L=1-h*h
  if L<=q:continue
  rho=(L-q)/(2*d)
  o=C/(2*d)
  U=(hi(rho+o*o)+o)**2
  if U>F(1,2):continue
  B=primitiveB(h)
  upper=2*(B*(q+d*rho)+d*U*rho/4)**2*(b1*rho+w/(4*d*d))/(d*rho)**2
  if upper<best:best,ans=upper,h
  if upper<room: return 'first-'+str(h)
 if out is not None:out += [room,det,best,ans,m2,xlo,xhi,T,C,Z]
 return None

def cover(v,b0,b1,d0,q,x0,x1,depth=0,stats=None):
 t=locate(v,b0,b1,d0,q,x0,x1)
 if t is not None:
  stats[(t,depth)]+=1
  return
 if depth>=60:
  out=[];locate(v,b0,b1,d0,q,x0,x1,out)
  raise ArithmeticError('Uncovered', (v,b0,b1,d0,q,x0,x1),out)
 args=[b0,b1,d0,q,x0,x1]
 score=[4*(b1-b0),q-d0,(x1-x0)/4]
 k=max(range(3),key=score.__getitem__)*2
 left=args[:]
 left[k+1]=args[k]=(args[k]+args[k+1])/2
 cover(v,*left,depth+1,stats)
 cover(v,*args,depth+1,stats)

if __name__ == "__main__":
    print({str(a): str(primitiveB(a)) for a in a_opts})
    for v, leaves, depth in [(1, 3329, 33), (3, 5, 3), (5, 1, 0)]:
        stats = Counter()
        cover(v, F(0), F(1,4), F(0), F(14,15), F(0), F(5), stats=stats)
        got = sum(stats.values()), max(dep for _, dep in stats)
        if got != (leaves, depth):
            raise ArithmeticError(
                f"v={v}: expected (leaves, depth) = {(leaves, depth)}, got {got}"
            )
        print(v, *got, dict(sorted((kind, sum(n for (k,_),n in stats.items() if k==kind)) for kind,_ in stats)))

