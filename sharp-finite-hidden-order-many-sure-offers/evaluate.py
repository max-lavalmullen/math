#!/usr/bin/env python3
"""Evaluate the paper's exact finite algebraic formula with decimal arithmetic.
Printed values are high-precision approximations; the proof is in Lean/.
"""
from decimal import Decimal as D, localcontext
import argparse

def evaluate(m: int, precision: int=50):
    if m<0: raise ValueError("m must be a nonnegative integer")
    if m==0:return D(1),None,None
    with localcontext() as ctx:
        ctx.prec=precision+15
        d=D(m)
        def a(j):return D(j)/(D(j)+1)
        def t(j):return D(j)*(2*d-D(j)+1)/(2*(D(j)+1))
        def best(A,B,C,E,F):
            P=B*C;K=A*F+B*E;S=A*C
            z=D(1) if S>=2*P+K else S/(P+(P*P+S*K).sqrt())
            return (A*z-B*z*z)/(C+E*z+F*z*z)
        win=D(-1);wr=None;wl=None
        for r in range(1,m+1):
            ar=a(r);tr=t(r)
            v=best(2*tr,2*tr,d+2,2*(d+1)-d*ar,d*ar)
            if v>win:win,wr,wl=v,r,"diagonal"
            for l in range(r+1):
                al=a(l);tl=t(l)
                v=best(tl+al*tr,al*tr,d+2,d+1+al*(d+2)+al*(d+2-d*ar)/2,al*(d+1+d*ar/2))
                if v>win:win,wr,wl=v,r,l
        ratio=D(1)-win/(d+1)
        ctx.prec=precision
        return +ratio,wr,wl

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("m",type=int,nargs="+");p.add_argument("--precision",type=int,default=50)
    args=p.parse_args()
    if args.precision<10:p.error("precision must be at least 10")
    for m in args.m:
        rho,r,l=evaluate(m,args.precision);print(f"m={m}: rho={rho}; r={r}; branch={l}")
