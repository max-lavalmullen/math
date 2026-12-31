"""Exact finite independent enumerations for the feedback decision theorem."""
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
from fractions import Fraction as Q

def columns(M,B):
    return list(product(range(M),repeat=B))

def ctxscore(table,H):
    return max(len({table[x][b] for x in H})for b in range(len(table[0])))

def formula(N,L,k):
    q,r=divmod(N,L)
    D=L*comb(q,k)+r*comb(q,k-1)
    return Q(2*comb(N,k)-D,k*comb(N,k))

def balanced_table(N,M,B):
    labels=columns(M,B)
    q,r=divmod(N,len(labels))
    return [lab for i,lab in enumerate(labels)for _ in range(q+(i<r))]

def permuted_success(table,H,x,perm):
    # Actual non-oracle feedback picks a codebook; encoder sees only x,b.
    Hp=tuple(perm[j]for j in H)
    b=max(range(len(table[0])),key=lambda b:len({table[j][b]for j in Hp}))
    zp=table[perm[x]][b]
    chosen=min(j for j in Hp if table[j][b]==zp)
    return chosen==perm[x]

def main():
    checks=0;satchecks=0;permutation_checks=0
    for M,B in [(1,1),(2,1),(2,2),(2,3),(3,1),(3,2),(4,1)]:
        labels=columns(M,B);L=len(labels)
        for N in range(2,7):
            sets={k:list(combinations(range(N),k))for k in range(1,N+1)}
            ks=[k for k in sets if k<=2 or M<=2 or (B==2 and k==3)]
            tops={k:0 for k in ks}
            for indexes in combinations_with_replacement(range(L),N):
                tab=[labels[i]for i in indexes]
                for k in ks:
                    v=sum(ctxscore(tab,H)for H in sets[k])
                    tops[k]=max(tops[k],v)
                    checks+=1
            for k in ks:
                v=Q(tops[k],k*comb(N,k))
                if k<=2 or M<=2:
                    assert v==formula(N,L,k),(N,M,B,k,v)
                    assert v>=Q(2,k)-Q(1,k*L**(k-1))
                    if M==2 and k>=2:
                        assert (v==Q(2,k))==(N<=L*(k-1))
                    if k==2:
                        assert (v==1)==(N<=L)
                    if N<=5:
                        table=balanced_table(N,M,B)
                        for H in sets[k]:
                            for x in H:
                                p=list(permutations(range(N)))
                                assert Q(sum(permuted_success(table,H,x,perm)for perm in p),len(p))==v
                                permutation_checks+=len(p)
                if B==2 and k==3 and M>=2:
                    assert (v==1)==(N<=2*(M-1)),(N,M,B,k,v)
                    satchecks+=1
    print('Exact table/context-class evaluations:',checks)
    print('Triple zero-error threshold cases:',satchecks)
    print('Actual incidence/seed evaluations:',permutation_checks)

if __name__=='__main__':main()
