import cypari2
pari=cypari2.Pari()
pari('K = nfinit(x^8 - 205*x^6 + 13940*x^4 - 378225*x^2 + 3404025)')
from sympy import primerange, sqrt_mod, legendre_symbol as leg
def frob(p):
    if p==2: return 3
    l5, l41 = leg(5%p,p) if p!=5 else 0, leg(41%p,p)
    if l5==1 and l41==1:
        s5=sqrt_mod(5,p); s41=sqrt_mod(41,p)
        a=(5+s5)*(41+s5*s41)%p
        if a==0: s5=p-s5; a=(5+s5)*(41+s5*s41)%p
        return 0 if pow(a,(p-1)//2,p)==1 else 1
    return 2 if l5==1 else 3 if l41==1 else 4
bad=0; cnt=[0]*5
for p in primerange(2,20000):
    if p in (5,41): continue
    degs=sorted(int(d) for d in pari(f"[pr.f | pr <- idealprimedec(K, {p})]")) if p<=3 else sorted(int(d) for d in pari(f"[poldegree(f) | f <- factormod(x^8 - 205*x^6 + 13940*x^4 - 378225*x^2 + 3404025, {p})[,1]]"))
    if degs==[1]*8: t=0
    elif degs==[2]*4: t=1
    else:
        assert degs==[4,4], (p,degs)
        t = 2 if pari(f"kronecker(5,{p})")==1 else 3 if pari(f"kronecker(41,{p})")==1 else 4
    c=frob(p); cnt[t]+=1
    if c!=t: bad+=1; print("mismatch",p,c,t)
print("mismatches:",bad," class counts below 20000:",cnt)
