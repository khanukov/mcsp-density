"""Build bounded fan-in circuits for every output address, without an AG oracle."""
from itertools import combinations, product
from collections import Counter
from math import isqrt

MOD = {2:7,3:11,4:19,5:37,6:67,8:283}


def mul(a,b,n):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a >> n:
            a ^= MOD[n]
    return v


def horner(coeff, x, n):
    v = 0
    for a in reversed(coeff):
        v = mul(v,x,n)^a
    return v


def output(n, m, coeff, address):
    x,t = divmod(address,m)
    return mul(1<<t,horner(coeff,x,n),n)&1


class Builder:
    # Each wire is a bit-packed truth table. Only inputs, constants and
    # previously emitted binary or unary Boolean gates may be used.
    def __init__(self,n):
        self.n = n
        self.count = Counter()
        self.mask = (1 << (1<<n))-1
        self.wires = [0,self.mask]+[sum(((x>>i)&1)<<x for x in range(1<<n)) for i in range(n)]

    def gate(self,op,i,j=0):
        a,b = self.wires[i],self.wires[j]
        self.wires.append({"AND":a&b,"OR":a|b,"NOT":a^self.mask}[op])
        self.count[op]+=1
        return len(self.wires)-1

    def xor(self,a,b):
        return self.gate("AND",self.gate("OR",a,b),self.gate("NOT",self.gate("AND",a,b)))

    def parity(self,items):
        items=list(items)
        if not items:
            return 0
        a,*tail=items
        for b in tail:
            a=self.xor(a,b)
        return a

    def matrix(self,rows,z):
        h=max(1,len(rows).bit_length()-1)
        picks=[[] for _ in rows]
        before=sum(self.count.values())
        for start in range(0,len(z),h):
            block=z[start:start+h]
            lookup=[0]
            for bit in block:
                lookup += [self.xor(p,bit) for p in lookup]
            for row,chosen in zip(rows,picks):
                chosen.append(lookup[(row>>start) & (len(lookup)-1)])
        out=[self.parity(p) for p in picks]
        assert sum(self.count.values())-before <= 4*((len(z)+h-1)//h)*((1<<h)+len(rows))
        return out

    def product(self,x,y):
        n=self.n
        terms=[[] for _ in range(n)]
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                w=self.gate("AND",a,b)
                c=mul(1<<i,1<<j,n)
                for t in range(n):
                    if (c>>t)&1:
                        terms[t].append(w)
        return [self.parity(v) for v in terms]


def synthesize(n,m,a):
    k=len(a)
    u=isqrt(k-1)+1
    v=(k+u-1)//u
    a=list(a)+[0]*(u*v-k)
    b=Builder(n)
    low=m.bit_length()-1
    assert m==1<<low and m<=n
    x=list(range(2+low,n+2))+[0]*low
    e=[]
    for t in range(m):
        w=1
        for i in range(low):
            bit=i+2
            w=b.gate("AND",w,bit if (t>>i)&1 else b.gate("NOT",bit))
        e.append(w)
    e += [0]*(n-m)
    U=[[1]+[0]*(n-1)]
    for _ in range(u):
        U.append(b.product(U[-1],x))
    V=[e]
    for _ in range(v-1):
        V.append(b.product(V[-1],U[u]))
    # Rank n^2 schoolbook expansion, intentionally independent of linear rank.
    terms=[]
    for s,t in product(range(n),repeat=2):
        c=mul(1<<s,1<<t,n)
        rows=[sum((mul(a[i+u*j],c,n)&1)<<j for j in range(v)) for i in range(u)]
        z=b.matrix(rows,[col[t] for col in V])
        terms.extend(b.gate("AND",U[i][s],z[i]) for i in range(u))
    result=b.wires[b.parity(terms)]
    assert result == sum(output(n,m,a,d)<<d for d in range(1<<n))
    return sum(b.count.values())


if __name__=="__main__":
    for n,m,k in [(2,2,2),(3,2,2),(4,4,2)]:
        data=[]
        for a in product(range(1<<n),repeat=k):
            row=[output(n,m,a,i) for i in range(1<<n)]
            data.append(tuple(tuple(row[i:i+m]) for i in range(0,1<<n,m)))
            synthesize(n,m,a)
        count=0
        for r in range(k+1):
            for cols in combinations(range((1<<n)//m),r):
                freqs=Counter(tuple(table[j] for j in cols) for table in data)
                assert len(freqs)==1<<(r*m) and len(set(freqs.values()))==1
                count+=1
        print(f"GF(2^{n}), m={m}, k={k}: {len(data)} seeds, {count} uniform projections")
    for n,m,k in [(4,4,5),(5,4,7),(6,4,13),(8,8,19)]:
        gates=synthesize(n,m,[(3*i*i+13*i+5)%(1<<n) for i in range(k)])
        print(f"Twisted circuit n={n}, m={m}, k={k}: {gates} gates, all {1<<n} addresses")
