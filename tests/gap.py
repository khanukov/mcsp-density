"""Small exact checks independent of Lean. All arithmetic uses integers."""
from collections import Counter
from itertools import combinations
from math import comb

def hamming():
    for length in range(1, 129):
        r = length // 4
        size = sum(comb(length, j) for j in range(r + 1))
        assert size * 4**(length-r) <= 5**length
        assert size**6 <= 2**(5*length)
        if length <= 12:
            centers = {0, 1, (1 << length) - 1}
            masks = {x for x in range(1 << length) if x.bit_count() <= r}
            ball = {x ^ flip for x in centers for flip in masks}
            assert len(masks) == size
            assert ball == {x for x in range(1 << length)
                            if min((x ^ y).bit_count() for y in centers) <= r}
    print("Hamming counts through length 128 and explicit neighborhoods through length 12")

def translations():
    # Three two-bit blocks (x,y,x XOR y) have uniform pairs, but a dependent triple.
    src = [x + (y << 2) + ((x ^ y) << 4) for x in range(4) for y in range(4)]
    assert len(set(src)) < 64
    for e in range(64):
        for i, j in combinations(range(3), 2):
            mask = (3 << (2*i)) | (3 << (2*j))
            assert len(Counter((x ^ e) & mask for x in src)) == 16
    # Seed-dependent masks can invalidate even one-bit uniformity.
    assert len({x ^ x for x in src}) == 1
    print("All 64 fixed translations preserve the pair law. Adaptive cancellation fails it.")

def parameters():
    count = 0
    assert 2**256 // (4096*1024**3) < (1024//9)**3 * 4**(1024//9)
    for n in (4096, 6144, 8192):
        N = 2**n
        for p, q, c in [(1, 4, 9), (1, 2, 5), (3, 4, 3)]:
            S, d = 2**(n*p // q), n//c
            v, m = S//(4096*n**3), 1 << (n.bit_length()-1)
            k = v*d**3
            assert v >= 3*d**3 * 4**d + 3 and 64*n*S <= N
            assert S <= 8192*(2*c)**3*k and k <= S
            for g in (1, 4, 19):
                for u in (1, 16, 63):
                    for A in (0, 1, 41):
                        P = 4096*u*(1+A)
                        h = k//(64*g*u)
                        b, W = n*h, 3*n
                        L = N*S//(8192*(2*c)**3*128*g*u*P)
                        epoch = 16*b*g*u
                        U, V = (L+N)//b, N//epoch
                        assert h >= P and L*P <= N*h and 2*epoch <= m*k
                        assert P*n*U <= 2*N and P*n*V <= N
                        cost = 6*W + A*n + (11*W+A*n)*2*(U+V) + (W+b*g)*2*V
                        assert u*cost < N
                        count += 1
    print(f"Integer time, block and encoding inequalities for {count} parameter sets")

if __name__ == '__main__':
    hamming()
    translations()
    parameters()
