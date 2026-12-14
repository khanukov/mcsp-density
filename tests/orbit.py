"""Independent integer and Boolean checks for the Frobenius construction."""
import random
from source import Builder, mul, horner


def schedule(d):
    m = 3
    while m <= d**3:
        m *= 3
    a = [0] + [pow(4, i*d, m) for i in range(4*d*d-1)]
    log = {pow(4, j, m): j for j in range(m//3)}
    assert set(log) == set(range(1, m, 3))
    return m, a, log


def address(e, d, v, m, a, log):
    assert 0 <= e < v*d**3 and m*4**d + 3 <= v
    if e < v:
        tag, q, col, t = 3, e, 0, 0
    else:
        tag = (e-1) % 3
        i, t = divmod(log[(e-tag) % m], d)
        col = i+1
        q = (e-tag-a[col]*4**t)//m
    assert 0 <= col < 4*d*d and 0 <= q < v and 0 <= t < d
    assert e == a[col]*4**t + (q if tag == 3 else m*q + tag)
    return tag, q, col, t


def cover_test():
    rng = random.Random(314159)
    checked = 0
    for d in (1, 2, 3, 4, 5, 8, 10, 16, 32, 64):
        m, a, log = schedule(d)
        v = m*4**d+3
        k = v*d**3
        points = range(k) if d <= 4 else [0, v-1, v, k-1]+[rng.randrange(k) for _ in range(1000)]
        for e in points:
            address(e, d, v, m, a, log)
            checked += 1
    print(f"Frobenius cover: {checked} integer identities, widths 1 to 64")


def circuit_test(n, d):
    m, a, log = schedule(d)
    v = m*4**d+3
    seed = random.Random(31*n+d)
    coeff = [seed.randrange(1 << n) for _ in range(v*d**3)]
    # Rows represented as bit masks of the input coordinates.
    rows = [0]*(4*v*n)
    transforms = []
    for t in range(d):
        transforms.append([])
        for j in range(n):
            y = 1 << j
            for _ in range(2*t):
                y = mul(y, y, n)
            transforms[t].append(y)
    visited = set()
    for e, c in enumerate(coeff):
        tag, q, col, t = address(e, d, v, m, a, log)
        visited.add((tag, t))
        for j, y in enumerate(transforms[t]):
            u = mul(c, y, n)
            # Group the same coordinate of d consecutive powers.
            offset = (col//d*n+j)*d+col%d
            for bit in range(n):
                if u >> bit & 1:
                    rows[(tag*v+q)*n+bit] ^= 1 << offset
    assert all((s, t) in visited for s in range(3) for t in range(d))
    b = Builder(n)

    def powers(x):
        p = [[1]+[0]*(n-1)]
        for _ in range(v):
            p.append(b.product(p[-1], x))
        return p

    low = powers(list(range(2, n+2)))
    high = powers(low[m])
    tables = []
    for start in range(0, len(a), d):
        for j in range(n):
            tab = [0]
            for i in range(start, start+d):
                tab += [b.xor(w, low[a[i]][j]) for w in tab]
            tables.append(tab)

    def apply(mask):
        return b.parity(tab[mask >> (i*d) & ((1 << d)-1)]
                        for i, tab in enumerate(tables) if mask >> (i*d) & ((1 << d)-1))

    result = [0]*n
    for r in range(4*v):
        tag, q = divmod(r, v)
        y = low[q] if tag == 3 else b.product(high[q], low[tag])
        z = [apply(mask) for mask in rows[r*n:(r+1)*n]]
        result = [b.xor(h, u) for h, u in zip(result, b.product(y, z))]
    for x in range(1 << n):
        actual = sum(((b.wires[w] >> x) & 1) << j for j, w in enumerate(result))
        assert actual == horner(coeff, x, n), (n, d, x)
    gates = sum(b.count.values())
    assert gates <= 4096*n**3*v
    print(f"Frobenius circuit GF(2^{n}), d={d}, k={len(coeff)}: "
          f"{gates} gates, all {1<<n} field arguments, every coordinate")


if __name__ == "__main__":
    cover_test()
    for n, d in ((4, 2), (8, 2), (5, 3)):
        circuit_test(n, d)
