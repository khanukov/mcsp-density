"""Check chunk reconstruction both before and after reduction in the target field."""
from source import mul, horner


def power(x, e, n):
    a = 1
    for _ in range(e):
        a = mul(x, a, n)
    return a


def lagrange(nodes, r):
    matrix = []
    for x in nodes:
        a, denom = [1], 1
        for y in nodes:
            if x == y:
                continue
            denom = mul(denom, x ^ y, r)
            b = [0] + a
            for i, v in enumerate(a):
                b[i] ^= mul(y, v, r)
            a = b
        inv = power(denom, 2**r - 2, r)
        assert mul(inv, denom, r) == 1
        matrix.append([mul(v, inv, r) for v in a])
    return matrix


def check(n):
    h = n.bit_length()
    r = 2*h
    nodes = range(2*(n//h+1))
    basis = lagrange(nodes, r)
    enc = []
    for a in range(2**n):
        chunks = [(a >> shift) & ((1 << h)-1) for shift in range(0, n, h)]
        enc.append([horner(chunks, x, r) for x in nodes])
    # A decoding column maps one coefficient of a product at one sample
    # point to unreduced target polynomial bits, with overlaps XORed.
    def decode_column(row, c):
        y = 0
        for i, coeff in enumerate(row):
            y ^= mul(coeff, c, r) << (h*i)
        return y

    lookup = [[decode_column(row, c) for c in range(2**r)] for row in basis]
    for a in range(2**n):
        for b in range(2**n):
            raw = 0
            for i in nodes:
                raw ^= lookup[i][mul(enc[a][i], enc[b][i], r)]
            expected = 0
            for j in range(n):
                if b >> j & 1:
                    expected ^= a << j
            assert raw == expected, (n, a, b, raw, expected)
            # Reduce the unreduced polynomial at the outer field generator.
            assert horner([(raw >> j) & 1 for j in range(2*n)], 2, n) == mul(a, b, n)
    print(f"Chunk interpolation n={n}, h={h}, extension degree={r}, "
          f"nodes={len(nodes)}, products={4**n}")


if __name__ == "__main__":
    for dimension in (2, 3, 4, 5, 6, 8):
        check(dimension)
