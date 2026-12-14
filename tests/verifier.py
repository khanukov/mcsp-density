"""Replay a proposed fast certificate on one tape. Python supplies the
dimensions and loop indices. This is a regression for the layout, not
the construction of a finite controller. Bit operations are local."""
from random import Random


def reference(n, feedback, coefficients):
    """Independent carryless product followed by long division."""
    m = 1 << (n.bit_length() - 1)
    poly = (1 << n) | feedback
    result = []
    for x in range((1 << n) // m):
        z = 0
        for a in reversed(coefficients):
            w = a
            for j in range(n):
                if (x >> j) & 1:
                    w ^= z << j
            while w.bit_length() > n:
                w ^= poly << (w.bit_length() - n - 1)
            z = w
        result.extend((z >> j) & 1 for j in range(m))
    return result


class Head:
    def __init__(self, word):
        self.cells = list(word)
        self.position = 0
        self.ticks = 0

    def seek(self, i):
        assert i >= 0
        self.ticks += abs(self.position - i) + 1
        self.position = i
        if i >= len(self.cells):
            self.cells.extend([None] * (i + 1 - len(self.cells)))

    def read(self, i):
        self.seek(i)
        return self.cells[i]

    def write(self, i, value):
        self.seek(i)
        self.cells[i] = value


def replay(n, feedback, a, word, loaded):
    N = 1 << n
    m = 1 << (n.bit_length() - 1)
    if len(word) != N:
        return False, 0
    tape = Head(word if loaded else [])
    rd, wr = tape.read, tape.write
    base = N if loaded else 0
    length = (len(a) + 1) * n
    # Static data are coefficient, modulus and index. Dynamic data are
    # multiplier, input argument and partial product, each a single bit.
    for j in range(length):
        i, b = divmod(j, n)
        coeff = a[i] if i < len(a) else 0
        first = N // m - 1 if loaded else 0
        wr(base + j, ((coeff >> b) & 1, (feedback >> b) & 1, (first >> b) & 1, 0, 0, 0))
    cursor = 0
    for block in range(N // m):
        slot = base + len(a) * n
        carry = 1
        for j in range(slot, slot + n):
            c, r, count, *_ = rd(j)
            wr(j, (c, r, count ^ carry, 0, count, 0))
            carry &= (count ^ loaded)
        for _ in a:
            # Translate just the moving tracks left by one slot.
            for _ in range(n):
                moving = (0, 0, 0)
                for j in range(slot+n-1, slot-n-1, -1):
                    cell = rd(j)
                    wr(j, cell[:3] + moving)
                    moving = cell[3:]
            slot -= n
            for _ in range(n):
                high = rd(slot+n-1)
                b, u = high[3], high[5]
                prev_y = prev_p = 0
                for j in range(slot, slot+n):
                    c, r, count, y, x, partial = rd(j)
                    value = (b & x) ^ prev_p ^ (u & r)
                    wr(j, (c, r, count, prev_y, x, value))
                    prev_y, prev_p = y, partial
            for j in range(slot, slot+n):
                c, r, count, _, x, partial = rd(j)
                wr(j, (c, r, count, c ^ partial, x, 0))
        assert slot == base
        for j in range(m):
            got = rd(base+j)[3]
            if loaded:
                expected = rd(base-m+j)
            else:
                expected = word[cursor]
                cursor += 1
            if got != expected:
                return False, tape.ticks
        if loaded:
            for _ in range(m):
                moving = None
                for j in range(base+length-1, base-2, -1):
                    old = rd(j)
                    wr(j, moving)
                    moving = old
                base -= 1
            assert base == N - (block+1)*m
            assert word[:base] == tape.cells[:base]
    return (base == 0 if loaded else cursor == N), tape.ticks


def main():
    rng = Random(417)
    cases = 0
    peak = 0
    for n in range(1, 8):
        for f in range(1 << n) if n <= 4 else (0, 1, (1 << n)-1, rng.randrange(1 << n)):
            for k in (1, 3, 6):
                a = [rng.randrange(1 << n) for _ in range(k)]
                word = reference(n, f, a)
                for loaded in (False, True):
                    ok, cost = replay(n, f, a, word, loaded)
                    assert ok
                    scale = (1 << n)*n*k
                    peak = max(peak, (cost + scale - 1)//scale)
                    assert cost <= 80*scale
                    pos = rng.randrange(len(word))
                    word[pos] ^= 1
                    assert not replay(n, f, a, word, loaded)[0]
                    word[pos] ^= 1
                    for wrong in (word[:-1], word+[0]):
                        assert not replay(n, f, a, wrong, loaded)[0]
                    cases += 1
    print(f'One-head layouts: {cases} matching certificates, {cases} corruptions and '
          f'{2*cases} wrong lengths, maximum ceil(ticks/(N*n*k)) = {peak}')


if __name__ == '__main__':
    main()
