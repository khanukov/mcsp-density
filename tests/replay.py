"""Exhaust small nondeterministic block readers and actually replay donor steps."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

# Configuration is (state, head, next block, work tape). Work writes precede moves.
def transitions(x, c, case="walk"):
    q, p, i, tape = c
    def act(q1, d=0, consume=0, val=None):
        t = list(tape)
        if val is not None:
            t[p] = val
        return q1, max(0, p + d), i + consume, tuple(t)

    if case == "walk":
        if q in (0, 1):
            if i == len(x):
                yield act(6)  # EOF
            else:
                b = x[i]
                # A shared cache bit and a persisting strip bit.
                state = 1-q
                d = 1 if q == 0 else -1
                yield act(state, d, 1, b & 1)
                yield act(2+state, d, 1, b & 1)
                if b == 3 and tape[p] == 0:
                    yield act(4, -1, 1, 1)  # early YES followed by a drain
        elif q in (2, 3):
            yield act(q-2, val=1-tape[p])
        elif q == 4:
            if i == len(x):
                yield act(6)
            else:
                yield act(4, consume=1)
        elif q == 6:
            if tape[p] == 0 or p == 1:
                yield act(7, 1)  # repeat EOF and move on the final step
    elif case == "snapshot":
        if q == 0:
            yield act(1, 0, 1, x[0])
        elif q == 1 and x[1] == tape[p]:
            yield act(7, 0, 1)
    elif case == "cache":
        if q == 0:
            yield act(1+x[0], 1, 1)
        elif q in (1, 2) and x[1] == q-1:
            yield act(7, 0, 1)
    else:
        raise ValueError(case)


def enumerate_paths(x, case="walk"):
    def rec(path):
        if path[-1][0] == 7:
            assert path[-1][2] == len(x)
            yield path
        for nxt in transitions(x, path[-1], case):
            yield from rec(path + (nxt,))
    yield from rec(((0, 0, 0, (0,)*6),))


def decompose(path, w, k, corrupt=None):
    def crossings(a):
        strips = [(p+a)//w for _, p, _, _ in path]
        return sum(i != j for i, j in zip(strips, strips[1:]))
    changes = sum(c[1] != d[1] for c, d in zip(path, path[1:]))
    assert sum(map(crossings, range(w))) == changes
    a = min(range(w), key=crossings)
    count = Counter()
    runs = defaultdict(list)
    labels = []
    for t, (_, p, i, _) in enumerate(path[:-1]):
        s = (p+a)//w
        part = s, count[s]//k
        labels.append(part)
        count[s] += path[t+1][2]-i
        if t and labels[-2] == part:
            runs[part][-1][1] += 1
        else:
            runs[part].append([t,t+1])
    def port(t):
        q, p, i, _ = path[t]
        return (0 if corrupt == "cache" else q, p, i)
    def snap(s,t):
        return tuple(path[t][3][p] for p in range(max(0,s*w-a),(s+1)*w-a))
    records = {}
    for (s,e), intervals in runs.items():
        before = snap(s,intervals[0][0]) if e and corrupt != "in" else ()
        after = snap(s,intervals[-1][1]) if (s,e+1) in runs and corrupt != "out" else ()
        body = tuple((u,v,*port(u),*port(v)) for u,v in intervals)
        records[s,e] = (a,s,e,body,before,after)
    B = sum(e > 0 for s,e in runs)
    assert B <= path[-1][2]//k
    assert sum(map(len, runs.values())) <= 1 + crossings(a) + B
    return records, labels


def indices(r):
    return tuple(i for row in r[3] for i in range(row[4],row[7]))


def encode(r, L):
    a,s,e,body,left,right = r
    def num(x):
        assert 0 <= x < 2**L
        return format(x, f"0{L}b")
    return ("".join(map(num,(a,s,e,len(body)))) + str(int(bool(left))) +
            str(int(bool(right))) + "".join(num(x) for row in body for x in row) +
            "".join(map(str,left+right)))


def check(samples, case, w, k, stats, corrupt=None):
    raw = [(x, path, *decompose(path,w,k,corrupt)) for x,path in samples]
    H = max(len(path)-1 for x,path in samples)
    n = len(samples[0][0])
    L = (H+n+w+8+1).bit_length()
    offers = defaultdict(dict)
    for x,path,records,labels in raw:
        coords = []
        for r in records.values():
            I = indices(r)
            coords.extend(I)
            assert len(I) <= k
            stats["resumed"] += int(len(r[3])>1)
            stats["silent_parts"] += int(not I)
            offers[r].setdefault(tuple(x[i] for i in I), path)
        assert sorted(coords) == list(range(n))
        actual = sum(len(encode(r,L)) for r in records.values())
        assert actual <= 2*w*(n//k)+14*L*(1+H//w+n//k)
        stats["budgets"] += 1
    words = sorted(encode(r,L) for r in offers)
    assert not any(b.startswith(a) for a,b in zip(words,words[1:]))
    stats["global_codes"] += len(words)
    for x,path,records,labels in raw:
        seen = set()
        for choices in product(*(offers[r].items() for r in records.values())):
            donors = {}
            z = list(x)
            for (part,r),(vals,donor) in zip(records.items(),choices):
                donors[part] = donor
                for i,val in zip(indices(r),vals):
                    z[i] = val
            z = tuple(z)
            assert z not in seen
            seen.add(z)
            c = path[0]
            for t,part in enumerate(labels):
                d = donors[part]
                q,p,i,tape = c
                q1,p1,i1,tape1 = d[t+1]
                new = list(tape)
                new[p] = tape1[p]
                nxt = (q1,p1,i1,tuple(new))
                if c[:3] != d[t][:3] or tape[p] != d[t][3][p] or nxt not in transitions(z,c,case):
                    assert corrupt and not list(enumerate_paths(z,case))
                    return z
                c = nxt
                stats["steps"] += 1
            assert c[0] == 7 and c[2] == n
            stats["splices"] += 1
            stats["changed"] += int(x != z)
    return None


if __name__ == "__main__":
    stats = Counter()
    rng = Random(2764)
    families = []
    for x in product(range(4),repeat=4):
        paths = list(enumerate_paths(x))
        stats["all_accepting_paths"] += len(paths)
        if paths:
            families.append((x,paths))
    for pick in (lambda ps:ps[0],rng.choice):
        samples = [(x,pick(paths)) for x,paths in families]
        for w,k in product((1,2,3),(1,2,3)):
            assert check(samples,"walk",w,k,stats) is None
    assert all(stats[k] for k in ("changed","resumed","silent_parts"))
    print("Legal replay",dict(sorted(stats.items())))
    for case, corrupt in (("snapshot","in"),("snapshot","out"),("cache","cache")):
        samples = [(x,p) for x in product(range(2),repeat=2) for p in enumerate_paths(x,case)]
        assert check(samples,case,1,1,Counter()) is None
        z = check(samples,case,1,1,Counter(),corrupt)
        assert z in [(0,1),(1,0)]
        print("Omitted",corrupt,"would falsely accept",z)
