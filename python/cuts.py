"""Exact cut factors on one or more prescribed allocations, Python 3.9+.

One term of the full formula counts labelled orientations, before symmetry.
The factorial outer sum is deliberately not iterated. It is prohibitive even
at side two. Use the separate C++ search for the total at side two.
"""
from collections import defaultdict
from itertools import permutations, product
from math import factorial, prod
from magic_t import Board, points


def require(test, reason):
    if not test:
        raise ValueError(reason)


def lozenges(n):
    """For each (axis,p,q), yield its two cells and its unique cut."""
    for a, p, q in product(range(3), range(n), range(n)):
        k = n+p-q
        def cell(bit):
            t = (k-1+bit, n-1-p, n+q)
            return t[-a:] + t[:-a]
        yield cell(0), cell(1), (a, k)


def factors(n, assignment):
    """One factor per cut, including both trivial endpoints on every axis."""
    require(n > 0 and n % 2 == 0, 'use a positive even side')
    N = 6*n*n
    M = 3*n*(N+1)//2
    require(len(assignment) == N//2 and all(len(t) == 2 for t in assignment)
            and sorted(v for pair in assignment for v in pair) == list(range(1, N+1)),
            'expected all labels exactly once in named pairs')
    rows = [[0]*(2*n) for _ in range(3)]
    weight = defaultdict(list)
    for (lo, hi, cut), uv in zip(lozenges(n), assignment):
        u, v = sorted(uv)
        weight[cut].append(v-u)
        for a in range(3):
            rows[a][lo[a]] += u
            rows[a][hi[a]] += v
    counts = {}
    for a in range(3):
        base = 0
        for k in range(2*n+1):
            if k:
                base += rows[a][k-1]
            deficit = k*M-base
            w = weight[a, k]
            if deficit < 0 or deficit > sum(w):
                counts[a, k] = 0
                continue
            # Descending order uses each difference at most once.
            dp = [1] + [0]*deficit
            for d in w:
                for r in range(deficit, d-1, -1):
                    dp[r] += dp[r-d]
            counts[a, k] = dp[deficit]
    return counts


def multiplicity(n, assignment):
    return prod(factors(n, assignment).values())


def brute(n, assignment):
    """For small test cases only, check every orientation and every strip."""
    E = list(lozenges(n))
    N = 6*n*n
    goal = [3*n*(N+1)//2]*(6*n)
    count = 0
    for bits in product(range(2), repeat=len(E)):
        rows = [0]*(6*n)
        for bit, (lo, hi, _), uv in zip(bits, E, assignment):
            for a in range(3):
                rows[2*n*a+lo[a]] += uv[bit]
                rows[2*n*a+hi[a]] += uv[1-bit]
        count += rows == goal
    return count


def test(n):
    N = 6*n*n
    E = list(lozenges(n))
    require(sorted(c for e in E for c in e[:2]) == list(points(n)), 'tiling')
    lab = {(x,y,z):v for x,y,z,v in Board(n).rows()}
    def allocation(f):
        return [tuple(sorted((f[l], f[h]))) for l,h,_ in E]
    U = allocation(lab)
    for perm, rev in product(permutations(range(3)), range(2)):
        moved = {tuple(2*n-1-x[i] if rev else x[i] for i in perm):v for x,v in lab.items()}
        require(multiplicity(n, allocation(moved)) > 0, 'lost a known solution')
    if n == 2:
        selected = {tuple(U)}
        for i in range(len(E)):
            for j in range(i):
                V = U[:]
                V[i], V[j] = V[j], V[i]
                selected.add(tuple(V))
        for V in sorted(selected):
            require(brute(n,V) == multiplicity(n,V), 'brute force mismatch')
        print(f'PASS side 2: {len(selected)} distinct allocations, each checked in all 4096 orientations')
    r = allocation({(y,x,z):v for (x,y,z),v in lab.items()})
    print(f'side {n} | full outer terms {factorial(N)//(2**(N//2)):,} | '
          f'orientations per term {2**(N//2):,} | internal masks {9*2**n-12:,}')
    print('accepted orientations in two sample terms:', multiplicity(n, U), multiplicity(n, r))


if __name__ == '__main__':
    for side in (2,4,6):
        test(side)
