#!/usr/bin/env python3
"""Check the finite identities exactly, then test the boards of orders 1 to 104.

Symbolic comparisons use integer coefficient tuples. Every check remains
active under Python's -O and -OO options.
"""

from collections import Counter
from itertools import product

from magic_t import (
    Board, CENTER, COEF, D, DATA, DIRECT, E, N, PAIRS, correction,
    offset, points, rounding, shade, sign, top_digit, top_ray,
)

ARRAYS = range(6)


def require(test, context):
    if not test:
        raise ValueError(context)


def affine(x):
    """Coefficients of r and 1 in the shifted even digit."""
    slope = 12 * ((x > 11) - (x < -11))
    return slope, x-slope


def even_identities():
    odds = list(range(1, 12, 2))
    error = (-6, 6, 0, 0, 0, 0)
    require(sorted(6+top_digit(b) for b in ARRAYS) == odds, "top digits")
    for i in range(3):
        require(top_digit((2*i+2) % 6) == -top_digit(2*i+1), ("top pair", i))
    require(sorted(N) == sorted(D) == sorted(E) == odds, "ordinary digits")
    for b in ARRAYS:
        require(N[b]+N[b ^ 1] == 12, ("inner pair", b))
        for parity in (0, 1):
            u = (D, E)[parity]
            v = (E, D)[parity]
            i = b ^ parity
            require(u[i]-v[i ^ 1] == (-1)**parity * error[b], ("outer row", parity, b))
            require(u[i]+v[i] == (2 if i == 0 else 14), ("outer column", parity, b))

    # The signed interval splits into fixed magnitudes 1,...,11 and
    # magnitudes 13,...,23 translated outward by 12(r-1).
    require(set(DATA) == {"A", "B", "*"}, "exchange patterns")
    W = {}
    for key, (P, Q, F, G, K) in DATA.items():
        digits = P + F + tuple(-x for x in Q+G)
        require(sorted(digits) == list(range(-23, 24, 2)), ("exchange digits", key))
        require(sorted(K) == odds, ("middle digits", key))
        W[key] = []
        for b in ARRAYS:
            p, q, f, g, qb, gb = map(affine, (P[b], Q[b], F[b], G[b], Q[b ^ 1], G[b ^ 1]))
            row = tuple(p[i]+f[i]-qb[i]-gb[i] for i in (0, 1))
            col = (p[0]+q[0]+12, p[1]+q[1]+K[b])
            if key == "*":  # This pattern occurs only at radius 1.
                require((sum(row), sum(col)) == (error[b], 39), ("star", b))
            else:
                parity = int(key == "B")
                eta = -10 if b == parity else 2
                require(row == (0, (1-parity)*error[b]), ("exchange row", key, b))
                require(col == (26-eta, 13+eta), ("exchange column", key, b))
            W[key].append((f[0]+g[0], f[1]+g[1]))

    # Sum W_A(r) + W_B(r+1), then check the two possible initial blocks.
    for b in ARRAYS:
        a, u = W["A"][b]
        d, v = W["B"][b]
        require((a+d, u+d+v) == (0, 24), ("central column pair", b))
        require(CENTER[0][b]+d+v == 13, ("even start", b))
        require(CENTER[1][b]+sum(W["*"][b])+2*d+v == 25, ("odd start", b))
    for center in CENTER:
        require(sorted(map(abs, center)) == odds, "center magnitudes")
    ka, kb, star = (DATA[key][4] for key in ("A", "B", "*"))
    for block in ((ka, kb), (CENTER[0], kb), (CENTER[1], star, kb)):
        sums = [sum(v[b] for v in block) for b in ARRAYS]
        require(sums[::2] == sums[1::2], ("middle row", block))
    print("PASS  even orders, three exchanges, both starts and ordinary pairs")


def endpoints(rays, period):
    """Signed coefficients after multiplication by 1-X^period.

    Keep tags and both coefficients of each exponent a*k+j separate.
    For d > 0 the k-term progression telescopes, including at k = 0.
    """
    out = Counter()
    for tag, (a, j, d) in rays:
        require(min(a, j, d) >= 0 and (not d or period % d == 0),
                ("invalid progression", period, a, j, d))
        if d:
            for h in range(j, j+period, d):
                out[tag, a, h] += 1
                out[tag, a+d, h] -= 1
        else:
            out[tag, a, j] += 1
            out[tag, a, j+period] -= 1
    return {key: v for key, v in out.items() if v}


def interval(rays, period, slope, length, start, context):
    """Check multiplicity one on [start, start + slope*k + length)."""
    expected = Counter()
    for j in range(start, start+period):
        expected[0, 0, j] += 1
        expected[0, slope, length+j] -= 1
    actual = endpoints(((0, ray) for ray in rays), period)
    require(actual == {key: v for key, v in expected.items() if v}, context)


def twice_sum(row):
    """Coefficients of k^2, k and 1 in twice the row sum."""
    quadratic = linear = constant = 0
    for a, j, d in row:
        if d:
            quadratic += 2*a+d
            linear += 2*j-d
        else:
            linear += 2*a
            constant += 2*j
    return quadratic, linear, constant


def odd_period(m):
    """Initial segment and one complete period of the corrected second row."""
    # The ordinary first row has sign sum 1. A complete period sums
    # to zero. For odd h the surviving diagonal has sign -w(h+1).
    require(sum(sign(m, h) for h in range(m)) == 1, ("initial signs", m))
    require(sum(sign(m, h) for h in range(m, m+4)) == 0, ("period signs", m))
    for h in range(1, m+4, 2):
        require(sign(m, h) == -sign(m, h+1), ("diagonal signs", m, h))
    for start, stop in ((0, m), (m, m+4)):
        labels = [6*h + shade(m, b, 1, h) + correction(m, h)[b]
                  for h in range(start, stop) for b in ARRAYS]
        require(sorted(labels) == list(range(6*start+1, 6*stop+1)), ("second row", m, start))
        for b in ARRAYS:
            require(sum(correction(m, h)[b] for h in range(start, stop)) == 0,
                    ("correction sum", m, start, b))


def odd_family(c, records):
    """Certify n = 16k+c for every k >= 0 by comparing coefficients."""
    require(len(records) == c+16, ("records", c))
    interval((pos for pos, _ in records), 4, 16, c, 0, ("columns", c))

    # A gives the constant deviations in the doubled first-row totals.
    A = (1, -1, 1, -1, 1, -1) if c % 4 == 1 else (3, 1, 1, -3, 1, -3)
    sigma = [(A[b]-COEF[b])//2 for b in ARRAYS]
    initial = correction(c, 0)
    current = [((0,)*6, (16, c, 0))]
    following = [(initial, (0, 0, 0))]
    first = [[] for _ in ARRAYS]
    second = [[] for _ in ARRAYS]
    for pos, record in records:
        a, j, d = pos
        require(a % 4 == 0 and d in (0, 4) and a+d <= 16, ("position", c, pos))
        # Signs at distances 0 and 1 need separate treatment. All other
        # phases are unchanged by adding multiples of four to j and c.
        require(j >= 2 or a == d == 0 or (j == 1 and c % 4 == 1), ("phase", c, pos))
        here, after = correction(c, j), correction(c, j+1)
        current.append((here, pos))
        following.append((after, (a, j+1, d)))
        u = [top_ray(c, pos, record, b) for b in ARRAYS]
        for b in ARRAYS:
            require(bool(u[b][2]) == bool(d), ("ray length", c, pos, b))
            first[b].append(u[b])
            second[b].append((6*a, 6*j+shade(c, b, 1, j)+here[b], 6*d))

        # Check each pair sum and both orientations of its strip equation.
        for i in range(3):
            e, y, x, o = ((2*i+h) % 6 for h in range(4))
            pair = tuple(u[x][h]+u[y][h] for h in range(3))
            require(pair == (7*a+40, 7*j+(5*c-1)//2+offset(c, j)[i], 7*d),
                    ("pair coefficients", c, pos, i))
            low, high = sigma[e]+initial[o], sigma[o]+initial[e]
            for b, other, edge in ((y, x, low), (x, y, high)):
                lhs = 2*(pair[1]+here[b]+after[other]+(edge if j == 0 else 0))
                delta = -1 if j % 2 or (b == x and j == 0) else 1
                rhs = 14*j+5*c+9+COEF[b]*sign(c, j)+delta
                require(lhs == rhs, ("strip identity", c, pos, i, b))

    require(endpoints(current, 4) == endpoints(following, 4), ("successor vectors", c))
    for t, rows, period in ((0, first, 48), (1, second, 24)):
        interval((ray for row in rows for ray in row), period, 96, 6*c, 1, ("labels", c, t))
        for b, row in enumerate(rows):
            deviation = A[b] if t == 0 else COEF[b]*sign(c, 1)
            expected = (1536, 192*c+16, 6*c*c+c+deviation)
            require(twice_sum(row) == expected, ("row polynomial", c, t, b))
    print(f"PASS  n = 16k + {c:2d}, k >= 0, {len(records)} records")


def prefix_identities():
    """Check the two parity states on each half of the strip profile.

    At prefix length j the doubled error is zero for even j. For odd j
    it is +1 up to the midpoint and -1 after it when n is odd.
    """
    for n in (4, 5):  # Representatives of the even and odd periods.
        for half in (0, 1):
            direction = 1-2*half
            for j in range(half*n, half*n+3):
                before = direction * (j*n % 2)
                after = direction * ((j+1)*n % 2)
                # At the midpoint both halves start from the same value
                # only for even n. The first upper strip bridges the change.
                if j == n:
                    before = n % 2
                require(before + rounding(n, j) == after, ("prefix", n, j))


def main():
    even_identities()
    require(sorted(COEF) == [-5, -3, -1, 1, 3, 5], "ordinary odd digits")
    require(all(COEF[b] == -COEF[b ^ 1] for b in ARRAYS), "opposite signs")
    for m in (1, 3):
        odd_period(m)
    require(sorted(PAIRS) == list(range(5, 20, 2)), "odd residue classes")
    for c in sorted(PAIRS):
        odd_family(c, PAIRS[c])
    require(sum(map(len, PAIRS.values())) == 224, "pair record count")
    print("PASS  eight odd families, 224 records, 96 row polynomials")

    prefix_identities()
    require(sorted(DIRECT) == [1, 2, 3], "direct orders")
    for n in DIRECT:
        cells = [p for p in product(range(2*n), repeat=3) if sum(p) in (3*n-2, 3*n-1)]
        require(list(points(n)) == cells and len(DIRECT[n]) == len(cells), ("direct order", n))
    count = 0
    strips = 0
    for n in range(1, 105):
        count += Board(n).check()
        strips += 6*n
    print(f"PASS  orders 1 through 104, {count} labels, {strips} strips and {strips} prefixes")


if __name__ == "__main__":
    main()
