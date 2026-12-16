#!/usr/bin/env python3
"""Construct optimally balanced T-hexagons of every positive order.

Keep odd-pairs.json beside this module. Only Python 3.9+ is needed.
A single label takes a bounded number of integer operations, independent of n.
"""

import argparse
import csv
import json
from pathlib import Path


def check_order(n):
    if type(n) is not int or n < 1:
        raise ValueError("the order must be a positive integer")


def points(n):
    """Yield the triangles in lexicographic order."""
    check_order(n)
    for x in range(2*n):
        for y in range(max(0, n-1-x), min(2*n, 3*n-x)):
            for z in (3*n-2-x-y, 3*n-1-x-y):
                if 0 <= z < 2*n:
                    yield x, y, z


def address(n, xyz):
    """Convert a valid cell to its array, row and column."""
    eps = sum(xyz) - (3*n-2)
    for i in range(3):
        x, y = xyz[i], xyz[(i+1) % 3]
        if x < n <= y:
            p, q = n-1-x, y-n
            return (2*i+1, q, p) if eps else (2*i, p, q)
    raise ValueError("missing low-to-high transition")


# Direct labels in lexicographic coordinate order.
DIRECT = {
    1: (4, 2, 5, 6, 1, 3),
    2: (14, 8, 20, 11, 22, 17, 7, 3, 2, 10, 23, 13,
        9, 21, 5, 15, 18, 1, 6, 24, 4, 12, 19, 16),
    3: (17, 37, 12, 43, 36, 49, 54, 34, 6, 38, 22, 15, 32, 21,
        31, 48, 53, 29, 44, 9, 23, 1, 2, 10, 19, 16, 42, 47,
        50, 24, 28, 7, 4, 25, 3, 40, 11, 8, 41, 26, 5, 14,
        20, 27, 46, 33, 35, 18, 13, 30, 39, 52, 45, 51),
}
SMALL = {n: dict(zip(points(n), values)) for n, values in DIRECT.items()}


# Even orders n = 2m >= 4. Array indices b and b ^ 1 are partners.
N = (1, 11, 3, 9, 5, 7)
D = (1, 7, 3, 11, 5, 9)
E = (1, 7, 11, 3, 9, 5)
CENTER = ((-11, -1, 9, 7, -5, -3), (-3, 1, -5, -9, -11, -7))

# Each record consists of the vectors P,Q,F,G,K.
DATA = {
    'A': ((13, -1, 17, 5, 23, -3), (13, 17, 5, 19, -3, 21),
          (7, 1, 9, 11, 21, -15), (-19, 9, 11, 7, -15, 23),
          (1, 11, 5, 3, 7, 9)),
    'B': ((15, 13, 19, 5, -3, 21), (1, 13, 5, 17, 21, -1),
          (9, 3, -19, 23, 11, 7), (15, 11, 23, -17, 7, 9),
          (11, 1, 3, 5, 9, 7)),
    '*': ((5, 15, 3, 9, 19, 13), (17, 1, 23, 15, -1, 7),
          (-21, 21, 17, 23, 7, -3), (13, -11, 9, 5, 11, 19),
          (5, 11, 1, 3, 9, 7)),
}


def kind(m, r):
    if r == 1 and m % 2:
        return '*'
    return 'B' if (m-r) % 2 else 'A'


def shift(r, x):
    if x > 11:
        return x + 12*(r-1)
    if x < -11:
        return x - 12*(r-1)
    return x


def right(m, b, t, r):
    """Twice the centered entry on the right half, t>0, column m+r."""
    if t == m:
        if not r:
            return CENTER[m % 2][b]
        return 12*r + DATA[kind(m, r)][4][b]
    j = min(t, 2*m-t)
    back = int(t > m)
    if not r or r == j:
        line = back if r else 2+back
        return shift(j, DATA[kind(m, j)][line][b])
    if r < j:
        return 12*r + N[b ^ back]
    u = (m-r) % 2
    return 12*r + (D, E)[back ^ u][b ^ u]


def top_digit(b):
    """Opposite offsets on X_(i+1) and Y_i."""
    v = (1, 3, 5)[(b//2 - 1 + b % 2) % 3]
    return -v if b % 2 else v


def even_value(n, b, t, s):
    m = n//2
    r = s-m if s >= m else m-1-s
    if t == 0:
        a = 12*r + 6 + top_digit(b)
        if s < m:
            a = -a
    elif s >= m:
        a = right(m, b, t, r)
    else:
        a = -right(m, b ^ 1, n-t, r)
    return 6*n*t + (6*n+1+a)//2


# Odd orders n = 16k+c >= 5. A ray (a,j,d) means a*k+j+d*r.
# A nonzero step denotes 0 <= r < k. A zero step denotes one term.
COEF = (-5, 5, 3, -3, 1, -1)
STEPS = (0, 12, 28, 40, 56, 68, 84, 96)
MARKS = ((0,)*6, (1, 1, 2, 0, -2, -1), (6,)*6, (-7, -7, -8, -6, -4, -5))
OFFSETS = ((5, 5, 3), (-4, 1, 1), (4, 4, 6), (15, 10, 10))


def sign(n, h):
    return 1 if h == 0 or (h-n) % 4 in (0, 3) else -1


def shade(n, b, t, s):
    w = (-1 if min(t, s) % 2 else 1) * sign(n, abs(t-s))
    return (7 + COEF[b]*w)//2


def correction(n, h):
    return MARKS[0] if h == 0 and n % 4 == 1 else MARKS[(h-n) % 4]


def offset(n, h):
    if h == 0:
        return (5, 5, 5) if n % 4 == 1 else (-3, 0, -1)
    return OFFSETS[(h-n) % 4]


def positions(c):
    """Column rays in the order of the records in odd-pairs.json."""
    length, m = divmod(c, 4)
    for j in range(m):
        yield 0, j, 0
    for group in range(4):
        base = m + group*length
        for j in range(4):
            yield 4*group, base+j, 4
        for j in range(length):
            yield 4*(group+1), base+j, 0


def load_pairs():
    data = json.loads(Path(__file__).with_name("odd-pairs.json").read_text(encoding="utf-8"))
    if set(data) != {str(c) for c in range(5, 20, 2)}:
        raise ValueError("expected the eight odd families")
    families = {}
    for key, records in data.items():
        c = int(key)
        if len(records) != c+16:
            raise ValueError(f"incorrect record count for c={c}")
        family = []
        for pos, record in zip(positions(c), records):
            if (len(record) != 6 or any(type(v) is not int for v in record)
                    or any(not 0 <= p < len(STEPS)-bool(pos[2]) for p in record[::2])):
                raise ValueError(f"invalid pair record for c={c} at {pos}")
            family.append((pos, tuple(record)))
        families[c] = tuple(family)
    return families


PAIRS = load_pairs()


def top_ray(c, pos, record, b):
    """Recover the first row from three pairs (p,v), one per direction.

    Each pair specifies X_(i+1). Subtraction from the prescribed pair
    sum gives Y_i. The offset is constant on each column ray.
    """
    a, j, d = pos
    i = (b//2 - 1 + b % 2) % 3
    p, v = record[2*i:2*i+2]
    slope = STEPS[p]
    step = STEPS[p+1] - slope if d else 0
    if b % 2 == 0:
        return slope, v, step
    return 7*a+40-slope, 7*j+(5*c-1)//2+offset(c, j)[i]-v, 7*d-step


def odd_value(n, b, t, s):
    if t:
        extra = correction(n, s)[b] if t == 1 else 0
        return 6*n*t + 6*s + shade(n, b, t, s) + extra

    k, residue = divmod(n-5, 16)
    c = residue+5
    for pos, record in PAIRS[c]:  # At most 35 records, including when k = 0.
        a, j, d = pos
        delta = s - (a*k+j)
        if d:
            r, remainder = divmod(delta, d)
            if remainder or not 0 <= r < k:
                continue
        elif delta == 0:
            r = 0
        else:
            continue
        u, v, w = top_ray(c, pos, record, b)
        return u*k + v + w*r
    raise ValueError("column not covered by the pair records")


def rounding(n, j):
    """Twice the signed deviation from the mean on strip j of any axis."""
    if n % 2 == 0:
        return 0
    return -1 if (j if j <= n else j-n) % 2 else 1


class Board:
    """A labelling with random access and streaming enumeration."""

    def __init__(self, n):
        check_order(n)
        self.n = n
        self.total = 6*n*n
        self.doubled = 3*n*(self.total+1)
        self.target = self.doubled//2

    def strip_sum(self, j):
        if type(j) is not int or not 0 <= j < 2*self.n:
            raise ValueError("strip index out of range")
        return (self.doubled + rounding(self.n, j))//2

    def value(self, x, y, z):
        n = self.n
        cell = x, y, z
        if (any(type(q) is not int for q in cell) or min(cell) < 0
                or max(cell) >= 2*n or x+y+z not in (3*n-2, 3*n-1)):
            raise ValueError("not a triangle of this hexagon")
        if n <= 3:
            return SMALL[n][cell]
        b, t, s = address(n, cell)
        return odd_value(n, b, t, s) if n % 2 else even_value(n, b, t, s)

    def rows(self):
        """Yield (x, y, z, label) in lexicographic coordinate order."""
        for cell in points(self.n):
            yield (*cell, self.value(*cell))

    def check(self):
        """Recompute all strip and prefix sums in the original coordinates."""
        n = self.n
        seen = bytearray(self.total+1)
        sums = [[0]*(2*n) for _ in range(3)]
        previous = (-1, -1, -1)
        count = 0
        for x, y, z, v in self.rows():
            cell = x, y, z
            if cell <= previous:
                raise ValueError(f"repeated or unordered triangle {cell}")
            previous = cell
            if type(v) is not int or not 1 <= v <= self.total or seen[v]:
                raise ValueError(f"invalid or duplicate label {v} at {cell}")
            seen[v] = 1
            count += 1
            sums[0][x] += v
            sums[1][y] += v
            sums[2][z] += v
        if count != self.total:
            raise ValueError(f"incorrect triangle count {count}")
        for axis, lines in enumerate(sums):
            prefix = 0
            for j, value in enumerate(lines):
                if value != self.strip_sum(j):
                    raise ValueError(f"incorrect sum on axis {axis}, strip {j}")
                prefix += value
                if abs(2*prefix - (j+1)*self.doubled) != (j+1)*n % 2:
                    raise ValueError(f"incorrect prefix on axis {axis} through strip {j}")
        return count

    def save(self, path):
        """Stream a complete board to a new CSV file."""
        with Path(path).open("x", encoding="utf-8", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(("x", "y", "z", "label"))
            writer.writerows(self.rows())


def label(n, x, y, z):
    return Board(n).value(x, y, z)


def board(n):
    return Board(n).rows()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="positive side length")
    parser.add_argument("--cell", nargs=3, type=int, metavar=("X", "Y", "Z"),
                        help="evaluate one triangle")
    parser.add_argument("--check", action="store_true", help="verify the full board")
    parser.add_argument("--csv", type=Path, help="write the full board to a new file")
    args = parser.parse_args()
    try:
        b = Board(args.n)
        expected = str(b.target) if b.n % 2 == 0 else f"{b.target} or {b.target+1}"
        print(f"order {b.n} | {b.total} triangles | {6*b.n} strips | sum {expected}")
        if args.cell is not None:
            print(b.value(*args.cell))
        if args.check:
            b.check()
            print("PASS  labels, strips and prefixes")
        if args.csv is not None:
            b.save(args.csv)
    except (ValueError, OSError, OverflowError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
