"""Check each independent switch on the even construction. Run python3 -B switches.py.

The bound multiplies the exact fixed-exterior count by the number of switch
choices. We check each choice separately, without enumerating their product.
"""
from itertools import permutations, product
from math import comb

from completions import central, require, steps, template, term
from magic_t import address


def options(n, at, j, r):
    """Generate patches in triangle coordinates. Omit the fixed heads for r > j."""
    m = n // 2
    pairs = ((1, 11), (3, 9), (5, 7)) if r < j else ((3, 11), (5, 9))
    for order in permutations(pairs):
        for flips in product((0, 1), repeat=len(order)):
            patch = {}
            for k, ((x, y), flip) in enumerate(zip(order, flips), 3-len(order)):
                for b, digit in ((2*k + flip, x), (2*k + 1-flip, y)):
                    a = 12*r + digit
                    # U_b and V_bar(b) agree on the changing components.
                    for h, t in ((b, j), (b ^ 1, n-j)):
                        patch[at[h, t, m+r]] = 6*n*t + (6*n+1+a)//2
                        patch[at[h ^ 1, n-t, m-1-r]] = 6*n*(n-t) + (6*n+1-a)//2
            yield patch


def strips(n, labels):
    sums = [0] * (6*n)
    for (x, y, z), v in labels.items():
        sums[x] += v
        sums[2*n+y] += v
        sums[4*n+z] += v
    return sums


def check(n):
    # template uses Board(n).rows() and checks the free pairs and anchor orbit.
    board, rows = template(n)
    at = {address(n, p): p for p in board}
    require(len(at) == 6*n*n and sorted(board.values()) == list(range(1, 6*n*n+1)),
            'original labels or addresses')
    target = [3*n*(6*n*n+1)//2] * (6*n)
    require(strips(n, board) == target, 'original strips')
    anchor = (n-2, n+1, n-1)
    require(at[0, 1, 1] == anchor, 'anchor address')
    used = {p for row in rows for p in row}
    require(used == {p for p in board if address(n, p)[1] == 0}, 'free cells')

    # Confirm that the original free row occurs in the constant term.
    g = central([board[p] for p in rows[0]])
    vectors = [tuple(2*board[p]-12*r-7 for p in row[::2])
               for r, row in enumerate(rows[1:], 1)]
    require(set(vectors) <= set(steps()) and all(sum(c) == 0 for c in zip(g, *vectors)),
            'original completion')

    m = n // 2
    factor, tested = 1, 0
    for j, r in permutations(range(1, m), 2):
        patches = list(options(n, at, j, r))
        cells = sorted(patches[0])
        where = f'n={n}, j={j}, r={r}'
        require(len(cells) == (24 if r < j else 16) and used.isdisjoint(cells),
                'overlapping or incomplete switch ' + where)
        used.update(cells)
        original = {p: board[p] for p in cells}
        require(original in patches, 'original missing ' + where)
        seen = set()
        for patch in patches:
            require(patch.keys() == original.keys(), 'support ' + where)
            for t in (j, n-j):
                row = [p for p in cells if address(n, p)[1] == t]
                require(sorted(patch[p] for p in row) == sorted(board[p] for p in row),
                        'row labels ' + where)
            require(strips(n, board | patch) == target, 'strip sums ' + where)
            seen.add(tuple(patch[p] for p in cells))
        require(len(seen) == len(patches) == (48 if r < j else 8), 'choices ' + where)
        factor *= len(seen)
        tested += len(seen)
    require(anchor not in used, 'anchor moved')
    require(factor == 384**comb(m-1, 2), 'switch factor')
    base = term(n)
    require(base > 0, 'empty completion family')
    print(f'PASS n={n}: {tested} local choices, B_{n}={base:,}, '
          f'C({n}) >= {base*factor:,}', flush=True)


if __name__ == '__main__':
    for side in (4, 6, 8, 10, 12):
        check(side)
