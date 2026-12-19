"""Count completions that fix every label greater than 6n in the even construction.

These are exact family counts, hence lower bounds on unrestricted counts.
The formula applies only to the construction for even n >= 4.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import factorial
from magic_t import Board


def require(test, message):
    if not test:
        raise ValueError(message)


def cells(n, r):
    for i, b in product(range(3), (0,1)):
        t = (n-1-r, n-1+b, n+r)
        yield t[-i:]+t[:-i]


def central(v):
    pair = [v[2*i] + v[2*i+1] for i in range(3)]
    return tuple(2*(v[2*i] + pair[(i+1)%3])-21 for i in range(3))


def steps():
    return tuple(tuple(a*b for a,b in zip(p,s))
                 for p in permutations((1,3,5)) for s in product((-1,1), repeat=3))


def term(n):
    """Constant term of G times W^(n-1), pruning states that cannot return to 0."""
    require(n >= 4 and n % 2 == 0, 'a positive even side of at least four is required')
    W = steps()
    G = Counter(central(v) for v in permutations(range(1,7)))
    require(len(set(W)) == 48 and sum(G.values()) == factorial(6), 'generating functions')
    for remaining in range(n-2, -1, -1):
        new = defaultdict(int)
        limit = 5*remaining
        for (x,y,z), count in G.items():
            for a,b,c in W:
                if abs(x+a) <= limit and abs(y+b) <= limit and abs(z+c) <= limit:
                    new[x+a,y+b,z+c] += count
        G = new
    return G.get((0,0,0), 0)


def template(n):
    board = {(x,y,z):v for x,y,z,v in Board(n).rows()}
    positions = [tuple(cells(n,r)) for r in range(n)]
    require(sorted(board[c] for row in positions for c in row) == list(range(1,6*n+1)),
            'free positions')
    for i in range(3):
        require(sum(board[row[2*i]] for row in positions) == n*(6*n+1)//2, 'central half')
        for r,row in enumerate(positions):
            require(board[row[2*i]] + board[row[2*i+1]] == 12*r+7, 'pair sum')
    anchor = (n-2,n+1,n-1)
    require(board[anchor] > 6*n, 'anchor must be fixed')
    orbit = set(permutations(anchor)) | set(permutations(tuple(2*n-1-i for i in anchor)))
    require(len(orbit) == 12, 'anchor stabilizer')
    return board, positions


def enumerate_four():
    """Build every accepted completion at side four and verify its actual strip sums."""
    n = 4
    board, positions = template(n)
    centers = defaultdict(list)
    for v in permutations(range(1,7)):
        centers[central(v)].append(v)
    W = steps()
    seen = set()
    for choice in product(W,repeat=3):
        z = tuple(-sum(v) for v in zip(*choice))
        if z not in centers:
            continue
        for r,w in enumerate(choice,1):
            row = []
            for d in w:
                lo = (12*r+7+d)//2
                row.extend((lo,12*r+7-lo))
            board.update(zip(positions[r], row))
        for v in centers[z]:
            board.update(zip(positions[0],v))
            require(sorted(board.values()) == list(range(1,97)), 'labels')
            rows = [0]*24
            for (x,y,z0),val in board.items():
                rows[x] += val
                rows[y+8] += val
                rows[z0+16] += val
            require(rows == [582]*24, 'strip sum')
            key = bytes(board[x] for row in positions for x in row)
            require(key not in seen, 'repeated completion')
            seen.add(key)
    return len(seen)


if __name__ == '__main__':
    for n in (4,6,8,10,12):
        template(n)
        result = term(n)
        print(f'side {n}: {result:,} completions with labels above {6*n} fixed', flush=True)
        if n == 4:
            require(enumerate_four() == result, 'side-four cross-check')
            print('PASS side 4: every labelled completion generated, distinct and checked against all 24 strips')
