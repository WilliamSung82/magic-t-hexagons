# Magic T-hexagons

Use Python 3.9 or later with the standard library. Keep `magic_t.py`,
`verify.py` and `odd-pairs.json` together. Run from their directory.

```sh
python3 -B magic_t.py 1000000000001 --cell 0 1000000000001 2000000000001
python3 -B magic_t.py 12 --check --csv order12.csv
python3 -B verify.py
```

Coordinates start at zero. Each lies below `2*n` and their sum is
`3*n-2` or `3*n-1`. The CLI prints a summary and, with `--cell`, the label
on the next line. A single lookup uses a bounded number of integer
operations. Integer sizes grow with the order.

`Board(n).value(x,y,z)` evaluates one cell. `Board(n).rows()` streams
`x,y,z,label` in lexicographic order. CSV output requires a new file.
Both CSV and `--check` visit all `6*n*n` cells. The check also uses one
byte per possible label and keeps strip totals for each axis.

Orders 1–3 use direct labels. Larger even orders use paired rows.
For odd orders `n = 16*k+c`, the JSON key is the odd integer `c` from 5
through 19. Each record contains three successive pairs `(p,v)` in
direction order. Only the first row needs these records.

`verify.py` checks the finite identities by exact coefficient and
period comparisons, then checks every label, strip and prefix for
orders 1–104. Checks stay active under `-O`. The general reduction to
the finite identities is given in the manuscript.

## Enumeration in this revision

Run cuts.py for the orientation factors of fixed allocations, completions.py
for the exact constant-term calculation with labels above 6n fixed, and
switches.py for the independent local variations. The restricted counts
give lower bounds on the total for even n ≥ 4. See the top-level README and
Sections 13–18 of the manuscript for the precise scope.
