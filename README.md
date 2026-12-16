# Magic T-hexagons and optimal strip sums

**Research led by Seokmin (William) Sung** · 16 December 2026

[Read the paper (PDF)](paper/Magic-T-Hexagons.pdf) · [Browse the LaTeX source](paper/tex) · [Download the source (ZIP)](https://github.com/WilliamSung82/magic-t-hexagons/raw/refs/heads/main/paper/Magic-T-Hexagons-LaTeX.zip)

Tile a regular hexagon of side $n$ by unit equilateral triangles. Label its $6n^2$ triangles with $1,2,\ldots,6n^2$ once each. Can every strip parallel to a side have the same sum, simultaneously in all three directions?

## Research and Contributions

We set out to resolve a question raised by Harborth and Krause in 2005 concerning the existence of magic T-hexagons of arbitrary even order.

We extended the scope of the original problem to address a more general question. How close can we come to perfect balance when exact equality is impossible?

Our work brings both cases together in a single theorem covering every positive integer side length. We establish the necessary and sufficient conditions for perfect equality and determine the optimal balance achievable in all remaining cases.

We formalized and verified the results in Lean 4, with additional computational verification in Python.

AI-assisted methods contributed to the development of the mathematical constructions and proofs, manuscript preparation, and computational verification.

## The result

**Exactly the positive even sides work.** At every odd side a single labelling attains the nearest possible integer on every strip and every prefix of strips in all three directions. The unit cells are triangles.

There are $2n$ strips per direction, with mean $M=3n(6n^2+1)/2$. All strip sums equal $M$ at even orders. At odd orders our labelling gives the following doubled errors for strip $j$, numbered from zero along three inward normals $120$ degrees apart.

$$
2(S_j-M)=\begin{cases}(-1)^j&0\le j\le n,\\(-1)^{j-n}&n<j<2n.\end{cases}
$$

Successive pairs starting at an even index sum to $2M$. Thus every prefix of $k$ strips has a total as close to $kM$ as integrality permits. At side 2 all twelve strips sum to 75. At side 3 the sums in each direction are 248, 247, 248, 247, 247, 248.

Harborth and Krause ask about board indices $N=4t$ for $t\ge4$ in [Magic Euclidean Gameboards](https://www.researchgate.net/publication/268858445_Magic_Euclidean_gameboards), Section 3, after Table 3. Their index is $N=2n$ here. This construction treats every positive side, including those indices. It gives an existence theorem and a labelling algorithm. Counting distinct solutions is a separate problem.

## Check the formal proofs

The [main result](lean/Hex/Optimal.lean) combines [paired rows for even sides](lean/Hex/Short.lean) with [eight families for odd sides](lean/Hex/OddOrders.lean). The [audit](lean/Audit.lean) checks the statement against a direct scan of all admissible cell triples. The package also gives a [second construction for even sides](lean/Hex/AllOrders.lean).

Use [elan](https://lean-lang.org/install/) and Git. The project pins Lean 4.34.1 and Mathlib v4.34.1. Dependency setup needs internet access.

~~~sh
cd lean
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Data.Finset.Card Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Range Mathlib.Data.List.Perm.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build Hex
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh -v Hex
~~~

The proof uses no external solver at verification time. The audit checks all declarations from the project modules and the audit statements against the standard axiom list. See the [Lean guide](lean/README.md).

## Generate and check boards

With Python 3.9 or newer, run these commands from the repository root. No third-party Python packages are required.

~~~sh
python3 python/magic_t.py 3 --check
python3 python/magic_t.py 10 --check --csv side10.csv
python3 python/magic_t.py 1000000 --cell 0 1000000 1999999
python3 python/verify.py
~~~

The last command checks the finite identities and tests orders 1 to 104. The single-cell command computes a label without generating the board. See the [generator guide](python/README.md).
