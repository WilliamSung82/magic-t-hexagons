# Magic T-hexagons and optimal strip sums

**Seokmin (William) Sung** · v2 · 19 December 2026

[Paper (PDF)](paper/Magic-T-Hexagons.pdf) · [LaTeX source](paper/tex/C-minimalist.tex) · [LaTeX archive](paper/Magic-T-Hexagons-LaTeX.zip) · [Lean proofs](lean/Hex/Count.lean) · [Zenodo](https://doi.org/10.5281/zenodo.25412929)

We label the unit triangles of a regular hexagon of side n with the integers from 1 through 6n². Every strip in each of the three directions must have the same sum. We count two labellings as one when rotating or reflecting the board takes one to the other.

## Results and limits

- **Sections 1–12** give a magic labelling exactly at positive even orders. At every positive odd order, a single labelling attains the optimal error on individual strips and on every initial segment in each direction.
- **Sections 13–14** give an exact finite formula for the unrestricted count. Sorting the two labels of each lozenge leaves one orientation bit. The bits fall into independent groups, one per cut. The same cut sizes occur in any fixed lozenge tiling. With one allocation fixed, the factors are one-dimensional subset sums. The remaining outer sum has (6n²)! / 2^(3n²) terms.
- **Sections 15–16** count all completions of the constructed board for even n ≥ 4 when labels above 6n stay fixed. Independent changes to other rows give a further lower bound.
- **Sections 17–18** describe the formal and computational checks. The unrestricted total at side four remains undetermined.

| Side | Exact completions with labels above 6n fixed | Unrestricted classes |
|---:|---:|---:|
| 2 | Construction for this family starts at 4 | 59,674,527, reproduced from King and Baker |
| 4 | 90,576 | At least 90,576 |
| 6 | 119,526,960 | At least 45,898,352,640 |
| 8 | 190,019,274,480 | At least 10,759,481,140,885,585,920 |

The side-two benchmark is [King and Baker, Mathematical Gazette 90 (2006), Table 2](https://doi.org/10.1017/S002555720017963X). Long's [magic-square preprint, page 7](https://hexagonmath.org/pdf/2612.02747v1#page=7) also uses adjacent swaps and prefix deficits. Here every triangle belongs to a pair and the orientation variables are partitioned among all three axes. See the paper for further related work.

## Checking the proofs

The paper cites [revision `34b961a`](https://github.com/WilliamSung82/magic-t-hexagons/tree/34b961ad16bde27c81a3ae11a7869dd1db8f648d) for the Lean proofs and the Python and C++ programs. The same code is included in this release.

Install Lean through [elan](https://lean-lang.org/install/) and use Git. Lean and Mathlib are pinned to v4.34.1. The first dependency setup requires internet access. Run the commands from this directory.

~~~sh
cd lean
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Group.Finset.Pi Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Data.Finset.Card Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Range Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Perm Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Quotient Mathlib.Data.Fintype.Sigma Mathlib.Data.Fintype.Sum Mathlib.Data.List.Perm.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build Hex
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh -v Hex
cd ..
~~~

The audit checks the declarations for dependencies on axioms. It permits only `propext`, `Classical.choice` and `Quot.sound`.

The theorem `Hex.Count.count_by_recurrence` counts actual equivalence classes of bijections on the triangular coordinate set. The factors in Lean use an exact subset recurrence. The manuscript also describes those factors with polynomial coefficients. `Hex.Count.paired_six_blocks` proves the block conclusion under the stated injectivity, range and pair-sum conditions. The fixed-exterior argument, its generating function, the full lower bound, the extension to arbitrary tilings and operation counts have written proofs. The C++ and Python calculations are separate from the Lean proof.

## Reproducing the numbers

Python 3.9+ with its standard library is sufficient for the first four commands. The fifth needs a C++17 compiler, Clang or GCC, with thread support. Set CXX to the compiler executable if necessary.

~~~sh
python3 -B python/verify.py
python3 -B python/cuts.py
python3 -B python/completions.py
python3 -B python/switches.py
python3 -B benchmark/check.py
~~~

- The first program checks the construction tables and tests the resulting boards through side 104.
- The cut test compares every orientation on 67 distinct side-two allocations, then checks samples at larger sizes. It does not iterate the entire unrestricted sum.
- The completion program evaluates the constant term and constructs every accepted side-four completion. The switch tests check each local change separately.
- The benchmark builds two side-two counters with different symmetry reductions. They share a half-board decomposition. It compares twelve bins against the published table after both searches finish. A third program checks all 79,626,240 remaining candidates at side four under the fixed-exterior restriction.

## Constructing a board

Run `python3 -B python/magic_t.py 12 --check` to generate and verify a side-twelve example. See the [Python guide](python/README.md) for single-cell queries and CSV export.

## Building the paper

Run the following from the repository root with Tectonic installed. In the standalone LaTeX archive the same files are in `source/`.

~~~sh
cd paper/tex
tectonic C-minimalist.tex
~~~

## How to cite

Sung, Seokmin (William). (2026). *Magic T-hexagons and optimal strip sums* (v2) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25412929](https://doi.org/10.5281/zenodo.25412929)

~~~bibtex
@misc{sung2026magicthexagons,
  author = {Sung, Seokmin (William)},
  title = {Magic {T}-hexagons and optimal strip sums},
  year = {2026},
  publisher = {Zenodo},
  note = {Preprint, v2},
  doi = {10.5281/zenodo.25412929},
  url = {https://doi.org/10.5281/zenodo.25412929}
}
~~~

The [original preprint (v1)](https://doi.org/10.5281/zenodo.25277430) covers the construction and optimal balance. Cite v2 for the enumeration and completion results.

## Research and contributions

Seokmin (William) Sung conceived and led this study. He set out to treat even and odd sides in a single theorem, then extended the inquiry to counting solutions up to rotation and reflection. He directed the formal verification in Lean and the computational checks. AI tools assisted in developing the constructions and proofs, writing the manuscript and code, and verifying the results.
