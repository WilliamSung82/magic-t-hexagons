# Small-board checks

Run `python3 -B check.py` with Python 3.9+ and a C++17 compiler. Use a normal build without fast-math. All counts use integer arithmetic.

**Side two.** The two C++ searches use the same horizontal split and different matching relations. A half consists of rows of lengths five and seven, each with sum 75. In local order the pairs of other coordinates are

    13 23 22 32 31
    03 13 12 22 21 31 30

The other half has all three coordinates complemented in 3. A correct half uses a 12-element subset of 1 through 24 with sum 150. The two outer diagonal deficits force two single labels in the opposite half. For a matching pair of halves, one inner strip in each oblique direction then determines the other by subtraction from 300.

The first search puts 1 in the upper half and orders the two pairs at the ends of the upper five-cell row by reflection. This leaves three representatives per class. The second requires the least label among the twelve vertex-incident cells at a particular such cell. This leaves one per class. The aggregate counts and the twelve bin counts are checked against [King and Baker, 2006, Table 2](https://doi.org/10.1017/S002555720017963X). The source of the benchmark CSV is the numerical column of that table. No benchmark number is supplied as input to the searches.

**Side four.** check_completion.cpp fixes the exterior labels 25 through 96 at the positions of the published construction. The three forced six-label blocks each allow 48 assignments. The six central cells allow 720 permutations before applying the final constraints. This program tests every one of the resulting 79,626,240 assignments. See Section 15 for the argument that these candidates exhaust the fixed-exterior problem.

The unrestricted side-four count is unknown to this calculation.
