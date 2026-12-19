# Reading the Lean 4.34.1 proofs

Start with `Hex.Tri` for the cell and strip definitions and `Hex.RhBridge` for the shared geometry.
In `Hex.Short`, paired rows and the three exchanges in `Hex.Short.Core` give the even spectrum `Hex.magicT_short`. Order 2 uses `Hex.TCase02`.
In `Hex.OddOrders`, `Hex.OddSmall` handles orders 1 and 3. `Hex.OddCertificate` verifies the eight families in `Hex.OddTables` for every parameter.
Read `Hex.Optimal` for `Hex.magicT_profile`, then `Hex.profile_pairs`, `Hex.profile_prefix`, `Hex.rounded_lower_bound` and `Hex.magicT_optimal`. Errors are doubled so every equality uses integers.
The supplement in `Hex.AllOrders` proves `Hex.magicT_spectrum` by the longer even construction. Only the root `Hex.lean` brings both proofs together.
In `lean/Audit.lean`, a direct box scan checks both spectra and the common profile with its prefix bounds. The audit also counts the 224 odd records and checks axiom dependencies.

For enumeration, start with `Hex.Count.count_by_recurrence` in [Hex/Count.lean](Hex/Count.lean).
The files under [Hex/Count](Hex/Count/) develop the action of the twelve symmetries, the paired allocations, the independent cut factors and the subset recurrence. The formal scope of the fixed-label result is described in Section 18 of the paper.
