import Hex
import Lean.Util.CollectAxioms

/-! This independent statement enumerates the triples by scanning the whole
box. Both even constructions are checked against the same specification.
The signed profile and prefix errors use the same coordinate projections. -/
namespace Audit

abbrev Cell := ℕ × ℕ × ℕ
abbrev Labelling := List (Cell × ℕ)

def points (n : ℕ) : List Cell :=
  (List.range (2*n)).flatMap fun x =>
    (List.range (2*n)).flatMap fun y =>
      ((List.range (2*n)).filter fun z =>
        x+y+z == 3*n-2 || x+y+z == 3*n-1).map fun z => (x,y,z)

def strip (g : Labelling) (axis : Cell → ℕ) (j : ℕ) : ℕ :=
  (g.map fun pair => if axis pair.1 = j then pair.2 else 0).sum

def fulfills (n M : ℕ) (g : Labelling) : Prop :=
  (g.map Prod.fst).Perm (points n) ∧
  (g.map Prod.snd).Perm ((List.range (6*n^2)).map (· + 1)) ∧
  ∀ j ∈ List.range (2*n),
    strip g (fun c => c.1) j = M ∧
    strip g (fun c => c.2.1) j = M ∧
    strip g (fun c => c.2.2) j = M

theorem rules (n M : ℕ) (g : Labelling) : fulfills n M g ↔ Hex.TMagic n M g := by
  unfold Hex.TMagic
  rw [Hex.tCells_eq]
  rfl

theorem exact (n M : ℕ) (hn : 0 < n) :
    (∃ g, fulfills n M g) ↔ n % 2 = 0 ∧ 2*M = 3*n*(6*n^2+1) := by
  rw [← Hex.magicT_short hn]
  exact exists_congr (rules n M)

theorem allSizes (n : ℕ) (hn : 0 < n) :
    (∃ M g, fulfills n M g) ↔ n % 2 = 0 := by
  rw [← Hex.magicT_short_iff hn]
  exact exists_congr fun M => exists_congr (rules n M)

theorem exactAlternative (n M : ℕ) (hn : 0 < n) :
    (∃ g, fulfills n M g) ↔ n % 2 = 0 ∧ 2*M = 3*n*(6*n^2+1) := by
  rw [← Hex.magicT_spectrum hn]
  exact exists_congr (rules n M)

theorem allSizesAlternative (n : ℕ) (hn : 0 < n) :
    (∃ M g, fulfills n M g) ↔ n % 2 = 0 := by
  rw [← Hex.magicT_iff_even hn]
  exact exists_congr fun M => exists_congr (rules n M)


/-- The strengthened conclusion uses the direct scan, axis by axis.
All equalities compare integers, so no convention for ties is needed. -/
def tight (n : ℕ) (g : Labelling) (axis : Cell → ℕ) : Prop :=
  let numerator : ℤ := 3*(n:ℤ)*(6*(n:ℤ)^2+1)
  (∀ j < 2*n,
     |2*(strip g axis j : ℤ) - numerator| = ((n%2 : ℕ) : ℤ)) ∧
  (∀ k ≤ 2*n,
     |2*((∑ j ∈ Finset.range k, strip g axis j : ℕ) : ℤ) - (k:ℤ)*numerator| =
       (((k%2)*(n%2) : ℕ) : ℤ))

theorem best (n : ℕ) (hn : 0 < n) :
    ∃ g : Labelling, (g.map Prod.fst).Perm (points n) ∧
      (g.map Prod.snd).Perm ((List.range (6*n^2)).map (· + 1)) ∧
      tight n g (fun c => c.1) ∧ tight n g (fun c => c.2.1) ∧ tight n g (fun c => c.2.2) := by
  obtain ⟨g,⟨hc,hl⟩,h⟩ := Hex.magicT_optimal hn
  rw [Hex.tCells_eq] at hc
  exact ⟨g,hc,hl,h Hex.X (Or.inl rfl),h Hex.Y (Or.inr (Or.inl rfl)),
    h Hex.Z (Or.inr (Or.inr rfl))⟩

def ordered (n : ℕ) (g : Labelling) (axis : Cell → ℕ) : Prop :=
  ∀ j < 2*n, 2 * (strip g axis j : ℤ) = 3*(n:ℤ)*(6*(n:ℤ)^2+1) +
    (if n%2 = 0 then 0 else if j ≤ n then (if j%2 = 0 then 1 else -1)
     else (if (j-n)%2 = 0 then 1 else -1))

/-- On the very same filling, retain both the signed profile and all sharp bounds. -/
theorem profile (n : ℕ) (hn : 0 < n) :
    ∃ g : Labelling, (g.map Prod.fst).Perm (points n) ∧
      (g.map Prod.snd).Perm ((List.range (6*n^2)).map (· + 1)) ∧
      ∀ axis : Cell → ℕ, axis = (fun c => c.1) ∨ axis = (fun c => c.2.1) ∨
        axis = (fun c => c.2.2) → ordered n g axis ∧ tight n g axis := by
  obtain ⟨g,⟨hc,hl⟩,hp⟩ := Hex.magicT_profile hn
  rw [Hex.tCells_eq] at hc
  refine ⟨g,hc,hl,?_⟩
  intro axis hd
  refine ⟨hp axis hd, ?_, Hex.profile_prefix hp axis hd⟩
  intro j hj
  change |2*(Hex.line g axis j : ℤ) - Hex.tTotal n| = _
  rw [hp axis hd j hj, add_sub_cancel_left, Hex.tError_size]

theorem lowerBound (n k v : ℕ) :
    (((k%2)*(n%2) : ℕ) : ℤ) ≤ |2*(v:ℤ) - (k:ℤ)*(3*(n:ℤ)*(6*(n:ℤ)^2+1))| :=
  Hex.rounded_lower_bound n k v

open Hex.Rh.OddT in
theorem oddRecords :
    ([scheme5, scheme7, scheme9, scheme11, scheme13, scheme15, scheme17, scheme19].map
      (fun p => p.fs.length)).sum = 224 := by decide +kernel

end Audit

#check Audit.allSizes
#check Audit.exact
#check Audit.allSizesAlternative
#check Audit.exactAlternative
#check Audit.profile
#check Audit.best
#check Audit.lowerBound
#check Audit.oddRecords

#print axioms Audit.allSizes
#print axioms Audit.exact
#print axioms Audit.allSizesAlternative
#print axioms Audit.exactAlternative
#print axioms Audit.profile
#print axioms Audit.best
#print axioms Hex.magicT_short_iff
#print axioms Hex.magicT_short
#print axioms Hex.magicT_odd
#print axioms Hex.magicT_profile
#print axioms Hex.profile_prefix
#print axioms Hex.magicT_optimal
#print axioms Hex.rounded_lower_bound
#print axioms Hex.magicT_iff_even
#print axioms Hex.magicT_spectrum

#print axioms Hex.Count.paired_six_blocks
#print axioms Hex.Count.count_by_recurrence
#print axioms Hex.Count.count_by_subsets
#print axioms Hex.Count.twelve_classes
#print axioms Hex.Count.force_target
#print axioms Hex.Count.no_odd_classes
#print axioms Hex.Count.allocation_count
#print axioms Hex.Count.fiber_size
#print axioms Hex.Count.local_tests
#print axioms Hex.Count.subsetCount_eq_dp
#print axioms Hex.Count.local_delta
#print axioms Hex.Count.symmetry_count
#print axioms Hex.Count.labelled_count

/- Check every declaration in every imported Hex module, including private
helpers, table checks and direct witnesses, as well as the audit itself. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut decls := #[``Audit.Cell, ``Audit.Labelling, ``Audit.points, ``Audit.strip,
    ``Audit.fulfills, ``Audit.rules, ``Audit.exact, ``Audit.allSizes,
    ``Audit.exactAlternative, ``Audit.allSizesAlternative, ``Audit.ordered, ``Audit.tight,
    ``Audit.profile, ``Audit.best, ``Audit.lowerBound, ``Audit.oddRecords]
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`Hex).isPrefixOf modName then
      decls := decls ++ data.constNames
  for required in #[
      ``Hex.Count.paired_six_blocks,
      ``Hex.Count.count_by_recurrence,
      ``Hex.Count.count_by_subsets,
      ``Hex.Count.twelve_classes,
      ``Hex.Count.force_target,
      ``Hex.Count.no_odd_classes,
      ``Hex.Count.allocation_count,
      ``Hex.Count.fiber_size,
      ``Hex.Count.local_tests,
      ``Hex.Count.subsetCount_eq_dp,
      ``Hex.Count.local_delta,
      ``Hex.Count.symmetry_count,
      ``Hex.Count.labelled_count,
      ``Hex.magicT_short_exists, ``Hex.magicT_short, ``Hex.magicT_short_iff,
      ``Hex.magicT_odd, ``Hex.magicT_profile, ``Hex.profile_pairs, ``Hex.profile_prefix,
      ``Hex.magicT_optimal, ``Hex.rounded_lower_bound, ``Hex.magicT_exists,
      ``Hex.magicT_iff_even, ``Hex.magicT_spectrum] do
    unless decls.contains required do
      throwError "Missing declaration {required}"
  for decl in decls do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  logInfo m!"Passed axiom checks for {decls.size} declarations."
