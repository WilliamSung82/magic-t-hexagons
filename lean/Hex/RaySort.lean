import Hex.RayDef

/-!
A kernel-reducible merge sort for lists of formal endpoints. Each ray contributes
one already ordered block. For soundness no ordering assumption is necessary,
since merging preserves the multiset even for unordered inputs.
-/

namespace Hex.Rh.RayCheck

/-- Tag, slope, intercept. -/
abbrev Endpoint := ℕ × ℕ × ℕ

private def le (x y : Endpoint) : Bool :=
  bif x.1 == y.1 then
    bif x.2.1 == y.2.1 then x.2.2.ble y.2.2 else x.2.1.ble y.2.1
  else x.1.ble y.1

-- Recurse structurally on each input, so the kernel can reduce closed tests.
private def mergeRow (x : Endpoint) (xs : List Endpoint)
    (next : List Endpoint → List Endpoint) : List Endpoint → List Endpoint
  | [] => x :: xs
  | y :: ys => bif le x y then x :: next (y :: ys) else y :: mergeRow x xs next ys

private def merge : List Endpoint → List Endpoint → List Endpoint
  | [] => id
  | x :: xs => mergeRow x xs (merge xs)

private theorem merge_perm (xs ys : List Endpoint) : (merge xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => exact .refl _
  | cons x xs ih =>
    induction ys with
    | nil => simp [merge, mergeRow]
    | cons y ys tail =>
      change (bif le x y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys).Perm _
      cases le x y
      · exact (tail.cons y).trans List.perm_middle.symm
      · exact (ih _).cons x

-- Slot i holds either an empty marker or a merge of 2^i input blocks.
private def push : List (List Endpoint) → List Endpoint → List (List Endpoint)
  | [], block => [block]
  | [] :: cs, block => block :: cs
  | c :: cs, block => [] :: push cs (merge block c)

private theorem push_perm (cs : List (List Endpoint)) (block : List Endpoint) :
    (push cs block).flatten.Perm (block ++ cs.flatten) := by
  induction cs generalizing block with
  | nil => simp [push]
  | cons c cs ih =>
    cases c with
    | nil => simp [push]
    | cons x xs =>
      simp only [push, List.flatten_cons, List.nil_append]
      exact (ih _).trans (by simpa only [List.append_assoc] using
        (merge_perm block (x :: xs)).append_right cs.flatten)

private def runs : List (List Endpoint) → List (List Endpoint)
  | [] => []
  | c :: cs => push (runs cs) c

private theorem runs_perm (cs : List (List Endpoint)) :
    (runs cs).flatten.Perm cs.flatten := by
  induction cs with
  | nil => exact .refl _
  | cons c cs ih => exact (push_perm (runs cs) c).trans (ih.append_left c)

private theorem fold_perm (cs : List (List Endpoint)) :
    (cs.foldr merge []).Perm cs.flatten := by
  induction cs with
  | nil => exact .refl _
  | cons c cs ih => exact (merge_perm c _).trans (ih.append_left c)

/-- Compare two collections of sorted blocks of endpoints. -/
def compareBlocks (cs ds : List (List Endpoint)) : Bool :=
  (runs cs).foldr merge [] == (runs ds).foldr merge []

theorem compareBlocks_sound {cs ds : List (List Endpoint)} (ok : compareBlocks cs ds = true) :
    cs.flatten.Perm ds.flatten := by
  have e := beq_iff_eq.mp ok
  exact ((fold_perm _).trans (runs_perm cs)).symm.trans
    (e.symm ▸ (fold_perm _).trans (runs_perm ds))

/-- Compare flat lists of endpoints, allowing arbitrary order. -/
def compareEndpoints (xs ys : List Endpoint) : Bool :=
  compareBlocks (xs.map fun x => [x]) (ys.map fun y => [y])

theorem compareEndpoints_sound {xs ys : List Endpoint} (ok : compareEndpoints xs ys = true) :
    xs.Perm ys := by
  have flat (ls : List Endpoint) : (ls.map fun x => [x]).flatten = ls := by
    induction ls with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simpa only [flat] using compareBlocks_sound ok

end Hex.Rh.RayCheck
