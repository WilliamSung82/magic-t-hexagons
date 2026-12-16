import Hex.Basic

namespace Hex

/- The well-founded recursion in List.merge does not reduce in the kernel.
   Recurse structurally on an upper bound instead, and prove agreement with
   the library functions so we can use List.mergeSort_perm. -/
private def merge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    bif Nat.ble x y then x :: merge k xs (y :: ys)
    else y :: merge k (x :: xs) ys

private theorem merge_eq (k : ℕ) (xs ys : List ℕ) (h : xs.length + ys.length ≤ k) :
    merge k xs ys = xs.merge ys Nat.ble := by
  induction k generalizing xs ys with
  | zero =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [merge, List.nil_merge, List.nil_append]
  | succ k ih =>
    cases xs with
    | nil => rw [merge, List.nil_merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        rw [merge, List.merge.eq_3, Bool.cond_eq_ite]
        simp only [List.length_cons] at h
        rw [ih xs (y :: ys) (by simp only [List.length_cons]; omega),
            ih (x :: xs) ys (by simp only [List.length_cons]; omega)]

/-- Sort a prefix and return the untouched suffix. This avoids traversing
the two halves again to compute their lengths and split the input. -/
private def sortPrefix : ℕ → ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, xs => ([], xs)
  | _ + 1, 0, xs => ([], xs)
  | _ + 1, 1, [] => ([], [])
  | _ + 1, 1, x :: xs => ([x], xs)
  | k + 1, n + 2, xs =>
    let len := n + 2
    let l := sortPrefix k ((len + 1) / 2) xs
    let r := sortPrefix k (len / 2) l.2
    (merge len l.1 r.1, r.2)

private theorem sortPrefix_eq (k n : ℕ) (xs ys : List ℕ) (h : n ≤ k) (hn : xs.length = n) :
    sortPrefix k n (xs ++ ys) = (xs.mergeSort Nat.ble, ys) := by
  induction k generalizing n xs ys with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs n
    rw [List.mergeSort.eq_1]; rfl
  | succ k ih =>
    subst n
    match xs with
    | [] => rw [List.mergeSort.eq_1]; rfl
    | [x] => rw [List.mergeSort.eq_2]; rfl
    | x :: y :: xs =>
      let len := xs.length + 2
      let lr := List.MergeSort.Internal.splitInTwo (n := len) ⟨x :: y :: xs, rfl⟩
      have split : lr.1.val ++ lr.2.val = x :: y :: xs := by
        simp [lr, List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd]
      have hk : len ≤ k + 1 := h
      rw [List.mergeSort.eq_3]
      change sortPrefix (k + 1) (xs.length + 2) ((x :: y :: xs) ++ ys) =
        ((lr.1.val.mergeSort Nat.ble).merge (lr.2.val.mergeSort Nat.ble) Nat.ble, ys)
      rw [← split, List.append_assoc, sortPrefix]
      rw [ih _ _ _ (by omega) lr.1.property]
      rw [ih _ _ _ (by omega) lr.2.property]
      rw [merge_eq]
      rw [List.length_mergeSort, List.length_mergeSort, lr.1.property, lr.2.property]
      omega

private def mergeSort (xs : List ℕ) := (sortPrefix xs.length xs.length xs).1

private theorem mergeSort_eq (xs : List ℕ) : mergeSort xs = xs.mergeSort Nat.ble := by
  have h := sortPrefix_eq xs.length xs.length xs [] (Nat.le_refl _) rfl
  rw [List.append_nil] at h
  exact congrArg Prod.fst h

/-- Add to one slot. Direct recursion on the index keeps kernel reduction
of the many short list updates inexpensive. -/
private def addAt (i : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
    (fun v l => match l with
      | [] => []
      | x :: xs => (v + x) :: xs)
    (fun _ ih v l => match l with
      | [] => []
      | x :: xs => x :: ih v xs) i

private theorem addAt_eq (i v : ℕ) (l : List ℕ) :
    addAt i v l = l.modify i (v + ·) := by
  induction i generalizing l with
  | zero => cases l <;> rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons x xs =>
      change x :: addAt i v xs = x :: xs.modify i (v + ·)
      rw [ih]

/-- One pass over the grid per axis. Slot i accumulates the labels on line i. -/
private def totals (w : ℕ) (g : Grid) (p : Cell → ℕ) : List ℕ :=
  g.foldr (fun e s => addAt (p e.1) e.2 s) (List.replicate w 0)

private theorem totals_get (w : ℕ) (g : Grid) (p : Cell → ℕ) (i : ℕ) (hi : i < w) :
    (totals w g p)[i]? = some (line g p i) := by
  induction g with
  | nil => simp [totals, line, hi]
  | cons e g ih =>
    change (addAt (p e.1) e.2 (totals w g p))[i]? = _
    rw [addAt_eq, List.getElem?_modify, ih]
    by_cases he : p e.1 = i <;> simp [line, he]

private theorem totals_sound {w M : ℕ} {g : Grid} {p : Cell → ℕ}
    (h : totals w g p = List.replicate w M)
    {i : ℕ} (hi : i ∈ List.range w) : line g p i = M := by
  have lt := List.mem_range.mp hi
  have eq := totals_get w g p i lt
  rw [h, List.getElem?_replicate, ite_eq_left lt] at eq
  exact (Option.some.inj eq).symm

/-- Check a labelling of the ordered cells `cs` against the sorted target labels `ls`
and a common total `M` for each of the `w` lines in each direction. -/
def checkGrid (cs : List Cell) (ls : List ℕ) (w M : ℕ) (vs : List ℕ) : Bool :=
  let g := cs.zip vs
  let ms := List.replicate w M
  cs.length == vs.length &&
    mergeSort vs == ls &&
    totals w g X == ms && totals w g Y == ms && totals w g Z == ms

/-- A successful check certifies the concrete grid obtained by zipping cells and labels. -/
theorem checkGrid_sound {cs : List Cell} {ls : List ℕ} {w M : ℕ} {vs : List ℕ}
    (h : checkGrid cs ls w M vs = true) :
    let g := cs.zip vs
    (g.map Prod.fst).Perm cs ∧ (g.map Prod.snd).Perm ls ∧
    ∀ i ∈ List.range w, line g X i = M ∧ line g Y i = M ∧ line g Z i = M := by
  simp only [checkGrid, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hlen, hs⟩, hx⟩, hy⟩, hz⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_fst_zip (Nat.le_of_eq hlen)]
  · rw [List.map_snd_zip (Nat.le_of_eq hlen.symm), ← hs, mergeSort_eq]
    exact (List.mergeSort_perm vs Nat.ble).symm
  · intro i hi
    exact ⟨totals_sound hx hi, totals_sound hy hi, totals_sound hz hi⟩

end Hex
