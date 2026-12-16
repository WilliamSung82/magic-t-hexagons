import Hex.RayTel

/-!
The boundaries are formal triples, independent of the parameter k. At any k,
their signed sum on f records the sum of f(t,v) - f(t,v + D) on emitted points.
-/

namespace Hex.Rh
namespace RayCheck

def valid (D : ℕ) (x : TagRay) : Bool := x.2.d == 0 || D % x.2.d == 0

def rayBlock (D : ℕ) (right : Bool) (x : TagRay) : List Endpoint :=
  let v := x.2
  if v.d = 0 then [(x.1, v.a, if right then v.b + D else v.b)]
  else (List.range (D / v.d)).map fun j =>
    (x.1, if right then v.a + v.d else v.a, v.b + v.d * j)

def intervalBlock (D a b off : ℕ) (right : Bool) : List Endpoint :=
  (List.range D).map fun j =>
    if right then (0, a, b + off + j) else (0, 0, off + j)

private def evalAt (k : ℕ) (f : Value → ℤ) (e : Endpoint) : ℤ :=
  f (e.1, e.2.1 * k + e.2.2)

private theorem ray_total {D : ℕ} {x : TagRay} (hv : valid D x = true)
    (k : ℕ) (f : Value → ℤ) :
    total (diff D f) ((x.2.values k).map fun v => (x.1, v)) =
      total (evalAt k f) (rayBlock D false x) -
      total (evalAt k f) (rayBlock D true x) := by
  rcases x with ⟨t, a, b, d⟩
  by_cases hd : d = 0
  · subst d
    simp [Ray.values, Ray.len, Ray.atVal, total, diff, evalAt, rayBlock,
      List.range_succ, Nat.add_assoc]
  · simp [valid, hd] at hv
    have step : d * (D / d) = D := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hv)
    simpa [Ray.values, Ray.len, Ray.atVal, total, diff, evalAt, rayBlock, hd,
      Function.comp_def, Nat.mul_add, Nat.add_mul, step, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using
      telescope (fun i => f (t, a*k + b + d*i)) k (D / d)

private theorem emit_total {D : ℕ} {xs : List TagRay} (hv : xs.all (valid D) = true)
    (k : ℕ) (f : Value → ℤ) :
    total (diff D f) (emit xs k) =
      total (evalAt k f) (xs.map (rayBlock D false)).flatten -
      total (evalAt k f) (xs.map (rayBlock D true)).flatten := by
  induction xs with
  | nil => simp [emit, total]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := Bool.and_eq_true_iff.mp hv
    have tail := ih ht
    unfold emit at tail
    simp only [emit, List.flatMap_cons, List.map_cons, List.flatten_cons, total_append,
      ray_total hx, tail]
    omega

private theorem interval_total (D a b off k : ℕ) (f : Value → ℤ) :
    total (diff D f) (interval a b off k) =
      total (evalAt k f) [intervalBlock D a b off false].flatten -
      total (evalAt k f) [intervalBlock D a b off true].flatten := by
  simpa [interval, total, diff, evalAt, intervalBlock, Function.comp_def,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    telescope (fun i => f (0, i + off)) (a*k + b) D

private theorem perm_of_blocks {D k : ℕ} {xs ys : List Value}
    {xl xr yl yr : List (List Endpoint)}
    (pos : 0 < D)
    (hx : ∀ f, total (diff D f) xs =
      total (evalAt k f) xl.flatten - total (evalAt k f) xr.flatten)
    (hy : ∀ f, total (diff D f) ys =
      total (evalAt k f) yl.flatten - total (evalAt k f) yr.flatten)
    (ok : compareBlocks (xl ++ yr) (xr ++ yl) = true) : xs.Perm ys := by
  apply perm_of_diff pos
  intro f
  rw [hx, hy]
  have eq := ((compareBlocks_sound ok).map (evalAt k f)).sum_eq
  simp only [List.flatten_append, List.map_append, List.sum_append] at eq
  unfold total
  omega

end RayCheck
open RayCheck

/-- Certify agreement of two tagged ray families at every parameter. -/
def agree (D : ℕ) (xs ys : List TagRay) : Bool :=
  decide (0 < D) && xs.all (valid D) && ys.all (valid D) &&
    compareBlocks (xs.map (rayBlock D false) ++ ys.map (rayBlock D true))
                  (xs.map (rayBlock D true) ++ ys.map (rayBlock D false))

theorem agree_sound {D : ℕ} {xs ys : List TagRay} (ok : agree D xs ys = true) (k : ℕ) :
    (emit xs k).Perm (emit ys k) := by
  simp only [agree, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pos, hx⟩, hy⟩, eq⟩ := ok
  exact perm_of_blocks pos (emit_total hx k) (emit_total hy k) eq

/-- Certify coverage of an interval starting at off, of length a*k + b. -/
def full (D : ℕ) (xs : List Ray) (a b off : ℕ) : Bool :=
  let ts := plain xs
  decide (0 < D) && ts.all (valid D) &&
    compareBlocks (ts.map (rayBlock D false) ++ [intervalBlock D a b off true])
                  (ts.map (rayBlock D true) ++ [intervalBlock D a b off false])

theorem full_sound {D : ℕ} {xs : List Ray} {a b off : ℕ}
    (ok : full D xs a b off = true) (k : ℕ) :
    (emit (plain xs) k).Perm (interval a b off k) := by
  simp only [full, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨pos, hx⟩, eq⟩ := ok
  exact perm_of_blocks pos (emit_total hx k) (interval_total D a b off k) eq

end Hex.Rh
