import Hex.Frames

/-! Finite tests for the two corrected rows. A frame represents one column
or a sequence of columns separated by four. The ray variable k is the number
of repetitions. All identities in the local tests are independent of k. -/

namespace Hex.Rh

structure Scheme where
  c : ℕ
  fs : Family
  tag : ℕ → ℕ → ℤ
  first : ℕ
  shift : ℕ → ℤ

def edgeL (p : Scheme) (i : ℕ) :=
  p.shift (Xb i) + p.tag p.first (Yb (i+1))
def edgeH (p : Scheme) (i : ℕ) :=
  p.shift (Yb (i+1)) + p.tag p.first (Xb i)

/-- A positive-step ray has no term at k = 0. Use a full period of
padding when reading the sign of such a column. -/
def sideRef (p : Scheme) (f : Frame) := if f.pos.d = 0 then p.c else p.c + 16

def shapeOK (p : Scheme) (f : Frame) : Bool :=
  let j := f.pos
  decide (j.a % 4 = 0 ∧ (j.d = 0 ∨ j.d = 4) ∧ j.b < p.c ∧ j.a + j.d ≤ 16 ∧
    (p.c % 4 = 2 → p.c ≤ j.b + 2 → j.d = 0 → j.a = 16))

def vOK (p : Scheme) (f : Frame) (b : ℕ) : Bool :=
  let j := f.pos
  let v := f.v b
  decide (v.a = 6 * j.a ∧ v.d = 6 * j.d ∧
    (v.b : ℤ) = 6 * (j.b:ℤ) + shade (sideRef p f) b 1 j.b + p.tag f.here b)

def pairOK (p : Scheme) (f : Frame) (i : ℕ) : Bool :=
  let j := f.pos
  let x := Xb (i+1)
  let y := Yb i
  let s := 2 * ((f.u x).b + ((f.u y).b:ℤ))
  let rhs := 14*(j.b:ℤ) + 5*p.c + 9
  decide (
    (j.b = 0 → (j.a = 0 ∧ j.d = 0) ∨ (edgeL p i = 0 ∧ edgeH p i = 0)) ∧
    2*((f.u x).a+(f.u y).a) = 14*j.a+80 ∧
    2*((f.u x).d+(f.u y).d) = 14*j.d ∧
    s + 2*(p.tag f.here y + p.tag f.next x) + (if j.b = 0 then 2*edgeL p i else 0)
        = rhs + coef y * sg (sideRef p f) j.b ∧
    s + 2*(p.tag f.here x + p.tag f.next y) + (if j.b = 0 then 2*edgeH p i else 0)
        = rhs + coef x * sg (sideRef p f) j.b)

def localOK (p : Scheme) : Bool :=
    decide (4 ≤ p.c ∧ p.c % 2 = 0) &&
    (List.range 6).all (fun b => decide (p.tag 0 b = 0)) &&
    p.fs.all fun f =>
        shapeOK p f && (List.range 6).all (vOK p f) && (List.range 3).all (pairOK p f)

private theorem shape_sound {p : Scheme} {f : Frame} (hc : 4 ≤ p.c) (he : p.c % 2 = 0)
    (ok : shapeOK p f = true) {k r : ℕ} (hr : r < f.pos.len k) :
    sg (16*k+p.c) (f.pos.atVal k r) = sg (sideRef p f) f.pos.b ∧
    wave (16*k+p.c) 1 (f.pos.atVal k r) = wave (sideRef p f) 1 f.pos.b := by
  unfold shapeOK at ok
  simp only [decide_eq_true_eq] at ok
  obtain ⟨ha,hd,hb,hle,heq⟩ := ok
  let h := f.pos.atVal k r
  have href : sideRef p f % 4 = p.c % 4 ∧ 4 ≤ sideRef p f := by
    unfold sideRef
    split <;> omega
  have hh : h % 4 = f.pos.b % 4 ∧ h < 16*k+p.c ∧
      (p.c%4 = 2 → ((h+2 < 16*k+p.c ↔ f.pos.b+2 < sideRef p f) ∧
        (h+1 < 16*k+p.c ↔ f.pos.b+1 < sideRef p f))) := by
    have ha4 : f.pos.a*k%4=0 := by rw [Nat.mul_mod, ha]; simp
    have hd4 : f.pos.d*r%4=0 := by
      rcases hd with hd | hd <;> rw [hd] <;> omega
    have hs : f.pos.a*k + f.pos.d*r ≤ 16*k := by
      have aux : f.pos.d*r ≤ f.pos.d*k := by
        unfold Ray.len at hr
        split at hr
        · rename_i e; rw [e]; simp
        · exact Nat.mul_le_mul_left _ (by omega)
      have h1 := Nat.mul_le_mul_right k hle
      rw [Nat.add_mul] at h1
      omega
    dsimp [h, Ray.atVal]
    refine ⟨by omega, by omega, ?_⟩
    intro hc2
    unfold sideRef
    split
    · rename_i hd0
      by_cases h2 : p.c ≤ f.pos.b+2
      · have a := heq hc2 h2 hd0
        rw [a,hd0]
        omega
      · omega
    · rename_i hd0
      have hd4' : f.pos.d = 4 := by omega
      have hr' : r < k := by simpa [Ray.len, hd0] using hr
      have h1 := Nat.mul_le_mul_right k (show f.pos.a ≤ 12 by omega)
      rw [hd4']
      omega
  change sg _ h = _ ∧ wave _ 1 h = _
  constructor
  · simp only [sg]
    split_ifs <;> first | rfl | omega
  · have aux (n j : ℕ) : wave n 1 j = if j=0 then sg n 1 else -sg n (j-1) := by
      cases j with
      | zero => simp [wave]
      | succ j => simp [wave]
    rw [aux,aux]
    have hb' : f.pos.b ≤ h := by dsimp [h, Ray.atVal]; omega
    simp only [sg, show ¬((1:ℕ)%4=0 ∨ 1%4=3) from by decide, ite_false]
    split_ifs <;> first | rfl | omega


theorem local_fields {p : Scheme} (ok : localOK p = true) :
    (4 ≤ p.c ∧ p.c % 2 = 0) ∧ (∀ b < 6, p.tag 0 b = 0) ∧
    ∀ f ∈ p.fs, shapeOK p f = true ∧ (∀ b < 6, vOK p f b = true) ∧
      (∀ i < 3, pairOK p f i = true) := by
  simpa only [localOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc] using ok

theorem here_val {p : Scheme} (ok : localOK p = true) {V : Line} {k : ℕ}
    (runs : Runs p.fs Frame.v k V) {f : Frame} (hf : f ∈ p.fs)
    {r : ℕ} (hr : r < f.pos.len k) (lt : f.pos.atVal k r < 16*k+p.c) (b : ℕ) (hb : b < 6) :
    correction (16*k+p.c) V b (f.pos.atVal k r) = p.tag f.here b := by
  obtain ⟨⟨hc,he⟩,_,all⟩ := local_fields ok
  obtain ⟨sh,vs,_⟩ := all f hf
  obtain ⟨_,hw⟩ := shape_sound hc he sh hr
  have h := vs b hb
  simp only [vOK, decide_eq_true_eq] at h
  obtain ⟨a,d,g⟩ := h
  rw [correction, ite_eq_left lt, runs f hf r hr b hb]
  simp only [shade, hw] at *
  simp only [Ray.atVal, a, d]
  push_cast
  rw [g]
  ring

private theorem pair_polynomial (u v j : Ray) (k r c : ℕ)
    (a : 2*(u.a+v.a) = 14*j.a+80) (d : 2*(u.d+v.d) = 14*j.d) :
    2 * ((u.atVal k r:ℤ) + v.atVal k r) - (14*(j.atVal k r:ℤ) + 5*(16*k+c:ℕ) + 9)
      = 2 * ((u.b:ℤ) + v.b) - (14*(j.b:ℤ) + 5*c + 9) := by
  have ha := congrArg (fun z : ℕ => (z:ℤ)*(k:ℤ)) a
  have hd := congrArg (fun z : ℕ => (z:ℤ)*(r:ℤ)) d
  simp only [Ray.atVal]
  dsimp at ha hd
  push_cast at ha hd ⊢
  linarith only [ha, hd]

theorem pair_val {p : Scheme} (ok : localOK p = true) {U V : Line} {k : ℕ}
    (runs : Runs p.fs Frame.u k U) {f : Frame} (hf : f ∈ p.fs)
    {r : ℕ} (hr : r < f.pos.len k)
    (h0 : ∀ b < 6, correction (16*k+p.c) V b 0 = p.tag p.first b)
    (h1 : ∀ b < 6, correction (16*k+p.c) V b (f.pos.atVal k r) = p.tag f.here b)
    (h2 : ∀ b < 6, correction (16*k+p.c) V b (f.pos.atVal k r+1) = p.tag f.next b)
    (i : ℕ) (hi : i < 3) :
    patchAt (16*k+p.c) U V p.shift i (f.pos.atVal k r) := by
  obtain ⟨⟨hc,he⟩,_,all⟩ := local_fields ok
  obtain ⟨sh,_,ps⟩ := all f hf
  obtain ⟨hs,_⟩ := shape_sound hc he sh hr
  have h := ps i hi
  simp only [pairOK, decide_eq_true_eq] at h
  obtain ⟨hE,a,d,g,h⟩ := h
  have eq := pair_polynomial _ _ _ k r p.c a d
  have ax (j : ℕ) : Xb j < 6 := by unfold Xb; omega
  have ay (j : ℕ) : Yb j < 6 := by unfold Yb; omega
  unfold patchAt
  dsimp only
  rw [runs f hf r hr _ (ax _), runs f hf r hr _ (ay _), h0 _ (ay _), h0 _ (ax _),
    h1 _ (ay _), h1 _ (ax _), h2 _ (ax _), h2 _ (ay _), hs]
  have hE' : (f.pos.atVal k r = 0 ↔ f.pos.b = 0) ∨ (edgeL p i = 0 ∧ edgeH p i = 0) := by
    unfold Ray.atVal
    by_cases hb : f.pos.b = 0
    · rcases hE hb with ⟨ha,hd⟩|hh
      · left; simp [ha,hd]
      · exact Or.inr hh
    · left; omega
  unfold edgeL edgeH at *
  rcases hE' with hh|⟨hl,hh⟩
  · simp only [hh]
    constructor
    · exact (by omega)
    · exact (by omega)
  · simp only [hl, hh, mul_zero, ite_self] at g h ⊢
    constructor <;> omega

end Hex.Rh
