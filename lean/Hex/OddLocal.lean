import Hex.OddCore

/-! Finite tests for the two corrected rows at odd orders. The position
and its predecessor determine the two signs needed at a frame. -/

namespace Hex.Rh.OddT

/-- Column zero must be fixed. A moving column starting at one is safe
only when the periodic sign at zero agrees with the override in `sg`. -/
def shapeOK (p : Scheme) (f : Frame) : Bool :=
  let j := f.pos
  decide (j.a % 4 = 0 ∧ (j.d = 0 ∨ j.d = 4) ∧
    (j.b < 2 → (j.a = 0 ∧ j.d = 0) ∨ (j.b = 1 ∧ p.c % 4 = 1)))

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
    2*((f.u x).a+(f.u y).a) = 14*j.a+80 ∧
    2*((f.u x).d+(f.u y).d) = 14*j.d ∧
    s + 2*(p.tag f.here y + p.tag f.next x) + (if j.b = 0 then 2*edgeL p i else 0)
        = rhs + coef y * sg (sideRef p f) j.b + etaL j.b ∧
    s + 2*(p.tag f.here x + p.tag f.next y) + (if j.b = 0 then 2*edgeH p i else 0)
        = rhs + coef x * sg (sideRef p f) j.b + etaH j.b)

def localOK (p : Scheme) : Bool :=
    decide (5 ≤ p.c ∧ p.c % 2 = 1) &&
    (List.range 6).all (fun b => decide (p.tag 0 b = 0)) &&
    p.fs.all fun f =>
        shapeOK p f && (List.range 6).all (vOK p f) && (List.range 3).all (pairOK p f)

private theorem sg_congr {n m h j : ℕ} (hn : n % 4 = m % 4) (hh : h % 4 = j % 4)
    (hz : (h = 0 ↔ j = 0) ∨ m % 4 = 1) : sg n h = sg m j := by
  unfold sg
  rw [hn, Nat.add_mod h, Nat.add_mod j, hh]
  rcases hz with hz | hm
  · simp only [hz]
  · rw [hm]
    split_ifs <;> first | rfl | omega

private theorem wave_one (n h : ℕ) :
    wave n 1 h = if h = 0 then sg n 1 else -sg n (h-1) := by
  cases h <;> simp [wave]

private theorem shape_sound {p : Scheme} {f : Frame} (ok : shapeOK p f = true) (k r : ℕ) :
    sg (16*k+p.c) (f.pos.atVal k r) = sg (sideRef p f) f.pos.b ∧
    wave (16*k+p.c) 1 (f.pos.atVal k r) = wave (sideRef p f) 1 f.pos.b ∧
    etaL (f.pos.atVal k r) = etaL f.pos.b ∧
    etaH (f.pos.atVal k r) = etaH f.pos.b ∧
    (f.pos.atVal k r = 0 ↔ f.pos.b = 0) := by
  simp only [shapeOK, decide_eq_true_eq] at ok
  obtain ⟨ha,hd,hsmall⟩ := ok
  let h := f.pos.atVal k r
  have href : sideRef p f % 4 = p.c % 4 := by
    unfold sideRef
    split <;> omega
  have hn : (16*k+p.c) % 4 = sideRef p f % 4 := by omega
  have hh : h % 4 = f.pos.b % 4 := by
    have ha4 : f.pos.a*k%4 = 0 := by rw [Nat.mul_mod, ha]; simp
    have hd4 : f.pos.d*r%4 = 0 := by
      rcases hd with hd | hd <;> rw [hd] <;> omega
    dsimp [h, Ray.atVal]
    omega
  have hle : f.pos.b ≤ h := by dsimp [h, Ray.atVal]; omega
  have hfix : f.pos.b < 2 → h = f.pos.b ∨ (f.pos.b = 1 ∧ p.c % 4 = 1) := by
    intro hb
    rcases hsmall hb with ⟨a,d⟩ | h1
    · left
      simp [h, Ray.atVal, a, d]
    · exact .inr h1
  have hz : h = 0 ↔ f.pos.b = 0 := by omega
  have hL : etaL h = etaL f.pos.b := by
    unfold etaL
    rw [show h % 2 = f.pos.b % 2 by omega]
  refine ⟨sg_congr hn hh (.inl hz), ?_, hL, ?_, hz⟩
  · have hprev : (h-1) % 4 = (f.pos.b-1) % 4 := by omega
    have hzero : (h-1 = 0 ↔ f.pos.b-1 = 0) ∨ sideRef p f % 4 = 1 := by omega
    change wave _ 1 h = _
    simp only [wave_one, hz, sg_congr hn (h := 1) (j := 1) rfl (.inl Iff.rfl),
      sg_congr hn hprev hzero]
  · change etaH h = _
    simp only [etaH, hz, hL]

theorem local_fields {p : Scheme} (ok : localOK p = true) :
    (5 ≤ p.c ∧ p.c % 2 = 1) ∧ (∀ b < 6, p.tag 0 b = 0) ∧
    ∀ f ∈ p.fs, shapeOK p f = true ∧ (∀ b < 6, vOK p f b = true) ∧
      (∀ i < 3, pairOK p f i = true) := by
  simpa only [localOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc] using ok

theorem here_val {p : Scheme} (ok : localOK p = true) {V : Line} {k : ℕ}
    (runs : Runs p.fs Frame.v k V) {f : Frame} (hf : f ∈ p.fs)
    {r : ℕ} (hr : r < f.pos.len k) (lt : f.pos.atVal k r < 16*k+p.c) (b : ℕ) (hb : b < 6) :
    correction (16*k+p.c) V b (f.pos.atVal k r) = p.tag f.here b := by
  obtain ⟨_,_,all⟩ := local_fields ok
  obtain ⟨sh,vs,_⟩ := all f hf
  obtain ⟨_,hw,_⟩ := shape_sound sh k r
  have h := vs b hb
  simp only [vOK, decide_eq_true_eq] at h
  obtain ⟨a,d,g⟩ := h
  rw [correction, ite_eq_left lt, runs f hf r hr b hb]
  simp only [shade, hw] at g ⊢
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
  obtain ⟨_,_,all⟩ := local_fields ok
  obtain ⟨sh,_,ps⟩ := all f hf
  obtain ⟨hs,_,hL,hH,hz⟩ := shape_sound sh k r
  have h := ps i hi
  simp only [pairOK, decide_eq_true_eq] at h
  obtain ⟨a,d,g,h⟩ := h
  have eq := pair_polynomial _ _ _ k r p.c a d
  have ax (j : ℕ) : Xb j < 6 := by unfold Xb; omega
  have ay (j : ℕ) : Yb j < 6 := by unfold Yb; omega
  unfold patchAt
  dsimp only
  rw [runs f hf r hr _ (ax _), runs f hf r hr _ (ay _), h0 _ (ay _), h0 _ (ax _),
    h1 _ (ay _), h1 _ (ax _), h2 _ (ax _), h2 _ (ay _), hs, hL, hH]
  simp only [hz]
  unfold edgeL at g
  unfold edgeH at h
  constructor <;> omega

end Hex.Rh.OddT
