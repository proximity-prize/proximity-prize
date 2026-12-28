-- Pure-Nat direct-primitive, loop-hoisted kernel evaluators over iwantaname21's 71.12
-- submission be9d010b (commit 31573dfd5); all mathematical theorems preserved identically.
-- TiltRates
import ProximityPrize.SubmissionLower.Slateord7_9
import ProximityPrize.SubmissionLower.BevelCouple
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TiltRates
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ trim₀ trim₁ X₀ : ℕ}



variable {M B C J V Z₁ h₀ χ ξ : ℕ}

def atHeight (χ b x y L₁ M B V C J Z₁ h₀ : ℕ) : Bool :=
  Nat.ble (Nat.mul 262144 (Nat.sub C (Nat.mul (Nat.sub 969 h₀) Z₁)))
    (Nat.add (Nat.mul B (Nat.sub (credit χ b M L₁ x y h₀) J))
      (Nat.mul V (Nat.sub (credit χ b 8 L₁ x y h₀) J)))

/-- Discrete convexity between a height and the last two heights. -/
def Chord (h a b c : ℕ) := (969-h)*b ≤ a+(968-h)*c

theorem Chord.high {h a b c a' b' c' : ℕ} (hx : Chord h a b c)
    (hy : Chord h a' b' c') : Chord h (max a a') (max b b') (max c c') := by
  unfold Chord at *
  rcases le_total b b' with he|he
  · rw [max_eq_right he]
    exact hy.trans (Nat.add_le_add (le_max_right ..) (Nat.mul_le_mul_left _ (le_max_right ..)))
  rw [max_eq_left he]
  exact hx.trans (Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_left _ (le_max_left ..)))

theorem Chord.line {h : ℕ} (x y : ℕ) (hh : h≤968) :
    Chord h (x+y*(131071+h)) (x+y*(131071+968)) (x+y*(131071+969)) := by
  unfold Chord
  have h₀ : 969-h = 968-h+1 := by omega
  rw [h₀]
  have h₁ : h+(968-h) = 968 := by omega
  nlinarith only [congrArg (fun v : ℕ => v*y) h₁]

theorem Chord.flat {h : ℕ} (x : ℕ) (hh : h≤968) : Chord h x x x := by
  simpa using Chord.line x 0 hh

theorem credit_chord (χ b M L₁ x y h : ℕ) (hl : 1≤h) (hh : h≤968) :
    Chord h (credit χ b M L₁ x y h) (credit χ b M L₁ x y 968) (credit χ b M L₁ x y 969) := by
  unfold credit
  split
  · exact Chord.flat _ hh
  split
  · exact Chord.flat _ hh
  generalize (if x < y then L₁-b else 0) = g
  unfold enhanced
  dsimp only
  repeat' apply Chord.high
  all_goals split
  all_goals try first | exact Chord.flat _ hh | exact Chord.line _ _ hh
  rw [min_eq_left (by omega),min_eq_left (by decide),min_eq_left (by decide)]
  exact Chord.line _ _ hh

theorem Chord.net {h a b c : ℕ} (hx : Chord h a b c) (hh : h≤968) (J : ℕ) :
    Chord h (a-J) (b-J) (c-J) := by
  unfold Chord at *
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  apply hx.trans
  rw [show 969-h=968-h+1 by omega,add_mul,one_mul]
  have hy : (968-h)*c ≤ (968-h)*((c-J)+J) := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add] at hy
  omega

def grant (χ b x y L₁ M B V J h : ℕ) :=
  B*(credit χ b M L₁ x y h-J)+V*(credit χ b 8 L₁ x y h-J)

private def allLoopR (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allLoopR f n

private theorem allLoopR_sound {f : ℕ → Bool} {n : ℕ} (h : allLoopR f n = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    simp only [allLoopR, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · exact h.1

def endCheck (χ b x y L₁ M B V C J Z₁ : ℕ) : Bool :=
  let f9 := Nat.add (Nat.mul B (Nat.sub (credit χ b M L₁ x y 969) J))
    (Nat.mul V (Nat.sub (credit χ b 8 L₁ x y 969) J))
  let f8 := Nat.add (Nat.mul B (Nat.sub (credit χ b M L₁ x y 968) J))
    (Nat.mul V (Nat.sub (credit χ b 8 L₁ x y 968) J))
  Nat.ble (Nat.mul 262144 C) f9 && Nat.ble f9 (Nat.add f8 (Nat.mul 262144 Z₁)) &&
    atHeight χ b x y L₁ M B V C J Z₁ 0

theorem endCheck_sound {x y : ℕ} (ht : endCheck χ b x y L₁ M B V C J Z₁=true)
    (hs : h₀≤969) : atHeight χ b x y L₁ M B V C J Z₁ h₀=true := by
  unfold endCheck at ht
  dsimp only at ht
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at ht
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at ht
  obtain ⟨⟨ha, hb⟩, hc⟩ := ht
  by_cases hlo : h₀=0
  · rwa [hlo]
  rw [atHeight, Nat.ble_eq]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  by_cases hhi : h₀=969
  · rw [hhi,Nat.sub_self,zero_mul,Nat.sub_zero]
    exact ha
  have hh : h₀≤968 := by omega
  have he (i : ℕ) := (credit_chord χ b i L₁ x y h₀ (by omega) hh).net hh J
  let f := grant χ b x y L₁ M B V J
  have hq : (969-h₀)*f 968 ≤ f h₀ + (968-h₀)*f 969 := by
    have hm := he M
    have hn := he 8
    unfold Chord at hm hn
    unfold f grant
    nlinarith only [Nat.mul_le_mul_left B hm,Nat.mul_le_mul_left V hn]
  change f 969 ≤ f 968+262144*Z₁ at hb
  change 262144*C ≤ f 969 at ha
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  apply ha.trans
  change f 969 ≤ f h₀+_
  have hz := Nat.mul_le_mul_left (969-h₀) hb
  rw [show 969-h₀=968-h₀+1 by omega] at hz hq ⊢
  nlinarith only [hz,hq]

def refundTest (χ b x y L₁ M B V C J Z₁ : ℕ) : Bool :=
  cond (Nat.beq Z₁ 0) (atHeight χ b x y L₁ M B V C J Z₁ 0)
    (cond (endCheck χ b x y L₁ M B V C J Z₁) true
      (allLoopR (atHeight χ b x y L₁ M B V C J Z₁) 970))

theorem refund_sound {x y : ℕ} (ht : refundTest χ b x y L₁ M B V C J Z₁=true)
    (hl : L ≤ J) (hs : h₀≤969) : Pays χ b u L h₀ L₁ x y M B V (C-(969-h₀)*Z₁) := by
  intro ι _ μ bal
  have hh := bal M
  have hh' := bal 8
  have hpay : atHeight χ b x y L₁ M B V C J Z₁ h₀=true := by
    unfold refundTest at ht
    cases hz : Nat.beq Z₁ 0
    · rw [hz, cond_false] at ht
      cases he : endCheck χ b x y L₁ M B V C J Z₁
      · rw [he, cond_false] at ht
        exact allLoopR_sound ht h₀ (Nat.lt_succ_of_le hs)
      · exact endCheck_sound he hs
    · rw [hz, cond_true] at ht
      have h0 : Z₁ = 0 := Nat.beq_eq.mp hz
      rw [atHeight, Nat.ble_eq] at ht ⊢
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, h0, mul_zero, tsub_zero] at ht ⊢
      exact ht.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (credit_up χ b M L₁ x y h₀) _)) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (credit_up χ b 8 L₁ x y h₀) _)))
  rw [atHeight, Nat.ble_eq] at hpay
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at hpay
  exact hpay.trans (Nat.add_le_add
    (Nat.mul_le_mul_left B (show credit χ b M L₁ x y h₀-J ≤ ∑ i,(M-μ i) by omega))
    (Nat.mul_le_mul_left V (show credit χ b 8 L₁ x y h₀-J ≤ ∑ i,(8-μ i) by omega)))

end Aster71.Bevel
end
end
end TiltRates

section TiltMeter
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
variable {ξ χ : ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ trim₀ trim₁ X₀ : ℕ}

variable {M B C J V ξ χ Z₁ h₀ : ℕ}

def adjust (b u a w _z p _t₀ r₀ L₁ y t j : ℕ) :=
  min (min y (a-b-t))
    (min ((a+4*p-t-w)/3) ((a-b+4*(p-r₀)-(t-j)-(w-u))/3))

def adjustedTest (b u a w z p t₀ r₀ L₀ L₁ t j c : ℕ) :=
  let trim := adjust b u a w z p t₀ r₀ L₁ (a+w-L₀) t j
  let U := a+w-trim
  let v := a-b+(w-u)-(U-L₁)
  decide (L₀ ≤ U ∧ U-L₁≤a-b+(w-u) ∧ v≤trim) &&
    checksFit a w z p trim t && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v (t-j) &&
    rebateTest b u a w z p t₀ r₀ trim v t j c

theorem adjusted_sound (ht : adjustedTest b u a w z p t₀ r₀ L₀ L₁ m j c=true) :
    ∃ U,L₀≤U ∧ bill a w z p U m ≤
      c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j) := by
  unfold adjustedTest at ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hu,hv,hy⟩,h₁⟩,h₂⟩,h⟩ := ht
  refine ⟨_,hu,?_⟩
  have hm := rebate_sound hy (fit_sound h₁) (fit_sound h₂) h
  rwa [Nat.sub_sub_self hv] at hm

def meterAt (b u a w z p t₀ r₀ L₀ L₁ t j c : ℕ) :=
  if z=w ∧ p=w ∧ t₀=u ∧ r₀=u then
    Flat.testOrder b u a w (a+w-L₀) L₁ t j c
  else adjustedTest b u a w z p t₀ r₀ L₀ L₁ t j c

theorem meterAt_sound (hb : b≤a) (hu : u≤w)
    (ht : meterAt b u a w z p t₀ r₀ L₀ L₁ m j c=true) (hl : L₀ < a+w) :
    ∃ U,L₀≤U ∧ bill a w z p U m ≤
      c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j) := by
  unfold meterAt at ht
  split at ht
  next hh =>
    obtain ⟨hz,hp,ht₀,hr₀⟩ := hh
    subst z p t₀ r₀
    simp only [Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hz,hx,hy⟩,hc⟩ := ht
    let localY := Flat.localTrim b u a w (a+w-L₀) m
    have hY : localY ≤ a+w-L₀ := min_le_left ..
    have hZ : b+u≤L₁+localY := hz
    refine ⟨a+w-localY,by omega,?_⟩
    have hq := Flat.step_sound (Flat.plain_of hx) (Flat.plain_of hy) hc
    rw [show a+w-localY-L₁=a-b+(w-u)-(localY+L₁-(b+u)) by omega]
    exact hq
  exact adjusted_sound ht

private theorem nat_div_eq_816 (a b : ℕ) : Nat.div a b = a / b := rfl

private def mn8 (x y : ℕ) : ℕ := cond (Nat.ble x y) x y

private def allLoop8 (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allLoop8 f n

private theorem allLoop8_sound {f : ℕ → Bool} {n : ℕ} (h : allLoop8 f n = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    simp only [allLoop8, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · exact h.1

private def payAtN (mξ e x5 j : ℕ) : ℕ :=
  Nat.sub (Nat.add mξ (Nat.mul x5 (Nat.sub j 9))) (Nat.mul e j)

private theorem payAtN_eq (m e ξ j : ℕ) :
    payAtN (m - ξ) e (5 * ξ) j = payAt m e ξ j := by
  unfold payAtN payAt Sprig.supplement
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]

private def shockN8 (y2p1 wv' az' wa'z4 w4z' m m' : ℕ) : ℕ :=
  let x0 := Nat.sub (Nat.add m' wv') az'
  let xh := Nat.div x0 2
  let d := Nat.sub (Nat.add m' wa'z4) (Nat.add m w4z')
  Nat.mul
    (Nat.mul (Nat.div (Nat.mul (Nat.add xh 1) (Nat.add xh 2)) 2)
      (Nat.mul (Nat.add x0 1) y2p1))
    (Nat.add (Nat.div (Nat.add d 2) 3) 1)

private theorem shockN8_eq (a w z y m a' w' z' v m' : ℕ) :
    shockN8 (y / 2 + 1) (w' + v) (a' + 4 * z') (w' + a + 4 * z) (w + a' + 4 * z') m m' =
      shock a w z y m a' w' z' v m' := by
  unfold shockN8 shock extra
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_816, Nat.add_assoc]

private theorem bulk_hinge_of8 {b u a w z p t₀ r₀ m j δ : ℕ}
    (h1 : Nat.ble w z = false) (h2 : Nat.ble w (2 * p + 1) = false)
    (ht : t₀ = 2) (hu : u = 6) (hz : 3 * z ≤ w) (hz2 : 3 * (z - 2) ≤ w - 6)
    (ha : Hinge.approved a w z p b r₀ m δ j = true) :
    bulkTest b u a w z p t₀ r₀ m j δ = true := by
  rw [← bulkTestFast_eq]
  unfold bulkTestFast
  rw [h1, cond_false, h2, cond_false]
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
  exact ⟨⟨⟨⟨ht, hu⟩, hz⟩, hz2⟩, ha⟩

private def tiltBulkHingeLoop (a w z p b r₀ mξ e x5 dc M B V : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let pen := Nat.add (Nat.mul B (Nat.sub M j)) (Nat.mul V (Nat.sub 8 j))
    Nat.ble pen dc &&
      Hinge.approved a w z p b r₀ (payAtN mξ e x5 j) (Nat.sub dc pen) j &&
      tiltBulkHingeLoop a w z p b r₀ mξ e x5 dc M B V j

private theorem tiltBulkHingeLoop_sound {a w z p b r₀ m e ξ dc M B V n : ℕ}
    (h : tiltBulkHingeLoop a w z p b r₀ (m - ξ) e (5 * ξ) dc M B V n = true) :
    ∀ j < n, B * (M - j) + V * (8 - j) ≤ dc ∧
      Hinge.approved a w z p b r₀ (payAt m e ξ j) (dc - (B * (M - j) + V * (8 - j))) j = true := by
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    simp only [tiltBulkHingeLoop, Bool.and_eq_true, Nat.ble_eq] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · have h1 := h.1
      rw [payAtN_eq] at h1
      simpa only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using h1

private def tiltAdjHingeLoop
    (a w z p a' w' p' b r₀ L₀ L₁ y aw aw' apw apw' a4z' wa'z4 w4z' z2 z2' azp2 azp2'
     mξ e x5 dc M B V : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let pen := Nat.add (Nat.mul B (Nat.sub M j)) (Nat.mul V (Nat.sub 8 j))
    let t := payAtN mξ e x5 j
    let tj := Nat.sub t j
    let trim := mn8 (mn8 y (Nat.sub a' t)) (mn8 (Nat.div (Nat.sub apw t) 3) (Nat.div (Nat.sub apw' tj) 3))
    let U := Nat.sub aw trim
    let ul1 := Nat.sub U L₁
    let v := Nat.sub aw' ul1
    let fit1 := Nat.ble (Nat.mul 2 trim) w && Nat.ble trim z2 && Nat.ble trim p &&
      Nat.ble (Nat.add t trim) a &&
      Nat.ble (Nat.add (Nat.add t w) (Nat.mul 3 trim)) (Nat.add a (Nat.mul 4 p)) &&
      Nat.ble (Nat.add (Nat.add t w) trim) azp2
    let fit2 := Nat.ble (Nat.mul 2 v) w' && Nat.ble v z2' && Nat.ble v p' &&
      Nat.ble (Nat.add tj v) a' &&
      Nat.ble (Nat.add (Nat.add tj w') (Nat.mul 3 v)) (Nat.add a' (Nat.mul 4 p')) &&
      Nat.ble (Nat.add (Nat.add tj w') v) azp2'
    let out := Nat.add (fastLine a' w' v tj)
      (shockN8 (Nat.add (Nat.div trim 2) 1) (Nat.add w' v) a4z' wa'z4 w4z' t tj)
    let inc := Nat.add (fastLine a w trim t) (Nat.sub dc pen)
    Nat.ble pen dc && Nat.ble L₀ U && Nat.ble ul1 aw' && Nat.ble v trim &&
      fit1 && fit2 && Nat.ble out inc &&
      Hinge.approved a w z p b r₀ t (Nat.sub inc out) j &&
      tiltAdjHingeLoop a w z p a' w' p' b r₀ L₀ L₁ y aw aw' apw apw' a4z' wa'z4 w4z' z2 z2' azp2 azp2'
        mξ e x5 dc M B V j

private theorem tiltAdjHingeLoop_sound
    {b u a w z p t₀ r₀ L₀ L₁ m e ξ dc M B V n : ℕ}
    (hw2 : 2 * w ≤ a) (hw2' : 2 * (w - u) ≤ a - b)
    (h1 : Nat.ble w z = false) (h2 : Nat.ble w (2 * p + 1) = false)
    (ht0 : t₀ = 2) (hu : u = 6) (hz : 3 * z ≤ w) (hz2 : 3 * (z - 2) ≤ w - 6)
    (h : tiltAdjHingeLoop a w z p (a - b) (w - u) (p - r₀) b r₀ L₀ L₁
      (a + w - L₀) (a + w) (a - b + (w - u))
      (a + 4 * p - w) (a - b + 4 * (p - r₀) - (w - u))
      (a - b + 4 * (z - t₀)) (w - u + a + 4 * z) (w + (a - b) + 4 * (z - t₀))
      (2 * z) (2 * (z - t₀)) (a + 2 * (z + p)) (a - b + 2 * (z - t₀ + (p - r₀)))
      (m - ξ) e (5 * ξ) dc M B V n = true) :
    ∀ j < n,
      let pen := B * (M - j) + V * (8 - j)
      pen ≤ dc ∧
      ∃ U, L₀ ≤ U ∧ bill a w z p U (payAt m e ξ j) ≤
        (dc - pen) + bill (a - b) (w - u) (z - t₀) (p - r₀) (U - L₁) (payAt m e ξ j - j) := by
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    unfold tiltAdjHingeLoop at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · have hcur := h.1
      rw [payAtN_eq] at hcur
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_816] at hcur
      obtain ⟨⟨⟨⟨⟨⟨⟨hpen, hU⟩, hul1⟩, hvt⟩, hf1⟩, hf2⟩, hout⟩, happ⟩ := hcur
      set t := payAt m e ξ j
      set trim := mn8 (mn8 (a + w - L₀) (a - b - t))
        (mn8 ((a + 4 * p - w - t) / 3) ((a - b + 4 * (p - r₀) - (w - u) - (t - j)) / 3))
      set U := a + w - trim
      set v := a - b + (w - u) - (U - L₁)
      refine ⟨hpen, U, hU, ?_⟩
      have hfit1 : Fits a w z p trim t :=
        ⟨⟨hw2, hf1.1.1.1.1.1, hf1.1.1.1.1.2, hf1.1.1.1.2⟩, hf1.1.1.2, hf1.1.2, hf1.2⟩
      have hfit2 : Fits (a - b) (w - u) (z - t₀) (p - r₀) v (t - j) :=
        ⟨⟨hw2', hf2.1.1.1.1.1, hf2.1.1.1.1.2, hf2.1.1.1.2⟩, hf2.1.1.2, hf2.1.2, hf2.2⟩
      rw [shockN8_eq a w z trim t (a - b) (w - u) (z - t₀) v (t - j)] at hout happ
      have hreb : rebateTest b u a w z p t₀ r₀ trim v t j (dc - (B * (M - j) + V * (8 - j))) = true := by
        unfold rebateTest
        dsimp only
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hout, bulk_hinge_of8 h1 h2 ht0 hu hz hz2 happ⟩
      have hm := rebate_sound hvt hfit1 hfit2 hreb
      rwa [Nat.sub_sub_self hul1] at hm

def slideTest (b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁ : ℕ) : Bool :=
  let a' := Nat.sub a b
  let w' := Nat.sub w u
  let z' := Nat.sub z t₀
  let p' := Nat.sub p r₀
  let aw := Nat.add a w
  let aw' := Nat.add a' w'
  let l01 := Nat.sub L₀ L₁
  let dc := Nat.add δ C
  let cnt := Nat.add (Nat.add b u) 1
  let mξ := Nat.sub m ξ
  let x5 := Nat.mul 5 ξ
  refundTest χ b l01 aw' L₁ M B V C J Z₁ &&
  Nat.ble x5 e && Nat.ble b a && Nat.ble u w && Nat.ble t₀ z && Nat.ble r₀ p && Nat.ble L₁ L₀ &&
  hotTestFast a' w' z' p' m &&
  cond (Nat.ble aw L₀)
    (Nat.ble aw' l01 &&
      cond (Nat.ble w z || Nat.ble w (Nat.add (Nat.mul 2 p) 1))
        (allLoop8 (fun j =>
          let pen := Nat.add (Nat.mul B (Nat.sub M j)) (Nat.mul V (Nat.sub 8 j))
          Nat.ble pen dc && bulkTestFast b u a w z p t₀ r₀ (payAtN mξ e x5 j) j (Nat.sub dc pen)) cnt)
        (Nat.beq t₀ 2 && Nat.beq u 6 && Nat.ble (Nat.mul 3 z) w &&
          Nat.ble (Nat.mul 3 (Nat.sub z 2)) (Nat.sub w 6) &&
          tiltBulkHingeLoop a w z p b r₀ mξ e x5 dc M B V cnt))
    (cond ((Nat.beq z w && Nat.beq p w && Nat.beq t₀ u && Nat.beq r₀ u) ||
           Nat.ble w z || Nat.ble w (Nat.add (Nat.mul 2 p) 1))
      (allLoop8 (fun j =>
        let pen := Nat.add (Nat.mul B (Nat.sub M j)) (Nat.mul V (Nat.sub 8 j))
        Nat.ble pen dc && meterAt b u a w z p t₀ r₀ L₀ L₁ (payAtN mξ e x5 j) j (Nat.sub dc pen)) cnt)
      (Nat.ble (Nat.mul 2 w) a && Nat.ble (Nat.mul 2 w') a' &&
        Nat.beq t₀ 2 && Nat.beq u 6 && Nat.ble (Nat.mul 3 z) w &&
        Nat.ble (Nat.mul 3 (Nat.sub z 2)) (Nat.sub w 6) &&
        tiltAdjHingeLoop a w z p a' w' p' b r₀ L₀ L₁
          (Nat.sub aw L₀) aw aw'
          (Nat.sub (Nat.add a (Nat.mul 4 p)) w) (Nat.sub (Nat.add a' (Nat.mul 4 p')) w')
          (Nat.add a' (Nat.mul 4 z')) (Nat.add (Nat.add w' a) (Nat.mul 4 z))
          (Nat.add (Nat.add w a') (Nat.mul 4 z'))
          (Nat.mul 2 z) (Nat.mul 2 z')
          (Nat.add a (Nat.mul 2 (Nat.add z p))) (Nat.add a' (Nat.mul 2 (Nat.add z' p')))
          mξ e x5 dc M B V cnt))

theorem slide_sound {L : ℕ} (h : slideTest b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁=true)
    (hl : L ≤ J) (hheight : h₀≤969) : Sliding χ ξ b u a w z p L₀ t₀ r₀ L₁ m e (δ+(969-h₀)*Z₁) L h₀ := by
  unfold slideTest at h
  dsimp only at h
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hpre, hhot⟩, hmain⟩ := h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨he, hξ⟩, ha⟩, hw⟩, hz⟩, hp⟩, hL⟩ := hpre
  rw [hotTestFast_eq] at hhot
  refine ⟨hξ, ha, hw, hz, hp, hL, hotTest_sound hhot, M, B, V, C - (969 - h₀) * Z₁,
    refund_sound he hl hheight, fun j hj => ?_⟩
  have hj' : j < b + u + 1 := Nat.lt_succ_of_le hj
  by_cases h₀' : a + w ≤ L₀
  · rw [Nat.ble_eq.mpr h₀', cond_true, Bool.and_eq_true, Nat.ble_eq] at hmain
    refine ⟨L₀, le_rfl, ?_⟩
    rw [bill_full h₀', bill_full hmain.1]
    cases hbr : (Nat.ble w z || Nat.ble w (2 * p + 1))
    · rw [hbr, cond_false] at hmain
      simp only [Bool.or_eq_false_iff] at hbr
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hmain
      have hst := tiltBulkHingeLoop_sound hmain.2.2 j hj'
      have hb := bulkTest_sound (bulk_hinge_of8 hbr.1 hbr.2 hmain.2.1.1.1.1 hmain.2.1.1.1.2
        hmain.2.1.1.2 hmain.2.1.2 hst.2)
      have hpen := hst.1
      omega
    · rw [hbr, cond_true] at hmain
      have hv := allLoop8_sound hmain.2 j hj'
      rw [Bool.and_eq_true, Nat.ble_eq, payAtN_eq, bulkTestFast_eq] at hv
      have hh := bulkTest_sound hv.2
      have hpen := hv.1
      omega
  · have h₀f : Nat.ble (a + w) L₀ = false := by
      cases hb : Nat.ble (a + w) L₀
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h₀'
    rw [h₀f, cond_false] at hmain
    cases hbr : ((Nat.beq z w && Nat.beq p w && Nat.beq t₀ u && Nat.beq r₀ u) ||
        Nat.ble w z || Nat.ble w (2 * p + 1))
    · rw [hbr, cond_false] at hmain
      simp only [Bool.or_eq_false_iff] at hbr
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hmain
      obtain ⟨⟨⟨⟨⟨⟨hw2, hw2'⟩, ht0⟩, hu⟩, h3z⟩, h3z2⟩, hloop⟩ := hmain
      have hst := tiltAdjHingeLoop_sound hw2 hw2' hbr.1.2 hbr.2 ht0 hu h3z h3z2 hloop j hj'
      dsimp only at hst
      obtain ⟨hpen, U, hU, hbill⟩ := hst
      exact ⟨U, hU, by omega⟩
    · rw [hbr, cond_true] at hmain
      have hv := allLoop8_sound hmain j hj'
      rw [Bool.and_eq_true, Nat.ble_eq, payAtN_eq] at hv
      obtain ⟨U, hu, hc⟩ := meterAt_sound ha hw hv.2 (by omega)
      have hpen := hv.1
      exact ⟨U, hu, by omega⟩

end Aster71.Bevel
end
end
end TiltMeter
