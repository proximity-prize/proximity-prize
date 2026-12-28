-- Pure-Nat direct-primitive, loop-hoisted kernel evaluators over iwantaname21's 71.12
-- submission be9d010b (commit 31573dfd5); all mathematical theorems preserved identically.
-- SpotMeter
import ProximityPrize.SubmissionLower.Slateord7_11
import ProximityPrize.SubmissionLower.BevelCouple
set_option linter.all false
set_option Elab.async false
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
namespace Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

variable {M B C J : ℕ}

private theorem nat_div_eq_714 (a b : ℕ) : Nat.div a b = a / b := rfl

private def allLoop7 (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allLoop7 f n

private theorem allLoop7_sound {f : ℕ → Bool} {n : ℕ} (h : allLoop7 f n = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    simp only [allLoop7, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · exact h.1

private def shockN7 (y2p1 wv' az' wa'z4 w4z' m m' : ℕ) : ℕ :=
  let x0 := Nat.sub (Nat.add m' wv') az'
  let xh := Nat.div x0 2
  let d := Nat.sub (Nat.add m' wa'z4) (Nat.add m w4z')
  Nat.mul
    (Nat.mul (Nat.div (Nat.mul (Nat.add xh 1) (Nat.add xh 2)) 2)
      (Nat.mul (Nat.add x0 1) y2p1))
    (Nat.add (Nat.div (Nat.add d 2) 3) 1)

private theorem shockN7_eq (a w z y m a' w' z' v m' : ℕ) :
    shockN7 (y / 2 + 1) (w' + v) (a' + 4 * z') (w' + a + 4 * z) (w + a' + 4 * z') m m' =
      shock a w z y m a' w' z' v m' := by
  unfold shockN7 shock extra
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_714, Nat.add_assoc]

private def bulkSlideHinge7 (a w z p b r₀ m e dc M B : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let pen := Nat.mul B (Nat.sub M j)
    Nat.ble pen dc &&
      Hinge.approved a w z p b r₀ (Nat.sub m (Nat.mul e j)) (Nat.sub dc pen) j &&
      bulkSlideHinge7 a w z p b r₀ m e dc M B j

private theorem bulkSlideHinge7_sound {a w z p b r₀ m e dc M B n : ℕ}
    (h : bulkSlideHinge7 a w z p b r₀ m e dc M B n = true) :
    ∀ j < n, B * (M - j) ≤ dc ∧
      Hinge.approved a w z p b r₀ (m - e * j) (dc - B * (M - j)) j = true := by
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    simp only [bulkSlideHinge7, Bool.and_eq_true, Nat.ble_eq] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · simpa only [Nat.sub_eq, Nat.mul_eq] using h.1

private def rebateSlideHinge7 (a w z p a' w' b r₀ y v m e dc M B y2p1 wv' az' wa'z4 w4z' : ℕ) :
    ℕ → Bool
  | 0 => true
  | j + 1 =>
    let pen := Nat.mul B (Nat.sub M j)
    let mj := Nat.sub m (Nat.mul e j)
    let mj' := Nat.sub mj j
    let out := Nat.add (fastLine a' w' v mj') (shockN7 y2p1 wv' az' wa'z4 w4z' mj mj')
    let inc := Nat.add (fastLine a w y mj) (Nat.sub dc pen)
    Nat.ble pen dc && Nat.ble out inc &&
      Hinge.approved a w z p b r₀ mj (Nat.sub inc out) j &&
      rebateSlideHinge7 a w z p a' w' b r₀ y v m e dc M B y2p1 wv' az' wa'z4 w4z' j

private theorem rebateSlideHinge7_sound {a w z p a' w' z' b r₀ y v m e dc M B n : ℕ}
    (h : rebateSlideHinge7 a w z p a' w' b r₀ y v m e dc M B
      (y / 2 + 1) (w' + v) (a' + 4 * z') (w' + a + 4 * z) (w + a' + 4 * z') n = true) :
    ∀ j < n,
      let pen := B * (M - j)
      let mj := m - e * j
      let out := fastLine a' w' v (mj - j) + shock a w z y mj a' w' z' v (mj - j)
      let inc := fastLine a w y mj + (dc - pen)
      pen ≤ dc ∧ out ≤ inc ∧ Hinge.approved a w z p b r₀ mj (inc - out) j = true := by
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    simp only [rebateSlideHinge7, Bool.and_eq_true, Nat.ble_eq] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · have h1 := h.1
      rw [shockN7_eq] at h1
      simpa only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using ⟨h1.1.1, h1.1.2, h1.2⟩

private theorem bulk_hinge_of7 {b u a w z p t₀ r₀ m j δ : ℕ}
    (h1 : Nat.ble w z = false) (h2 : Nat.ble w (2 * p + 1) = false)
    (ht : t₀ = 2) (hu : u = 6) (hz : 3 * z ≤ w) (hz2 : 3 * (z - 2) ≤ w - 6)
    (ha : Hinge.approved a w z p b r₀ m δ j = true) :
    bulkTest b u a w z p t₀ r₀ m j δ = true := by
  rw [← bulkTestFast_eq]
  unfold bulkTestFast
  rw [h1, cond_false, h2, cond_false]
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
  exact ⟨⟨⟨⟨ht, hu⟩, hz⟩, hz2⟩, ha⟩

def slideTest (b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J : ℕ) : Bool :=
  let a' := Nat.sub a b
  let w' := Nat.sub w u
  let z' := Nat.sub z t₀
  let p' := Nat.sub p r₀
  let dc := Nat.add δ C
  let cnt := Nat.add (Nat.add b u) 1
  Nat.ble (Nat.mul 262144 C) (Nat.mul B (Nat.sub (quota b (threshold b u a w L₀ L₁) M) J)) &&
  Nat.ble b a && Nat.ble u w && Nat.ble t₀ z && Nat.ble r₀ p && Nat.ble L₁ L₀ &&
  hotTestFast a' w' z' p' m &&
  cond (Nat.ble (Nat.add a w) L₀)
    (Nat.ble (Nat.add a' w') (Nat.sub L₀ L₁) &&
      cond (Nat.ble w z || Nat.ble w (Nat.add (Nat.mul 2 p) 1))
        (allLoop7 (fun j =>
          let pen := Nat.mul B (Nat.sub M j)
          Nat.ble pen dc && bulkTestFast b u a w z p t₀ r₀ (Nat.sub m (Nat.mul e j)) j (Nat.sub dc pen)) cnt)
        (Nat.beq t₀ 2 && Nat.beq u 6 && Nat.ble (Nat.mul 3 z) w &&
          Nat.ble (Nat.mul 3 (Nat.sub z 2)) (Nat.sub w 6) &&
          bulkSlideHinge7 a w z p b r₀ m e dc M B cnt))
    (let y := Nat.sub (Nat.add a w) L₀
     let v := Nat.sub (Nat.add a' w') (Nat.sub L₀ L₁)
     Nat.ble (Nat.sub L₀ L₁) (Nat.add a' w') && Nat.ble v y &&
     checksFit a w z p y m && checksFit a' w' z' p' v m &&
     cond (Nat.ble w z || Nat.ble w (Nat.add (Nat.mul 2 p) 1))
       (allLoop7 (fun j =>
         let pen := Nat.mul B (Nat.sub M j)
         Nat.ble pen dc && rebateTestFast b u a w z p t₀ r₀ y v (Nat.sub m (Nat.mul e j)) j (Nat.sub dc pen)) cnt)
       (Nat.beq t₀ 2 && Nat.beq u 6 && Nat.ble (Nat.mul 3 z) w &&
         Nat.ble (Nat.mul 3 (Nat.sub z 2)) (Nat.sub w 6) &&
         rebateSlideHinge7 a w z p a' w' b r₀ y v m e dc M B
           (Nat.add (Nat.div y 2) 1) (Nat.add w' v) (Nat.add a' (Nat.mul 4 z'))
           (Nat.add (Nat.add w' a) (Nat.mul 4 z)) (Nat.add (Nat.add w a') (Nat.mul 4 z')) cnt))

theorem slide_sound {L : ℕ} (h : slideTest b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J=true)
    (hl : L ≤ J) : Sliding b u a w z p L₀ t₀ r₀ L₁ m e δ L := by
  unfold slideTest at h
  dsimp only at h
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_714] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hpre, hhot⟩, hmain⟩ := h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hpre
  obtain ⟨⟨⟨⟨⟨he, ha⟩, hw⟩, hz⟩, hp⟩, hL⟩ := hpre
  rw [hotTestFast_eq] at hhot
  refine ⟨ha, hw, hz, hp, hL, hotTest_sound hhot, M, B, C,
    he.trans (Nat.mul_le_mul_left B (Nat.sub_le_sub_left hl _)), fun j hj => ?_⟩
  rw [Nat.add_mul, one_mul, Nat.sub_add_eq]
  have hj' : j < b + u + 1 := Nat.lt_succ_of_le hj
  by_cases h₀ : a + w ≤ L₀
  · rw [Nat.ble_eq.mpr h₀, cond_true, Bool.and_eq_true, Nat.ble_eq] at hmain
    rw [bill_full h₀, bill_full hmain.1]
    cases hbr : (Nat.ble w z || Nat.ble w (2 * p + 1))
    · rw [hbr, cond_false] at hmain
      simp only [Bool.or_eq_false_iff] at hbr
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hmain
      have hst := bulkSlideHinge7_sound hmain.2.2 j hj'
      have hb := bulkTest_sound (bulk_hinge_of7 hbr.1 hbr.2 hmain.2.1.1.1.1 hmain.2.1.1.1.2
        hmain.2.1.1.2 hmain.2.1.2 hst.2)
      have hpen := hst.1
      omega
    · rw [hbr, cond_true] at hmain
      have hv := allLoop7_sound hmain.2 j hj'
      rw [Bool.and_eq_true, Nat.ble_eq, bulkTestFast_eq] at hv
      have hh := bulkTest_sound hv.2
      have hpen := hv.1
      omega
  · have h₀f : Nat.ble (a + w) L₀ = false := by
      cases hb : Nat.ble (a + w) L₀
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h₀
    rw [h₀f, cond_false] at hmain
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Nat.ble_eq, Nat.ble_eq] at hmain
    obtain ⟨⟨⟨⟨hv, hy⟩, h₁⟩, h₂⟩, hloop⟩ := hmain
    have hstep : B * (M - j) ≤ δ + C ∧
        rebateTest b u a w z p t₀ r₀ (a + w - L₀) (a - b + (w - u) - (L₀ - L₁))
          (m - e * j) j (δ + C - B * (M - j)) = true := by
      cases hbr : (Nat.ble w z || Nat.ble w (2 * p + 1))
      · rw [hbr, cond_false] at hloop
        simp only [Bool.or_eq_false_iff] at hbr
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hloop
        have hst := rebateSlideHinge7_sound hloop.2 j hj'
        dsimp only at hst
        refine ⟨hst.1, ?_⟩
        unfold rebateTest
        dsimp only
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hst.2.1, bulk_hinge_of7 hbr.1 hbr.2 hloop.1.1.1.1 hloop.1.1.1.2
          hloop.1.1.2 hloop.1.2 hst.2.2⟩
      · rw [hbr, cond_true] at hloop
        have hr := allLoop7_sound hloop j hj'
        rw [Bool.and_eq_true, Nat.ble_eq, rebateTestFast_eq] at hr
        exact hr
    have hh := rebate_sound (δ := δ + C - B * (M - j)) (j := j) hy
      ((fit_sound h₁).lower (Nat.sub_le m (e * j)))
      ((fit_sound h₂).lower ((Nat.sub_le _ _).trans (Nat.sub_le m (e * j))))
      hstep.2
    rw [Nat.sub_sub_self (le_of_not_ge h₀), Nat.sub_sub_self hv] at hh
    have hpen := hstep.1
    omega

end Aster71.Bevel.Spot
end
end
