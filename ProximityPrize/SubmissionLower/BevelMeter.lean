-- Pure-Nat kernel evaluators over iwantaname21's 71.12 submission be9d010b
-- (commit 31573dfd5); all mathematical definitions and exported theorems preserved.
import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.BevelCouple
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelMeter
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
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ : ℕ}

private theorem nat_div_eq_bm2 (a b : ℕ) : Nat.div a b = a / b := rfl

private def shockN (y2p1 wv' az' wa'z4 w4z' : ℕ) (mj mj' : ℕ) : ℕ :=
  let X₀ := Nat.sub (Nat.add mj' wv') az'
  let d := Nat.sub (Nat.add mj' wa'z4) (Nat.add mj w4z')
  let xh := Nat.div X₀ 2
  Nat.mul (Nat.mul (Nat.div (Nat.mul (Nat.add xh 1) (Nat.add xh 2)) 2)
    (Nat.mul (Nat.add X₀ 1) y2p1)) (Nat.add (Nat.div (Nat.add d 2) 3) 1)

private theorem shockN_eq (a w z y mj a' w' z' v mj' : ℕ) :
    shockN (y / 2 + 1) (w' + v) (a' + 4 * z') (w' + a + 4 * z) (w + a' + 4 * z') mj mj' =
      shock a w z y mj a' w' z' v mj' := by
  unfold shockN shock extra
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_bm2, Nat.add_assoc]

private def allLoop (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allLoop f n

private theorem allLoop_sound {f : ℕ → Bool} {n : ℕ} (h : allLoop f n = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    simp only [allLoop, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · exact h.1

private def bulkHingeLoop (a w z p b r₀ m e δ : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => Hinge.approved a w z p b r₀ (Nat.sub m (Nat.mul e j)) δ j &&
      bulkHingeLoop a w z p b r₀ m e δ j

private theorem bulkHingeLoop_sound {a w z p b r₀ m e δ n : ℕ}
    (h : bulkHingeLoop a w z p b r₀ m e δ n = true) :
    ∀ j < n, Hinge.approved a w z p b r₀ (m - e * j) δ j = true := by
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    simp only [bulkHingeLoop, Bool.and_eq_true, Nat.sub_eq, Nat.mul_eq] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · exact h.1

private def rebateHingeLoop (a w z p a' w' b r₀ y v m e δ y2p1 wv' az' wa'z4 w4z' : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let mj := Nat.sub m (Nat.mul e j)
    let mj' := Nat.sub mj j
    let out := Nat.add (fastLine a' w' v mj') (shockN y2p1 wv' az' wa'z4 w4z' mj mj')
    let inc := Nat.add (fastLine a w y mj) δ
    Nat.ble out inc && Hinge.approved a w z p b r₀ mj (Nat.sub inc out) j &&
      rebateHingeLoop a w z p a' w' b r₀ y v m e δ y2p1 wv' az' wa'z4 w4z' j

private theorem rebateHingeLoop_sound {a w z p a' w' z' b r₀ y v m e δ n : ℕ}
    (h : rebateHingeLoop a w z p a' w' b r₀ y v m e δ
      (y / 2 + 1) (w' + v) (a' + 4 * z') (w' + a + 4 * z) (w + a' + 4 * z') n = true) :
    ∀ j < n,
      let mj := m - e * j
      let out := fastLine a' w' v (mj - j) + shock a w z y mj a' w' z' v (mj - j)
      let inc := fastLine a w y mj + δ
      out ≤ inc ∧ Hinge.approved a w z p b r₀ mj (inc - out) j = true := by
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    simp only [rebateHingeLoop, Bool.and_eq_true, Nat.ble_eq] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · have h1 := h.1
      rw [shockN_eq] at h1
      simpa only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using h1

def meterTestB (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) : Bool :=
  let a' := Nat.sub a b
  let w' := Nat.sub w u
  let z' := Nat.sub z t₀
  let p' := Nat.sub p r₀
  Nat.ble b a && Nat.ble u w && Nat.ble t₀ z && Nat.ble r₀ p && Nat.ble L₁ L₀ &&
  hotTestFast a' w' z' p' m &&
  cond (Nat.ble (Nat.add a w) L₀)
    (Nat.ble (Nat.add a' w') (Nat.sub L₀ L₁) &&
      cond (Nat.ble w z || Nat.ble w (Nat.add (Nat.mul 2 p) 1))
        (allLoop (fun j => bulkTestFast b u a w z p t₀ r₀ (Nat.sub m (Nat.mul e j)) j δ) (Nat.add (Nat.add b u) 1))
        (Nat.beq t₀ 2 && Nat.beq u 6 && Nat.ble (Nat.mul 3 z) w && Nat.ble (Nat.mul 3 (Nat.sub z 2)) (Nat.sub w 6) &&
          bulkHingeLoop a w z p b r₀ m e δ (Nat.add (Nat.add b u) 1)))
    (let y := Nat.sub (Nat.add a w) L₀
     let v := Nat.sub (Nat.add a' w') (Nat.sub L₀ L₁)
     Nat.ble (Nat.sub L₀ L₁) (Nat.add a' w') && Nat.ble v y &&
     checksFit a w z p y m && checksFit a' w' z' p' v m &&
     cond (Nat.ble w z || Nat.ble w (Nat.add (Nat.mul 2 p) 1))
       (allLoop (fun j => rebateTestFast b u a w z p t₀ r₀ y v (Nat.sub m (Nat.mul e j)) j δ) (Nat.add (Nat.add b u) 1))
       (Nat.beq t₀ 2 && Nat.beq u 6 && Nat.ble (Nat.mul 3 z) w && Nat.ble (Nat.mul 3 (Nat.sub z 2)) (Nat.sub w 6) &&
         rebateHingeLoop a w z p a' w' b r₀ y v m e δ
           (Nat.add (Nat.div y 2) 1) (Nat.add w' v) (Nat.add a' (Nat.mul 4 z'))
           (Nat.add (Nat.add w' a) (Nat.mul 4 z)) (Nat.add (Nat.add w a') (Nat.mul 4 z'))
           (Nat.add (Nat.add b u) 1)))

private theorem bulk_hinge_of {b u a w z p t₀ r₀ m j δ : ℕ}
    (h1 : Nat.ble w z = false) (h2 : Nat.ble w (2 * p + 1) = false)
    (ht : t₀ = 2) (hu : u = 6) (hz : 3 * z ≤ w) (hz2 : 3 * (z - 2) ≤ w - 6)
    (ha : Hinge.approved a w z p b r₀ m δ j = true) :
    bulkTest b u a w z p t₀ r₀ m j δ = true := by
  rw [← bulkTestFast_eq]
  unfold bulkTestFast
  rw [h1, cond_false, h2, cond_false]
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
  exact ⟨⟨⟨⟨ht, hu⟩, hz⟩, hz2⟩, ha⟩

theorem meter_soundB (h : meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  unfold meterTestB at h
  dsimp only at h
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_bm2] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hpre, hhot⟩, hmain⟩ := h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hpre
  obtain ⟨⟨⟨⟨ha, hw⟩, hz⟩, hp⟩, hL⟩ := hpre
  rw [hotTestFast_eq] at hhot
  refine ⟨ha, hw, hz, hp, hL, hotTest_sound hhot, fun j hj => ?_⟩
  refine ⟨L₀, le_rfl, ?_⟩
  rw [Nat.add_mul, one_mul, Nat.sub_add_eq]
  by_cases h₀ : a + w ≤ L₀
  · rw [Nat.ble_eq.mpr h₀, cond_true, Bool.and_eq_true, Nat.ble_eq] at hmain
    rw [bill_full h₀, bill_full hmain.1]
    have hj' : j < b + u + 1 := Nat.lt_succ_of_le hj
    cases hbr : (Nat.ble w z || Nat.ble w (2 * p + 1))
    · rw [hbr, cond_false] at hmain
      simp only [Bool.or_eq_false_iff] at hbr
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hmain
      have hb := bulk_hinge_of hbr.1 hbr.2 hmain.2.1.1.1.1 hmain.2.1.1.1.2
        hmain.2.1.1.2 hmain.2.1.2 (bulkHingeLoop_sound hmain.2.2 j hj')
      exact bulkTest_sound hb
    · rw [hbr, cond_true] at hmain
      have hv := allLoop_sound hmain.2 j hj'
      rw [bulkTestFast_eq] at hv
      exact bulkTest_sound hv
  · have h₀f : Nat.ble (a + w) L₀ = false := by
      cases hb : Nat.ble (a + w) L₀
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h₀
    rw [h₀f, cond_false] at hmain
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Nat.ble_eq, Nat.ble_eq] at hmain
    obtain ⟨⟨⟨⟨hv, hy⟩, h₁⟩, h₂⟩, hloop⟩ := hmain
    have hj' : j < b + u + 1 := Nat.lt_succ_of_le hj
    have he : rebateTest b u a w z p t₀ r₀ (a + w - L₀) (a - b + (w - u) - (L₀ - L₁)) (m - e * j) j δ = true := by
      cases hbr : (Nat.ble w z || Nat.ble w (2 * p + 1))
      · rw [hbr, cond_false] at hloop
        simp only [Bool.or_eq_false_iff] at hbr
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hloop
        have hstep := rebateHingeLoop_sound hloop.2 j hj'
        dsimp only at hstep
        unfold rebateTest
        dsimp only
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hstep.1, bulk_hinge_of hbr.1 hbr.2 hloop.1.1.1.1 hloop.1.1.1.2
          hloop.1.1.2 hloop.1.2 hstep.2⟩
      · rw [hbr, cond_true] at hloop
        have hr := allLoop_sound hloop j hj'
        rwa [rebateTestFast_eq] at hr
    have hh := rebate_sound (δ := δ) (j := j) hy ((fit_sound h₁).lower (Nat.sub_le m (e * j)))
      ((fit_sound h₂).lower ((Nat.sub_le _ _).trans (Nat.sub_le m (e * j)))) he
    rwa [Nat.sub_sub_self (le_of_not_ge h₀), Nat.sub_sub_self hv] at hh

/-- Use a separate slope for every contact order when no individual
coordinate or pair cutoff is active. -/
private theorem cond_and_eq {α : Type} (c : Bool) (t f : α) :
    cond c t f = if c = true then t else f := by
  cases c <;> rfl

def ticketMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) : Bool :=
  cond (Nat.blt L₀ (a+w) && Nat.beq z w && Nat.beq p w && Nat.beq t₀ u && Nat.beq r₀ u)
    (Flat.meter b u a w (a+w-L₀) L₁ m e δ)
    (meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ)

theorem ticketMeter_sound (h : ticketMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  unfold ticketMeter at h
  rw [cond_and_eq] at h
  split at h
  next h₀ =>
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h₀
    obtain ⟨⟨⟨⟨hl, hz⟩, hp⟩, ht⟩, hr⟩ := h₀
    subst z p t₀ r₀
    simp only [Flat.meter,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hb,hu,hL⟩,ht⟩,hs⟩ := h
    rw [Nat.sub_sub_self hl.le] at hL
    refine ⟨hb,hu,hu,hu,hL,Flat.hotTest_sound ht,fun j hj => ?_⟩
    have hh := Flat.checked hs (Nat.lt_succ_of_le hj)
    simp only [Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨hz,hx,hy⟩,hc⟩ := hh
    let localY := Flat.localTrim b u a w (a+w-L₀) (m-e*j)
    have hY : localY ≤ a+w-L₀ := min_le_left ..
    have hZ : b+u≤L₁+localY := hz
    refine ⟨a+w-localY,by omega,?_⟩
    have hq := Flat.step_sound (Flat.plain_of hx) (Flat.plain_of hy) hc
    rw [Nat.succ_mul,←Nat.sub_sub,show a+w-localY-L₁=a-b+(w-u)-(localY+L₁-(b+u)) by omega]
    exact hq
  next => exact meter_soundB h

end Aster71.Bevel
end
end
end BevelMeter

section BevelCorner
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

variable {K₀ : Type} [Field K₀] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form K₀} {x y : Shape} {α β : K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ : ℕ}

open Banner
variable {k i' h' k' : ℕ}
def GoodB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  debitC l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c < creditC l a w z q₀ L₀ t₀ r₀ L₁ b u n L h

theorem GoodB.linear (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i i') (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c k k') :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
    (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
    (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (Bevel.poles a w z q₀ L₀))
  have hs := (((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
    (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
    (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
  exact hr.below.strict hs hp h₀ h₁

theorem GoodB.trapezoid (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ 132040*b≤ i) (hj : max i (132040*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132040*b)) 969)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 969)
    (hh : h≤969) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := (max_le hl hd)
  have hx := allowed_down hs (hh₀.trans hr) hh
  have hy := allowed_down hs le_rfl hh
  have hA := GoodB.linear hp (lower_line hh hq hi) hq
    (allowed_down hs (hl.trans hr) (by decide)) hx
    (allowed_down hs hj le_rfl) h₀ h₁
  have hB := GoodB.linear hp (OnLine.fixed p q j) hq
    (allowed_down hs le_rfl (by decide)) hy
    (allowed_down hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact GoodB.linear hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr hh) hy hA hB

def cornerB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h : ℕ) : Bool :=
  let n := limitAt (131071+h) L m e
  Nat.blt ((l+1)*(n*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree a w z q₀ L₀+h*valueDepth a w z q₀ L₀+262144*δ+c)
    +h*valuePoles a w z q₀ L₀)
    ((l+1)*(n*valueCount a w z q₀ L₀+L*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
      h*valueDepth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*valuePoles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))

def cornerB4 (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i j : ℕ) : Bool :=
  let a' := Nat.sub a b
  let w' := Nat.sub w u
  let z' := Nat.sub z t₀
  let q' := Nat.sub q₀ r₀
  let L' := Nat.sub L₀ L₁
  let vc := valueCount a w z q₀ L₀
  let vc' := valueCount a' w' z' q' L'
  let vd := valueDegree a w z q₀ L₀
  let vd' := valueDegree a' w' z' q' L'
  let vdp := valueDepth a w z q₀ L₀
  let vdp' := valueDepth a' w' z' q' L'
  let vp := valuePoles a w z q₀ L₀
  let vp' := valuePoles a' w' z' q' L'
  let lp1 := Nat.add l 1
  let d1 := Nat.add (Nat.add (Nat.mul 131071 vd) (Nat.mul 262144 δ)) c
  let d2 := Nat.mul 131071 vd'
  let d1h := Nat.add d1 (Nat.mul 969 vdp)
  let d2h := Nat.add d2 (Nat.mul 969 vdp')
  let p1 := Nat.mul 969 vp
  let p2 := Nat.mul 969 vp'
  let b969 := Nat.mul 132040 b
  let i969 := cond (Nat.ble i b969) b969 i
  let m178 := Nat.mul m 178353
  let n0 := Nat.sub m178 (Nat.mul e (Nat.sub (Nat.add i 178353) 131071))
  let n1 := Nat.sub m178 (Nat.mul e (Nat.sub (Nat.add i969 178353) 132040))
  let n2 := Nat.sub m178 (Nat.mul e (Nat.sub (Nat.add j 178353) 131071))
  let n3 := Nat.sub m178 (Nat.mul e (Nat.sub (Nat.add j 178353) 132040))
  Nat.blt (Nat.mul lp1 (Nat.add (Nat.mul n0 vc') d1)) (Nat.mul lp1 (Nat.add (Nat.add (Nat.mul n0 vc) (Nat.mul i vc')) d2)) &&
  Nat.blt (Nat.add (Nat.mul lp1 (Nat.add (Nat.mul n1 vc') d1h)) p1) (Nat.add (Nat.mul lp1 (Nat.add (Nat.add (Nat.mul n1 vc) (Nat.mul i969 vc')) d2h)) p2) &&
  Nat.blt (Nat.mul lp1 (Nat.add (Nat.mul n2 vc') d1)) (Nat.mul lp1 (Nat.add (Nat.add (Nat.mul n2 vc) (Nat.mul j vc')) d2)) &&
  Nat.blt (Nat.add (Nat.mul lp1 (Nat.add (Nat.mul n3 vc') d1h)) p1) (Nat.add (Nat.mul lp1 (Nat.add (Nat.add (Nat.mul n3 vc) (Nat.mul j vc')) d2h)) p2)

theorem cornerB4_eq (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i j : ℕ) :
    cornerB4 b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i j =
      (cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 &&
       cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132040*b)) 969 &&
       cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 &&
       cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 969) := by
  have hmax : cond (Nat.ble i (132040*b)) (132040*b) i = max i (132040*b) := by
    by_cases h : i ≤ 132040 * b
    · rw [Nat.ble_eq.mpr h, cond_true, Nat.max_eq_right h]
    · have hf : Nat.ble i (132040 * b) = false := by
        cases hb : Nat.ble i (132040 * b)
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) h
      rw [hf, cond_false, Nat.max_eq_left (by omega)]
  unfold cornerB4 cornerB limitAt
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  rw [hmax]
  congr 1; congr 1; congr 1
  · congr 1 <;> ring
  · congr 1 <;> ring
  · congr 1 <;> ring
  · congr 1 <;> ring

theorem corner_soundB (ha : Model a w z q₀) (ht : Model (a-b) (w-u) (z-t₀) (q₀-r₀))
    (h₁ : Fit a w z q₀ (a+w-L₀))
    (h₂ : Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁)))
    (hc : cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h=true) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h := by
  unfold GoodB
  dsimp only [debitC,creditC]
  rw [←valueCount_eq h₁ ha,←valueCount_eq h₂ ht,←valueDegree_eq h₁ ha,
    ←valueDegree_eq h₂ ht,←valueDepth_eq h₁ ha,←valueDepth_eq h₂ ht,
    ←valuePoles_eq h₁ ha,←valuePoles_eq h₂ ht]
  exact Nat.blt_eq.mp hc

end Aster71.Bevel
end
end
end BevelCorner

section BevelFund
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
variable {L₀ L₁ t₀ δ localY₀₀ localY₀₁ X₀ : ℕ}

open Banner
variable {g g₀ g₁ : ℕ}

def ready (a w z p L : ℕ) :=
  modelTest a w z p && checksFit a w z p (a+w-L) 0

theorem ready_sound (hh : ready a w z p L=true) :
    Model a w z p ∧ Fit a w z p (a+w-L) := by
  rw [ready,Bool.and_eq_true] at hh
  exact ⟨modelTest_sound hh.1,(fit_sound hh.2).toFit⟩

structure Ticket where
  depth : ℕ
  scale : ℕ
  top : ℕ
  charge : ℕ
  trim : ℕ

def Ticket.check (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) : Bool :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  let i969 := cond (Nat.ble i (132040*b)) (132040*b) i
  Nat.ble a l && Nat.ble a L₀ && Nat.ble (a-b) (L₀-L₁) && (Nat.beq g₀ g₁ || Nat.ble (a-b+(w-u)) (L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  Nat.ble d e && (Nat.beq i (131071*b) || Nat.ble (132040*b) i) && Nat.ble i969 j &&
    Nat.ble (e*(j+178353-131071)+j+131071*(a-b)) (m*178353) &&
    cornerB4 b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i j &&
    ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


def FundsB (b u a w z q₀ t₀ r₀ l d c g L h : ℕ) :=
  ∃ L₀ L₁ m e δ,b+g≤L₁ ∧ (b+g=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
    allowed (131071+h) L m e ∧ Funded b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

theorem Ticket.sound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤969) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsB b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [check, cornerB4_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hL₀⟩, hL₁⟩, hg₁⟩, hA⟩, hB⟩, he⟩, hi⟩, hj_c⟩, hk⟩, ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩⟩, hm⟩ := hx
  have hj : max i (132040 * b) ≤ j := by
    by_cases hcmp : i ≤ 132040 * b
    · rw [Nat.ble_eq.mpr hcmp, cond_true] at hj_c
      rwa [Nat.max_eq_right hcmp]
    · have hf : Nat.ble i (132040 * b) = false := by
        cases hb : Nat.ble i (132040 * b)
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) hcmp
      rw [hf, cond_false] at hj_c
      rwa [Nat.max_eq_left (by omega)]
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178353-(131071+h)≤j+178353-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,allowed_down ha hr hh,
    ticketMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

end Aster71.Bevel
end
end
end BevelFund

section BevelCoverage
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
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ : ℕ}

variable {g₀ g₁ g₂ i' : ℕ}

def Coverage (b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ : ℕ) :=
  ∀ h L g,h≤969 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    FundsB b u a w z q₀ t₀ r₀ l d c g L h

def pack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => Nat.ble j i
  | i,x::xs => x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem agree {xs : List Ticket}
    (hx : pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [pack,Nat.ble_eq] at hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [pack,Bool.and_eq_true] at hx
    intro h L g hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.sound hg hk hx.1 hh hl he hd
    exact ih hx.2 h L g hh hd (by omega) hr hg hk

theorem Coverage.join (h₀ : Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
    (h₁ : Coverage b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁) :
    Coverage b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁ := by
  intro h L g hh hd hl hr hg hk
  rcases lt_or_ge L j with he|he
  · exact h₀ h L g hh hd hl he hg hk
  exact h₁ h L g hh hd he hr hg hk

theorem Coverage.stack (h₀ : Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
    (h₁ : Coverage b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂) :
    Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₂ := by
  intro h L g hh hd hl hr hg hk
  rcases le_or_gt g g₁ with he|he
  · exact h₀ h L g hh hd hl hr hg he
  exact h₁ h L g hh hd hl hr he hk

def MapReady (b u a w z q₀ t₀ r₀ l d c : ℕ) :=
  Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178353+1) 0 u

theorem choose_funds (hm : MapReady b u a w z q₀ t₀ r₀ l d c)
    (hh : h≤969) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178353) (H : Form k)
    (hb : H.totalDegree=b) (hu : Raw.index H=u) :
    ∃ L₀ L₁ m e δ,topSlope H≤L₁ ∧ (topSlope H=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
      allowed (131071+h) L m e ∧ Funded b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c := by
  have ⟨hs,ht⟩ := slope_range H
  rw [hb] at hs
  rw [hb,hu] at ht
  have hx := hm h L (topSlope H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
  rwa [FundsB,Nat.add_sub_of_le hs] at hx

end Aster71.Bevel
end
end
end BevelCoverage
