import ProximityPrize.SubmissionLower.RankBoxes7066

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Two
noncomputable section
open Finset Module
open scoped Classical BigOperators
open Koala7044.Five Koala7044.Seed
open Koala7049.Lift
open Rect Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route

variable {D w A B t i e a : ℕ} {x : Jets5} {L R s : ℚ}

def portion (a u : ℕ) : ℚ := ((a-u:ℕ):ℚ)/a
def slope (t i : ℕ) : ℚ := 2*(i:ℚ)/(3*t)
def interp (s L : ℚ) := 1-s*(1-L)
def retain (D w A B t : ℕ) (x : Jets5) : ℚ :=
  portion (D+1-w+t) (t*(peak5 geo x-1)) *
    portion (A+1) (t*peak5 tagZ x) * portion (B+1) (t*peak5 tagV x)

lemma portion_nn (a u : ℕ) : 0 ≤ portion a u := by unfold portion;positivity
lemma portion_le (a u : ℕ) : portion a u ≤ 1 := by
  by_cases h : 0 < a
  · exact (div_le_iff₀ (by exact_mod_cast h : (0:ℚ)<a)).mpr
      (by rw [one_mul];exact_mod_cast Nat.sub_le a u)
  simp [portion,show a = 0 by omega]
lemma portion_mul (a u : ℕ) : portion a u * a = ((a-u:ℕ):ℚ) := by
  by_cases ha : 0 < a
  · exact div_mul_cancel₀ _ (by positivity)
  simp [show a=0 by omega]

lemma retained : 0 ≤ retain D w A B t x ∧ retain D w A B t x ≤ 1 := by
  unfold retain
  have hh {p q : ℚ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
      0 ≤ p*q ∧ p*q ≤ 1 :=
    ⟨mul_nonneg hp.1 hq.1,(mul_le_mul hp.2 hq.2 hq.1 zero_le_one).trans_eq (one_mul _)⟩
  exact hh (hh ⟨portion_nn ..,portion_le ..⟩ ⟨portion_nn ..,portion_le ..⟩)
    ⟨portion_nn ..,portion_le ..⟩

lemma slope_le (ht : 0 < t) (hi : i ≤ t) : slope t i ≤ 2/3 := by
  unfold slope
  rw [div_le_iff₀ (by positivity)]
  linarith [show (i:ℚ) ≤ t by exact_mod_cast hi]
lemma slope_nn (t i : ℕ) : 0 ≤ slope t i := by unfold slope;positivity
lemma slope_mul (ht : 0 < t) (i : ℕ) : slope t i * (3*t) = 2*i := by
  exact div_mul_cancel₀ _ (by positivity)

lemma interp_pos (hs : 0 ≤ s) (hs' : s ≤ 1) (hL : 0 ≤ L) : 0 ≤ interp s L := by
  unfold interp
  nlinarith only [hs',mul_nonneg hs hL]
lemma interp_prod (hs : 0 ≤ s) (hs' : s ≤ 1) (hL : L ≤ 1) (hR : R ≤ 1) :
    interp s L * interp s R ≤ interp s (L*R) := by
  unfold interp
  linarith only [mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs'))
    (mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hR))]

lemma clip_size (ht : 0 < t) (hi : i ≤ t) (a e : ℕ) :
    ((a-i*e:ℕ):ℚ) ≤ interp (slope t i) (portion a (t*e)) * a := by
  have hs := slope_nn t i
  have hs' := slope_le ht hi
  have hp := portion_nn a (t*e)
  have hu : 0 ≤ interp (slope t i) (portion a (t*e)) := interp_pos hs (by linarith) hp
  by_cases h : i*e ≤ a
  · have hk : (1-portion a (t*e))*a ≤ (t:ℚ)*e := by
      rw [sub_mul,one_mul,portion_mul]
      have he : a ≤ (a-t*e)+t*e := by omega
      linarith only [show (a:ℚ) ≤ ((a-t*e:ℕ):ℚ)+t*e by exact_mod_cast he]
    have hl := mul_le_mul_of_nonneg_left hk hs
    have he := congrArg (fun z : ℚ => z*e) (slope_mul ht i)
    rw [Nat.cast_sub h,Nat.cast_mul,interp]
    linarith only [hl,he,mul_nonneg (Nat.cast_nonneg (α:=ℚ) i) (Nat.cast_nonneg (α:=ℚ) e)]
  rw [Nat.sub_eq_zero_of_le (by omega : a ≤ i*e),Nat.cast_zero]
  exact mul_nonneg hu (Nat.cast_nonneg _)

lemma clip_height (hd : 3*w ≤ D) (ht : 0 < t) (hi : i ≤ t) (hwt : 2*t ≤ w) (e : ℕ) :
    (2:ℚ)*off D w i e ≥
      slope t i * (1-portion (D+1-w+t) (t*(e-1))) * ((2*(D-i)+2-(w-i):ℕ):ℚ) := by
  let H := D+1-w+t
  let J := 2*(D-i)+2-(w-i)
  have hs := slope_nn t i
  have hs' := slope_le ht hi
  have hd' : J ≤ 2*D := by unfold J;omega
  have hj : J ≤ 3*H := by unfold J H;omega
  let q := 1-portion H (t*(e-1))
  have hq : 0 ≤ q := sub_nonneg.mpr (portion_le ..)
  have hq' : q ≤ 1 := sub_le_self _ (portion_nn ..)
  change (2:ℚ)*off D w i e ≥ slope t i * q * J
  unfold off
  rcases le_total (D-w) (i*(e-1)) with h|h
  · rw [min_eq_left h]
    have hv := mul_le_mul hs' hq' hq (by norm_num : (0:ℚ) ≤ 2/3)
    have hh : 2*D ≤ 3*(D-w) := by omega
    have hu : (J:ℚ) ≤ 3*((D-w:ℕ):ℚ) := by exact_mod_cast hd'.trans hh
    exact (mul_le_mul hv hu (Nat.cast_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [min_eq_right h,Nat.cast_mul]
  have hk : q*H ≤ (t:ℚ)*((e-1:ℕ):ℚ) := by
    rw [show q = _ from (rfl : q = 1-portion H (t*(e-1))),sub_mul,one_mul,portion_mul]
    have he : H ≤ (H-t*(e-1))+t*(e-1) := by omega
    linarith only [show (H:ℚ) ≤ ((H-t*(e-1):ℕ):ℚ)+t*((e-1:ℕ):ℚ) by exact_mod_cast he]
  have he := congrArg (fun z : ℚ => z*((e-1:ℕ):ℚ)) (slope_mul ht i)
  have hh := mul_le_mul_of_nonneg_left (show (J:ℚ) ≤ 3*H by exact_mod_cast hj) (mul_nonneg hs hq)
  linarith only [hh,he,mul_le_mul_of_nonneg_left hk hs]

lemma height_bound (hd : 3*w ≤ D) (ht : 0 < t) (hi : i ≤ t) (hwt : 2*t ≤ w) (e : ℕ) :
    (points (D-i-off D w i e) (w-i):ℚ) ≤
      interp (slope t i) (portion (D+1-w+t) (t*(e-1))) * points (D-i) (w-i) := by
  have hm : off D w i e ≤ D-w := min_le_left _ _
  have he : 2*(D-i-off D w i e)+2-(w-i)+2*off D w i e = 2*(D-i)+2-(w-i) := by omega
  have hh : ((2*(D-i-off D w i e)+2-(w-i):ℕ):ℚ) + 2*(off D w i e:ℚ) =
      ((2*(D-i)+2-(w-i):ℕ):ℚ) := by exact_mod_cast he
  have hk : ((2*(D-i-off D w i e)+2-(w-i):ℕ):ℚ) ≤
      interp (slope t i) (portion (D+1-w+t) (t*(e-1))) * ((2*(D-i)+2-(w-i):ℕ):ℚ) := by
    unfold interp
    linarith only [hh,clip_height hd ht hi hwt e]
  unfold points
  rw [Nat.cast_mul,Nat.cast_mul (((w-i)/2+1)*((w-i)+1-(w-i)/2))]
  rw [mul_left_comm (interp ..)]
  exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)

lemma large_bound (hd : 3*w ≤ D) (ht : 0 < t) (hi : i ≤ t) (hwt : 2*t ≤ w) :
    (large D w A B i x : ℚ) ≤
      interp (slope t i) (retain D w A B t x) * (units A B : ℚ) * points (D-i) (w-i) := by
  let z := portion (A+1) (t*peak5 tagZ x)
  let v := portion (B+1) (t*peak5 tagV x)
  let d := portion (D+1-w+t) (t*(peak5 geo x-1))
  let r := slope t i
  have hr : 0 ≤ r := slope_nn ..
  have hr' : r ≤ 1 := (slope_le ht hi).trans (by norm_num)
  have hz : 0 ≤ interp r z := interp_pos hr hr' (portion_nn ..)
  have hv : 0 ≤ interp r v := interp_pos hr hr' (portion_nn ..)
  have hd' : 0 ≤ interp r d := interp_pos hr hr' (portion_nn ..)
  have hd₁ : d*z ≤ 1 :=
    (mul_le_mul (portion_le ..) (portion_le ..) (portion_nn ..) zero_le_one).trans_eq (one_mul _)
  have hmul : interp r d * interp r z * interp r v ≤ interp r (d*z*v) :=
    (mul_le_mul_of_nonneg_right (interp_prod hr hr' (portion_le ..) (portion_le ..)) hv).trans
      (interp_prod hr hr' hd₁ (portion_le ..))
  let P := points (D-i) (w-i)
  have hl := mul_le_mul (clip_size ht hi (A+1) (peak5 tagZ x))
    (clip_size ht hi (B+1) (peak5 tagV x)) (Nat.cast_nonneg (α:=ℚ) _) (mul_nonneg hz (Nat.cast_nonneg _))
  have hq := mul_le_mul hl (height_bound hd ht hi hwt (peak5 geo x)) (Nat.cast_nonneg (α:=ℚ) _)
    (mul_nonneg (mul_nonneg hz (Nat.cast_nonneg _)) (mul_nonneg hv (Nat.cast_nonneg _)))
  unfold large units
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul (A+1)]
  exact hq.trans (by
    change interp r z * ((A+1:ℕ):ℚ) * (interp r v * ((B+1:ℕ):ℚ)) * (interp r d * (P:ℚ)) ≤
      interp r (d*z*v) * (((A+1:ℕ):ℚ)*((B+1:ℕ):ℚ)) * (P:ℚ)
    linarith only [mul_le_mul_of_nonneg_right hmul
      (by positivity : (0:ℚ) ≤ ((A+1:ℕ):ℚ)*((B+1:ℕ):ℚ)*P)])

lemma reduced_height (hd : 3*w ≤ D) (ht : 2*t ≤ w) (he : 1 ≤ e)
    (h : t*e+(w-2*t) ≤ D) :
    portion (D+1-w+t) (t*(e-1)) * points (D-t) (w-2*t) ≤
      (points (D-t*e) (w-2*t) : ℚ) := by
  let H := D+1-w+t
  let J := 2*(D-t)+2-(w-2*t)
  let K := 2*(D-t*e)+2-(w-2*t)
  let p := portion H (t*(e-1))
  have hte : t*e = t+t*(e-1) := by
    conv => lhs;rhs;rw [←Nat.sub_add_cancel he]
    ring
  have hm : 2*H ≤ J := by unfold H J;omega
  have hk : K+2*(t*(e-1))=J := by unfold K J;omega
  have hr : t*(e-1) ≤ H := by unfold H;omega
  have hp := portion_mul H (t*(e-1))
  rw [Nat.cast_sub hr] at hp
  have hq : (0:ℚ) ≤ 1-p := sub_nonneg.mpr (portion_le ..)
  have hu : p*(J:ℚ) ≤ K := by
    have hh : (K:ℚ)+2*(↑(t*(e-1):ℕ):ℚ)=J := by exact_mod_cast hk
    have hs : p*H = (H:ℚ)-↑(t*(e-1):ℕ) := hp
    linarith only [hh,hs,mul_le_mul_of_nonneg_left (by exact_mod_cast hm : 2*(H:ℚ)≤J) hq]
  let C := ((w-2*t)/2+1)*(w-2*t+1-(w-2*t)/2)
  change p*((C*J:ℕ):ℚ) ≤ ((C*K:ℕ):ℚ)
  rw [Nat.cast_mul C J,Nat.cast_mul C K,mul_left_comm p]
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

lemma small_bound (hd : 3*w ≤ D) (ht : 2*t ≤ w) (he : 1 ≤ peak5 geo x) :
    retain D w A B t x * (units A B : ℚ) * points (D-t) (w-2*t) ≤
      (small D w A B t x : ℚ) := by
  let p := portion (D+1-w+t) (t*(peak5 geo x-1))
  have hq : retain D w A B t x * (units A B : ℚ) =
      ((A+1-t*peak5 tagZ x:ℕ):ℚ)*((B+1-t*peak5 tagV x:ℕ):ℚ)*p := by
    unfold retain units
    rw [Nat.cast_mul,←portion_mul (A+1) (t*peak5 tagZ x),←portion_mul (B+1) (t*peak5 tagV x)]
    unfold p
    ring
  rw [hq,mul_assoc _ p]
  unfold small
  split
  · next h =>
    have ha : A-t*peak5 tagZ x+1 = A+1-t*peak5 tagZ x := by omega
    have hb : B-t*peak5 tagV x+1 = B+1-t*peak5 tagV x := by omega
    unfold units
    rw [ha,hb,Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (reduced_height hd ht he h.1) (by positivity)
  · next h =>
    by_cases ha : A < t*peak5 tagZ x
    · simp [Nat.sub_eq_zero_of_le (show A+1 ≤ t*peak5 tagZ x by omega)]
    by_cases hb : B < t*peak5 tagV x
    · simp [Nat.sub_eq_zero_of_le (show B+1 ≤ t*peak5 tagV x by omega)]
    have hte : t*peak5 geo x = t+t*(peak5 geo x-1) := by
      conv => lhs;rhs;rw [←Nat.sub_add_cancel he]
      ring
    have hp : D+1-w+t ≤ t*(peak5 geo x-1) := by omega
    simp [p,portion,Nat.sub_eq_zero_of_le hp]

end
end Koala7054.Layer.Two
