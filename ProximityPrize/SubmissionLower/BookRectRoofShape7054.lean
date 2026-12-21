import ProximityPrize.SubmissionLower.Bezout4Cap7014
import ProximityPrize.SubmissionLower.GraphSurface7044
import ProximityPrize.SubmissionLower.Fees7024

set_option autoImplicit false
set_option Elab.async false

section RectRoofShape7054

set_option maxHeartbeats 980000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


def volume (D W : ℚ) := if W ≤ D then 3*W^2*(2*D-W) else 4*D^3-(2*D-W)^3
def slope (D W : ℚ) := if W ≤ D then 2*W^2 else 4*D^2-2*(2*D-W)^2
def rise (D W : ℚ) := if W ≤ D then 4*D*W-3*W^2 else (2*D-W)^2
def share (D W d w : ℚ) := slope D W*d + rise D W*w

lemma eq_share : volume D W = share D W D W := by
  unfold volume share slope rise
  split <;> ring

lemma nonneg (ha : 0 ≤ W) (hb : W ≤ 2*D) : 0 ≤ slope D W ∧ 0 ≤ rise D W := by
  unfold slope rise
  split
  · exact ⟨by positivity,by nlinarith⟩
  · exact ⟨by nlinarith,by positivity⟩

lemma share_nn (ha : 0 ≤ W) (hb : W ≤ 2*D) (hc : 0 ≤ d) (hd : 0 ≤ w) :
    0 ≤ share D W d w := by
  obtain ⟨h₁,h₂⟩ := nonneg ha hb
  exact add_nonneg (mul_nonneg h₁ hc) (mul_nonneg h₂ hd)

lemma volume_nn (ha : 0 ≤ W) (hb : W ≤ 2*D) : 0 ≤ volume D W := by
  rw [eq_share]
  exact share_nn ha hb (by linarith) ha

lemma volume_pos (ha : 0 < W) (hb : W ≤ 2*D) : 0 < volume D W := by
  have hd : 0 < D := by linarith
  unfold volume
  split
  · have : 0 < 2*D-W := by linarith
    positivity
  · have : (2*D-W)^3 ≤ D^3 := by gcongr <;> linarith
    linarith [show 0 < D^3 by positivity]

lemma share_mono (ha : 0 ≤ W) (hb : W ≤ 2*D) (hc : x ≤ d) (hd : y ≤ w) :
    share D W x y ≤ share D W d w := by
  obtain ⟨h₁,h₂⟩ := nonneg ha hb
  exact add_le_add (mul_le_mul_of_nonneg_left hc h₁) (mul_le_mul_of_nonneg_left hd h₂)

end Roof

end
end Koala7054

end RectRoofShape7054

section RectRoofSlope7054

set_option maxHeartbeats 980000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


lemma inner (hW : 0 ≤ W) (h : W ≤ D) (hw : 0 ≤ w) (h' : w ≤ d) :
    (volume D W)^2 * volume d w ≤ (share D W d w)^3 := by
  have h₀ : 0 ≤ 2*d-w := by linarith
  have h₁ : 0 ≤ 2*D-W := by linarith
  rw [←sub_nonneg]
  have he : (share D W d w)^3 - (volume D W)^2 * volume d w =
      W^3*(W*(2*d-w)-(2*D-W)*w)^2*(W*(2*d-w)+8*(2*D-W)*w) := by
    simp only [share,rise,slope,volume,if_pos h,if_pos h']
    ring
  rw [he]
  positivity

lemma outer (hW : W ≤ 2*D) (h : D ≤ W) (hw : w ≤ 2*d) (h' : d ≤ w) :
    (volume D W)^2 * volume d w ≤ (share D W d w)^3 := by
  have h₀ : 0 ≤ 2*d-w := by linarith
  have h₁ : 0 ≤ 2*D-W := by linarith
  have hd : 0 ≤ d := by linarith
  have hD : 0 ≤ D := by linarith
  have hs : (2*D-W)^3 ≤ D^3 := by gcongr; linarith
  have h₂ : 0 ≤ 2*D^3-(2*D-W)^3 := by linarith [show 0 ≤ D^3 by positivity]
  have h₃ : 0 ≤ 8*D^3-(2*D-W)^3 := by linarith [show 0 ≤ D^3 by positivity]
  have hv : volume d w = 4*d^3-(2*d-w)^3 := by
    unfold volume
    split
    · rw [show d=w by linarith]
      ring
    rfl
  have hu : volume D W = 4*D^3-(2*D-W)^3 := by
    unfold volume
    split
    · rw [show D=W by linarith]
      ring
    rfl
  have hm : share D W d w = 4*D^2*d-(2*D-W)^2*(2*d-w) := by
    unfold share slope rise
    split
    · rw [show D=W by linarith]
      ring
    ring
  rw [←sub_nonneg]
  have he : (share D W d w)^3 - (volume D W)^2 * volume d w =
      (D*(2*d-w)-d*(2*D-W))^2*
        (8*D*(2*D^3-(2*D-W)^3)*(2*d-w) + 4*(2*D-W)*(8*D^3-(2*D-W)^3)*d) := by
    rw [hv,hu,hm]
    ring
  rw [he]
  positivity

end Roof

end
end Koala7054

end RectRoofSlope7054

section RectRoofBridge7054

set_option maxHeartbeats 980000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


lemma bridge (ha : 0 ≤ W) (hb : W ≤ 2*D) (hc : 0 ≤ w) (hd : w ≤ 2*d)
    (h1 : volume D W ^ 2 * volume 1 1 ≤ share D W 1 1 ^ 3)
    (h2 : volume 1 1 ^ 2 * volume d w ≤ share 1 1 d w ^ 3)
    (h3 : share D W 1 1 * share 1 1 d w ≤ 3 * share D W d w) :
    (volume D W)^2 * volume d w ≤ (share D W d w)^3 := by
  have h4 := mul_le_mul h1 h2 (mul_nonneg (sq_nonneg _) (volume_nn hc hd))
    (pow_nonneg (share_nn ha hb (by norm_num) (by norm_num)) _)
  have h5 := pow_le_pow_left₀ (mul_nonneg (share_nn ha hb (by norm_num) (by norm_num))
    (share_nn (by norm_num) (by norm_num) (by linarith : 0 ≤ d) hc)) h3 3
  rw [mul_pow, mul_pow] at h5
  rw [show volume 1 1 = 3 by norm_num [volume]] at h4
  linarith only [h4,h5]

lemma share_large (hW : 0 ≤ W) (h : W ≤ 2*D) (hw : 0 ≤ w) (h' : w ≤ 2*d) :
    (volume D W)^2 * volume d w ≤ (share D W d w)^3 := by
  rcases le_total W D with hi|hi <;> rcases le_total w d with ho|ho
  · exact inner hW hi hw ho
  · apply bridge hW h hw h' (inner hW hi (by norm_num) le_rfl) (outer (by norm_num) le_rfl h' ho)
    have h₁ : 0 ≤ W*(D-W)*(w-d) := by
      exact mul_nonneg (mul_nonneg hW (by linarith)) (by linarith)
    simp only [share,slope,rise,ite_eq_left hi,ite_eq_left (le_refl (1:ℚ))]
    linarith only [h₁]
  · apply bridge hW h hw h' (outer h hi (by norm_num) le_rfl) (inner (by norm_num) le_rfl hw ho)
    have h₁ : 0 ≤ W*(W-D)*(d-w) := by
      exact mul_nonneg (mul_nonneg hW (by linarith)) (by linarith)
    simp only [share,slope,rise,ite_eq_left (le_refl (1:ℚ))]
    split
    · rw [show D=W by linarith]
      linarith
    · linarith only [h₁, show 0 ≤ (W-D)*(3*D-W)*(d-w) by
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)]
  · exact outer h hi h' ho

end Roof

end
end Koala7054

end RectRoofBridge7054

section RectRoofCap7054

set_option maxHeartbeats 980000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


def ceiling (D W : ℕ) : Cap4 := (2*D,2*min D W,W,2*W)
variable {d₀ w₀ : ℕ}

lemma ceiling_ch (h : w₀ ≤ 2*d₀) : Chamber4 (ceiling d₀ w₀) := by
  simp only [ceiling,Chamber4]
  omega

lemma ceiling_le (hp : Chamber4 P) (hd : P.1 ≤ d₀) (hw : P.2.2.2 ≤ w₀) :
    leCap4 (scaleCap4 2 P) (ceiling d₀ w₀) := by
  simp only [Chamber4] at hp
  simp only [leCap4,scaleCap4,ceiling]
  omega

lemma ceiling_price (d₀ w₀ : ℕ) :
    (J4 (ceiling d₀ w₀) : ℚ) = 2 * volume d₀ w₀ := by
  unfold ceiling J4 J4Z volume
  rcases le_or_gt w₀ d₀ with h|h
  · rw [min_eq_right h,ite_eq_left (Nat.cast_le.mpr h)]
    push_cast
    ring
  · rw [min_eq_left h.le,ite_eq_right (not_le.mpr (Nat.cast_lt.mpr h))]
    push_cast
    ring

lemma J_scale (P : Cap4) (m : ℕ) : (J4 (scaleCap4 m P):ℚ) = m^3*(J4 P:ℚ) := by
  unfold scaleCap4 J4 J4Z
  push_cast
  ring

lemma J_bound (hp : Chamber4 P) (h : w₀ ≤ 2*d₀)
    (hd : P.1 ≤ d₀) (hw : P.2.2.2 ≤ w₀) :
    4*(J4 P:ℚ) ≤ volume d₀ w₀ := by
  have hx := J4_mono (chamber4_scale hp 2) (ceiling_ch h) (ceiling_le hp hd hw)
  have hy := (Int.cast_le.mpr hx : (J4 (scaleCap4 2 P):ℚ) ≤ _)
  rw [ceiling_price,J_scale] at hy
  norm_num at hy
  linarith

lemma J_price (hp : Chamber4 P) (h₁ : 0 ≤ W) (h₂ : W ≤ 2*D) :
    volume D W ^ 2 * (4*(J4 P:ℚ)) ≤ share D W P.1 P.2.2.2 ^ 3 := by
  have h : P.2.2.2 ≤ 2*P.1 := by unfold Chamber4 at hp;omega
  exact (mul_le_mul_of_nonneg_left (J_bound hp h le_rfl le_rfl)
    (sq_nonneg _)).trans (share_large h₁ h₂ (Nat.cast_nonneg _) (by exact_mod_cast h))

lemma square_P (P : Cap4) :
    (M4 P P ray3:ℚ) = (P.2.1:ℚ)*(2*(P.1:ℚ)-P.2.1) := by
  unfold M4 M4Z cap4Z ray3
  push_cast
  ring

end Roof

end
end Koala7054

end RectRoofCap7054

section RectRoofStep7054

set_option maxHeartbeats 980000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


variable {G B z u t : ℚ}

def step (G B : ℚ) (s : ℕ) (a : ℚ) : Prop :=
  G*(1-a)^2 ≤ (1+a+a^2)*((s:ℚ)+1)^3*B

lemma advance {s : ℕ} (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hstep : step G B s a) (ha : 0 ≤ a) (hb : a ≤ b)
    (hx : 0 ≤ x) (ht : b+x ≤ 1) (hu : 0 ≤ u) (hz : ((s:ℚ)+1)*u ≤ x) :
    B*b^3 + G*u^3 ≤ B*(b+x)^3 := by
  have h₁ : 0 ≤ b := ha.trans hb
  have h₂ : a*(b+x) ≤ b := (mul_le_of_le_one_right ha ht).trans hb
  have h₃ : x ≤ (1-a)*(b+x) := by linarith
  have h₄ := pow_le_pow_left₀ hx h₃ 2
  have h₅ := pow_le_pow_left₀ (mul_nonneg ha (add_nonneg h₁ hx)) h₂ 2
  let v := (s:ℚ)+1
  have hv : 0 < v := by unfold v;positivity
  have h₆ : G*(v*u)^3 ≤ v^3 * B * ((b+x)^3-b^3) := by
    calc
      _ ≤ G*x^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 3) hG
      _ = G*x^2*x := by ring
      _ ≤ G*((1-a)*(b+x))^2*x := by gcongr
      _ = (G*(1-a)^2)*(b+x)^2*x := by ring
      _ ≤ ((1+a+a^2)*v^3*B)*(b+x)^2*x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep (sq_nonneg _)) hx
      _ = v^3*B*x*((b+x)^2+a*(b+x)*(b+x)+(a*(b+x))^2) := by ring
      _ ≤ v^3*B*x*((b+x)^2+b*(b+x)+b^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ (by positivity))) h₅
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (pow_pos hv 3)
  rw [mul_pow] at h₆
  linarith only [h₆]

end Roof

end
end Koala7054

end RectRoofStep7054

section RectRoofChain7054

set_option maxHeartbeats 980000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


variable {G B : ℚ} {R : ℕ → ℚ → Prop} {r s : ℕ}

/-- A finite set of alternatives, in descending order of the multiplicity cutoff. -/
inductive Chain (G B : ℚ) (R : ℕ → ℚ → Prop) : ℕ → ℚ → Prop
  | done {r : ℕ} {a : ℚ} (h : 1 ≤ a) : Chain G B R r a
  | move {r s : ℕ} {a b : ℚ} (hs : s ≤ r) (hb : 0 ≤ b) (ht : step G B s a)
      (hr : R s (B*b^3)) (hn : Chain G B R s b) : Chain G B R r a

structure Ladder (G B : ℚ) (R : ℕ → ℚ → Prop) : Prop where
  nonneg : 0 ≤ B
  launch : ∀ r : ℕ, 16000 ≤ r → Chain G B R r 0

variable {ι : Type} {S : Finset ι} {z : ι → ℚ} {m : ι → ℕ}

def above (S : Finset ι) (m : ι → ℕ) (r : ℕ) := S.filter fun p => r < m p

lemma more (h : s ≤ r) : above S m r ⊆ above S m s :=
  fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,h.trans_lt (mem_filter.mp hp).2⟩

def mass (z : ι → ℚ) (m : ι → ℕ) (S : Finset ι) := ∑ p ∈ S, (m p:ℚ) * z p
def bill (G : ℚ) (z : ι → ℚ) (S : Finset ι) := ∑ p ∈ S, G * (z p)^3

lemma billing (hG : 0 ≤ G) (hz : ∀ p ∈ S, 0 ≤ z p) :
    bill G z S ≤ G * (∑ p ∈ S, z p)^3 := by
  unfold bill
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hG
  have ht : 0 ≤ ∑ p ∈ S, z p := sum_nonneg hz
  calc
    _ ≤ ∑ p ∈ S, (∑ t ∈ S, z t)^2 * z p := by
      refine sum_le_sum fun p hp => ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hz p hp) (single_le_sum hz hp) 2) (hz p hp)
    _ = _ := by rw [←mul_sum,pow_succ _ 2]

lemma level_up (hz : ∀ p ∈ S, 0 ≤ z p) (ht : mass z m S ≤ 1)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (h : step G B s a) (ha : 0 ≤ a) (hs : s ≤ r)
    (hl : a ≤ mass z m (above S m r))
    (hh : bill G z (above S m r) ≤ B * mass z m (above S m r)^3) :
    bill G z (above S m s) ≤ B * mass z m (above S m s)^3 := by
  let T := above S m s \ above S m r
  have hT : T ⊆ above S m s := sdiff_subset
  have hu : above S m s ⊆ S := filter_subset _ _
  have hp : ∀ p ∈ T, 0 ≤ z p := fun p h₀ => hz p (hu (hT h₀))
  have hm : mass z m (above S m s) = mass z m (above S m r) + mass z m T := by
    unfold mass
    rw [add_comm,sum_sdiff (more hs)]
  have hb : bill G z (above S m s) = bill G z (above S m r) + bill G z T := by
    unfold bill
    rw [add_comm,sum_sdiff (more hs)]
  have hw : mass z m (above S m s) ≤ 1 := le_trans (sum_le_sum_of_subset_of_nonneg hu
    (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (hz p hp))) ht
  rw [hm] at hw ⊢
  rw [hb]
  refine (add_le_add hh (billing hG hp)).trans (advance hG hB h ha hl
    (sum_nonneg (fun p h₀ => mul_nonneg (Nat.cast_nonneg _) (hp p h₀))) hw (sum_nonneg hp) ?_)
  rw [mul_sum]
  exact sum_le_sum fun p h₀ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show s+1 ≤ m p from (mem_filter.mp (hT h₀)).2)) (hp _ h₀)

end Roof

end
end Koala7054

end RectRoofChain7054

section RectRoofChoice7054

set_option maxHeartbeats 910000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


variable {G B : ℚ} {R : ℕ → ℚ → Prop} {r s : ℕ}
variable {ι : Type} {S : Finset ι} {z : ι → ℚ} {m : ι → ℕ}

lemma Chain.find (h : Chain G B R r a)
    (hz : ∀ p ∈ S, 0 ≤ z p) (ht : mass z m S ≤ 1)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hl : a = 0 ∨ a < mass z m (above S m r))
    (hh : bill G z (above S m r) ≤ B * mass z m (above S m r)^3) :
    ∃ s c, R s c ∧ bill G z (above S m s) ≤ c := by
  have bounds (i : ℕ) : 0 ≤ mass z m (above S m i) ∧ mass z m (above S m i) ≤ 1 := by
    have hu : above S m i ⊆ S := filter_subset _ _
    exact ⟨sum_nonneg (fun p hp => mul_nonneg (Nat.cast_nonneg _) (hz p (hu hp))),
      (sum_le_sum_of_subset_of_nonneg hu
        (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (hz p hp))).trans ht⟩
  induction h with
  | @done i a h =>
    rcases hl with h'|h'
    · linarith
    · exact ((bounds i).2.not_gt (h.trans_lt h')).elim
  | @move r s a b hs hb hstep hplan htail ih =>
    have hx := level_up hz ht hG hB hstep ha hs (hl.elim
      (fun he => he.symm ▸ (bounds r).1) le_of_lt) hh
    by_cases hp : bill G z (above S m s) ≤ B*b^3
    · exact ⟨s,_,hplan,hp⟩
    apply ih hb (.inr _) hx
    exact lt_of_not_ge fun hn => hp (hx.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (bounds s).1 hn 3) hB))

lemma Ladder.find (h : Ladder G B R) (hz : ∀ p ∈ S, 0 ≤ z p)
    (ht : mass z m S ≤ 1) (hG : 0 ≤ G) :
    ∃ s c, R s c ∧ bill G z (above S m s) ≤ c := by
  let r := 16000 + ∑ p ∈ S, m p
  have he : above S m r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hh := mem_filter.mp hp
    exact hh.2.not_ge ((single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) hh.1).trans
      (Nat.le_add_left _ _))
  apply (h.launch r (Nat.le_add_right _ _)).find hz ht hG h.nonneg le_rfl (.inl rfl)
  simp [he,mass,bill]

lemma Ladder.mono {H : ℚ} (h : Ladder G B R) (hH : H ≤ G) : Ladder H B R := by
  refine ⟨h.nonneg,fun r hr => ?_⟩
  suffices ∀ i a, Chain G B R i a → Chain H B R i a from this r 0 (h.launch r hr)
  intro i a hi
  induction hi with
  | done ht => exact .done ht
  | move hs hb ht hp _ ih =>
    exact .move hs hb ((mul_le_mul_of_nonneg_right hH (sq_nonneg _)).trans ht) hp ih

end Roof

end
end Koala7054

end RectRoofChoice7054

section RectRoofMeasure7054

set_option maxHeartbeats 980000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


open Koala7000.StaticSurface
open Koala7000.StaticDiff
open Koala7024.Contact (Factors)
open Koala7000.Cascade26A (exactClass4_one exactClass4_pow exactClass4_le_of_dvd
  leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {S p : Poly4} {A : Factors S} {r : ℕ} {T : ℚ}

structure Linear (f : Cap4 → ℚ) : Prop where
  zero : f zeroCap4 = 0
  add : ∀ x y, f (addCap4 x y) = f x + f y
  scale : ∀ m x, f (scaleCap4 m x) = m * f x

lemma Linear.total {f : Cap4 → ℚ} (h : Linear f)
    (s : Finset Poly4) (m : Poly4 → ℕ) (hs : ∀ p ∈ s, p ≠ 0) :
    (∑ p ∈ s, (m p:ℚ) * f (exactCap4 p)) = f (exactCap4 (∏ p ∈ s, p^m p)) := by
  induction s using Finset.induction_on with
  | empty =>
    have hh : exactCap4 1 = zeroCap4 := congrArg Prod.fst exactClass4_one
    simp [hh,h.zero]
  | insert p s hp ih =>
    have h0 := hs p (mem_insert_self _ _)
    have ht : ∀ p ∈ s, p ≠ 0 := fun q hq => hs _ (mem_insert_of_mem hq)
    have hq : exactCap4 (p^m p) = scaleCap4 (m p) (exactCap4 p) :=
      congrArg Prod.fst (exactClass4_pow h0 _)
    rw [sum_insert hp,prod_insert hp,ih ht,exactCap4_mul (pow_ne_zero _ h0)
      (prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (ht q hq)),h.add,hq,h.scale]

def power (P : Cap4) := volume P.1 P.2.2.2
def stake (P Q : Cap4) := share P.1 P.2.2.2 Q.1 Q.2.2.2 / power P
def G (P : Cap4) (T : ℚ) := (2710000+3*T)*power P/4
def extra (P Q : Cap4) (T : ℚ) :=
  600000*(P.1:ℚ)*Q.1+2*T*(M4 P Q ray3:ℚ)

lemma stake_linear (P : Cap4) : Linear (stake P) := by
  constructor
  · simp [stake,share,zeroCap4]
  · intro x y
    simp only [stake,share,addCap4]
    push_cast
    ring
  · intro m x
    simp only [stake,share,scaleCap4]
    push_cast
    ring

lemma extra_linear (P : Cap4) (T : ℚ) : Linear (fun Q => extra Q P T) := by
  constructor
  · simp [extra,M4,M4Z,cap4Z,zeroCap4]
  · intro x y
    simp only [extra,M4_add_left]
    unfold addCap4
    push_cast
    ring
  · intro m x
    simp only [extra,M4_scale_left]
    unfold scaleCap4
    push_cast
    ring

lemma exact_le (hn : S ≠ 0) (hc : HasCap4 S (P,0)) (h : p ∣ S) :
    leCap4 (exactCap4 p) P :=
  (leClass4_trans (exactClass4_le_of_dvd hn h) (leClass4_exactClass4_of_hasCap4 hc)).1

end Roof

end
end Koala7054

end RectRoofMeasure7054

section RectRoofFund7054

set_option maxHeartbeats 980000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


open Koala7000.StaticSurface
open Koala7000.StaticDiff
open Koala7024.Contact (Factors)
open Koala7000.Cascade26A (exactClass4_one exactClass4_pow exactClass4_le_of_dvd
  leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {S p : Poly4} {A : Factors S} {r : ℕ} {T : ℚ}

lemma twice (h : Chamber4 L) : (L.2.2.2 : ℚ) ≤ 2*(L.1:ℚ) := by
  have h' : L.2.2.2 ≤ 2*L.1 := by unfold Chamber4 at h;omega
  exact_mod_cast h'

lemma power_pos (h : Chamber4 L) (hl : 0 < L.2.2.2) : 0 < power L :=
  volume_pos (by exact_mod_cast hl) (twice h)

lemma G_pos (h : Chamber4 L) (hl : 0 < L.2.2.2) (ht : 0 ≤ T) : 0 ≤ G L T := by
  have := power_pos h hl
  unfold G
  positivity

lemma stake_pos (h : Chamber4 L) (P : Cap4) : 0 ≤ stake L P :=
  div_nonneg (share_nn (by positivity) (twice h) (by positivity) (by positivity))
    (volume_nn (by positivity) (twice h))

lemma stake_total (h : Chamber4 L) (hl : 0 < L.2.2.2)
    (hn : S ≠ 0) (hc : HasCap4 S (L,0)) (A : Factors S) :
    mass (fun p => stake L (exactCap4 p)) A.m A.s ≤ 1 := by
  unfold mass
  rw [(stake_linear L).total A.s A.m (fun p hp => (A.irr p hp).ne_zero)]
  have hq := exact_le hn hc A.repr.dvd
  refine (div_le_iff₀ (power_pos h hl)).mpr ?_
  rw [one_mul,power,eq_share]
  exact share_mono (Nat.cast_nonneg _) (twice h) (Nat.cast_le.mpr hq.1)
    (Nat.cast_le.mpr hq.2.2.2)

lemma stake_bound (h : Chamber4 L) (hl : 0 < L.2.2.2) (ht : 0 ≤ T)
    (hp : Chamber4 P) :
    (2710000+3*T)*(J4 P:ℚ) ≤ G L T * (stake L P)^3 := by
  have hx := power_pos h hl
  have hh : power L ^ 2 * (4*(J4 P:ℚ)) ≤ share L.1 L.2.2.2 P.1 P.2.2.2 ^ 3 :=
    J_price hp (Nat.cast_nonneg _) (twice h)
  unfold G stake
  rw [div_pow,←mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hx 3)).mpr
  have h₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2710000+3*T)*power L)
  linarith only [h₁]

lemma extra_nn (h : Chamber4 L) (ht : 0 ≤ T) (hp : Chamber4 P) : 0 ≤ extra P L T := by
  have hz := M4_nonneg hp h chamber4_ray3
  unfold extra
  positivity

lemma extra_le {Q : Cap4} (h : Chamber4 L) (ht : 0 ≤ T)
    (hp : Chamber4 P) (hq : Chamber4 Q) (h₀ : leCap4 P Q) :
    extra P L T ≤ extra Q L T ∧ extra L P T ≤ extra L Q T := by
  have h₁ := (Nat.cast_le.mpr h₀.1 : (P.1:ℚ) ≤ Q.1)
  have h₂ := (Int.cast_le.mpr (M4_mono hp hq h h chamber4_ray3 chamber4_ray3
    h₀ (leCap4_refl _) (leCap4_refl _)) : (M4 P L ray3:ℚ) ≤ M4 Q L ray3)
  have h₃ : (M4 L P ray3:ℚ) ≤ M4 L Q ray3 := by
    rwa [M4_symm12 L P,M4_symm12 L Q]
  unfold extra
  constructor <;> gcongr

end Roof

end
end Koala7054

end RectRoofFund7054

section RectRoofQuadratic7054

set_option maxHeartbeats 980000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


open Koala7000.StaticSurface
open Koala7000.StaticDiff
open Koala7024.Contact (Factors)
open Koala7000.Cascade26A (exactClass4_one exactClass4_pow exactClass4_le_of_dvd
  leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {S p : Poly4} {A : Factors S} {r : ℕ} {T : ℚ}

lemma extra_scale (P : Cap4) (m : ℕ) :
    extra P (scaleCap4 m P) T = m * extra P P T := by
  unfold extra
  rw [M4_symm12 P (scaleCap4 m P),M4_scale_left]
  unfold scaleCap4
  push_cast
  ring

lemma factor_scale (hn : S ≠ 0) (hc : HasCap4 S (L,0)) (hp : p ∈ A.s) :
    leCap4 (scaleCap4 (A.m p) (exactCap4 p)) L := by
  have h₁ := exact_le hn hc
    ((Finset.dvd_prod_of_mem (fun x => x ^ A.m x) hp).trans A.repr.dvd)
  rwa [show exactCap4 (p ^ A.m p) = scaleCap4 (A.m p) (exactCap4 p) from
    congrArg Prod.fst (exactClass4_pow (A.irr _ hp).ne_zero _)] at h₁

lemma total_extra (h : Chamber4 L) (ht : 0 ≤ T)
    (hn : S ≠ 0) (hc : HasCap4 S (L,0)) (A : Factors S) (r : ℕ) :
    (∑ p ∈ above A.s A.m r, extra (exactCap4 p) (exactCap4 p) T) ≤
    extra L L T / (r+1:ℚ)^2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ above A.s A.m r, (A.m p:ℚ)*extra (exactCap4 p) L T := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h₀,h₁⟩ := mem_filter.mp hp
      have h₂ := chamber4_exactCap4 p
      have he := (extra_le h₂ ht (chamber4_scale h₂ (A.m p)) h (factor_scale hn hc h₀)).2
      rw [extra_scale] at he
      calc
        _ ≤ extra (exactCap4 p) (exactCap4 p) T * (A.m p:ℚ)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast (show r+1 ≤ A.m p from h₁)) 2) (extra_nn h₂ ht h₂)
        _ = (A.m p:ℚ)*((A.m p:ℚ)*extra (exactCap4 p) (exactCap4 p) T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ ∑ p ∈ A.s, (A.m p:ℚ)*extra (exactCap4 p) L T :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
        mul_nonneg (by positivity) (extra_nn h ht (chamber4_exactCap4 _))
    _ ≤ _ := by
      have hh := (extra_linear L T).total A.s A.m (fun p hp => (A.irr _ hp).ne_zero)
      rw [hh]
      exact (extra_le h ht (chamber4_exactCap4 _) h (exact_le hn hc A.repr.dvd)).1

end Roof

end
end Koala7054

end RectRoofQuadratic7054
