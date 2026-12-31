import ProximityPrize.SubmissionLower.RevisedMoves
import ProximityPrize.SubmissionLower.QuinticBase
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.DivisorBox
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (degreeOf aeval)
open scoped Classical

structure ConditionalFee (F : R) (pay loss : ℚ) : Prop where
  nonneg : 0 ≤ pay
  tiny : 617000000000000 ≤ loss
  fourth : (fourBill 4 : ℚ) ≤ pay*(2055/1000)+loss
  fifth : Heavy F 4 1 0 5 → (fourBill 5 : ℚ) ≤ pay*(2373/1000)+loss
  sixth : 4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F → 6 ≤ wt (seedF slots 1) F → (fourBill 6 : ℚ) ≤ pay*(2435/1000)+loss
  seventh : 4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F → 7 ≤ wt (seedF slots 1) F → (fourBill 7 : ℚ) ≤ pay*(2499/1000)+loss

theorem ConditionalFee.bound {g J : Decoders} {w : K} {Γ Δ : Finset K} {r : I → K}
    {B V : Polynomial K} {a : ℕ} {F : R} {pay loss : ℚ} (h : ConditionalFee F pay loss)
    (u : Quartz72.Input r g Γ B V J a w) (hs : Δ ⊆ Γ) (hn : F ≠ 0)
    (hm : ∀ D : R, D ∣ F → Fixed D → IsUnit D)
    (ht : Slim F) (hz : ∀ z ∈ Δ, aeval (point g w z) F = 0) :
    (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
  have small : Δ.card ≤ 617000000000000 → (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
    intro h₁
    have h₂ : (Δ.card:ℚ) ≤ 617000000000000 := by exact_mod_cast h₁
    exact h₂.trans (h.tiny.trans (le_add_of_nonneg_left (mul_nonneg h.nonneg (movingFee_nonneg F))))
  by_cases hy₀ : wt (idxF slots) F ≤ 1
  case neg =>
    rcases ht.second (lt_of_not_ge hy₀) with hxy|⟨hx,ha,hb⟩
    · exact small (second_order_bound u hs (lt_of_not_ge hy₀) hxy hz)
    · exact small (no_second_quad u hs hn hx ht.y (ha.trans (by decide)) hb hm hz)
  obtain ⟨q,hq,hx,hy,ha,hb,hc⟩ := extract_narrow hn ht hy₀ hz
  have hu := ha.trans ht.a
  have hv := hb.trans ht.b
  by_cases h₀ : wt (idxF slots) F = 0
  · have hE : Quartz72.seedDegree q ≤ 72500000000 := by unfold Quartz72.seedDegree Soft.Twist.p;omega
    have h₁ := u.value_small hs hq ((Quartz72.degree0_jetDegree q).trans (hx.trans ht.x))
      (Nat.eq_zero_of_le_zero (hy.trans h₀.le)) (hu.trans_lt (by decide)) hE
      (by decide) (by decide) hc
    apply small
    omega
  by_cases h3 : wt (jetF slots) F ≤ 3
  · apply small
    refine (u.general_cubic hs (E := 63921230000) (by decide) hq
      (hu.trans_lt (by decide)) (hx.trans h3) (hy.trans hy₀) ?_ hc).trans (by decide)
    unfold Quartz72.seedDegree Soft.Twist.p
    omega
  obtain ⟨hx',hb',ha',hz'⟩ := (ht.rate (Nat.pos_of_ne_zero h₀)).resolve_left h3
  have hx₁ : (4:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast (show 4 ≤ wt (jetF slots) F by omega)
  have hx₂ : (1:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast (show 1 ≤ wt (idxF slots) F by omega)
  have pk : Ruling.Tuned.Agreement g w Γ (B.natDegree-a) :=
    ⟨r,B,V,J,a,u.toChord,u.hits,by have := u.lower;omega⟩
  have t := Ruling.Tuned.Quill.quartic_rest u pk (by have := u.upper;omega) hs hq (hx.trans hx')
    (fun h => Nat.eq_zero_of_le_zero (hb.trans (hz' (h.trans_le hx)).le))
    (hy.trans hy₀) (ha.trans ha') (hb.trans hb') hc
  have payAt (b : ℕ) (s : ℚ) (hl : 4 ≤ b) (hd : degreeOf 3 q ≤ b)
      (hp : (fourBill b:ℚ) ≤ pay*s+loss) (hf : s ≤ movingFee F) :
      (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
    have ht : Δ.card ≤ fourBill b := t b hl hd
    exact (Nat.cast_le.mpr ht).trans (hp.trans
      (add_le_add (mul_le_mul_of_nonneg_left hf h.nonneg) le_rfl))
  by_cases h₇ : 7 ≤ wt (seedF slots 1) F
  · apply payAt 7 _ (by decide) (by omega) (h.seventh (by omega) (by omega) h₇)
    have hi : (7:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₇
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  by_cases h₆ : 6 ≤ wt (seedF slots 1) F
  · apply payAt 6 _ (by decide) (by omega) (h.sixth (by omega) (by omega) h₆)
    have hi : (6:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₆
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  by_cases h₅ : 5 ≤ wt (seedF slots 1) F
  · apply payAt 5 _ (by decide) (by omega) (h.fifth ⟨by omega,by omega,Nat.zero_le _,h₅⟩)
    have hi : (5:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₅
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  apply payAt 4 _ (by decide) (by omega) h.fourth
  rw [movingFee,staticFee,area_formula]
  linarith only [hx₁,hx₂,Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) F)]
end Iris71.Geo.DivisorBox
end
end
namespace Iris71.Certificate.Corridor.Settlement
namespace Frame
def trimFor (d : Frame) (tight : Bool) :=
  if tight then max (617/1000) (four 4-2055/1000*d.pay) else d.trim
def billFor (d : Frame) (tight : Bool) :=
  d.j*d.blend 0+d.reserve*d.blend d.stop+d.trimFor tight+d.irregular+(d.fixedCharge+33/1000)
def safeFor (d : Frame) (tight : Bool) (cost : ℕ) : Prop :=
  d.safe 0 ∧ (cost:ℚ)/10000000000000000 + d.billFor tight < 26494/100
instance (d : Frame) (tight : Bool) (cost : ℕ) : Decidable (d.safeFor tight cost) := by
  unfold safeFor;infer_instance
end Frame
def auditFor (tight : Bool) (M E : ℕ) (cost : Bin → ℕ) (l : List Bin) :=
  l.all fun i => l.all fun j =>
    if i.lo = j.lo ∨ i.hi = j.lo then decide ((mkFrame M E i j).safeFor tight (cost i)) else true

theorem auditFor.safe {tight : Bool} {M E : ℕ} {cost : Bin → ℕ} {l : List Bin}
    (ok : auditFor tight M E cost l = true) {i j : Bin} (hi : i ∈ l) (hj : j ∈ l)
    (adjacent : i = j ∨ i.hi = j.lo) :
    (mkFrame M E i j).safeFor tight (cost i) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have he : i.lo = j.lo ∨ i.hi = j.lo := adjacent.imp (fun h => congrArg Bin.lo h) id
  simpa only [ite_eq_left he,decide_eq_true_eq] using h

end Iris71.Certificate.Corridor.Settlement
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox Settlement

theorem fee_conditional {F : R} {tight : Bool} (d : Settlement.Frame) (u : ℚ) (h : 0 ≤ d.pay)
    (hl : d.trimFor tight ≤ u)
    (hb : ¬Heavy F 4 1 0 (if tight then 5 else 6)) :
    ConditionalFee F (d.pay*Settlement.scale) (u*Settlement.scale) := by
  have both : 617/1000 ≤ u ∧ Frame.four 4-2055/1000*d.pay ≤ u := by
    cases tight
    · change d.trim ≤ u at hl
      simp only [Frame.trim,max_le_iff] at hl
      exact ⟨hl.1,hl.2.2⟩
    · exact max_le_iff.mp hl
  obtain ⟨ht,h4⟩ := both
  refine ⟨mul_nonneg h (by norm_num [Settlement.scale]),?_,?_,?_,?_,?_⟩
  · unfold Settlement.scale;linarith only [ht]
  · norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h4 ⊢
    linarith only [h4]
  · intro hF
    cases tight
    · have h5 := (max_le_iff.mp (max_le_iff.mp hl).2).1
      norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h5 ⊢
      linarith only [h5]
    exact (hb hF).elim
  · intro hx hy h6
    exact (hb ⟨hx,hy,Nat.zero_le _,by split <;> omega⟩).elim
  intro hx hy h7
  exact (hb ⟨hx,hy,Nat.zero_le _,by split <;> omega⟩).elim
end Iris71.Certificate.Corridor.Section
