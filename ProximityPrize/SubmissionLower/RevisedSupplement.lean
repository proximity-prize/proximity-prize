import ProximityPrize.SubmissionLower.QuinticWind4830
import ProximityPrize.SubmissionLower.QuinticWind6600
import ProximityPrize.SubmissionLower.RevisedPayment
import ProximityPrize.SubmissionLower.QuinticWind5650
import ProximityPrize.SubmissionLower.QuinticWind6220
import ProximityPrize.SubmissionLower.QuinticWind6820
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Auction Settlement
open scoped Classical
variable {G C : ℕ} {N : Net Ω (Fin 5)} {rows : Layers (value 11912438)}
variable {pool : Finset (Ideal R)} {row : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {i j : Bin} {l : List Bin} {fees : ℕ → ℕ → Prop} {rng : Range}

def fits (c : Range) (i j : Bin) :=
  0 < c.n ∧ 0 < c.q ∧ 215000 < c.top ∧ c.top-215000 ≤ c.first ∧
  i.stop ≤ c.top ∧ c.q ≤ i.lo ∧ c.first ≤ i.gap ∧ j.gap ≤ c.gap
instance (c : Range) (i j : Bin) : Decidable (fits c i j) := by unfold fits;infer_instance

def cuts (i j : Bin) : Prop :=
  (group 0 i=1 → fits r5650 i j) ∧ (group 0 i=2 → fits r6220 i j) ∧ (group 0 i=3 → fits r6820 i j) ∧
  (group 0 i=4 → fits r4830 i j) ∧ (group 0 i=5 → fits r6600 i j)
instance (i j : Bin) : Decidable (cuts i j) := by unfold cuts; infer_instance
def allCuts := (lane 0).all fun i => (lane 0).all fun j =>
  if i.lo=j.lo ∨ i.hi=j.lo then decide (cuts i j) else true
theorem cutsChecked : allCuts = true := by decide +kernel

theorem valid_of_fit (hf : fits rng i j)
    (loc : Located N C rows fees l i j) :
    Valid rng (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)) := by
  obtain ⟨hn,hq,hl,he,ht,hlo,hg,hj⟩ := hf
  exact ⟨hn,hq,hl,he,(clock_range loc.valid).2.1,
    Dual.val_le.mpr (Nat.sub_le_sub_right ht _),(rat_le (by decide : 0 < 200)).mpr hlo,
    Dual.val_le.mpr hg,Dual.val_le.mpr (loc.gap.trans hj),Dual.val_le.mpr (Nat.add_le_add_right hj _)⟩

theorem trim0 (reg : Register N C (15959/1000) i pool b row)
    (sv : WindowSurvey N G C (15959/1000) rows)
    (loc : Located N C rows fees (lane 0) i j)
    (src : FourSources Interval.bill0 N C rows i pool row)
    (t : TagShadow N C (value (j.gap+215100)) (304/100)) (a : Lot) :
    a.Trim (group 0 i) pool row := by
  intro ha hq
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (show (lane 0).all _ = true from cutsChecked) i loc.row) j loc.chosen
  have he : i.lo=j.lo ∨ i.hi=j.lo := loc.adjacent.imp (fun e => congrArg Bin.lo e) id
  have hs : cuts i j := by simpa only [ite_eq_left he,decide_eq_true_eq] using hc
  have base : Source N C rows pool (fun P => (row P).g) (fun P => (row P).t) (fun P => (row P).N)
      (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)) Interval.mg0 :=
    ⟨src.g,loc.lower,t,Interval.bill0.gv⟩
  have times (r : Range) (h : fits r i j) :
      Mass pool (fun P => (row P).g) (fun P => (row P).t) (value 215000) (value r.top) :=
    ⟨src.g.nonneg,reg.time,fun P hp => (reg.stop P hp).trans (Dual.val_le.mpr h.2.2.2.2.1)⟩
  unfold Lot.pay
  simp only [ha,coord]
  have possible : group 0 i=1 ∨ group 0 i=2 ∨ group 0 i=3 ∨ group 0 i=4 ∨ group 0 i=5 := by
    have hz : group 0 i=0 ∨ group 0 i=1 ∨ group 0 i=2 ∨ group 0 i=3 ∨ group 0 i=4 ∨ group 0 i=5 := by
      unfold group
      split_ifs <;> decide
    exact hz.resolve_left (fun h => by rw [h] at hq; exact Nat.lt_irrefl _ hq)
  rcases possible with h|h|h|h|h
  · have hf := hs.1 h
    have hv := valid_of_fit hf loc
    rw [h] at hq ⊢
    have horizons : a.stop = 5000000 ∨ a.stop = 5400000 := by
      simp only [quota] at hq
      split_ifs at hq <;> omega
    rcases horizons with h₀|h₀
    · rw [h₀]
      exact ready5650.moment sv hv base (times _ hf) pulse5650_5000000
    · rw [h₀]
      exact ready5650.moment sv hv base (times _ hf) pulse5650_5400000
  · have hf := hs.2.1 h
    have hv := valid_of_fit hf loc
    rw [h] at hq ⊢
    have horizons : a.stop = 5600000 := by
      simp only [quota] at hq
      split_ifs at hq <;> omega
    have h₀ := horizons
    · rw [h₀]
      exact ready6220.moment sv hv base (times _ hf) pulse6220_5600000
  · have hf := hs.2.2.1 h
    have hv := valid_of_fit hf loc
    rw [h] at hq ⊢
    have horizons : a.stop = 5400000 := by
      simp only [quota] at hq
      split_ifs at hq <;> omega
    have h₀ := horizons
    · rw [h₀]
      exact ready6820.moment sv hv base (times _ hf) pulse6820_5400000
  · have hf := hs.2.2.2.1 h
    have hv := valid_of_fit hf loc
    rw [h] at hq ⊢
    have horizons : a.stop = 5200000 := by
      simp only [quota] at hq
      split_ifs at hq <;> omega
    have h₀ := horizons
    · rw [h₀]
      exact ready4830.moment sv hv base (times _ hf) pulse4830_5200000
  · have hf := hs.2.2.2.2 h
    have hv := valid_of_fit hf loc
    rw [h] at hq ⊢
    have horizons : a.stop = 5200000 := by
      simp only [quota] at hq
      split_ifs at hq <;> omega
    have h₀ := horizons
    · rw [h₀]
      exact ready6600.moment sv hv base (times _ hf) pulse6600_5200000
end Iris71.Certificate.Corridor.ExtraJet
end
end
