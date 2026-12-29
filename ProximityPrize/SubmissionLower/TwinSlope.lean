import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TwinSlope
set_option maxHeartbeats 1700000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open Aster71.Bevel
open scoped Classical Pointwise

variable {k : Type} [Field k] {A U Y₀ d n : ℕ}
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}

def cropCount (A U Y₀ : ℕ) := Bevel.valueCount A U U U (A+U-Y₀)
def cropDegree (A U Y₀ : ℕ) := Bevel.valueDegree A U U U (A+U-Y₀)
def cropCost (A U Y₀ m : ℕ) :=
  Biv.costFast A U m - Bevel.fastLine A U (min Y₀ ((3*A+U-3*m)/5)) m

/-- The boundary columns may have zero height. The inequality survives truncation. -/
theorem crop_volume (ha : 2*U≤A) (hy : 2*Y₀≤U) (d n : ℕ) :
    n*cropCount A U Y₀ ≤ Bevel.volume A U U U (A+U-Y₀) d n + d*cropDegree A U Y₀ := by
  have h : Bevel.Flat.easy A U (A+U-(A+U-Y₀)) 0 := by
    unfold Bevel.Flat.easy
    omega
  have hf := (Bevel.Flat.plain_of h).toFit
  have hm : Bevel.Model A U U U := .plain (by omega) (by omega) le_rfl
  rw [cropCount,cropDegree,valueCount_eq hf hm,valueDegree_eq hf hm,
    Bevel.count,Bevel.degree,Bevel.volume,mul_sum,←sum_add_distrib]
  have he : n*(tiles A U U U (A+U-Y₀)).card =
      ∑ _x ∈ tiles A U U U (A+U-Y₀),n := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [he]
  exact sum_le_sum fun _ _ => by omega

/-- Enlarge the local slope bound only when the closed line formula requires it. -/
theorem crop_fee (ha : 2*U≤A) (hy : 2*Y₀≤U) (α β : k) (m d n : ℕ) :
    finrank k ((stock k A U U U (A+U-Y₀) d n).map (channel α β m)) ≤ cropCost A U Y₀ m := by
  let y := min Y₀ ((3*A+U-3*m)/5)
  have hcut : A+U-Y₀ ≤ A+U-y := Nat.sub_le_sub_left (min_le_left ..) _
  by_cases hh : 3*m≤3*A+U
  · have he : Bevel.Flat.easy A U y m := by
      unfold Bevel.Flat.easy y
      omega
    have hle : stock k A U U U (A+U-Y₀) d n ≤ frame k A U U U (A+U-y) := by
      intro P hp
      obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := joint_box.mp (stock_le hp)
      exact joint_box.mpr ⟨h₀,h₁,h₂,h₃,h₄.trans hcut⟩
    have hc := (Bevel.Flat.plain_of he).exact
    rw [full_bulk (by omega) le_rfl,Biv.cost_fast (by omega)] at hc
    have hx : cropCost A U Y₀ m = Bevel.bill A U U U (A+U-y) m := by
      change Biv.costFast A U m - fastLine A U y m = _
      rw [hc,Nat.add_sub_cancel]
    rw [hx]
    exact (Submodule.finrank_mono (show _ ≤ Bevel.area α β A U U U (A+U-y) m
      from Submodule.map_mono hle)).trans (area_bound ..)
  have he : y=0 := by unfold y;omega
  have hx : cropCost A U Y₀ m = cost A U U m := by
    change Biv.costFast A U m - fastLine A U y m = _
    rw [Biv.cost_fast (by omega),he,fastLine_eq]
    simp [baseLine]
  rw [hx]
  exact (Submodule.finrank_mono (show _ ≤ rangeAt α β A U U m
    from Submodule.map_mono (stock_full.trans phys_le))).trans (upper_dim ..)

theorem split_crop (ha : 2*U≤A) (hy : 2*Y₀≤U)
    (hs : (∑ i,cropCost A U Y₀ (r₀ i)) + d*cropDegree A U Y₀ < n*cropCount A U Y₀) :
    ∃ F ∈ physical k A U U d n,F ≠ 0 ∧ ∀ i,lineX (pin i)^(r₀ i) ∣ tube (pin i) (msg i) F := by
  by_contra! hx
  have ht := simultaneous (P:=fun i => Image (pin i) (r₀ i))
    (V:=stock k A U U U (A+U-Y₀) d n)
    (W:=(⊥ : Submodule k (Form k))) (fun i => channel (pin i) (msg i) (r₀ i))
    (by
      intro F hF he
      rw [Submodule.mem_bot]
      by_contra hn
      obtain ⟨i,hi⟩ := hx F (stock_full hF) hn
      exact hi (channel_ker.mp (LinearMap.mem_ker.mpr (he i))))
  rw [stock_dim,finrank_bot,add_zero] at ht
  have hm := ht.trans (sum_le_sum (fun i _ => crop_fee ha hy (pin i) (msg i) (r₀ i) d n))
  exact hs.not_ge ((crop_volume ha hy d n).trans (Nat.add_le_add_right hm _))

end Aster71.Contact
end
end TwinSlope

