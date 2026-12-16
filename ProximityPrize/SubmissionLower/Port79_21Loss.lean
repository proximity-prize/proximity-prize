import ProximityPrize.SubmissionLower.Port79_21Wide
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Koala6979.Part21
noncomputable section

open Polynomial Finset
open K1 (K I node)
open K1_13 (Geom Row embed extend jet atJet shiftJet OrderAt)
open K1_13_2 (SourceExponent Local topWeight toRow)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators
variable {w : I → K} {Γ : Finset K} {s : K → Polynomial K}

section Loss
private theorem shift_sum (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range n, f (k + 1)) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    have := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ h
    omega
  · intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    exact ⟨j-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl


/-- Numerical consequence of the four-coordinate differentiation comparison. -/
private theorem loss_sum (d : ℕ → ℕ) (hm : Antitone d)
    (step : ∀ i < 358, (i+1) * (d (i+1) - d (i+2)) ≤ (i+4) * (d i - d (i+1))) :
    5 * (∑ i ∈ Finset.Icc 1 358, d i) ≤ 4 * 358 * d 0 + 358 * d 359 := by
  have aux (n : ℕ) (hn : n ≤ 358) :
      n * (d n - d (n+1)) + 4 * d n ≤ 4 * d 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := step n hn
      rw [Nat.add_mul n 4] at h
      have hle : d (n+1) ≤ d n := hm (Nat.le_succ n)
      rw [show n + 2 = n + 1 + 1 by rfl] at h
      specialize ih (by omega)
      change (n+1)*(d (n+1)-d (n+1+1))+4*d (n+1) ≤ 4*d 0
      omega
  have prefix_bound (n : ℕ) (hn : n ≤ 358) :
      5 * (∑ i ∈ Finset.range n, d (i+1)) ≤ 4 * n * d 0 + n * d (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      specialize ih (by omega)
      have h := aux (n+1) hn
      have he := congrArg (fun a : ℕ => (n+1) * a)
        (Nat.sub_add_cancel (hm (Nat.le_succ (n+1))))
      change (n+1) * (d (n+1) - d (n+2) + d (n+2)) = (n+1) * d (n+1) at he
      rw [Nat.mul_add, Nat.succ_mul n (d (n+1))] at he
      rw [Finset.sum_range_succ, show 4 * (n+1) * d 0 = 4 * n * d 0 + 4 * d 0 by ring]
      rw [show n + 2 = n + 1 + 1 by rfl] at he
      omega
  rw [← shift_sum d 358]
  exact prefix_bound 358 le_rfl

def pointDim (Γ : Finset K) (s : K → Polynomial K) (i : ℕ) : ℕ :=
  Module.finrank Geom (pointLayer Γ s i)

/-- The additional geometric input here is the adjacent-loss inequality for
the Taylor images through order 358. It is independent of the contact bank. -/
theorem order413_of_losses (h : Good w Γ s)
    (step : ∀ i < 358,
      (i+1) * (pointDim Γ s (i+1) - pointDim Γ s (i+2)) ≤
      (i+4) * (pointDim Γ s i - pointDim Γ s (i+1))) :
    ∃ P : Row 4, P ≠ 0 ∧ P ∈ pointLayer Γ s 359 := by
  classical
  by_contra hn
  have hz : pointLayer Γ s 359 = ⊥ := by
    apply eq_bot_iff.mpr
    intro P hp
    change P = 0
    by_contra hne
    exact hn ⟨P, hne, hp⟩
  let d := pointDim Γ s
  have hm : Antitone d := fun _ _ hij => Submodule.finrank_mono (point_antitone Γ s hij)
  have hzero : d 359 = 0 := by
    change Module.finrank Geom (pointLayer Γ s 359) = 0
    rw [hz, finrank_bot]
  have he : (∑ i ∈ Finset.Icc 1 358, d i) = ∑ i ∈ Finset.Icc 1 layers, d i := by
    apply Finset.sum_subset
    · intro i hi
      obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨ha, hb.trans (by decide)⟩
    · intro i hi hni
      have hi' := (Finset.mem_Icc.mp hi).1
      have hge : 359 ≤ i := by
        by_contra! hlt
        exact hni (Finset.mem_Icc.mpr ⟨hi', by omega⟩)
      exact Nat.eq_zero_of_le_zero ((hm hge).trans hzero.le)
  have hu := loss_sum d hm step
  rw [he, hzero, mul_zero, add_zero] at hu
  exact not_lt_of_ge hu (point_margin h)

end Loss

#print axioms order413_of_losses
end
end Koala6979.Part21
