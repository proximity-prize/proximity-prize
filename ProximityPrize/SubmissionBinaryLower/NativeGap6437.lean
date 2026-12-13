import ProximityPrize.SubmissionBinaryLower.GateOrdinaryLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6401FactorBound (G_val)
open B6407GateOrdinary (count sum_by_k)
open scoped Classical
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem native_gap_count6437 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (cap : ∀ i, f.k i ≤ 3) :
    G_val f.WF f.k Az ≤ (f.WF:ℤ) - 5242874 + 4 * (count f.k 0 : ℤ) +
      2 * (count f.k 1 : ℤ) - 245529 := by
  have hm : 1479943 ≤ Az.card := by rw [←d.fitSet]; exact d.D.hAz_card
  have hh := sum_by_k Az f.k cap (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hh
  have all (j : ℕ) : (Az.filter fun i => f.k i = j).card ≤ count f.k j := by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have h3 : (Az.filter fun i => f.k i = 3).card ≤ (Az.filter fun i => 3 ≤ f.k i).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨a,b.ge⟩
  have h0 := all 0
  have h1 := all 1
  unfold G_val
  have hw : wY-1 = 1048574 := rfl
  rw [hw]
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
