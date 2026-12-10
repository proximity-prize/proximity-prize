import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
import ProximityPrize.SubmissionBinaryLower.PrimarySystem
import ProximityPrize.SubmissionBinaryLower.FibreSlice
import ProximityPrize.SubmissionBinaryLower.Binary6402Hybrid12
set_option Elab.async false

-- merged module HardFactor
section Merged_HardFactor
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6402HardFactor
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6402HybridP64 (linePow)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

structure Model (u₀ u₁ : I → K) (q : ℕ) where
  WF : ℕ
  fc : KerDIdx wY WF 1 → K[X]
  F : ContactPoly (Polynomial K)
  eq : F=∑ e,cC (fc e)*kerDBasisPoly e.1
  fw : wdeg wY F=WF
  qz : wYZ q F≤1811
  slope : F.natDegree=1
  invariant : contactDeriv F=0
  irreducible : Irreducible F
  lifted : Irreducible (liftCRat F)
  degree : ∀ j,(F.coeff j).natDegree≤5
  quartic : (F.coeff 1).natDegree=4
  lower : wY-1≤WF
  k : I → ℕ
  ord : ∀ i,twOrdGE (B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc) (k i)
  exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc) a b≠0

end ProximityPrize.SubmissionBinaryLower.B6402HardFactor

end Merged_HardFactor

-- merged module OrderCap
section Merged_OrderCap
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryOrderCap
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402PrimarySystem B6402FibreSlice P64LineOrder
open scoped BigOperators
set_option autoImplicit false

/-- On an irreducible slope-linear factor, a nonzero spatial fibre of
ordinate degree at most five cannot vanish to ordinate order seven. -/
theorem order_le_three {K : Type} [Field K] [CharP K 2] {w W k : ℕ} (hw : 0<w)
    (x : K) (y : K[X]) (fc : KerDIdx w W 1 → K[X]) (F : ContactPoly (Polynomial K))
    (he : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (hi : Irreducible F) (hs : F.natDegree=1)
    (hd : ∀ j,(F.coeff j).natDegree≤5) (ord : twOrdGE (localized x y fc) k) : k≤3 := by
  by_contra! big
  have h := biOrdGE_sf0_sf1_of_twOrdGE hw x y fc ord
  have van (l : ℕ) (hl : l=0 ∨ l=1) : ordinateHom x y (F.coeff l)=0 := by
    apply Polynomial.ext
    intro j
    rw [coeff_zero]
    by_cases low : j≤5
    · rw [ordinate_coeff,he]
      rcases hl with rfl | rfl
      · exact h.1 0 j (by omega)
      · exact h.2 0 j (by omega)
    · apply coeff_eq_zero_of_natDegree_lt
      change (taylor y (evalXAt (F.coeff l) x)).natDegree<j
      rw [natDegree_taylor]
      exact lt_of_le_of_lt (natDegree_map_le.trans (hd l)) (by omega)
  have h1 := van 1 (Or.inr rfl)
  change taylor y (evalXAt (F.coeff 1) x)=0 at h1
  exact nonzero_slice x y F hi hs ((taylor_eq_zero _ _).mp h1) (van 0 (Or.inl rfl))


end ProximityPrize.SubmissionBinaryLower.BinaryOrderCap

end Merged_OrderCap
