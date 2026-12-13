import ProximityPrize.SubmissionBinaryLower.CrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.CrossDirectPayer6430
import ProximityPrize.SubmissionBinaryLower.CrossSharpPayer6437
import ProximityPrize.SubmissionBinaryLower.CrossHighPayer6437
import ProximityPrize.SubmissionBinaryLower.NativeGap6437
import ProximityPrize.SubmissionBinaryLower.CrossObjective6430
import ProximityPrize.SubmissionBinaryLower.NativePayerBridge6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
open B6430ExteriorJetCap1
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]


variable {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
variable {S : Finset K} {P : K→K[X]} {Az : K→Finset I} {z : K}

theorem payment_of_cross6430 (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (gate : DerivativeGate f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 442799)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<60001)
    (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (row : CrossObjective6430 d.D) :
    FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) := by
  have ev := window_charge6430 window
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have counts := same_counts d cap
  have w := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
  rw [f.fw] at w
  change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
  have upper := window.weightCap
  unfold DerivativeGate at gate
  unfold CrossObjective6430 at row
  rw [d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  by_cases alt : 274866*1000000 ≤ 1000000*((f.WF:ℤ)-5242874)+2486888*(count f.k 0:ℤ)+
      1243344*(count f.k 1:ℤ)-1104112*(count f.k 3:ℤ)-63522*(den.natDegree:ℤ)
  · have pass := B6432CrossCompanionShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) alt
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6432CrossCompanionShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  rcases row with row | row | row | ⟨row,room⟩
  · have pass := B6430CrossDirectShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6430CrossDirectShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · exact (alt row).elim
  · have pass := B6437CrossHighShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6437CrossHighShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have small (u : K) (hu : u ∈ S) : G_val f.WF f.k (Az u) < 49001 := by
      obtain ⟨nu⟩ := native u hu
      have bound := native_gap_count6437 nu cap
      omega
    have ec3 : exceptionalCount f + 3 * count f.k 3 ≤ 143207 := ev
    have pass := B6437CrossSharpShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (lt_of_not_ge alt) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6437CrossSharpShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native small pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
