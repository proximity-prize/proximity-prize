import ProximityPrize.SubmissionBinaryLower.DegreeOne40
import ProximityPrize.SubmissionBinaryLower.CrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.CrossDirectPayer6430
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
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 454899)
    (middle38 : 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤ 301930000+1051*count f.k 3)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<60001)
    (gap55 : 321000 ≤ f.WF - 5242874 + 4*count f.k 0 + 2*count f.k 1 →
      ∀ z∈S,G_val f.WF f.k (Az z)<55001)
    (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (clean : B6407LowTangent.CubicJetsStable f z)
    (row : CrossObjective6430 d.D) :
    FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) := by
  have ev := window_charge6430 window
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have counts := same_counts d cap
  have w := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
  rw [f.fw] at w
  change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
  have upper := window.weightCap
  have threeCount : (three f).card = count f.k 3 := rfl
  unfold DerivativeGate at gate
  unfold CrossObjective6430 at row
  rw [d.weight,counts.1,counts.2.1,counts.2.2.2,stable,← B6407H16Total.exceptional_eq_native d] at row
  rcases row with row | row | row | row | row | row | row
  · have pass := B6430CrossDirectShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6430CrossDirectShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6432CrossCompanionShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6432CrossCompanionShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6438LowerCrossShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6438LowerCrossShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6440Quotient.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6440Quotient.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6439Fourth3.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6439Fourth3.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6439Fourth4.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6439Fourth4.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6440Product.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6440Product.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
