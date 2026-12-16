import ProximityPrize.SubmissionBinaryLower.GroupOfShallow45
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
import ProximityPrize.SubmissionBinaryLower.FreshPayer49
import ProximityPrize.SubmissionBinaryLower.PlainPayer49
import ProximityPrize.SubmissionBinaryLower.EvenPayer47
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.CrossObjective6430
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearFast6407
import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

-- Source unit NativePayerBridge6430.lean
section UnitOfNativePayerBridge6430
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
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]

variable {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
variable {S : Finset K} {P : K→ K[X]} {Az : K→ Finset I} {z : K}

theorem payment_of_flat_beta6430 (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 471099)
    (middle38 : 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤ 308400000+1051*count f.k 3)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<63401)
    (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0)
    {p Q r : K[X]} (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) := by
  have ev := window_charge6430 window
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have counts := same_counts d cap
  have width : d.D.W_F + 1 - 5*wY + 2*(d.D.n0+d.D.n1) < 471100 := by
    rw [d.weight,counts.1,counts.2.1]
    norm_num [wY]
    omega
  exact BetaDirect6430.beta_direct_close_6430 hq f window.lower window.weightCap
    (window.height.trans (Nat.mul_le_mul_right _ (by decide))) cap plane middle38 (by omega) derivativeGate (by omega)
    (by omega) (by omega) den red S P Az native gap d s p0
    (native_M21_nonzero_of_middle s G.middle width) data G stable

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfNativePayerBridge6430

-- Source unit CrossPayment6430.lean
section UnitOfCrossPayment6430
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
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]


variable {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
variable {S : Finset K} {P : K→ K[X]} {Az : K→ Finset I} {z : K}

theorem payment_of_cross6430 (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (gate : DerivativeGate f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 471099)
    (tight42 : 1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1) ≤ 302325000+1142*count f.k 3)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<63401)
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
  rcases row with row | row | row | row | row | row | row | (row | row | row) | row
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
  · have pass := B6443XX.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6443XX.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega

  · have pass := B6449Fresh.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6449Fresh.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega

  · have pass := B6449Plain.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6449Plain.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega

  · have pass := B6447Even.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6447Even.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfCrossPayment6430

-- Source unit SquarePayment6430.lean
section UnitOfSquarePayment6430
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
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

open BetaDirect6430.UnifiedPayer42

private theorem square_pass (q : ℕ) (hq : q = 1 ∨ q = 2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht0 : 0 ≤ t) (hthi : t ≤ 370126)
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau0 : 0 ≤ tau)
    (h01 : t + 2*(n₀ + n₁) ≤ 471099) (hEn3 : E + 3*n₃ ≤ 187256) (mid : 1000*t+1360*(n₀+n₁)≤308400000+1051*n₃) (htau_le : tau ≤ t)
    (hf : 0≤ f) (hineq : 261765095800 < 1000000*t+1895900*n₀+946450*n₁-942925*n₃-177375*tau) :
    AffinePass q t n₀ n₁ n₃ E f tau := by
  by_contra hfail
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; linarith
  · unfold affineWeight at hC; linarith
  · have hc := conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau0 hf h0
    linarith only [hc, hineq, hn0, hn1, hn3, hE, hEn3, htau0, hf]
  · have hc := conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau0 hf h1
    linarith only [hc, hineq, hn0, hn1, hn3, hE, hEn3, htau0, hf]
  · have hc := conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau0 hf h2
    linarith only [hc, hineq, hn0, hn1, hn3, hE, hEn3, htau0, hf]



variable {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
variable {S : Finset K} {P : K→ K[X]} {Az : K→ Finset I} {z : K}

theorem payment_of_square_beta6430 (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 471099)
    (mid : 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤ 308400000+1051*count f.k 3)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<63401)
    (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (row : Square6430.BetaObjective d.D) :
    FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) := by
  have ev := window_charge6430 window
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have counts := same_counts d cap
  have w := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
  rw [f.fw] at w
  change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
  have upper := window.weightCap
  unfold Square6430.BetaObjective at row
  rw [d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  have height := window.height
  have ht := window.lower
  have eq : (three f).card = count f.k 3 := rfl
  have hpass : AffinePassFor f den.natDegree false :=
    square_pass q hq (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) row
  exact payment_6430_of_surplus hq f window.lower window.weightCap height den red cap (by omega) (by omega)
    S P Az native gap (surplus_of_affine hq f window.lower height cap den red hpass)

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfSquarePayment6430
