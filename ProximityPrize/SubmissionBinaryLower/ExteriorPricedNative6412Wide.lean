import ProximityPrize.SubmissionBinaryLower.ExteriorPaidInputs6412Wide
import ProximityPrize.SubmissionBinaryLower.ReceiverNativePackage6412Wide
import ProximityPrize.SubmissionBinaryLower.ExteriorWitnessRows6412Wide
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleNative
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly
open B6407NativePlace B6407ZeroMiddleHybrid B6407GradedShear B6407MixedTotal
open B6401QuotInterp B6401ContactKerD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] NativeExteriorFactor641112Wide NativeExteriorSurplus641112Wide FamilyPayment

open B6401ResLineOrd B6401QuotInterp B6407GradedShear
open B6407HybridP64 (linePow)
open P64LineOrder P64Caps.Weighted
theorem exterior_alphabet_to_model6412Wide {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤150005) :
    (ex1 f).card+2*(ex2 f).card+6*(three f).card≤150005 := by
  have h1 : (ex1 f).card=finiteOnes d.D := by
    have b : B6407BetaMarked.finiteOnes f=ex1 f := by simp only [B6407BetaMarked.finiteOnes,ex1,ite_true]
    exact (congrArg Finset.card (b.symm.trans (native_representative_marker_sites d).1.symm))
  have h2 : (ex2 f).card=exceptional d.D := by
    have c4 := (class_counts f cap).2.2.2.2.1
    have eqEx := B6407H16Total.exceptional_eq_native d
    have e2eq : ex2 f=classSites f 4 := by
      unfold ex2 classSites
      apply Finset.filter_congr
      intro i _
      have hk := cap i
      interval_cases h : f.k i <;> by_cases e : B6407LabelFibre.exceptional f i <;>
        simp [pointClass,h,e]
    rw [e2eq]
    exact c4.trans eqEx
  have h3 : (three f).card=d.D.n3 := by
    change B6407GateOrdinary.count f.k 3=d.D.n3
    exact (B6407GateOrdinary.same_counts d cap).2.2.2.symm
  rw [h1,h2,h3]
  exact alphabet

theorem native_priced_exterior_certificate6412Wide {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    {z : K} (hz:z∈S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1=0) (clean : MiddleStable f z)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D=den.natDegree)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤52109)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤150005)
    (edge : 5000 ≤ exceptional d.D)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (unpaid6410 : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (unpaidRT : ¬B6418RTNative.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (large : 1000000<S.card) (agreement : ∀ t∈S,1481386≤(Az t).card) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤24047 ∧
      E.card≤2097152*(40*q)+10000000000000000*q ∧
      (∀ j a, ((Q.coeff j).coeff a).natDegree≤628116520*q) ∧ weightedSupportDegree Q wY≤25457799016 ∧
      (∀ z∈S, z∉E → BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
      (∀ z∈S, (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(4147:ℤ)*((Az z).card-1481386)≤135640511) := by
  classical
  obtain ⟨rho,pn,away,supply,bad,badCard,units,factor⟩ :=
    native_exterior_package6412Wide hq f window geom S P Az native hz d low mid clean den red large
  let a:=nativeProfileWide d den.natDegree
  have k (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  have hi : f.WF≤5544499 := (d.weight ▸ low.degreeHi).trans (by decide)
  have mzero := d.generic_middle_zero clean mid
  obtain ⟨w,rem⟩:=remaining_of_middle_zero d window low s mid tangent alphabet unpaid unpaid6410 unpaidRT
  have rows : ExteriorProfileRows6412Wide a rho.natDegree w.point w.s2e := by
    dsimp only [a]
    rw [←stable]
    exact native_exterior_rows6412Wide d low geom mid s w rem tangent alphabet edge (extFailure_of_encoded d unpaid6410) rho.natDegree supply
  have pass:=nativeRows_pass6412Wide false a rho.natDegree w.point w.s2e (by
    simpa only [Int.cast_sub,Int.cast_ofNat] using rows)
  have rank:=surplus_of_exterior_rows6412Wide false hq f window d k den red rho pass
  have h2 : (ex2 f).card=exceptional d.D := by
    have c4 := (class_counts f k).2.2.2.2.1
    have eqEx := B6407H16Total.exceptional_eq_native d
    have e2eq : ex2 f=classSites f 4 := by
      unfold ex2 classSites
      apply Finset.filter_congr
      intro i _
      have hk := k i
      interval_cases h : f.k i <;> by_cases e : B6407LabelFibre.exceptional f i <;>
        simp [pointClass,h,e]
    rw [e2eq]
    exact c4.trans eqEx
  exact exterior_paid_inputs6412Wide hq f window mzero den red k hi
    (exterior_alphabet_to_model6412Wide d k alphabet) (h2 ▸ edge) S P Az native agreement gap rho pn away bad badCard units
    (factor false) rank
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
