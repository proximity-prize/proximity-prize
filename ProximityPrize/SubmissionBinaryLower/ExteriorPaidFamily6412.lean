import ProximityPrize.SubmissionBinaryLower.ExteriorPaidFamily6412Wide
import ProximityPrize.SubmissionBinaryLower.ExteriorPricedNative6412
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

private theorem small_exterior_payment6411 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K→K[X]} {Az : K→Finset I} (small : S.card≤1000000) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  refine ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,fun i => Fin.elim0 i,?_⟩
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact small.trans (by rcases hq with rfl|rfl <;> decide)

attribute [local irreducible] NativeExteriorFactor641112 NativeExteriorSurplus641112

theorem branch_payment_middle_6419 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    {z : K} (hz:z∈S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1=0) (clean : MiddleStable f z)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D=den.natDegree)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤52109)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤150005)
    (edge : exceptional d.D ≤ 5000)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (unpaid6410 : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    : FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  rcases B6418RTNative.either_payment_or_failed_with_reserve hq f window S P Az native gap z d low with paid | rtFail
  · exact paid
  · have unpaidRT : ¬B6418RTNative.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) :=
      B6418RTNative.failed_at_native d low rtFail
    by_cases large : 1000000<S.card
    · have agree (t : K) (ht : t∈S) : 1481386≤(Az t).card := by
        obtain ⟨rep⟩:=native t ht
        have hA : 1481386 ≤ B6407HybridP64.A := by decide
        exact hA.trans (rep.fitSet ▸ rep.D.hAz_card)
      obtain ⟨Q,E,qn,qd,loss,seed,weight,root,deficit⟩ :=
        native_priced_exterior_certificate6412 hq f window geom S P Az native gap hz d low s mid clean den red stable tangent alphabet edge unpaid unpaid6410 unpaidRT large agree
      let wit (q:ℕ) : B6407IntFarkas.CapWitness := ⟨true,454,9818009684,196,268,432543,4616075622,9818124383*q,0,0⟩
      have checked : Binary6407NativeCaps.allowance 4735 28416 30067680209 78870934 q (1078142160*q) (4980000000000000000*q) (wit q)=true := by rcases hq with rfl|rfl <;> decide +kernel
      have tk : SliceTicket u₀ u₁ q (S\E) P Az (4980000000000000000*q) :=
        SliceTicket.lineOrder Q 4735 28416 (1078142160*q) 30067680209 78870934
          (wit q) checked qn qd seed weight
          (fun z h => root z (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2)
          (fun z h => by
            have hd := deficit z (Finset.mem_sdiff.mp h).1
            have hA : (1481386:ℤ) ≤ (B6407HybridP64.A:ℤ) := by decide
            push_cast
            linarith only [hd, hA])
      refine ⟨E,1,fun _=>S\E,fun _=>4980000000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>tk,?_⟩
      · intro t ht
        by_cases he : t∈E
        · exact Finset.mem_union_left _ he
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨ht,he⟩⟩)
      · rw [Fin.sum_univ_one];unfold escapeReserve denominatorReserve;omega
    · exact small_exterior_payment6411 hq (by omega)
theorem payment_of_middle_zero_package6412 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    {z : K} (hz:z∈S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1=0) (clean : MiddleStable f z)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D=den.natDegree)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤52109)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤150005)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (unpaid6410 : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    : FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  by_cases small : exceptional d.D ≤ 5000
  · exact branch_payment_middle_6419 hq f window geom S P Az native gap hz d low s mid clean den red stable tangent alphabet small unpaid unpaid6410
  · exact branch_payment_middle_6419Wide hq f window geom S P Az native gap hz d low s mid clean den red stable tangent alphabet (by omega) unpaid unpaid6410

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
