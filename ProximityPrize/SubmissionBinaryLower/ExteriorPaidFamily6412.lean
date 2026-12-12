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

theorem payment_of_middle_zero_package6412 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    {z : K} (hz:z∈S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1=0) (clean : MiddleStable f z)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D=den.natDegree)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤45446)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤126717)
    (marked : ¬B6412ThirdMarked.Long.AffinePassFor f den.natDegree true)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (unpaid6410 : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    : FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  by_cases large : 1000000<S.card
  · have agree (t : K) (ht : t∈S) : 1481627≤(Az t).card := by
      obtain ⟨rep⟩:=native t ht
      exact rep.fitSet ▸ rep.D.hAz_card
    obtain ⟨Q,E,qn,qd,loss,seed,weight,root,deficit⟩ :=
      native_priced_exterior_certificate6412 hq f window geom S P Az native gap hz d low s mid clean den red stable tangent alphabet marked unpaid unpaid6410 large agree
    let wit (q:ℕ) : B6407IntFarkas.CapWitness := ⟨true,676,9129691186,250,195,432857,7053373284,9129827229*q,0,0⟩
    have checked : Binary6407NativeCaps.allowance 6000 33650 35663015199 120850250 q (620158000*q) (4900000000000000000*q) (wit q)=true := by rcases hq with rfl|rfl <;> decide +kernel
    have tk : SliceTicket u₀ u₁ q (S\E) P Az (4900000000000000000*q) :=
      SliceTicket.lineOrder Q 6000 33650 (620158000*q) 35663015199 120850250
        (wit q) checked qn qd seed weight
        (fun z h => root z (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2)
        (fun z h => deficit z (Finset.mem_sdiff.mp h).1)
    refine ⟨E,1,fun _=>S\E,fun _=>4900000000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>tk,?_⟩
    · intro t ht
      by_cases he : t∈E
      · exact Finset.mem_union_left _ he
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨ht,he⟩⟩)
    · rw [Fin.sum_univ_one];unfold escapeReserve denominatorReserve;omega
  · exact small_exterior_payment6411 hq (by omega)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
