import ProximityPrize.SubmissionBinaryLower.BandCollarShear6411
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear


open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407NativeLabelAssembly B6407GradedShear
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open P64LineOrder P64Caps.Weighted
open B6407BetaMarked (finiteOnes)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private abbrev wideWeight : ℕ := 12705947201
private def wideWitness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,109,1457302657,558,1079,432294,1101692722,1457351126,0,0⟩ else ⟨true,109,1457302657,558,1079,432294,1101692722,2914702252,0,0⟩
private theorem widePrice (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance base priceDegree wideWeight priceGap q (priceSeed q)
      (priceBudget q) (wideWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem wideCleaned {W WF nReg nThree nFinite : ℕ}
    (wf : WF≤5540540) (three : nThree≤15940) (finite : nFinite≤81319)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)) :
    W≤wideWeight := by
  have raw' := raw.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
    (sourceWeight nReg nThree nFinite))
  have pos : 1≤2*(base*1481948+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    exact (by decide : 1≤2*(base*1481948)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight at raw'
  zify [pos] at raw' three finite ⊢
  norm_num [base,regularDepth,finiteDepth,slopeCap,wideWeight] at raw' ⊢
  linarith only [raw',three,finite]

private theorem wide_reserved_room {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(106*q)+priceBudget q ≤ 115000000000000000*q := by
  skip
  simp only [priceBudget]
  omega

private theorem wide_card_regular {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regular f).card ≤ 2097152 :=
  (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)

theorem payment_of_native_surplus_wide6412 {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 15940)
    (nFinite : (finiteOnes f marks).card ≤ 81319)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 21790)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az (115000000000000000*q) := by
  classical
  let H := mixed q f.F
  have ht : H ≤ 106*q := by have := window.height; omega
  have hT : H ≤ auxSeed q := ht.trans (Nat.mul_le_mul_right q (by decide))
  have wf : wY-1 ≤ f.WF := (by decide : wY-1 ≤ 5242874).trans window.lower
  obtain ⟨Q,E,qn,qd,loss,zcap,weight,order,root⟩ := model_capture f den red
    slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
  have qw : weightedSupportDegree Q wY ≤ wideWeight := wideCleaned hi (n3.trans (by decide)) nFinite weight
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ priceSeed q :=
    (zcap j a).trans (height_budget q H ht)
  have van (z : K) (hz : z∈S) (he : z∉E) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have onF : evalContact (evalZContact f.F z) (P z)=0 := by
      rw [←d.message,←d.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact d.D.hFvan
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow,←d.fitSet,d.fullFits,d.message,d.received]
    have many : 1481948 ≤ (Az z).card := d.fitSet ▸ d.D.hAz_card
    exact root z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d many)
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(base:ℤ)*((Az z).card-(B6407HybridP64.A:ℤ)) ≤ priceGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574-∑ i∈Az z,(2*(f.k i:ℤ)-1) :=
      B6407BetaMarked.charge_identity d cap
    have forced : three f ⊆ Az z := all_three_fits d
    simpa only [B6407HybridP64.A, Nat.cast_ofNat] using cleaned_deficit _ f.WF _ _ _ _ _ _ _ _
      weight wf nFinite (gap z hz) ch
      (order_sum (marks:=marks) forced cap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order)
  have ticket : SliceTicket u₀ u₁ q (S\E) P Az (priceBudget q) :=
    SliceTicket.lineOrder Q base priceDegree (priceSeed q) wideWeight priceGap (wideWitness q)
      (widePrice q hq) qn qd zc qw
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S\E,fun _ => priceBudget q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases zz : z∈E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss.trans (Nat.mul_le_mul (wide_card_regular f) ht)) _).trans (wide_reserved_room f)
#print axioms payment_of_native_surplus_wide6412
end ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear
