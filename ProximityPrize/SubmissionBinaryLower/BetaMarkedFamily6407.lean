import ProximityPrize.SubmissionBinaryLower.BetaMarkedCapture6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open B6407MixedTotal (regular three)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem reserved_room {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(106*q)+priceBudget q≤available f-500000000*q-escapeReserve q-denominatorReserve q := by
  unfold available escapeReserve denominatorReserve
  simp only [priceBudget]
  split_ifs <;> omega

private theorem card_regular {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regular f).card≤2097152 :=
  (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)

theorem payment_of_surplus_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool}
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i,f.k i≤3) (hi : f.WF≤5538540) (n3 : (three f).card≤9999)
    (nFinite : (finiteOnes f marks).card≤59999)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (J T sd : ℕ) (room : 4≤J+slopeCap) (seedRoom : 106*q≤T)
    (zcapped : T+slopeCap*(106*q)≤sd)
    (price : Binary6407NativeCaps.allowance base (J+4*slopeCap) priceWeight priceGap q sd
      (priceBudget q) (priceWitness q)=true)
    (surplus : SurplusAt f den slopeCap J T (mixed q f.F) marks) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  let H := mixed q f.F
  have ht : H≤106*q := window.height.le
  have hT : H≤T := ht.trans seedRoom
  have wf : wY-1≤f.WF := (by decide : wY-1≤5242874).trans window.lower
  obtain ⟨Q,E,qn,qd,loss,zcap,weight,order,root⟩ := model_capture f den red
    slopeCap J T H (by decide) hT room le_rfl wf surplus
  have qw : weightedSupportDegree Q wY≤priceWeight := cleaned_weight hi n3 nFinite weight
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤sd :=
    (zcap j a).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left slopeCap ht) T).trans zcapped)
  have van (z : K) (hz : z∈S) (he : z∉E) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P z).natDegree≤wY := d.message ▸ d.D.hPdeg
    have onF : evalContact (evalZContact f.F z) (P z)=0 := by
      rw [←d.message,←d.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact d.D.hFvan
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow,←d.fitSet,d.fullFits,d.message,d.received]
    exact root z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d)
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(base:ℤ)*((Az z).card-1482269)≤priceGap := by
    obtain ⟨d⟩ := native z hz
    exact cleaned_deficit _ f.WF _ _ _ _ _ _ _ _
      weight wf nFinite (gap z hz) (charge_identity d cap)
      (order_sum (marks:=marks) d cap (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order)
  have ticket : SliceTicket u₀ u₁ q (S\E) P Az (priceBudget q) :=
    SliceTicket.lineOrder Q base (J+4*slopeCap) sd priceWeight priceGap (priceWitness q)
      price qn qd zc qw
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S\E,fun _ => priceBudget q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases zz : z∈E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss.trans (Nat.mul_le_mul (card_regular f) ht)) _).trans (reserved_room f)

theorem payment_of_native_surplus {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i,f.k i≤3) (hi : f.WF≤5538540) (n3 : (three f).card≤9999)
    (nFinite : (finiteOnes f marks).card≤59999)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) := by
  apply payment_of_surplus_at f window den red cap hi n3 nFinite S P Az native gap
    ordinateCap (auxSeed q) (priceSeed q) (by decide)
    (Nat.mul_le_mul_right q (by decide)) (height_budget q (106*q) le_rfl)
    (priced_check q hq) surplus

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
