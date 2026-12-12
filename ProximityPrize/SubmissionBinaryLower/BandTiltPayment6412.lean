import ProximityPrize.SubmissionBinaryLower.BandTiltDimension6412
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407
namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture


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

private theorem reserved_room {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(40*q)+priceBudget q ≤ 130000000000000000*q := by
  simp only [priceBudget]
  omega

private theorem card_regular {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regular f).card ≤ 2097152 :=
  (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)

theorem payment_of_native_surplus {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (height : mixed q f.F≤40*q)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5528232) (n3 : (three f).card ≤ 21128)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, 20972 ≤ G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z) < 33000)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az (130000000000000000*q) := by
  classical
  let H := mixed q f.F
  have ht : H ≤ 40*q := height
  have hT : H ≤ auxSeed q := ht.trans (Nat.mul_le_mul_right q (by decide))
  have wf : wY-1 ≤ f.WF := (by decide : wY-1 ≤ 5242874).trans window.lower
  obtain ⟨Q,E,qn,qd,loss,zcap,weight,order,root⟩ := model_capture f den red
    slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
  have hexc : (excTwo f).card ≤ 63384 := by
    have hc := window.charge
    unfold B6407LabelAlphabet.charge at hc
    rw [excTwo_eq_exceptions]; omega
  have qw : weightedSupportDegree Q wY ≤ priceWeight := cleaned_weight wf hi n3 hexc weight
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
    have many : 1481627 ≤ (Az z).card := d.fitSet ▸ d.D.hAz_card
    exact root z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d many cap hi (gap z hz).1)
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(base:ℤ)*((Az z).card-(B6407HybridP64.A:ℤ)) ≤ priceGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574-∑ i∈Az z,(2*(f.k i:ℤ)-1) :=
      B6407BetaMarked.charge_identity d cap
    have forced : three f ⊆ Az z := all_three_fits d
    simpa only [B6407HybridP64.A, Nat.cast_ofNat] using cleaned_deficit _ f.WF _ _ _ _ _ _ _ _
      weight wf hi (d.fitSet ▸ d.D.hAz_card) hexc (gap z hz).2 ch
      (order_sum (marks:=marks) forced cap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order)
  have ticket : SliceTicket u₀ u₁ q (S\E) P Az (priceBudget q) :=
    SliceTicket.lineOrder Q base priceDegree (priceSeed q) priceWeight priceGap (priceWitness q)
      (priced_check q hq) qn (qd.trans (by decide)) zc qw
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S\E,fun _ => priceBudget q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases zz : z∈E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss.trans (Nat.mul_le_mul (card_regular f) ht)) _).trans (reserved_room f)


end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
