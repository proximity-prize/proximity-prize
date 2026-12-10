import ProximityPrize.SubmissionBinaryLower.BandCollarPass6411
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

private theorem reserved_room {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(106*q)+priceBudget q ≤ 114000000000000000*q := by
  skip
  simp only [priceBudget]
  omega

private theorem card_regular {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regular f).card ≤ 2097152 :=
  (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)

theorem payment_of_native_surplus {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5517600) (n3 : (three f).card ≤ 14806)
    (nFinite : (finiteOnes f marks).card ≤ 81319)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 21790)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az (114000000000000000*q) := by
  classical
  let H := mixed q f.F
  have ht : H ≤ 106*q := by have := window.height; omega
  have hT : H ≤ auxSeed q := ht.trans (Nat.mul_le_mul_right q (by decide))
  have wf : wY-1 ≤ f.WF := (by decide : wY-1 ≤ 5242874).trans window.lower
  obtain ⟨Q,E,qn,qd,loss,zcap,weight,order,root⟩ := model_capture f den red
    slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
  have qw : weightedSupportDegree Q wY ≤ priceWeight := cleaned_weight hi (n3.trans (by decide)) nFinite weight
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
    have many : 1482028 ≤ (Az z).card := d.fitSet ▸ d.D.hAz_card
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
    SliceTicket.lineOrder Q base priceDegree (priceSeed q) priceWeight priceGap (priceWitness q)
      (priced_check q hq) qn qd zc qw
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S\E,fun _ => priceBudget q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases zz : z∈E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss.trans (Nat.mul_le_mul (card_regular f) ht)) _).trans (reserved_room f)


theorem payment_of_pure_tax {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (n3 : (three f).card ≤ 14806)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<21790)
    {wf n₀ n₁ n₃ e tau g : ℤ}
    (hw : wf=(f.WF:ℤ)) (h0 : n₀=(B6407GateOrdinary.count f.k 0:ℤ))
    (h1 : n₁=(B6407GateOrdinary.count f.k 1:ℤ))
    (h3 : n₃=(B6407GateOrdinary.count f.k 3:ℤ))
    (he : e=(B6407H16Total.exceptionalCount f:ℤ)) (htax : tau=(den.natDegree:ℤ))
    (wflo : 5454043≤wf) (wfhi : wf≤5516446)
    (gl : 20972≤g) (gu : g≤21789) (charge : e+3*n₃≤40659)
    (fit : 3*1482028+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (mid : B6411BandCollar.mid0 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.mid1 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.mid2 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.mid3 wf n₀ n₁ n₃ e≤0)
    (upper : B6411BandCollar.upper0 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.upper1 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.upper2 wf n₀ n₁ n₃ e≤0 ∨ B6411BandCollar.upper3 wf n₀ n₁ n₃ e≤0)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g) :
    FamilyPayment u₀ u₁ q S P Az (114000000000000000*q) := by
  subst wf n₀ n₁ n₃ e tau
  have fp := B6411BandCollar.pass_of_pure_tax hq wflo wfhi (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) gl gu charge fit mid upper tax
  have ht : mixed q f.F ≤ 106*q := by have := window.height; omega
  have hfi : (finiteOnes f false).card=0 := by simp [finiteOnes]
  have hwf : f.WF≤5517600 := by omega
  apply payment_of_native_surplus (marks:=false) hq f window den red cap hwf n3
    (by omega) S P Az native gap
  apply surplus_of_affine hq f window.lower ht cap den red
  simpa only [AffinePassFor,hfi,Nat.cast_zero] using fp
end ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear
