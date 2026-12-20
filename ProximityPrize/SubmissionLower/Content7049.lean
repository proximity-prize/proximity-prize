import ProximityPrize.SubmissionLower.Layer7049
import ProximityPrize.SubmissionLower.OriginProof7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section


variable {A B : Finset K} {J : Marks} {P p q : Poly4} {S T : Finset Poly4}
  {x y z : Class4} {σ : Share} {R : Pricing} {a : Lot} {xs : List Lot}
  {prop : Poly4 → Prop} {b : Boundary}

def contentPrice (W : WindowCert) : ℕ :=
  let k := b7000 + W.hi
  let x := rowClass4 W.h0
  smallCost k x + fee (Koala7044.Graph.tariff k (x.1,0)) (x.1,0)

lemma content_bound {k c : ℕ} (hj : ∀ γ, (J γ).IsPrime)
    (hn : P ≠ 0) (hc : HasCap4 P (x.1,0)) (hx : Chamber4 x.1)
    (ho : Origin A J k c P) :
    (locus A J P).card ≤ c + fee (Koala7044.Graph.tariff k (x.1,0)) (x.1,0) := by
  let B := locus A J P
  let a : Lot := ⟨(x.1,0),0⟩
  have cov : Covers B J a P := by
    refine ⟨hn,hc,?_⟩
    intro γ hγ j hj
    rw [Nat.eq_zero_of_le_zero hj,hasseZ4_zero]
    exact (Finset.mem_filter.mp hγ).2
  obtain ⟨f⟩ := factors_exist hn
  obtain ⟨l,s⟩ := ho.bounds B (Finset.filter_subset _ _) P hn (dvd_refl _) f
  have hsub : B ⊆ cheap f B J ∪ loci B J (fixedPrimes f) := by
    intro γ hγ
    obtain ⟨r,hr⟩ := f.repr.symm.dvd
    have hm : (∏ p ∈ f.s, p ^ f.m p) ∈ J γ := hr.symm ▸ (J γ).mul_mem_right r
      (show P ∈ J γ from (Finset.mem_filter.mp hγ).2)
    obtain ⟨p,hp,ht⟩ := (hj γ).prod_mem_iff.mp hm
    have hv := (hj γ).mem_of_pow_mem (f.m p) ht
    have hz : (exactClass4 p).2 = 0 := Nat.eq_zero_of_le_zero (piece_cap cov (f.dvd hp)).2
    by_cases hu : 1 ≤ (exactClass4 p).1.2.2.1
    · exact Finset.mem_union_right _ (in_loci (Finset.mem_filter.mpr ⟨hp,hz,hu⟩) hγ hv)
    by_cases hd : (exactClass4 p).1.1 = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (in_loci (S := zOnly f) (Finset.mem_filter.mpr ⟨hp,hd⟩) hγ hv)))
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (in_loci (S := lowerStatic f) (Finset.mem_filter.mpr ⟨hp,by omega,hz,by omega⟩) hγ hv)))
  have hs : fixedPrimes f ⊆ f.s := Finset.filter_subset _ _
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add l ?_))
  let r := Koala7044.Graph.tariff k (x.1,0)
  have hcap : leClass4 (volume (fixedPrimes f)) (x.1,0) := (allocation_le (total_cap f cov)).2
  refine le_trans ?_ (fee_mono (r := r) (fun _ => le_rfl) hcap)
  rw [fee_vol _ (fun p hp => (f.irr p (hs hp)).ne_zero)]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p hp =>
    s p hp (x.1,0) hx (piece_cap cov (f.dvd (hs hp))))


end
end Koala7049
