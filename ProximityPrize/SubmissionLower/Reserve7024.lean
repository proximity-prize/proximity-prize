import ProximityPrize.SubmissionLower.Terminal7024

/-! Pay the higher rate on the one possible exception, restoring the
ordinary rate on every other factor at the last stage. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7024
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 p7000)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob (hasseZ4 hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024.Contact
open scoped Classical

noncomputable section

variable {W : WindowCert} {A : Finset K} {J : Marks}
variable {D : Donors W A J} {p : Poly4}

lemma tier_range (hp : Terminal D p) (h7 : exceptional (exactClass4 p)) :
    tier (exactClass4 p) ≠ .plain ∧
    leClass4 (tier (exactClass4 p)).loss (exactClass4 p) ∧
    leClass4 (exactClass4 p) (tier (exactClass4 p)).upper := by
  have hc := chamber4_exactClass4 p
  have ha := hp.a
  have ha' := hp.maxA
  unfold Chamber4 at hc
  unfold exceptional bonus wideCase at h7
  unfold tier wideCase
  split_ifs <;> simp only [Reserve.loss, Reserve.upper, leClass4, leCap4] <;>
    first | (exfalso; omega) | (refine ⟨by simp, ?_, ?_⟩ <;> omega)

lemma extra_values (o : Oracle D) (hp : Terminal D p) (hd : (exactClass4 p).1.1 ≤ 8)
    (Vs : Finset Poly4) (hc : Vs.card ≤ 2)
    (hv : ∀ q ∈ Vs, q ≠ 0 ∧ HasCap4 q (((exactClass4 p).1.1,0,0,0),(exactClass4 p).2)) :
    (Vs.biUnion (locus A J)).card ≤ 2 * (398 + 8 * p7000) := by
  have hper : ∀ q ∈ Vs, (locus A J q).card ≤ 398 + 8 * p7000 := by
    intro q hq
    exact o.value q (hv q hq).1 (hasCap4_mono (c1 := (((exactClass4 p).1.1,0,0,0),(exactClass4 p).2))
      ⟨⟨hd,le_rfl,le_rfl,le_rfl⟩,hp.maxA⟩ (hv q hq).2)
  calc
    _ ≤ ∑ q ∈ Vs, (locus A J q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Vs, (398 + 8 * p7000) := Finset.sum_le_sum hper
    _ = Vs.card * (398 + 8 * p7000) := Finset.sum_const_nat fun _ _ => rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hc

lemma bad_price (o : Oracle D) {R : Pricing} {Lset : Finset K} (h : Estimates R Lset J)
    (hsubA : Lset ⊆ A) (hguards : (tier (exactClass4 p)).guards W R)
    (hp : Terminal D p) (hi : Irreducible p) (h7 : exceptional (exactClass4 p)) :
    (locus Lset J p).card ≤ (tier (exactClass4 p)).fee W R := by
  let e := tier (exactClass4 p)
  have hr := tier_range hp h7
  have hu : leClass4 (exactClass4 p) e.upper := hr.2.2
  obtain ⟨Vs,U,V,hc,hvals,hn,hU,hV,hvan⟩ := o.partner p hp
  let C := Vs.biUnion (locus A J)
  let B := locus Lset J p \ C
  have hsub : B ⊆ Lset := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hvp : ∀ γ ∈ B, p ∈ J γ := fun γ hγ => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2
  have hprod : ∀ γ ∈ B, U*V ∈ J γ := by
    intro γ hγ
    rcases hvan γ (hsubA (hsub hγ)) (hvp γ hγ) with ⟨q,hq,hmem⟩ | hmem
    · exact False.elim ((Finset.mem_sdiff.mp hγ).2
        (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨hsubA (hsub hγ),hmem⟩⟩))
    · exact hmem
  have hsplit := h.split hi hn (e.ch W).1 (e.ch W).2 (e.ch W).1 hu hU (hasCap4_mono hu hV)
    hguards.1 hguards.2 hsub hvp hprod
  have hcost := hsplit.trans (fee_mono (fun _ => le_rfl) hu)
  rw [fee_add] at hcost
  have haux : C.card ≤ 2 * (398 + 8 * p7000) := by
    by_cases hd : (exactClass4 p).1.1 ≤ 8
    · exact extra_values o hp hd Vs (hc.trans (by split <;> decide)) hvals
    · have hnBonus : ¬ bonus (exactClass4 p) 5 := by unfold bonus; omega
      rw [if_neg hnBonus] at hc
      have hVs : Vs = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
      simp [C, hVs]
  have hcover : locus Lset J p ⊆ B ∪ C := by
    intro γ hγ
    by_cases hm : γ ∈ C
    · exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγ,hm⟩)
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hcost haux))

end
end Koala7024
