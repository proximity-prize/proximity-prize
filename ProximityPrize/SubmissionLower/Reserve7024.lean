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

lemma tier_range (hp : Terminal D p) (h7 : bonus (exactClass4 p) 7) :
    tier (exactClass4 p) ≠ .plain ∧
    leClass4 (tier (exactClass4 p)).loss (exactClass4 p) ∧
    leClass4 (exactClass4 p) (tier (exactClass4 p)).upper := by
  have hc := chamber4_exactClass4 p
  have ha := hp.a
  have ha' := hp.maxA
  unfold Chamber4 at hc
  unfold tier
  rw [ite_eq_left h7]
  unfold bonus at h7 ⊢
  split <;> refine ⟨by simp, ?_, ?_⟩ <;>
    simp only [Reserve.loss,Reserve.upper,leClass4,leCap4] <;> omega

lemma tier_guards (h : common W) (e : Reserve) (hne : e ≠ .plain) :
    (pricing W).guards e.upper e.bank = true ∧
    (pricing W).guards e.upper e.upper = true := by
  have hg := h.2.2.2.2.2.2.2.2
  cases e with
  | plain => exact False.elim (hne rfl)
  | small => exact ⟨hg.1,hg.2.1⟩
  | large => exact hg.2.2

lemma reserve_price (R : Pricing) (e : Reserve) (hne : e ≠ .plain) :
    e.fee R = fee (R.rates e.upper e.bank) e.upper +
      fee (R.rates e.upper e.upper) e.upper + 2 * (398 + 7 * p7000) := by
  cases e with
  | plain => exact False.elim (hne rfl)
  | small | large => rfl

lemma extra_values (o : Oracle D) (hp : Terminal D p) (hd : (exactClass4 p).1.1 ≤ 7)
    (Vs : Finset Poly4) (hc : Vs.card ≤ 2)
    (hv : ∀ q ∈ Vs, q ≠ 0 ∧ HasCap4 q (((exactClass4 p).1.1,0,0,0),(exactClass4 p).2)) :
    (Vs.biUnion (locus A J)).card ≤ 2 * (398 + 7 * p7000) := by
  have hper : ∀ q ∈ Vs, (locus A J q).card ≤ 398 + 7 * p7000 := by
    intro q hq
    exact o.value q (hv q hq).1 (hasCap4_mono (c1 := (((exactClass4 p).1.1,0,0,0),(exactClass4 p).2))
      ⟨⟨hd,le_rfl,le_rfl,le_rfl⟩,hp.maxA⟩ (hv q hq).2)
  calc
    _ ≤ ∑ q ∈ Vs, (locus A J q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Vs, (398 + 7 * p7000) := Finset.sum_le_sum hper
    _ = Vs.card * (398 + 7 * p7000) := Finset.sum_const_nat fun _ _ => rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hc

lemma bad_price (o : Oracle D) (h : Estimates (pricing W) A J)
    (hp : Terminal D p) (hi : Irreducible p) (h7 : bonus (exactClass4 p) 7) :
    (locus A J p).card ≤ (tier (exactClass4 p)).fee (pricing W) := by
  let e := tier (exactClass4 p)
  have hr := tier_range hp h7
  have hu : leClass4 (exactClass4 p) e.upper := hr.2.2
  obtain ⟨Vs,U,V,hc,hvals,hn,hU,hV,hvan⟩ := o.partner p hp
  have hguards := tier_guards D.good e hr.1
  let C := Vs.biUnion (locus A J)
  let B := locus A J p \ C
  have hsub : B ⊆ A := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hvp : ∀ γ ∈ B, p ∈ J γ := fun γ hγ => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2
  have hprod : ∀ γ ∈ B, U*V ∈ J γ := by
    intro γ hγ
    rcases hvan γ (hsub hγ) (hvp γ hγ) with ⟨q,hq,hmem⟩ | hmem
    · exact False.elim ((Finset.mem_sdiff.mp hγ).2
        (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨hsub hγ,hmem⟩⟩))
    · exact hmem
  have hsplit := h.split hi hn e.ch.1 e.ch.2 e.ch.1 hu hU (hasCap4_mono hu hV)
    hguards.1 hguards.2 hsub hvp hprod
  have hcost := hsplit.trans (fee_mono (fun _ => le_rfl) hu)
  rw [fee_add] at hcost
  have haux : C.card ≤ 2 * (398 + 7 * p7000) :=
    extra_values o hp h7.2.2 Vs (hc.trans (by split <;> decide)) hvals
  have hcover : locus A J p ⊆ B ∪ C := by
    intro γ hγ
    by_cases hm : γ ∈ C
    · exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγ,hm⟩)
  rw [reserve_price _ e hr.1]
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hcost haux))

theorem select_reserve (f : Factors (D.G 4)) (o : Oracle D) (h : Estimates (pricing W) A J) :
    ∃ e E, Reserved D f e E := by
  by_cases hall : ∀ p ∈ through D f 5, ordinaryCert W A J p
  · refine ⟨.plain,∅,Finset.empty_subset _,?_,?_,fun p hp _ => hall p hp⟩
    · exact ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩
    · rw [Finset.sum_empty]
      exact Nat.zero_le _
  · push Not at hall
    obtain ⟨p,hp,hbad⟩ := hall
    have ht := terminal_of_mem D f hp
    have h7 : bonus (exactClass4 p) 7 := by
      by_contra hn
      exact hbad (o.ordinary ht hn)
    have hb := bad_price o h ht (f.irr _ (through_f D f _ hp)) h7
    refine ⟨tier (exactClass4 p),{p},Finset.singleton_subset_iff.mpr hp,?_,?_,?_⟩
    · rw [volume,mass,Finset.prod_singleton,pow_one]
      exact (tier_range ht h7).2.1
    · rw [Finset.sum_singleton]
      exact hb
    · intro q hq hn
      exact at_most_one f o hp hq (fun he => hn (Finset.mem_singleton.mpr he.symm)) hbad

end
end Koala7024
