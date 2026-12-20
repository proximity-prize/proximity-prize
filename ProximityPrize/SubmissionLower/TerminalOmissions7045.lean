import ProximityPrize.SubmissionLower.ScopedMount7045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.MiddleBanks (WindowCert)
open Koala7000.StaticDiff (T7000)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7014.CascadePair (coord5)
open Koala7000.FloorBeforeFrob (hasseZ4)
open Koala7000.Cascade26A Koala7024 Koala7024.Contact
open scoped Classical BigOperators

noncomputable section

private theorem cancel_left {p q lhs : Poly4} (hp : CancelZ p) (hc : IsRelPrime p q)
    (hd : p ∣ lhs * hasseZ4 1 (p * q)) : p ∣ lhs := by
  rw [hasseZ4_mul_one, mul_add] at hd
  have hdiv : p ∣ lhs * (p * hasseZ4 1 q) :=
    dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hrem := (dvd_add_right hdiv).mp hd
  have haux : p ∣ (lhs * q) * hasseZ4 1 p := by
    simpa only [mul_assoc,mul_comm q (hasseZ4 1 p)] using hrem
  exact hc.dvd_of_dvd_mul_right (hp _ haux)

theorem cancelZ_mul_rel {p q : Poly4} (hp : CancelZ p) (hq : CancelZ q) (hc : IsRelPrime p q) :
    CancelZ (p * q) := by
  intro lhs hd
  have hleft := cancel_left hp hc ((dvd_mul_right p q).trans hd)
  have hq' : q ∣ lhs * hasseZ4 1 (q * p) := by
    rw [mul_comm q p]
    exact (dvd_mul_left q p).trans hd
  exact hc.mul_dvd hleft (cancel_left hq hc.symm hq')

section
variable {W : WindowCert} {A : Finset K} {J : Marks}
  {D : Donors W A J} {g : Factors (D.G 4)}

theorem terminal_mul_rel {p q : Poly4} (hp : Terminal D p) (hq : Terminal D q)
    (hc : IsRelPrime p q) : Terminal D (p*q) := by
  refine ⟨mul_ne_zero hp.ne hq.ne, cancelZ_mul_rel hp.can hq.can hc, ?_, ?_, ?_, ?_⟩
  · rw [exactClass4_mul hp.ne hq.ne]
    exact hp.u.trans (Nat.le_add_right _ _)
  · rw [exactClass4_mul hp.ne hq.ne]
    exact hp.a.trans (Nat.le_add_right _ _)
  · rw [mul_pow]
    exact hc.pow.mul_dvd hp.div8 hq.div8
  · rw [mul_pow]
    exact hc.pow.mul_dvd hp.div9 hq.div9

theorem through_product {E : Finset Poly4} (hE : E ⊆ through D g 5) (hne : E.Nonempty) :
    Terminal D (∏ p ∈ E, p) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | @insert p E hpi ih =>
    have hp := hE (Finset.mem_insert_self p E)
    rw [Finset.prod_insert hpi]
    by_cases hNE : E.Nonempty
    · have hsub : E ⊆ through D g 5 := fun q hq => hE (Finset.mem_insert_of_mem hq)
      refine terminal_mul_rel (terminal_of_mem D g hp) (ih hsub hNE) (IsRelPrime.prod_right ?_)
      intro q hq
      exact g.cop (through_f D g 5 hp) (through_f D g 5 (hsub hq)) (fun eq => hpi (eq ▸ hq))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.prod_empty, mul_one]
      exact terminal_of_mem D g hp

theorem through_product_dvd_at {E : Finset Poly4} (hE : E ⊆ through D g 5) {j : ℕ}
    (hj : j < 5) : (∏ p ∈ E, p) ^ ((W.ones (later j)).g+1) ∣ D.G (later j) := by
  classical
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hne
    exact (g.cop (through_f D g 5 (hE hp)) (through_f D g 5 (hE hq)) hne).pow
  · intro p hp
    exact inherits D g (through_mono D g (show j+1 ≤ 5 from by omega) (hE hp))

theorem bad_product {E : Finset Poly4} (hE : E ⊆ through D g 5)
    (hbad : ∀ p ∈ E, ¬ordinaryCert W A J p) :
    ¬ordinaryCert W A J (∏ q ∈ E, q) := by
  classical
  rintro ⟨U,V,hn,hy,hz,hv⟩
  apply hn
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hne
    exact g.cop (through_f D g 5 (hE hp)) (through_f D g 5 (hE hq)) hne
  · intro p hp
    by_contra hnot
    refine hbad p hp ⟨U,V,hnot,hy,hz,?_⟩
    intro γ hγ hmem
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem (fun q => q) hp
    exact hv γ hγ (hc.symm ▸ (J γ).mul_mem_right c hmem)

theorem terminal_product_card {E : Finset Poly4} (hE : E ⊆ through D g 5) :
    E.card ≤ (exactClass4 (∏ p ∈ E, p)).1.2.2.1 := by
  have hne : ∀ p ∈ E, p ≠ 0 := fun p hp => (terminal_of_mem D g (hE hp)).ne
  have hvol : volume E = exactClass4 (∏ p ∈ E, p) := by simp [volume,mass]
  change E.card ≤ coord5 (exactClass4 (∏ p ∈ E, p)) (2 : Fin 5)
  rw [← hvol,coord_vol _ hne]
  calc
    E.card = ∑ p ∈ E, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ E, coord5 (exactClass4 p) 2 :=
      Finset.sum_le_sum fun p hp => (terminal_of_mem D g (hE hp)).u

end

def closingDeferred (x : Class4) : Prop :=
  exceptional x ∨ (patch x.1.1 x.1.2.2.2 x.1.2.2.1 ∧ 11 ≤ x.1.1)

section
variable {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
  {F : P1.FamilyAt T7000 M Γ} {A : Finset K} {W : WindowCert}
  {D : Donors (xPlan W) A (kernels M F)} {g : Factors (D.G 4)}

structure OmissionStart (D : Donors (xPlan W) A (kernels M F)) : Prop where
  copy : D.G 5 = D.G 4
  rows : W.ones 4 = W.ones 5
  initial : startingPrice W A (kernels M F) (D.G 4)

private theorem omission_empty_base (b : OmissionStart D) {B : Finset K} (hB : B ⊆ A)
    (hAll : ∀ p ∈ through D g 5, ordinaryCert (xPlan W) B (kernels M F) p) :
    ChainBase D g .plain B := by
  refine ⟨b.copy,b.rows,hB,b.initial,
    ⟨∅,Finset.empty_subset _,plain_loss _,by simp,fun p hp _ => hAll p hp⟩,
    1,one_ne_zero,plain_loss _,?_,?_,fun _ _ => by simp,fun p hp _ => hAll p hp⟩
  · exact fun _ hi hd => False.elim (hi.not_isUnit (isUnit_of_dvd_one hd))
  · intro γ _ hm
    exact one_ne_zero (by simpa using (RingHom.mem_ker.mp hm) :
      (1 : Koala7000.IsolatedJet22J.BaseField) = 0)

private theorem volume_eq_product (E : Finset Poly4) :
    volume E = exactClass4 (∏ p ∈ E, p) := by simp [volume,mass]

theorem omission_paid_base (b : OmissionStart D) {E : Finset Poly4} {e : Reserve}
    (hE : E ⊆ through D g 5) (hne : E.Nonempty)
    (hAll : ∀ p ∈ through D g 5, p ∉ E → ordinaryCert (xPlan W) A (kernels M F) p)
    (loss : leClass4 e.loss (exactClass4 (∏ p ∈ E, p))) :
    ChainBase D g e (off M F A (∏ p ∈ E, p)) := by
  classical
  let z : Poly4 := ∏ p ∈ E, p
  let B := off M F A z
  have hb : B ⊆ A := Finset.filter_subset _ _
  have havoid : ∀ γ ∈ B, z ∉ kernels M F γ := fun γ hγ => (Finset.mem_filter.mp hγ).2
  have ht := through_product hE hne
  refine ⟨b.copy,b.rows,hb,b.initial,
    ⟨E,hE,by rwa [volume_eq_product],?_,?_⟩,z,ht.ne,loss,?_,havoid,?_,?_⟩
  · intro γ hγ p hp hm
    exact havoid γ hγ ((kernels M F γ).mem_of_dvd (Finset.dvd_prod_of_mem (fun q => q) hp) hm)
  · intro p hp hn
    exact ordinary_restrict hb rfl rfl (hAll p hp hn) dvd_rfl dvd_rfl
  · intro q hir hq
    obtain ⟨p,hp,hd⟩ := (hir.prime.dvd_finsetProd_iff (fun r : Poly4 => r)).mp hq
    have hp_irr := g.irr p (through_f D g 5 (hE hp))
    have he := (hir.associated_of_dvd hp_irr hd).symm.dvd
    exact (terminal_of_mem D g (hE hp)).u.trans
      (exactClass4_le_of_dvd hir.ne_zero he).1.2.2.1
  · exact fun j hj => through_product_dvd_at hE hj
  · intro p hp hn
    have hnot : p ∉ E := fun h => hn (Finset.dvd_prod_of_mem (fun q => q) h)
    exact ordinary_restrict hb rfl rfl (hAll p hp hnot) dvd_rfl dvd_rfl

def OmissionSettled (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (A : Finset K) (W : WindowCert) (E : Finset Poly4) : Prop :=
  (∃ B ⊆ A, A.card ≤ B.card + 50000000000 ∧
    ∀ p ∈ E, ordinaryCert (xPlan W) B (kernels M F) p) ∨
  ∃ e, leClass4 e.loss (exactClass4 (∏ p ∈ E, p)) ∧
    ScopedPayable M F A W e (locus A (kernels M F) (∏ p ∈ E, p)).card

theorem scopedCompleteOmissions (b : OmissionStart D)
    (all : ScopedPayable M F A W .plain 50000000000)
    (narrow : ∀ p, Terminal D p → ¬closingDeferred (exactClass4 p) →
      ordinaryCert (xPlan W) A (kernels M F) p)
    (hard : ∀ (g : Factors (D.G 4)) (E : Finset Poly4), E ⊆ through D g 5 → E.Nonempty →
      E.card ≤ 2 → (∀ p ∈ E, ¬ordinaryCert (xPlan W) A (kernels M F) p) →
      (∀ p ∈ through D g 5, p ∉ E → ordinaryCert (xPlan W) A (kernels M F) p) →
      closingDeferred (exactClass4 (∏ p ∈ E, p)) →
      OmissionSettled M F A W E ∨ staticPrice W + A.card ≤ middleCap) :
    staticPrice W + A.card ≤ middleCap := by
  classical
  obtain ⟨g⟩ := factors_exist (D.ne 4)
  let E := (through D g 5).filter fun p => ¬ordinaryCert (xPlan W) A (kernels M F) p
  have hE : E ⊆ through D g 5 := Finset.filter_subset _ _
  have hbad : ∀ p ∈ E, ¬ordinaryCert (xPlan W) A (kernels M F) p :=
    fun p hp => (Finset.mem_filter.mp hp).2
  have hAll : ∀ p ∈ through D g 5, p ∉ E → ordinaryCert (xPlan W) A (kernels M F) p := by
    intro p hp hn
    by_contra hh
    exact hn (Finset.mem_filter.mpr ⟨hp,hh⟩)
  by_cases hne : E.Nonempty
  · have hz := through_product hE hne
    have hd : closingDeferred (exactClass4 (∏ p ∈ E, p)) := by
      by_contra h
      exact (bad_product hE hbad) (narrow _ hz h)
    have ht := terminal_product_card hE
    have hcard : E.card ≤ 2 := by
      unfold closingDeferred exceptional bonus wideCase patch at hd
      omega
    rcases hard g E hE hne hcard hbad hAll hd with hsettled | complete
    · rcases hsettled with ⟨B,hB,hcard,hsettled⟩ | ⟨e,hl,ss,src,ok,hc,hm⟩
      · obtain ⟨ss,src,ok,hc,hm⟩ := all
        have covered : ∀ p ∈ through D g 5, ordinaryCert (xPlan W) B (kernels M F) p := by
          intro p hp
          by_cases he : p ∈ E
          · exact hsettled p he
          · exact ordinary_restrict hB rfl rfl (hAll p hp he) dvd_rfl dvd_rfl
        have hprice := scopedChainCount (omission_empty_base b hB covered) src ok hc
        unfold scopedPayTotal at hm
        omega
      · have hprice := scopedChainCount (omission_paid_base b hE hne hAll hl) src ok hc
        let z : Poly4 := ∏ p ∈ E, p
        have hcard : A.card ≤ (off M F A z).card + (locus A (kernels M F) z).card := by
          refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
          intro γ hγ
          by_cases h : z ∈ kernels M F γ
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ,h⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,h⟩)
        unfold z at hcard
        unfold scopedPayTotal at hm
        omega
    · exact complete
  · obtain ⟨ss,src,ok,hc,hm⟩ := all
    have covered : ∀ p ∈ through D g 5, ordinaryCert (xPlan W) A (kernels M F) p :=
      fun p hp => hAll p hp (fun hi => hne ⟨p,hi⟩)
    have hprice := scopedChainCount (omission_empty_base b (Finset.Subset.refl _) covered) src ok hc
    unfold scopedPayTotal at hm
    omega

end

end

#print axioms through_product
#print axioms bad_product
#print axioms scopedCompleteOmissions

end Koala7039
