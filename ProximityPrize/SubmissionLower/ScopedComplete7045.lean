import ProximityPrize.SubmissionLower.Remainder7039
import ProximityPrize.SubmissionLower.SuffixSchedule7045

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Koala7039

open Finset
open K1 (K)
open Koala7000.MiddleBanks (WindowCert)
open Koala7000.StaticDiff (T7000)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7000.Cascade26A
open Koala7024 Koala7024.Contact
open scoped Classical

noncomputable section

def ScopedPayable {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (A : Finset K) (W : WindowCert) (e : Reserve) (k : ℕ) :=
  ∃ ss, ScopedPackage M F A W ss ∧ scopedListOK W e W.skI.A ss ∧ checks (xPlan W) e ∧
    scopedPayTotal W e ss + k ≤ middleCap

def ScopedSettled {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (A : Finset K) (W : WindowCert) (p : Koala7000.IsolatedJet22J.Poly4) : Prop :=
  (∃ B ⊆ A, A.card ≤ B.card + 50000000000 ∧ ordinaryCert (xPlan W) B (kernels M F) p) ∨
  ∃ e, leClass4 e.loss (exactClass4 p) ∧ ScopedPayable M F A W e (locus A (kernels M F) p).card

theorem scopedCompleteCount {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {A : Finset K} {W : WindowCert} {D : Donors (xPlan W) A (kernels M F)}
    (b : StartData D) (all : ScopedPayable M F A W .plain 50000000000)
    (hard : ∀ p, Irreducible p → Terminal D p →
      ¬ordinaryCert (xPlan W) A (kernels M F) p → exceptional (exactClass4 p) →
      ScopedSettled M F A W p) :
    staticPrice W + A.card ≤ middleCap := by
  obtain ⟨g⟩ := factors_exist (D.ne 4)
  by_cases h : ∀ p ∈ through D g 5, ordinaryCert (xPlan W) A (kernels M F) p
  · obtain ⟨ss,src,ok,hc,hm⟩ := all
    have hprice := scopedChainCount (ordinary_base b (Finset.Subset.refl _) h) src ok hc
    unfold scopedPayTotal at hm
    omega
  push Not at h
  obtain ⟨p,hp,hb⟩ := h
  have ht := terminal_of_mem D g hp
  have hbad : exceptional (exactClass4 p) := by
    by_contra hn
    exact hb (b.oracle.ordinary ht hn)
  rcases hard p (g.irr p (through_f D g _ hp)) ht hb hbad with
    ⟨B,hB,hcard,ha⟩ | ⟨e,hl,ss,src,ok,hc,hm⟩
  · obtain ⟨ss,src,ok,hc,hm⟩ := all
    have covered : ∀ q ∈ through D g 5, ordinaryCert (xPlan W) B (kernels M F) q := by
      intro q hq
      by_cases heq : p = q
      · exact heq ▸ ha
      · exact ordinary_restrict hB rfl rfl (at_most_one g b.oracle hp hq heq hb) dvd_rfl dvd_rfl
    have hprice := scopedChainCount (ordinary_base b hB covered) src ok hc
    unfold scopedPayTotal at hm
    omega
  have hprice := scopedChainCount (omit_base b hp hl hb) src ok hc
  have hcard : A.card ≤ (off M F A p).card + (locus A (kernels M F) p).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro γ hγ
    by_cases h : p ∈ kernels M F γ
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,h⟩)
  unfold scopedPayTotal at hm
  omega

end

end Koala7039
