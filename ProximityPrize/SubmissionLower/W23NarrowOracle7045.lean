import ProximityPrize.SubmissionLower.TerminalOmissions7045
import ProximityPrize.SubmissionLower.W23ScopedD10H27045

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 56000

namespace Koala7039

open Finset
open K1 (K)
open K1_14_1 (PoleData MarkResidues)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (Poly4 p7000)
open Koala7000.StaticDiff (T7000 b7000 moving_value_count)
open Koala7000.MiddleBanks (WindowCert)
open Koala7000.Bezout3Cap (sourceToPoly4)
open Koala7000.Anchor25QCert (Quote tierBankHi)
open Koala7000.Cascade26A Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7024 Koala7024.Contact

noncomputable section

def W23RegularQuotes (m : ℕ) : Prop :=
  ∀ {d r u}, ¬(u = 1 ∧ (r = 2 ∧ d ≤ 11 ∨ r = 3 ∧ 5 ≤ d ∧ d ≤ 11)) →
    ¬patch d r u → Quote true m d r u (tierBankHi d r u)

theorem W23RegularQuotes.ofCoverage {m : ℕ} (cov : Coverage44 m) (hlo : 3350 ≤ m)
    (hhi : m ≤ 3439) : W23RegularQuotes m :=
  fun hreg hpatch => cov.high (by omega) hhi hreg hpatch

private theorem w23_menu {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 3350 ≤ M.overhead.toNat)
    (hhi : M.overhead.toNat ≤ 3439) (W : WindowCert)
    (whi : W.hi = 3439) (hW_hi : M.overhead.toNat ≤ W.hi)
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := W.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    {A : Finset K} (hA : A ⊆ Γ) (D : Donors (xPlan W) A (kernels M F))
    (hG8 : D.G 8 = sourceToPoly4 (P1 8)) (hG9 : D.G 9 = sourceToPoly4 (P1 9)) :
    Menu D M.overhead.toNat := by
  classical
  intro p hp cap qc
  have h8 := hp.div8
  have h9 := hp.div9
  rw [hG8] at h8
  rw [hG9] at h9
  have hW :
      ((W.ones 8).S * T7000 + M.overhead.toNat * ((W.ones 8).D + (W.ones 8).w) - 1) / ((W.ones 8).g + 1) ≤
      ((W.ones 8).S * T7000 + W.hi * ((W.ones 8).D + (W.ones 8).w) - 1) / ((W.ones 8).g + 1) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW_hi) _) _)
  have hwindow : 2600 < (xPlan W).hi := by change 2600 < W.hi; omega
  obtain ⟨ha,hband⟩ := anchor_info D
  rcases hband with ⟨hlow,_,_,_,_⟩ | ⟨_,hgt,hd,hw,hu,hm⟩
  · exact (not_le_of_gt hwindow hlow).elim
  rw [decide_eq_true hgt] at qc
  obtain ⟨Vs,G,hc,hvals,hn,⟨U,V,he,hU,hV⟩,hv⟩ :=
    terminal_partner_hi M F (by omega) (by omega) (hP1_ne 8) (hP1_amb 8)
      (hP1_ne 9) (hP1_amb 9) hd hw hu ha (hW.trans hm) hp.ne hp.can hp.u hp.a h8 h9 qc
  subst G
  refine ⟨Vs,U,V,hc,hvals,hn,hU,hV,?_⟩
  intro γ hγ hmem
  rcases hv γ (hA hγ) (RingHom.mem_ker.mp hmem) with ⟨q,hq,hv⟩ | hv
  · exact Or.inl ⟨q,hq,RingHom.mem_ker.mpr hv⟩
  · exact Or.inr (RingHom.mem_ker.mpr hv)

theorem w23_narrow_oracle {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (cov : W23RegularQuotes M.overhead.toNat)
    (hlo : 3350 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 3439)
    (W : WindowCert) (wlo : 3350 ≤ W.lo) (whi : W.hi = 3439)
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := W.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    {A : Finset K} (hA : A ⊆ Γ) (D : Donors (xPlan W) A (kernels M F))
    (hG8 : D.G 8 = sourceToPoly4 (P1 8)) (hG9 : D.G 9 = sourceToPoly4 (P1 9)) :
    Menu D M.overhead.toNat ∧
      ∀ p, Terminal D p → ¬closingDeferred (exactClass4 p) → ordinaryCert (xPlan W) A (kernels M F) p := by
  classical
  have hW_hi : M.overhead.toNat ≤ W.hi := whi ▸ hhi
  have menu := w23_menu M F hlo hhi W whi hW_hi P1 hP1_ne hP1_amb hA D hG8 hG9
  refine ⟨menu,?_⟩
  intro p hp hn
  let x := exactClass4 p
  have hex : ¬exceptional x := fun h => hn (Or.inl h)
  have hbonus : ¬bonus x 5 := by
    intro h
    exact hex (Or.inl ⟨h.1,h.2.1,h.2.2.trans (by decide)⟩)
  have hreg : ¬(x.1.2.2.1 = 1 ∧
      (x.1.2.2.2 = 2 ∧ x.1.1 ≤ 11 ∨ x.1.2.2.2 = 3 ∧ 5 ≤ x.1.1 ∧ x.1.1 ≤ 11)) := by
    unfold exceptional bonus wideCase at hex
    omega
  have hwindow : 2600 < (xPlan W).hi := by change 2600 < W.hi; omega
  have hbank : Reserve.plain.bank (xPlan W) = bankCap Reserve.closingBank23 := by
    change Reserve.plain.bank W = bankCap Reserve.closingBank23
    simp [Reserve.bank, Reserve.highPlainCeiling, whi, wlo]
  have accepted : ∃ cap, Quote true M.overhead.toNat x.1.1 x.1.2.2.2 x.1.2.2.1 cap ∧
      leClass4 (bankCap cap) (Reserve.plain.bank (xPlan W)) := by
    by_cases hpatch : patch x.1.1 x.1.2.2.2 x.1.2.2.1
    · have hsmall : x.1.1 < 11 := Nat.lt_of_not_ge (fun h => hn (Or.inr ⟨hpatch,h⟩))
      have hshape : x.1.1 = 10 ∧ x.1.2.2.2 = 4 ∧ x.1.2.2.1 = 2 := by
        unfold patch at hpatch
        omega
      refine ⟨(505,163,81,2350000),?_,?_⟩
      · rw [hshape.1,hshape.2.1,hshape.2.2]
        exact Koala7000.Anchor25QCert.W23ScopedD10H27045.quote hlo hhi
      · rw [hbank]
        exact ⟨⟨by decide,by decide,by decide,by decide⟩,by decide⟩
    · refine ⟨_,cov hreg hpatch,?_⟩
      rw [hbank]
      unfold tierBankHi
      unfold patch at hpatch
      split_ifs <;> first | contradiction | omega |
        exact ⟨⟨by decide,by decide,by decide,by decide⟩,by decide⟩
  obtain ⟨cap,hquote,hcap⟩ := accepted
  have offer : Quote (decide (2600 < (xPlan W).hi)) M.overhead.toNat
      x.1.1 x.1.2.2.2 x.1.2.2.1 cap := by
    simpa only [decide_eq_true hwindow] using hquote
  obtain ⟨Vs,U,V,hc,_,hnd,hU,hV,hvan⟩ := menu p hp cap offer
  rw [ite_eq_right hbonus] at hc
  have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
  refine ⟨U,V,hnd,hasCap4_mono hcap hU,hasCap4_mono hp.bound hV,?_⟩
  intro γ hγ hv
  rcases hvan γ hγ hv with ⟨v,hm,_⟩ | huv
  · rw [empty] at hm
    exact (Finset.notMem_empty _ hm).elim
  · exact huv

theorem w23_small_value {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 3350 ≤ M.overhead.toNat)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    {A : Finset K} (hA : A ⊆ Γ) :
    ∀ q : Poly4, q ≠ 0 → HasCap4 q ((8,0,0,0),490) →
      (locus A (kernels M F) q).card ≤ 490 + 8 * p7000 := by
  classical
  intro q hn hcap
  rw [mul_comm 8]
  exact moving_value_count M F (by omega) Dpole hres (by unfold p7000; decide : 490 < p7000)
    hn hcap ((Finset.filter_subset _ _).trans hA)
    (fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2)

#print axioms w23_narrow_oracle
#print axioms w23_small_value

end
end Koala7039
