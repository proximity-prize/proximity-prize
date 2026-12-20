import ProximityPrize.SubmissionLower.ProductAnchor7024
import ProximityPrize.SubmissionLower.Terminal7024

/-! A quotient for each admissible terminal divisor. This includes any
product of two distinct terminal factors, without an irreducibility condition. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 56000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Cascade26A

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2 coeffAt2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4
  leCap4 leClass4 leCap4_refl leCap4_trans leClass4_refl leClass4_trans
  J4 M4 M4Z cap4Z I4 J4_nonneg M4_diag M4_symm23 M4_mono_right M4Z_axis_nonneg
  cap4OfRow chamber4_cap4OfRow Support4Cap HasCap4 hasCap4_mono hasCap4_add
  hasCap4_of_sourceToPoly4_tight)
open Koala7000.Bezout3Cap (sourceToPoly4 aeval_jetPoint_sourceToPoly4)
open Koala7000.StaticDiff (T7000 n7000 b7000 Cstat csConst cpConst
  IsZFree isZFree_of_hasCap4 staticJetPoint eval_staticJetPoint_eq_jetPoint
  dX dX_C dX_eval D2 static_lower_count moving_value_count vertical_prime_count zCoeff)
open Koala7000.StaticSurface (embedL4 TrueWeightLT exactCap4 chamber4_exactCap4
  hasCap4_exactCap4 leCap4_exactCap4_of_hasCap4 exactCap4_mul zvCoeff4
  trueWeightLT_of_dvd_zvCoeff4 static_surface_irred_count static_surface_product_count)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 emb34 hasseZ4 hasseZ4_zero hasseZ4_mul
  hasseZ5 sourceToPoly5 sourceToPoly5_hasseZ specFrob zCoeff_coeff_sourceToPoly5 hasCap4_hasseZ4)
open Koala7000.MiddleBanks (BankRow WindowCert)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7014.CascadePair (eAxis coord5 Cstat_mono_mid cpConst_mono_mid)
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Polynomial BigOperators Pointwise

noncomputable section

private theorem bank_lo (x : Class4) {W : WindowCert} (h : W.hi ≤ 2600) :
    leClass4 (bankCap (Koala7000.Anchor25QCert.tierBankLo x.1.1 x.1.2.2.2 x.1.2.2.1))
      ((tier x).bank W) := by
  rw [Reserve.bank.eq_def, ite_eq_left h]
  unfold tier wideCase Koala7000.Anchor25QCert.tierBankLo
  split_ifs <;> unfold leClass4 leCap4 <;> decide

open Koala7000.Anchor25QCert (Ceiling Quote)

def patch (d r u : ℕ) :=
  r = 4 ∧ ((u = 1 ∧ 11 ≤ d ∧ d ≤ 12) ∨ (u = 2 ∧ 10 ≤ d ∧ d ≤ 12))

structure Coverage44 : Prop where
  ordinary : Koala7000.Anchor25QCert.Coverage
  extra : ∀ {m d r u}, 2601 ≤ m → m ≤ 3200 → patch d r u → Quote true m d r u (466,148,74,2350000)

private theorem bank_hi (x : Class4) {W : WindowCert} (h : 2600 < W.hi)
    (hn : ¬ (W.hi ≤ 3200 ∧ patch x.1.1 x.1.2.2.2 x.1.2.2.1)) :
    leClass4 (bankCap (Koala7000.Anchor25QCert.tierBankHi x.1.1 x.1.2.2.2 x.1.2.2.1))
      ((tier x).bank W) := by
  rw [Reserve.bank.eq_def, ite_eq_right (not_le_of_gt h)]
  unfold patch at hn
  unfold tier wideCase Koala7000.Anchor25QCert.tierBankHi
  split_ifs <;> unfold leClass4 leCap4 <;> first | decide | omega

private theorem high_offer (cov : Coverage44) {W : WindowCert} {m : ℕ}
    (hb : 2600 < W.hi) (hl : 2601 ≤ m) (hh : m ≤ 3429) (hw : m ≤ W.hi)
    (x : Class4)
    (hreg : ¬(x.1.2.2.1 = 1 ∧ (x.1.2.2.2 = 2 ∧ x.1.1 ≤ 11 ∨
      x.1.2.2.2 = 3 ∧ 5 ≤ x.1.1 ∧ x.1.1 ≤ 11))) :
    ∃ cap, Quote true m x.1.1 x.1.2.2.2 x.1.2.2.1 cap ∧
      leClass4 (bankCap cap) ((tier x).bank W) := by
  by_cases h : W.hi ≤ 3200 ∧ patch x.1.1 x.1.2.2.2 x.1.2.2.1
  · refine ⟨_,cov.extra hl (hw.trans h.1) h.2,?_⟩
    rw [Reserve.bank.eq_def,ite_eq_right (not_le_of_gt hb)]
    have hr := h.2.1
    have ht : tier x = .plain := by unfold tier wideCase;split_ifs <;> first | rfl | omega
    rw [ht]
    simp only [if_pos h.1]
    exact leClass4_refl _
  · exact ⟨_,Koala7000.Anchor25QCert.regular cov.ordinary (hi := true) hl hh hreg,bank_hi x hb h⟩

/-- Any certified ceiling may be used for the given terminal divisor. -/
def Menu {W : WindowCert} {A : Finset K} {J : Marks}
    (D : Donors W A J) (m : ℕ) : Prop :=
  ∀ p, Terminal D p → ∀ cap : Ceiling,
    Quote (decide (2600 < W.hi)) m (exactClass4 p).1.1 (exactClass4 p).1.2.2.2
      (exactClass4 p).1.2.2.1 cap →
    ∃ (Vs : Finset Poly4) (U V : Poly4),
      Vs.card ≤ (if bonus (exactClass4 p) 5 then 2 else 0) ∧
      (∀ q ∈ Vs, q ≠ 0 ∧ HasCap4 q (((exactClass4 p).1.1,0,0,0),(exactClass4 p).2)) ∧
      ¬p ∣ U*V ∧ HasCap4 U (bankCap cap) ∧ HasCap4 V (exactClass4 p) ∧
      ∀ γ ∈ A, p ∈ J γ → (∃ q ∈ Vs, q ∈ J γ) ∨ U*V ∈ J γ

theorem quotient_oracle (cov : Coverage44) {u del} (M : P1.ModelAt 35193 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 151 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (W : WindowCert)
    (hW_lo : W.lo ≤ M.overhead.toNat) (hW_hi : M.overhead.toNat ≤ W.hi)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := W.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    {A : Finset K} (hA : A ⊆ Γ)
    (D : Donors W A (fun γ => pointKer4 (jetPoint M F γ)))
    (hG8 : D.G 8 = sourceToPoly4 (P1 8)) (hG9 : D.G 9 = sourceToPoly4 (P1 9)) : Oracle D ∧ Menu D M.overhead.toNat := by
  classical
  have menu : Menu D M.overhead.toNat := by
    intro p hp cap qc
    have h8 := hp.div8
    have h9 := hp.div9
    rw [hG8] at h8
    rw [hG9] at h9
    have hW :
        ((W.ones 8).S * T7000 + M.overhead.toNat * ((W.ones 8).D + (W.ones 8).w) - 1) / ((W.ones 8).g + 1) ≤
        ((W.ones 8).S * T7000 + W.hi * ((W.ones 8).D + (W.ones 8).w) - 1) / ((W.ones 8).g + 1) :=
      Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW_hi) _) _)
    obtain ⟨ha,hband⟩ := anchor_info D
    rcases hband with ⟨hlo',hd,hw,hu,hm⟩ | ⟨hhi',hgt,hd,hw,hu,hm⟩
    · rw [decide_eq_false (not_lt.mpr hlo')] at qc
      obtain ⟨Vs,G,hc,hvals,hn,⟨U,V,he,hU,hV⟩,hv⟩ :=
        terminal_partner_lo M F hlo (by omega) (hP1_ne 8) (hP1_amb 8)
          (hP1_ne 9) (hP1_amb 9) hd hw hu ha (hW.trans hm) hp.ne hp.can hp.u hp.a h8 h9 qc
      subst G
      refine ⟨Vs,U,V,hc,hvals,hn,?_,hV,?_⟩
      · exact hU
      · intro γ hγ hmem
        rcases hv γ (hA hγ) (RingHom.mem_ker.mp hmem) with ⟨q,hq,hv⟩ | hv
        · exact Or.inl ⟨q,hq,RingHom.mem_ker.mpr hv⟩
        · exact Or.inr (RingHom.mem_ker.mpr hv)
    · rw [decide_eq_true hgt] at qc
      obtain ⟨Vs,G,hc,hvals,hn,⟨U,V,he,hU,hV⟩,hv⟩ :=
        terminal_partner_hi M F (by omega) hhi (hP1_ne 8) (hP1_amb 8)
          (hP1_ne 9) (hP1_amb 9) hd hw hu ha (hW.trans hm) hp.ne hp.can hp.u hp.a h8 h9 qc
      subst G
      refine ⟨Vs,U,V,hc,hvals,hn,?_,hV,?_⟩
      · exact hU
      · intro γ hγ hmem
        rcases hv γ (hA hγ) (RingHom.mem_ker.mp hmem) with ⟨q,hq,hv⟩ | hv
        · exact Or.inl ⟨q,hq,RingHom.mem_ker.mpr hv⟩
        · exact Or.inr (RingHom.mem_ker.mpr hv)
  refine ⟨⟨?_,?_⟩,menu⟩
  · intro p hp hn
    have reg : ¬((exactClass4 p).1.2.2.1 = 1 ∧
        ((exactClass4 p).1.2.2.2 = 2 ∧ (exactClass4 p).1.1 ≤ 11 ∨
         (exactClass4 p).1.2.2.2 = 3 ∧ 5 ≤ (exactClass4 p).1.1 ∧ (exactClass4 p).1.1 ≤ 11)) := by
      unfold exceptional bonus wideCase at hn
      omega
    obtain ⟨_,hband⟩ := anchor_info D
    rcases hband with ⟨ha,_⟩ | ⟨ha,hb,_⟩
    · have qi := Koala7000.Anchor25QCert.regular cov.ordinary (hi := false) (m := M.overhead.toNat)
        (by change 151 ≤ _; omega) (by change _ ≤ 2600; omega) reg
      obtain ⟨Vs,U,V,hc,hvals,huv,hU,hV,hvan⟩ :=
        menu p hp (Koala7000.Anchor25QCert.tierBankLo (exactClass4 p).1.1 (exactClass4 p).1.2.2.2 (exactClass4 p).1.2.2.1)
          (by rw [decide_eq_false (not_lt.mpr ha)]; exact qi)
      exact ⟨Vs,U,V,hc,hvals,huv,hasCap4_mono (bank_lo (exactClass4 p) ha) hU,hV,hvan⟩
    · obtain ⟨cap,qi,hc'⟩ := high_offer cov hb (by omega : 2601 ≤ M.overhead.toNat)
        (by omega) hW_hi (exactClass4 p) reg
      obtain ⟨Vs,U,V,hc,hvals,huv,hU,hV,hvan⟩ :=
        menu p hp cap (by rw [decide_eq_true hb];exact qi)
      exact ⟨Vs,U,V,hc,hvals,huv,hasCap4_mono hc' hU,hV,hvan⟩
  · intro q hn hcap
    rw [mul_comm 8]
    exact moving_value_count M F (by omega) Dpole hres (by unfold p7000; decide : 490 < p7000)
      hn hcap ((Finset.filter_subset _ _).trans hA)
      (fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2)

end
end Koala7000.Cascade26A
