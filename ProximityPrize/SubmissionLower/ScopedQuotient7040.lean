import ProximityPrize.SubmissionLower.QuotientOracle7024

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 56000

namespace Koala7000.Cascade26A

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14_1 (PoleData MarkResidues)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (p7000 Poly4 jetPoint)
open Koala7014.Bezout4Cap (Class4 HasCap4)
open Koala7000.Bezout3Cap (sourceToPoly4 pointKer4)
open Koala7000.StaticDiff (T7000 b7000 moving_value_count)
open Koala7000.MiddleBanks (WindowCert)
open Koala7000.Anchor25QCert (Ceiling QuoteWithin quoteWithin_of_quote)
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact

noncomputable section

/-- A terminal factor's actual caps are available after dividing rows eight and nine. -/
def LocalQuote (W : WindowCert) (m : ℕ) (x : Class4) (cap : Ceiling) : Prop :=
  ∀ H ≤ rowEightSupport W,
    x.1.1 ≤ (W.ones 8).D / ((W.ones 8).g + 1) →
    x.1.2.2.2 ≤ (W.ones 8).w / ((W.ones 8).g + 1) →
    x.1.2.2.1 ≤ (W.ones 8).u / ((W.ones 8).g + 1) →
    QuoteWithin (decide (2600 < W.hi)) m x.1.1 x.1.2.2.2 x.1.2.2.1 H cap

/-- The extended menu accepts the checked legacy offer or a locally bounded quote. -/
def ScopedMenu {W : WindowCert} {A : Finset K} {J : Marks}
    (D : Donors W A J) (m : ℕ) : Prop :=
  ∀ p, Terminal D p → ∀ cap : Ceiling,
    MenuQuote W m (exactClass4 p) cap ∨ LocalQuote W m (exactClass4 p) cap →
    ∃ (Vs : Finset Poly4) (U V : Poly4),
      Vs.card ≤ (if bonus (exactClass4 p) 5 then 2 else 0) ∧
      (∀ q ∈ Vs, q ≠ 0 ∧ HasCap4 q (((exactClass4 p).1.1,0,0,0),(exactClass4 p).2)) ∧
      ¬p ∣ U*V ∧ HasCap4 U (bankCap cap) ∧ HasCap4 V (exactClass4 p) ∧
      ∀ γ ∈ A, p ∈ J γ → (∃ q ∈ Vs, q ∈ J γ) ∨ U*V ∈ J γ

theorem ScopedMenu.toMenu {W : WindowCert} {A : Finset K} {J : Marks} {D : Donors W A J}
    {m : ℕ} (menu : ScopedMenu D m) : Menu D m :=
  fun p hp cap hcap => menu p hp cap (Or.inl hcap)

theorem scoped_quotient_menu {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 349 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (W : WindowCert) (hW_lo : W.lo ≤ M.overhead.toNat) (hW_hi : M.overhead.toNat ≤ W.hi)
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := W.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    {A : Finset K} (hA : A ⊆ Γ) (D : Donors W A (fun γ => pointKer4 (jetPoint M F γ)))
    (hG8 : D.G 8 = sourceToPoly4 (P1 8)) (hG9 : D.G 9 = sourceToPoly4 (P1 9)) :
    ScopedMenu D M.overhead.toNat := by
  classical
  intro p hp cap offer
  have h8 := hp.div8
  have h9 := hp.div9
  rw [hG8] at h8
  rw [hG9] at h9
  have hW :
      ((W.ones 8).S * T7000 + M.overhead.toNat * ((W.ones 8).D + (W.ones 8).w) - 1) / ((W.ones 8).g + 1) ≤
      rowEightSupport W :=
    Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW_hi) _) _)
  obtain ⟨ha,hband⟩ := anchor_info D
  rcases hband with ⟨hlo',hd,hw,hu,hm⟩ | ⟨hhi',hgt,hd,hw,hu,hm⟩
  · have quoteLow : ∀ H ≤ rowEightSupport W,
        (exactClass4 p).1.1 ≤ (W.ones 8).D / ((W.ones 8).g + 1) →
        (exactClass4 p).1.2.2.2 ≤ (W.ones 8).w / ((W.ones 8).g + 1) →
        (exactClass4 p).1.2.2.1 ≤ (W.ones 8).u / ((W.ones 8).g + 1) →
        QuoteWithin false M.overhead.toNat (exactClass4 p).1.1
          (exactClass4 p).1.2.2.2 (exactClass4 p).1.2.2.1 H cap := by
      intro H hH hdegree hrank hlayer
      rcases offer with (hc | ⟨hEarly,rfl⟩) | hLocal
      · rw [decide_eq_false (not_lt.mpr hlo')] at hc
        exact quoteWithin_of_quote (hH.trans hm) hc
      · exact hEarly.covers (by omega) hW_lo hW_hi hH hrank hlayer
      · simpa only [decide_eq_false (not_lt.mpr hlo')] using hLocal H hH hdegree hrank hlayer
    obtain ⟨Vs,G,hc,hvals,hn,⟨U,V,he,hU,hV⟩,hv⟩ :=
      terminal_partner_lo_scoped M F hlo (by omega) (hP1_ne 8) (hP1_amb 8)
        (hP1_ne 9) (hP1_amb 9) hd hw hu ha hW hp.ne hp.can hp.u hp.a h8 h9 quoteLow
    subst G
    refine ⟨Vs,U,V,hc,hvals,hn,hU,hV,?_⟩
    intro γ hγ hmem
    rcases hv γ (hA hγ) (RingHom.mem_ker.mp hmem) with ⟨q,hq,hv⟩ | hv
    · exact Or.inl ⟨q,hq,RingHom.mem_ker.mpr hv⟩
    · exact Or.inr (RingHom.mem_ker.mpr hv)
  · have quoteHigh : ∀ H ≤ rowEightSupport W,
        (exactClass4 p).1.1 ≤ (W.ones 8).D / ((W.ones 8).g + 1) →
        (exactClass4 p).1.2.2.2 ≤ (W.ones 8).w / ((W.ones 8).g + 1) →
        (exactClass4 p).1.2.2.1 ≤ (W.ones 8).u / ((W.ones 8).g + 1) →
        QuoteWithin true M.overhead.toNat (exactClass4 p).1.1
          (exactClass4 p).1.2.2.2 (exactClass4 p).1.2.2.1 H cap := by
      intro H hH hdegree hrank hlayer
      rcases offer with (hc | ⟨hEarly,_⟩) | hLocal
      · rw [decide_eq_true hgt] at hc
        exact quoteWithin_of_quote (hH.trans hm) hc
      · exact False.elim ((not_le_of_gt hgt) hEarly.separated)
      · simpa only [decide_eq_true hgt] using hLocal H hH hdegree hrank hlayer
    obtain ⟨Vs,G,hc,hvals,hn,⟨U,V,he,hU,hV⟩,hv⟩ :=
      terminal_partner_hi_scoped M F (by omega) hhi (hP1_ne 8) (hP1_amb 8)
        (hP1_ne 9) (hP1_amb 9) hd hw hu ha hW hp.ne hp.can hp.u hp.a h8 h9 quoteHigh
    subst G
    refine ⟨Vs,U,V,hc,hvals,hn,hU,hV,?_⟩
    intro γ hγ hmem
    rcases hv γ (hA hγ) (RingHom.mem_ker.mp hmem) with ⟨q,hq,hv⟩ | hv
    · exact Or.inl ⟨q,hq,RingHom.mem_ker.mpr hv⟩
    · exact Or.inr (RingHom.mem_ker.mpr hv)

def scopedPlainCeiling (W : WindowCert) : Ceiling :=
  if W.hi ≤ 2600 then (323, 109, 54, 4200000) else highPlainCeiling W

theorem scoped_regular_oracle {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 349 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (W : WindowCert) (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    {A : Finset K} (hA : A ⊆ Γ) (D : Donors W A (fun γ => pointKer4 (jetPoint M F γ)))
    (menu : ScopedMenu D M.overhead.toNat)
    (regular : ∀ x, ¬exceptional x → LocalQuote W M.overhead.toNat x (scopedPlainCeiling W)) :
    Oracle D := by
  classical
  refine ⟨?_,?_⟩
  · intro p hp hn
    obtain ⟨Vs,U,V,hc,hvals,huv,hU,hV,hvan⟩ :=
      menu p hp (scopedPlainCeiling W) (Or.inr (regular (exactClass4 p) hn))
    have ht : tier (exactClass4 p) = .plain := by
      have nw : ¬wideCase (exactClass4 p) := fun h => hn (Or.inr h)
      have nb : ¬bonus (exactClass4 p) 7 := fun h => hn (Or.inl h)
      unfold tier
      unfold bonus at nb
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg nw]
    have hbank : Reserve.plain.bank W = bankCap (scopedPlainCeiling W) := by
      by_cases hb : W.hi ≤ 2600 <;> simp [Reserve.bank, scopedPlainCeiling, hb]
    rw [ht, hbank]
    exact ⟨Vs,U,V,hc,hvals,huv,hU,hV,hvan⟩
  · intro q hn hcap
    rw [mul_comm 8]
    exact moving_value_count M F (by omega) Dpole hres (by unfold p7000; decide : 398 < p7000)
      hn hcap ((Finset.filter_subset _ _).trans hA)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)

#print axioms scoped_quotient_menu
#print axioms scoped_regular_oracle

end
end Koala7000.Cascade26A
