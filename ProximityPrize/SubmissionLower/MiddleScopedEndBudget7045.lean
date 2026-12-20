import ProximityPrize.SubmissionLower.EndPairProjectionTight7045
import ProximityPrize.SubmissionLower.ScopedMount7045
import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.BankWitness7039
import ProximityPrize.SubmissionLower.TerminalRowNine7045
import ProximityPrize.SubmissionLower.EndPairProjection7045
import ProximityPrize.SubmissionLower.EndTriad8Projection7045
import ProximityPrize.SubmissionLower.EndTriad9Projection7045
import ProximityPrize.SubmissionLower.EndTriad11Projection7045
import ProximityPrize.SubmissionLower.Packed7045Independent_38d210e68eeaeebc_0Bundle000

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset MvPolynomial
open K1 (K)
open Koala7000.Anchor25QCert Koala7000.Closing Koala7000.Cascade26A Koala7000.MiddleBanks
open Koala7000.IsolatedJet22J (Poly4 jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7024 Koala7024.Contact Projection

section
variable {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {A : Finset K} {W : WindowCert} {e : Reserve} {p : Poly4}
    {D : Donors (xPlan W) A (kernels M F)}

private lemma scoped_menu_settled_with (menu : Menu D M.overhead.toNat)
    (value : ∀ q, q ≠ 0 → HasCap4 q ((8,0,0,0),490) →
      (locus A (kernels M F) q).card ≤ 490 + 8 * Koala7000.IsolatedJet22J.p7000)
    (hp : Terminal D p) {cap : Ceiling}
    (ho : Quote (decide (2600 < W.hi)) M.overhead.toNat (exactClass4 p).1.1
      (exactClass4 p).1.2.2.2 (exactClass4 p).1.2.2.1 cap)
    (hEq : leClass4 (bankCap cap) (Reserve.plain.bank (xPlan W))) :
    ScopedSettled M F A W p := by
  classical
  obtain ⟨Vs,U,V,hc,hv,hnd,hU,hV,hvan⟩ := menu p hp _ ho
  have hb : (Vs.biUnion (locus A (kernels M F))).card ≤ 50000000000 := by
    by_cases ht : bonus (exactClass4 p) 5
    · rw [if_pos ht] at hc
      have per : ∀ q ∈ Vs, (locus A (kernels M F) q).card ≤
          490 + 8 * Koala7000.IsolatedJet22J.p7000 := by
        intro q hq
        exact value q (hv q hq).1 (hasCap4_mono
          (c1 := (((exactClass4 p).1.1,0,0,0),(exactClass4 p).2))
          ⟨⟨ht.2.2.trans (by decide),le_rfl,le_rfl,le_rfl⟩,hp.maxA⟩ (hv q hq).2)
      calc
        _ ≤ ∑ q ∈ Vs, (locus A (kernels M F) q).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ Vs, (490 + 8 * Koala7000.IsolatedJet22J.p7000) := Finset.sum_le_sum per
        _ = Vs.card * (490 + 8 * Koala7000.IsolatedJet22J.p7000) := Finset.sum_const_nat fun _ _ => rfl
        _ ≤ 2 * (490 + 8 * Koala7000.IsolatedJet22J.p7000) := Nat.mul_le_mul_right _ hc
        _ ≤ _ := by decide
    · rw [if_neg ht] at hc
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)]
      simp
  let L := Vs.biUnion (locus A (kernels M F))
  refine Or.inl ⟨A \ L, Finset.sdiff_subset, ?_, U,V,hnd,hasCap4_mono hEq hU,hasCap4_mono hp.bound hV,?_⟩
  · have h : A ⊆ A \ L ∪ L := by
      intro γ hγ
      by_cases h : γ ∈ L
      · exact mem_union.mpr (Or.inr h)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hγ,h⟩))
    exact ((card_le_card h).trans (card_union_le _ _)).trans (Nat.add_le_add_left hb _)
  intro γ hγ hj
  obtain ⟨hA,hL⟩ := Finset.mem_sdiff.mp hγ
  rcases hvan γ hA hj with ⟨q,hq,hj⟩|h
  · exact (hL (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hA,hj⟩⟩)).elim
  · exact h

private lemma scoped_menu_settled (menu : Menu D M.overhead.toNat)
    (value : ∀ q, q ≠ 0 → HasCap4 q ((8,0,0,0),490) →
      (locus A (kernels M F) q).card ≤ 490 + 8 * Koala7000.IsolatedJet22J.p7000)
    (hp : Terminal D p)
    (ho : handled (decide (2600 < W.hi)) M.overhead.toNat (exactClass4 p)) :
    ScopedSettled M F A W p := by
  refine scoped_menu_settled_with menu value hp ho ?_
  by_cases hw : W.hi ≤ 2600
  · have hb : decide (2600 < W.hi) = false := decide_eq_false (not_lt_of_ge hw)
    have hwin : (xPlan W).hi ≤ 2600 := hw
    rw [hb, Reserve.bank.eq_def, if_pos hwin]
    change leClass4 (bankCap (383,122,58,2350000))
      (if 1761 ≤ W.lo ∧ W.hi ≤ 2030 then bankCap (388,122,58,2350000)
       else bankCap (383,122,58,2350000))
    split_ifs <;> unfold leClass4 leCap4 <;> decide
  · have hb : decide (2600 < W.hi) = true := decide_eq_true (lt_of_not_ge hw)
    have hwin : ¬ (xPlan W).hi ≤ 2600 := hw
    rw [hb, Reserve.bank.eq_def, if_neg hwin]
    change leClass4 (bankCap (466,148,74,2350000))
      (bankCap (Reserve.highPlainCeiling W))
    unfold Reserve.highPlainCeiling Reserve.closingBank21 Reserve.closingBank22 Reserve.closingBank23
    split_ifs <;> unfold leClass4 leCap4 <;> decide

private lemma scoped_paid_settled {k : ℕ} (h : ScopedPayable M F A W e k)
    (hloss : leClass4 e.loss (exactClass4 p))
    (hcnt : (locus A (kernels M F) p).card ≤ k) : ScopedSettled M F A W p := by
  obtain ⟨ss,h1,h2,h3,h4⟩ := h
  exact Or.inr ⟨e,hloss,ss,h1,h2,h3,(Nat.add_le_add_left hcnt _).trans h4⟩

end

def ClosingProjected7045 (shape : Poly4 → ℕ → Prop) (lo hi fee : ℕ) : Prop :=
  ∀ {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
    {F : P1.FamilyAt 179002 M Γ} {p : Poly4} {a : ℕ},
    122 ≤ M.overhead → M.overhead ≤ 3439 →
    lo ≤ M.overhead.toNat → M.overhead.toNat ≤ hi →
    shape p a → p.degreeOf 3 = a → 1 ≤ a → a ≤ 490 →
    ∀ {T : Finset K}, T ⊆ Γ →
    (∀ γ ∈ T, MvPolynomial.eval (jetPoint M F γ) p = 0) →
    T.card ≤ fee

theorem scoped_end_settle_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7000 M Γ} {A : Finset K} {W : WindowCert}
    {D : Donors (xPlan W) A (kernels M F)} {p : Poly4}
    {pairCharge triCharge nineCharge longCharge : ℕ}
    (wl : 3201 ≤ W.lo) (wh : W.hi ≤ 3439)
    (seed : (W.ones 9).A / ((W.ones 9).g + 1) ≤ 490)
    (pairFee : scopedFeasible W (.custom 2 1 2) pairCharge)
    (triFee : scopedFeasible W (.custom 5 2 3) triCharge)
    (nineFee : scopedFeasible W (.custom 9 2 3) nineCharge)
    (longFee : scopedFeasible W (.custom 10 2 3) longCharge)
    (projectPair : ClosingProjected7045 (fun p a => Pencil p 8 a) W.lo W.hi pairCharge)
    (projectTri : ClosingProjected7045 (fun p a => Triad p 8 a) W.lo W.hi triCharge)
    (projectNine : ClosingProjected7045 (fun p a => Triad p 9 a) W.lo W.hi nineCharge)
    (projectLong : ClosingProjected7045 (fun p a => Triad p 11 a) W.lo W.hi longCharge)
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : W.lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ W.hi) (hs : A ⊆ Γ)
    (menu : Menu D M.overhead.toNat)
    (value : ∀ q, q ≠ 0 → HasCap4 q ((8,0,0,0),490) →
      (locus A (kernels M F) q).card ≤ 490 + 8 * Koala7000.IsolatedJet22J.p7000)
    (paid : ∀ {e k}, scopedFeasible W e k → ScopedPayable M F A W e k)
    (hi : Irreducible p) (hp : Terminal D p) (he : exceptional (exactClass4 p)) :
    ScopedSettled M F A W p := by
  classical
  have ml := wl.trans hl
  have mh := hh.trans wh
  have hc := chamber4_exactClass4 p
  unfold Chamber4 at hc
  unfold exceptional bonus wideCase at he
  have hu : (exactClass4 p).1.2.2.1 = 1 := by omega
  have ha := hp.a
  have hm : (exactClass4 p).2 ≤ 490 := hp.rowNineSeed7045.trans seed
  have hz : p.degreeOf 2 = 1 := by rw [degreeOf_eq_sup]; exact hu
  have hA : locus A (kernels M F) p ⊆ Γ := (Finset.filter_subset _ _).trans hs
  have hv : ∀ γ ∈ locus A (kernels M F) p, MvPolynomial.eval (jetPoint M F γ) p = 0 :=
    fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2
  by_cases pair : (exactClass4 p).1.2.2.2 = 2 ∧ 2 ≤ (exactClass4 p).1.1 ∧ (exactClass4 p).1.1 ≤ 8
  · obtain ⟨hr, _, hd⟩ := pair
    have pencil : Pencil p 8 (exactClass4 p).2 := by
      refine ⟨hi, hz, hasCap4_mono ?_ (hasCap4_exactClass4 p), by decide⟩
      refine ⟨⟨hd, ?_, hu.le, hr.le⟩, le_rfl⟩
      change (exactClass4 p).1.2.1 ≤ 2
      omega
    refine scoped_paid_settled (paid pairFee) ?_ ?_
    · simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact projectPair hlo hhi hl hh pencil rfl ha hm hA hv
  by_cases triad : (exactClass4 p).1.2.2.2 = 3
  · have lift (d : ℕ) (hd : (exactClass4 p).1.1 ≤ d) : Triad p d (exactClass4 p).2 := by
      refine ⟨⟨hi, hz, hasCap4_mono ?_ (hasCap4_exactClass4 p), by omega⟩, triad⟩
      refine ⟨⟨hd, ?_, hu.le, triad.le⟩, le_rfl⟩
      change (exactClass4 p).1.2.1 ≤ 3
      omega
    by_cases short : (exactClass4 p).1.1 ≤ 8
    · refine scoped_paid_settled (paid triFee) ?_ ?_
      · simp only [Reserve.loss, leClass4, leCap4]
        omega
      · exact projectTri hlo hhi hl hh (lift _ short) rfl ha hm hA hv
    by_cases nine : (exactClass4 p).1.1 ≤ 9
    · refine scoped_paid_settled (paid nineFee) ?_ ?_
      · simp only [Reserve.loss, leClass4, leCap4]
        omega
      · exact projectNine hlo hhi hl hh (lift _ nine) rfl ha hm hA hv
    · refine scoped_paid_settled (paid longFee) ?_ ?_
      · simp only [Reserve.loss, leClass4, leCap4]
        omega
      · exact projectLong hlo hhi hl hh (lift _ (by omega)) rfl ha hm hA hv
  have hr : (exactClass4 p).1.2.2.2 = 2 := by omega
  apply scoped_menu_settled menu value hp
  unfold handled
  have large : 2600 < W.hi := by omega
  rw [decide_eq_true large, hu, hr]
  by_cases tiny : (exactClass4 p).1.1 = 1
  · rw [tiny]
    exact Upper3201DirectQuotes7045.d1r2h1Quote ml mh
  · exact Upper3201DirectQuotes7045.quote ml mh (by omega) (by omega)

theorem scoped_end_budget_7045 {W : WindowCert} {pairCharge triCharge nineCharge longCharge : ℕ}
    (wl : 3201 ≤ W.lo) (wh : W.hi ≤ 3439)
    (sizes : sizeOK W ∧ W.ones 4 = W.ones 5 ∧ common (xPlan W) ∧ W.h0.A ≤ 25000)
    (seed : (W.ones 9).A / ((W.ones 9).g + 1) ≤ 490)
    (plain : scopedFeasible W .plain 50000000000)
    (pairFee : scopedFeasible W (.custom 2 1 2) pairCharge)
    (triFee : scopedFeasible W (.custom 5 2 3) triCharge)
    (nineFee : scopedFeasible W (.custom 9 2 3) nineCharge)
    (longFee : scopedFeasible W (.custom 10 2 3) longCharge)
    (projectPair : ClosingProjected7045 (fun p a => Pencil p 8 a) W.lo W.hi pairCharge)
    (projectTri : ClosingProjected7045 (fun p a => Triad p 8 a) W.lo W.hi triCharge)
    (projectNine : ClosingProjected7045 (fun p a => Triad p 9 a) W.lo W.hi nineCharge)
    (projectLong : ClosingProjected7045 (fun p a => Triad p 11 a) W.lo W.hi longCharge) :
    ScopedBudget39 W := by
  refine ⟨sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2, plain, ?_⟩
  intro u del M Γ F A D hlo hhi hl hh hs b p hi hp _ he
  exact scoped_end_settle_7045 wl wh seed pairFee triFee nineFee longFee projectPair projectTri
    projectNine projectLong hlo hhi hl hh hs b.menu b.init.oracle.value b.paid hi hp he

#print axioms scoped_end_budget_7045

end Koala7039
