import ProximityPrize.SubmissionLower.W23PaidShapes7045
import ProximityPrize.SubmissionLower.MiddleDimensions7045W23
import ProximityPrize.SubmissionLower.MiddleScopedEndBudget7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039

open Finset MvPolynomial
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 jetPoint)
open Koala7000.MiddleBanks (win704523)
open Koala7000.StaticDiff (T7000)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7000.Anchor25QCert Koala7000.Cascade26A Koala7024 Koala7024.Contact
open Projection
open scoped Classical BigOperators

noncomputable section

def W23WideQuote : Prop :=
  ∀ {m d h : ℕ}, 3350 ≤ m → m ≤ 3439 → 11 ≤ d → d ≤ 12 → 1 ≤ h → h ≤ 2 →
    Quote true m d 4 h (560,179,88,6000000)

section
variable {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
  {F : P1.FamilyAt T7000 M Γ} {A : Finset K}
  {D : Donors (xPlan win704523) A (kernels M F)}

private theorem large_pencil_ordinary (menu : Menu D M.overhead.toNat)
    (ml : 3350 ≤ M.overhead.toNat) (mh : M.overhead.toNat ≤ 3439)
    {p : Poly4} (hp : Terminal D p) (deferred : closingDeferred (exactClass4 p))
    (hr : (exactClass4 p).1.2.2.2 = 2) (hd : 9 ≤ (exactClass4 p).1.1) :
    ordinaryCert (xPlan win704523) A (kernels M F) p := by
  have hh : (exactClass4 p).1.2.2.1 = 1 := by
    unfold closingDeferred exceptional bonus wideCase patch at deferred
    omega
  have hD : (exactClass4 p).1.1 ≤ 11 := by
    unfold closingDeferred exceptional bonus wideCase patch at deferred
    omega
  have quote := Upper3201DirectQuotes7045.quote (by omega : 3201 ≤ M.overhead.toNat) mh hd hD
  have hquote : Quote (decide (2600 < (xPlan win704523).hi)) M.overhead.toNat
      (exactClass4 p).1.1 (exactClass4 p).1.2.2.2 (exactClass4 p).1.2.2.1 (466,148,74,2350000) := by
    rw [show decide (2600 < (xPlan win704523).hi) = true by decide, hr, hh]
    exact quote
  obtain ⟨Vs,U,V,hc,_,hn,hU,hV,hvan⟩ := menu p hp _ hquote
  have hbonus : ¬bonus (exactClass4 p) 5 := by unfold bonus; omega
  rw [ite_eq_right hbonus] at hc
  have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
  have hbank : leClass4 (bankCap (466,148,74,2350000)) (Reserve.plain.bank (xPlan win704523)) := by
    unfold leClass4 leCap4
    decide +kernel
  refine ⟨U,V,hn,hasCap4_mono hbank hU,hasCap4_mono hp.bound hV,?_⟩
  intro γ hγ hv
  rcases hvan γ hγ hv with ⟨q,hq,_⟩ | right
  · rw [hempty] at hq
    exact (Finset.notMem_empty _ hq).elim
  · exact right

def W23StageSource (F : P1.FamilyAt T7000 M Γ) (A : Finset K) : Prop :=
  ∀ ss, (∀ s ∈ ss, scopedReady win704523 s) → ScopedPackage M F A win704523 ss

theorem w23_omission_dispatch
    (start : OmissionStart D) (menu : Menu D M.overhead.toNat) (pack : W23StageSource F A)
    (jointNumeric : ∃ ss, (∀ s ∈ ss, scopedReady win704523 s) ∧
      scopedListOK win704523 .plain win704523.skI.A ss ∧
      jointSingletonChecks win704523 w23JointLow w23JointX w23JointY w23JointX ss ∧
      singletonGuards (pricing (xPlan win704523)) w23JointX w23JointY w23JointX ∧
      checks (xPlan win704523) (.custom 11 2 4) ∧
      jointSingletonTotal win704523 (.custom 11 2 4) w23JointLow w23JointX w23JointY w23JointX ss ≤ middleCap)
    (pairNumeric : scopedFeasible win704523 (.custom 11 2 4) 27760000000000000)
    (hA : A ⊆ Γ) (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (ml : 3350 ≤ M.overhead.toNat) (mh : M.overhead.toNat ≤ 3439)
    (wideQuote : W23WideQuote)
    (projectPair : ClosingProjected7045 (fun p a => Pencil p 8 a) 3350 3439 13880000000000000)
    (narrow : ∀ p, Terminal D p → ¬closingDeferred (exactClass4 p) →
      ordinaryCert (xPlan win704523) A (kernels M F) p)
    (old : ∀ p, Irreducible p → Terminal D p →
      ¬ordinaryCert (xPlan win704523) A (kernels M F) p → exceptional (exactClass4 p) →
      ScopedSettled M F A win704523 p)
    (g : Factors (D.G 4)) (E : Finset Poly4) (hE : E ⊆ through D g 5) (hne : E.Nonempty)
    (card : E.card ≤ 2) (bad : ∀ p ∈ E, ¬ordinaryCert (xPlan win704523) A (kernels M F) p)
    (good : ∀ p ∈ through D g 5, p ∉ E → ordinaryCert (xPlan win704523) A (kernels M F) p)
    (product : closingDeferred (exactClass4 (∏ p ∈ E, p))) :
    OmissionSettled M F A win704523 E ∨ staticPrice win704523 + A.card ≤ middleCap := by
  classical
  have hpMember : ∀ p ∈ E, Terminal D p := fun p hp => terminal_of_mem D g (hE hp)
  have hiMember : ∀ p ∈ E, Irreducible p := fun p hp => g.irr p (through_f D g 5 (hE hp))
  have hdMember : ∀ p ∈ E, closingDeferred (exactClass4 p) := by
    intro p hp
    by_contra hn
    exact bad p hp (narrow p (hpMember p hp) hn)
  have hcard : E.card = 1 ∨ E.card = 2 := by
    have := Finset.card_pos.mpr hne
    omega
  rcases hcard with one | two
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp one
    have hpE : p ∈ ({p} : Finset Poly4) := Finset.mem_singleton_self p
    have hp := hpMember p hpE
    have hi := hiMember p hpE
    have hd := hdMember p hpE
    rcases hd with exc | ⟨patchShape,minDegree⟩
    · apply Or.inl
      rcases old p hi hp (bad p hpE) exc with ⟨B,hB,hc,cert⟩ | ⟨e,hr,pay⟩
      · exact Or.inl ⟨B,hB,hc,fun q hq => (Finset.mem_singleton.mp hq).symm ▸ cert⟩
      · exact Or.inr ⟨e,by simpa only [Finset.prod_singleton] using hr,
          by simpa only [Finset.prod_singleton] using pay⟩
    · apply Or.inr
      obtain ⟨low,high⟩ := w23_patch_classes hp patchShape minDegree
      have rank : (exactClass4 p).1.2.2.2 = 4 := patchShape.1
      have maxDegree : (exactClass4 p).1.1 ≤ 12 := by unfold patch at patchShape; omega
      have maxLayer : (exactClass4 p).1.2.2.1 ≤ 2 := by unfold patch at patchShape; omega
      have quote := wideQuote ml mh minDegree maxDegree hp.u maxLayer
      have hquote : Quote (decide (2600 < (xPlan win704523).hi)) M.overhead.toNat
          (exactClass4 p).1.1 (exactClass4 p).1.2.2.2 (exactClass4 p).1.2.2.1
          (560,179,88,6000000) := by
        rw [show decide (2600 < (xPlan win704523).hi) = true by decide, rank]
        exact quote
      obtain ⟨Vs,U,V,hVcard,_,nd,hU,hV,hvan⟩ := menu p hp _ hquote
      have hbonus : ¬bonus (exactClass4 p) 5 := by unfold bonus; omega
      rw [ite_eq_right hbonus] at hVcard
      have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hVcard)
      have on : ∀ γ ∈ A, p ∈ kernels M F γ → U * V ∈ kernels M F γ := by
        intro γ hγ hhit
        rcases hvan γ hγ hhit with ⟨q,hq,_⟩ | right
        · rw [hempty] at hq
          exact (Finset.notMem_empty _ hq).elim
        · exact right
      have hwide : JointWide F A p U V w23JointLow w23JointX w23JointY w23JointX :=
        ⟨hi,nd,by unfold Chamber4; decide,by unfold Chamber4; decide,by unfold Chamber4; decide,
          low,high,hU,hasCap4_mono high hV,on⟩
      obtain ⟨ss,ready,ok,hc,headCheck,reserveCheck,pay⟩ := jointNumeric
      have other : ∀ q ∈ through D g 5, q ≠ p → ordinaryCert (xPlan win704523) A (kernels M F) q :=
        fun q hq hn => good q hq (by simpa using hn)
      have actual := scopedJointSingleton (e := .custom 11 2 4) start hwide other (hE hpE) low (pack ss ready) ok hc
        headCheck reserveCheck (by unfold Chamber4; decide) (by decide)
      exact actual.trans pay
  · obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp two
    have hpE : p ∈ ({p,q} : Finset Poly4) := by simp
    have hqE : q ∈ ({p,q} : Finset Poly4) := by simp
    have hp := hpMember p hpE
    have hq := hpMember q hqE
    have small (r : Poly4) (hr : r ∈ ({p,q} : Finset Poly4))
        (rank : (exactClass4 r).1.2.2.2 = 2) : (exactClass4 r).1.1 ≤ 8 := by
      by_contra tooLarge
      exact bad r hr (large_pencil_ordinary menu ml mh (hpMember r hr) (hdMember r hr) rank (by omega))
    have shapeProduct : closingDeferred (exactClass4 (p * q)) := by
      simpa [Finset.prod_insert, hpq] using product
    obtain ⟨ps,qs,loss⟩ := w23_pair_shapes hp hq (hiMember p hpE) (hiMember q hqE)
      (hdMember p hpE) (hdMember q hqE) shapeProduct (small p hpE) (small q hqE)
    have invoice (r : Poly4) (hr : Terminal D r) (shape : Pencil r 8 (exactClass4 r).2) :
        (locus A (kernels M F) r).card ≤ 13880000000000000 :=
      projectPair hlo hhi ml mh shape rfl hr.a hr.maxA ((Finset.filter_subset _ _).trans hA)
        (fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2)
    have count := w23_pair_locus_bound (invoice p hp ps) (invoice q hq qs)
    obtain ⟨ss,ready,ok,hc,pay⟩ := pairNumeric
    refine Or.inl (Or.inr ⟨.custom 11 2 4, ?_,ss,pack ss ready,ok,hc,?_⟩)
    · simpa [Finset.prod_insert,hpq] using loss
    · refine (Nat.add_le_add_left ?_ _).trans pay
      simpa [Finset.prod_insert,hpq] using count

end

end

#print axioms w23_omission_dispatch

end Koala7039
