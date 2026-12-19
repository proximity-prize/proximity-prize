import ProximityPrize.SubmissionLower.Transfer7029

/-! Reuse the later rows on subsets of the mark set. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7024
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 p7000)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (BankRow WindowCert)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024.Contact
open scoped Classical

noncomputable section

variable {A B : Finset K} {J : Marks} {W : WindowCert}

def startingPrice (W : WindowCert) (A : Finset K) (J : Marks) (P : Poly4) : Prop :=
  ∀ (V : WindowCert), V.lo = W.lo → V.hi = W.hi →
    ∀ B ⊆ A, ∀ D : Donors V B J, D.G 4 = P → ∀ f : Factors (D.G 4),
      (cheap f B J).card ≤ basicFee V ∧ staticPrices D f

structure Helper (r : BankRow) (m : ℕ) where
  q : Poly4
  ne : q ≠ 0
  cap : HasCap4 q (rowClass4 (coeffRow r m))

def Survives (m : ℕ) (q : Poly4) (A : Finset K) (J : Marks) : Prop :=
  ∀ γ ∈ A, ¬ jetZero m J q γ

def Fails (m : ℕ) (q : Poly4) (A : Finset K) (J : Marks) : Prop :=
  ∀ γ ∈ A, jetZero m J q γ

structure PassData (W : WindowCert) (A : Finset K) (J : Marks) where
  D : Donors (xPlan W) A J
  copy : D.G 5 = D.G 4
  oracle : Oracle D
  i : Helper W.skI W.mI
  t : Helper W.skT W.mT
  u : Helper W.skU W.mU
  initial : startingPrice W A J (D.G 4)
  priceI : startingPrice W A J i.q
  priceT : startingPrice W A J t.q
  cutI : ∀ B ⊆ A, Survives W.mI i.q B J → Estimates (pricing (xPlan W)) B J
  cutT : ∀ B ⊆ A, Survives W.mT t.q B J → Estimates (pricing (yPlan W)) B J
  cutU : ∀ B ⊆ A, Survives W.mU u.q B J → Estimates (pricing (uPlan W)) B J
  symT : ∀ B ⊆ A, Estimates (pricing (tPlan W)) B J
  symI : ∀ B ⊆ A, Estimates (pricing (iPlan W)) B J

def useHelper (D : Donors (xPlan W) A J) {r : BankRow} {m : ℕ}
    (a : Helper r m) (last : BankRow) (res : Bool) (hs : B ⊆ A)
    (hv : Fails m a.q B J) (hc : common (replaceFirst W (coeffRow r m) last res)) :
    Donors (replaceFirst W (coeffRow r m) last res) B J where
  G j := if j = 4 then a.q else D.G j
  ne j := by split <;> first | exact a.ne | exact D.ne _
  cap j := by
    change HasCap4 (if j = 4 then a.q else D.G j) (rowClass4 (if j = 4 then coeffRow r m else W.ones j))
    split <;> first | exact a.cap | exact D.cap _
  van j n hn γ hγ := by
    by_cases h : j = 4
    · rw [ite_eq_left h]
      simp only [replaceFirst, h, ↓reduceIte, coeffRow] at hn
      exact hv γ hγ n hn
    · rw [ite_eq_right h]
      simp only [replaceFirst, ite_eq_right h] at hn
      exact D.van j n hn γ (hs hγ)
  slope := (D.restrict hs).slope
  good := hc

lemma useHelper_first (D : Donors (xPlan W) A J) {r : BankRow} {m : ℕ}
    (a : Helper r m) (last : BankRow) (res : Bool) (hs : B ⊆ A)
    (hv : Fails m a.q B J) (hc : common (replaceFirst W (coeffRow r m) last res)) :
    (useHelper D a last res hs hv hc).G 4 = a.q := by simp only [useHelper, ↓reduceIte]

lemma useHelper_later (D : Donors (xPlan W) A J) {r : BankRow} {m : ℕ}
    (a : Helper r m) (last : BankRow) (res : Bool) (hs : B ⊆ A)
    (hv : Fails m a.q B J) (hc : common (replaceFirst W (coeffRow r m) last res)) (j : ℕ) :
    (useHelper D a last res hs hv hc).G (later j) = D.G (later j) := by
  simp only [useHelper, ite_eq_right (later_ne_four j)]

variable (a : PassData W A J) (f : Factors (a.D.G 4))

lemma initial_count (hs : B ⊆ A) (hv : Survives W.mI a.i.q B J)
    {e : Reserve} {E : Finset Poly4} (hc : checks (xPlan W) e)
    (he : E ⊆ through a.D f 5) (hl : leClass4 e.loss (volume E))
    (ho : ∀ p ∈ through a.D f 5, p ∉ E → ordinaryCert (xPlan W) A J p) :
    B.card ≤ cost (xPlan W) e + ∑ p ∈ E, (locus B J p).card := by
  let D := a.D.restrict hs
  have hk : through D f 5 = through a.D f 5 := through_restrict a.D hs f 5
  have hr : Reserved D f e E := ⟨he.trans (through_sub a.D f 5),hl⟩
  have hco : Continuation D f e E := by
    refine ⟨by rw [hk]; exact he, fun h => False.elim (Bool.false_ne_true h), ?_⟩
    intro p hp hn
    rw [hk] at hp
    exact ordinary_restrict hs rfl rfl (ho p hp hn) dvd_rfl dvd_rfl
  obtain ⟨hcheap,hfixed⟩ := a.initial (xPlan W) rfl rfl B hs D rfl f
  exact clean_count D f (a.cutI B hs hv) hcheap hfixed hr hco hc

/-- The middle pass receives a discount for a known divisor of the later
rows. It never removes that divisor from its first coefficient. -/
theorem middle_count (hs : B ⊆ A) (hi : Fails W.mI a.i.q B J)
    (ht : Survives W.mT a.t.q B J) (hrow : W.ones 4 = W.ones 5)
    (hcommon : common (yPlan W)) {e : Reserve} (hc : checks (yPlan W) e)
    (z : Poly4) (hz : z ≠ 0) (hzl : leClass4 e.loss (exactClass4 z))
    (hzp : ∀ j < 5, z ^ ((W.ones (later j)).g + 1) ∣ a.D.G (later j))
    (hzq : ∀ p, Irreducible p → p^(W.mI+1) ∣ a.i.q → ¬ p ∣ z)
    (ho : ∀ p ∈ through a.D f 5, ¬p ∣ z → ordinaryCert (xPlan W) A J p) :
    B.card ≤ cost (yPlan W) e := by
  let D : Donors (yPlan W) B J := useHelper a.D a.i W.skT true hs hi hcommon
  have hinit : D.G 4 = a.i.q := useHelper_first a.D a.i W.skT true hs hi hcommon
  have hlate : ∀ j, D.G (later j) = a.D.G (later j) := useHelper_later a.D a.i W.skT true hs hi hcommon
  obtain ⟨g⟩ := factors_exist (D.ne 4)
  have havoid : ∀ p ∈ heavy (yPlan W) g, ¬ p ∣ z := by
    intro p hp
    have hpow := full_pow D g hp
    rw [hinit] at hpow
    exact hzq p (g.irr _ (Finset.mem_filter.mp hp).1) hpow
  have hdisc : Discount D g e := by
    refine fun _ => ⟨z,hz,hzl,havoid,?_⟩
    intro j hj
    rw [later_same,hlate]
    exact hzp j hj
  have hco : Continuation D g e ∅ := by
    refine ⟨Finset.empty_subset _, hdisc, ?_⟩
    intro p hp _
    obtain ⟨q,hq,hpq,hqp⟩ := lift_survivor a.D D hrow a.copy hlate f g hp
    have hn : ¬q ∣ z := fun h => havoid p (through_sub D g _ hp) (hpq.trans h)
    exact ordinary_restrict hs rfl rfl (ho q hq hn) hqp hpq
  obtain ⟨hcheap,hfixed⟩ := a.priceI (yPlan W) rfl rfl B hs D hinit g
  have hbound := clean_count D g (a.cutT B hs ht) hcheap hfixed
    (reserved_empty D g (e := e) rfl) hco hc
  simpa only [Finset.sum_empty, add_zero] using hbound

theorem final_count (hs : B ⊆ A) (ht : Fails W.mT a.t.q B J)
    (hg : common (tPlan W)) (hc : slopeChecks (tPlan W) .plain) :
    B.card ≤ slopeCost (tPlan W) .plain := by
  let D : Donors (tPlan W) B J := useHelper a.D a.t W.h0 false hs ht hg
  have hinit : D.G 4 = a.t.q := useHelper_first a.D a.t W.h0 false hs ht hg
  obtain ⟨g⟩ := factors_exist (D.ne 4)
  obtain ⟨hcheap,hfixed⟩ := a.priceT (tPlan W) rfl rfl B hs D hinit g
  have hbound := clean_slope D g (a.symT B hs) hcheap hfixed
    (reserved_empty D g (e := .plain) rfl) hc
  simpa only [Finset.sum_empty, add_zero] using hbound

end
end Koala7024
