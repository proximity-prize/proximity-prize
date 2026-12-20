import ProximityPrize.SubmissionLower.Transfer7029

/-! Charge arbitrary subsets off a reserved prime, using any number of replacement first rows. -/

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


variable {σ : Share} {e : Reserve} {C : Finset K}

lemma no_bill {p : Poly4} (avoid : ∀ γ ∈ B, p ∉ J γ) : σ.bill (locus B J p) = 0 := by
  have hem : locus B J p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro γ h
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp h
    exact avoid γ hb he
  rw [hem, Share.bill_empty]

structure ChainBase (D : Donors (xPlan W) A J) (f : Factors (D.G 4))
    (e : Reserve) (C : Finset K) : Prop where
  copy : D.G 5 = D.G 4
  rows : W.ones 4 = W.ones 5
  sub : C ⊆ A
  initial : startingPrice W A J (D.G 4)
  subStatic : staticSubPrices W A J (D.G 4)
  saved : ∃ E ⊆ through D f 5, leClass4 e.loss (volume E) ∧
    (∀ γ ∈ C, ∀ p ∈ E, p ∉ J γ) ∧
    ∀ p ∈ through D f 5, p ∉ E → ordinaryCert (xPlan W) C J p
  laterCredit : ∃ z : Poly4, z ≠ 0 ∧ leClass4 e.loss (exactClass4 z) ∧
    (∀ p, Irreducible p → p ∣ z → 1 ≤ (exactClass4 p).1.2.2.1) ∧
    (∀ γ ∈ C, z ∉ J γ) ∧
    (∀ j < 5, z ^ ((W.ones (later j)).g+1) ∣ D.G (later j)) ∧
    ∀ p ∈ through D f 5, ¬p ∣ z → ordinaryCert (xPlan W) C J p

variable {D : Donors (xPlan W) A J} {f : Factors (D.G 4)}
variable (baseC : ChainBase D f e C)
include baseC in
lemma initial_charge (h : Estimates σ (pricing (xPlan W)) C J)
    (hc : checks (xPlan W) e) : σ.bill C ≤ cost (xPlan W) e := by
  obtain ⟨E,he,hl,hout,ho⟩ := baseC.saved
  let T := D.restrict baseC.sub
  have hk : through T f 5 = through D f 5 := through_restrict D baseC.sub f 5
  have hr : Reserved T f e E := ⟨he.trans (through_sub D f 5),hl⟩
  have hco : Continuation T f e E := by
    refine ⟨by rw [hk]; exact he, fun x => False.elim (Bool.false_ne_true x), ?_⟩
    intro p hp hn
    rw [hk] at hp
    exact ho p hp hn
  obtain ⟨hch,hfi⟩ := baseC.initial (xPlan W) rfl rfl C baseC.sub T rfl f
  have b := clean_count T f h hch hfi hr hco hc
  rw [Finset.sum_eq_zero (fun p hp => no_bill (σ := σ) (fun γ hγ => hout γ hγ p hp)),add_zero] at b
  exact b

include baseC in
lemma initial_charge_at {R : Pricing} {Q vm : Class4}
    (hsub : B ⊆ C) (h : Estimates σ R B J)
    (hdepth : R.depth = depth (xPlan W)) (hA0 : (W.ones 0).A < p7000)
    (hnodiv : ∀ γ ∈ B, ∀ p ∈ fixedDiv f (D.G 0), p ∉ J γ)
    (hvm : ∀ E, E ⊆ through D f 5 → leClass4 e.loss (volume E) →
      leClass4 (allocatedMov f (xPlan W) E (D.G 0)) vm)
    (hc : CellChecks (xPlan W) e R Q vm) :
    σ.bill B ≤ movCostAt (xPlan W) e R Q vm := by
  obtain ⟨E, he, hl, hout, ho⟩ := baseC.saved
  let T := D.restrict (hsub.trans baseC.sub)
  have hk : through T f 5 = through D f 5 := through_restrict D (hsub.trans baseC.sub) f 5
  have hr : Reserved T f e E := ⟨he.trans (through_sub D f 5), hl⟩
  have hco : Continuation T f e E := by
    refine ⟨by rw [hk]; exact he, fun x => False.elim (Bool.false_ne_true x), ?_⟩
    intro p hp hn
    rw [hk] at hp
    exact ordinary_restrict hsub rfl rfl (ho p hp hn) dvd_rfl dvd_rfl
  obtain ⟨hch, _⟩ := baseC.initial (xPlan W) rfl rfl B (hsub.trans baseC.sub) T rfl f
  have b := clean_count_at T f h hdepth hA0 hch hr hco (hvm E he hl) hnodiv hc
  rw [Finset.sum_eq_zero (fun p hp => no_bill (σ := σ) (fun γ hγ => hout γ (hsub hγ) p hp)), add_zero] at b
  exact b

lemma persist_all {V : WindowCert} (T : Donors V B J) (g : Factors (T.G 4))
    {p : Poly4} (hp : p ∈ heavy V g) (hu : 1 ≤ (exactClass4 p).1.2.2.1)
    (hm : ∀ j < 5, p ^ ((V.ones (later j)).g+1) ∣ T.G (later j)) :
    p ∈ through T g 5 := by
  suffices ∀ j ≤ 5, p ∈ through T g j from this 5 le_rfl
  intro j
  induction j with
  | zero => exact fun _ => hp
  | succ j ih =>
    intro hj
    rw [through]
    refine Finset.mem_filter.mpr ⟨ih (by omega),hu,fun i hi => ?_⟩
    obtain ⟨r,hr⟩ := hm j hj
    rw [hr, hasseZ4_mul]
    refine Finset.dvd_sum fun ab hab => dvd_mul_of_dvd_left ?_ _
    have he := Finset.mem_antidiagonal.mp hab
    exact (hasseZ4_pow_mod p _).1 ab.1 (by omega)

include baseC in
lemma further_charge {r last : BankRow} {m : ℕ}
    (a : Helper r m) (hs : B ⊆ C) (hv : Fails m a.q B J)
    (feeA : startingPrice W A J a.q)
    (h : Estimates σ (pricing (replaceFirst W (coeffRow r m) last true)) B J)
    (hcommon : common (replaceFirst W (coeffRow r m) last true))
    (hc : checks (replaceFirst W (coeffRow r m) last true) e) :
    σ.bill B ≤ cost (replaceFirst W (coeffRow r m) last true) e := by
  obtain ⟨z,hz,hzl,hzu,hout,hzp,ho⟩ := baseC.laterCredit
  let V := replaceFirst W (coeffRow r m) last true
  have sub := hs.trans baseC.sub
  let T : Donors V B J := useHelper D a last true sub hv hcommon
  have hinit : T.G 4 = a.q := useHelper_first D a last true sub hv hcommon
  have hlate : ∀ j, T.G (later j) = D.G (later j) := useHelper_later D a last true sub hv hcommon
  obtain ⟨g⟩ := factors_exist (T.ne 4)
  let E := (heavy V g).filter (fun p => p ∣ z)
  have hpow : ∀ j < 5, z ^ ((V.ones (later j)).g+1) ∣ T.G (later j) := by
    intro j hj
    simp only [V, later_same,hlate]
    exact hzp j hj
  have he : E ⊆ through T g 5 := by
    intro p hp
    obtain ⟨ha,hd⟩ := Finset.mem_filter.mp hp
    have irr := g.irr p (Finset.mem_filter.mp ha).1
    exact persist_all T g ha (hzu p irr hd) (fun j hj => (pow_dvd_pow_of_dvd hd _).trans (hpow j hj))
  have hco : Continuation T g e E := by
    refine ⟨he,fun _ => ⟨z,hz,hzl,fun _ hp hn hd => hn (Finset.mem_filter.mpr ⟨hp,hd⟩),hpow⟩,?_⟩
    intro p hp hn
    obtain ⟨q,hq,hpq,hqp⟩ := lift_survivor D T baseC.rows baseC.copy hlate f g hp
    have hnq : ¬q ∣ z := fun hd => hn (Finset.mem_filter.mpr ⟨through_sub T g _ hp,hpq.trans hd⟩)
    exact ordinary_restrict hs rfl rfl (ho q hq hnq) hqp hpq
  obtain ⟨hcheap,hfixed⟩ := feeA V rfl rfl B sub T hinit g
  have hr : Reserved T g e E := by
    refine ⟨Finset.filter_subset _ _,?_⟩
    change leClass4 zeroClass4 _
    exact ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,Nat.zero_le _⟩
  have b := clean_count T g h hcheap hfixed hr hco hc
  have hzero : ∀ p ∈ E, σ.bill (locus B J p) = 0 := by
    intro p hp
    exact no_bill (fun γ hγ hm => hout γ (hs hγ) ((J γ).mem_of_dvd (Finset.mem_filter.mp hp).2 hm))
  rw [Finset.sum_eq_zero hzero,add_zero] at b
  exact b

lemma slope_charge {r last : BankRow} {m : ℕ} (a : Helper r m)
    (S : Donors (xPlan W) A J) (hs : B ⊆ A) (hv : Fails m a.q B J)
    (feeA : startingPrice W A J a.q)
    (h : Estimates σ (pricing (replaceFirst W (coeffRow r m) last true)) B J)
    (hcommon : common (replaceFirst W (coeffRow r m) last true))
    (hc : slopeChecks (replaceFirst W (coeffRow r m) last true) .plain) :
    σ.bill B ≤ slopeCost (replaceFirst W (coeffRow r m) last true) .plain := by
  let V := replaceFirst W (coeffRow r m) last true
  let T : Donors V B J := useHelper S a last true hs hv hcommon
  have hinit : T.G 4 = a.q := useHelper_first S a last true hs hv hcommon
  obtain ⟨g⟩ := factors_exist (T.ne 4)
  obtain ⟨ch,fi⟩ := feeA V rfl rfl B hs T hinit g
  have b := clean_slope T g h ch fi (reserved_empty T g (e := .plain) rfl) hc
  simpa only [Finset.sum_empty, add_zero] using b

end
end Koala7024
