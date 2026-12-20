import ProximityPrize.SubmissionLower.PriceSchedule7029
import ProximityPrize.SubmissionLower.Reserve7024
import ProximityPrize.SubmissionLower.CleanCount7024

/-! Moving a surviving factor between two factorizations while keeping
one exceptional prime for the whole mark set. -/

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

variable {A B : Finset K} {J : Marks} {W : WindowCert} {p q : Poly4}

def jetZero (m : ℕ) (J : Marks) (q : Poly4) (γ : K) : Prop :=
  ∀ i ≤ m, hasseZ4 i q ∈ J γ

lemma jetZero_of_power {m : ℕ} {γ : K} (hd : p^(m+1) ∣ q) (hp : p ∈ J γ) :
    jetZero m J q γ := by
  obtain ⟨z,rfl⟩ := hd
  intro i hi
  rw [hasseZ4_mul]
  refine Ideal.sum_mem _ (fun ab hab => ?_)
  have he := Finset.mem_antidiagonal.mp hab
  exact (J γ).mul_mem_right _ ((J γ).mem_of_dvd ((hasseZ4_pow_mod p (m+1)).1 ab.1 (by omega)) hp)

/-- An irreducible divisor has a representative of adequate multiplicity
in every normalized factorization. -/
lemma representative {P : Poly4} (f : Factors P) (hi : Irreducible p)
    {k : ℕ} (hk : 0 < k) (hd : p^k ∣ P) :
    ∃ q ∈ f.s, p ∣ q ∧ q ∣ p ∧ k ≤ f.m q := by
  have hprod := hd.trans f.repr.symm.dvd
  have hp := (dvd_pow_self p hk.ne').trans hprod
  obtain ⟨q,hq,hdq⟩ := (hi.prime.dvd_finsetProd_iff _).mp hp
  have hpq := hi.prime.dvd_of_dvd_pow hdq
  have hqi := f.irr q hq
  have hqp := (hi.associated_of_dvd hqi hpq).symm.dvd
  refine ⟨q,hq,hpq,hqp,?_⟩
  by_contra! hlt
  have hmore := ((pow_dvd_pow q hlt).trans (pow_dvd_pow_of_dvd hqp k)).trans hprod
  rw [← Finset.mul_prod_erase _ _ hq, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hqi.ne_zero)] at hmore
  obtain ⟨r,hr,hdr⟩ := (hqi.prime.dvd_finsetProd_iff _).mp hmore
  obtain ⟨hne,hr'⟩ := Finset.mem_erase.mp hr
  exact f.not_dvd hq hr' hne.symm (hqi.prime.dvd_of_dvd_pow hdr)

lemma represented_heavy {P : Poly4} (f : Factors P) (hi : Irreducible p)
    (ha : 1 ≤ (exactClass4 p).2) (hu : 1 ≤ (exactClass4 p).1.2.2.1)
    (hd : p ^ order W ∣ P) :
    ∃ q ∈ heavy W f, p ∣ q ∧ q ∣ p := by
  obtain ⟨q,hq,hpq,hqp,hk⟩ := representative f hi (Nat.succ_pos _) hd
  have hle := exactClass4_le_of_dvd (f.irr q hq).ne_zero hpq
  have hch := chamber4_exactClass4 q
  refine ⟨q, Finset.mem_filter.mpr ⟨hq,ha.trans hle.2,?_,hk⟩,hpq,hqp⟩
  exact (hu.trans hle.1.2.2.1).trans hch.1

def Donors.restrict (D : Donors W A J) (hs : B ⊆ A) : Donors W B J where
  G := D.G
  ne := D.ne
  cap := D.cap
  van i r hr γ hγ := D.van i r hr γ (hs hγ)
  slope p h1 h2 h3 h4 := by
    obtain ⟨q,hn,hc,hvan⟩ := D.slope p h1 h2 h3 h4
    exact ⟨q,hn,hc,fun γ hγ => hvan γ (hs hγ)⟩
  good := D.good

lemma through_restrict (D : Donors W A J) (hs : B ⊆ A) (f : Factors (D.G 4)) (j : ℕ) :
    through (D.restrict hs) f j = through D f j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [through,through,ih]; rfl

lemma ordinary_restrict {V : WindowCert} (hs : B ⊆ A)
    (hb : Reserve.plain.bank W = Reserve.plain.bank V)
    (hc : partnerCap W = partnerCap V)
    (h : ordinaryCert W A J p) {q : Poly4} (hpq : p ∣ q) (hqp : q ∣ p) :
    ordinaryCert V B J q := by
  obtain ⟨U,V',hn,hU,hV,hvan⟩ := h
  rw [hb] at hU
  rw [hc] at hV
  exact ⟨U,V',fun hd => hn (hpq.trans hd),hU,hV,fun γ hγ hq =>
    hvan γ (hs hγ) ((J γ).mem_of_dvd hqp hq)⟩

lemma later_ne_four (j : ℕ) : later j ≠ 4 := by
  intro h
  have : min (5+j) 9 = 4 := congrArg Fin.val h
  omega

lemma later_same (W : WindowCert) (j : ℕ) (a b : BankRow) :
    (replaceFirst W a b true).ones (later j) = (xPlan W).ones (later j) := by
  simp only [yPlan, replaceFirst, xPlan, ite_eq_right (later_ne_four j)]

lemma tail_jet (D : Donors W A J) (f : Factors (D.G 4)) (hp : p ∈ through D f 5)
    (j : ℕ) (hj : j < 5) :
    ∀ i ≤ (W.ones (later j)).g, p ∣ hasseZ4 i (D.G (later j)) := by
  have h := through_mono D f (show j+1 ≤ 5 from hj) hp
  rw [through] at h
  exact (Finset.mem_filter.mp h).2.2

/-- The second pass repeats the initial polynomial in its next row.
A terminal factor of this pass therefore has full initial order in the first pass. -/
lemma lift_survivor {a b : BankRow} (D : Donors (xPlan W) A J) (D' : Donors (replaceFirst W a b true) B J)
    (hrow : W.ones 4 = W.ones 5) (hcopy : D.G 5 = D.G 4) (hrows : ∀ j, D'.G (later j) = D.G (later j))
    (f : Factors (D.G 4)) (f' : Factors (D'.G 4)) (hp : p ∈ through D' f' 5) :
    ∃ q ∈ through D f 5, p ∣ q ∧ q ∣ p := by
  have ht := terminal_of_mem D' f' hp
  have hi := f'.irr _ (through_f D' f' _ hp)
  have hfirst := inherits D' f' (j := 0) (p := p) (through_mono D' f' (by decide : 1 ≤ 5) hp)
  rw [later_same, hrows] at hfirst
  change p ^ ((W.ones 5).g+1) ∣ D.G 5 at hfirst
  rw [hcopy] at hfirst
  have hjets : ∀ j < 5, ∀ i ≤ ((xPlan W).ones (later j)).g, p ∣ hasseZ4 i (D.G (later j)) := by
    intro j hj
    have hh := tail_jet D' f' hp j hj
    rwa [later_same, hrows] at hh
  have hpow : p ^ order (xPlan W) ∣ D.G 4 := by
    rw [← hrow] at hfirst
    exact hfirst
  obtain ⟨q,hq,hpq,hqp⟩ := represented_heavy f hi ht.a ht.u hpow
  refine ⟨q,?_,hpq,hqp⟩
  have hqu := ht.u.trans
    (exactClass4_le_of_dvd (f.irr _ (Finset.mem_filter.mp hq).1).ne_zero hpq).1.2.2.1
  suffices ∀ j ≤ 5, q ∈ through D f j from this 5 le_rfl
  intro j
  induction j with
  | zero => exact fun _ => hq
  | succ j ih =>
    intro hj
    rw [through]
    exact Finset.mem_filter.mpr ⟨ih (by omega),hqu,fun i h => hqp.trans (hjets j hj i h)⟩

end
end Koala7024
