import ProximityPrize.SubmissionLower.DuoRows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Shifted layers for a fixed divisor. The common-divisor test also applies
when two relatively prime divisors start to act at different delays.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Duo
open Finset MvPolynomial
variable {F : Type*} [Field F]

def running (cost : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => running cost n + cost (n+1)

theorem running_sum (f : ℕ → ℕ) (n : ℕ) :
    running f n = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp [running]
  | succ n ih => rw [running,sum_range_succ,ih]

def budget (d : ℕ) (B J S R : ℕ → ℕ) (endAt : ℕ) : Prop :=
  d*Duo.count + running (fun i => step (B i) (J i) (S i) (R i)) endAt < Duo.bound

structure Data (U : ℕ → Rows F) (N : ℕ) : Prop where
  support : ∀ i, supported (U i)
  cap : ∀ i, Module.finrank F (U i) ≤ Duo.count
  mass : Duo.bound ≤ ∑ i ∈ range N, Module.finrank F (U (i+1))

theorem reject {U : ℕ → Rows F} {N:ℕ} (facts : Formulas F) (data : Data U N)
    {d n : ℕ} (hd : d ≤ N) {B J S R : ℕ → ℕ}
    (bound : budget d B J S R n)
    (stop : ∀ i, n < i → 32160 < B i ∨ 13920 < J i)
    (div : ∀ i, ∃ A : Poly F, A ≠ 0 ∧ (∀ Q ∈ U (d+i), A ∣ Q) ∧
      B i ≤ A.totalDegree ∧ J i ≤ A.weightedTotalDegree idx ∧
      S i ≤ A.weightedTotalDegree (axis 1) ∧ R i ≤ A.weightedTotalDegree (axis 2)) : False := by
  have high := data.mass
  rw [← Nat.add_sub_of_le hd, sum_range_add] at high
  have init : (∑ i ∈ range d, Module.finrank F (U (i+1))) ≤ d*Duo.count := by
    refine (sum_le_sum (s:=range d) (fun i _ => data.cap (i+1))).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  let price := fun i => step (B (i+1)) (J (i+1)) (S (i+1)) (R (i+1))
  have tail : (∑ i ∈ range (N-d), Module.finrank F (U (d+i+1))) ≤
      ∑ i ∈ range (N-d), price i := by
    apply sum_le_sum
    intro i _
    obtain ⟨A,ha,hdiv,hb,hj,hs,hr⟩ := div (i+1)
    rw [Nat.add_assoc]
    exact row facts _ _ ha (data.support _) (data.cap _) hdiv hb hj hs hr
  have drop : ∑ i ∈ range (N-d), price i ≤ ∑ i ∈ range n, price i := by
    by_cases hn : N-d ≤ n
    · exact sum_le_sum_of_subset (range_mono hn)
    apply le_of_eq
    symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    unfold price step
    rw [ite_eq_left (stop _ (by simp only [mem_range] at hi; omega))]
  unfold budget at bound
  rw [running_sum] at bound
  exact bound.not_ge (high.trans (Nat.add_le_add init (tail.trans drop)))

theorem power (facts : Formulas F) {g : Poly F} (w : Fin 4 → ℕ) (hg : g ≠ 0) (n : ℕ) :
    (g^n).totalDegree = n*g.totalDegree ∧
    (g^n).weightedTotalDegree w = n*g.weightedTotalDegree w := by
  induction n with
  | zero => simp [weightedTotalDegree,support_one]
  | succ n ih =>
    rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero n hg) hg,
      facts.wtadd w (pow_ne_zero n hg) hg, Nat.succ_mul, Nat.succ_mul, ih.1, ih.2]
    exact ⟨rfl,rfl⟩

def single (b j r d n : ℕ) : Prop :=
  (32160 < (n+1)*b ∨ 13920 < (n+1)*j) ∧
  budget d (fun i => i*b) (fun i => i*j) id (fun i => i*r) n

theorem reject_single {U : ℕ → Rows F} {N:ℕ} (facts : Formulas F) (data : Data U N)
    {g : Poly F} (hg : g ≠ 0)
    {b j r d n : ℕ} (hd : d ≤ N) (cert : single b j r d n)
    (hb : b ≤ g.totalDegree) (hj : j ≤ g.weightedTotalDegree idx)
    (hs : 1 ≤ g.weightedTotalDegree (axis 1)) (hr : r ≤ g.weightedTotalDegree (axis 2))
    (divide : ∀ r, ∀ Q ∈ U r, g^(r-d) ∣ Q) : False := by
  apply reject facts data hd cert.2
  · intro i hi
    exact cert.1.imp (fun h => h.trans_le (Nat.mul_le_mul_right _ hi))
      (fun h => h.trans_le (Nat.mul_le_mul_right _ hi))
  · intro i
    have h := power facts idx hg i
    refine ⟨g^i, pow_ne_zero i hg, ?_, (Nat.mul_le_mul_left i hb).trans_eq h.1.symm,
      (Nat.mul_le_mul_left i hj).trans_eq h.2.symm, ?_, ?_⟩
    · intro Q hQ
      simpa only [Nat.add_sub_cancel_left] using divide (d+i) Q hQ


    · rw [(power facts (axis 1) hg i).2]
      exact Nat.le_mul_of_pos_right i hs
    · rw [(power facts (axis 2) hg i).2]
      exact Nat.mul_le_mul_left i hr

theorem limits {g : Poly F} (ht : 1 ≤ g.degreeOf 3) :
    1 ≤ g.weightedTotalDegree (axis 1) ∧ 2 ≤ g.weightedTotalDegree (axis 2) := by
  rw [degreeOf_eq_sup] at ht
  have hs : ∃ m∈g.support, 1 ≤ m 3 := by
    by_contra! bad
    have : g.support.sup (fun m => m 3) ≤ 0 := Finset.sup_le fun m hm => Nat.le_of_lt_succ (bad m hm)
    omega
  obtain ⟨m,hm,h⟩ := hs
  have u := le_weightedTotalDegree (axis 1) hm
  have v := le_weightedTotalDegree (axis 2) hm
  rw [axis_eq] at u v
  omega

theorem index_bound {g : Poly F} :
    g.weightedTotalDegree idx ≤ g.totalDegree + g.weightedTotalDegree (axis 2) := by
  refine Finset.sup_le ?_
  intro m hm
  have hb : m.degree ≤ g.totalDegree := le_totalDegree hm
  have hv := le_weightedTotalDegree (axis 2) hm
  rw [TaperDebit.grade] at hb
  rw [idx_eq]
  rw [axis_eq] at hv
  omega

end Duo
