import ProximityPrize.SubmissionLower.DuoBand
import ProximityPrize.SubmissionLower.Proof07Prefix
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Duo
open Finset MvPolynomial TaperDebit

abbrev Poly (F : Type*) [Field F] := MvPolynomial (Fin 4) F
abbrev Rows (F : Type*) [Field F] := Submodule F (Poly F)
abbrev count : ℕ := 1857289729142357
abbrev bound : ℕ := 538895203445939281

def step (b j s r : ℕ) : ℕ :=
  if 32160 < b ∨ 13920 < j then 0 else
  let x:=32160-b
  let y:=13920-j
  let v:=7679-r
  let z:=v/2
  let u:=max (6049-s) (y-v-1)
  min count (min (Koala6979.Proof07.Prefix.simplexFast x)
    (Koala6979.Proof07.Prefix.rectFast x y z - one x y z u - two x y z v - debit b y z u v spans 32161))

def idx : Fin 4 → ℕ := Fin.val
def axis (n:ℕ) : Fin 4 → ℕ := ![0,0,1,n]
theorem axis_eq (m : Exp4) (n : ℕ) : Finsupp.weight (axis n) m = m 2 + n*m 3 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four]
  simp [axis,mul_comm]

variable {F : Type*} [Field F]
def supported (U : Rows F) : Prop :=
  ∀ Q ∈ U, ∀ e ∈ Q.support, e.degree ≤ 32160 ∧ e 1+2*e 2+3*e 3 ≤ 13920 ∧
    e 2+e 3 ≤ 6049 ∧ e 2+2*e 3 ≤ 7679 ∧ e 1+e 2+e 3 ≤ limit e.degree

structure Formulas (F : Type*) [Field F] : Prop where
  wtadd : ∀ (w : Fin 4 → ℕ), ∀ {a b : Poly F}, a ≠ 0 → b ≠ 0 →
    (a*b).weightedTotalDegree w = a.weightedTotalDegree w + b.weightedTotalDegree w
  simplex : ∀ (U : Rows F) (x : ℕ),
    (∀ Q ∈ U, ∀ e ∈ Q.support, e 0+e 1+e 2+e 3 ≤ x) →
    Module.finrank F U ≤ (x+4).choose 4
  rect : ∀ x y z, (rectangle x y z).card = Koala6979.Proof07.Prefix.rectFast x y z
  choose : ∀ x, (x+4).choose 4 = Koala6979.Proof07.Prefix.simplexFast x

theorem idx_eq (m : Exp4) : Finsupp.weight idx m = m 1+2*m 2+3*m 3 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four]
  simp only [idx,smul_eq_mul,Fin.val_zero,Fin.val_one,Fin.val_two]
  omega

theorem row (facts : Formulas F) (U : Rows F) (A : Poly F)
    (ha : A ≠ 0) (hs : supported U) (hc : Module.finrank F U ≤ count)
    (div : ∀ g ∈ U, A ∣ g) {b j s r : ℕ}
    (hb : b ≤ A.totalDegree) (hj : j ≤ A.weightedTotalDegree idx)
    (hsu : s ≤ A.weightedTotalDegree (axis 1)) (hr : r ≤ A.weightedTotalDegree (axis 2)) :
    Module.finrank F U ≤ step b j s r := by
  let L := LinearMap.mulLeft F A
  let V := U.comap L
  let M := ((L.domRestrict V).codRestrict U (fun g => g.property))
  have inj : Function.Injective M := by
    intro g h eq
    have eq' : A * g.val = A * h.val := congrArg Subtype.val eq
    exact Subtype.ext (mul_left_cancel₀ ha eq')
  have surj : Function.Surjective M := by
    rintro ⟨g,hg⟩
    obtain ⟨q,hq⟩ := div g hg
    exact ⟨⟨q,by change A * q ∈ U; rwa [← hq]⟩,Subtype.ext hq.symm⟩
  have he := (LinearEquiv.ofBijective M ⟨inj,surj⟩).finrank_eq
  have fit : ∀ Q ∈ V, ∀ m ∈ Q.support, m.degree+b ≤ 32160 ∧
      m 1 + 2*m 2 + 3*m 3 + j ≤ 13920 ∧
      m 2+m 3+s ≤ 6049 ∧ m 2+2*m 3+r ≤ 7679 := by
    intro Q hQ m hm
    have hq := support_nonempty.mp ⟨m,hm⟩
    have hp := hs (A*Q) hQ
    have h1 : (A*Q).totalDegree ≤ 32160 := Finset.sup_le (fun e he => (hp e he).1)
    have h2 : (A*Q).weightedTotalDegree idx ≤ 13920 := by
      apply Finset.sup_le
      intro e he
      rw [idx_eq]
      exact (hp e he).2.1
    have h3 : (A*Q).weightedTotalDegree (axis 1) ≤ 6049 := by
      apply Finset.sup_le
      intro e he
      rw [axis_eq, one_mul]
      exact (hp e he).2.2.1
    have h4 : (A*Q).weightedTotalDegree (axis 2) ≤ 7679 := by
      apply Finset.sup_le
      intro e he
      rw [axis_eq]
      exact (hp e he).2.2.2.1
    rw [totalDegree_mul_of_isDomain ha hq] at h1
    rw [facts.wtadd _ ha hq] at h2 h3 h4
    have q1 : m.degree ≤ Q.totalDegree := le_totalDegree hm
    have q2 := le_weightedTotalDegree idx hm
    have q3 := le_weightedTotalDegree (axis 1) hm
    have q4 := le_weightedTotalDegree (axis 2) hm
    rw [idx_eq] at q2
    rw [axis_eq,one_mul] at q3
    rw [axis_eq] at q4
    omega
  unfold step
  rw [← he]
  split
  · rename_i bad
    have ht : V = ⊥ := by
      apply eq_bot_iff.mpr
      intro Q hQ
      change Q = 0
      by_contra ne
      obtain ⟨m,hm⟩ := support_nonempty.mpr ne
      have := fit Q hQ m hm
      omega
    rw [ht]
    simp
  · refine le_min (he.le.trans hc) (le_min ?_ ?_)
    · rw [← facts.choose]
      apply facts.simplex
      intro Q hQ m hm
      have := (fit Q hQ m hm).1
      rw [grade] at this
      omega
    · rw [← facts.rect]
      refine projected_rank V A ha hb (by omega) ?_ ?_
      · exact fun Q hQ m hm => (hs (A*Q) hQ m hm).2.2.2.2
      · intro Q hQ m hm
        have := fit Q hQ m hm
        omega

end Duo
