import ProximityPrize.SubmissionLower.Triad7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section


variable {p f q : Poly4} {d a u D t w A : ℕ}

/-- The ordinary seed derivative of a Hasse coefficient shifts the index. -/
lemma zstep (i : ℕ) (q : Poly4) :
    pderiv 3 (hasseZ4 i q) = (↑(i+1 : ℕ) : Poly4) * hasseZ4 (i+1) q := by
  ext m
  rw [coeff_pderiv,coeff_hasseZ4,← map_natCast (MvPolynomial.C : BaseField →+* Poly4),
    coeff_C_mul,coeff_hasseZ4,add_assoc,← Finsupp.single_add,add_comm 1 i,
    Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,add_comm 1 i,← add_assoc]
  have he : (m 3 + 1) * (m 3 + i + 1).choose i =
      (m 3 + i + 1).choose (i+1) * (i+1) := by
    have h1 := Nat.add_one_mul_choose_eq (m 3+i) i
    have h2 := Nat.choose_mul_succ_eq (m 3+i) i
    rw [show m 3 + i + 1 - i = m 3 + 1 by omega] at h2
    rw [← h1, mul_comm, ← h2,mul_comm]
  have he' := congrArg (fun n : ℕ => (n : BaseField)) he
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he'
  rw [Nat.cast_add,Nat.cast_one]
  linear_combination (q.coeff (m + Finsupp.single 3 (i+1))) * he'

lemma e_drop (hc : HasCap4 q ((D,t,u,w),A)) :
    HasCap4 (pderiv 2 q) ((D,t-1,u-1,w),A) := by
  intro m hm
  rw [mem_support_iff,coeff_pderiv] at hm
  have h := hc _ (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  simp only [Support4Cap,Set.mem_ofPred_eq,Finsupp.add_apply,
    Finsupp.single_apply] at h ⊢
  simp at h
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

lemma z_drop (q : Poly4) (i : Fin 4) :
    (pderiv 3 q).degreeOf i ≤ q.degreeOf i := by
  rw [degreeOf_eq_sup,degreeOf_eq_sup]
  apply Finset.sup_le
  intro m hm
  rw [mem_support_iff,coeff_pderiv] at hm
  exact le_trans (by rw [Finsupp.add_apply]; exact Nat.le_add_right _ _)
    (Finset.le_sup (f := fun n : Fin 4 →₀ ℕ => n i)
      (mem_support_iff.mpr (left_ne_zero_of_mul hm)))

lemma e_flat (hq : q.degreeOf 2 < p7000) (h : pderiv 2 q = 0) : q.degreeOf 2 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro m hm
  by_contra! hpos
  let n := m - Finsupp.single 2 1
  have hn : n + Finsupp.single (2 : Fin 4) 1 = m := by
    ext j
    by_cases hj : j = 2
    · subst hj; simp only [n,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same]; omega
    · simp [n,Finsupp.single_apply,Ne.symm hj]
  have hlo : m 2 ≤ q.degreeOf 2 := by
    rw [degreeOf_eq_sup]
    exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 2) hm
  have hh : n 2 + 1 = m 2 := by simp only [n,Finsupp.tsub_apply,Finsupp.single_eq_same];omega
  have hne : (pderiv 2 q).coeff n ≠ 0 := by
    rw [coeff_pderiv,hn,← Nat.cast_succ,Nat.succ_eq_add_one,hh]
    exact mul_ne_zero (mem_support_iff.mp hm)
      (Koala7000.StaticDiff.natCast_ne_zero_baseField hpos (hlo.trans_lt hq))
  exact hne (by simp [h])

lemma e_clean (q : Poly4) : (ePart u q).degreeOf 2 ≤ 0 :=
  deg_cap (ePart_cap (hasCap4_exactClass4 q) u)

lemma WidePole.dE (h : WidePole p d a) : pderiv 2 p = leadE p := by
  have h0 := pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero (e_clean (u:=0) p))
  have h1 := pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero (e_clean (u:=1) p))
  conv_lhs => rw [h.expand]
  rw [leadE,rhsE,map_sub,map_neg,pderiv_mul,h0,h1,pderiv_X_self]
  ring

lemma e_mul {x y : Poly4} (hx : x.degreeOf 2 ≤ 0) (hy : y.degreeOf 2 ≤ 0) :
    (x*y).degreeOf 2 ≤ 0 := (degreeOf_mul_le _ _ _).trans (add_le_add hx hy)

lemma e_pow {x : Poly4} (hx : x.degreeOf 2 ≤ 0) (n : ℕ) : (x^n).degreeOf 2 ≤ 0 := by
  simpa using (degreeOf_pow_le 2 x n).trans (Nat.mul_le_mul_left n hx)

lemma WidePole.clear_flat (h : WidePole p d a) (q : Poly4) (u : ℕ) :
    (clearE p u q).degreeOf 2 ≤ 0 := by
  rw [clearE]
  refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun i _ => ?_)
  have hr : (rhsE p).degreeOf 2 ≤ 0 := by rw [rhsE,degreeOf_neg]; exact e_clean _
  have hl : (leadE p).degreeOf 2 ≤ 0 := e_clean _
  exact e_mul (e_mul (e_clean _) (e_pow hr _)) (e_pow hl _)


end
end Koala7039.Projection
