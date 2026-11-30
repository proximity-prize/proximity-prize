import ProximityPrize.SubmissionBinaryLower.PrefixFiniteChart6407
import Mathlib.Algebra.Polynomial.Reverse
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X

section Coeff
variable {K : Type*} [Field K]

def WeightedCap (w W : ℕ) (Q : BiPoly K) : Prop :=
  ∀ j,Q.coeff j≠0 → (Q.coeff j).natDegree+j*w≤W

noncomputable def infinityChart (w W : ℕ) (Q : BiPoly K) : BiPoly K :=
  ∑ j∈Finset.range (Q.natDegree+1),monomial j (reflect (W-j*w) (Q.coeff j))

theorem infinity_coeff (w W : ℕ) (Q : BiPoly K) (j : ℕ) :
    (infinityChart w W Q).coeff j=reflect (W-j*w) (Q.coeff j) := by
  unfold infinityChart
  simp only [finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [ne]
  · intro out
    have lt : Q.natDegree<j := by
      by_contra! h
      exact out (Finset.mem_range.mpr (by omega))
    rw [coeff_eq_zero_of_natDegree_lt lt,reflect_zero]
    simp

theorem infinity_ordinate (w W : ℕ) (Q : BiPoly K) :
    (infinityChart w W Q).natDegree≤Q.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [infinity_coeff,coeff_eq_zero_of_natDegree_lt hj,reflect_zero]

private theorem reflect_sum {I : Type*} (s : Finset I) (W : ℕ) (f : I→K[X]) :
    reflect W (∑ i∈s,f i)=∑ i∈s,reflect W (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,reflect_zero]
  | @insert a s h ih =>
    rw [Finset.sum_insert h,reflect_add,ih,Finset.sum_insert h]

private theorem reflect_pow (p : K[X]) (w n : ℕ) (hp : p.natDegree≤w) :
    reflect (n*w) (p^n)=(reflect w p)^n := by
  induction n with
  | zero => simp [reflect_C]
  | succ n ih =>
    rw [Nat.succ_mul,pow_succ,reflect_mul _ _ (natDegree_pow_le_of_le _ hp) hp,ih,pow_succ]

private theorem eval_sum {R : Type*} [CommSemiring R] (Q : R[X]) (v : R) (s : ℕ)
    (h : Q.natDegree≤s) : Q.eval v=∑ j∈Finset.range (s+1),Q.coeff j*v^j := by
  unfold Polynomial.eval
  simpa only [RingHom.id_apply] using
    Q.eval₂_eq_sum_range' (RingHom.id R) (Nat.lt_succ_of_le h) v

theorem infinity_eval (w W : ℕ) (Q : BiPoly K) (P : K[X])
    (hp : P.natDegree≤w) (cap : WeightedCap w W Q) :
    (infinityChart w W Q).eval (reflect w P)=reflect W (Q.eval P) := by
  rw [eval_sum _ _ Q.natDegree (infinity_ordinate w W Q),eval_sum Q P Q.natDegree le_rfl,reflect_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [infinity_coeff]
  by_cases z : Q.coeff j=0
  · simp [z,reflect_zero]
  have b := cap j z
  conv_rhs => rw [←show (W-j*w)+j*w=W by omega]
  rw [reflect_mul _ _ (by omega) (natDegree_pow_le_of_le _ hp),reflect_pow _ _ _ hp]

theorem eval_degree_le_of_cap (w W : ℕ) (Q : BiPoly K) (P : K[X])
    (hp : P.natDegree≤w) (cap : WeightedCap w W Q) : (Q.eval P).natDegree≤W := by
  rw [eval_sum Q P Q.natDegree le_rfl]
  apply natDegree_sum_le_of_forall_le
  intro j _
  by_cases e : Q.coeff j=0
  · simp [e]
  exact natDegree_mul_le.trans ((Nat.add_le_add_left (natDegree_pow_le_of_le j hp) _).trans (cap j e))

theorem reflection_order (P : K[X]) (W : ℕ) (pn : P≠0) (pw : P.natDegree≤W) :
    rootMultiplicity 0 (reflect W P)=W-P.natDegree := by
  have rn : reflect W P≠0 := fun e => pn (reflect_eq_zero_iff.mp e)
  have lower : W-P.natDegree≤rootMultiplicity 0 (reflect W P) := by
    apply (le_rootMultiplicity_iff rn).mpr
    simp only [C_0,sub_zero]
    apply X_pow_dvd_iff.mpr
    intro i il
    rw [coeff_reflect,revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have upper : rootMultiplicity 0 (reflect W P)≤W-P.natDegree := by
    by_contra! high
    have dvd := (le_rootMultiplicity_iff rn).mp
      (show W-P.natDegree+1≤rootMultiplicity 0 (reflect W P) by omega)
    simp only [C_0,sub_zero] at dvd
    have zero := (X_pow_dvd_iff.mp dvd) (W-P.natDegree) (by omega)
    rw [coeff_reflect,revAt_le (by omega),show W-(W-P.natDegree)=P.natDegree by omega,
      coeff_natDegree] at zero
    exact leadingCoeff_ne_zero.mpr pn zero
  exact Nat.le_antisymm upper lower

end Coeff

section Graph
variable {K : Type*} [Field K] [CharP K 2]

private theorem coeff_euler (P : K[X]) (i : ℕ) :
    (X*P.derivative).coeff i=P.coeff i*(i:K) := by
  cases i with
  | zero => simp [coeff_X_mul]
  | succ j =>
    rw [mul_comm,coeff_mul_X,coeff_derivative]
    simp

theorem derivative_at_infinity (P : K[X]) (w : ℕ) (wpos : 0<w) (hp : P.natDegree≤w) :
    reflect (w-1) P.derivative=C (w:K)*reflect w P+X*(reflect w P).derivative := by
  apply Polynomial.ext
  intro i
  rw [coeff_add,coeff_C_mul,coeff_euler,coeff_reflect,coeff_reflect]
  by_cases il : i<w
  · rw [revAt_le il.le,revAt_le (by omega : i≤w-1),coeff_derivative]
    rw [show w-1-i+1=w-i by omega]
    have num : ((((w-1-i):ℕ):K)+1)=(w:K)+(i:K) := by
      have e : w-1-i+1+i=w := by omega
      have ec := congrArg (fun n : ℕ => (n:K)) e
      push_cast at ec
      linear_combination ec-CharTwo.add_self_eq_zero (i:K)
    rw [num]
    ring
  · rw [revAt_eq_self_of_lt (by omega : w-1 < i)]
    have n0 := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hp 1)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.derivative.natDegree < i)]
    rcases eq_or_lt_of_le (Nat.le_of_not_gt il) with rfl|hi
    · linear_combination -(P.coeff (revAt w w))*CharTwo.add_self_eq_zero (w:K)
    · rw [revAt_eq_self_of_lt hi,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)]
      simp

/-- The section at infinity is polynomial, and the quotient of the two
evaluated equations is the regular contact expression. -/
theorem infinity_graph (w H : ℕ) (wpos : 0<w) (f h : BiPoly K) (P : K[X])
    (hp : P.natDegree≤w) (fc : WeightedCap w (H+(w-1)) f) (hc : WeightedCap w H h)
    (root : f.eval P=h.eval P*P.derivative) :
    let P' := reflect w P
    (infinityChart w (H+(w-1)) f).eval P'=
      (infinityChart w H h).eval P'*(C (w:K)*P'+X*P'.derivative) := by
  dsimp only
  rw [infinity_eval _ _ f P hp fc,infinity_eval _ _ h P hp hc,root,
    reflect_mul _ _ (eval_degree_le_of_cap w H h P hp hc)
      ((natDegree_derivative_le P).trans (Nat.sub_le_sub_right hp 1)),
    derivative_at_infinity P w wpos hp]

end Graph

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
