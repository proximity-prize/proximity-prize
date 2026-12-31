import ProximityPrize.SubmissionLower.QuadPoleCancel
import ProximityPrize.SubmissionLower.QuadConjugatePacket
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial Aster71.Plane.Quad Singular
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1550000
set_option maxRecDepth 16000
private theorem fixed_label_free (z : k) (F : Form k) (h : degreeOf 3 F=0) :
    Label.fixed z F=F := by
  change Label.fixed z F=(RingHom.id _) F
  refine hom_congr_vars (by ext c; simp [Label.fixed]) (fun i hi _ => ?_) rfl
  fin_cases i
  · simp [Label.fixed]
  · simp [Label.fixed]
  · simp [Label.fixed]
  · exact (mem_vars_iff_degreeOf_ne_zero.mp hi h).elim

theorem label_free_not_prepared {G P' Q' : Form k} (hp : P=G*P') (hq : Q=G*Q')
    (hP' : degreeOf 3 P'=0) (hQ' : degreeOf 3 Q'=0) (hprep : Dense.Prepared P Q) : False := by
  obtain ⟨u,v,h⟩ := Label.variation hprep
  apply h
  rw [hp,hq,map_mul,map_mul,map_mul,map_mul,
    fixed_label_free u P' hP',fixed_label_free v P' hP',
    fixed_label_free u Q' hQ',fixed_label_free v Q' hQ']
  ring

/-- A cubic coefficient linear in the velocity forces the normalized
polynomial slope to lose its label dependence. -/
theorem odd_cubic_not_prepared
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hE : degreeOf 2 (part H 0 2)=0)
    (hC : degreeOf 2 (part H 3 0)=1) (hU : part H 2 1=0)
    (hP : degreeOf 2 P<2130706433) (hqd : degreeOf 2 Q=0) (hQ : Q≠0)
    (hprep : Dense.Prepared P Q) : False := by
  obtain ⟨G,P',Q',hP',hQ',hh,hPv,hQv,hQl,hQn⟩ :=
    peel_label_denominator h hw hH hE hC hU hP hqd hQ
  have hPl := no_label_infinity hh hw hH hE hC hU hPv hQv hQl hQn
  exact label_free_not_prepared hP' hQ' hPl hQl hprep

end Aster71.Plane.QuadTaylor.FormalFlow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.First
open MvPolynomial
variable {K : Type} [Field K] {s t β : K} {Y : Polynomial K} {P Q : Form K}
set_option maxHeartbeats 1300000
def sample (s t : K) (Y : Polynomial K) : Form K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X,Y,Polynomial.C s,Polynomial.C t]

private theorem chain (T : Form K) :
    (sample s t Y T).derivative = sample s t Y (pderiv 0 T) +
      Y.derivative * sample s t Y (pderiv 1 T) := by
  have hi (i : Fin 4) : (sample s t Y (X i)).derivative =
      sample s t Y (pderiv 0 (X i)) + Y.derivative * sample s t Y (pderiv 1 (X i)) := by
    fin_cases i <;> simp [sample,pderiv_X]
  induction T using MvPolynomial.induction_on with
  | C c => simp [sample]
  | add _ _ hp hq => simp only [map_add,Polynomial.derivative_add,hp,hq]; ring
  | mul_X _ i hp =>
    simp only [map_mul,Polynomial.derivative_mul,hp,hi,pderiv_mul,map_add]
    ring

private def flow (P Q T : Form K) := Q * pderiv 0 T + P * pderiv 1 T

private def num (P Q : Form K) : ℕ → Form K
  | 0 => P
  | n+1 => Q * flow P Q (num P Q n) - C ((2*n+1 : ℕ) : K) * num P Q n * flow P Q Q

private theorem flow_apply (T : Form K) :
    sample s t Y (flow P Q T) =
    sample s t Y Q * (sample s t Y T).derivative +
    (sample s t Y P - sample s t Y Q * Y.derivative) * sample s t Y (pderiv 1 T) := by
  simp only [flow,map_add,map_mul,chain]
  ring


private theorem advance (q A a b r f : Polynomial K) (m : ℕ) :
    q*(q*A.derivative+r*a)-Polynomial.C (m:K)*A*(q*q.derivative+r*b)-q^(m+2)*f.derivative =
      q^2*(A-q^m*f).derivative - (Polynomial.C (m:K)*q*q.derivative)*(A-q^m*f) +
        r*(q*a-Polynomial.C (m:K)*A*b) := by
  cases m with
  | zero => simp; ring
  | succ m =>
    rw [map_sub,Polynomial.derivative_mul,Polynomial.derivative_pow]
    simp only [Nat.succ_sub_one,pow_succ]
    ring


def power (n : ℕ) := 2*n-1
def packet (P Q : Form K) (n : ℕ) : ℕ → Form K
  | 0 => Q^(power n)*X 1
  | j+1 => Q^(power n-(2*j+1))*num P Q j


private theorem degree_partial (i j : Fin 4) (T : Form K) :
    degreeOf i (pderiv j T) ≤ degreeOf i T := by
  conv_lhs => rw [T.as_sum,map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  by_cases h : T.coeff d * (d j : K) = 0
  · simp [h]
  · rw [degreeOf_monomial_eq _ _ h,Finsupp.tsub_apply]
    exact (Nat.sub_le _ _).trans (monomial_le_degreeOf i hd)

private theorem flow_degree {i : Fin 4} {d : ℕ} (hP : degreeOf i P ≤ d) (hQ : degreeOf i Q ≤ d)
    (T : Form K) : degreeOf i (flow P Q T) ≤ degreeOf i T + d := by
  unfold flow
  refine (degreeOf_add_le ..).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add hQ (degree_partial i 0 T)).trans (by omega))
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add hP (degree_partial i 1 T)).trans (by omega))

private theorem num_degree {i : Fin 4} {d : ℕ}
    (hP : degreeOf i P ≤ d) (hQ : degreeOf i Q ≤ d) (n : ℕ) :
    degreeOf i (num P Q n) ≤ (2*n+1)*d := by
  induction n with
  | zero => simpa [num] using hP
  | succ n ih =>
    rw [num,show 2*n.succ+1=2*n+1+2 by omega,Nat.add_mul (2*n+1) 2 d]
    refine (degreeOf_sub_le ..).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le ..).trans ?_
      have ht := flow_degree hP hQ (num P Q n)
      omega
    · refine (degreeOf_mul_le ..).trans ?_
      have ht := flow_degree hP hQ Q
      have hz := (degreeOf_C_mul_le (num P Q n) i ((2*n+1 : ℕ) : K)).trans ih
      omega

theorem packet_degree {i : Fin 4} {d n j : ℕ}
    (hP : degreeOf i P ≤ d) (hQ : degreeOf i Q ≤ d)
    (hj : j ≤ n) : degreeOf i (packet P Q n j) ≤ power n*d + degreeOf i (X 1 : Form K) := by
  cases j with
  | zero =>
    rw [packet]
    exact (degreeOf_mul_le ..).trans (Nat.add_le_add_right
      ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hQ)) _)
  | succ j =>
    rw [packet]
    refine (degreeOf_mul_le ..).trans ?_
    refine (Nat.add_le_add ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hQ))
      (num_degree hP hQ j)).trans ?_
    rw [← Nat.add_mul,Nat.sub_add_cancel (show 2*j+1 ≤ power n by unfold power; omega)]
    exact Nat.le_add_right .. 

end Aster71.Plane.QuadTaylor.First
end
set_option maxHeartbeats 1800000

noncomputable section
namespace Aster71.Plane.QuadTaylor.First
open MvPolynomial
variable {K : Type} [Field K] {s t z β a b c d : K} {Y : Polynomial K}
  {P Q : Form K} {U V : Pair K} {m r v l e : ℕ}
private def clear (β a b c d : K) (U V : Pair K) (r v : ℕ) (T : Form K) : Pair K :=
  ∑ e ∈ T.support, C (T.coeff e * β ^ e 0) *
    ((affine a b) ^ e 1 * (affine c d) ^ (r-e 1)) * (U ^ e 2 * V ^ (v-e 2)) * X 1 ^ e 3

private theorem factor {j n h : ℕ} {i : Fin 2} {A B : Pair K}
    (hj : j ≤ n) (ha : degreeOf i A ≤ h) (hb : degreeOf i B ≤ h) :
    degreeOf i (A^j*B^(n-j)) ≤ n*h := by
  refine (degreeOf_mul_le ..).trans ?_
  refine (Nat.add_le_add ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ ha))
    ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hb))).trans ?_
  rw [← Nat.add_mul,Nat.add_sub_of_le hj]

private theorem affine_bound (a b : K) (i : Fin 2) :
    degreeOf i (affine a b) ≤ degreeOf i (X 0 : Pair K) := by
  refine (degreeOf_add_le ..).trans (max_le ?_ ?_)
  · simp
  · exact degreeOf_C_mul_le ..

private theorem clear_degree (hr : degreeOf 1 P ≤ r)
    (hv : degreeOf 2 P ≤ v) (hl : degreeOf 3 P ≤ l) (i : Fin 2)
    (ha : degreeOf i (affine a b) ≤ e) (hc : degreeOf i (affine c d) ≤ e)
    (hu : degreeOf i U ≤ m) (hw : degreeOf i V ≤ m) :
    degreeOf i (clear β a b c d U V r v P) ≤
      r*e + v*m + l*degreeOf i (X 1 : Pair K) := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun e he => ?_)
  refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_ ?_)
  · refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_ ?_)
    · exact (degreeOf_C_mul_le ..).trans (factor ((monomial_le_degreeOf 1 he).trans hr)
        ha hc)
    · exact factor ((monomial_le_degreeOf 2 he).trans hv) hu hw
  · exact (degreeOf_pow_le ..).trans (Nat.mul_le_mul_right _ ((monomial_le_degreeOf 3 he).trans hl))

private theorem clear_eval (hr : degreeOf 1 P ≤ r) (hv : degreeOf 2 P ≤ v)
    (hβ : (c+d*z) * Y.eval β = a+b*z)
    (hs : eval ![z,t] V * s = eval ![z,t] U) :
    eval ![z,t] (clear β a b c d U V r v P) =
      (c+d*z)^r * eval ![z,t] V ^ v * (sample s t Y P).eval β := by
  unfold clear
  conv_rhs => rw [P.as_sum,map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hr' := (monomial_le_degreeOf 1 he).trans hr
  have hv' := (monomial_le_degreeOf 2 he).trans hv
  simp [affine,sample,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
  rw [← hβ,← hs,mul_pow,mul_pow]
  have hp : (c+d*z)^e 1 * (c+d*z)^(r-e 1) = (c+d*z)^r := by
    rw [← pow_add,Nat.add_sub_of_le hr']
  have ht : eval ![z,t] V ^ e 2 * eval ![z,t] V ^ (v-e 2) = eval ![z,t] V ^ v := by
    rw [← pow_add,Nat.add_sub_of_le hv']
  conv_rhs => rw [← hp,← ht]
  ring

def Sized (r v l : ℕ) (P : Form K) :=
  degreeOf 1 P ≤ r ∧ degreeOf 2 P ≤ v ∧ degreeOf 3 P ≤ l


end Aster71.Plane.QuadTaylor.First
end
