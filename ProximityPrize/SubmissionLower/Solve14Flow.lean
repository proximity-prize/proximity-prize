import ProximityPrize.SubmissionLower.Solve14Differential
import ProximityPrize.SubmissionLower.Link09Contact
open Koala6971.Order2.Seal83

/-!
# The actual five-coordinate derivation and cleared derivatives

Use the differentiated equation as a chart in the fifth coordinate.
Begin at order four with 4! y₄. Since the separant is independent of
y₄, a single new denominator power suffices at each differentiation.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Solve14
noncomputable section
open Finset MvPolynomial
open P1 (K I)
open K1_13 (Geom Row extend atJet)
open K1_13_6 (GenericField)
open Koala6978.Jet4 (polyToGeneric atJet_eq_zero_iff_evalGeneric5)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv totalDeriv_add totalDeriv_C totalDeriv_mul
  totalDeriv_X coeffDerivRow coeff_coeffDerivRow totalDeriv_atJet_eq_zero
  partialFlow5 partialFlow5_add partialFlow5_C partialFlow5_mul partialFlow5_X
  flowNumerator5 atJet_flowNumerator5 derivative_atJet5 separant5)
open Proof04 (up rowMap slope)
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg)

section Tangency

theorem flow_lift (F:Row 4):partialFlow5 (liftRow F) = totalDeriv F:=by
  have hx (i:Fin 4):partialFlow5 (liftRow (MvPolynomial.X i:Row 4)) =
      C ((i.val+1:ℕ):Polynomial Geom) * MvPolynomial.X i.succ:=by
    change partialFlow5 (rename Fin.castSucc (MvPolynomial.X i)) = _
    rw [rename_X,partialFlow5_X,dif_pos (show i.castSucc.val < 4 from i.isLt)] <;> rfl
  induction F using MvPolynomial.induction_on with
  | C c =>
    change partialFlow5 (rename Fin.castSucc (C c)) = _
    rw [rename_C,partialFlow5_C,totalDeriv_C]
  | add f g ih jh => rw [map_add,partialFlow5_add,ih,jh,totalDeriv_add]
  | mul_X f i ih => rw [map_mul,partialFlow5_mul,ih,hx,totalDeriv_mul,totalDeriv_X]

theorem lift_last (F:Row 4):pderiv (4:Fin 5) (liftRow F) = 0:=by
  apply pderiv_eq_zero_of_degreeOf_eq_zero
  rw [← Proof04.rowMap_deg,Proof04.rowMap_lift]
  exact Proof04.deg_up _

theorem last_flow (F:Row 4):separant5 (totalDeriv F) = liftRow (Proof04.slope F):=by
  have h:totalDeriv F = liftRow (Proof04.rest F) +
      liftRow (Proof04.slope F) * MvPolynomial.X (Fin.last 4):=by
    rw [totalDeriv,Fin.sum_univ_castSucc,← add_assoc,Proof04.rest,Proof04.slope,map_add,map_sum]
    simp only [liftRow,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_mul,rename_C,rename_X] <;> rfl
  rw [h,separant5,map_add,lift_last,pderiv_mul,lift_last]
  rw [show Fin.last 4 = (4:Fin 5) from rfl,pderiv_X_self]
  simp

private def baseDerivative:RingDeriv (Polynomial Geom) where
  toFun:=Polynomial.derivative
  map_add' :=fun _ _ => Polynomial.derivative_add
  map_mul' :=fun _ _ => by rw [Polynomial.derivative_mul]; ring

private def diffK:RingDeriv GenericField:=liftDerivFrac baseDerivative

private def coefficients (f:Five):= ∑ m ∈ f.support,monomial m (diffK (f.coeff m))

private theorem coeff_diff (f:Five) (m:Fin 5 →₀ ℕ) :
    (coefficients f).coeff m = diffK (f.coeff m):=by
  rw [coefficients,MvPolynomial.coeff_sum]
  simp only [coeff_monomial,Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm,diffK.map_zero]

private theorem coeff_add' (x y:Five):coefficients (x+y) = coefficients x + coefficients y:=by
  ext m
  simp only [coeff_diff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,diffK.map_add]

private theorem coeff_mul' (x y:Five) :
    coefficients (x*y) = coefficients x*y + x*coefficients y:=by
  ext m
  rw [coeff_diff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_mul,
    MvPolynomial.coeff_mul,MvPolynomial.coeff_mul,diffK.map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro t _
  simp only [diffK.leibniz,coeff_diff]
  rw [add_comm,mul_comm (y.coeff t.2) (diffK (x.coeff t.1))]

private theorem coeff_row (f:Row 5) :
    coefficients (rowMap f) = rowMap (coeffDerivRow f):=by
  ext m
  rw [coeff_diff,rowMap,MvPolynomial.coeff_map,MvPolynomial.coeff_map,coeff_coeffDerivRow]
  exact liftDerivFrac_alg baseDerivative _

private def drift (x:Five):=
  coefficients x + ∑ i:Fin 4,
    C ((i.val+1:ℕ):GenericField) * pderiv i.castSucc x * MvPolynomial.X i.succ

private theorem drift_add (x y:Five):drift (x+y) = drift x + drift y:=by
  simp only [drift,coeff_add',map_add,mul_add,add_mul,Finset.sum_add_distrib]
  abel

private theorem drift_mul (x y:Five):drift (x*y) = drift x*y + x*drift y:=by
  let a (i:Fin 4):Five:=C ((i.val+1:ℕ):GenericField)
  have e: (∑ i:Fin 4,a i * pderiv i.castSucc (x*y) * MvPolynomial.X i.succ) =
      (∑ i:Fin 4,a i * pderiv i.castSucc x * MvPolynomial.X i.succ)*y +
        x*(∑ i:Fin 4,a i * pderiv i.castSucc y * MvPolynomial.X i.succ):=by
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_mul]
    ring
  change coefficients (x*y) + (∑ i:Fin 4,a i * pderiv i.castSucc (x*y) * MvPolynomial.X i.succ) = _
  rw [coeff_mul',e]
  dsimp only [drift,a]
  ring

private theorem drift_row (f:Row 5):drift (rowMap f) = rowMap (partialFlow5 f):=by
  rw [drift,coeff_row,partialFlow5,map_add]
  simp only [rowMap,map_sum,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,pderiv_map,map_natCast]

def vector (F:Row 4):Operator where
  toFun x:=pderiv 4 (derived F) * drift x - pderiv 4 x * drift (derived F)
  map_add' :=by intro x y; rw [drift_add,map_add]; ring
  map_zero' :=by
    have hz:drift 0 = 0:=by
      have h:=drift_add 0 0
      rw [add_zero] at h
      exact add_left_cancel (show drift 0 + drift 0 = drift 0 + 0 by rw [← h,add_zero])
    rw [hz,map_zero,mul_zero,zero_mul,sub_zero]

private theorem vector_apply (F:Row 4) (x:Five) :
    vector F x = pderiv 4 (derived F) * drift x - pderiv 4 x * drift (derived F):=rfl

theorem vector_rule (F:Row 4):Leibniz (vector F):=by
  intro x y
  simp only [vector_apply,drift_mul,pderiv_mul]
  ring

theorem vector_row (F:Row 4) (x:Row 5) :
    vector F (rowMap x) = rowMap (flowNumerator5 (totalDeriv F) x):=by
  rw [vector_apply,derived,drift_row,drift_row]
  simp only [rowMap,flowNumerator5,separant5,pderiv_map,map_sub,map_mul]

theorem tangent_graph (F:Row 4):Stable (vector F) (graph F):=by
  let B:=Part23.pairIdeal (lifted F) (derived F)
  let d:=openCoord F
  let D:=vector F
  have h₁:D (lifted F) = d * derived F:=by
    change vector F (rowMap (liftRow F)) = rowMap (liftRow (Proof04.slope F)) * rowMap (totalDeriv F)
    rw [vector_row,flowNumerator5,last_flow,flow_lift,lift_last,zero_mul,sub_zero,map_mul]
  have h₂:D (derived F) = 0:=by rw [show D = vector F from rfl,vector_apply,sub_self]
  have h:B ≤ along D (vector_rule F) B 1:=by
    apply sup_le
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [along_step,h₁]
      exact ⟨Ideal.mem_sup_left (Ideal.mem_span_singleton_self _),
        B.mul_mem_left d (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))⟩
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [along_step,h₂]
      exact ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton_self _),B.zero_mem⟩
  intro x hx
  obtain ⟨n,hn⟩:=Proof04.mem_sat.mp hx
  have hD:vector F (d^n*x) ∈ graph F:=
    Proof04.le_sat _ _ (show D (d^n*x) ∈ B from (along_step.mp (h hn)).2)
  rw [vector_rule F (d^n) x] at hD
  have hx' :d^n * vector F x ∈ graph F:=
    ((graph F).add_mem_iff_right ((graph F).mul_mem_left _ hx)).mp hD
  obtain ⟨m,hm⟩:=Proof04.mem_sat.mp hx'
  exact Proof04.mem_sat.mpr ⟨m+n,by rw [pow_add,mul_assoc]; exact hm⟩

end Tangency

section Numerators

def num (g:Row 5):ℕ → Row 5
  | 0 => C ((Nat.factorial 4:ℕ):Polynomial Geom) * MvPolynomial.X (4:Fin 5)
  | n+1 => flowNumerator5 g (num g n) -
      C (n:Polynomial Geom) * partialFlow5 (separant5 g) * num g n

theorem eval_num (F:Row 4) (S:Polynomial Geom) (hf:atJet F S = 0) (n:ℕ) :
    atJet (num (totalDeriv F) n) S =
      atJet (separant5 (totalDeriv F)) S ^ n * Polynomial.derivative^[n+4] S:=by
  let g:=totalDeriv F
  let d:=atJet (separant5 g) S
  have hg:atJet g S = 0:=totalDeriv_atJet_eq_zero hf
  have hd:atJet (partialFlow5 (separant5 g)) S = d.derivative:=by
    unfold d g
    rw [derivative_atJet5,last_flow,lift_last]
    simp [atJet]
  change atJet (num g n) S = d ^ n * Polynomial.derivative^[n+4] S
  induction n with
  | zero =>
    rw [num,pow_zero,one_mul]
    simp only [atJet,map_mul,eval_C,eval_X,K1_13.jet]
    change ((Nat.factorial 4:ℕ):Polynomial Geom) * Polynomial.hasseDeriv 4 S =
      Polynomial.derivative^[4] S
    have hs:=congrFun (Polynomial.factorial_smul_hasseDeriv (R:=Geom) 4) S
    rw [← hs,LinearMap.smul_apply,nsmul_eq_mul]
  | succ n ih =>
    have e:atJet (num g (n+1)) S = atJet (flowNumerator5 g (num g n)) S -
        (n:Polynomial Geom)*atJet (partialFlow5 (separant5 g)) S*atJet (num g n) S:=by
      rw [num]
      simp only [atJet,map_sub,map_mul,eval_C]
    have hsucc:Polynomial.derivative^[n+1+4] S =
        (Polynomial.derivative^[n+4] S).derivative:=by
      rw [show n+1+4 = n+4+1 by omega,Function.iterate_succ_apply']
    rw [e,atJet_flowNumerator5 _ _ _ hg,hd,ih,hsucc]
    change d * (d^n * Polynomial.derivative^[n+4] S).derivative -
      (n:Polynomial Geom)*d.derivative*(d^n * Polynomial.derivative^[n+4] S) = _
    cases n with
    | zero => simp
    | succ n =>
      rw [Polynomial.derivative_mul,Polynomial.derivative_pow]
      simp only [Nat.succ_sub_one,Polynomial.C_eq_natCast]
      rw [pow_succ d (n+1),pow_succ d n]
      ring

def testRow (F:Row 4) (i:ℕ):=rowMap (num (totalDeriv F) (133496+i))

theorem test_step (F:Row 4) (i:ℕ) :
    ∃ c:Five,vector F (testRow F i) = testRow F (i+1) + c*testRow F i:=by
  let n:=133496+i
  let g:=totalDeriv F
  refine ⟨rowMap (C (n:Polynomial Geom) * partialFlow5 (separant5 g)),?_⟩
  change vector F (rowMap (num g n)) = rowMap (num g (n+1)) +
    rowMap (C (n:Polynomial Geom) * partialFlow5 (separant5 g)) * rowMap (num g n)
  have recStep:num g (n+1) = flowNumerator5 g (num g n) -
      C (n:Polynomial Geom) * partialFlow5 (separant5 g) * num g n:=rfl
  rw [vector_row,recStep,map_sub,← map_mul,sub_add_cancel]

theorem test_hit {w:I → K} {s:Scalar} {Δ:Labels} {a:K} {F:Row 4}
    (hm:Part19.Messages6979 w Δ s) (ha:a ∈ Δ) (hf:atJet F (extend (s a)) = 0)
    (i:ℕ):testRow F i ∈ point s a:=by
  apply (atJet_eq_zero_iff_evalGeneric5 (num (totalDeriv F) (133496+i)) (extend (s a))).mp
  have hdeg: (extend (s a)).natDegree < 133496+i+4:=by
    rw [extend,Polynomial.natDegree_map]
    have hd : (s a).natDegree ≤ 133472 := (hm.degree a ha).trans (by decide)
    omega
  rw [eval_num F _ hf,Polynomial.iterate_derivative_eq_zero hdeg,mul_zero]

end Numerators
end
end Koala6979.Solve14
