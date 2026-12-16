import ProximityPrize.SubmissionBinaryLower.FourthRoofLinear48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]

include K in
theorem six49 (V:Finset K) (card:7≤ V.card) (H:ℕ)
    (a b c d e f g:K[X])
    (small:∀z∈V,(a+C z*b+C (z^2)*c+C (z^3)*d+C (z^4)*e+C (z^5)*f+C (z^6)*g).natDegree≤ H):
    b.natDegree≤ H ∧ d.natDegree≤ H ∧ f.natDegree≤ H:=by
  suffices hh : ∀j,H< j→ b.coeff j=0 ∧ d.coeff j=0 ∧ f.coeff j=0 by
    exact ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).1,
      natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).2.1,
      natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).2.2⟩
  intro j hj
  let p:=C (a.coeff j)+C (b.coeff j)*X+C (c.coeff j)*X^2+C (d.coeff j)*X^3+
    C (e.coeff j)*X^4+C (f.coeff j)*X^5+C (g.coeff j)*X^6
  have cap:p.natDegree≤6:=by
    unfold p
    repeat first | apply (natDegree_add_le _ _).trans | apply max_le
    · rw [natDegree_C];decide
    all_goals exact (natDegree_C_mul_le _ _).trans (by simp)
  have pz:p=0:=by
    by_contra pn
    have sub:V⊆p.roots.toFinset:=by
      intro z hz
      rw [Multiset.mem_toFinset,mem_roots pn]
      have h:=coeff_eq_zero_of_natDegree_lt ((small z hz).trans_lt hj)
      simp only [coeff_add,coeff_C_mul] at h
      simpa only [IsRoot,p,eval_add,eval_C,eval_mul,eval_pow,eval_X,mul_comm (b.coeff j),
        mul_comm (c.coeff j),mul_comm (d.coeff j),mul_comm (e.coeff j),mul_comm (f.coeff j),mul_comm (g.coeff j)] using h
    have c:=(Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans cap))
    omega
  have atj (j:ℕ) : p.coeff j=0:=by rw [pz,coeff_zero]
  have h1:=atj 1
  have h3:=atj 3
  have h5:=atj 5
  norm_num [p,coeff_add,coeff_C_mul,coeff_X_pow] at h1 h3 h5
  exact ⟨h1,h3,h5⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
