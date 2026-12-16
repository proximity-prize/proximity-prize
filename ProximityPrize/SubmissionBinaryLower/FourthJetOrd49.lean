import ProximityPrize.SubmissionBinaryLower.FourthJetAxis49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

lemma plain_root {p:BiPoly L} {n:ℕ} (h:OrdinaryOrder p n) (P:L[X]) (f:P.eval 0=0):
    cut (p.eval P) n:=by
  obtain ⟨r,e⟩:=xcut f
  obtain ⟨q,hq⟩:=blow_divisible p _ h
  have v:=congrArg (fun u:BiPoly L=>u.eval r) hq
  simp only [blow,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v
  exact ⟨q.eval r,by rw [e];exact v⟩

lemma coef_ord {p:BiPoly L} {n:ℕ} (h:OrdinaryOrder p n) (j:ℕ) : cut (p.coeff j) (n-j):=
  X_pow_dvd_iff.mpr (fun k hk=>h k j (by omega))

namespace Curve

theorem h_cuts {g:Curve L} {n:ℕ} (h:OrdinaryOrder g.h n) :
    cut g.a (n-4) ∧ cut g.b (n-2) ∧ cut g.c n:=by
  refine ⟨?_,?_,?_⟩
  · simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 4
  · simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 2
  · simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 0

theorem f_cuts {g:Curve L} {n:ℕ} (h:OrdinaryOrder g.f n) :
    cut g.u (n-4) ∧ cut g.v (n-2) ∧ cut g.w n:=by
  refine ⟨?_,?_,?_⟩
  · simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 4
  · simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 2
  · simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 0

theorem head_low {g:Curve L} {n B:ℕ} (p:OrdinaryOrder g.f n) (h:OrdinaryOrder g.h n)
    (s:g.Sect B) (fit:s.P.eval 0=0) : n≤ s.m 0:=by
  have r:n≤ s.r:=(cut_ord s.good).mp (plain_root h s.P fit)
  have c:=s.rc
  have P:cut s.P 1:=by rw [cut,pow_one];exact xcut fit
  obtain ⟨a,b,_⟩:=h_cuts h
  obtain ⟨u,v,_⟩:=f_cuts p
  have A:n-4≤ Sect.a g B:=a.toOrd (by omega)
  have B':n-2≤ Sect.b g B:=b.toOrd (by omega)
  have E:n-4≤ s.e:= (u.add ((a.mul P).deriv.down (by omega))).toOrd (by omega)
  have D:n-2≤ s.d:= (v.add ((b.mul P).deriv.down (by omega))).toOrd (by omega)
  rw [Sect.m,s.zero,Nat.sub_zero,Sect.M,ite_eq_right (by decide)]
  omega

theorem from_pair (p q:BiPoly L) (pc:p.natDegree≤5) (qc:q.natDegree=4)
    (he:∀j,j%2=1→ q.coeff j=0)
    (fe:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative):
    ∃g:Curve L, g.f=p ∧ g.h=q ∧ g.a≠0:=by
  let g:Curve L:=⟨q.coeff 4,q.coeff 2,q.coeff 0,p.coeff 4,p.coeff 2,p.coeff 0⟩
  refine ⟨g,?_,?_,?_⟩
  · unfold g f
    apply Polynomial.ext
    intro j
    rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
        coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C]
    have f1:p.coeff 1=(q.coeff 0).derivative:=fe 0
    have f3:p.coeff 3=(q.coeff 2).derivative:=fe 1
    have f5:p.coeff 5=(q.coeff 4).derivative:=fe 2
    by_cases h5:j≤5
    · interval_cases j <;> norm_num [f1,f3,f5]
    rw [coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree< j)]
    simp [show 1≠j by omega,show j≠0 by omega,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega]
  · unfold g h
    apply Polynomial.ext
    intro j
    rw [coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]
    by_cases h4:j≤4
    · interval_cases j <;> norm_num [he 1 (by decide),he 3 (by decide)]
    rw [coeff_eq_zero_of_natDegree_lt (by omega:q.natDegree< j)]
    split_ifs <;> first | omega | simp
  · change q.coeff 4≠0
    rw [←qc];exact leadingCoeff_ne_zero.mpr (by intro z;simp [z] at qc)
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
