import ProximityPrize.SubmissionBinaryLower.FourthJetOrd49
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

namespace Curve
variable {g:Curve L}
theorem tangent_exact (p:OrdinaryOrder g.f 4) (q:OrdinaryOrder g.h 4)
    (ex:¬OrdinaryOrder g.f 5 ∨ ¬OrdinaryOrder g.h 5): ¬OrdinaryOrder (corrected g.f g.h) 6:=by
  intro o
  have F0:(g.f.coeff 0).coeff 4=0:=by
    have r:=o 5 0 (by decide)
    rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at r
  have F2:(g.f.coeff 2).coeff 2=0:=by
    have r:=o 3 2 (by decide)
    have h:g.h.coeff 1=0:=by simp [h,coeff_add,coeff_C_mul_X_pow,coeff_C]
    rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
  have F4:(g.f.coeff 4).coeff 0=0:=by
    have r:=o 1 4 (by decide)
    have h:g.h.coeff 3=0:=by simp [h,coeff_add,coeff_C_mul_X_pow,coeff_C]
    rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
  have F1:(g.f.coeff 1).coeff 3=0:=by
    simp [f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,
      show (3:L)+1=0 by rw [show (3:L)+1=2+2 by norm_num,CharTwo.two_eq_zero,zero_add]]
  have F3:(g.f.coeff 3).coeff 1=0:=by
    simp [f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,one_add_one_eq_two,CharTwo.two_eq_zero]
  have F:OrdinaryOrder g.f 5:=by
    intro i j ij
    by_cases v:i+j<4
    · exact p i j v
    have s:i+j=4:=by omega
    have hv:j≤4:=by omega
    interval_cases j <;> norm_num at s <;> try subst i
    all_goals first|assumption| (have d:i=3:=by omega;rw[d];exact F1) | (have d:i=2:=by omega;rw[d];exact F2) | (have d:i=1:=by omega;rw[d];exact F3)
  have H:OrdinaryOrder g.h 5:=by
    intro i j ij
    have b:=o i (j+1) (by omega)
    rw [corrected,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add] at b
    cases i with
    | zero=> simpa using b
    | succ i=> rw [coeff_X_mul,F i (j+1) (by omega),zero_add] at b;exact b
  exact ex.elim (fun h=>h F) (fun h=>h H)

variable {B:ℕ} (s:g.Sect B)
theorem corrected_high (fit:s.P.eval 0=0):
    bcut ((corrected g.f g.h).comp (C s.P+C (X:L[X])^2*X)) (s.M 2+2):=by
  let Z':BiPoly L:=C (X:L[X])^2*X
  have sz:bcut Z' 2:=dvd_mul_right _ _
  have f':=s.f_j 2 Z' sz
  have h':=s.h_j 2 Z' sz
  have cx:bcut (C (X:L[X])) 1:=by simp [bcut]
  have yy:cut (s.P+X*s.P.derivative) 2:=by
    rw [cut,X_pow_dvd_iff]
    intro i hi
    interval_cases i
    · simp [coeff_add,coeff_zero_eq_eval_zero,fit]
    · rw [coeff_add,coeff_X_mul,coeff_derivative];simp [CharTwo.add_self_eq_zero]
  have e:=((cx.mul f').down (show s.M 2+2≤1+(s.M 2+2-1) by omega)).add (h'.mul (yy.lift.add sz))
  rw [corrected,add_comp,mul_comp,C_comp,mul_comp,X_comp]
  convert e using 1
  unfold Z'
  rw [map_add,map_mul]
  have ww:(2:BiPoly L)=0:=CharTwo.two_eq_zero
  linear_combination (-C (X:L[X])*C s.P.derivative*g.h.comp (C s.P+C (X:L[X])^2*X)) *ww

theorem slope_order {n:ℕ} (fit:s.P.eval 0=0) (first:s.m 0=n)
    {w:BiPoly L} (d:blow (corrected g.f g.h)=C (X:L[X])^(n+1)*w):
    (X-C (s.P.coeff 1))^(s.m 1+1)∣residue w:=by
  obtain ⟨r,er⟩:=xcut fit
  have c:r.eval 0=s.P.coeff 1:=by rw [er,coeff_X_mul,coeff_zero_eq_eval_zero]
  have u:bcut (w.comp (C r+C X*X)) (s.m 1+1):=by
    have H:=corrected_high s fit
    have split:s.M 2+2=(n+1)+(s.m 1+1):=by
      have m:=s.step 1
      change s.M 1+s.m 1=s.M 2 at m
      have a:=s.step 0
      rw [s.zero,first,zero_add] at a
      change n=s.M 1 at a
      omega
    have h:=congrArg (fun z:BiPoly L=>z.comp (C r+C X*X)) d
    change ((corrected g.f g.h).comp (C X*X)).comp _= _ at h
    rw [comp_assoc,mul_comp,C_comp,X_comp,mul_comp,pow_comp,C_comp] at h
    rw [er,map_mul,show C (X:L[X])*C r+C X^2*X=C X*(C r+C X*X) by ring,h,split] at H
    rw [bcut,pow_add] at H
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))).mp H
  have eu:r=C (s.P.coeff 1)+X*sectionTail r:=by rw [←c];exact sectionTail_eq r
  have t:bcut (blow (shiftBi 0 (s.P.coeff 1) w)) (s.m 1+1):=by
    have a:=u.comp (X-C (sectionTail r))
    rw [comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp] at a
    have eq:C r+C X*(X-C (sectionTail r))=C (C (s.P.coeff 1))+C X*X:=by
      have z:=congrArg (C:L[X]→+*BiPoly L) eu
      rw [map_add,map_mul] at z
      rw [z];ring
    rw [eq] at a
    have e:compRingHom (C (0:L)+X)=RingHom.id L[X]:=by ext <;> simp
    unfold blow shiftBi
    rw [e,Polynomial.map_id,coe_compRingHom]
    dsimp only
    rw [comp_assoc,add_comp,C_comp,X_comp]
    exact a
  exact child_fibre_power _ _ _ t.ord
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
