import ProximityPrize.SubmissionBinaryLower.FourthJetMass49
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
variable {g:Curve L} {B:ℕ}
namespace Sect
variable (s:g.Sect B)

theorem shift_h :
    g.h.comp (C s.P+X)=C (g.h.eval s.P)+C g.a*X^4+C g.b*X^2 := by
  apply Polynomial.funext; intro z
  simp only [eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow,g.h_add]

theorem shift_f :
    g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative=
      C (g.h.eval s.P).derivative*X+C (g.D s.P)*X^2+C g.b.derivative*X^3+
      C (g.E s.P)*X^4+C g.a.derivative*X^5 := by
  apply Polynomial.funext; intro z
  simp only [eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow]
  exact g.f_shift s.P z s.eq

private theorem residue_eq (p:BiPoly L) (y:L[X]) :
    residue (p.comp (C y+X))=taylor (y.eval 0) (residue p) := by
  simp only [residue,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
    coe_evalRingHom,taylor_apply,add_comm]

private theorem at_zero {p:L[X]} {n j r:ℕ} (h:cut p n) (le:r≤ n+j) :
    (X:L[X])^r∣C (p.eval 0)*X^j := by
  by_cases z:r≤ j
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ z) _
  have q:cut p 1:=h.down (by omega)
  have e:p.eval 0=0:=by
    obtain ⟨a,h⟩:=q
    rw[h,eval_mul,eval_pow,eval_X,pow_one,zero_mul]
  simp[e]

theorem first_h : (X-C (s.P.eval 0))^s.m 0∣residue g.h := by
  have r:=s.leR 1; have a0:=s.ca 1; have b0:=s.cb 1
  have h0:s.m 0=s.M 1:=by simp[m]
  rw [h0,←taylor_power_dvd,←residue_eq,s.shift_h]
  simp only [residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
  refine dvd_add (dvd_add ?_ (at_zero (cutB _ B) (by change s.M 1≤ a g B+4;omega)))
    (at_zero (cutB _ B) (by change s.M 1≤ b g B+2;omega))
  simpa using at_zero (j:=0) s.cutR (by simpa using r)

theorem first_f : (X-C (s.P.eval 0))^s.m 0∣residue g.f := by
  have r:=s.leR 1; have a0:=s.ca 1; have b0:=s.cb 1;have e0:=s.ce 1;have d0:=s.cd 1
  have h0:s.m 0=s.M 1:=by simp[m]
  have z:=s.first_h
  rw [h0,←taylor_power_dvd,←residue_eq] at z ⊢
  suffices v:(X:L[X])^s.M 1∣residue (g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative) by
    rw [residue,Polynomial.map_add,Polynomial.map_mul] at v
    exact (dvd_add_left (dvd_mul_of_dvd_left z _)).mp v
  rw [s.shift_f]
  simp only [residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
  apply dvd_add
  · apply dvd_add
    · apply dvd_add
      · apply dvd_add
        · simpa only [pow_one] using at_zero (j:=1) (r:=s.M 1) s.cutR.deriv (by omega)
        · exact at_zero (cutB _ B) (by change s.M 1≤ s.d+2;omega)
      · exact at_zero (cutB _ B).deriv (by change s.M 1≤ b g B-1+3;omega)
    · exact at_zero (cutB _ B) (by change s.M 1≤ s.e+4;omega)
  · exact at_zero (cutB _ B).deriv (by change s.M 1≤ a g B-1+5;omega)
end Sect
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
