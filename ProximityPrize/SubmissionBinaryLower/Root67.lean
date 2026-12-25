import ProximityPrize.SubmissionBinaryLower.Levels67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem twice67 (p q:F[X]):
 hasseDeriv 2 (p*q)=p*hasseDeriv 2 q+derivative p*derivative q+hasseDeriv 2 p*q:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp [Finset.sum_range_succ]

private theorem dSquare67 (p:F[X]):derivative (p^2)=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]

private theorem d2Square67 (p:F[X]):hasseDeriv 2 (p^2)=(derivative p)^2:=by
 rw[pow_two,twice67,pow_two,mul_comm (hasseDeriv 2 p) p,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add]

theorem dBlock67 (a:F[X]):derivative (a^64)=0:=by
 rw[show (64:ℕ)=32*2 by decide,pow_mul,dSquare67]
private theorem d2Block67 (a:F[X]):hasseDeriv 2 (a^64)=0:=by
 rw[show (64:ℕ)=(16*2)*2 by decide,pow_mul,d2Square67,pow_mul,dSquare67]
 simp

private theorem vanish3 {x:F} {u:F[X]} (dv:(Polynomial.X-C x)^3∣u):
 u.eval x=0 ∧ (derivative u).eval x=0 ∧ (hasseDeriv 2 u).eval x=0:=by
 obtain ⟨p,rfl⟩:=dv
 rw[pow_succ,twice67,twice67,derivative_mul,derivative_mul,dSquare67]
 simp [eval_add,eval_mul]

theorem flat67 {a b c l:F[X]} {x:F} (dl:(derivative l).eval x≠0)
 (dv:(Polynomial.X-C x)^3∣a^64*l^2+b^64*l+c^64):
 a.eval x=0 ∧ b.eval x=0 ∧ c.eval x=0:=by
 obtain ⟨u,v,w⟩:=vanish3 dv
 simp only[map_add,derivative_mul,dBlock67,dSquare67,zero_mul,mul_zero,zero_add,
   add_zero,eval_mul,eval_pow] at v
 have bz:b.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp v).resolve_right dl)
 simp only[map_add,twice67,dBlock67,d2Block67,d2Square67,zero_mul,mul_zero,
   zero_add,add_zero,eval_add,eval_mul,eval_pow,bz,zero_pow (by decide:(64:ℕ)≠0)] at w
 have az:a.eval x=0:=eq_zero_of_pow_eq_zero
   ((mul_eq_zero.mp w).resolve_right (pow_ne_zero _ dl))
 simp only[eval_add,eval_mul,eval_pow,bz,az,zero_pow (by decide:(64:ℕ)≠0),
    zero_mul,zero_add] at u
 exact ⟨az,bz,eq_zero_of_pow_eq_zero u⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
