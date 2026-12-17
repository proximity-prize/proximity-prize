import ProximityPrize.SubmissionBinaryLower.BlockDarbouxEven51
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open Jet51
variable {h f A B g p:L[X][X]}
section
theorem quartic_bez (a b c u v z:L[X]) (p:u^2=(a*c).derivative)
    (q:v^2=(a*b).derivative) (r:z^2=(b*c).derivative) (n:u^2+v*z≠0):
    ∃t:L[X],t≠0 ∧ ∃m l:L[X][X],C t=quartic a b c*m+dXBi (quartic a b c)*l:=by
   have e (x y s:L[X]) (a:s^2=(x*y).derivative):
       (C s:L[X][X])^2=C x*C y.derivative-C x.derivative*C y:=by
      rw [←map_pow,a,derivative_mul,map_add,map_mul,map_mul,CharTwo.sub_eq_add,add_comm]
   have p':=e a c u p
   have q':=e a b v q
   have r':=e b c z r
   let T:L[X][X]:=C u^2-C v^2*X^2
   refine ⟨(u^2+v*z)*(u^2-v*z),mul_ne_zero n (by rw [CharTwo.sub_eq_add];exact n),
      C b.derivative*C v^2-C a.derivative*T,C a*T-C b*C v^2,?_⟩
   rw [quartic_dx,map_mul,map_add,map_sub,map_pow,map_mul]
   rw [show (C u^2+C v*C z)*(C u^2-C v*C z)=
       (C u^2)^2-(C v:L[X][X])^2*C z^2 by ring]
   unfold T quartic
   rw [p',q',r']
   ring
#print axioms quartic_bez

end
section
theorem quartic_mid (a b c:L[X]):
    hasseDeriv 2 (quartic a b c)=C b:=by
   rw [quartic,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,map_add,map_add,
       hasseDeriv_monomial,hasseDeriv_monomial,hasseDeriv_C _ _ (by decide),
       CharTwo.natCast_eq_mod (Nat.choose 4 2),show Nat.choose 4 2%2=0 by decide,
       Nat.cast_zero,zero_mul,monomial_zero_right,zero_add,add_zero,show Nat.choose 2 2=1 by decide,Nat.cast_one,one_mul]
   rfl
#print axioms quartic_mid

end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
