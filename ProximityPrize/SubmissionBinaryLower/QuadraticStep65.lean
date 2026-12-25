import ProximityPrize.SubmissionBinaryLower.QuadraticRes65
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
open B6444Field
open Polynomial hiding leval
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "φ" => (algebraMap BF64 K)
theorem degreeL:l.natDegree≤64:=linear_degree_le φ low5 6 (by decide)
theorem degreeH:h.natDegree≤64:=linear_degree_le φ lower65 6 (by decide)
def makeN (a b c:K[X]):K[X]:=a^128+b^128*l+c^128*l^2
theorem degreeN {a b c:K[X]} (da:a.natDegree≤4) (db:b.natDegree≤3) (dc:c.natDegree≤3):
 (makeN a b c).natDegree≤512:=by
 have dl:=degreeL
 unfold makeN
 refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
  (max_le ?_ (natDegree_mul_le.trans ?_))) (natDegree_mul_le.trans ?_)) <;>
  simp only [natDegree_pow] <;> omega
theorem rootStep {R:Type} [CommRing R] [CharP R 2] (e p L W T a b c d g k:R)
 (he:IsUnit e) (j:(W+T^128)*e+p=0) (u:L*e^128+p^128=0)
 (q:(a+d*T)*e^2+(b+g*T)*(p*e)+(c+k*T)*p^2=0):
 e*(a^128+b^128*L+c^128*L^2+W*(d^128+g^128*L+k^128*L^2))+p*(d^128+g^128*L+k^128*L^2)=0:=by
 let w:=W+T^128
 have jp:p=w*e:=(CharTwo.add_eq_zero.mp j).symm
 rw[jp,mul_pow] at u
 have up:= (he.pow 128).mul_right_cancel (CharTwo.add_eq_zero.mp u)
 rw[jp] at q
 have q0:a+b*w+c*w^2+T*(d+g*w+k*w^2)=0:=by
  apply (he.pow 2).mul_right_cancel
  rw[zero_mul,←q];ring
 have q1:=congrArg (·^128) q0
 change (a+b*w+c*w^2+T*(d+g*w+k*w^2))^128=0^128 at q1
 rw[zero_pow (by decide:128≠0)] at q1
 have ap (s t:R):(s+t)^128=s^128+t^128:=add_pow_char_pow s t 2 7
 simp only [ap,mul_pow,show (w^2)^128=L^2 by rw[up];ring,←up] at q1
 rw[jp,show w=W+T^128 from rfl]
 rw[mul_comm (W+T^128) e, mul_assoc e (W+T^128), ←mul_add, CharTwo.add_eq_zero.mp q1,
   add_comm W,←add_mul,CharTwo.add_self_eq_zero,mul_zero]
theorem replaceStep (e p N D a b c:K[X]) (en:e≠0)
 (q:a*e^2+b*(p*e)+c*p^2=0) (w:e*(N+h*D)+p*D=0):
 a*D^2+b*(h*D^2+N*D)+c*(h^2*D^2+N^2)=0:=by
 apply mul_right_cancel₀ (pow_ne_zero 2 en)
 rw[zero_mul]
 have z:=congrArg (·*D^2) q
 change (a*e^2+b*(p*e)+c*p^2)*D^2=0*D^2 at z
 rw[zero_mul] at z
 rw[show (a*e^2+b*(p*e)+c*p^2)*D^2=a*e^2*D^2+b*(p*D)*e*D+c*(p*D)^2 by ring,
   ←CharTwo.add_eq_zero.mp w,mul_pow,add_pow_char _ _ 2] at z
 rw[←z];ring
variable {S:Source K} {p:K[X]} {M:ℕ}
theorem smallStep (f:Frame S 128 16384 (linear φ high5) l p)
 (cc:max S.e.natDegree p.natDegree≤65) (big:1000≤M) (no:¬Witness S M)
 {a0 a1 a2 b0 b1 b2:K[X]} (na:(makeN a0 a1 a2).natDegree≤512) (nb:(makeN b0 b1 b2).natDegree≤512)
 (q:(a0+b0*H)*S.e^2+(a1+b1*H)*(p*S.e)+(a2+b2*H)*p^2=0):
 let N:=makeN a0 a1 a2
 let D:=makeN b0 b1 b2
 (a0+b0*H)*D^2+(a1+b1*H)*(h*D^2+N*D)+(a2+b2*H)*(h^2*D^2+N^2)=0:=by
 apply replaceStep _ _ _ _ _ _ _ f.en q
 by_contra ne
 apply no
 apply f.witness
 refine ⟨1,by decide,_,ne,?_,?_⟩
 ·rw[Nat.mul_one]
  have dh:=degreeH
  apply Nat.lt_succ_of_le
  refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
  ·have a:=(natDegree_mul_le (p:=h) (q:=makeN b0 b1 b2))
   have b:=natDegree_add_le (makeN a0 a1 a2) (h*makeN b0 b1 b2)
   omega
  omega
 intro R _ _ σ x y nil hJ hU he
 rw[pow_one] at nil
 rw[nil,add_zero]
 rw[f.ej,split65] at hJ
 rw[f.eu,f.len] at hU
 let m:=eval₂RingHom σ x
 change m _=0 at hJ hU ⊢
 have r:=congrArg m q
 simp only[makeN,map_add,map_mul,map_pow,map_zero] at r hJ hU ⊢
 exact rootStep _ _ _ _ _ _ _ _ _ _ _ he hJ hU r
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
