import ProximityPrize.SubmissionBinaryLower.GroupOfFourthDrop47
set_option linter.all false
set_option Elab.async false
section ProofsFourthMass73
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
open Polynomial B6401Params
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4400
namespace Site
variable {d h e n l u a r A B y s v:ℤ}

def Exact73 (n a e A B : ℤ) : Prop :=
  (4*A≠n+4*B → a+e=min (4*A) (n+4*B)) ∧ min (4*A) (n+4*B)≤a+e
theorem clip73  (p:Site d h e n l u a r A B y s)
 (tr:Triple54 B u e n a v)
 :
 5*(d+2*u)+2*v≤4*A+4 ∧ (e=0 → 5*(d+2*u)≤4*A+2*n):=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr:0<u → r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0∨n=1 by omega) with rfl|rfl <;>
   rcases (show r=0∨r=1 by omega) with rfl|rfl <;>
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
  rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
theorem dom73  (p:Site d h e n l u a r A B y s)
 :
 d+2*u≤A:=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr:0<u → r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0∨n=1 by omega) with rfl|rfl <;>
   rcases (show r=0∨r=1 by omega) with rfl|rfl <;>
   omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   omega
  omega
theorem rem73  (p:Site d h e n l u a r A B y s)
 (tr:Triple54 B u e n a v)
 :
 5*(d+2*u)+12*v≤4*A+4*e+2*s+2*l:=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr:0<u → r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0∨n=1 by omega) with rfl|rfl <;>
   rcases (show r=0∨r=1 by omega) with rfl|rfl <;>
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
  rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
theorem adv73 (p:Site d h e n l u a r A B y s)
 (tr:Triple54 B u e n a v)
 (pc:Exact73 n a e A B) (pair:(A+B)%2=0)
:
 9*(d+2*u)+16*v≤8*A+4*e+2*s+2*l:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a≤e+2+3*n:=by omega
 have ab:(A+2≤B∧a+e=4*A) ∨ (A=B∧4*A≤a+e) ∨ (B+2≤A∧a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op dis
 have n0:0≤d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
  rcases tr with hv|⟨hv,he,hn,hn',hv'⟩ <;>
   omega
theorem wzero73  (p:Site d h e n l u a r A B y s)
 (tr:Triple54 B u e n a v)
 (pc:Exact73 n a e A B) (pair:(A+B)%2=0)
 (ne:A=2 → B≠0):
 12*(d+2*u)+24*v≤10*A+8*e+2*s+2*l:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a≤e+2+3*n:=by omega
 have ab:(A+2≤B∧a+e=4*A) ∨ (A=B∧4*A≤a+e) ∨ (B+2≤A∧a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op dis
 have n0:0≤d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
  rcases tr with hv|⟨hv,he,hn,hn',hv'⟩ <;>
   omega
theorem kzero73  (p:Site d h e n l u a r A B y s)
 (tr:Triple54 B u e n a v)
 (pc:Exact73 n a e A B) (pair:(A+B)%2=0)
 (ne:A≠B+2*(a+e)+2):
 12*(d+2*u)+12*v≤10*A+4*e+4*s+4*l:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a≤e+2+3*n:=by omega
 have ab:(A+2≤B∧a+e=4*A) ∨ (A=B∧4*A≤a+e) ∨ (B+2≤A∧a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op dis
 have n0:0≤d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
  rcases tr with hv|⟨hv,he,hn,hn',hv'⟩ <;>
   first | omega | (rcases (show A=d+2*u ∨ A=d+2*u+1 ∨ d+2*u+2≤A by omega) with ha0|ha0|ha0 <;> omega)
theorem wnz73 {w:ℤ} (p:Site d h e n l u a r A B y s)
 (tr:Triple54 B u e n a v)
 (pc:Exact73 n a e A B) (pair:(A+B)%2=0)
 (wn:0≤w) (low:A+B-2≤w) (off4:A=4 → B=0 → 4≤w):
 6*(d+2*u)+14*v≤4*A+4*e+4*s+4*l+w:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a≤e+2+3*n:=by omega
 have ab:(A+2≤B∧a+e=4*A) ∨ (A=B∧4*A≤a+e) ∨ (B+2≤A∧a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op dis
 have n0:0≤d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
  rcases tr with hv|⟨hv,he,hn,hn',hv'⟩ <;>
   omega
theorem knz73 {z:ℤ} (p:Site d h e n l u a r A B y s)
 (tr:Triple54 B u e n a v)
 (pc:Exact73 n a e A B) (pair:(A+B)%2=0)
 (lo:3*A≤z ∨ B+2*(a+e)<A ∧ 2*A+B+2*(a+e)-4≤z):
 14*(d+2*u)+39*v≤10*A+10*e+2*s+2*l+z:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a≤e+2+3*n:=by omega
 have ab:(A+2≤B∧a+e=4*A) ∨ (A=B∧4*A≤a+e) ∨ (B+2≤A∧a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op dis
 have n0:0≤d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
  rcases tr with hv|⟨hv,he,hn,hn',hv'⟩ <;>
   first | omega | (rcases (show A=d+2*u ∨ A=d+2*u+1 ∨ d+2*u+2≤A by omega) with ha0|ha0|ha0 <;> omega)
end Site
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
open Polynomial B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
def Band (t l s v:ℤ):Prop:=
 952198*t+1268503*l+86192*s≤310356000000+1095192*v ∧
 925547*t+1208279*l+33295*s≤292812000000+1140998*v ∧
 945612*t+1241240*l+71620*s≤305279000000+1097186*v

theorem gate {t l v D u T e A s:ℤ}
 (cap:Caps t l v D u T e)
 (top:2*T≤t+l)
 (upper:4*A+3*T≤2*D+4*(l+u)+4*t)
 (mark:Band t l s v) (hn:0≤s)
 (dom:D+2*u≤A)
 (rem:5*(D+2*u)+12*v≤4*A+4*e+2*s+2*l):
 t+e<D+2*u ∧
 10*A+8*e+2*s+2*l<12*(D+2*u)+24*v ∧
 10*A+4*e+4*s+4*l<12*(D+2*u)+12*v ∧
 (9*(D+2*u)+16*v≤8*A+4*e+2*s+2*l →
  ∀w z:ℤ,2*w≤t+e → 2*z≤2*A+5*(t+e) →
  6*(D+2*u)+14*v≤4*A+4*e+4*s+4*l+w →
  10*A+10*e+2*s+2*l+z<14*(D+2*u)+39*v):=by
 obtain ⟨h1,h2,h3⟩:=mark
 obtain ⟨_,_,_,_,_,_,_,_,_,_⟩:=cap
 refine ⟨?_,?_,?_,?_⟩
 ·linarith
 ·linarith
 ·linarith
 ·intro ha w z hw hz hw'
  linarith
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end ProofsFourthMass73

section ProofsFourthDivided73
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
open Polynomial B6401Params
open scoped BigOperators Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
omit [CharP F 2] in
theorem mul2 (p q:F[X]):
 hasseDeriv 2 (p*q)=hasseDeriv 0 p*hasseDeriv 2 q+hasseDeriv 1 p*hasseDeriv 1 q+hasseDeriv 2 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 2={(0,2),(1,1),(2,0)} by decide]
 simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
 <;> ring
omit [CharP F 2] in
theorem mul3 (p q:F[X]):
 hasseDeriv 3 (p*q)=hasseDeriv 0 p*hasseDeriv 3 q+hasseDeriv 1 p*hasseDeriv 2 q+hasseDeriv 2 p*hasseDeriv 1 q+hasseDeriv 3 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 3={(0,3),(1,2),(2,1),(3,0)} by decide]
 simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
 <;> ring
omit [CharP F 2] in
theorem mul4 (p q:F[X]):
 hasseDeriv 4 (p*q)=hasseDeriv 0 p*hasseDeriv 4 q+hasseDeriv 1 p*hasseDeriv 3 q+hasseDeriv 2 p*hasseDeriv 2 q+hasseDeriv 3 p*hasseDeriv 1 q+hasseDeriv 4 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 4={(0,4),(1,3),(2,2),(3,1),(4,0)} by decide]
 simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
 <;> ring
/-- Numerator for the fourth divided derivative of G/A, adjusted for
the second divided derivative of the locator.  The scaling exponent
three is important when A and G have common zeros. -/
noncomputable def knot (k A G:F[X]):F[X]:=
 A*hasseD 4 A G+(hasseDeriv 2 A+k*A)*hasseD 2 A G

theorem sq (p:F[X]):(p^2).derivative=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p]
 exact CharTwo.add_self_eq_zero _
omit [CharP F 2] in
theorem hlin (x:F) (n:ℕ) (p:F[X]):
 hasseDeriv (n+1) ((X-C x)*p)=(X-C x)*hasseDeriv (n+1) p+hasseDeriv n p:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>hasseDeriv a (X-C x)*hasseDeriv b p) (n+1)]
 rw[Finset.sum_range_succ',Finset.sum_range_succ']
 have z:(∑ j∈Finset.range n,hasseDeriv (j+1+1) (X-C x)*hasseDeriv (n+1-(j+1+1)) p)=0:=by
  apply Finset.sum_eq_zero
  intro i _
  rw[hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw[natDegree_X_sub_C];omega),zero_mul]
 rw[z,zero_add,hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,Nat.add_sub_cancel,Nat.sub_zero,add_comm]
theorem h3 {A G:F[X]} (flat:(A*G).derivative=0):
 A*hasseD 3 A G + A.derivative*hasseD 2 A G=0:=by
 have h:hasseDeriv 3 (A*G)=0:=by
  have p:=DFunLike.congr_fun (hasseDeriv_comp (R:=F) 2 1) (A*G)
  change hasseDeriv 2 (hasseDeriv 1 (A*G))=3 • hasseDeriv 3 (A*G) at p
  rw[hasseDeriv_one,flat,map_zero,show (3:ℕ)=2+1 by rfl,add_smul,one_smul,two_smul,CharTwo.add_self_eq_zero,zero_add] at p
  exact p.symm
 rw[mul3,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply,hasseDeriv_one] at h
 rw[derivative_mul] at flat
 unfold hasseD
 linear_combination A*h - hasseDeriv 2 A*flat +
  (G*hasseDeriv 2 A*A.derivative)*CharTwo.two_eq_zero (R:=F[X])

theorem scale (x:F) (k A G:F[X]) (flat:(A*G).derivative=0):
 knot k ((X-C x)*A) ((X-C x)*G)=(X-C x)^3*knot k A G:=by
 have s:=h3 flat
 have q (n:ℕ):hasseD (n+1) ((X-C x)*A) ((X-C x)*G)=
   (X-C x)^2*hasseD (n+1) A G+(X-C x)*hasseD n A G:=by
  unfold hasseD
  rw[hlin,hlin];ring
 have h:hasseD 1 A G=0:=by
  rw[hasseD,hasseDeriv_one,mul_comm G,← derivative_mul,flat]
 unfold knot
 rw[q 3,q 1,h,mul_zero,add_zero,hlin,hasseDeriv_one]
 linear_combination (X-C x)^2*s
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
open Polynomial B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
theorem prep {M A B P:F[X]}
 (lin:∀n,M.coeff n≠0 → ∃r:ℕ,n=2^r)
 (one:M.coeff 1≠0)
 (eq:P=A^4+M*B^4) (bn:B≠0):
 4*B.natDegree≤P.natDegree ∧
 (∀j:ℕ,2*(hasseD j A B).natDegree≤P.natDegree) ∧
 ∃ c:F,hasseDeriv 2 P=C c*P.derivative:=by
 have z1 (u:F[X]):hasseDeriv 1 (u^4)=0:=
  hasseDeriv_pow_two_pow_of_not_dvd 2 1 (by decide) u
 have z2 (u:F[X]):hasseDeriv 2 (u^4)=0:=
  hasseDeriv_pow_two_pow_of_not_dvd 2 2 (by decide) u
 have dp:P.derivative=C (M.coeff 1)*B^4:=by
  rw[eq,map_add,derivative_mul,← hasseDeriv_one,z1,z1,
   hasseDeriv_linearized_eq_C M lin 1 (by decide),mul_zero,add_zero,zero_add]
 have db:=Polynomial.natDegree_derivative_le P
 rw[dp,natDegree_mul (C_ne_zero.mpr one) (pow_ne_zero 4 bn),natDegree_C,natDegree_pow,zero_add] at db
 refine ⟨by omega,?_,M.coeff 2/M.coeff 1,?_⟩
 ·intro j
  have hp:A^4=M*B^4+P:=by
   rw[eq,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have h:=hasseD_degree_cap M A B P 0 j lin hp
  norm_num at h;omega
 ·have p2:hasseDeriv 2 P=C (M.coeff 2)*B^4:=by
   rw[eq,map_add,mul2,z2,z1,z2,hasseDeriv_zero,LinearMap.id_apply,
    hasseDeriv_linearized_eq_C M lin 2 (by decide),LinearMap.id_apply]
   ring
  rw[p2,dp,← mul_assoc,← map_mul,div_mul_cancel₀ _ one]

theorem expand_knot (c:F) (A B P:F[X]) (hp:hasseDeriv 2 P=C c*P.derivative):
 knot (C c^2) A (B*P^2)=
 A*hasseD 4 A B*P^2 + hasseDeriv 2 A*hasseD 2 A B*P^2 +
 A*hasseD 2 A B*P.derivative^2 + (C c^2)*A*hasseD 2 A B*P^2:=by
 have p2:hasseDeriv 2 (P^2)=P.derivative^2:=by
  simpa only [hasseDeriv_one] using hasseDeriv_sq_even 1 P
 have p4:hasseDeriv 4 (P^2)=C c^2*P.derivative^2:=by
  rw[show 4=2*2 by decide,hasseDeriv_sq_even,hp,mul_pow]
 unfold knot hasseD
 rw[mul4 B (P^2),mul2 B (P^2),p4,p2,
  hasseDeriv_sq_odd 1 P,hasseDeriv_sq_odd 0 P,hasseDeriv_zero]
 simp only [LinearMap.id_apply]
 linear_combination (A^2*B*C c^2*P.derivative^2)*CharTwo.two_eq_zero (R:=F[X])

theorem degree_knot (c:F) (A B P:F[X]) (hp:hasseDeriv 2 P=C c*P.derivative)
 (ds:∀j:ℕ,2*(hasseD j A B).natDegree≤P.natDegree):
 2*(knot (C c^2) A (B*P^2)).natDegree≤2*A.natDegree+5*P.natDegree:=by
 rw[expand_knot c A B P hp]
 have m (p q:F[X]) (j:ℕ) (u:p.natDegree≤A.natDegree) (v:q.natDegree≤P.natDegree):
   2*(p*hasseD j A B*q^2).natDegree≤2*A.natDegree+5*P.natDegree:=by
  have h:=natDegree_mul_le (p:=p*hasseD j A B) (q:=q^2)
  rw[natDegree_pow] at h
  have:=natDegree_mul_le (p:=p) (q:=hasseD j A B)
  specialize ds j;omega
 have w (p q:F[X]) (u:2*p.natDegree≤2*A.natDegree+5*P.natDegree)
  (v:2*q.natDegree≤2*A.natDegree+5*P.natDegree):
  2*(p+q).natDegree≤2*A.natDegree+5*P.natDegree:=by
  have:=natDegree_add_le p q;omega
 refine w _ _ (w _ _ (w _ _ (m A P 4 le_rfl le_rfl)
  (m _ P 2 (natDegree_hasseDeriv_le _ _) le_rfl))
  (m A _ 2 le_rfl ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)))) (m _ P 2 ?_ le_rfl)
 refine natDegree_mul_le.trans ?_
 rw[natDegree_pow,natDegree_C];omega
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
open Polynomial B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
omit [CharP F 2] in
theorem divord (x:F) {A:F[X]} (n:ℕ) (h:(n:ℤ)≤mult x A):
 (X-C x)^n∣A:=by
 exact (pow_dvd_pow _ (show n≤A.rootMultiplicity x by unfold mult at h;omega)).trans
  (pow_rootMultiplicity_dvd _ _)

omit [CharP F 2] in
theorem orddiv (x:F) {A:F[X]} (an:A≠0) (n:ℕ) (h:(X-C x)^n∣A):
 (n:ℤ)≤mult x A:=by
 obtain ⟨u,rfl⟩:=h
 have un:=right_ne_zero_of_mul an
 rw[mult_mul _ (pow_ne_zero n (X_sub_C_ne_zero _)) un]
 simp only[mult,rootMultiplicity_X_sub_C_pow];omega

omit [CharP F 2] in
theorem hdiv (x:F) (A:F[X]) (n k:ℕ) (h:(n:ℤ)+k≤mult x A):
 (X-C x)^n ∣ hasseDeriv k A:=by
 obtain ⟨p,hp⟩:=divord x (A:=A) (n+k) (by omega)
 rw[hp]
 simpa using order43_loss x p (n+k) k
theorem pair (x:F) {A B:F[X]} (an:A≠0) (bn:B≠0) (h:hasseD 1 A B=0):
 (mult x A+mult x B)%2=0:=by
 have f:(A*B).derivative=0:=by
  rw[derivative_mul,mul_comm A.derivative];simpa only[hasseD,hasseDeriv_one] using h
 have hw:hasseD 1 (A*B) 1=0:=by simp[hasseD,hasseDeriv_one,f]
 have hv:=order43_step x (A*B) 1 (mul_ne_zero an bn) (by simp) 0 (by simp) hw
 rw[←mult_mul x an bn];unfold mult;norm_num at hv;omega
theorem scale_pow (x:F) (k A G:F[X]) (r:ℕ) (flat:(A*G).derivative=0):
 knot k ((X-C x)^r*A) ((X-C x)^r*G)=(X-C x)^(3*r)*knot k A G:=by
 induction r with
 | zero=>simp
 | succ r ih=>
  have eq:(((X-C x)^r*A)*((X-C x)^r*G)).derivative=0:=by
   rw[show (X-C x)^r*A*((X-C x)^r*G)=((X-C x)^r)^2*(A*G) by ring,derivative_mul,sq,flat]
   ring
  rw[pow_succ',mul_assoc,mul_assoc,scale x k _ _ eq,ih,← mul_assoc,← pow_add]
  ring_nf
theorem shrink (x:F) {A G:F[X]} (h:(A*G).derivative=0) (k:F[X]) {r:ℕ}
 (da:(r:ℤ)≤mult x A) (dg:(r:ℤ)≤mult x G):
 ∃a g:F[X], A=(X-C x)^r*a ∧ G=(X-C x)^r*g ∧
    knot k A G=(X-C x)^(3*r)*knot k a g:=by
 obtain ⟨a,h1⟩:=divord x r da
 obtain ⟨g,h2⟩:=divord x r dg
 refine ⟨a,g,h1,h2,?_⟩
 rw[h1,h2]
 apply scale_pow
 rw[show A*G=((X-C x)^r)^2*(a*g) by rw[h1,h2];ring,derivative_mul,sq,zero_mul,zero_add] at h
 exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (pow_ne_zero r (X_sub_C_ne_zero x)))
theorem knot_ne (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (off:mult x A=mult x G+2) : knot k A G≠0:=by
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=G.rootMultiplicity x)
  (by change mult x G≤_;omega) le_rfl
 have na:a≠0:=by intro z;simp[ha,z] at an
 have ng:g≠0:=by intro z;apply gn;rw[hg,z,mul_zero]
 have nc:=pow_ne_zero (G.rootMultiplicity x) (X_sub_C_ne_zero x)
 have va:=congrArg (mult x) ha
 have vg:=congrArg (mult x) hg
 rw[mult_mul _ nc na] at va
 rw[mult_mul _ nc ng] at vg
 have u:g.eval x≠0:=by
  intro z
  obtain ⟨l,hl⟩:=dvd_iff_isRoot.mpr (show IsRoot g x from z)
  have w:=orddiv x ng 1 (by rw[pow_one];exact ⟨l,hl⟩)
  simp only[mult,rootMultiplicity_X_sub_C_pow] at vg w;omega
 have deg:a.rootMultiplicity x=2:=by
  simp only[mult,rootMultiplicity_X_sub_C_pow] at va off;omega
 obtain ⟨b,hb⟩:=pow_rootMultiplicity_dvd a x
 rw[deg] at hb
 have nb:b≠0:=by intro z;simp[hb,z] at na
 have un:b.eval x≠0:=by
  intro z
  have w:=orddiv x nb 1 (by rw[pow_one];exact dvd_iff_isRoot.mpr z)
  have aa:=congrArg (mult x) hb
  rw[mult_mul _ (pow_ne_zero 2 (X_sub_C_ne_zero x)) nb] at aa
  simp only[mult,rootMultiplicity_X_sub_C_pow] at aa w;omega
 have z:a.eval x=0:=by simp[hb]
 have z2:(hasseDeriv 2 a).eval x=b.eval x:=by
  rw[hb,mul2,show hasseDeriv 2 ((X-C x)^2)=(1:F[X]) by
   have u:=hasseDeriv_sq_even 1 (X-C x);rw[mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] at u;exact u]
  simp[hasseDeriv_zero,hasseDeriv_one,sq]
 rw[he]
 apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
 intro heq
 have:=congrArg (eval x) heq
 simp[knot,hasseD,z,z2,un,u] at this
theorem knot_order (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (hn:knot k A G≠0):
 3*mult x A≤mult x (knot k A G) ∨ mult x G<mult x A ∧
 2*mult x A+mult x G-4≤mult x (knot k A G):=by
 by_cases le:mult x A≤mult x G
 ·left
  obtain ⟨a,g,_,_,he⟩:=shrink x h k (r:=A.rootMultiplicity x) le_rfl le
  have r:=orddiv x hn (3*A.rootMultiplicity x) ⟨_,he⟩
  simpa only[Nat.cast_mul,Nat.cast_ofNat,mult] using r
 right;refine ⟨by omega,?_⟩
 let n:=G.rootMultiplicity x
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=n)
  (by change mult x G≤_;omega) le_rfl
 have na:a≠0:=by intro z;simp[ha,z] at an
 have va:=congrArg (mult x) ha
 rw[mult_mul _ (pow_ne_zero n (X_sub_C_ne_zero _)) na] at va
 have nz:knot k a g≠0:=by intro hz;apply hn;rw[he,hz,mul_zero]
 rw[he,mult_mul _ (pow_ne_zero _ (X_sub_C_ne_zero _)) nz]
 let r:=a.rootMultiplicity x
 let p:=X-C x
 have ax:p^r∣a:=pow_rootMultiplicity_dvd _ _
 have ax2:p^(r-2)∣hasseDeriv 2 a:=by
  obtain ⟨t,ht⟩:=ax
  rw[ht];exact order43_loss x t r 2
 have ax4:p^(r-4)∣hasseDeriv 4 a:=by
  obtain ⟨t,ht⟩:=ax
  rw[ht];exact order43_loss x t r 4
 have t2:p^(r-2)∣a:=(pow_dvd_pow _ (by omega:r-2≤r)).trans ax
 have t4:p^(r-4)∣a:=(pow_dvd_pow _ (by omega:r-4≤r)).trans ax
 have vk:p^(2*r-4)∣knot k a g:=by
  unfold knot hasseD
  apply dvd_add
  ·refine (pow_dvd_pow _ (show 2*r-4≤r+(r-4) by omega)).trans ?_
   rw[pow_add];exact mul_dvd_mul ax (dvd_add (dvd_mul_of_dvd_right ax4 _) (dvd_mul_of_dvd_left t4 _))
  ·refine (pow_dvd_pow _ (show 2*r-4≤r-2+(r-2) by omega)).trans ?_
   rw[pow_add];exact mul_dvd_mul (dvd_add ax2 (dvd_mul_of_dvd_right t2 _))
    (dvd_add (dvd_mul_of_dvd_right ax2 _) (dvd_mul_of_dvd_left t2 _))
 have ov:=orddiv x nz (2*r-4) vk
 simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_mul,Nat.cast_ofNat] at va ov ⊢
 unfold n at va ⊢;unfold r at ov;omega
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
open Polynomial B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
theorem flat_prod {A B:F[X]} (P:F[X]) (h:hasseD 1 A B=0):
 (A*(B*P^2)).derivative=0:=by
 rw[←mul_assoc,derivative_mul,sq,derivative_mul,mul_comm A.derivative]
 rw[hasseD,hasseDeriv_one] at h
 rw[h];ring

theorem w_order (x:F) (A B:F[X]) (n:ℕ) (hn:hasseD n A B≠0):
 mult x A+mult x B-(n:ℤ)≤mult x (hasseD n A B):=by
 let a:=A.rootMultiplicity x
 let b:=B.rootMultiplicity x
 let p:=X-C x
 have piece (RR TT:F[X]) :
  p^(TT.rootMultiplicity x + (RR.rootMultiplicity x-n))∣TT*hasseDeriv n RR:=by
  rw[pow_add]
  refine mul_dvd_mul (pow_rootMultiplicity_dvd _ _) ?_
  obtain ⟨u,h⟩:=pow_rootMultiplicity_dvd RR x
  have eq:=congrArg (hasseDeriv n) h
  rw[eq]
  exact order43_loss x u (RR.rootMultiplicity x) n
 have k:p^(a+b-n)∣hasseD n A B:=by
  unfold hasseD
  apply dvd_add
  ·exact (pow_dvd_pow _ (by unfold a b;omega)).trans (piece A B)
  ·exact (pow_dvd_pow _ (by unfold a b;omega)).trans (piece B A)
 have:=orddiv x hn (a+b-n) k
 unfold a b at this;unfold mult at *;omega

theorem w_extra (x:F) (A B:F[X]) (hn:hasseD 2 A B≠0)
 (va:mult x A=4) : 4≤mult x (hasseD 2 A B):=by
 obtain ⟨u,e⟩:=divord x (A:=A) 4 (by omega)
 apply orddiv x hn 4
 unfold hasseD
 rw[e,mul2]
 let p:=X-C x
 have z1:hasseDeriv 1 (p^4)=0:=hasseDeriv_pow_two_pow_of_not_dvd 2 1 (by decide) _
 have z2:hasseDeriv 2 (p^4)=0:=hasseDeriv_pow_two_pow_of_not_dvd 2 2 (by decide) _
 unfold p at z1 z2
 rw[z1,z2,zero_mul,zero_mul,add_zero,add_zero,hasseDeriv_zero,LinearMap.id_apply]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem w_zero (x:F) {A B:F[X]} (an:A≠0) (bn:B≠0)
 (h:hasseD 2 A B=0) (va:mult x A=2) (vb:mult x B=0):False:=by
 have hu:B.eval x≠0:=by
  intro hz
  exact bn (rootMultiplicity_eq_zero_iff.mp (show B.rootMultiplicity x=0 by unfold mult at vb;omega) hz)
 have u:A.rootMultiplicity x=2:=by unfold mult at va;omega
 have j:=order43_step x A B an hu 1 (by rw[u];decide) h
 rw[u] at j;contradiction
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
open Polynomial B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
omit [CharP F 2] in
theorem moveLin (i:BinaryIRSProfile.Field →+* F) (R:BinaryIRSProfile.Field[X])
 (h:IsLinearized R ∧ R.coeff 1≠0):
 (∀n,(R.map i).coeff n≠0 → ∃r:ℕ,n=2^r) ∧ (R.map i).coeff 1≠0:=by
 constructor
 ·intro n hn
  exact h.1 n (by intro z;apply hn;rw[coeff_map,z,map_zero])
 ·rw[coeff_map];exact (map_ne_zero_iff i i.injective).mpr h.2
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end ProofsFourthDivided73
