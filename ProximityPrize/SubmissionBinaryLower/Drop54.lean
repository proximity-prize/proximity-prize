import ProximityPrize.SubmissionBinaryLower.FourthLocal51
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401Params
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
section
variable {F:Type*} [Field F] [CharP F 2]
private theorem bits54 (i:ℕ) (hi:1≤ i) (hu:i≤16) :
 i=1∨i=2∨i=4∨i=8∨i=16∨∃j:ℕ,0<j∧j< i∧Nat.choose i j%2=1:=by
 have proof:∀ i:Fin 17,1≤ i.val →
  i.val=1∨i.val=2∨i.val=4∨i.val=8∨i.val=16∨
  ∃j:Fin 17,0<j.val∧j.val< i.val∧Nat.choose i.val j.val%2=1:=by decide
 rcases proof ⟨i,by omega⟩ hi with h|h|h|h|h|⟨j,h⟩
 ·exact .inl h
 ·exact .inr (.inl h)
 ·exact .inr (.inr (.inl h))
 ·exact .inr (.inr (.inr (.inl h)))
 ·exact .inr (.inr (.inr (.inr (.inl h))))
 exact .inr (.inr (.inr (.inr (.inr ⟨j.val,h⟩))))
private theorem odd54 (p:F[X]) (n:ℕ) (h:n%2=1):n • p=p:=by
 have hh:2*(n/2)+1=n:=by omega
 conv_lhs => rw [←hh]
 rw [add_smul,mul_comm,mul_smul,two_smul,CharTwo.add_self_eq_zero,smul_zero,zero_add,one_smul]
private theorem decomp54 (J:F[X]) (i j:ℕ) (hj:j< i) (ho:Nat.choose i j%2=1)
  (z:hasseDeriv (i-j) J=0):hasseDeriv i J=0:=by
 have a:=congrArg (fun m:F[X] →ₗ[F] F[X]=>m J) (hasseDeriv_comp (R:=F) j (i-j))
 simp only [LinearMap.comp_apply,z,map_zero,LinearMap.smul_apply,show j+(i-j)=i by omega,odd54 _ _ ho] at a
 exact a.symm
private theorem lift54 (A B J:F[X]) (bn:B≠0) (eq:J=A*B^31)
  (i:ℕ) (hi:1≤ i) (hu:i≤16)
  (low:∀j:ℕ,1≤j→j< i→hasseDeriv j J=0)
  (hz:hasseD i A B=0):hasseDeriv i J=0:=by
 have r:hasseDeriv i (B*J)=B*hasseDeriv i J+hasseDeriv i B*J:=by
  rw [hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hi)]
  ·simp
  intro j hj jp
  rw [low (i-j) (by have:=Finset.mem_range.mp hj;omega) (by omega),mul_zero]
 have b:B*J=B^(2^5)*A:=by rw [eq];norm_num;ring
 rw [b,order43_frob _ _ _ _ (by norm_num;omega),ite_eq_right (by norm_num;omega),add_zero] at r
 have h0:B^32*hasseDeriv i A=hasseDeriv i B*J:=by
  rw [eq]
  unfold hasseD at hz
  have hh:B*hasseDeriv i A=A*hasseDeriv i B:=by
   rw [eq_neg_of_add_eq_zero_left hz,CharTwo.neg_eq]
  rw [show (32:ℕ)=31+1 by decide,pow_succ,mul_assoc,hh]
  ring
 apply (mul_eq_zero.mp _).resolve_left bn
 rw [show (2:ℕ)^5=32 by decide,h0] at r
 exact add_right_cancel (r.symm.trans (zero_add _).symm)
theorem difference54 (x:F) (A B:F[X]) (an:A≠0) (bn:B≠0)
  (d1:hasseD 1 A B=0) (d2:hasseD 2 A B=0) (d4:hasseD 4 A B=0)
  (d8:hasseD 8 A B=0) (d16:hasseD 16 A B=0):
  (mult x A-mult x B)%32=0:=by
 let J:=A*B^31
 have jn:J≠0:=mul_ne_zero an (pow_ne_zero _ bn)
 have der (i:ℕ) (hi:1≤ i) (hu:i≤16):hasseDeriv i J=0:=by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
   have low (j:ℕ) (a:1≤j) (b:j< i):=ih j b a (by omega)
   rcases bits54 i hi hu with rfl|rfl|rfl|rfl|rfl|⟨j,hj,lt,odd⟩
   ·exact lift54 A B J bn rfl _ hi hu low d1
   ·exact lift54 A B J bn rfl _ hi hu low d2
   ·exact lift54 A B J bn rfl _ hi hu low d4
   ·exact lift54 A B J bn rfl _ hi hu low d8
   ·exact lift54 A B J bn rfl _ hi hu low d16
   exact decomp54 J i j lt odd (low _ (by omega) (by omega))
 have flat:mult x J % 32=0:=by
  refine order_zero x J 1 jn one_ne_zero 5 ?_ (by simp [mult])
  intro i hi
  have hp:1≤2^i:=by exact Nat.one_le_pow _ _ (by decide)
  have hl:2^i≤16:=Nat.pow_le_pow_right (by decide:0<2) (by omega:i≤4)
  rw [hasseD,der _ hp hl,hasseDeriv_apply_one _ hp,mul_zero,mul_zero,add_zero]
 rw [show J=A*B^31 from rfl,mult_mul x an (pow_ne_zero _ bn),mult_pow x bn] at flat
 norm_num at flat
 omega
end

namespace Site
variable {d h e n l u a r A B y s v:ℤ}
def Triple54 (B u e n a v:ℤ):Prop:=
 v=0∨(v=1∧1≤B∧3+u≤e∧n=1∧1≤a)
theorem drop2 (p:Site d h e n l u a r A B y s)
  (tri:min (4*A) (n+4*B)≤a+e)
  (tr:Triple54 B u e n a v)
  (flat:B=0→A%2=0) (w:ℤ) (wn:0≤w) (lo:A+B-2≤w):
  d+2*u+2*v≤2*e+2*s+w:=by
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
theorem drop8 (p:Site d h e n l u a r A B y s)
  (tri:min (4*A) (n+4*B)≤a+e)
  (tr:Triple54 B u e n a v)
  (flat:B=0→A%8=0) (w:ℤ) (wn:0≤w) (lo:A+B-8≤w):
  12*(d+2*u)+20*v≤9*A+13*B+8*e+w:=by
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
theorem drop16 (p:Site d h e n l u a r A B y s)
  (tri:min (4*A) (n+4*B)≤a+e)
  (tr:Triple54 B u e n a v)
  (flat:B=0→A%16=0) (w:ℤ) (wn:0≤w) (lo:A+B-16≤w):
  8*(d+2*u)+21*v≤6*A+8*B+8*e+w:=by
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
theorem drop32 (p:Site d h e n l u a r A B y s)
  (tri:min (4*A) (n+4*B)≤a+e)
  (tr:Triple54 B u e n a v)
  (flat:(A-B)%32=0): 16*(d+2*u)+32*v≤13*A+19*B+3*e:=by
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
