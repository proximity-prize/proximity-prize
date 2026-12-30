import ProximityPrize.SubmissionBinaryLower.JointU73
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial
open scoped Classical
variable {F:Type} [Field F] [CharP F 2]
private theorem dv78 {x:F} {l a b c p e:F[X]}
 (dl:(derivative l).eval x≠0)
 (co:a*p^2+b*p*e+c*e^2=0)
 (dv:(Polynomial.X-C x)^2∣a^32*l^2+b^32*l+c^32)
 (yn:(l*e^32+p^32).eval x≠0):
 a.eval x=0 ∧ b.eval x=0 ∧ c.eval x=0:=by
 have df (u:F[X]):derivative (u^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative u) u,CharTwo.add_self_eq_zero]
 have d2 {v:F[X]} (d:(Polynomial.X-C x)^2∣v):v.eval x=0 ∧ (derivative v).eval x=0:=by
  obtain ⟨r,rfl⟩:=d
  rw[derivative_mul,df];simp
 obtain ⟨u,v⟩:=d2 dv
 simp only[map_add,derivative_mul,u0E,df,zero_mul,mul_zero,zero_add,add_zero,eval_mul,eval_pow] at v
 have bz:b.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp v).resolve_right dl)
 simp only[eval_add,eval_mul,eval_pow,bz,zero_pow (by decide:(32:ℕ)≠0),zero_mul,add_zero] at u
 have q:=congrArg (eval x) co
 simp only[eval_add,eval_mul,eval_pow,bz,zero_mul,add_zero,eval_zero] at q
 have q32:=congrArg (fun t:F=>t^(2^5)) q
 rw[add_pow_char_pow _ _ 2,mul_pow,mul_pow,zero_pow (by decide:2^5≠0),show (2:ℕ)^5=32 by decide] at q32
 have uc:=add_right_cancel (u.trans (CharTwo.add_self_eq_zero _).symm)
 have rel:(a.eval x)^32*((l*e^32+p^32).eval x)^2=0:=by
  rw[eval_add,eval_mul,eval_pow,eval_pow,CharTwo.add_sq]
  linear_combination q32+(e.eval x)^64*uc
 have az:a.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp rel).resolve_right (pow_ne_zero _ yn))
 rw[az,zero_pow (by decide),zero_mul,zero_add] at u
 exact ⟨az,bz,eq_zero_of_pow_eq_zero u⟩
theorem order78 {x:F} {l a b c p e M J:F[X]}
 (dl:(derivative l).eval x≠0) (jn:J≠0) (mn:M≠0)
 (ident:J*M=a^32*l^2+b^32*l+c^32)
 (co:a*p^2+b*p*e+c*e^2=0)
 (sp:3≤J.rootMultiplicity x ∨ 2≤J.rootMultiplicity x ∧ (l*e^32+p^32).eval x≠0):
 32≤J.rootMultiplicity x+M.rootMultiplicity x:=by
 have d (k:ℕ) (v:k≤J.rootMultiplicity x):(Polynomial.X-C x)^k∣a^32*l^2+b^32*l+c^32:=by
  rw[←ident]
  exact dvd_mul_of_dvd_left ((le_rootMultiplicity_iff jn).mp v) _
 have vanish:a.eval x=0 ∧ b.eval x=0 ∧ c.eval x=0:=by
  rcases sp with ge|⟨ge,yn⟩
  ·exact flat67 dl (d 3 ge)
  exact dv78 dl co (d 2 ge) yn
 have step {q:F[X]} (h:q.eval x=0):(Polynomial.X-C x)^32∣q^32:=
  pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr h) _
 rw[←rootMultiplicity_mul (mul_ne_zero jn mn)]
 apply (le_rootMultiplicity_iff (mul_ne_zero jn mn)).mpr
 rw[ident]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_left (step vanish.1) _)
    (dvd_mul_of_dvd_left (step vanish.2.1) _)) (step vanish.2.2)
end ProximityPrize.SubmissionBinaryLower.ucG.A73

namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube A73
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
local notation "jK" => (algebraMap K L)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
def Credit78 (J U:K[X]) (sites:Finset L):Prop :=
 ∃ c:L→ℤ,(∑x∈sites,c x)≤6050 ∧ ∀x:L,0≤c x ∧
  (3≤(J.map jK).rootMultiplicity x ∨ 2≤(J.map jK).rootMultiplicity x ∧
    (U.map jK).rootMultiplicity x=0 → 32≤c x+((J.map jK).rootMultiplicity x:ℤ))
theorem bill78 {S:Source K} {a J U:K[X]} {γ:K} (gn:γ≠0) (un:U≠0)
 (f:Frame S 32 65536 (linear emb high3) (linear emb low3) a)
 (eq:S.J=J) (eu:S.U=C γ*U) (sites:Finset L) (bad:BadConic78 emb S.e a):Credit78 J U sites:=by
 obtain ⟨M,A,B,D₀,mn,md,lin,low⟩:=bad
 rw[mul_comm S.e,←f.ej,eq] at lin
 have jn:J≠0:=eq ▸ f.jn
 refine ⟨fun x=>((M.map jK).rootMultiplicity x:ℤ),?_,?_⟩
 ·have sum:=uj9 (M.map jK) sites
  rw[natDegree_map_eq_of_injective (jK).injective] at sum
  dsimp only
  exact_mod_cast sum.trans md
 intro x
 dsimp only
 refine ⟨by omega,?_⟩
 intro danger
 have lin':=congrArg (Polynomial.map jK) lin
 have low':=congrArg (Polynomial.map jK) low
 simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_zero] at lin' low'
 have dl:(derivative ((linear emb low3).map jK)).eval x≠0:=by
  obtain ⟨α,hα,eqα⟩:=u1v emb
  rw[derivative_map,eqα,map_C,eval_C]
  exact (map_ne_zero jK).mpr hα
 have v:=order78 dl (Polynomial.map_ne_zero (f:=jK) jn) (Polynomial.map_ne_zero (f:=jK) mn) lin' low'
 suffices 32≤(J.map jK).rootMultiplicity x+(M.map jK).rootMultiplicity x by omega
 apply v
 rcases danger with h|⟨h,z⟩
 ·exact .inl h
 refine .inr ⟨h,?_⟩
 have identity:=congrArg (Polynomial.map jK) (f.eu.symm.trans eu)
 rw[f.len,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_mul,map_C] at identity
 rw[identity,eval_mul,eval_C]
 refine mul_ne_zero ((map_ne_zero jK).mpr gn) ?_
 intro zero
 have hpos:0<(U.map jK).rootMultiplicity x:=(rootMultiplicity_pos (Polynomial.map_ne_zero un)).mpr zero
 omega

theorem charge78 (small:A73.uz1 ((algebraMap K L).comp emb)) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let m:=Mass (A.secondG B) U sites
  U.natDegree<=24576 ∨ 38464<=U.natDegree ∨ 5*m<=71546+2*(U.natDegree:ℤ) ∨ Credit78 J U sites:=by
 intro U m
 obtain ⟨S,a,f,hj,hu,dy,_,dz,bound⟩:=uAHP A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (udv emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 change B.den.natDegree=8*S.e.natDegree at dz
 by_cases lo:U.natDegree<=24576
 .exact .inl lo
 by_cases hi:38464<=U.natDegree
 .exact .inr (.inl hi)
 by_cases bad:BadConic78 emb S.e a
 .exact .inr (.inr (.inr (bill78 (pow_ne_zero 4 A.gamma_ne) (uic (c:=C A.eta) B.coprime).ne_zero f hj hu sites bad)))
 let q0:=(71546+2*S.U.natDegree)/5
 have cert:=Frame.uCDd small f (by omega) (by omega) (by omega) (.inr bad)
   6010 2 1202 5 q0 (by decide) rfl le_rfl (by omega)
   (by unfold q0;omega) (by decide) (by decide) (by unfold q0;omega) (by decide)
 have v:=bound _ cert
 refine .inr (.inr (.inl ?_))
 unfold m
 unfold q0 at v
 omega
end ProximityPrize.SubmissionBinaryLower.ucG
