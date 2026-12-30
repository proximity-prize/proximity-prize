import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
private theorem K3 (x:L) {a b c P Q ABn AQ5:EL}
 (an:a≠0) (qn:Q≠0) (jn:AQ5≠0) (ha:ord x a=3) (hb:1<=ord x b)
 (hc:c=0 \/3<=ord x c) (hq:ord x Q=7) (hj:ord x AQ5=8)
 (rel:a*ABn^2=b*P^2+c*Q^2) (det:P^2+AQ5^2=Q*ABn):
 P=0 \/6<=ord x P:=by
 by_cases pn:P=0
 .exact .inl pn
 right
 by_contra! hh
 obtain ⟨nz,od⟩:=uiJ x (pow_ne_zero 2 pn) (pow_ne_zero 2 jn)
  (by rw[Vj x pn,Vj x jn,hj];norm_num;omega)
 rw[det] at nz od
 have zn:=right_ne_zero_of_mul nz
 rw[Tp x qn zn,Vj x pn,hq] at od
 have ne:b*P^2+c*Q^2≠0:=rel ▸ mul_ne_zero an (pow_ne_zero 2 zn)
 have lo:=uhn x ne (u:=1+2*ord x P) (v:=17)
  (by
   by_cases bn:b=0
   .left;rw[bn,zero_mul]
   right;rw[Tp x bn (pow_ne_zero 2 pn),Vj x pn];norm_num;omega)
  (by
   by_cases cn:c=0
   .left;rw[cn,zero_mul]
   have cl:=hc.resolve_left cn
   right;rw[Tp x cn (pow_ne_zero 2 qn),Vj x qn,hq];norm_num;omega)
 rw[<-rel,Tp x an (pow_ne_zero 2 zn),Vj x zn,ha] at lo
 norm_num at lo od
 omega
theorem SlA (data:A.AFC B r) (input:AaX A r)
 (i:BinaryIRSProfile.Index) (two:D.k i=2) (x:L) (BTm:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (ha:ord x (ext (KT (D.gj 2)))=3)
 (hb:1<=ord x (ext (KT (D.gj 1))))
 (hq:ord x (ext (KT q))=7)
 (hk:ord x (ext A.AY2)=7):
 let M:=ext (KT LY)
 let V:=ext (iV s+KT (C (D.y i)))
 let a:=ext (KT (D.gj 2))
 let Q:=ext (KT q)
 let R0:=ext R
 let c:=ext (KT (C A.gamma))
 let rem:=a*V+(M/Q)*(c*a*R0)^2
 rem=0 \/2<=ord x rem:=by
 intro M V a Q R0 c rem
 let y:=C (D.y i)
 let P:=ext (KT (p+q*y))
 let ABn:=ext (KT (r+q*y^2))
 let d:=D.f1.eval y
 let AQ5:=M*(ext A.AY2)
 have nz (f:K[X]) (fn:f≠0):ext (KT f)≠0:=by
  apply (_root_.map_ne_zero _).mpr
  exact fun h=>fn ((IsFractionRing.injective K[X] E) (by simpa [KT] using h))
 have an:=nz _ D.ucc
 have qn:Q≠0:=nz _ input.qn
 have mn:M≠0:=nz _ (fun h=>by have t:=ucP.udu;rw[h,natDegree_zero] at t;omega)
 have kn:ext A.AY2≠0:=(_root_.map_ne_zero _).mpr data.C6Z
 have jn:AQ5≠0:=mul_ne_zero mn kn
 have hj:ord x AQ5=8:=by
  rw[Tp x mn kn,hk,ulo x ⟨i,BTm⟩];decide
 have dc:ext (KT d)=0 \/3<=ord x (ext (KT d)):=by
  by_cases dn:d=0
  .left;rw[dn,map_zero,map_zero]
  right
  have low:2*D.k i-1<=d.rootMultiplicity (BinaryIRSProfile.domain i):=
   (le_rootMultiplicity_iff dn).mpr (uqS i)
  rw[BTm,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective]
  omega
 obtain ⟨ps,rs⟩:=urZ p q r y input.p2 input.q2 input.r2
 have eq:=IDB (D.gj 2) (D.gj 1) d (p+q*y) q (r+q*y^2) ps input.q2 rs
 rw[add_assoc,CharTwo.add_eq_zero] at eq
 have rel:=congrArg (fun v:K[X]=>ext (KT v)) eq
 simp only[map_add,map_mul,map_pow] at rel
 have det:P^2+AQ5^2=Q*ABn:=by
  have dd:=congrArg (fun v:E=>ext v) data.det
  simp only[udG,map_div₀,map_add,map_pow,map_mul] at dd
  rw[div_eq_iff (pow_ne_zero 2 mn)] at dd
  unfold P AQ5 ABn Q M
  rw[mul_pow,mul_comm _ ((ext A.AY2)^2),<-dd]
  simp only[map_add,map_mul,map_pow,add_pow_char _ _ 2]
  linear_combination (ext (KT p))^2*CharTwo.two_eq_zero (R:=EL)
 have KX:=K3 x (P:=P) (ABn:=ABn) an qn jn ha hb dc hq hj (by simpa only[P,ABn,Q,map_add,map_mul,map_pow] using rel) det
 have K2:rem=a*P/Q:=by
  unfold rem V P
  rw[A.line]
  simp only[map_add,map_mul,map_div₀,map_pow]
  change a*(ext (KT p)/Q+c^2*M*a*R0^2/Q+ext (KT y))+
   M/Q*(c*a*R0)^2=a*(ext (KT p)+Q*ext (KT y))/Q
  field_simp[qn]
  linear_combination M*(c*a*R0)^2*CharTwo.two_eq_zero (R:=EL)
 rw[K2]
 by_cases pn:P=0
 .left;rw[pn,mul_zero,zero_div]
 right
 rw[AOi x (mul_ne_zero an pn) qn,Tp x an pn,ha,hq]
 have:=KX.resolve_left pn
 omega
