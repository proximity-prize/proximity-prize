import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayers6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open scoped Classical
set_option maxHeartbeats 280000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => algebraMap K L
local notation "ext" => extend jK
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun e=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using e))
private theorem mn:LY≠0:=fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
theorem SSF (D:Mt) (bn:D.gj 1≠0) (x:L):
  -oM D x<=ord x (ext (udN D)):=by
 have an:ext (KT (D.gj 2))≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bn':ext (KT (D.gj 1))≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have M:ext (KT LY)≠0:=(_root_.map_ne_zero ext).mpr (nz _ mn)
 have Bvh:0<=ord x (ext (KT (D.gj 2))):=by rw[ucj];positivity
 have Pij:0<=ord x (ext (KT (D.gj 1))):=by rw[ucj];positivity
 have nonneg:0<=oM D x:=by unfold oM;split<;>omega
 unfold udN
 rw[map_div₀,map_mul,map_mul,AOi x (mul_ne_zero an bn') M,Tp x an bn']
 by_cases loc:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 .obtain ⟨i,ix⟩:=loc
  have mo:=ulo x ⟨i,ix⟩
  by_cases high:2<=D.k i
  .have AGG:1<=ord x (ext (KT (D.gj 1))):=by
    rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
    exact_mod_cast (rootMultiplicity_pos bn).mpr (upT i high)
   omega
  .have al:oM D x=1:=by
    unfold oM
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   omega
 .rw[usX x loc]
  omega
namespace Ym
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem u15 (A:Ym s p q R T) (bn:D.gj 1≠0) (x:L):
  -oM D x<=ord x (ext A.Ow.next)/\
  0<=ord x (ext (A.Ow.next*KT A.Y)):=by
 have sep:A.Y.Separable:=uic A.Ow.coprime
 have yb:ord x (ext (KT A.Y))<=1:=by
  rw[ucj]
  exact_mod_cast rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
 have yz:0<=ord x (ext (KT A.Y)):=by rw[ucj];positivity
 have K3:ext (KT A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz _ sep.ne_zero)
 have fne:ext A.Ow.next≠0:=(_root_.map_ne_zero ext).mpr A.Ow.next_ne
 have fac:ext (udN D)=(ext A.Ow.next)^2*ext (KT A.Y):=by
  have fEq:udN D=A.Ow.next^2*KT A.Y:=A.Ow.factor
  calc
   _=ext (A.Ow.next^2*KT A.Y):=congrArg ext fEq
   _=_:=by rw[map_mul,map_pow]
 have h:=SSF D bn x
 rw[fac,Tp x (pow_ne_zero 2 fne) K3,Vj x fne] at h
 have allow:oM D x=0\/oM D x=1:=by
  unfold oM
  split<;>simp
 refine ⟨by omega,?_⟩
 rw[map_mul,Tp x fne K3]
 omega
theorem G1w (A:Ym s p q R T) (bn:D.gj 1≠0)
  (x:L) (pn:A.P≠0):0<=ord x (ext A.P):=by
 let f:=ext (A.Ow.next*KT A.Y)
 have n:ext A.P≠0:=(_root_.map_ne_zero ext).mpr pn
 have fD:Ou f=(ext A.P)^2:=by
  unfold f
  rw[uh8]
  change ext (A.P^2)=(ext A.P)^2
  exact map_pow ext _ _
 have K2:Ou f≠0:=fD ▸ pow_ne_zero 2 n
 have fn:f≠0:=fun z=>K2 (by
  rw[z]
  have h:=uhJ (0:FractionRing L[X])
  simpa using h)
 have low:=ugV x fn K2
 rw[fD,Vj x n] at low
 have K7:=(A.u15 bn x).2
 change 0<=ord x f at K7
 omega
theorem STx (A:Ym s p q R T) (bn:D.gj 1≠0) (x:L):
  -oM D x<=ord x (ext (ABB A.Ow.next)):=by
 let u:=ext (ABB A.Ow.next)
 let f:=ext A.Ow.next
 have un:u≠0:=(_root_.map_ne_zero ext).mpr A.FD2
 have fn:f≠0:=(_root_.map_ne_zero ext).mpr A.Ow.next_ne
 have fd:Ou f=u^2:=by
  change Ou (ext A.Ow.next)=_
  rw[uh8]
  exact map_pow ext _ _
 have dn:Ou f≠0:=fd ▸ pow_ne_zero 2 un
 have low:=ugV x fn dn
 rw[fd,Vj x un] at low
 have MDp:=(A.u15 bn x).1
 change -oM D x<=ord x f at MDp
 change -oM D x<=ord x u
 have n:0<=oM D x:=by unfold oM;split<;>omega
 omega
theorem Fli (A:Ym s p q R T) (bn:D.gj 1≠0)
  (qn:q≠0) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  A.G.natDegree=524288+A.Ow.den.natDegree:=by
 have on:ABB (udN D)≠0:=by
  rw[A.Ow.odd_eq]
  exact mul_ne_zero A.Ow.next_ne (pow_ne_zero 2 (nz _ A.Ow.ASI))
 have gne:A.G≠0:=fun gz=>nz q qn (by
  have eq:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
  rw[eq,gz,map_zero,zero_pow (by decide),mul_zero])
 have d:=utm bn q qn q2 width on
 have eg:=congrArg Mb A.Ow.tX
 have eo:=congrArg Mb A.Ow.odd_eq
 change Mb (KT q)=Mb (A.Ow.next*(KT A.G)^2) at eg
 change Mb (ABB (udN D))=
  Mb (A.Ow.next*(KT A.Ow.den)^2) at eo
 rw[uc8 A.Ow.next_ne (pow_ne_zero 2 (nz _ gne)),
  udA (nz _ gne),AAJ,AAJ] at eg
 rw[uc8 A.Ow.next_ne (pow_ne_zero 2 (nz _ A.Ow.ASI)),
  udA (nz _ A.Ow.ASI),AAJ] at eo
 omega
private theorem K5 (D:Mt) (v:E) (vn:v≠0)
  (h:∀ x:L,-oM D x<=ord x (ext v)):
  -((D.n0+D.n1:ℕ):ℤ)<=Mb v:=by
 let V:=ext v
 let ON:=(ratModel V).denom.roots.toFinset
 have ACa:=uxK V ON Finset.Subset.rfl
 have jJ:∀ x∈ON,((-ord x V).toNat:ℤ)<=oM D x:=by
  intro x _
  have hx:=h x
  change -oM D x<=ord x V at hx
  have low:0<=oM D x:=by unfold oM;split<;>omega
  omega
 have m:=Finset.sum_le_sum jJ
 rw[<-Nat.cast_sum,ACa] at m
 have d:=m.trans (umP D ON)
 rw[<-uec jK v vn]
 change -((D.n0+D.n1:ℕ):ℤ)<=((ratModel V).num.natDegree:ℤ)-(ratModel V).denom.natDegree
 omega
theorem STw (A:Ym s p q R T) (bn:D.gj 1≠0):
  -((D.n0+D.n1:ℕ):ℤ)<=Mb (ABB A.Ow.next):=
 K5 D _ A.FD2 (A.STx bn)
end Ym
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
section Extension
variable {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
variable [PerfectRing F 2] [PerfectRing L 2]
theorem uts (j:F→+*L) (v:FractionRing F[X]):
  ABB (extend j v)=extend j (ABB v):=by
 have h:(ABB (extend j v))^2=(extend j (ABB v))^2:=by
  change Ou (extend j v)=(extend j (ABB v))^2
  rw[uh8,<-map_pow]
  rfl
 exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=>e.trans (CharTwo.neg_eq _))
theorem SiR (j:F→+*L) (v:FractionRing F[X]):
  Bav (extend j v)=extend j (Bav v):=by
 have h:=congrArg (extend j) (utC v)
 simp only[map_add,map_mul,map_pow] at h
 change extend j v=(extend j (Bav v))^2+
  extend j ((algebraMap F[X] (FractionRing F[X])) Polynomial.X)*
   (extend j (ABB v))^2 at h
 rw[BJl,Polynomial.map_X] at h
 exact (u2o h).1
end Extension
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "ι" => (algebraMap L[X] G)
local notation (priority := high) "X" => Polynomial.X
private theorem K6 (x:L) {a b:K[X]} (WU:IsCoprime a b):
  (ext (KT b)≠0/\ord x (ext (KT b))=0) \/
  (ext (KT a)≠0/\ord x (ext (KT a))=0):=by
 have unit_at (p:K[X]) (h:(p.map jK).eval x≠0):
   ext (KT p)≠0/\ord x (ext (KT p))=0:=by
  have n:p≠0:=fun e=>h (by rw[e,Polynomial.map_zero,eval_zero])
  have q:KT p≠0:=fun e=>n ((IsFractionRing.injective K[X] E) (by simpa [KT] using e))
  exact ⟨(_root_.map_ne_zero ext).mpr q,by rw[ucj,rootMultiplicity_eq_zero h,Nat.cast_zero]⟩
 by_cases h:(b.map jK).eval x≠0
 .exact Or.inl (unit_at b h)
 right
 apply unit_at a
 intro z
 obtain ⟨u,v,e⟩:=WU
 have hh:=congrArg (fun p:K[X]=>(p.map jK).eval x) e
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,eval_mul,
  eval_one,z,not_not.mp h,mul_zero,add_zero] at hh
 exact zero_ne_one hh
namespace Ym
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem Mw0 (A:Ym s p q R T) (Cn:A.Bjj≠0) (x:L):
  ext A.P≠0/\ext A.Q≠0/\
  let d:=ord x (ext A.Ow.next)/2
  d<=ord x (ext A.P)/\d<=ord x (ext A.Q)/\
  d+(ord x (ext A.P)-d)/2<=ord x (ext A.Bjj)/\
  d+(ord x (ext A.Q)-d)/2<=ord x (ext A.Bjj):=by
 let V:=Bav A.Ow.next+KT (C A.eta)*KT (X:K[X])*ABB A.Ow.next
 let f:=ext A.Ow.next
 let v:=ext V
 let g:=ext (KT (C A.gamma))
 let y:=ext (KT A.Ow.num)
 let d:=ext (KT A.Ow.den)
 let nu:=ext (KT A.nu)
 let eta:=ext (KT (C A.eta))
 have gn:g≠0:=(_root_.map_ne_zero ext).mpr
  (fun z=>(C_ne_zero.mpr A.AoP) ((IsFractionRing.injective K[X] E) (by simpa [KT] using z)))
 have go:ord x g=0:=uiZ x _
 have OJ (p:K[X]):0<=ord x (ext (KT p)):=by rw[ucj];positivity
 have xx:ext (KT (X:K[X]))=ι (X:L[X]):=by
  change ext (algebraMap K[X] E (X:K[X]))=_
  rw[BJl,Polynomial.map_X]
 have K4:v=Bav f+eta*ι (X:L[X])*ABB f:=by
  unfold v V eta f
  rw[map_add,map_mul,map_mul,xx,SiR,uts]
 have Peq:ext A.P=ABB f*y^2+v*d^2:=by
  have h:A.P=ABB A.Ow.next*(KT A.Ow.num)^2+V*(KT A.Ow.den)^2:=
   ICw _ _ _ _
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change ext (ABB A.Ow.next)*y^2+v*d^2=_
  rw[<-uts]
 have Qeq:ext A.Q=g^2*v+nu^2*ABB f:=by
  have h:A.Q=(KT (C A.gamma))^2*V+(KT A.nu)^2*ABB A.Ow.next:=
   G1W A.loc A.Ow.next
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change g^2*v+nu^2*ext (ABB A.Ow.next)=_
  rw[<-uts]
 have Ceq:ext A.Bjj=ABB (v*ABB f):=by
  change ext (ABB (V*ABB A.Ow.next))=_
  rw[<-uts,map_mul,<-uts]
 exact RiL (f:=f) (V:=v) (yn:=y) (yd:=d) (nu:=nu) (gamma:=g) (eta:=eta)
  x ((_root_.map_ne_zero ext).mpr A.Ow.next_ne) ((_root_.map_ne_zero ext).mpr Cn) gn go
  (OJ _) (OJ _) (OJ _) (OJ _) (K6 x A.Ow.coprime)
  K4 Peq Qeq Ceq
