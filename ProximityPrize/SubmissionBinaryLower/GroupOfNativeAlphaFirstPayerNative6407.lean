import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayers6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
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
attribute [local irreducible] jF
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun e=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using e))
private lemma mn:jF≠0:=fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega
lemma l5c(D:kA)(g:D.gj 1≠0)(x:L):
  -Fb D x<=ord x (ext (St D)):=by
 have e:ext (ji (D.gj 2))≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have a:ext (ji (D.gj 1))≠0:=(_root_.map_ne_zero ext).mpr (nz _ g)
 have M:ext (ji jF)≠0:=(_root_.map_ne_zero ext).mpr (nz _ mn)
 have f:0<=ord x (ext (ji (D.gj 2))):=by rw[LD];positivity
 have h:0<=ord x (ext (ji (D.gj 1))):=by rw[LD];positivity
 have d:0<=Fb D x:=by unfold Fb;split<;>omega
 unfold St
 rw[map_div₀,map_mul,map_mul,Xq x (mul_ne_zero e a) M,sC x e a]
 by_cases c: ∃ i:I,x=jK (BinaryIRSProfile.domain i)
 ·obtain⟨i,ix⟩:=c
  have m:=ulo x ⟨i,ix⟩
  by_cases b:2<=D.k i
  ·have j:1<=ord x (ext (ji (D.gj 1))):=by
    rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
    exact_mod_cast (rootMultiplicity_pos g).mpr (upT i b)
   omega
  ·have l:Fb D x=1:=by
    unfold Fb
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   omega
 ·rw[usX x c]
  omega
namespace CQ
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma u15(A:CQ s p q R T)(j:D.gj 1≠0)(x:L):
  -Fb D x<=ord x (ext A.lU.next) /\
  0<=ord x (ext (A.lU.next*ji A.Y)):=by
 have b:A.Y.Separable:=uic A.lU.coprime
 have k:ord x (ext (ji A.Y))<=1:=by
  rw[LD]
  exact_mod_cast rootMultiplicity_le_one_of_separable (b.map (f:=jK)) x
 have l:0<=ord x (ext (ji A.Y)):=by rw[LD];positivity
 have c:ext (ji A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz _ b.ne_zero)
 have a:ext A.lU.next≠0:=(_root_.map_ne_zero ext).mpr A.lU.next_ne
 have g:ext (St D)=(ext A.lU.next)^2*ext (ji A.Y):=by
  have e:St D=A.lU.next^2*ji A.Y:=A.lU.factor
  calc
   _=ext (A.lU.next^2*ji A.Y):=congrArg ext e
   _=_:=by rw[map_mul,map_pow]
 have h:=l5c D j x
 rw[g,sC x (pow_ne_zero 2 a) c,tI x a] at h
 have d:Fb D x=0\/Fb D x=1:=by
  unfold Fb
  split<;>simp
 refine⟨by omega,?_⟩
 rw[map_mul,sC x a c]
 omega
lemma dhO(A:CQ s p q R T)(e:D.gj 1≠0)
  (x:L)(j:A.P≠0):0<=ord x (ext A.P):=by
 let f:=ext (A.lU.next*ji A.Y)
 have n:ext A.P≠0:=(_root_.map_ne_zero ext).mpr j
 have d:rationalDerivative f=(ext A.P)^2:=by
  unfold f
  rw[uh8]
  change ext (A.P^2)=(ext A.P)^2
  exact map_pow ext _ _
 have a:rationalDerivative f≠0:=d ▸ pow_ne_zero 2 n
 have g:f≠0:=fun z=>a (by
  rw[z]
  have h:=uhJ (0:FractionRing L[X])
  simpa using h)
 have c:=ugV x g a
 rw[d,tI x n] at c
 have b:=(A.u15 e x).2
 change 0<=ord x f at b
 omega
lemma l7k(A:CQ s p q R T)(e:D.gj 1≠0)(x:L):
  -Fb D x<=ord x (ext (Hj A.lU.next)):=by
 let u:=ext (Hj A.lU.next)
 let f:=ext A.lU.next
 have d:u≠0:=(_root_.map_ne_zero ext).mpr A.nextOdd_ne
 have h:f≠0:=(_root_.map_ne_zero ext).mpr A.lU.next_ne
 have c:rationalDerivative f=u^2:=by
  change rationalDerivative (ext A.lU.next)=_
  rw[uh8]
  exact map_pow ext _ _
 have g:rationalDerivative f≠0:=c ▸ pow_ne_zero 2 d
 have b:=ugV x h g
 rw[c,tI x d] at b
 have a:=(A.u15 e x).1
 change -Fb D x<=ord x f at a
 change -Fb D x<=ord x u
 have n:0<=Fb D x:=by unfold Fb;split<;>omega
 omega
lemma cuo(A:CQ s p q R T)(f:D.gj 1≠0)
  (e:q≠0)(j:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  A.G.natDegree=524288+A.lU.den.natDegree:=by
 have on:Hj (St D)≠0:=by
  rw[A.lU.odd_eq]
  exact mul_ne_zero A.lU.next_ne (pow_ne_zero 2 (nz _ A.lU.abU))
 have a:A.G≠0:=fun h=>nz q e (by
  have g:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  rw[g,h,map_zero,zero_pow (by decide),mul_zero])
 have d:=utm f q e j width on
 have b:=congrArg jO A.lU.wronskian
 have c:=congrArg jO A.lU.odd_eq
 change jO (ji q)=jO (A.lU.next*(ji A.G)^2) at b
 change jO (Hj (St D))=
  jO (A.lU.next*(ji A.lU.den)^2) at c
 rw[EU A.lU.next_ne (pow_ne_zero 2 (nz _ a)),
  El (nz _ a),spatialDegree_algebraMap,spatialDegree_algebraMap] at b
 rw[EU A.lU.next_ne (pow_ne_zero 2 (nz _ A.lU.abU)),
  El (nz _ A.lU.abU),spatialDegree_algebraMap] at c
 omega
private lemma luY(D:kA)(v:E)(g:v≠0)
  (h: ∀ x:L,-Fb D x<=ord x (ext v)):
  -((D.n0+D.n1:ℕ):ℤ)<=jO v:=by
 let V:=ext v
 let a:=(ratModel V).denom.roots.toFinset
 have c:=uxK V a Finset.Subset.rfl
 have b: ∀ x∈a,((-ord x V).toNat:ℤ)<=Fb D x:=by
  intro x _
  have e:=h x
  change -Fb D x<=ord x V at e
  have f:0<=Fb D x:=by unfold Fb;split<;>omega
  omega
 have m:=Finset.sum_le_sum b
 rw[<-Nat.cast_sum,c] at m
 have d:=m.trans (umP D a)
 rw[<-uec jK v g]
 change -((D.n0+D.n1:ℕ):ℤ)<=((ratModel V).num.natDegree:ℤ)-(ratModel V).denom.natDegree
 omega
lemma l7j(A:CQ s p q R T)(a:D.gj 1≠0):
  -((D.n0+D.n1:ℕ):ℤ)<=jO (Hj A.lU.next):=
 luY D _ A.nextOdd_ne (A.l7k a)
end CQ
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
section Extension
variable {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
variable [PerfectRing F 2] [PerfectRing L 2]
lemma uts(j:F→+*L)(v:FractionRing F[X]):
  Hj (extend j v)=extend j (Hj v):=by
 have h:(Hj (extend j v))^2=(extend j (Hj v))^2:=by
  change rationalDerivative (extend j v)=(extend j (Hj v))^2
  rw[uh8,<-map_pow]
  rfl
 exact(sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=>e.trans (CharTwo.neg_eq _))
lemma mi7(j:F→+*L)(v:FractionRing F[X]):
  awj (extend j v)=extend j (awj v):=by
 have h:=congrArg (extend j) (utC v)
 simp only[map_add,map_mul,map_pow] at h
 change extend j v=(extend j (awj v))^2+
  extend j ((algebraMap F[X] (FractionRing F[X])) Polynomial.X)*
   (extend j (Hj v))^2 at h
 rw[extend_algebraMap,Polynomial.map_X] at h
 exact(u2o h).1
end Extension
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "ι" => (algebraMap L[X] G)
local notation (priority:=high) "X" => Polynomial.X
private lemma lNQ(x:L){a b:K[X]}(d:IsCoprime a b):
  (ext (ji b)≠0/\ord x (ext (ji b))=0) \/
  (ext (ji a)≠0/\ord x (ext (ji a))=0):=by
 have c (p:K[X])(h:(p.map jK).eval x≠0):
   ext (ji p)≠0/\ord x (ext (ji p))=0:=by
  have n:p≠0:=fun e=>h (by rw[e,Polynomial.map_zero,eval_zero])
  have q:ji p≠0:=fun e=>n ((IsFractionRing.injective K[X] E) (by simpa [ji] using e))
  exact⟨(_root_.map_ne_zero ext).mpr q,by rw[LD,rootMultiplicity_eq_zero h,Nat.cast_zero]⟩
 by_cases h:(b.map jK).eval x≠0
 ·exact Or.inl (c b h)
 right
 apply c a
 intro z
 obtain⟨u,v,e⟩:=d
 have f:=congrArg (fun p:K[X]=>(p.map jK).eval x) e
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,eval_mul,
  eval_one,z,not_not.mp h,mul_zero,add_zero] at f
 exact zero_ne_one f
namespace CQ
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma hIM(A:CQ s p q R T)(k:A.aAP≠0)(x:L):
  ext A.P≠0/\ext A.Q≠0 /\
  let d:=ord x (ext A.lU.next)/2
  d<=ord x (ext A.P)/\d<=ord x (ext A.Q) /\
  d+(ord x (ext A.P)-d)/2<=ord x (ext A.aAP) /\
  d+(ord x (ext A.Q)-d)/2<=ord x (ext A.aAP):=by
 let V:=awj A.lU.next+ji (C A.eta)*ji (X:K[X])*Hj A.lU.next
 let f:=ext A.lU.next
 let v:=ext V
 let g:=ext (ji (C A.gamma))
 let y:=ext (ji A.lU.num)
 let d:=ext (ji A.lU.den)
 let nu:=ext (ji A.nu)
 let eta:=ext (ji (C A.eta))
 have l:g≠0:=(_root_.map_ne_zero ext).mpr
  (fun z=>(C_ne_zero.mpr A.gamma_ne) ((IsFractionRing.injective K[X] E) (by simpa [ji] using z)))
 have m:ord x g=0:=uiZ x _
 have a (p:K[X]):0<=ord x (ext (ji p)):=by rw[LD];positivity
 have n:ext (ji (X:K[X]))=ι (X:L[X]):=by
  change ext (algebraMap K[X] E (X:K[X]))=_
  rw[extend_algebraMap,Polynomial.map_X]
 have b:v=awj f+eta*ι (X:L[X])*Hj f:=by
  unfold v V eta f
  rw[map_add,map_mul,map_mul,n,mi7,uts]
 have e:ext A.P=Hj f*y^2+v*d^2:=by
  have h:A.P=Hj A.lU.next*(ji A.lU.num)^2+V*(ji A.lU.den)^2:=
   eg5 _ _ _ _
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change ext (Hj A.lU.next)*y^2+v*d^2=_
  rw[<-uts]
 have j:ext A.Q=g^2*v+nu^2*Hj f:=by
  have h:A.Q=(ji (C A.gamma))^2*V+(ji A.nu)^2*Hj A.lU.next:=
   dhu A.loc A.lU.next
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change g^2*v+nu^2*ext (Hj A.lU.next)=_
  rw[<-uts]
 have c:ext A.aAP=Hj (v*Hj f):=by
  change ext (Hj (V*Hj A.lU.next))=_
  rw[<-uts,map_mul,<-uts]
 exact lhA (f:=f) (V:=v) (yn:=y) (yd:=d) (nu:=nu) (gamma:=g) (eta:=eta)
  x ((_root_.map_ne_zero ext).mpr A.lU.next_ne) ((_root_.map_ne_zero ext).mpr k) l m
  (a _) (a _) (a _) (a _) (lNQ x A.lU.coprime)
  b e j c
