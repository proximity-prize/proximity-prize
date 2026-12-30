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
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun e=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
private lemma mn:Ndom≠0:=fun z=> by
 have h:=udu;rw[z,natDegree_zero] at h;omega
lemma uCZh (D:ubN)(d:D.gj 1≠0)(x:L):
  -ucY D x<= ord x (ext (udN D)):=by
 have c:ext (planeMap (D.gj 2))≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have a:ext (planeMap (D.gj 1))≠0:=(_root_.map_ne_zero ext).mpr (nz _ d);have M:ext (planeMap Ndom)≠0:=(_root_.map_ne_zero ext).mpr (nz _ mn);have g:0<= ord x (ext (planeMap (D.gj 2))):=by rw[ucj];positivity
 have h:0<= ord x (ext (planeMap (D.gj 1))):=by rw[ucj];positivity
 have f:0<= ucY D x:=by unfold ucY;split<;>omega
 unfold udN;rw[map_div₀,map_mul,map_mul,ord_div x (mul_ne_zero c a) M,ord_mul x c a]
 by_cases b: ∃ i:I,x=jK (BinaryIRSProfile.domain i)
 .obtain ⟨i,ix⟩:=b
  have m:=ulo x ⟨i,ix⟩
  by_cases e:2<= D.k i
  .have j:1<= ord x (ext (planeMap (D.gj 1))):=by
    rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];exact_mod_cast (rootMultiplicity_pos d).mpr (upT i e)
   omega
  .have l:ucY D x=1:=by
    unfold ucY;apply if_pos;exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   omega
 .rw[usX x b]
  omega
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma u15 (A:NativeAlphaData s p q R T)(g:D.gj 1≠0)(x:L):
  -ucY D x<= ord x (ext A.layer.next) /\
  0<= ord x (ext (A.layer.next*planeMap A.Y)):=by
 have b:A.Y.Separable:=uic A.layer.coprime
 have j:ord x (ext (planeMap A.Y))<=1:=by
  rw[ucj]
  exact_mod_cast rootMultiplicity_le_one_of_separable (b.map (f:=jK)) x
 have k:0<= ord x (ext (planeMap A.Y)):=by rw[ucj];positivity
 have c:ext (planeMap A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz _ b.ne_zero)
 have a:ext A.layer.next≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne
 have e:ext (udN D)=(ext A.layer.next)^2*ext (planeMap A.Y):=by
  have d:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor
  calc
   _=ext (A.layer.next^2*planeMap A.Y):=congrArg ext d
   _=_:=by rw[map_mul,map_pow]
 have h:=uCZh D g x
 rw[e,ord_mul x (pow_ne_zero 2 a) c,ord_pow x a] at h
 have i:ucY D x=0\/ucY D x=1:=by
  unfold ucY
  split<;>simp
 refine ⟨by omega,?_⟩
 rw[map_mul,ord_mul x a c]
 omega
lemma uAEa (A:NativeAlphaData s p q R T)(e:D.gj 1≠0)(x:L)(i:A.P≠0):0<= ord x (ext A.P):=by
 let f:=ext (A.layer.next*planeMap A.Y);have n:ext A.P≠0:=(_root_.map_ne_zero ext).mpr i
 have b:rationalDerivative f=(ext A.P)^2:=by
  unfold f;rw[uh8];change ext (A.P^2)=(ext A.P)^2;exact map_pow ext _ _
 have a:rationalDerivative f≠0:=b ▸ pow_ne_zero 2 n
 have g:f≠0:=fun z=> a (by
  rw[z];have h:=uhJ (0:FractionRing L[X]);simpa using h)
 have d:=ugV x g a;rw[b,ord_pow x n] at d;have c:=(A.u15 e x).2;change 0<= ord x f at c;omega
lemma uCcG (A:NativeAlphaData s p q R T)(d:D.gj 1≠0)(x:L):
  -ucY D x<= ord x (ext (rationalOdd A.layer.next)):=by
 let u:=ext (rationalOdd A.layer.next);let f:=ext A.layer.next;have un:u≠0:=(_root_.map_ne_zero ext).mpr A.nextOdd_ne;have g:f≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne
 have a:rationalDerivative f=u^2:=by
  change rationalDerivative (ext A.layer.next)=_;rw[uh8];exact map_pow ext _ _
 have e:rationalDerivative f≠0:=a ▸ pow_ne_zero 2 un;have c:=ugV x g e;rw[a,ord_pow x un] at c;have b:=(A.u15 d x).1;change -ucY D x<= ord x f at b;change -ucY D x<= ord x u;have n:0<= ucY D x:=by unfold ucY;split<;>omega
 omega
lemma G_degree (A:NativeAlphaData s p q R T)(e:D.gj 1≠0)(c:q≠0)(f:q^2=(D.gj 2*D.gj 1).derivative)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):
  A.G.natDegree=524288+A.layer.den.natDegree:=by
 have on:rationalOdd (udN D)≠0:=by
  rw[A.layer.odd_eq];exact mul_ne_zero A.layer.next_ne (pow_ne_zero 2 (nz _ A.layer.den_ne))
 have a:A.G≠0:=fun gz=> nz q c (by
  have eq:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;rw[eq,gz,map_zero,zero_pow (by decide),mul_zero])
 have d:=utm e q c f width on;have eg:=congrArg spatialDegree A.layer.wronskian;have b:=congrArg spatialDegree A.layer.odd_eq;change spatialDegree (planeMap q)=spatialDegree (A.layer.next*(planeMap A.G)^2) at eg
 change spatialDegree (rationalOdd (udN D))=
  spatialDegree (A.layer.next*(planeMap A.layer.den)^2) at b
 rw[uc8 A.layer.next_ne (pow_ne_zero 2 (nz _ a)),
  udA (nz _ a),spatialDegree_algebraMap,spatialDegree_algebraMap] at eg
 rw[uc8 A.layer.next_ne (pow_ne_zero 2 (nz _ A.layer.den_ne)),
  udA (nz _ A.layer.den_ne),spatialDegree_algebraMap] at b
 omega
private lemma uBku (D:ubN)(v:E)(f:v≠0)(h: ∀ x:L,-ucY D x<= ord x (ext v)):
  -((D.n0+D.n1:ℕ):ℤ)<= spatialDegree v:=by
 let V:=ext v;let a:=(ratModel V).denom.roots.toFinset;have c:=uxK V a Finset.Subset.rfl
 have b: ∀ x∈a,((-ord x V).toNat:ℤ)<= ucY D x:=by
  intro x _;have e:=h x;change -ucY D x<= ord x V at e;have g:0<= ucY D x:=by unfold ucY;split<;>omega
  omega
 have m:=Finset.sum_le_sum b;rw[<-Nat.cast_sum,c] at m;have d:=m.trans (umP D a);rw[<-uec jK v f];change -((D.n0+D.n1:ℕ):ℤ)<=((ratModel V).num.natDegree:ℤ)-(ratModel V).denom.natDegree;omega
lemma uCcF (A:NativeAlphaData s p q R T)(a:D.gj 1≠0):
  -((D.n0+D.n1:ℕ):ℤ)<= spatialDegree (rationalOdd A.layer.next):=
 uBku D _ A.nextOdd_ne (A.uCcG a)
end NativeAlphaData
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
section Extension
variable {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
variable [PerfectRing F 2] [PerfectRing L 2]
lemma uts (j:F→+*L)(v:FractionRing F[X]):
  rationalOdd (extend j v)=extend j (rationalOdd v):=by
 have h:(rationalOdd (extend j v))^2=(extend j (rationalOdd v))^2:=by
  change rationalDerivative (extend j v)=(extend j (rationalOdd v))^2;rw[uh8,<-map_pow]
  rfl
 exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=> e.trans (CharTwo.neg_eq _))
lemma uDF9 (j:F→+*L)(v:FractionRing F[X]):
  rationalEven (extend j v)=extend j (rationalEven v):=by
 have h:=congrArg (extend j) (utC v);simp only[map_add,map_mul,map_pow] at h
 change extend j v=(extend j (rationalEven v))^2+
  extend j ((algebraMap F[X] (FractionRing F[X])) Polynomial.X)*
   (extend j (rationalOdd v))^2 at h
 rw[extend_algebraMap,Polynomial.map_X] at h;exact (u2o h).1
end Extension
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "ι" => (algebraMap L[X] G)
local notation (priority := high) "X" => Polynomial.X
private lemma uCCA (x:L) {a b:K[X]}(d:IsCoprime a b):
  (ext (planeMap b)≠0/\ord x (ext (planeMap b))=0) \/
  (ext (planeMap a)≠0/\ord x (ext (planeMap a))=0):=by
 have unit_at (p:K[X]) (h:(p.map jK).eval x≠0):
   ext (planeMap p)≠0/\ord x (ext (planeMap p))=0:=by
  have n:p≠0:=fun e=> h (by rw[e,Polynomial.map_zero,eval_zero])
  have q:planeMap p≠0:=fun e=> n ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
  exact ⟨(_root_.map_ne_zero ext).mpr q,by rw[ucj,rootMultiplicity_eq_zero h,Nat.cast_zero]⟩
 by_cases h:(b.map jK).eval x≠0
 .exact Or.inl (unit_at b h)
 right
 apply unit_at a;intro z;obtain ⟨u,v,e⟩:=d;have c:=congrArg (fun p:K[X]=> (p.map jK).eval x) e
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,eval_mul,
  eval_one,z,not_not.mp h,mul_zero,add_zero] at c
 exact zero_ne_one c
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma uAtW (A:NativeAlphaData s p q R T) (Cn:A.discriminant≠0) (x:L):
  ext A.P≠0/\ext A.Q≠0 /\
  let d:=ord x (ext A.layer.next)/2
  d<= ord x (ext A.P)/\d<= ord x (ext A.Q) /\
  d+(ord x (ext A.P)-d)/2<= ord x (ext A.discriminant) /\
  d+(ord x (ext A.Q)-d)/2<= ord x (ext A.discriminant):=by
 let V:=rationalEven A.layer.next+planeMap (C A.eta)*planeMap (X:K[X])*rationalOdd A.layer.next
 let f:=ext A.layer.next
 let v:=ext V
 let g:=ext (planeMap (C A.gamma))
 let y:=ext (planeMap A.layer.num)
 let d:=ext (planeMap A.layer.den)
 let nu:=ext (planeMap A.nu)
 let eta:=ext (planeMap (C A.eta))
 have gn:g≠0:=(_root_.map_ne_zero ext).mpr
  (fun z=> (C_ne_zero.mpr A.gamma_ne) ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)))
 have go:ord x g=0:=uiZ x _
 have pol (p:K[X]):0<= ord x (ext (planeMap p)):=by rw[ucj];positivity
 have xx:ext (planeMap (X:K[X]))=ι (X:L[X]):=by
  change ext (algebraMap K[X] E (X:K[X]))=_
  rw[extend_algebraMap,Polynomial.map_X]
 have vrepr:v=rationalEven f+eta*ι (X:L[X])*rationalOdd f:=by
  unfold v V eta f
  rw[map_add,map_mul,map_mul,xx,uDF9,uts]
 have Peq:ext A.P=rationalOdd f*y^2+v*d^2:=by
  have h:A.P=rationalOdd A.layer.next*(planeMap A.layer.num)^2+V*(planeMap A.layer.den)^2:=
   uAVt _ _ _ _
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change ext (rationalOdd A.layer.next)*y^2+v*d^2=_
  rw[<-uts]
 have Qeq:ext A.Q=g^2*v+nu^2*rationalOdd f:=by
  have h:A.Q=(planeMap (C A.gamma))^2*V+(planeMap A.nu)^2*rationalOdd A.layer.next:=
   uADl A.loc A.layer.next
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change g^2*v+nu^2*ext (rationalOdd A.layer.next)=_
  rw[<-uts]
 have Ceq:ext A.discriminant=rationalOdd (v*rationalOdd f):=by
  change ext (rationalOdd (V*rationalOdd A.layer.next))=_
  rw[<-uts,map_mul,<-uts]
 exact uBTg (f:=f) (V:=v) (yn:=y) (yd:=d) (nu:=nu) (gamma:=g) (eta:=eta)
  x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) ((_root_.map_ne_zero ext).mpr Cn) gn go
  (pol _) (pol _) (pol _) (pol _) (uCCA x A.layer.coprime)
  vrepr Peq Qeq Ceq
