import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Hv Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
section
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma lST(x:F){p q r V M J k:E}
  (w:q≠0)(b:M≠0)(u:k≠0)
  (a:M*J=q*V+p)(c:M^2*k=p^2+q*r)(v:ord x M=1)
  (t:J≠0)(Q:1<=ord x q)(l:p=0\/2<=ord x p)(N:r=0\/4<=ord x r)
  (g:V≠0->ord x V<=0 ->
   (p=0\/7<=2*ord x p+ord x V)/\(5<=2*ord x q+ord x V) /\
   (r=0\/9<=2*ord x r+ord x V)):
  4<=ord x k+2*ord x J:=by
 have H:p=0\/1<=ord x p:=l.imp_right (by omega)
 let m:= -ord x V
 have j:p^2=0\/4<=ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[tI x z]
  exact Or.inr (by have p:=l.resolve_left z;omega)
 have d:q*r=0\/4<=ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x w z]
  exact Or.inr (by have r:=N.resolve_left z;omega)
 have y:=uhn x (c ▸ mul_ne_zero (pow_ne_zero _ b) u) j d
 rw[min_self,<-c,sC x (pow_ne_zero _ b) u,tI x b,v] at y
 have f (h:V=0\/1<=ord x V):1<=ord x J:=by
  have A:q*V=0\/2<=ord x (q*V):=by
   by_cases z:V=0
   ·exact Or.inl (by rw[z,mul_zero])
   rw[sC x w z]
   exact Or.inr (by have h:=h.resolve_left z;omega)
  have o:=uhn x (a ▸ mul_ne_zero b t) A l
  rw[min_self,<-a,sC x b t,v] at o
  omega
 by_cases e:V=0\/1<=ord x V
 ·have h:=f e
  omega
 have B:V≠0:=fun z=>e (Or.inl z)
 have O:ord x V<=0:=by by_contra! h;exact e (Or.inr (by omega))
 obtain⟨pp,qq,rr⟩:=g B O
 have C:ord x V= -m:=by simp only[m,neg_neg]
 rw[C] at pp qq rr
 have s:p^2=0\/m+7<=ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[tI x z]
  exact Or.inr (by have p:=pp.resolve_left z;omega)
 have n:q*r=0\/m+7<=ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x w z]
  exact Or.inr (by have r:=rr.resolve_left z;omega)
 have G:=uhn x (c ▸ mul_ne_zero (pow_ne_zero _ b) u) s n
 rw[min_self,<-c,sC x (pow_ne_zero _ b) u,tI x b,v] at G
 have A:q*V=0\/ord x q-m<=ord x (q*V):=by
  rw[sC x w B,C]
  exact Or.inr (by omega)
 have D:=uhn x (a ▸ mul_ne_zero b t) A H
 rw[<-a,sC x b t,v] at D
 have P:0<=m:=by omega
 omega
end
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] jF
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma l6b{D:kA}(i:I)(m:D.k i=3)
  (s:D.gj 1≠0)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (n:q^2=(D.gj 2*D.gj 1).derivative)(o:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  let a:=p+q*C (D.y i)
  a=0\/2<=a.rootMultiplicity x:=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let a:=p+q*y
 let c:=D.f1.eval y
 have l:a^2=(D.gj 2*c).derivative:=(urZ p q r y p2 n o).1
 by_cases b:a=0
 ·exact Or.inl b
 have j:(D.gj 2*c).derivative≠0:=fun e=>pow_ne_zero _ b (l.trans e)
 have g:c≠0:=fun z=>j (by rw[z,mul_zero,derivative_zero])
 have f:5<=c.rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff g).mpr (uqS i)
  change 2*D.k i-1<=c.rootMultiplicity x at h
  omega
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 2*c) x j
 rw[rootMultiplicity_mul (mul_ne_zero D.GV g),<-l,pow_two,rootMultiplicity_mul (mul_ne_zero b b)] at d
 exact Or.inr (by change 2<=a.rootMultiplicity x;omega)
private lemma mMx{D:kA}(i:I)(g:D.k i=3)
  (c:D.gj 1≠0)(q:K[X])(b:q≠0)(e:q^2=(D.gj 2*D.gj 1).derivative):
  1<=q.rootMultiplicity (BinaryIRSProfile.domain i):=by
 have f:(D.gj 2*D.gj 1).derivative≠0:=e ▸ pow_ne_zero _ b
 have a:=(le_rootMultiplicity_iff c).mpr (ujA.ul2 i)
 change 2*D.k i-3<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at a
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
   (D.gj 2*D.gj 1) (BinaryIRSProfile.domain i) f
 rw[rootMultiplicity_mul (mul_ne_zero D.GV c),<-e,pow_two,rootMultiplicity_mul (mul_ne_zero b b)] at d
 omega
lemma l5Y{D:kA}(S:pX D)
  (p q r:K[X])(g:D.gj 1≠0)(o:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (f:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i<=3)(jn:ukS S p q≠0)(x:L):
  4*uk3 D x<=ord x (ext (PE p q r))+
   2*ord x (ext (ukS S p q))+4*Fb D x:=by
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let R:=ext (ji r)
 let M:=ext (ji jF)
 let J:=ext (ukS S p q)
 let v:=ext (Ec S)
 let k:=ext (PE p q r)
 have G:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ o)
 have s:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 f n)
 have m:M*J=Q*v+P:=by
  have h:ji jF*ukS S p q=ji q*Ec S+ji p:=by
   unfold ukS
   rw[mul_comm (ji jF),div_mul_cancel₀ _ Mn]
  simpa only[M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have u:M^2*k=P^2+Q*R:=by
  have h:(ji jF)^2*PE p q r=
    (ji p)^2+ji q*ji r:=by
   unfold PE
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,k,P,Q,R,map_mul,map_pow,map_add] using congrArg ext h
 have H:J≠0:=(_root_.map_ne_zero ext).mpr jn
 change 4*uk3 D x<=ord x k+2*ord x J+4*Fb D x
 by_cases w:x∈uqV D
 ·have A:uk3 D x=1:=by unfold uk3;simp[w]
  have al:0<=Fb D x:=by unfold Fb;split<;>omega
  obtain⟨i,hi3,ix'⟩:=Finset.mem_map.mp w
  have c:D.k i=3:=(Finset.mem_filter.mp hi3).2
  have l:x=jK (BinaryIRSProfile.domain i):=ix'.symm
  have N:ord x M=1:=ulo x ⟨i,l⟩
  let y:=C (D.y i)
  let V:=ext (Ec S+ji y)
  let a:=ext (ji (p+q*y))
  let b:=ext (ji (r+q*y^2))
  have F:V=v+ext (ji y):=by simp only[V,v,map_add]
  have B:a=P+Q*ext (ji y):=by simp only[a,P,Q,map_add,map_mul]
  have W:b=R+Q*(ext (ji y))^2:=by simp only[b,R,Q,map_add,map_mul,map_pow]
  obtain⟨e₁,e₂,_⟩:=uuy Q P R v (ext (ji y))
  have e:M*J=Q*V+a:=by rw[F,B,e₁];exact m
  have j:M^2*k=a^2+Q*b:=by rw[B,W,e₂];exact u
  have O:a=0\/2<=ord x a:=by
   rw[l]
   apply uqD _ _ 2
   have d:=l6b i c g p q r p2 f n
   exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[ord_algebraMap];exact_mod_cast z)
  have U:b=0\/4<=ord x b:=by
   rw[l]
   apply uqD _ _ 4
   have d:=fua i c g p q r p2 f n
   exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[ord_algebraMap];exact_mod_cast z)
  obtain⟨_,mix⟩:=hSl S p q r o g p2 f n i (by omega) c x l
  have T:1<=ord x Q:=by
   rw[l]
   have h:Q=0\/1<=ord (jK (BinaryIRSProfile.domain i)) Q:=by
    apply uqD _ _ 1
    exact Or.inr (by rw[ord_algebraMap];exact_mod_cast mMx i c g q o f)
   exact h.resolve_left G
  have t:=lST x G s kn e j N H T O U mix
  rw[A]
  omega
 ·have none:uk3 D x=0:=by unfold uk3;simp[w]
  have h:=l5W S p q r g o p2 f n cap x
  change 2*max 0 (-ord x J)<=ord x k+4*Fb D x at h
  omega
lemma l5X{D:kA}(S:pX D)
  (p q r:K[X])(j:D.gj 1≠0)(n:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (f:q^2=(D.gj 2*D.gj 1).derivative)(h:r^2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i<=3)(e:ukS S p q≠0):
  4*(D.n3:ℤ)<=jO (PE p q r)+
   2*jO (ukS S p q)+4*((D.n0+D.n1:ℕ):ℤ):=by
 let J:=ext (ukS S p q)
 let k:=ext (PE p q r)
 let A:=(ratModel J).num.roots.toFinset∪(ratModel J).denom.roots.toFinset
 let B:=(ratModel k).num.roots.toFinset∪(ratModel k).denom.roots.toFinset
 let U:=(A∪B)∪uqV D
 have c (x:L)(_:x∈U):4*uk3 D x<=ord x k+2*ord x J+4*Fb D x:=
  l5Y S p q r j n p2 f h cap e x
 have d:=Finset.sum_le_sum c
 have a:A⊆U:=Finset.subset_union_left.trans Finset.subset_union_left
 have b:B⊆U:=Finset.subset_union_right.trans Finset.subset_union_left
 have m:(∑ x∈U,ord x k)=(ratModel k).intDegree:=
  ujp k U (Finset.subset_union_left.trans b) (Finset.subset_union_right.trans b)
 have l:(∑ x∈U,ord x J)=(ratModel J).intDegree:=
  ujp J U (Finset.subset_union_left.trans a) (Finset.subset_union_right.trans a)
 rw[<-Finset.mul_sum,u8w D cap U Finset.subset_union_right,
  Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,m,l] at d
 have g:=umP D U
 rw[<-uec jK _ (ukF S p q r p2 f h),
  <-uec jK _ e]
 change 4*(D.n3:ℤ)<=(ratModel k).intDegree+2*(ratModel J).intDegree+4*((D.n0+D.n1:ℕ):ℤ)
 omega
