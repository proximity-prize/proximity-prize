import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
section
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma uCIQ (x:F) {p q r V M J k:E}(i:q≠0)(a:M≠0)(f:k≠0)(b:M*J=q*V+p)(c:M^2*k=p^2+q*r)(g:ord x M=1)(d:J≠0)(q1:1<= ord x q)(j:p=0\/2<= ord x p)(r2:r=0\/4<= ord x r)(w:V≠0 -> ord x V<=0 ->
   (p=0\/7<=2*ord x p+ord x V)/\(5<=2*ord x q+ord x V) /\
   (r=0\/9<=2*ord x r+ord x V)) :
  4<= ord x k+2*ord x J:=by
 have p1:p=0\/1<= ord x p:=j.imp_right (by omega)
 let m:=-ord x V
 have y:p^2=0\/4<= ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z];exact Or.inr (by have p:=j.resolve_left z;omega)
 have t:q*r=0\/4<= ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x i z];exact Or.inr (by have r:=r2.resolve_left z;omega)
 have ac:=uhn x (c ▸ mul_ne_zero (pow_ne_zero _ a) f) y t;rw[min_self,<-c,ord_mul x (pow_ne_zero _ a) f,ord_pow x a,g] at ac
 have v (h:V=0\/1<= ord x V):1<= ord x J:=by
  have l:q*V=0\/2<= ord x (q*V):=by
   by_cases z:V=0
   .exact Or.inl (by rw[z,mul_zero])
   rw[ord_mul x i z];exact Or.inr (by have h:=h.resolve_left z;omega)
  have o:=uhn x (b ▸ mul_ne_zero a d) l j;rw[min_self,<-b,ord_mul x a d,g] at o;omega
 by_cases e:V=0\/1<= ord x V
 .have h:=v e
  omega
 have n:V≠0:=fun z=>e (Or.inl z)
 have v0:ord x V<=0:=by by_contra! h;exact e (Or.inr (by omega))
 obtain ⟨pp,qq,rr⟩:=w n v0;have s:ord x V= -m:=by simp only[m,neg_neg]
 rw[s] at pp qq rr
 have ab:p^2=0\/m+7<= ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z];exact Or.inr (by have p:=pp.resolve_left z;omega)
 have aa:q*r=0\/m+7<= ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x i z];exact Or.inr (by have r:=rr.resolve_left z;omega)
 have kk:=uhn x (c ▸ mul_ne_zero (pow_ne_zero _ a) f) ab aa;rw[min_self,<-c,ord_mul x (pow_ne_zero _ a) f,ord_pow x a,g] at kk
 have l:q*V=0\/ord x q-m<= ord x (q*V):=by
  rw[ord_mul x i n,s];exact Or.inr (by omega)
 have jj:=uhn x (b ▸ mul_ne_zero a d) l p1;rw[<-b,ord_mul x a d,g] at jj;have mn:0<=m:=by omega
 omega
end
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0 :=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
lemma uCaj {D:ubN}(i:I)(o:D.k i=3)(s:D.gj 1≠0)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(l:q^2=(D.gj 2*D.gj 1).derivative)(m:r^2=(D.gj 1*D.gj 0).derivative) :
  let x:=BinaryIRSProfile.domain i;let a:=p+q*C (D.y i)
  a=0\/2<= a.rootMultiplicity x:=by
 let x:=BinaryIRSProfile.domain i;let y:=C (D.y i);let a:=p+q*y;let c:=D.f1.eval y;have j:a^2=(D.gj 2*c).derivative:=(urZ p q r y p2 l m).1
 by_cases b:a=0
 .exact Or.inl b
 have g:(D.gj 2*c).derivative≠0:=fun e=>pow_ne_zero _ b (j.trans e)
 have f:c≠0:=fun z=>g (by rw[z,mul_zero,derivative_zero])
 have n:5<= c.rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff f).mpr (uqS i);change 2*D.k i-1<= c.rootMultiplicity x at h;omega
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 2*c) x g;rw[rootMultiplicity_mul (mul_ne_zero D.ucc f),<-j,pow_two,rootMultiplicity_mul (mul_ne_zero b b)] at d;exact Or.inr (by change 2<= a.rootMultiplicity x;omega)
private lemma uDje {D:ubN}(i:I)(g:D.k i=3)(b:D.gj 1≠0)(q:K[X])(a:q≠0)(c:q^2=(D.gj 2*D.gj 1).derivative):
  1<=q.rootMultiplicity (BinaryIRSProfile.domain i):=by
 have f:(D.gj 2*D.gj 1).derivative≠0:=c ▸ pow_ne_zero _ a;have e:=(le_rootMultiplicity_iff b).mpr (ujA.ul2 i);change 2*D.k i-3<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at e
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
   (D.gj 2*D.gj 1) (BinaryIRSProfile.domain i) f
 rw[rootMultiplicity_mul (mul_ne_zero D.ucc b),<-c,pow_two,rootMultiplicity_mul (mul_ne_zero a a)] at d;omega
lemma uCaV {D:ubN}(S:ubh D)(p q r:K[X])(c:D.gj 1≠0)(g:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(b:q^2=(D.gj 2*D.gj 1).derivative)(e:r^2=(D.gj 1*D.gj 0).derivative)(cap:∀ i,D.k i<=3)(jn:ukS S p q≠0)(x:L) :
  4*uk3 D x<=ord x (ext (udG p q r))+
   2*ord x (ext (ukS S p q))+4*ucY D x:=by
 let P:=ext (planeMap p);let Q:=ext (planeMap q);let R:=ext (planeMap r);let M:=ext (planeMap Ndom);let J:=ext (ukS S p q);let v:=ext (planeValue S);let k:=ext (udG p q r);have m:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ g);have t:M≠0:=(_root_.map_ne_zero ext).mpr Mn;have kn:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 b e)
 have s:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS;rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have w:M^2*k=P^2+Q*R:=by
  have h:(planeMap Ndom)^2*udG p q r=
    (planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,R,map_mul,map_pow,map_add] using congrArg ext h
 have Jn:J≠0:=(_root_.map_ne_zero ext).mpr jn;change 4*uk3 D x<=ord x k+2*ord x J+4*ucY D x
 by_cases j:x∈uqV D
 .have aa:uk3 D x=1:=by unfold uk3;simp[j]
  have al:0<= ucY D x:=by unfold ucY;split<;>omega
  obtain ⟨i,hi3,ix'⟩:=Finset.mem_map.mp j;have f:D.k i=3:=(Finset.mem_filter.mp hi3).2;have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm;have Mo:ord x M=1:=ulo x ⟨i,ix⟩;let y:=C (D.y i);let V:=ext (planeValue S+planeMap y);let a:=ext (planeMap (p+q*y));let R₀:=ext (planeMap (r+q*y^2));have Ve:V=v+ext (planeMap y):=by simp only[V,v,map_add]
  have l:a=P+Q*ext (planeMap y):=by simp only[a,P,Q,map_add,map_mul]
  have Re:R₀=R+Q*(ext (planeMap y))^2:=by simp only[R₀,R,Q,map_add,map_mul,map_pow]
  obtain ⟨e₁,e₂,_⟩:=uuy Q P R v (ext (planeMap y));have n:M*J=Q*V+a:=by rw[Ve,l,e₁];exact s
  have o:M^2*k=a^2+Q*R₀:=by rw[l,Re,e₂];exact w
  have P2:a=0\/2<= ord x a:=by
   rw[ix];apply uqD _ _ 2;have d:=uCaj i f c p q r p2 b e;exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[ord_algebraMap];exact_mod_cast z)
  have R4:R₀=0\/4<= ord x R₀:=by
   rw[ix];apply uqD _ _ 4;have d:=uAiu i f c p q r p2 b e;exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[ord_algebraMap];exact_mod_cast z)
  obtain ⟨_,mix⟩:=uBGD S p q r g c p2 b e i (by omega) f x ix
  have Q1:1<=ord x Q:=by
   rw[ix]
   have h:Q=0\/1<=ord (jK (BinaryIRSProfile.domain i)) Q:=by
    apply uqD _ _ 1;exact Or.inr (by rw[ord_algebraMap];exact_mod_cast uDje i f c q g b)
   exact h.resolve_left m
  have bound:=uCIQ x m t kn n o Mo Jn Q1 P2 R4 mix;rw[aa];omega
 .have ab:uk3 D x=0:=by unfold uk3;simp[j]
  have h:=uCaT S p q r c g p2 b e cap x;change 2*max 0 (-ord x J)<=ord x k+4*ucY D x at h;omega
lemma uCaU {D:ubN}(S:ubh D)(p q r:K[X])(j:D.gj 1≠0)(n:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(d:q^2=(D.gj 2*D.gj 1).derivative)(e:r^2=(D.gj 1*D.gj 0).derivative)(cap:∀ i,D.k i<=3)(c:ukS S p q≠0):
  4*(D.n3:ℤ)<=spatialDegree (udG p q r)+
   2*spatialDegree (ukS S p q)+4*((D.n0+D.n1:ℕ):ℤ):=by
 let J:=ext (ukS S p q);let k:=ext (udG p q r);let A:=(ratModel J).num.roots.toFinset ∪ (ratModel J).denom.roots.toFinset;let B:=(ratModel k).num.roots.toFinset ∪ (ratModel k).denom.roots.toFinset;let U:=(A∪B)∪uqV D
 have f (x:L) (_:x∈U):4*uk3 D x<=ord x k+2*ord x J+4*ucY D x:=
  uCaV S p q r j n p2 d e cap c x
 have h:=Finset.sum_le_sum f;have a:A⊆U:=Finset.subset_union_left.trans Finset.subset_union_left;have b:B⊆U:=Finset.subset_union_right.trans Finset.subset_union_left
 have m:(∑ x∈U,ord x k)=(ratModel k).intDegree:=
  ujp k U (Finset.subset_union_left.trans b) (Finset.subset_union_right.trans b)
 have l:(∑ x∈U,ord x J)=(ratModel J).intDegree:=
  ujp J U (Finset.subset_union_left.trans a) (Finset.subset_union_right.trans a)
 rw[<-Finset.mul_sum,u8w D cap U Finset.subset_union_right,
  Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,m,l] at h
 have g:=umP D U
 rw[<-uec jK _ (ukF S p q r p2 d e),
  <-uec jK _ c]
 change 4*(D.n3:ℤ)<=(ratModel k).intDegree+2*(ratModel J).intDegree+4*((D.n0+D.n1:ℕ):ℤ);omega
