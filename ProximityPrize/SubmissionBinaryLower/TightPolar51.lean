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
theorem uCIQ (x:F) {p q r V M J k:E}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0)
  (line:M*J=q*V+p) (det:M^2*k=p^2+q*r) (me:ord x M=1)
  (jn:J≠0) (q1:1<= ord x q) (p2s:p=0\/2<= ord x p) (r2:r=0\/4<= ord x r)
  (mixed:V≠0 -> ord x V<=0 ->
   (p=0\/7<=2*ord x p+ord x V)/\(5<=2*ord x q+ord x V) /\
   (r=0\/9<=2*ord x r+ord x V)) :
  4<= ord x k+2*ord x J:=by
 have p1:p=0\/1<= ord x p:=p2s.imp_right (by omega)
 let m := -ord x V
 have p2min:p^2=0\/4<= ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z]
  exact Or.inr (by have p:=p2s.resolve_left z; omega)
 have qr2min:q*r=0\/4<= ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x qn z]
  exact Or.inr (by have r:=r2.resolve_left z; omega)
 have knn:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) p2min qr2min
 rw[min_self,<-det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,me] at knn
 have close (h:V=0\/1<= ord x V):1<= ord x J:=by
  have qV:q*V=0\/2<= ord x (q*V):=by
   by_cases z:V=0
   .exact Or.inl (by rw[z,mul_zero])
   rw[ord_mul x qn z]
   exact Or.inr (by have h:=h.resolve_left z; omega)
  have o:=uhn x (line ▸ mul_ne_zero Mn jn) qV p2s
  rw[min_self,<-line,ord_mul x Mn jn,me] at o
  omega
 by_cases e:V=0\/1<= ord x V
 .have h:=close e
  omega
 have Vn:V≠0:=fun z => e (Or.inl z)
 have v0:ord x V<=0:=by by_contra! h; exact e (Or.inr (by omega))
 obtain ⟨pp,qq,rr⟩:=mixed Vn v0
 have vm:ord x V= -m:=by simp only[m,neg_neg]
 rw[vm] at pp qq rr
 have pmin:p^2=0\/m+7<= ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z]
  exact Or.inr (by have p:=pp.resolve_left z; omega)
 have qrmin:q*r=0\/m+7<= ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x qn z]
  exact Or.inr (by have r:=rr.resolve_left z; omega)
 have kk:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pmin qrmin
 rw[min_self,<-det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,me] at kk
 have qV:q*V=0\/ord x q-m<= ord x (q*V):=by
  rw[ord_mul x qn Vn,vm]
  exact Or.inr (by omega)
 have jj:=uhn x (line ▸ mul_ne_zero Mn jn) qV p1
 rw[<-line,ord_mul x Mn jn,me] at jj
 have mn:0<=m:=by omega
 omega
end
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z => by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem uCaj {D:ubN} (i:I) (hk3:D.k i=3)
  (bn:D.gj 1≠0) (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative) :
  let x:=BinaryIRSProfile.domain i
  let r_y:=p+q*C (D.y i)
  r_y=0\/2<= r_y.rootMultiplicity x:=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let r_y:=p+q*y
 let c:=D.f1.eval y
 have eq:r_y^2=(D.gj 2*c).derivative:=(urZ p q r y p2 q2 r2).1
 by_cases rn:r_y=0
 .exact Or.inl rn
 have dn:(D.gj 2*c).derivative≠0:=fun e => pow_ne_zero _ rn (eq.trans e)
 have cn:c≠0:=fun z => dn (by rw[z,mul_zero,derivative_zero])
 have cmin:5<= c.rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff cn).mpr (uqS i)
  change 2*D.k i-1<= c.rootMultiplicity x at h
  omega
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 2*c) x dn
 rw[rootMultiplicity_mul (mul_ne_zero D.ucc cn),<-eq,pow_two,rootMultiplicity_mul (mul_ne_zero rn rn)] at d
 exact Or.inr (by change 2<= r_y.rootMultiplicity x; omega)
private theorem uDje {D:ubN} (i:I) (hk:D.k i=3)
  (bn:D.gj 1≠0) (q:K[X]) (qn:q≠0) (q2:q^2=(D.gj 2*D.gj 1).derivative):
  1<=q.rootMultiplicity (BinaryIRSProfile.domain i):=by
 have dn:(D.gj 2*D.gj 1).derivative≠0:=q2 ▸ pow_ne_zero _ qn
 have low:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
 change 2*D.k i-3<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at low
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
   (D.gj 2*D.gj 1) (BinaryIRSProfile.domain i) dn
 rw[rootMultiplicity_mul (mul_ne_zero D.ucc bn),<-q2,pow_two,rootMultiplicity_mul (mul_ne_zero qn qn)] at d
 omega
theorem uCaV {D:ubN} (S:ubh D)
  (p q r:K[X]) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i<=3) (jn:ukS S p q≠0) (x:L) :
  4*uk3 D x<=ord x (ext (udG p q r))+
   2*ord x (ext (ukS S p q))+4*ucY D x:=by
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let R:=ext (planeMap r)
 let M:=ext (planeMap Ndom)
 let J:=ext (ukS S p q)
 let v:=ext (planeValue S)
 let k:=ext (udG p q r)
 have Qn:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have Mne:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have line:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*R:=by
  have h:(planeMap Ndom)^2*udG p q r=
    (planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,R,map_mul,map_pow,map_add] using congrArg ext h
 have Jn:J≠0:=(_root_.map_ne_zero ext).mpr jn
 change 4*uk3 D x<=ord x k+2*ord x J+4*ucY D x
 by_cases hh:x∈uqV D
 .have one:uk3 D x=1:=by unfold uk3; simp[hh]
  have al:0<= ucY D x:=by unfold ucY; split<;>omega
  obtain ⟨i,hi3,ix'⟩:=Finset.mem_map.mp hh
  have hk3:D.k i=3:=(Finset.mem_filter.mp hi3).2
  have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
  have Mo:ord x M=1:=ulo x ⟨i,ix⟩
  let y:=C (D.y i)
  let V:=ext (planeValue S+planeMap y)
  let P₀:=ext (planeMap (p+q*y))
  let R₀:=ext (planeMap (r+q*y^2))
  have Ve:V=v+ext (planeMap y):=by simp only[V,v,map_add]
  have Pe:P₀=P+Q*ext (planeMap y):=by simp only[P₀,P,Q,map_add,map_mul]
  have Re:R₀=R+Q*(ext (planeMap y))^2:=by simp only[R₀,R,Q,map_add,map_mul,map_pow]
  obtain ⟨e₁,e₂,_⟩:=uuy Q P R v (ext (planeMap y))
  have line':M*J=Q*V+P₀:=by rw[Ve,Pe,e₁]; exact line
  have det':M^2*k=P₀^2+Q*R₀:=by rw[Pe,Re,e₂]; exact det
  have P2:P₀=0\/2<= ord x P₀:=by
   rw[ix]
   apply uqD _ _ 2
   have d:=uCaj i hk3 bn p q r p2 q2 r2
   exact d.imp (by intro z; rw[z,map_zero]) (by intro z; rw[ord_algebraMap]; exact_mod_cast z)
  have R4:R₀=0\/4<= ord x R₀:=by
   rw[ix]
   apply uqD _ _ 4
   have d:=uAiu i hk3 bn p q r p2 q2 r2
   exact d.imp (by intro z; rw[z,map_zero]) (by intro z; rw[ord_algebraMap]; exact_mod_cast z)
  obtain ⟨_,mix⟩:=uBGD S p q r qn bn p2 q2 r2 i (by omega) hk3 x ix
  have Q1:1<=ord x Q:=by
   rw[ix]
   have h:Q=0\/1<=ord (jK (BinaryIRSProfile.domain i)) Q:=by
    apply uqD _ _ 1
    exact Or.inr (by rw[ord_algebraMap];exact_mod_cast uDje i hk3 bn q qn q2)
   exact h.resolve_left Qn
  have bound:=uCIQ x Qn Mne kn line' det' Mo Jn Q1 P2 R4 mix
  rw[one]
  omega
 .have none:uk3 D x=0:=by unfold uk3; simp[hh]
  have h:=uCaT S p q r bn qn p2 q2 r2 cap x
  change 2*max 0 (-ord x J)<=ord x k+4*ucY D x at h
  omega
theorem uCaU {D:ubN} (S:ubh D)
  (p q r:K[X]) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i<=3) (jn:ukS S p q≠0):
  4*(D.n3:ℤ)<=spatialDegree (udG p q r)+
   2*spatialDegree (ukS S p q)+4*((D.n0+D.n1:ℕ):ℤ):=by
 let J:=ext (ukS S p q)
 let k:=ext (udG p q r)
 let A:=(ratModel J).num.roots.toFinset ∪ (ratModel J).denom.roots.toFinset
 let B:=(ratModel k).num.roots.toFinset ∪ (ratModel k).denom.roots.toFinset
 let U:=(A∪B)∪uqV D
 have row (x:L) (_:x∈U):4*uk3 D x<=ord x k+2*ord x J+4*ucY D x:=
  uCaV S p q r bn qn p2 q2 r2 cap jn x
 have sum:=Finset.sum_le_sum row
 have a:A⊆U:=Finset.subset_union_left.trans Finset.subset_union_left
 have b:B⊆U:=Finset.subset_union_right.trans Finset.subset_union_left
 have jk:(∑ x∈U,ord x k)=(ratModel k).intDegree:=
  ujp k U (Finset.subset_union_left.trans b) (Finset.subset_union_right.trans b)
 have jj:(∑ x∈U,ord x J)=(ratModel J).intDegree:=
  ujp J U (Finset.subset_union_left.trans a) (Finset.subset_union_right.trans a)
 rw[<-Finset.mul_sum,u8w D cap U Finset.subset_union_right,
  Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,jk,jj] at sum
 have g:=umP D U
 rw[<-uec jK _ (ukF S p q r p2 q2 r2),
  <-uec jK _ jn]
 change 4*(D.n3:ℤ)<=(ratModel k).intDegree+2*(ratModel J).intDegree+4*((D.n0+D.n1:ℕ):ℤ)
 omega
