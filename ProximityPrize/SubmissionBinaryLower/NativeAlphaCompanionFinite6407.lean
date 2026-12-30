import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanionPlaces6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private lemma ujZ (u:E)(un:u≠0)(s:Finset L)(h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)];exact uec jK u un
noncomputable def NativeAlphaData.secondPhiPoleDegree {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):ℕ:=
 (ratModel (ext (A.secondPhi B))).denom.natDegree
lemma uCZg {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(v:q^2=(D.gj 2*D.gj 1).derivative)(w:r^2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(Tn:T≠0)(Φn:A.secondPhi B≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(cap: ∀ i,D.k i<=3)(af: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let k:=spatialDegree (udG p q r);let u:=spatialDegree (ud5 s q r);let n:ℤ:=A.secondPhiPoleDegree B;let l:ℤ:=(D.n0+D.n1:ℕ);let n₃:ℤ:=D.n3
  (A.P≠0 -> -2*u+2*n<=4*k+spatialDegree A.P+spatialDegree B.next+14*l-16*n₃) /\
  (let z:ℤ:=(uby.denominator (D.gj 2)).natDegree;
   -u+2*n+spatialDegree A.layer.next-2*spatialDegree B.next <=
    3*k+10*l-12*n₃+((D.gj 2).natDegree:ℤ)-z) /\
  (A.P=0 ->
   let z:ℤ:=(uby.denominator (D.gj 2)).natDegree;
   -3*u+18*n+max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z) <=
    18*k+4*((D.gj 2).natDegree:ℤ)+6*spatialDegree B.next+60*l-72*n₃):=by
 let k:=udG p q r;let u:=ud5 s q r;let a:=planeMap (D.gj 2);let Φ:=ext (A.secondPhi B);let ae:=(ratModel Φ).denom.roots.toFinset;let ai:=support (ext k)∪support (ext u);let aj:=support (ext B.next)∪(support (ext A.P)∪support (ext a));let ab:=((D.gj 2).map jK).roots.toFinset;let aa:=(ae∪uil D)∪((ui8 D∪ab)∪support (ext A.layer.next));let set:=(ai∪aj)∪aa
 have ck:support (ext k)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cu:support (ext u)⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cf:support (ext B.next)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
 have cp:support (ext A.P)⊆set:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have ca:support (ext a)⊆set:=Finset.subset_union_right.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have d:aa⊆set:=Finset.subset_union_right;have ct:ae⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans d);have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans d);have co:ui8 D∪ab⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans d);have cl:support (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans d);have t:=ujZ k (ukF s p q r p2 v w) set ck;have us:=ujZ u (ukT s p0 q r v w) set cu;have o:=ujZ B.next B.next_ne set cf;have ts:=uxK Φ set ct;have j:=uo9 D cap set cc;have g:=umP D set;have f (x:L):=uCZf A B p0 bn qn r p2 v w Rn Tn Φn norm width cap af x;have m:=ujZ a (nz _ D.ucc) set ca
 have y:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at m;rw[spatialDegree_algebraMap] at m;exact m
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree;let e (x:L):=ord x (ext a)%2
 have ac:(∑ x∈set,e x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_right.trans co)
  unfold z;rw[h,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;dsimp only[e,a];rw[ucj];omega
 refine ⟨?_,?_,?_⟩
 .intro Pn
  have c (x:L) (_:x∈set):
    -2*ord x (ext u)+2*((-ord x Φ).toNat:ℤ)<=
     4*ord x (ext k)+ord x (ext A.P)+ord x (ext B.next)+14*ucY D x-16*udQ D x:=by
   have z:((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ):=by omega
   rw[z];exact (f x).1 Pn
  have sum:=Finset.sum_le_sum c
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,us,<-Finset.mul_sum,<-Nat.cast_sum,ts,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   <-Finset.mul_sum,t,ujZ A.P Pn _ cp,o,<-Finset.mul_sum,<-Finset.mul_sum,j] at sum
  change -2*spatialDegree u+2*((ratModel Φ).denom.natDegree:ℤ)<=_;linarith only[sum,g]
 .have c (x:L) (_:x∈set):
    -ord x (ext u)+2*((-ord x Φ).toNat:ℤ)+ord x (ext A.layer.next)-2*ord x (ext B.next) <=
     3*ord x (ext k)+10*ucY D x-12*udQ D x+ord x (ext a)-e x:=by
   rw[show ((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ) by omega]
   exact (f x).2.1
  have sum:=Finset.sum_le_sum c
  rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
   us,<-Finset.mul_sum,<-Nat.cast_sum,ts,ujZ A.layer.next A.layer.next_ne _ cl,
   <-Finset.mul_sum,o,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_add_distrib,<-Finset.mul_sum,t,<-Finset.mul_sum,<-Finset.mul_sum,j,y,ac] at sum
  change -spatialDegree u+2*((ratModel Φ).denom.natDegree:ℤ)+spatialDegree A.layer.next-2*spatialDegree B.next <=
   3*spatialDegree k+10*((D.n0+D.n1:ℕ):ℤ)-12*(D.n3:ℤ)+((D.gj 2).natDegree:ℤ)-z
  linarith only[sum,g]
 .intro ag
  let b:=uem D;let ad (x:L):=max (4*b x) (b x+3*e x);have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
  have ah:max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z) <= ∑ x∈set,ad x:=by
   rw[<-bs,<-ac,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib];exact max_le (Finset.sum_le_sum fun x _=> le_max_left _ _) (Finset.sum_le_sum fun x _=> le_max_right _ _)
  have c (x:L) (_:x∈set):
    -3*ord x (ext u)+18*((-ord x Φ).toNat:ℤ)+ad x<=
     18*ord x (ext k)+4*ord x (ext a)+6*ord x (ext B.next)+60*ucY D x-
      72*udQ D x:=by
   have z:((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ):=by omega
   rw[z];exact (f x).2.2 ag
  have sum:=Finset.sum_le_sum c
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,us,<-Finset.mul_sum,<-Nat.cast_sum,ts,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   <-Finset.mul_sum,t,<-Finset.mul_sum,y,<-Finset.mul_sum,o,<-Finset.mul_sum,<-Finset.mul_sum,j] at sum
  change -3*spatialDegree u+18*((ratModel Φ).denom.natDegree:ℤ)+max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)<=_;linarith only[sum,g,ah]
