import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanionPlaces6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl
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
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private lemma ujZ(u:E)(a:u≠0)(s:Finset L)(h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=jO u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u a
noncomputable def CQ.aUw {D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):ℕ:=
 (ratModel (ext (A.ag5 B))).denom.natDegree
lemma l5b{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0)(Tn:T≠0)(Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (e: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let k:=jO (PE p q r)
  let u:=jO (Uy s q r)
  let t:ℤ:=A.aUw B
  let l:ℤ:=(D.n0+D.n1:ℕ)
  let o:ℤ:=D.n3
  (A.P≠0 -> -2*u+2*t<=4*k+jO A.P+jO B.next+14*l-16*o) /\
  (let z:ℤ:=(sY.denominator (D.gj 2)).natDegree;
   -u+2*t+jO A.lU.next-2*jO B.next <=
    3*k+10*l-12*o+((D.gj 2).natDegree:ℤ)-z) /\
  (A.P=0 ->
   let z:ℤ:=(sY.denominator (D.gj 2)).natDegree;
   -3*u+18*t+max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z) <=
    18*k+4*((D.gj 2).natDegree:ℤ)+6*jO B.next+60*l-72*o):=by
 let k:=PE p q r
 let u:=Uy s q r
 let a:=ji (D.gj 2)
 let Φ:=ext (A.ag5 B)
 let V:=(ratModel Φ).denom.roots.toFinset
 let S:=support (ext k)∪support (ext u)
 let U:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let H:=((D.gj 2).map jK).roots.toFinset
 let y:=(V∪uil D)∪((ui8 D∪H)∪support (ext A.lU.next))
 let set:=(S∪U)∪y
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
 have j:y⊆set:=Finset.subset_union_right
 have ct:V⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans j)
 have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans j)
 have co:ui8 D∪H⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans j)
 have cl:support (ext A.lU.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans j)
 have F:=ujZ k (ukF s p q r p2 q2 r2) set ck
 have us:=ujZ u (ukT s p0 q r q2 r2) set cu
 have W:=ujZ B.next B.next_ne set cf
 have ts:=uxK Φ set ct
 have g:=uo9 D cap set cc
 have f:=umP D set
 have d (x:L):=l5a A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap e x
 have m:=ujZ a (nz _ D.GV) set ca
 have n:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at m
  rw[spatialDegree_algebraMap] at m
  exact m
 let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
 let w (x:L):=ord x (ext a)%2
 have J:(∑ x∈set,w x)=z:=by
  have h:=unq jK (D.gj 2) D.GV set
   (Finset.subset_union_right.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[w,a]
  rw[LD];omega
 refine⟨?_,?_,?_⟩
 ·intro Pn
  have v (x:L)(_:x∈set):
    -2*ord x (ext u)+2*((-ord x Φ).toNat:ℤ)<=
     4*ord x (ext k)+ord x (ext A.P)+ord x (ext B.next)+14*Fb D x-16*PA D x:=by
   have z:((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ):=by omega
   rw[z]
   exact(d x).1 Pn
  have c:=Finset.sum_le_sum v
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,us,<-Finset.mul_sum,<-Nat.cast_sum,ts,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   <-Finset.mul_sum,F,ujZ A.P Pn _ cp,W,<-Finset.mul_sum,<-Finset.mul_sum,g] at c
  change -2*jO u+2*((ratModel Φ).denom.natDegree:ℤ)<=_
  linarith only[c,f]
 ·have v (x:L)(_:x∈set):
    -ord x (ext u)+2*((-ord x Φ).toNat:ℤ)+ord x (ext A.lU.next)-2*ord x (ext B.next) <=
     3*ord x (ext k)+10*Fb D x-12*PA D x+ord x (ext a)-w x:=by
   rw[show ((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ) by omega]
   exact(d x).2.1
  have c:=Finset.sum_le_sum v
  rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
   us,<-Finset.mul_sum,<-Nat.cast_sum,ts,ujZ A.lU.next A.lU.next_ne _ cl,
   <-Finset.mul_sum,W,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_add_distrib,<-Finset.mul_sum,F,<-Finset.mul_sum,<-Finset.mul_sum,g,n,J] at c
  change -jO u+2*((ratModel Φ).denom.natDegree:ℤ)+jO A.lU.next-2*jO B.next <=
   3*jO k+10*((D.n0+D.n1:ℕ):ℤ)-12*(D.n3:ℤ)+((D.gj 2).natDegree:ℤ)-z
  linarith only[c,f]
 ·intro N
  let b:=TN D
  let M (x:L):=max (4*b x) (b x+3*w x)
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
  have O:max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z) <= ∑ x∈set,M x:=by
   rw[<-bs,<-J,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
   exact max_le (Finset.sum_le_sum fun x _=>le_max_left _ _) (Finset.sum_le_sum fun x _=>le_max_right _ _)
  have v (x:L)(_:x∈set):
    -3*ord x (ext u)+18*((-ord x Φ).toNat:ℤ)+M x<=
     18*ord x (ext k)+4*ord x (ext a)+6*ord x (ext B.next)+60*Fb D x-
      72*PA D x:=by
   have z:((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ):=by omega
   rw[z]
   exact(d x).2.2 N
  have c:=Finset.sum_le_sum v
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,us,<-Finset.mul_sum,<-Nat.cast_sum,ts,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   <-Finset.mul_sum,F,<-Finset.mul_sum,n,<-Finset.mul_sum,W,<-Finset.mul_sum,<-Finset.mul_sum,g] at c
  change -3*jO u+18*((ratModel Φ).denom.natDegree:ℤ)+max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)<=_
  linarith only[c,f,O]
