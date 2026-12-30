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
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=Mb u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
noncomputable def Ym.secondPhiPoleDegree {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):ℕ:=
 (ratModel (ext (A.Akq B))).denom.natDegree
theorem SSE {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let k:=Mb (udG p q r)
  let u:=Mb (ud5 s q r)
  let Qw:ℤ:=A.secondPhiPoleDegree B
  let l:ℤ:=(D.n0+D.n1:ℕ)
  let Lc:ℤ:=D.n3
  (A.P≠0 -> -2*u+2*Qw<=4*k+Mb A.P+Mb B.next+14*l-16*Lc)/\
  (let z:ℤ:=(uby.Px (D.gj 2)).natDegree;
   -u+2*Qw+Mb A.Ow.next-2*Mb B.next<=
    3*k+10*l-12*Lc+((D.gj 2).natDegree:ℤ)-z)/\
  (A.P=0 ->
   let z:ℤ:=(uby.Px (D.gj 2)).natDegree;
   -3*u+18*Qw+max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)<=
    18*k+4*((D.gj 2).natDegree:ℤ)+6*Mb B.next+60*l-72*Lc):=by
 let k:=udG p q r
 let u:=ud5 s q r
 let a:=KT (D.gj 2)
 let Φ:=ext (A.Akq B)
 let pΦ:=(ratModel Φ).denom.roots.toFinset
 let Ay0:=support (ext k)∪support (ext u)
 let BB2:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let ADK:=((D.gj 2).map jK).roots.toFinset
 let CNN:=(pΦ∪uil D)∪((ui8 D∪ADK)∪support (ext A.Ow.next))
 let set:=(Ay0∪BB2)∪CNN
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
 have AtV:CNN⊆set:=Finset.subset_union_right
 have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans AtV)
 have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans AtV)
 have co:ui8 D∪ADK⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans AtV)
 have cl:support (ext A.Ow.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans AtV)
 have ks:=ujZ k (ukF s p q r p2 q2 r2) set ck
 have us:=ujZ u (ukT s p0 q r q2 r2) set cu
 have fs:=ujZ B.next B.next_ne set cf
 have ts:=uxK Φ set ct
 have three:=uo9 D Kw set cc
 have slots:=umP D set
 have jJ (x:L):=SSD A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x
 have Ay7:=ujZ a (nz _ D.ucc) set ca
 have BbB:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at Ay7
  rw[AAJ] at Ay7
  exact Ay7
 let z:ℤ:=(uby.Px (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have Ar7:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_right.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[ucj];omega
 refine ⟨?_,?_,?_⟩
 .intro Pn
  have row (x:L) (_:x∈set):
    -2*ord x (ext u)+2*((-ord x Φ).toNat:ℤ)<=
     4*ord x (ext k)+ord x (ext A.P)+ord x (ext B.next)+14*oM D x-16*udQ D x:=by
   have z:((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ):=by omega
   rw[z]
   exact (jJ x).1 Pn
  have sum:=Finset.sum_le_sum row
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,us,<-Finset.mul_sum,<-Nat.cast_sum,ts,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   <-Finset.mul_sum,ks,ujZ A.P Pn _ cp,fs,<-Finset.mul_sum,<-Finset.mul_sum,three] at sum
  change -2*Mb u+2*((ratModel Φ).denom.natDegree:ℤ)<=_
  linarith only[sum,slots]
 .have row (x:L) (_:x∈set):
    -ord x (ext u)+2*((-ord x Φ).toNat:ℤ)+ord x (ext A.Ow.next)-2*ord x (ext B.next)<=
     3*ord x (ext k)+10*oM D x-12*udQ D x+ord x (ext a)-odd x:=by
   rw[show ((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ) by omega]
   exact (jJ x).2.1
  have sum:=Finset.sum_le_sum row
  rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
   us,<-Finset.mul_sum,<-Nat.cast_sum,ts,ujZ A.Ow.next A.Ow.next_ne _ cl,
   <-Finset.mul_sum,fs,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_add_distrib,<-Finset.mul_sum,ks,<-Finset.mul_sum,<-Finset.mul_sum,three,BbB,Ar7] at sum
  change -Mb u+2*((ratModel Φ).denom.natDegree:ℤ)+Mb A.Ow.next-2*Mb B.next<=
   3*Mb k+10*((D.n0+D.n1:ℕ):ℤ)-12*(D.n3:ℤ)+((D.gj 2).natDegree:ℤ)-z
  linarith only[sum,slots]
 .intro Bfg
  let b:=uem D
  let save (x:L):=max (4*b x) (b x+3*odd x)
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
  have lower:max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)<=∑ x∈set,save x:=by
   rw[<-bs,<-Ar7,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
   exact max_le (Finset.sum_le_sum fun x _=>le_max_left _ _) (Finset.sum_le_sum fun x _=>le_max_right _ _)
  have row (x:L) (_:x∈set):
    -3*ord x (ext u)+18*((-ord x Φ).toNat:ℤ)+save x<=
     18*ord x (ext k)+4*ord x (ext a)+6*ord x (ext B.next)+60*oM D x-
      72*udQ D x:=by
   have z:((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ):=by omega
   rw[z]
   exact (jJ x).2.2 Bfg
  have sum:=Finset.sum_le_sum row
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,us,<-Finset.mul_sum,<-Nat.cast_sum,ts,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   <-Finset.mul_sum,ks,<-Finset.mul_sum,BbB,<-Finset.mul_sum,fs,<-Finset.mul_sum,<-Finset.mul_sum,three] at sum
  change -3*Mb u+18*((ratModel Φ).denom.natDegree:ℤ)+max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)<=_
  linarith only[sum,slots,lower]
