import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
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
attribute [local irreducible] LY
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=Mb u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem total {D:Mt} {s:Ra D}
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
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (t:AML) (v:G) (hv:A.P=0->v≠0/\
   Mb v<=t.Kw ((Ym.Aaa D s-2097152)/2+2*Mb T)
    ((max B.num.natDegree B.den.natDegree:ℤ)-A.Ow.den.natDegree) (Mb R)/\
   ∀ x:L,
    let o:=ord x (ext A.Ow.next)
    let l:= -ord x (ext (ud5 s q r))
    let a:=ord x (ext (KT (D.gj 2)))
    let g:=ord x (ext (KT A.G))
    let z:=ord x (ext (KT B.den))
    let H:=ord x (ext (udG p q r))
    ∃ J W:ℤ,2*J=o-l+2*z-2*a/\2*W=H-2*a/\
     t.jJ (g-z) J W (ord x (ext R)) (ord x (ext T)) (ord x v)):
  let k:=Mb (udG p q r)-4*(D.n3:ℤ)
  let l:= -Mb (ud5 s q r)
  let Qw:ℤ:=A.secondPhiPoleDegree B
  let i:ℤ:=(D.n0+D.n1:ℕ)
  let a:ℤ:=(D.gj 2).natDegree
  let d:=Mb B.next
  let o:=Mb A.Ow.next
  let b:ℤ:=D.n1
  let z:ℤ:=(uby.Px (D.gj 2)).natDegree
  let y:ℤ:=A.Ow.den.natDegree
  let u:ℤ:=max B.num.natDegree B.den.natDegree
  (A.P≠0->0<=6*k-4*l-2*Qw+a+11*d-4*o-z+28*i-6*b+3*Mb A.P)/\
  (A.P=0 ->
   0<=15*k-20*Qw+3*a+6*d+2*o-z+50*i-2*b/\z<=o-d+i/\
   ∃ (aux:Bool),∀ flag:Bool,(0<=score flag t k l Qw a d o z i b y
    (t.Kw ((Ym.Aaa D s-2097152)/2+2*Mb T) (u-y) (Mb R)) ((ucu.sK D:ℤ)+D.n3) (Mb R) (D.n3:ℤ)/\
    0<=ufZ flag t k l Qw a d z i b y
    (t.Kw ((Ym.Aaa D s-2097152)/2+2*Mb T) (u-y) (Mb R)) D.n3 (Mb R) (Mb T))/\
    0<=uey aux t k l Qw a d o z i b y (Mb R) D.n3
     (t.Kw ((Ym.Aaa D s-2097152)/2+2*Mb T) (u-y) (Mb R))
     (IDZ aux ((Ym.Aaa D s-2097152)/2+2*Mb T))):=by
 obtain ⟨aux,w,wn,M85,wpoint⟩:=Sic A Rn Tn norm t (by
  intro hp ht x
  subst t
  obtain ⟨J,W,_,_,pt⟩:=(hv hp).2.2 x
  exact pt.1)
 let k:=udG p q r
 let u:=ud5 s q r
 let a:=KT (D.gj 2)
 let Φ:=ext (A.Akq B)
 let pΦ:=(ratModel Φ).denom.roots.toFinset
 let Ay0:=support (ext k)∪support (ext u)
 let BB2:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let ADK:=((D.gj 2).map jK).roots.toFinset
 let CNN:=(pΦ∪uil D)∪((ui8 D∪ADK)∪support (ext A.Ow.next))
 let den:=KT B.den
 let Cdi:=support (ext den)∪(support v∪((support (ext R)∪support (ext T))∪support w))
 let set:=(Ay0∪BB2)∪(CNN∪Cdi)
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
 have AtV:CNN⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have BgG:Cdi⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have cd:support (ext den)⊆set:=Finset.subset_union_left.trans BgG
 have cv:support v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans BgG)
 have crt:support (ext R)∪support (ext T)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
 have cw:support w⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
 have cr:support (ext R)⊆set:=Finset.subset_union_left.trans crt
 have tsT:=ujZ T Tn set (Finset.subset_union_right.trans crt)
 have rs:=ujZ R Rn set cr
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
 have jJ (x:L):=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x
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
 let b:=uem D
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
 have ls:=ujZ A.Ow.next A.Ow.next_ne _ cl
 let Qw (x:L):=((-ord x Φ).toNat:ℤ)
 have zs:(∑ x∈set,Qw x)=((A.secondPhiPoleDegree B):ℤ):=by
  dsimp only[Qw]
  rw[<-Nat.cast_sum,ts]
  rfl
 have pn (x:L):Qw x=max 0 (-ord x Φ):=by dsimp only[Qw];omega
 let val (x:L):=ord x (ext k)-4*udQ D x
 have vs:(∑ x∈set,val x)=Mb k-4*(D.n3:ℤ):=by
  dsimp only[val]
  rw[Finset.sum_sub_distrib,<-Finset.mul_sum,ks,three]
 refine ⟨?_,?_⟩
 .intro Pn
  have ps:=ujZ A.P Pn _ cp
  have row (x:L) (_:x∈set):
    0<=6*val x-4*(-ord x (ext u))-2*Qw x+ord x (ext a)+11*ord x (ext B.next)-
     4*ord x (ext A.Ow.next)-odd x+28*oM D x-6*b x+3*ord x (ext A.P):=by
   rw[pn]
   exact (jJ x).1 Pn
  have total:=Finset.sum_nonneg row
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
   <-Finset.mul_sum,vs,us,zs,BbB,fs,ls,Ar7,bs,ps] at total
  change 0<=6*(Mb k-4*(D.n3:ℤ))-4*(-Mb u)-2*(A.secondPhiPoleDegree B:ℤ)+
   ((D.gj 2).natDegree:ℤ)+11*Mb B.next-4*Mb A.Ow.next-z+
   28*((D.n0+D.n1:ℕ):ℤ)-6*(D.n1:ℤ)+3*Mb A.P
  linarith only[total,slots]
 .intro hp
  constructor
  .have row (x:L) (_:x∈set):
     0<=15*val x-20*Qw x+3*ord x (ext a)+6*ord x (ext B.next)+
      2*ord x (ext A.Ow.next)-odd x+50*oM D x-2*b x:=by
    rw[pn]
    exact ((jJ x).2 hp).1
   have total:=Finset.sum_nonneg row
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,
    vs,zs,BbB,fs,ls,Ar7,bs] at total
   change 0<=15*(Mb k-4*(D.n3:ℤ))-20*(A.secondPhiPoleDegree B:ℤ)+
    3*((D.gj 2).natDegree:ℤ)+6*Mb B.next+2*Mb A.Ow.next-
    z+50*((D.n0+D.n1:ℕ):ℤ)-2*(D.n1:ℤ)
   linarith only[total,slots]
  .refine ⟨?_,?_⟩
   .have row (x:L) (_:x∈set):
      odd x<=ord x (ext A.Ow.next)-ord x (ext B.next)+oM D x:=
     ((jJ x).2 hp).2.1
    have total:=Finset.sum_le_sum row
    rw[Ar7,Finset.sum_add_distrib,Finset.sum_sub_distrib,ls,fs] at total
    linarith only[total,slots]
   refine ⟨aux,?_⟩
   intro flag
   obtain ⟨_,bound,vpoint⟩:=hv hp
   have dv:(∑ x∈set,ord x v)=Mb v:=
    ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
   have ds:(∑ x∈set,ord x (ext den))=(A.Ow.den.natDegree:ℤ):=by
    have hs:=ujZ den (nz _ B.ASI) set cd
    dsimp only[den] at hs
    rw[AAJ,(A.Jrc B hp Φn).1] at hs
    exact hs
   refine ⟨⟨?_,?_⟩,?_⟩
   .have row (x:L) (_:x∈set):
      0<=score flag t (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
       (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x)
       (ord x (ext den)) (ord x v) (uwp D x+udQ D x) (ord x (ext R)) (udQ D x):=by
     obtain ⟨J,W,je,we,pt⟩:=vpoint x
     rw[pn]
     exact (((jJ x).2 hp).2.2 flag t _ J W je we pt).1.1
    have total:=Finset.sum_nonneg row
    change 0<=score flag t (Mb k-4*(D.n3:ℤ)) (-Mb u) (A.secondPhiPoleDegree B)
     (D.gj 2).natDegree (Mb B.next) (Mb A.Ow.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.Ow.den.natDegree:ℤ)
     (t.Kw ((Ym.Aaa D s-2097152)/2+2*Mb T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.Ow.den.natDegree) (Mb R))
     ((ucu.sK D:ℤ)+D.n3) (Mb R) (D.n3:ℤ)
    have ex:=SCA D set
    cases t<;>cases flag<;>
     simp only[score,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      <-Finset.mul_sum,vs,us,zs,BbB,fs,ls,Ar7,bs,ds,dv,three,rs] at total ⊢<;>
     linarith only[total,slots,bound,ex]
   .have row (x:L) (_:x∈set):
      0<=ufZ flag t (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
       (odd x) (oM D x) (b x)
       (ord x (ext den)) (ord x v) (udQ D x) (ord x (ext R)) (ord x (ext T)):=by
     obtain ⟨J,W,je,we,pt⟩:=vpoint x
     rw[pn]
     exact (((jJ x).2 hp).2.2 flag t _ J W je we pt).1.2
    have total:=Finset.sum_nonneg row
    change 0<=ufZ flag t (Mb k-4*(D.n3:ℤ)) (-Mb u) (A.secondPhiPoleDegree B)
     (D.gj 2).natDegree (Mb B.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.Ow.den.natDegree:ℤ)
     (t.Kw ((Ym.Aaa D s-2097152)/2+2*Mb T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.Ow.den.natDegree) (Mb R))
     D.n3 (Mb R) (Mb T)
    cases t<;>cases flag<;>
     simp only[ufZ,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      <-Finset.mul_sum,vs,us,zs,BbB,fs,ls,Ar7,bs,ds,dv,three,rs,tsT] at total ⊢<;>
     first | exact le_rfl | linarith only[total,slots,bound]
   .have dw:(∑ x∈set,ord x w)=Mb w:=
     ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
    have row (x:L) (_:x∈set):
      0<=uey aux t (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
       (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x)
       (ord x (ext den)) (ord x (ext R)) (udQ D x) (ord x v) (ord x w):=by
     obtain ⟨J,W,je,we,pt⟩:=vpoint x
     rw[pn]
     exact (((jJ x).2 hp).2.2 flag t _ J W je we pt).2 aux _ (fun ht=>wpoint hp ht x)
    have total:=Finset.sum_nonneg row
    change 0<=uey aux t (Mb k-4*(D.n3:ℤ)) (-Mb u) (A.secondPhiPoleDegree B)
     (D.gj 2).natDegree (Mb B.next) (Mb A.Ow.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.Ow.den.natDegree:ℤ) (Mb R) (D.n3:ℤ)
     (t.Kw ((Ym.Aaa D s-2097152)/2+2*Mb T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.Ow.den.natDegree) (Mb R))
     (IDZ aux ((Ym.Aaa D s-2097152)/2+2*Mb T))
    cases t<;>cases aux<;>
     simp only[uey,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      <-Finset.mul_sum,vs,us,zs,BbB,fs,ls,Ar7,bs,ds,dv,three,rs,dw] at total ⊢<;>
     first | exact le_rfl | linarith only[total,slots,bound,M85]
