import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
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
attribute [local irreducible] jF
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private lemma ujZ(u:E)(a:u≠0)(s:Finset L)(h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=jO u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u a
lemma total{D:kA}{s:pX D}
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
  (O: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (t:VG)(v:G)(hv:A.P=0->v≠0 /\
   jO v<=t.cap ((CQ.aea D s-2097152)/2+2*jO T)
    ((max B.num.natDegree B.den.natDegree:ℤ)-A.lU.den.natDegree) (jO R) /\
   ∀ x:L,
    let o:=ord x (ext A.lU.next)
    let l:= -ord x (ext (Uy s q r))
    let a:=ord x (ext (ji (D.gj 2)))
    let g:=ord x (ext (ji A.G))
    let z:=ord x (ext (ji B.den))
    let H:=ord x (ext (PE p q r))
    ∃ J W:ℤ,2*J=o-l+2*z-2*a/\2*W=H-2*a /\
     t.DJ (g-z) J W (ord x (ext R)) (ord x (ext T)) (ord x v)):
  let k:=jO (PE p q r)-4*(D.n3:ℤ)
  let l:= -jO (Uy s q r)
  let c:ℤ:=A.aUw B
  let i:ℤ:=(D.n0+D.n1:ℕ)
  let a:ℤ:=(D.gj 2).natDegree
  let d:=jO B.next
  let o:=jO A.lU.next
  let b:ℤ:=D.n1
  let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
  let y:ℤ:=A.lU.den.natDegree
  let u:ℤ:=max B.num.natDegree B.den.natDegree
  (A.P≠0->0<=6*k-4*l-2*c+a+11*d-4*o-z+28*i-6*b+3*jO A.P) /\
  (A.P=0 ->
   0<=15*k-20*c+3*a+6*d+2*o-z+50*i-2*b/\z<=o-d+i /\
   ∃ (aux:Bool),∀ e:Bool,(0<=score e t k l c a d o z i b y
    (t.cap ((CQ.aea D s-2097152)/2+2*jO T) (u-y) (jO R)) ((Ef.HV D:ℤ)+D.n3) (jO R) (D.n3:ℤ) /\
    0<=ufZ e t k l c a d z i b y
    (t.cap ((CQ.aea D s-2097152)/2+2*jO T) (u-y) (jO R)) D.n3 (jO R) (jO T)) /\
    0<=uey aux t k l c a d o z i b y (jO R) D.n3
     (t.cap ((CQ.aea D s-2097152)/2+2*jO T) (u-y) (jO R))
     (ehE aux ((CQ.aea D s-2097152)/2+2*jO T))):=by
 obtain⟨aux,w,wn,wcap,wpoint⟩:=mje A Rn Tn norm t (by
  intro hp ht x
  subst t
  obtain⟨J,W,_,_,pt⟩:=(hv hp).2.2 x
  exact pt.1)
 let k:=PE p q r
 let u:=Uy s q r
 let a:=ji (D.gj 2)
 let Φ:=ext (A.ag5 B)
 let wh:=(ratModel Φ).denom.roots.toFinset
 let wd:=support (ext k)∪support (ext u)
 let wf:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let wc:=((D.gj 2).map jK).roots.toFinset
 let wa:=(wh∪uil D)∪((ui8 D∪wc)∪support (ext A.lU.next))
 let den:=ji B.den
 let wb:=support (ext den)∪(support v∪((support (ext R)∪support (ext T))∪support w))
 let set:=(wd∪wf)∪(wa∪wb)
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
 have U:wa⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have V:wb⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have cd:support (ext den)⊆set:=Finset.subset_union_left.trans V
 have cv:support v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans V)
 have wg:support (ext R)∪support (ext T)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans V))
 have cw:support w⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans V))
 have cr:support (ext R)⊆set:=Finset.subset_union_left.trans wg
 have wi:=ujZ T Tn set (Finset.subset_union_right.trans wg)
 have rs:=ujZ R Rn set cr
 have ct:wh⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans U)
 have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans U)
 have co:ui8 D∪wc⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans U)
 have cl:support (ext A.lU.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans U)
 have ks:=ujZ k (ukF s p q r p2 q2 r2) set ck
 have us:=ujZ u (ukT s p0 q r q2 r2) set cu
 have fs:=ujZ B.next B.next_ne set cf
 have ts:=uxK Φ set ct
 have M:=uo9 D cap set cc
 have f:=umP D set
 have DJ (x:L):=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap O x
 have F:=ujZ a (nz _ D.GV) set ca
 have j:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at F
  rw[spatialDegree_algebraMap] at F
  exact F
 let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
 let N (x:L):=ord x (ext a)%2
 have n:(∑ x∈set,N x)=z:=by
  have h:=unq jK (D.gj 2) D.GV set
   (Finset.subset_union_right.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[N,a]
  rw[LD];omega
 let b:=TN D
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
 have ls:=ujZ A.lU.next A.lU.next_ne _ cl
 let c (x:L):=((-ord x Φ).toNat:ℤ)
 have zs:(∑ x∈set,c x)=((A.aUw B):ℤ):=by
  dsimp only[c]
  rw[<- Nat.cast_sum,ts]
  rfl
 have pn (x:L):c x=max 0 (-ord x Φ):=by dsimp only[c];omega
 let S (x:L):=ord x (ext k)-4*PA D x
 have vs:(∑ x∈set,S x)=jO k-4*(D.n3:ℤ):=by
  dsimp only[S]
  rw[Finset.sum_sub_distrib,<- Finset.mul_sum,ks,M]
 refine⟨?_,?_⟩
 ·intro Pn
  have ps:=ujZ A.P Pn _ cp
  have m (x:L)(_:x∈set):
    0<=6*S x-4*(-ord x (ext u))-2*c x+ord x (ext a)+11*ord x (ext B.next)-
     4*ord x (ext A.lU.next)-N x+28*Fb D x-6*b x+3*ord x (ext A.P):=by
   rw[pn]
   exact(DJ x).1 Pn
  have total:=Finset.sum_nonneg m
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
   <- Finset.mul_sum,vs,us,zs,j,fs,ls,n,bs,ps] at total
  change 0<=6*(jO k-4*(D.n3:ℤ))-4*(-jO u)-2*(A.aUw B:ℤ)+
   ((D.gj 2).natDegree:ℤ)+11*jO B.next-4*jO A.lU.next-z+
   28*((D.n0+D.n1:ℕ):ℤ)-6*(D.n1:ℤ)+3*jO A.P
  linarith only[total,f]
 ·intro hp
  constructor
  ·have m (x:L)(_:x∈set):
     0<=15*S x-20*c x+3*ord x (ext a)+6*ord x (ext B.next)+
      2*ord x (ext A.lU.next)-N x+50*Fb D x-2*b x:=by
    rw[pn]
    exact((DJ x).2 hp).1
   have total:=Finset.sum_nonneg m
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,
    vs,zs,j,fs,ls,n,bs] at total
   change 0<=15*(jO k-4*(D.n3:ℤ))-20*(A.aUw B:ℤ)+
    3*((D.gj 2).natDegree:ℤ)+6*jO B.next+2*jO A.lU.next-
    z+50*((D.n0+D.n1:ℕ):ℤ)-2*(D.n1:ℤ)
   linarith only[total,f]
  ·refine⟨?_,?_⟩
   ·have m (x:L)(_:x∈set):
      N x<=ord x (ext A.lU.next)-ord x (ext B.next)+Fb D x:=
     ((DJ x).2 hp).2.1
    have total:=Finset.sum_le_sum m
    rw[n,Finset.sum_add_distrib,Finset.sum_sub_distrib,ls,fs] at total
    linarith only[total,f]
   refine⟨aux,?_⟩
   intro e
   obtain⟨_,bound,vpoint⟩:=hv hp
   have dv:(∑ x∈set,ord x v)=jO v:=
    ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
   have ds:(∑ x∈set,ord x (ext den))=(A.lU.den.natDegree:ℤ):=by
    have hs:=ujZ den (nz _ B.abU) set cd
    dsimp only[den] at hs
    rw[spatialDegree_algebraMap,(A.fvE B hp Φn).1] at hs
    exact hs
   refine⟨⟨?_,?_⟩,?_⟩
   ·have m (x:L)(_:x∈set):
      0<=score e t (S x) (-ord x (ext u)) (c x) (ord x (ext a)) (ord x (ext B.next))
       (ord x (ext A.lU.next)) (N x) (Fb D x) (b x)
       (ord x (ext den)) (ord x v) (uwp D x+PA D x) (ord x (ext R)) (PA D x):=by
     obtain⟨J,W,je,we,pt⟩:=vpoint x
     rw[pn]
     exact(((DJ x).2 hp).2.2 e t _ J W je we pt).1.1
    have total:=Finset.sum_nonneg m
    change 0<=score e t (jO k-4*(D.n3:ℤ)) (-jO u) (A.aUw B)
     (D.gj 2).natDegree (jO B.next) (jO A.lU.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.lU.den.natDegree:ℤ)
     (t.cap ((CQ.aea D s-2097152)/2+2*jO T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.lU.den.natDegree) (jO R))
     ((Ef.HV D:ℤ)+D.n3) (jO R) (D.n3:ℤ)
    have ex:=lM9 D set
    cases t<;>cases e<;>
     simp only[score,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      <- Finset.mul_sum,vs,us,zs,j,fs,ls,n,bs,ds,dv,M,rs] at total ⊢<;>
     linarith only[total,f,bound,ex]
   ·have m (x:L)(_:x∈set):
      0<=ufZ e t (S x) (-ord x (ext u)) (c x) (ord x (ext a)) (ord x (ext B.next))
       (N x) (Fb D x) (b x)
       (ord x (ext den)) (ord x v) (PA D x) (ord x (ext R)) (ord x (ext T)):=by
     obtain⟨J,W,je,we,pt⟩:=vpoint x
     rw[pn]
     exact(((DJ x).2 hp).2.2 e t _ J W je we pt).1.2
    have total:=Finset.sum_nonneg m
    change 0<=ufZ e t (jO k-4*(D.n3:ℤ)) (-jO u) (A.aUw B)
     (D.gj 2).natDegree (jO B.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.lU.den.natDegree:ℤ)
     (t.cap ((CQ.aea D s-2097152)/2+2*jO T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.lU.den.natDegree) (jO R))
     D.n3 (jO R) (jO T)
    cases t<;>cases e<;>
     simp only[ufZ,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      <- Finset.mul_sum,vs,us,zs,j,fs,ls,n,bs,ds,dv,M,rs,wi] at total ⊢<;>
     first | exact le_rfl | linarith only[total,f,bound]
   ·have dw:(∑ x∈set,ord x w)=jO w:=
     ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
    have m (x:L)(_:x∈set):
      0<=uey aux t (S x) (-ord x (ext u)) (c x) (ord x (ext a)) (ord x (ext B.next))
       (ord x (ext A.lU.next)) (N x) (Fb D x) (b x)
       (ord x (ext den)) (ord x (ext R)) (PA D x) (ord x v) (ord x w):=by
     obtain⟨J,W,je,we,pt⟩:=vpoint x
     rw[pn]
     exact(((DJ x).2 hp).2.2 e t _ J W je we pt).2 aux _ (fun ht=>wpoint hp ht x)
    have total:=Finset.sum_nonneg m
    change 0<=uey aux t (jO k-4*(D.n3:ℤ)) (-jO u) (A.aUw B)
     (D.gj 2).natDegree (jO B.next) (jO A.lU.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.lU.den.natDegree:ℤ) (jO R) (D.n3:ℤ)
     (t.cap ((CQ.aea D s-2097152)/2+2*jO T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.lU.den.natDegree) (jO R))
     (ehE aux ((CQ.aea D s-2097152)/2+2*jO T))
    cases t<;>cases aux<;>
     simp only[uey,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      <- Finset.mul_sum,vs,us,zs,j,fs,ls,n,bs,ds,dv,M,rs,dw] at total ⊢<;>
     first | exact le_rfl | linarith only[total,f,bound,wcap]
