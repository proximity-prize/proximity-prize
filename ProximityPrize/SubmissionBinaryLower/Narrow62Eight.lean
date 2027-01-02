import ProximityPrize.SubmissionBinaryLower.CompanionNs73
import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
import ProximityPrize.SubmissionBinaryLower.AffineRank71
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section UnitNarrow62Coord
section EarlierProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial
open scoped BigOperators Classical
variable {F:Type} [Field F]
lemma u2Q[CharP F 2]{a b:F[X]}(h: ∃ x:F[X],a=x^256)
  (g: ∃ y:F[X],b=y^256): ∃ z:F[X],a+b=z^256:=by
 obtain⟨x,rfl⟩ := h
 obtain⟨y,rfl⟩ := g
 exact⟨x+y,by rw[show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2]⟩
lemma ajX[CharP F 2]{a b:F[X]}(h: ∃ x:F[X],a=x^256)
  (g: ∃ y:F[X],b=y^256): ∃ z:F[X],a*b=z^256:=by
 obtain⟨x,rfl⟩ := h
 obtain⟨y,rfl⟩ := g
 exact⟨x*y,by rw[mul_pow]⟩
lemma fyk{ι:Type} [Fintype ι](w P:ι->F[X])
    (m: ∀ j,P j≠0)
    (d:Function.Injective (fun j=>(P j).natDegree % 256))
    (p:(∑ j,(w j)^256*P j)=0): ∀ j,w j=0:=by
  classical
  intro k
  by_contra n
  have r:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
  let a:=fun i=>((w i)^256*P i).natDegree
  have l (i:ι)(h:w i≠0):a i % 256=(P i).natDegree % 256:=by
    unfold a
    rw[natDegree_mul (pow_ne_zero _ h) (m i),natDegree_pow]
    omega
  obtain⟨i,hi,top⟩ := Finset.exists_max_image _ a r
  have o:=(Finset.mem_filter.mp hi).2
  have e:=congrArg (fun f:F[X]=>f.coeff (a i)) p
  rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
  ·exact(leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 256 o) (m i))) e
  · intro j _ c
    by_cases g:w j=0
    ·simp[g]
    apply coeff_eq_zero_of_natDegree_lt
    have q:=top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)
    apply lt_of_le_of_ne q
    intro b
    exact c (d (by dsimp only;rw[<- l j g, <- l i o,b]))
  ·simp
set_option maxHeartbeats 1000000 in
lemma gab(a b c d e f g h i A B C D E G H J K:F[X])
    (r:A≠0/\B≠0/\C≠0/\D≠0/\E≠0/\G≠0/\H≠0/\J≠0/\K≠0)
    (p:Function.Injective (fun j:Fin 9=>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j %256))
    (q:a^256*A+b^256*B+c^256*C+d^256*D+e^256*E+f^256*G+g^256*H+h^256*J+i^256*K=0):
    a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0:=by
  let P:Fin 9->F[X]:= ![A,B,C,D,E,G,H,J,K]
  let w:Fin 9->F[X]:= ![a,b,c,d,e,f,g,h,i]
  have l: ∀ j,P j≠0:=by
    simp[P,Fin.forall_fin_succ]
    exact r
  have k:Function.Injective (fun j=>(P j).natDegree % 256):=by
    have n:(fun j=>(P j).natDegree % 256)=
        (fun j:Fin 9=> ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,
          G.natDegree,H.natDegree,J.natDegree,K.natDegree] j %256):=by
      funext j
      fin_cases j<;>rfl
    rw[n]
    exact p
  have o:(∑ j,(w j)^256*P j)=0:=by
    simpa [Fin.sum_univ_succ,w,P,add_assoc] using q
  have m:=fyk w P l k o
  exact⟨m 0,m 1,m 2,m 3,m 4,m 5,m 6,m 7,m 8⟩
end ProximityPrize.SubmissionBinaryLower.DE.ML
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial Fq
def apW:List BF64:=[iU 11514205241521327094,iU 13882058297921451800,iU 3523549151193694166,iU 17251925224209711922,iU 18424978675751467944,iU 2199721683974577723,iU 13937705101553825206]
def afI:List BF64:=[iU 8726280712008958303,iU 11029343062314147498,iU 17348851961250754092,iU 9917150692430176809,iU 7700410121209112377,iU 1108027264790146869]
def ahb:List BF64:=[iU 17549120773025786521,iU 16448562884191515321,iU 6062244813411805756,iU 11220593152255590862,iU 8241460155509842265]
def bac:List BF64:=[iU 5416493476324243984,iU 8000060096150541630,iU 5900978283620214582,iU 12503627828839866642,iU 10759816446114113425,iU 11585814640840578162]
def cYT:BF64:=iU 11677124383326883216
def aXp:BF64:=iU 9576953425637492254
def buC:BF64:=iU 377910841720274611
def a2M:List BF64:=[iU 14420655465752952238]
def eKq:BF64:=iU 1686471137281040391
def eKs:BF64:=iU 9846875927718274361
def a6q:List BF64:=[iU 9365273550423700524,iU 12196315139988160447,iU 4351768033929145628,iU 13314419174675038603,iU 17020920402517488704,iU 1]
def bBy:BF64:=iU 2050277389904451117
def aXq:BF64:=iU 18073301694001084946
def afc:BF64:=iU 6602781286094946561
def bae:List BF64:=[iU 14507540657468855355,iU 9605351795903344506,iU 12650599774402462991,iU 6999958194050891920,iU 11585076597524068211,iU 5720810528518376241,iU 1]
private lemma uK:sq Ih=
 plus (plus apW (scale buC Ih)) (shift 8 a2M):=by decide+kernel
private lemma uI:sq apW=
 plus (plus bac (scale eKq apW)) (scale eKs Ih):=by decide+kernel
private lemma uM:FY=
 plus (plus (plus afI (scale cYT Ih)) (scale aXp apW)) (shift 8 a6q):=by decide+kernel
private lemma uO:sq FY=
    plus (plus (plus (plus ahb (scale afc afI)) (scale bBy Ih))
      (scale aXq apW)) (shift 8 bae):=by decide+kernel
variable {F:Type} [Field F] [CharP F 2] [IsAlgClosed F]
private lemma wS(z:F): ∃ q:F[X],C z=q^256:=by
 obtain⟨q,e⟩ := IsAlgClosed.exists_pow_nat_eq z (n:=256) oQ
 exact⟨C q,by rw[<- map_pow,e]⟩
lemma aWp(η:BF64 →+* F):
    let L:=linear η Ih
    let R:=linear η FY
    ∃ T V W N a b j k m n c d g h u t:F[X],
    T.natDegree=64/\V.natDegree=32/\W.natDegree=16/\N.natDegree<=32 /\
    a≠0/\b≠0/\(d-a*h)≠0/\a.natDegree=0/\b.natDegree=0/\d.natDegree=0 /\
    g.natDegree=0/\h.natDegree=0/\(∃x,a=x^256)/\(∃x,b=x^256) /\
    (∃x,j=x^256)/\(∃x,k=x^256)/\(∃x,m=x^256)/\(∃x,n=x^256) /\
    (∃x,c=x^256)/\(∃x,d=x^256)/\(∃x,g=x^256)/\(∃x,h=x^256) /\
    (∃x,u=x^256)/\(∃x,t=x^256) /\
    L^2=T+j*L+k/\T^2=N+m*T+n*L+t /\
    R=V+a*L+b*T+c/\R^2=W+h*V+d*L+g*T+u /\
    T=linear η apW /\
    V=linear η afI /\
    W=linear η ahb /\
    N=linear η bac /\
    a=C (η cYT) /\
    b=C (η aXp) /\
    j=C (η buC) /\
    k=(linear η a2M)^256 /\
    m=C (η eKq) /\
    n=C (η eKs) /\
    c=(linear η a6q)^256 /\
    d=C (η bBy) /\
    g=C (η aXq) /\
    h=C (η afc) /\
    u=(linear η bae)^256 /\
    t=0:=by
  let σ:BF64 →+* F[X]:=C.comp η
  have e {c:BF64}(n:c≠0):σ c≠0:=
    C_ne_zero.mpr ((map_ne_zero η).mpr n)
  refine⟨linear η apW,linear η afI,linear η ahb,linear η bac,
    σ cYT,σ aXp,σ buC,(linear η a2M)^256,σ eKq,σ eKs,
    (linear η a6q)^256,σ bBy,σ aXq,σ afc,(linear η bae)^256,0,
    Kt η apW 6 oQ (by decide+kernel),
    Kt η afI 5 oQ (by decide+kernel),
    Kt η ahb 4 oQ (by decide+kernel),
    ujC η bac 5 oQ,
    e (by decide+kernel),e (by decide+kernel), ?_,
    natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,
    wS _,wS _,wS _,⟨_,rfl⟩,wS _,wS _,⟨_,rfl⟩,
    wS _,wS _,wS _,⟨_,rfl⟩,⟨0,by simp⟩,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw[<- map_mul,<- map_sub]
    exact e (by decide+kernel)
  · change (Fq.leval σ Ih Polynomial.X)^2=_
    rw[<- Fq.lsq,uK,Fq.afO,Fq.afO,Fq.amJ,Fq.avk]
    rfl
  · change (Fq.leval σ apW Polynomial.X)^2=_
    rw[<- Fq.lsq,uI,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,add_zero]
    rfl
  · change Fq.leval σ FY Polynomial.X=_
    rw[uM,Fq.afO,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,Fq.avk]
    rfl
  · change (Fq.leval σ FY Polynomial.X)^2=_
    rw[<- Fq.lsq,uO,Fq.afO,Fq.afO,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,Fq.amJ,Fq.avk]
    rfl
lemma hU1(η:BF64 →+* F):
  let L:=linear η Ih
  let R:=linear η FY
  ∃ T V W N a b j k m n c d g h u t:F[X],
  T.natDegree=64/\V.natDegree=32/\W.natDegree=16/\N.natDegree<=32 /\
  a≠0/\b≠0/\(d-a*h)≠0/\a.natDegree=0/\b.natDegree=0/\d.natDegree=0 /\
  g.natDegree=0/\h.natDegree=0/\(∃x,a=x^256)/\(∃x,b=x^256) /\
  (∃x,j=x^256)/\(∃x,k=x^256)/\(∃x,m=x^256)/\(∃x,n=x^256) /\
  (∃x,c=x^256)/\(∃x,d=x^256)/\(∃x,g=x^256)/\(∃x,h=x^256) /\
  (∃x,u=x^256)/\(∃x,t=x^256) /\
  L^2=T+j*L+k/\T^2=N+m*T+n*L+t /\
  R=V+a*L+b*T+c/\R^2=W+h*V+d*L+g*T+u:=by
 obtain⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,Hq⟩:=aWp η
 obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
 obtain⟨ll,tt,rr,ss,_⟩:=Hq
 exact⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩
end ProximityPrize.SubmissionBinaryLower.DE.ML
end UnitNarrow62Coord
section UnitNarrow62Grid
set_option maxRecDepth 9200
set_option maxHeartbeats 3200000
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
def Mg(a:F[X]):= ∃ z:F[X],a=z^256
private lemma Mg.add{a b:F[X]}(u:Mg a)(v:Mg b):Mg (a+b):=
 u2Q u v
private lemma Mg.sub{a b:F[X]}(u:Mg a)(v:Mg b):Mg (a-b):=by
 rw[sub_eq_add_neg,CharTwo.neg_eq]
 exact u.add v
private lemma Mg.mul{a b:F[X]}(u:Mg a)(v:Mg b):Mg (a*b):=
 ajX u v
private lemma Mg.pow(a:F[X]):Mg (a^256):=⟨a,rfl⟩
private lemma uS{a b c d e f g h i:F[X]}
    (n:Mg a)(o:Mg b)(p:Mg c)(q:Mg d)(r:Mg e)
    (s:Mg f)(t:Mg g)(u:Mg h)(v:Mg i)
    (A B C D E G H J K:F[X])
    (m:A≠0/\B≠0/\C≠0/\D≠0/\E≠0/\G≠0/\H≠0/\J≠0/\K≠0)
    (k:Function.Injective (fun j:Fin 9=>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j %256))
    (l:a*A+b*B+c*C+d*D+e*E+f*G+g*H+h*J+i*K=0):
    a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0:=by
  obtain⟨a,rfl⟩:=n
  obtain⟨b,rfl⟩:=o
  obtain⟨c,rfl⟩:=p
  obtain⟨d,rfl⟩:=q
  obtain⟨e,rfl⟩:=r
  obtain⟨f,rfl⟩:=s
  obtain⟨g,rfl⟩:=t
  obtain⟨h,rfl⟩:=u
  obtain⟨i,rfl⟩:=v
  obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=gab a b c d e f g h i A B C D E G H J K m k l
  simp
private def wP(d q v w:ℕ):Fin 12->ℕ:=
 ![q,q+2*d,q+d,q+3*d,v,2*d+v,d+v,3*d+v,w,2*d+w,d+w,3*d+w]
private lemma wQ(d q v w:ℕ)(m:d≠0)
 (h0:q%d≠v%d)(h1:q%d≠w%d)(h2:v%d≠w%d):
 Function.Injective (fun i=>wP d q v w i % (d*4)):=by
 let b (x:ℕ):=if x=0 then q else if x=1 then v else w
 let k (i:Fin 12):=2*(i.val%2)+i.val%4/2
 have f (i:Fin 12):wP d q v w i=d*k i+b (i.val/4):=by
  fin_cases i<;>simp[wP,k,b,mul_comm,add_comm]
 have l (x y:ℕ)(hx:x<3)(hy:y<3)(h:b x%d=b y%d):x=y:=by
  unfold b at h
  split_ifs at h<;>omega
 intro i j h
 change wP d q v w i%(d*4)=wP d q v w j%(d*4) at h
 rw[f,f] at h
 have g:Nat.ModEq (d*4) (d*k i+b (i.val/4)) (d*k j+b (j.val/4)):=h
 have s:=g.of_dvd (dvd_mul_right d 4)
 have a:i.val/4=j.val/4:=l _ _ oT oT
    (Nat.ModEq.modulus_mul_add.symm.trans (s.trans Nat.ModEq.modulus_mul_add))
 rw[a] at g
 have c:Nat.ModEq 4 (k i) (k j):=Nat.ModEq.mul_left_cancel' m (Nat.ModEq.add_right_cancel' _ g)
 change k i%4=k j%4 at c
 have e (z:Fin 12):z.val=4*(z.val/4)+2*(k z%4%2)+k z%4/2:=by fin_cases z<;>simp[k]
 apply Fin.ext
 exact(e i).trans ((by rw[a,c]:4*(i.val/4)+2*(k i%4%2)+k i%4/2=4*(j.val/4)+2*(k j%4%2)+k j%4/2).trans (e j).symm)
private lemma w1(d q v w r:ℕ)(c:d≠0)
 (h0:q%d≠v%d)(h1:q%d≠w%d)(h2:v%d≠w%d)(e:r=w\/r=v):
 Function.Injective (fun i:Fin 9=>![q,q+2*d,q+d,v,w,q+3*d,2*d+v,2*d+w,d+r] i%(d*4)):=by
 have g:=wQ d q v w c h0 h1 h2
 rcases e with h|h
 ·subst r
  let u:Fin 9->Fin 12:=![0,1,2,4,8,3,5,9,10]
  have a:∀i j,u i=u j->i=j:=by unfold u;decide
  have b:∀i:Fin 9,![q,q+2*d,q+d,v,w,q+3*d,2*d+v,2*d+w,d+w] i=wP d q v w (u i):=by
   intro i;fin_cases i<;>rfl
  intro i j h
  apply a i j
  apply g
  simpa only[b] using h
 ·subst r
  let u:Fin 9->Fin 12:=![0,1,2,4,8,3,5,9,6]
  have a:∀i j,u i=u j->i=j:=by unfold u;decide
  have b:∀i:Fin 9,![q,q+2*d,q+d,v,w,q+3*d,2*d+v,2*d+w,d+v] i=wP d q v w (u i):=by
   intro i;fin_cases i<;>rfl
  intro i j h
  apply a i j
  apply g
  simpa only[b] using h
private lemma wO{p:F[X]}{n:ℕ}(a:p.natDegree=n)(h:0<n):p≠0:=by
 intro z;rw[z,natDegree_zero] at a;omega
noncomputable section
private def wR(T V N E b:F[X]):=T*(V*E)+b*N*E^2
private lemma uU(q v w r:ℕ)
    (h:q<v+32)(g:v<q+64)(l:q<w+32)(k:w<q+128)
    (f:w≠q+64)(c:w≠v)(b:w<v+64)(d:v<w+64)
    (e:v≠q)(nu:w≠q)(a:r=w\/r=max v w):
    Function.Injective (fun j:Fin 9=>
      ![q,q+128,q+64,v,w,q+192,128+v,128+w,64+r] j %256):=by
  exact w1 64 q v w r oQ oT oT oT oT
private lemma uV{E L T V W N a b D G:F[X]}{v w:ℕ}
    (z:E≠0)(y:L.natDegree=128)(dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v)(dw:W.natDegree=w)
    (dn:N.natDegree<=32)(R:V≠0)(wn:W≠0)
    (vp:2*E.natDegree<v+32)(vl:v<2*E.natDegree+64)(wp:2*E.natDegree<w+32)(wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64)(ne:w≠v)(lt:w<v+64)(nl:v<w+64)
    (nv:v≠2*E.natDegree)(nu:w≠2*E.natDegree)
    (s:a≠0)(bn:b≠0)
    (i:a.natDegree=0)(db:b.natDegree=0)(dD:D.natDegree=0)(dG:G.natDegree=0)
    {d e f g j k l m n:F[X]}
    (A:Mg d)(B:Mg e)(C:Mg f)
    (H:Mg g)(I:Mg j)(J:Mg k)
    (K:Mg l)(M:Mg m)(O:Mg n)
    (eq:d*E^2+e*(L*E^2)+f*(T*E^2)+g*(V*E)+j*W+
      k*(a*L*T*E^2+wR T V N E b)+
      l*(a*L*(V*E)-b*wR T V N E b)+
      m*(a*L*W-G*wR T V N E b)+
      n*(a*(T*W+G*N*E^2)-D*wR T V N E b)=0):
    d=0/\e=0/\f=0/\g=0/\j=0/\k=0/\l=0/\m=0/\n=0:=by
  have o:=wO y oQ
  have x:=wO dt oQ
  have u:=pow_ne_zero 2 z
  let U:=wR T V N E b
  have Q:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+128:=by rw[natDegree_mul o u,Q,y]<;>omega
  have d2:(T*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul x u,Q,dt]<;>omega
  have S:(V*E).natDegree=v:=by rw[natDegree_mul R z,dv]<;>omega
  have t (c:F[X])(hc:c.natDegree=0):(c*N*E^2).natDegree<=2*E.natDegree+32:=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
  have du:U.natDegree=64+v:=by
    have h:(T*(V*E)).natDegree=64+v:=by
      rw[natDegree_mul x (mul_ne_zero R z),dt,S]<;>omega
    have:=t b db
    unfold U wR
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h
  have un:=wO du oT
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+192:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+192:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero s o) x) u,
        natDegree_mul (mul_ne_zero s o) x,natDegree_mul s o,Q,dt,i,y]<;>omega
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=128+v:=by
    have h:(a*L*(V*E)).natDegree=128+v:=by
      rw[natDegree_mul (mul_ne_zero s o) (mul_ne_zero R z),natDegree_mul s o,i,y,S]<;>omega
    have wa:=natDegree_mul_le (p:=b) (q:=U)
    exact(natDegree_sub_eq_left_of_natDegree_lt oT).trans h
  have d7:(a*L*W-G*U).natDegree=128+w:=by
    have h:(a*L*W).natDegree=128+w:=by
      rw[natDegree_mul (mul_ne_zero s o) wn,natDegree_mul s o,i,y,dw]<;>omega
    have wa:=natDegree_mul_le (p:=G) (q:=U)
    exact(natDegree_sub_eq_left_of_natDegree_lt oT).trans h
  let r:=if D=0 then w else max v w
  have dr:r=w\/r=max v w:=by unfold r;split<;>simp
  have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=64+r:=by
    have h:(T*W).natDegree=64+w:=by rw[natDegree_mul x wn,dt,dw]<;>omega
    have:=t G dG
    have h':(T*W+G*N*E^2).natDegree=64+w:=
      (natDegree_add_eq_left_of_natDegree_lt oT).trans h
    have ha:=natDegree_mul s (wO h' oT)
    by_cases P:D=0
    ·unfold r;rw[if_pos P,P,zero_mul,sub_zero]<;>omega
    unfold r;rw[if_neg P]
    have hd:=natDegree_mul P un
    by_cases hv:v<w
    ·rw[natDegree_sub_eq_left_of_natDegree_lt oT]<;>omega
    rw[natDegree_sub_eq_right_of_natDegree_lt oT]<;>omega
  refine uS A B C H I J K M O (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨u,mul_ne_zero o u,mul_ne_zero x u,mul_ne_zero R z,wn,
      wO d5 oT,wO d6 oT,wO d7 oT,wO d8 oT⟩ ?_ eq
  rw[d5,d6,d7,d8,d1,d2,S,dw,Q]
  exact uU _ _ _ _ vp vl wp wl nw ne lt nl nv nu dr
private lemma uW{E L T V W N a b D G:F[X]}{v w:ℕ}
    (P:E≠0)(J:L.natDegree=128)(dt:T.natDegree=64)
    (M:V.natDegree+E.natDegree=v)(O:W.natDegree=w)
    (K:N.natDegree<=32)(vn:V≠0)(wn:W≠0)
    (vp:2*E.natDegree<v+32)(vl:v<2*E.natDegree+64)(wp:2*E.natDegree<w+32)(wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64)(S:w≠v)(R:w<v+64)(U:v<w+64)
    (i:v≠2*E.natDegree)(nu:w≠2*E.natDegree)
    (p:a≠0)(B:b≠0)
    (I:a.natDegree=0)(db:b.natDegree=0)(C:D.natDegree=0)(H:G.natDegree=0)
    (s:Mg a)(pb:Mg b)(pD:Mg D)(pG:Mg G)
    {g h j k c d l e f:F[X]}
    (t:Mg g)(u:Mg h)(x:Mg j)
    (y:Mg k)(m:Mg c)(z:Mg d)
    (A:Mg l)(n:Mg e)(o:Mg f)
    (Q:g*E^2+h*(L*E^2)+j*(T*E^2)+k*(V*E)+l*W+
      (b*c+a*d+G*e+D*f)*(L*T*E^2)+
      c*(L*(V*E))+d*wR T V N E b+
      e*(L*W)+f*(T*W+G*N*E^2)=0):
    g=0/\h=0/\j=0/\k=0/\c=0/\d=0/\l=0/\e=0/\f=0:=by
  have pg:=(((pb.mul m).add (s.mul z)).add (pG.mul n)).add (pD.mul o)
  have q:=uV P J dt M O K vn wn vp vl wp wl nw S R U i nu p B I db C H
    (s.mul t) (s.mul u) (s.mul x) (s.mul y) (s.mul A) pg m n o (by linear_combination a*Q)
  obtain⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
  rw[r4,r7,r8,mul_zero,mul_zero,mul_zero,zero_add,add_zero,add_zero] at r
  exact⟨(mul_eq_zero.mp r0).resolve_left p,(mul_eq_zero.mp r1).resolve_left p,
    (mul_eq_zero.mp r2).resolve_left p,(mul_eq_zero.mp r3).resolve_left p,r4,
    (mul_eq_zero.mp r).resolve_left p,(mul_eq_zero.mp r6).resolve_left p,r7,r8⟩
private lemma uX{E L T R V W N a b c d g h u j k m n t:F[X]}{v w:ℕ}
    (en:E≠0)(dl:L.natDegree=128)(dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v)(dw:W.natDegree=w)
    (dn:N.natDegree<=32)(vn:V≠0)(wn:W≠0)
    (vp:2*E.natDegree<v+32)(vl:v<2*E.natDegree+64)(wp:2*E.natDegree<w+32)(wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64)(ne:w≠v)(lt:w<v+64)(nl:v<w+64)
    (nv:v≠2*E.natDegree)(nu:w≠2*E.natDegree)
    (an:a≠0)(bn:b≠0)
    (da:a.natDegree=0)(db:b.natDegree=0)(dd:d.natDegree=0)(dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (M:Mg a)(O:Mg b)(pj:Mg j)(pk:Mg k)(pm:Mg m)
    (pn:Mg n)(S:Mg c)(U:Mg d)(i:Mg g)(H:Mg h)
    (pu:Mg u)(pt:Mg t)
    (ll:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (wa:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    {A B C p e f r l o:F[X]}
    (I:Mg A)(J:Mg B)(K:Mg C)
    (x:Mg p)(D:Mg e)(G:Mg f)
    (s:Mg r)(y:Mg l)(z:Mg o)
    (eq:(A+B*L+C*T)*E^2+(p+e*L+f*T)*R*E+(r+l*L+o*T)*R^2=0):
    A=0/\B=0/\C=0/\p=0/\e=0/\f=0/\r=0/\l=0/\o=0:=by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans oT)))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans oT)))
  have P:Mg (a*e+d*l):=(M.mul D).add (U.mul y)
  have Q:Mg (b*f+g*o):=(O.mul G).add (i.mul z)
  have A0:Mg (A+c*p+u*r+(a*e+d*l)*k+(b*f+g*o)*t):=
    (((I.add (S.mul x)).add (pu.mul s)).add (P.mul pk)).add (Q.mul pt)
  have A1:Mg (B+c*e+u*l+(a*p+d*r)+(a*e+d*l)*j+(b*f+g*o)*n):=
    ((((J.add (S.mul D)).add (pu.mul y)).add ((M.mul x).add (U.mul s))).add (P.mul pj)).add (Q.mul pn)
  have A2:Mg (C+c*f+u*o+(b*p+g*r)+(a*e+d*l)+(b*f+g*o)*m):=
    ((((K.add (S.mul G)).add (pu.mul z)).add ((O.mul x).add (i.mul s))).add P).add (Q.mul pm)
  have q:=uW en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    M O (U.sub (M.mul H)) (i.sub (O.mul H)) A0 A1 A2
    (x.add (H.mul s)) (D.add (H.mul y)) (G.add (H.mul z)) s y z (by
      unfold wR
      rw[wa,rv] at eq
      linear_combination eq-(a*e+d*l)*E^2*ll-(b*f+g*o)*E^2*tt)
  obtain⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩:=q
  simp only[mul_zero,add_zero] at r3 r4 r5
  rw[r3] at r0
  simp only[r3,r4,r5,mul_zero,zero_mul,add_zero] at r0 r1 r2
  exact⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩
lemma fxJ{E L T R V W N a b c d g h u j k m n t:F[X]}{v w:ℕ}
    (U:E≠0)(O:L.natDegree=128)(dt:T.natDegree=64)
    (Q:V.natDegree+E.natDegree=v)(S:W.natDegree=w)
    (P:N.natDegree<=32)(vn:V≠0)(wn:W≠0)
    (vp:2*E.natDegree<v+32)(vl:v<2*E.natDegree+64)(wp:2*E.natDegree<w+32)(wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64)(ne:w≠v)(i:w<v+64)(nl:v<w+64)
    (nv:v≠2*E.natDegree)(nu:w≠2*E.natDegree)
    (H:a≠0)(I:b≠0)
    (J:a.natDegree=0)(db:b.natDegree=0)(K:d.natDegree=0)(dg:g.natDegree=0)
    (M:h.natDegree=0)
    (pa:Mg a)(pb:Mg b)(B:Mg j)(C:Mg k)(pm:Mg m)
    (pn:Mg n)(pc:Mg c)(pd:Mg d)(pg:Mg g)(ph:Mg h)
    (pu:Mg u)(pt:Mg t)
    (G:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (D:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (p s y r x z e f l:F[X])
    (A:p^256*E^2+s^256*R*E+y^256*R^2+
       r^256*L*E^2+x^256*L*R*E+z^256*L*R^2+
       e^256*L^2*E^2+f^256*L^2*R*E+l^256*L^2*R^2=0):
    p=0/\s=0/\y=0/\r=0/\x=0/\z=0/\e=0/\f=0/\l=0:=by
  have o:=Mg.pow (F:=F)
  have q:=uX U O dt Q S P vn wn vp vl wp wl nw ne i nl nv nu H I J db K dg M
    pa pb B C pm pn pc pd pg ph pu pt G tt rv D
    ((o p).add (C.mul (o e))) ((o r).add (B.mul (o e))) (o e)
    ((o s).add (C.mul (o f))) ((o x).add (B.mul (o f))) (o f)
    ((o y).add (C.mul (o l))) ((o z).add (B.mul (o l))) (o l) (by
      rw[G] at A
      linear_combination A)
  obtain⟨x0,x1,x2,y0,y1,y2,z0,z1,z2⟩:=q
  simp only[x2,y2,z2,mul_zero,add_zero] at x0 x1 y0 y1 z0 z1
  exact⟨eq_zero_of_pow_eq_zero x0,eq_zero_of_pow_eq_zero y0,eq_zero_of_pow_eq_zero z0,
    eq_zero_of_pow_eq_zero x1,eq_zero_of_pow_eq_zero y1,eq_zero_of_pow_eq_zero z1,
    eq_zero_of_pow_eq_zero x2,eq_zero_of_pow_eq_zero y2,eq_zero_of_pow_eq_zero z2⟩
lemma hOj{E L T R V W N a b c d g h u j k m n t:F[X]}{v w:ℕ}
    (M:E≠0)(I:L.natDegree=128)(dt:T.natDegree=64)
    (K:V.natDegree=E.natDegree+v)(A:W.natDegree=2*E.natDegree+w)
    (J:N.natDegree<=32)(vp:0<v)(vl:v<64)(wp:0<w)(wl:w<128)
    (nw:w≠64)(ne:w≠v)(lt:w<v+64)
    (B:a≠0)(C:b≠0)(Dn:d-a*h≠0)
    (D:a.natDegree=0)(db:b.natDegree=0)(G:d.natDegree=0)(dg:g.natDegree=0)
    (H:h.natDegree=0)
    (P:Mg a)(Q:Mg b)(pj:Mg j)(pk:Mg k)(pm:Mg m)
    (pn:Mg n)(S:Mg c)(U:Mg d)(i:Mg g)(ph:Mg h)
    (pu:Mg u)(pt:Mg t)
    (O:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (z:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (e o r f p s l q x:F[X])
    (y:e^256*E^2+o^256*R*E+r^256*R^2+
       f^256*L*E^2+p^256*L*R*E+s^256*L*R^2+
       l^256*L^2*E^2+q^256*L^2*R*E+x^256*L^2*R^2=0):
    e=0/\o=0/\r=0/\f=0/\p=0/\s=0/\l=0/\q=0/\x=0:=by
  refine fxJ (v:=2*E.natDegree+v) M I dt oT A J
    (wO K oT) (wO A oT)
    oT oT oT oT oT
    oT oT oT oT oT
    B C D db G dg H P Q pj pk pm pn S U i ph pu pt O tt rv z
    e o r f p s l q x y
open Fq uoI
lemma cT0[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(G:e≠0)(_cop:IsCoprime p e)
    (_lo:8192 < max (256*e.natDegree+128) (256*p.natDegree))
    (S:p.natDegree < e.natDegree+64)
    (J:p.natDegree≠e.natDegree+8)(D:p.natDegree≠e.natDegree+16)
    (E:p.natDegree≠e.natDegree+32)
    (f s A l y B o z C:F[X])
    (H:let L:=linear η Ih;let r:=e*linear η FY+p
         f^256*e^2+s^256*r*e+A^256*r^2+
         l^256*L*e^2+y^256*L*r*e+B^256*L*r^2+
         o^256*L^2*e^2+z^256*L^2*r*e+C^256*L^2*r^2=0):
    f=0/\s=0/\A=0/\l=0/\y=0/\B=0/\o=0/\z=0/\C=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=hU1 η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩:=Hq
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have K:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  let V:=e*V₀+p
  let W:=e^2*W₀+p^2-h*p*e
  let v:=max 32 (p.natDegree-e.natDegree)
  let w:=max 16 (2*p.natDegree-2*e.natDegree)
  have M:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul G (wO dv0 oQ)
    unfold V v
    by_cases a:p.natDegree<e.natDegree+32
    ·rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
    rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
  have O:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 G) (wO dw0 oQ)
    rw[natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have P:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+8
      ·rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
      rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
    unfold W
    unfold w at *
    rw[natDegree_sub_eq_left_of_natDegree_lt oT];omega
  have Q:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have I:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact hOj G K dt M O dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt Q I f s A l y B o z C H
lemma dsU[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(q:e≠0)(_cop:IsCoprime p e)
    (_lo:8192 < max (256*e.natDegree+128) (256*p.natDegree))
    (s:max e.natDegree p.natDegree<=58)
    (n:p.natDegree≠e.natDegree+8)(l:p.natDegree≠e.natDegree+16)
    (m:p.natDegree≠e.natDegree+32)
    (a d h b f j c g k:F[X])
    (o:let L:=linear η Ih;let r:=e*linear η FY+p
         a^256*e^2+d^256*r*e+h^256*r^2+
         b^256*L*e^2+f^256*L*r*e+j^256*L*r^2+
         c^256*L^2*e^2+g^256*L^2*r*e+k^256*L^2*r^2=0):
    a=0/\d=0/\h=0/\b=0/\f=0/\j=0/\c=0/\g=0/\k=0:=by
  exact cT0 η q _cop _lo oT n l m a d h b f j c g k o
private lemma uG{x0 x1 x2 x3 y0 h k l m n o p:F[X]}
    (p0:Mg x0)(p1:Mg x1)(p2:Mg x2)(D:Mg x3)
    (E:Mg y0)(G:Mg h)(H:Mg k)(I:Mg l)
    (J:Mg m)(K:Mg n)(e:Mg o)(f:Mg p)
    (P:Fin 12->F[X])
    (C: ∀ j,P j≠0)
    (g:Function.Injective (fun j:Fin 12=>(P j).natDegree % 256))
    (q:x0*P 0+x1*P 1+x2*P 2+x3*P 3 +
          y0*P 4+h*P 5+k*P 6+l*P 7 +
          m*P 8+n*P 9+o*P 10+p*P 11=0):
    x0=0/\x1=0/\x2=0/\x3=0 /\
    y0=0/\h=0/\k=0/\l=0 /\
    m=0/\n=0/\o=0/\p=0:=by
  obtain⟨a0,rfl⟩ := p0;obtain⟨a1,rfl⟩ := p1;obtain⟨a2,rfl⟩ := p2;obtain⟨a3,rfl⟩ := D
  obtain⟨b0,rfl⟩ := E;obtain⟨b1,rfl⟩ := G;obtain⟨b2,rfl⟩ := H;obtain⟨b3,rfl⟩ := I
  obtain⟨c0,rfl⟩ := J;obtain⟨c1,rfl⟩ := K;obtain⟨c2,rfl⟩ := e;obtain⟨c3,rfl⟩ := f
  let w:Fin 12->F[X]:= ![a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3]
  have b:(∑ j:Fin 12,(w j)^256*P j)=0:=by
    rw[show (∑ j:Fin 12,(w j)^256*P j)=
      a0^256*P 0+a1^256*P 1+a2^256*P 2+a3^256*P 3 +
      b0^256*P 4+b1^256*P 5+b2^256*P 6+b3^256*P 7 +
      c0^256*P 8+c1^256*P 9+c2^256*P 10+c3^256*P 11 by
      simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,w,
        Matrix.cons_val_zero,Matrix.cons_val_succ]
      change a0^256*P 0+(a1^256*P 1+(a2^256*P 2+(a3^256*P 3 +
        (b0^256*P 4+(b1^256*P 5+(b2^256*P 6+(b3^256*P 7 +
        (c0^256*P 8+(c1^256*P 9+(c2^256*P 10+c3^256*P 11))))))))))=_
      ring]
    exact q
  have a:=fyk w P C g b
  have r:a0=0:=a 0;have s:a1=0:=a 1;have t:a2=0:=a 2;have u:a3=0:=a 3
  have v:b0=0:=a 4;have x:b1=0:=a 5;have y:b2=0:=a 6;have z:b3=0:=a 7
  have A:c0=0:=a 8;have B:c1=0:=a 9;have c:c2=0:=a 10;have d:c3=0:=a 11
  simp[r,s,t,u,v,x,y,z,A,B,c,d]
private lemma uP(q v w:ℕ)
    (g:q < v+32)(f:v < q+64)(k:q < w+32)(h:w < q+128)
    (e:w≠q+64)(b:w≠v)(a:w < v+64)(c:v < w+64)
    (d:v≠q)(nu:w≠q):
    Function.Injective (fun j:Fin 12=>
      ![q,q+128,q+64,q+192,v,128+v,64+v,192+v,
        w,128+w,64+w,192+w] j % 256):=by
  exact wQ 64 q v w oQ oT oT oT
private lemma ur{E L T V W N a b D G:F[X]}{v w:ℕ}
    (m:E≠0)(k:L.natDegree=128)(dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v)(u:W.natDegree=w)
    (dn:N.natDegree<=32)(n:V≠0)(s:W≠0)
    (vp:2*E.natDegree < v+32)(vl:v < 2*E.natDegree+64)
    (wp:2*E.natDegree < w+32)(wl:w < 2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64)(ne:w≠v)(lt:w < v+64)(nl:v < w+64)
    (nv:v≠2*E.natDegree)(nu:w≠2*E.natDegree)
    (da:a.natDegree=0)(db:b.natDegree=0)(dD:D.natDegree=0)(Q:G.natDegree=0)
    {x0 x1 x2 x3 y0 A B C H I J K:F[X]}
    (p0:Mg x0)(p1:Mg x1)(p2:Mg x2)(p3:Mg x3)
    (p4:Mg y0)(p5:Mg A)(p6:Mg B)(p7:Mg C)
    (p8:Mg H)(p9:Mg I)(y:Mg J)(z:Mg K)
    (eq:x0*E^2+x1*(L*E^2)+x2*(T*E^2)+x3*(L*T*E^2) +
          y0*(V*E)+A*(L*(V*E)) +
          B*(T*(V*E)+b*N*E^2) +
          C*(L*T*(V*E)+a*N*E^2+b*L*N*E^2) +
          H*W+I*(L*W) +
          J*(T*W+G*N*E^2) +
          K*(L*T*W+D*N*E^2+G*L*N*E^2)=0):
    x0=0/\x1=0/\x2=0/\x3=0 /\
    y0=0/\A=0/\B=0/\C=0 /\
    H=0/\I=0/\J=0/\K=0:=by
  have e:=wO k oQ
  have g:=wO dt oQ
  have l:=pow_ne_zero 2 m
  have o:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have U:(L*E^2).natDegree=2*E.natDegree+128:=by rw[natDegree_mul e l,o,k];omega
  have i:(T*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul g l,o,dt];omega
  have d3:(L*T*E^2).natDegree=2*E.natDegree+192:=by
    rw[natDegree_mul (mul_ne_zero e g) l,natDegree_mul e g,o,k,dt];omega
  have t:(V*E).natDegree=v:=by rw[natDegree_mul n m];omega
  have d5:(L*(V*E)).natDegree=128+v:=by rw[natDegree_mul e (mul_ne_zero n m),k,t]
  have d (c:F[X])(hc:c.natDegree=0):(c*N*E^2).natDegree<=2*E.natDegree+32:=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
  have f (c:F[X])(hc:c.natDegree=0):(c*L*N*E^2).natDegree<=2*E.natDegree+160:=by
    have R:(c*L).natDegree<=128:=natDegree_mul_le.trans oT
    have S:(c*L*N).natDegree<=160:=natDegree_mul_le.trans oT
    exact natDegree_mul_le.trans (by rw[o];omega)
  have M:(T*(V*E)+b*N*E^2).natDegree=64+v:=by
    have h:(T*(V*E)).natDegree=64+v:=by rw[natDegree_mul g (mul_ne_zero n m),dt,t]
    have:=d b db
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h
  have O:(L*T*(V*E)+a*N*E^2+b*L*N*E^2).natDegree=192+v:=by
    have h:(L*T*(V*E)).natDegree=192+v:=by
      rw[natDegree_mul (mul_ne_zero e g) (mul_ne_zero n m),natDegree_mul e g,k,dt,t]
    have R:=d a da
    have S:=f b db
    have x:(L*T*(V*E)+a*N*E^2).natDegree=192+v:=
      (natDegree_add_eq_left_of_natDegree_lt oT).trans h
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans x
  have d9:(L*W).natDegree=128+w:=by rw[natDegree_mul e s,k,u]
  have p:(T*W+G*N*E^2).natDegree=64+w:=by
    have h:(T*W).natDegree=64+w:=by rw[natDegree_mul g s,dt,u]
    have:=d G Q
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h
  have q:(L*T*W+D*N*E^2+G*L*N*E^2).natDegree=192+w:=by
    have h:(L*T*W).natDegree=192+w:=by
      rw[natDegree_mul (mul_ne_zero e g) s,natDegree_mul e g,k,dt,u]
    have R:=d D dD
    have S:=f G Q
    have x:(L*T*W+D*N*E^2).natDegree=192+w:=
      (natDegree_add_eq_left_of_natDegree_lt oT).trans h
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans x
  let P:Fin 12->F[X]:= ![E^2,L*E^2,T*E^2,L*T*E^2,
    V*E,L*(V*E),T*(V*E)+b*N*E^2,
    L*T*(V*E)+a*N*E^2+b*L*N*E^2,
    W,L*W,T*W+G*N*E^2,L*T*W+D*N*E^2+G*L*N*E^2]
  have nn: ∀ j:Fin 12,P j≠0:=by
    intro j;fin_cases j
    ·exact l
    ·exact mul_ne_zero e l
    ·exact mul_ne_zero g l
    ·exact mul_ne_zero (mul_ne_zero e g) l
    ·exact mul_ne_zero n m
    ·exact mul_ne_zero e (mul_ne_zero n m)
    ·exact wO M oT
    ·exact wO O oT
    ·exact s
    ·exact mul_ne_zero e s
    ·exact wO p oT
    ·exact wO q oT
  have r:(fun j:Fin 12=>(P j).natDegree % 256)=
      (fun j:Fin 12=> ![2*E.natDegree,2*E.natDegree+128,2*E.natDegree+64,
        2*E.natDegree+192,v,128+v,64+v,192+v,
        w,128+w,64+w,192+w] j % 256):=by
    funext j;fin_cases j<;>simp[P,o,U,i,d3,t,d5,M,O,u,d9,p,q]
  refine uG p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 y z P nn ?_ eq
  rw[r]
  exact uP (2*E.natDegree) v w vp vl wp wl nw ne lt nl nv nu
private lemma uu{E L T R V W N a b c d g h u j k m n t:F[X]}{v w:ℕ}
    (en:E≠0)(dl:L.natDegree=128)(dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v)(dw:W.natDegree=w)
    (dn:N.natDegree<=32)(vn:V≠0)(wn:W≠0)
    (vp:2*E.natDegree < v+32)(vl:v < 2*E.natDegree+64)
    (wp:2*E.natDegree < w+32)(wl:w < 2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64)(ne:w≠v)(lt:w < v+64)(nl:v < w+64)
    (nv:v≠2*E.natDegree)(nu:w≠2*E.natDegree)
    (da:a.natDegree=0)(db:b.natDegree=0)(dd:d.natDegree=0)(dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:Mg a)(pb:Mg b)(pj:Mg j)(pk:Mg k)(pm:Mg m)
    (M:Mg n)(pc:Mg c)(pd:Mg d)(pg:Mg g)(ph:Mg h)
    (pu:Mg u)(pt:Mg t)
    (ll:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (we:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    {x0 x1 x2 x3 y0 A B C D G H I:F[X]}
    (p0:Mg x0)(p1:Mg x1)(p2:Mg x2)(p3:Mg x3)
    (U:Mg y0)(i:Mg A)(p6:Mg B)(p7:Mg C)
    (J:Mg D)(K:Mg G)(e:Mg H)(f:Mg I)
    (eq:(x0+x1*L+x2*T+x3*L*T)*E^2 +
          (y0+A*L+B*T+C*L*T)*R*E +
          (D+G*L+H*T+I*L*T)*R^2=0):
    x0=0/\x1=0/\x2=0/\x3=0 /\
    y0=0/\A=0/\B=0/\C=0 /\
    D=0/\G=0/\H=0/\I=0:=by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans oT)))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans oT)))
  let O:=a*y0+d*D;let Q:=b*y0+g*D
  let s:=a*A+d*G;let S:=b*A+g*G
  let P:=a*B+d*H;let x:=b*B+g*H
  let l:=a*C+d*I;let o:=b*C+g*I
  have wa:Mg O:=(pa.mul U).add (pd.mul J)
  have wc:Mg Q:=(pb.mul U).add (pg.mul J)
  have y:Mg s:=(pa.mul i).add (pd.mul K)
  have wd:Mg S:=(pb.mul i).add (pg.mul K)
  have wb:Mg P:=(pa.mul p6).add (pd.mul e)
  have z:Mg x:=(pb.mul p6).add (pg.mul e)
  have p:Mg l:=(pa.mul p7).add (pd.mul f)
  have r:Mg o:=(pb.mul p7).add (pg.mul f)
  have A0:Mg (x0+c*y0+u*D+s*k+x*t+l*t+o*(n*k)):=
    (((((p0.add (pc.mul U)).add (pu.mul J)).add (y.mul pk)).add (z.mul pt)).add (p.mul pt)).add (r.mul (M.mul pk))
  have A1:Mg (x1+c*A+u*G+O+s*j+x*n+l*n+o*(n*j+t)):=
    ((((((p1.add (pc.mul i)).add (pu.mul K)).add wa).add (y.mul pj)).add (z.mul M)).add (p.mul M)).add (r.mul ((M.mul pj).add pt))
  have A2:Mg (x2+c*B+u*H+Q+s+x*m+l*(m+k)+o*n):=
    ((((((p2.add (pc.mul p6)).add (pu.mul e)).add wc).add y).add (z.mul pm)).add (p.mul (pm.add pk))).add (r.mul M)
  have A3:Mg (x3+c*C+u*I+S+P+l*j+o*m):=
    (((((p3.add (pc.mul p7)).add (pu.mul f)).add wd).add wb).add (p.mul pj)).add (r.mul pm)
  have q:=ur en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu da db dD dG
    A0 A1 A2 A3 (U.add (ph.mul J)) (i.add (ph.mul K)) (p6.add (ph.mul e)) (p7.add (ph.mul f))
    J K e f (by
      rw[we,rv] at eq
      unfold O Q s S P x l o
      linear_combination eq-(s+o*n+l*T)*E^2*ll-(x+l+o*L)*E^2*tt)
  obtain⟨r0,r1,r2,r3,r4,r5,r6,r7,rfl,rfl,rfl,rfl⟩ := q
  simp only[mul_zero,add_zero] at r4 r5 r6 r7
  simp only[O,Q,s,S,P,x,l,o,r4,r5,r6,r7,mul_zero,zero_mul,add_zero] at r0 r1 r2 r3
  exact⟨r0,r1,r2,r3,r4,r5,r6,r7,rfl,rfl,rfl,rfl⟩
lemma cfe{E L T R V W N a b c d g h u j k m n t:F[X]}{v w:ℕ}
    (Q:E≠0)(K:L.natDegree=128)(dt:T.natDegree=64)
    (O:V.natDegree+E.natDegree=v)(P:W.natDegree=w)
    (M:N.natDegree<=32)(vn:V≠0)(wn:W≠0)
    (vp:2*E.natDegree < v+32)(vl:v < 2*E.natDegree+64)
    (wp:2*E.natDegree < w+32)(wl:w < 2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64)(i:w≠v)(U:w < v+64)(nl:v < w+64)
    (nv:v≠2*E.natDegree)(nu:w≠2*E.natDegree)
    (H:a.natDegree=0)(db:b.natDegree=0)(I:d.natDegree=0)(dg:g.natDegree=0)
    (J:h.natDegree=0)
    (pa:Mg a)(pb:Mg b)(l:Mg j)(p:Mg k)(pm:Mg m)
    (pn:Mg n)(pc:Mg c)(pd:Mg d)(pg:Mg g)(ph:Mg h)
    (pu:Mg u)(pt:Mg t)
    (A:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (B:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x0 y0 D x1 C G x2 y z x3 r s:F[X])
    (x:x0^256*E^2+y0^256*R*E+D^256*R^2 +
           x1^256*L*E^2+C^256*L*R*E+G^256*L*R^2 +
           x2^256*L^2*E^2+y^256*L^2*R*E+z^256*L^2*R^2 +
           x3^256*L^3*E^2+r^256*L^3*R*E+s^256*L^3*R^2=0):
    x0=0/\y0=0/\D=0/\x1=0/\C=0/\G=0 /\
    x2=0/\y=0/\z=0/\x3=0/\r=0/\s=0:=by
  have e:=Mg.pow (F:=F)
  have S:L^3=L*T+j*T+(j*j+k)*L+j*k:=by
    linear_combination (L+j)*A
  have f:Mg (j*j+k):=(l.mul l).add p
  have o:Mg (j*k):=l.mul p
  have q:=uu Q K dt O P M vn wn vp vl wp wl nw i U nl nv nu H db I dg J
    pa pb l p pm pn pc pd pg ph pu pt A tt rv B
    (((e x0).add (p.mul (e x2))).add (o.mul (e x3)))
    (((e x1).add (l.mul (e x2))).add (f.mul (e x3)))
    ((e x2).add (l.mul (e x3))) (e x3)
    (((e y0).add (p.mul (e y))).add (o.mul (e r)))
    (((e C).add (l.mul (e y))).add (f.mul (e r)))
    ((e y).add (l.mul (e r))) (e r)
    (((e D).add (p.mul (e z))).add (o.mul (e s)))
    (((e G).add (l.mul (e z))).add (f.mul (e s)))
    ((e z).add (l.mul (e s))) (e s) (by
      rw[S,A] at x
      linear_combination x)
  obtain⟨hx0,hx1,hx2,hx3,hy0,hy1,hy2,hy3,hz0,hz1,hz2,hz3⟩ := q
  simp only[hx3,hy3,hz3,mul_zero,add_zero] at hx2 hy2 hz2 hx1 hy1 hz1 hx0 hy0 hz0
  simp only[hx2,hy2,hz2,mul_zero,add_zero] at hx1 hy1 hz1 hx0 hy0 hz0
  exact⟨eq_zero_of_pow_eq_zero hx0,eq_zero_of_pow_eq_zero hy0,eq_zero_of_pow_eq_zero hz0,
    eq_zero_of_pow_eq_zero hx1,eq_zero_of_pow_eq_zero hy1,eq_zero_of_pow_eq_zero hz1,
    eq_zero_of_pow_eq_zero hx2,eq_zero_of_pow_eq_zero hy2,eq_zero_of_pow_eq_zero hz2,
    eq_zero_of_pow_eq_zero hx3,eq_zero_of_pow_eq_zero hy3,eq_zero_of_pow_eq_zero hz3⟩
lemma iCm[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(J:e≠0)
    (hi:p.natDegree < e.natDegree+64)
    (O:p.natDegree≠e.natDegree+8)(C:p.natDegree≠e.natDegree+16)
    (D:p.natDegree≠e.natDegree+32)
    (f y E l z G o A H s B I:F[X])
    (K:let L:=linear η Ih;let r:=e*linear η FY+p
      f^256*e^2+y^256*r*e+E^256*r^2 +
      l^256*L*e^2+z^256*L*r*e+G^256*L*r^2 +
      o^256*L^2*e^2+A^256*L^2*r*e+H^256*L^2*r^2 +
      s^256*L^3*e^2+B^256*L^3*r*e+I^256*L^3*r^2=0):
    f=0/\y=0/\E=0/\l=0/\z=0/\G=0 /\
    o=0/\A=0/\H=0/\s=0/\B=0/\I=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=hU1 η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩:=Hq
  let L:=linear η Ih;let R:=e*linear η FY+p
  have Q:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e
  let v:=max 32 (p.natDegree-e.natDegree)
  let w:=max 16 (2*p.natDegree-2*e.natDegree)
  have S:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul J (wO dv0 oQ)
    unfold V v
    by_cases a:p.natDegree < e.natDegree+32
    ·rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
    ·rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
  have P:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 J) (wO dw0 oQ)
    rw[natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have U:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree < e.natDegree+8
      ·rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
      ·rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
    unfold W;unfold w at *
    rw[natDegree_sub_eq_left_of_natDegree_lt oT];omega
  have vn:=wO S (by unfold v;omega)
  have wn:=wO P (by unfold w;omega)
  have i:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have M:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact cfe J Q dt (V:=V) (W:=W) (v:=2*e.natDegree+v) (w:=2*e.natDegree+w)
    oT P dn vn wn
    (by unfold v;omega) (by unfold v;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) (by unfold v w;omega) (by unfold v w;omega) (by unfold v w;omega)
    (by unfold v;omega) (by unfold w;omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt i M
    f y E l z G o A H s B I K
end
end ProximityPrize.SubmissionBinaryLower.DE.ML
end UnitNarrow62Grid
section UnitNarrow62Eight
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
noncomputable section
lemma bWC(p:F[X])(n:ℕ):
 (p^2).coeff n=if 2∣n then (p.coeff (n/2))^2 else 0:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
   rw[add_pow_char _ _ 2,coeff_add,hp,hq,coeff_add,add_pow_char _ _ 2]
   split<;>simp
 | monomial j x=>
   rw[<- C_mul_X_pow_eq_monomial,mul_pow,<-pow_mul,<-map_pow,C_mul_X_pow_eq_monomial,
     C_mul_X_pow_eq_monomial]
   by_cases h:j*2=n
   · subst n
     simp[coeff_monomial,Finsupp.single_apply]
   · rw[coeff_monomial,Finsupp.single_apply,ite_eq_right h]
     split
     · rw[coeff_monomial,Finsupp.single_apply,ite_eq_right (show j≠n/2 by omega)]
       simp
     ·rfl
private def w0{K:Type} [Field K](h a b c d e:K):=
 (((a^2+h^2*b)^2+h^6*c)^2+h^14*d)^2+h^30*e
private lemma uT:
 w0 afc (Gg ahb 0) (Gg ahb 1) (Gg ahb 2)
  (Gg ahb 3) (Gg ahb 4)≠0:=by decide+kernel
private lemma uY(h c a b d:F):
 w0 h (h*c) (c^2+h*a) (a^2+h*b) (b^2+h*d) (d^2)=0:=by
 unfold w0
 have e:(h*c)^2+h^2*(c^2+h*a)=h^3*a:=by
  rw[mul_pow,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have f:(h^3*a)^2+h^6*(a^2+h*b)=h^7*b:=by
  rw[mul_pow,<-pow_mul,show 3*2=6 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have g:(h^7*b)^2+h^14*(b^2+h*d)=h^15*d:=by
  rw[mul_pow,<-pow_mul,show 7*2=14 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 rw[e,f,g,mul_pow,<-pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]
private lemma ua(η:BF64 →+* F)(A:F[X])(d:A.natDegree<=8):
 0 < (linear η ahb+A^2-C (η afc)*A).natDegree:=by
 by_contra! e
 have a (n:ℕ):η (Gg ahb n)=(A^2).coeff (2^n)+η afc*A.coeff (2^n):=by
  have b:=coeff_eq_zero_of_natDegree_lt (e.trans_lt (show 0 < 2^n by positivity))
  rw[coeff_sub,coeff_add,uek,coeff_C_mul] at b
  have t:=eq_sub_of_add_eq (sub_eq_zero.mp b)
  rw[t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have c:=(map_ne_zero η).mpr uT
 simp only[w0,map_add,map_mul,map_pow,a,bWC] at c
 apply c
 norm_num[coeff_eq_zero_of_natDegree_lt (d.trans_lt (show 8<16 by decide))]
 exact uY _ _ _ _ _
lemma cNt(A B e p:F[X])(d:ℕ)
 (b:e≠0)(f:p.natDegree<=e.natDegree+d)(g:B.natDegree<=e.natDegree)
 (c:B+e*A=p):A.natDegree<=d:=by
 by_cases a:A=0
 ·simp[a]
 have t:e*A=p-B:=eq_sub_of_add_eq' c
 have h:=natDegree_sub_le p B
 rw[<-t,natDegree_mul b a] at h
 omega
lemma brf(e p:F[X])(a:0<e.natDegree):
 ∃ A B:F[X],B.natDegree < e.natDegree/\B+e*A=p:=by
 exact⟨p/e,p%e,natDegree_mod_lt p oT,EuclideanDomain.mod_add_div _ _⟩
private lemma w9(η:BF64 →+* F){e p:F[X]}(b:0<e.natDegree)
 (d:p.natDegree<=e.natDegree+8):
 2*e.natDegree < (e^2*linear η ahb+p^2-C (η afc)*p*e).natDegree:=by
 obtain⟨A,B,bl,ef⟩ := brf e p b
 have a:e≠0:=by intro z;rw[z,natDegree_zero] at b;omega
 have c:=cNt A B e p _ a d bl.le ef
 have o:=ua η A c
 have g:linear η ahb+A^2-C (η afc)*A≠0:=by
  intro z;rw[z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 a) g
 rw[natDegree_pow] at h
 have t:(B^2-C (η afc)*B*e).natDegree<=2*e.natDegree:=by
   apply(natDegree_sub_le _ _).trans
   rw[natDegree_pow]
   exact max_le oT (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans oT))
 have f:e^2*linear η ahb+p^2-C (η afc)*p*e=
   e^2*(linear η ahb+A^2-C (η afc)*A)+(B^2-C (η afc)*B*e):=by
  rw[<- ef,add_pow_char _ _ 2];ring
 rw[f,natDegree_add_eq_left_of_natDegree_lt oT]
 omega
lemma gb8[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(E:e≠0)(_cop:IsCoprime p e)
    (P:8192 < max (256*e.natDegree+128) (256*p.natDegree))
    (B:p.natDegree=e.natDegree+8)
    (f q x l s y o v A:F[X])
    (C:let L:=linear η Ih;let r:=e*linear η FY+p
         f^256*e^2+q^256*r*e+x^256*r^2+
         l^256*L*e^2+s^256*L*r*e+y^256*L*r^2+
         o^256*L^2*e^2+v^256*L^2*r*e+A^256*L^2*r^2=0):
    f=0/\q=0/\x=0/\l=0/\s=0/\y=0/\o=0/\v=0/\A=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=aWp η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have H:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  let V:=e*V₀+p
  let W:=e^2*W₀+p^2-h*p*e
  have M:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have I:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul E M
    unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt oT]
    omega
  have K:2*e.natDegree < W.natDegree:=by
    unfold W
    rw[w₀,h₀]
    exact w9 η oT B.le
  have G:W.natDegree<=2*e.natDegree+16:=by
    apply(natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (by rw[natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
  let w:=W.natDegree-2*e.natDegree
  have J:W.natDegree=2*e.natDegree+w:=by unfold w;omega
  have O:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have D:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact hOj E H dt I J dn oQ oQ
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt O D f q x l s y o v A C
lemma cN3[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(n:e≠0)(_cop:IsCoprime p e)
    (o:8192 < max (256*e.natDegree+128) (256*p.natDegree))
    (q:max e.natDegree p.natDegree<=55)
    (l:p.natDegree=e.natDegree+8)
    (a d h b f j c g k:F[X])
    (m:let L:=linear η Ih;let r:=e*linear η FY+p
         a^256*e^2+d^256*r*e+h^256*r^2+
         b^256*L*e^2+f^256*L*r*e+j^256*L*r^2+
         c^256*L^2*e^2+g^256*L^2*r*e+k^256*L^2*r^2=0):
    a=0/\d=0/\h=0/\b=0/\f=0/\j=0/\c=0/\g=0/\k=0:=by
  exact gb8 η n _cop o l a d h b f j c g k m
lemma iIM[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(K:e≠0)
    (Q:0 < e.natDegree)(G:p.natDegree=e.natDegree+8)
    (f s B l x C o y D q A E:F[X])
    (I:let L:=linear η Ih;let r:=e*linear η FY+p
      f^256*e^2+s^256*r*e+B^256*r^2 +
      l^256*L*e^2+x^256*L*r*e+C^256*L*r^2 +
      o^256*L^2*e^2+y^256*L^2*r*e+D^256*L^2*r^2 +
      q^256*L^3*e^2+A^256*L^3*r*e+E^256*L^3*r^2=0):
    f=0/\s=0/\B=0/\l=0/\x=0/\C=0 /\
    o=0/\y=0/\D=0/\q=0/\A=0/\E=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=aWp η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq
  let L:=linear η Ih;let R:=e*linear η FY+p
  have O:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e
  have S:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have P:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul K S;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
  have H:2*e.natDegree < W.natDegree:=by
    unfold W;rw[w₀,h₀];exact w9 η Q G.le
  have M:W.natDegree<=2*e.natDegree+16:=by
    apply(natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (by rw[natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
  have i:V≠0:=by intro z;rw[z,natDegree_zero] at P;omega
  have wn:W≠0:=by intro z;rw[z,natDegree_zero] at H;omega
  have U:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have J:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact cfe K O dt (V:=V) (W:=W) (v:=2*e.natDegree+32) (w:=W.natDegree)
    oT rfl dn i wn
    oT oT oT oT
    oT oT oT oT oT oT
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt U J
    f s B l x C o y D q A E I
private lemma uR(η:BF64 →+* F){e p:F[X]}(a:e≠0)(f:e.natDegree=0)
  (g:p.natDegree<=8):
  0 < (e^2*linear η ahb+p^2-C (η afc)*p*e).natDegree:=by
 set c:F:=e.coeff 0
 have b:e=C c:=eq_C_of_natDegree_eq_zero f
 have l:c≠0:=by
  intro z;apply a;rw[b,z,map_zero]
 let A:F[X]:=C c⁻¹*p
 have j:e*A=p:=by
  dsimp only[A];rw[b, <- mul_assoc, <- map_mul,mul_inv_cancel₀ l,map_one,one_mul]
 have d:A.natDegree<=8:=(natDegree_C_mul_le _ _).trans g
 have o:=ua η A d
 have m:linear η ahb+A^2-C (η afc)*A≠0:=by
  intro z;rw[z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 a) m
 have k:e^2*linear η ahb+p^2-C (η afc)*p*e=
   e^2*(linear η ahb+A^2-C (η afc)*A):=by
  rw[<- j];ring
 rw[k,h];omega
lemma iqE[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(G:e≠0)
    (O:e.natDegree=0)(H:p.natDegree=8)
    (f s B l x C o y D q A E:F[X])
    (J:let L:=linear η Ih;let r:=e*linear η FY+p
      f^256*e^2+s^256*r*e+B^256*r^2 +
      l^256*L*e^2+x^256*L*r*e+C^256*L*r^2 +
      o^256*L^2*e^2+y^256*L^2*r*e+D^256*L^2*r^2 +
      q^256*L^3*e^2+A^256*L^3*r*e+E^256*L^3*r^2=0):
    f=0/\s=0/\B=0/\l=0/\x=0/\C=0 /\
    o=0/\y=0/\D=0/\q=0/\A=0/\E=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=aWp η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq
  let L:=linear η Ih;let R:=e*linear η FY+p
  have P:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e
  have S:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have Q:V.natDegree=32:=by
    have k:=natDegree_mul G S;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
  have I:0 < W.natDegree:=by
    unfold W;rw[w₀,h₀];exact uR η G O H.le
  have M:W.natDegree<=16:=by
    apply(natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (by rw[natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
  have i:V≠0:=by intro z;rw[z,natDegree_zero] at Q;omega
  have wn:W≠0:=by intro z;rw[z,natDegree_zero] at I;omega
  have U:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have K:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact cfe G P dt (V:=V) (W:=W) (v:=32) (w:=W.natDegree)
    oT rfl dn i wn
    oT oT oT oT
    oT oT oT oT oT oT
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt U K
    f s B l x C o y D q A E J
end
end ProximityPrize.SubmissionBinaryLower.DE.ML
end UnitNarrow62Eight
section UnitNarrow32Joint
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial Fq uoI
open scoped BigOperators Classical
noncomputable section
def ao3:List BF64:=[iU 1303618024835544134,iU 5684479608514716914,iU 14794250692487772167,iU 3932708424563777137,iU 14419344604273111850,iU 17767548665829407787]
def anr:List BF64:=[iU 14608929239452998791,iU 11816834735794750373,iU 26768567744636499,iU 14867416058248082883,iU 4864107176016921103]
def aFg:List BF64:=[iU 7766846860330507597,iU 13936145131238072881,iU 15579076690186077993,iU 8395405377498867834]
def dLI:List BF64:=[iU 15280965353600664308,iU 16603442231987070788,iU 1915903065863907817,iU 12016253143573823205,iU 7214403359884645075]
def aNL:BF64:=iU 12569172795180910173
def aA8:BF64:=iU 11811154227172110532
def eKn:BF64:=iU 7912219416426136313
def eKo:List BF64:=[iU 18433010755362860723]
def eKp:BF64:=iU 13754472596262200021
def eKr:BF64:=iU 1387671194695260064
def avn:List BF64:=[iU 5350820038331330747,iU 8613978429838502255,iU 14261670969345297925,iU 12254737762656960975,iU 10182419844843396460,iU 17961042017278059423,iU 17727181491632236913,iU 1]
def cYU:BF64:=iU 7572150027690956926
def bIZ:BF64:=iU 14847642483420755496
def azu:BF64:=iU 8250708895999700540
def eKt:List BF64:=[iU 3192246520781038585,iU 17864900152441799813,iU 14091994952967955538,iU 6987629168795609943,iU 12373743710590356244,iU 15221013431744596438,iU 4674724511101453951,iU 6308770283568019696,iU 1]
def aW9:BF64:=iU 9317277711172954353
def a5Q:BF64:=iU 1014553175250223455
def aJ0:List BF64:=[iU 14714214906279710186,iU 4724853406371499650,iU 4352456575774891901,iU 16806738586440887878,iU 13354448639265047883]
def bQs:List BF64:=[iU 8411255325102345257,iU 3388987981239511474,iU 12972780144255618525,iU 6619006039618417618]
def cxl:BF64:=iU 16160149930810731262
def eBs:BF64:=iU 10151654092731221564
def cev:BF64:=iU 2073763880975900195
def eBt:List BF64:=[iU 1601722681089154974,iU 1]
private lemma uJ:sq Cz=
 plus (plus ao3 (scale eKn Cz)) (shift 7 eKo):=by decide+kernel
private lemma uH:sq ao3=
 plus (plus dLI (scale eKp ao3)) (scale eKr Cz):=by decide+kernel
private lemma uL:Kl=
 plus (plus (plus anr (scale aNL Cz)) (scale aA8 ao3)) (shift 7 avn):=by decide+kernel
private lemma uN:sq Kl=
    plus (plus (plus (plus aFg (scale azu anr)) (scale cYU Cz))
      (scale bIZ ao3)) (shift 7 eKt):=by decide+kernel
private lemma us:avn=
 plus (plus (plus aJ0 (scale aW9 Cz)) (scale a5Q ao3)) (shift 7 [1]):=by decide+kernel
private lemma uF:sq avn=
    plus (plus (plus (plus bQs (scale cev anr)) (scale cxl Cz))
      (scale eBs ao3)) (shift 7 eBt):=by decide+kernel
variable {F:Type} [Field F] [CharP F 2]
def O6(a:F[X]):= ∃ z:F[X],a=z^128
private lemma O6.add{a b:F[X]}(u:O6 a)(v:O6 b):O6 (a+b):=by
 obtain⟨x,rfl⟩ := u;obtain⟨y,rfl⟩ := v
 exact⟨x+y,by rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2]⟩
private lemma O6.sub{a b:F[X]}(u:O6 a)(v:O6 b):O6 (a-b):=by
 rw[sub_eq_add_neg,CharTwo.neg_eq];exact u.add v
private lemma O6.mul{a b:F[X]}(u:O6 a)(v:O6 b):O6 (a*b):=by
 obtain⟨x,rfl⟩ := u;obtain⟨y,rfl⟩ := v
 exact⟨x*y,by rw[mul_pow]⟩
private lemma O6.pow(a:F[X]):O6 (a^128):=⟨a,rfl⟩
private lemma wN[IsAlgClosed F](z:F):O6 (C z):=by
 obtain⟨q,e⟩ := IsAlgClosed.exists_pow_nat_eq z (n:=128) oQ
 exact⟨C q,by rw[<- map_pow,e]⟩
private lemma wW[IsAlgClosed F]{a:F[X]}(d:a.natDegree=0):O6 a:=by
 rw[eq_C_of_natDegree_eq_zero d];exact wN _
lemma iPQ{ι:Type} [Fintype ι](w P:ι->F[X])
    (m: ∀ j,P j≠0)
    (d:Function.Injective (fun j=>(P j).natDegree % 128))
    (p:(∑ j,(w j)^128*P j)=0): ∀ j,w j=0:=by
  classical
  intro k;by_contra n
  have r:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
  let a:=fun i=>((w i)^128*P i).natDegree
  have l (i:ι)(h:w i≠0):a i % 128=(P i).natDegree % 128:=by
    unfold a;rw[natDegree_mul (pow_ne_zero _ h) (m i),natDegree_pow];omega
  obtain⟨i,hi,top⟩ := Finset.exists_max_image _ a r
  have o:=(Finset.mem_filter.mp hi).2
  have e:=congrArg (fun f:F[X]=>f.coeff (a i)) p
  rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
  ·exact(leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 128 o) (m i))) e
  · intro j _ c
    by_cases g:w j=0
    ·simp[g]
    apply coeff_eq_zero_of_natDegree_lt
    have q:=top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)
    apply lt_of_le_of_ne q
    intro b
    exact c (d (by dsimp only;rw[<- l j g, <- l i o,b]))
  ·simp
lemma fN9(a b c d e f g h i A B C D E G H J K:F[X])
    (r:A≠0/\B≠0/\C≠0/\D≠0/\E≠0/\G≠0/\H≠0/\J≠0/\K≠0)
    (p:Function.Injective (fun j:Fin 9=>
      ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
        H.natDegree,J.natDegree,K.natDegree] j % 128))
    (q:a^128*A+b^128*B+c^128*C+d^128*D+e^128*E +
      f^128*G+g^128*H+h^128*J+i^128*K=0):
    a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0:=by
  let P:Fin 9->F[X]:= ![A,B,C,D,E,G,H,J,K]
  let w:Fin 9->F[X]:= ![a,b,c,d,e,f,g,h,i]
  have l: ∀ j,P j≠0:=by simp[P,Fin.forall_fin_succ];exact r
  have k:Function.Injective (fun j=>(P j).natDegree % 128):=by
    have n:(fun j=>(P j).natDegree % 128)=
        (fun j:Fin 9=> ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,
          G.natDegree,H.natDegree,J.natDegree,K.natDegree] j % 128):=by
      funext j;fin_cases j<;>rfl
    rw[n];exact p
  have o:(∑ j,(w j)^128*P j)=0:=by
    simpa [Fin.sum_univ_succ,w,P,add_assoc] using q
  have m:=iPQ w P l k o
  exact⟨m 0,m 1,m 2,m 3,m 4,m 5,m 6,m 7,m 8⟩
private lemma wV{a b c d e f g h i:F[X]}
    (n:O6 a)(o:O6 b)(p:O6 c)(q:O6 d)(r:O6 e)
    (s:O6 f)(t:O6 g)(u:O6 h)(v:O6 i)
    (A B C D E G H J K:F[X])
    (m:A≠0/\B≠0/\C≠0/\D≠0/\E≠0/\G≠0/\H≠0/\J≠0/\K≠0)
    (k:Function.Injective (fun j:Fin 9=>
      ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
        H.natDegree,J.natDegree,K.natDegree] j % 128))
    (l:a*A+b*B+c*C+d*D+e*E+f*G+g*H+h*J+i*K=0):
    a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0:=by
  obtain⟨a,rfl⟩ := n;obtain⟨b,rfl⟩ := o;obtain⟨c,rfl⟩ := p
  obtain⟨d,rfl⟩ := q;obtain⟨e,rfl⟩ := r;obtain⟨f,rfl⟩ := s
  obtain⟨g,rfl⟩ := t;obtain⟨h,rfl⟩ := u;obtain⟨i,rfl⟩ := v
  obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    fN9 a b c d e f g h i A B C D E G H J K m k l
  simp
private lemma wM{p:F[X]}{n:ℕ}(a:p.natDegree=n)(h:0 < n):p≠0:=by
 intro z;rw[z,natDegree_zero] at a;omega
lemma bsQ[IsAlgClosed F](η:BF64 →+* F):
    let L:=linear η Cz
    let R:=linear η Kl
    ∃ T V W N a b j k m n c d g h u t:F[X],
    T.natDegree=32/\V.natDegree=16/\W.natDegree=8/\N.natDegree<=16 /\
    a≠0/\b≠0/\(d-a*h)≠0/\a.natDegree=0/\b.natDegree=0/\d.natDegree=0 /\
    g.natDegree=0/\h.natDegree=0/\O6 a/\O6 b /\
    O6 j/\O6 k/\O6 m/\O6 n /\
    O6 c/\O6 d/\O6 g/\O6 h /\
    O6 u/\O6 t /\
    L^2=T+j*L+k/\T^2=N+m*T+n*L+t /\
    R=V+a*L+b*T+c/\R^2=W+h*V+d*L+g*T+u /\
    T=linear η ao3/\V=linear η anr/\W=linear η aFg/\N=linear η dLI /\
    a=C (η aNL)/\b=C (η aA8)/\j=C (η eKn)/\k=(linear η eKo)^128 /\
    m=C (η eKp)/\n=C (η eKr)/\c=(linear η avn)^128/\d=C (η cYU) /\
    g=C (η bIZ)/\h=C (η azu)/\u=(linear η eKt)^128/\t=0:=by
  let σ:BF64 →+* F[X]:=C.comp η
  have e {c:BF64}(n:c≠0):σ c≠0:=C_ne_zero.mpr ((map_ne_zero η).mpr n)
  refine⟨linear η ao3,linear η anr,linear η aFg,linear η dLI,
    σ aNL,σ aA8,σ eKn,(linear η eKo)^128,σ eKp,σ eKr,
    (linear η avn)^128,σ cYU,σ bIZ,σ azu,(linear η eKt)^128,0,
    Kt η ao3 5 oQ (by decide+kernel),
    Kt η anr 4 oQ (by decide+kernel),
    Kt η aFg 3 oQ (by decide+kernel),
    ujC η dLI 4 oQ,
    e (by decide+kernel),e (by decide+kernel), ?_,
    natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,
    wN _,wN _,wN _,⟨_,rfl⟩,wN _,wN _,⟨_,rfl⟩,
    wN _,wN _,wN _,⟨_,rfl⟩,⟨0,by simp⟩,
    ?_, ?_, ?_, ?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  ·rw[<- map_mul, <- map_sub];exact e (by decide+kernel)
  · change (Fq.leval σ Cz Polynomial.X)^2=_
    rw[<- Fq.lsq,uJ,Fq.afO,Fq.afO,Fq.amJ,Fq.avk];rfl
  · change (Fq.leval σ ao3 Polynomial.X)^2=_
    rw[<- Fq.lsq,uH,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,add_zero];rfl
  · change Fq.leval σ Kl Polynomial.X=_
    rw[uL,Fq.afO,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,Fq.avk];rfl
  · change (Fq.leval σ Kl Polynomial.X)^2=_
    rw[<- Fq.lsq,uN,Fq.afO,Fq.afO,Fq.afO,Fq.afO,
      Fq.amJ,Fq.amJ,Fq.amJ,Fq.avk];rfl
private def wT(T V N E b:F[X]):=T*(V*E)+b*N*E^2
private lemma uA(q v w r:ℕ)
    (h:q < v+16)(g:v < q+32)(l:q < w+16)(k:w < q+64)
    (f:w≠q+32)(c:w≠v)(b:w < v+32)(d:v < w+32)
    (e:v≠q)(nu:w≠q)(a:r=w\/r=max v w):
    Function.Injective (fun j:Fin 9=>
      ![q,q+64,q+32,v,w,q+96,64+v,64+w,32+r] j % 128):=by
  exact w1 32 q v w r oQ oT oT oT oT
private lemma uB{E L T V W N a b D G:F[X]}{v w:ℕ}
    (x:E≠0)(u:L.natDegree=64)(dt:T.natDegree=32)
    (dv:V.natDegree+E.natDegree=v)(dw:W.natDegree=w)
    (dn:N.natDegree<=16)(S:V≠0)(wn:W≠0)
    (vp:2*E.natDegree < v+16)(vl:v < 2*E.natDegree+32)
    (wp:2*E.natDegree < w+16)(wl:w < 2*E.natDegree+64)
    (nw:w≠2*E.natDegree+32)(ne:w≠v)(lt:w < v+32)(nl:v < w+32)
    (nv:v≠2*E.natDegree)(nu:w≠2*E.natDegree)
    (p:a≠0)(bn:b≠0)
    (Q:a.natDegree=0)(db:b.natDegree=0)(dD:D.natDegree=0)(dG:G.natDegree=0)
    {d e f g j k m n o:F[X]}
    (z:O6 d)(A:O6 e)(B:O6 f)
    (C:O6 g)(H:O6 j)(I:O6 k)
    (J:O6 m)(K:O6 n)(M:O6 o)
    (eq:d*E^2+e*(L*E^2)+f*(T*E^2)+g*(V*E)+j*W +
      k*(a*L*T*E^2+wT T V N E b) +
      m*(a*L*(V*E)-b*wT T V N E b) +
      n*(a*L*W-G*wT T V N E b) +
      o*(a*(T*W+G*N*E^2)-D*wT T V N E b)=0):
    d=0/\e=0/\f=0/\g=0/\j=0/\k=0/\m=0/\n=0/\o=0:=by
  have q:=wM u oQ
  have O:=wM dt oQ
  have R:=pow_ne_zero 2 x
  let U:=wT T V N E b
  have P:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul q R,P,u];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+32:=by rw[natDegree_mul O R,P,dt];omega
  have i:(V*E).natDegree=v:=by rw[natDegree_mul S x,dv]
  have t (c:F[X])(hc:c.natDegree=0):(c*N*E^2).natDegree<=2*E.natDegree+16:=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
  have du:U.natDegree=32+v:=by
    have h:(T*(V*E)).natDegree=32+v:=by
      rw[natDegree_mul O (mul_ne_zero S x),dt,i]
    have:=t b db;unfold U wT
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h
  have un:=wM du oT
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+96:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+96:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero p q) O) R,
        natDegree_mul (mul_ne_zero p q) O,natDegree_mul p q,P,dt,Q,u];omega
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=64+v:=by
    have h:(a*L*(V*E)).natDegree=64+v:=by
      rw[natDegree_mul (mul_ne_zero p q) (mul_ne_zero S x),natDegree_mul p q,Q,u,i];try omega
    have l:(b*U).natDegree<=32+v:=natDegree_mul_le.trans oT
    exact(natDegree_sub_eq_left_of_natDegree_lt oT).trans h
  have d7:(a*L*W-G*U).natDegree=64+w:=by
    have h:(a*L*W).natDegree=64+w:=by
      rw[natDegree_mul (mul_ne_zero p q) wn,natDegree_mul p q,Q,u,dw];try omega
    have l:(G*U).natDegree<=32+v:=natDegree_mul_le.trans oT
    exact(natDegree_sub_eq_left_of_natDegree_lt oT).trans h
  have tw:(T*W).natDegree=32+w:=by rw[natDegree_mul O wn,dt,dw]
  have y:(a*(T*W+G*N*E^2)).natDegree=32+w:=by
    have nl:=t G dG
    have s:(T*W+G*N*E^2).natDegree=32+w:=
      (natDegree_add_eq_left_of_natDegree_lt oT).trans tw
    rw[natDegree_mul p (wM s oT),Q,s];omega
  obtain⟨r,dr,d8⟩ : ∃ r,(r=w\/r=max v w)/\(a*(T*W+G*N*E^2)-D*U).natDegree=32+r:=by
    by_cases Dz:D=0
    ·refine⟨w, .inl rfl, ?_⟩;simp[Dz,y]
    · have wa:(D*U).natDegree=32+v:=by rw[natDegree_mul Dz un,dD,du];omega
      refine⟨max v w, .inr rfl, ?_⟩
      by_cases h:v < w
      ·rw[natDegree_sub_eq_left_of_natDegree_lt oT,y];omega
      ·rw[natDegree_sub_eq_right_of_natDegree_lt oT,wa];omega
  apply wV z A B C H I J K M _ _ _ _ _ _ _ _ _
    ⟨R,wM d1 oT,wM d2 oT,mul_ne_zero S x,wn,
      wM d5 oT,wM d6 oT,wM d7 oT,wM d8 oT⟩
    (by rw[P,d1,d2,i,dw,d5,d6,d7,d8]
        exact uA _ v w r vp vl wp wl nw ne lt nl nv nu dr) eq
lemma dAb{E L T R V W N a b c d g h u j k m n t:F[X]}{v w:ℕ}
    (en:E≠0)(dl:L.natDegree=64)(dt:T.natDegree=32)
    (dv:V.natDegree+E.natDegree=v)(dw:W.natDegree=w)
    (dn:N.natDegree<=16)(vn:V≠0)(wn:W≠0)
    (vp:2*E.natDegree < v+16)(vl:v < 2*E.natDegree+32)
    (wp:2*E.natDegree < w+16)(wl:w < 2*E.natDegree+64)
    (nw:w≠2*E.natDegree+32)(ne:w≠v)(lt:w < v+32)(nl:v < w+32)
    (nv:v≠2*E.natDegree)(nu:w≠2*E.natDegree)
    (an:a≠0)(bn:b≠0)
    (da:a.natDegree=0)(db:b.natDegree=0)(dd:d.natDegree=0)(dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (H:O6 a)(O:O6 b)(U:O6 j)(i:O6 k)(pm:O6 m)
    (pn:O6 n)(pc:O6 c)(P:O6 d)(Q:O6 g)(S:O6 h)
    (pu:O6 u)(pt:O6 t)
    (ll:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (wd:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x z A y o p l e f:F[X])
    (M:x^128*E^2+z^128*R*E+A^128*R^2 +
      y^128*L*E^2+o^128*L*R*E+p^128*L*R^2 +
      l^128*L^2*E^2+e^128*L^2*R*E+f^128*L^2*R^2=0):
    x=0/\z=0/\A=0/\y=0/\o=0/\p=0/\l=0/\e=0/\f=0:=by
  let D:=d-a*h
  let G:=g-b*h
  have dD:D.natDegree=0:=by
    have:(a*h).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_mul_le.trans oT)
    exact Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans oT)
  have dG:G.natDegree=0:=by
    have:(b*h).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_mul_le.trans oT)
    exact Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans oT)
  have pD:O6 D:=P.sub (H.mul S)
  have pG:O6 G:=Q.sub (O.mul S)
  have r:=O6.pow (F:=F)
  let X0:=x^128+k*l^128
  let X1:=y^128+j*l^128
  let X2:=l^128
  let Y0:=z^128+k*e^128
  let Y1:=o^128+j*e^128
  let Y2:=e^128
  let Z0:=A^128+k*f^128
  let Z1:=p^128+j*f^128
  let Z2:=f^128
  have wa:O6 X0:=(r x).add (i.mul (r l))
  have wb:O6 X1:=(r y).add (U.mul (r l))
  have wc:O6 X2:=r l
  have K:O6 Y0:=(r z).add (i.mul (r e))
  have B:O6 Y1:=(r o).add (U.mul (r e))
  have I:O6 Y2:=r e
  have J:O6 Z0:=(r A).add (i.mul (r f))
  have s:O6 Z1:=(r p).add (U.mul (r f))
  have C:O6 Z2:=r f
  have q:=uB en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    (H.mul (((wa.add (pc.mul K)).add (pu.mul J)).add
      ((i.mul ((H.mul B).add (P.mul s))).add (pt.mul ((O.mul I).add (Q.mul C))))))
    (H.mul (((wb.add ((H.mul K).add (P.mul J))).add ((pc.mul B).add (pu.mul s))).add
      ((U.mul ((H.mul B).add (P.mul s))).add (pn.mul ((O.mul I).add (Q.mul C))))))
    (H.mul (((wc.add ((O.mul K).add (Q.mul J))).add ((H.mul B).add (P.mul s))).add
      (((pc.mul I).add (pu.mul C)).add (pm.mul ((O.mul I).add (Q.mul C))))))
    (H.mul (K.add (S.mul J))) (H.mul J)
    ((O.mul B).add (((H.mul I).add (Q.mul s)).add (P.mul C)))
    (B.add (S.mul s)) s C (by
      unfold wT D G X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2
      rw[ll] at M
      rw[wd,rv] at M
      linear_combination a*(M-(a*(o^128+j*e^128)+d*(p^128+j*f^128))*E^2*ll -
        (b*e^128+g*f^128)*E^2*tt))
  obtain⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩ := q
  simp only[an,mul_eq_zero,false_or] at r0 r1 r2 r3 r4
  simp only[r7,r8,mul_zero,zero_mul,add_zero,sub_zero,zero_add] at r5 r6
  simp only[r4,r6,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r3
  simp only[r3,r4,r6,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r5
  simp only[an,mul_eq_zero,false_or] at r5
  simp only[r3,r4,r5,r6,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r0 r1 r2
  dsimp only[X0,X1,X2,Y0,Y1,Y2,Z0,Z1,Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only[r2,r5,r8,mul_zero,add_zero] at r0 r1 r3 r6 r4 r7
  exact⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r4,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r6,eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r8⟩
lemma fUv{E L T R V W N a b c d g h u j k m n t:F[X]}{v w:ℕ}
    (M:E≠0)(I:L.natDegree=64)(dt:T.natDegree=32)
    (K:V.natDegree=E.natDegree+v)(A:W.natDegree=2*E.natDegree+w)
    (J:N.natDegree<=16)(vp:0 < v)(vl:v < 32)(wp:0 < w)(wl:w < 64)
    (nw:w≠32)(ne:w≠v)(lt:w < v+32)
    (B:a≠0)(C:b≠0)(Dn:d-a*h≠0)
    (D:a.natDegree=0)(db:b.natDegree=0)(G:d.natDegree=0)(dg:g.natDegree=0)
    (H:h.natDegree=0)
    (P:O6 a)(Q:O6 b)(pj:O6 j)(pk:O6 k)(pm:O6 m)
    (pn:O6 n)(S:O6 c)(U:O6 d)(i:O6 g)(ph:O6 h)
    (pu:O6 u)(pt:O6 t)
    (O:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (z:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (e o r f p s l q x:F[X])
    (y:e^128*E^2+o^128*R*E+r^128*R^2 +
      f^128*L*E^2+p^128*L*R*E+s^128*L*R^2 +
      l^128*L^2*E^2+q^128*L^2*R*E+x^128*L^2*R^2=0):
    e=0/\o=0/\r=0/\f=0/\p=0/\s=0/\l=0/\q=0/\x=0:=by
  refine dAb (v:=2*E.natDegree+v) M I dt oT A J
    (wM K oT) (wM A oT)
    oT oT oT oT oT
    oT oT oT oT oT
    B C D db G dg H P Q pj pk pm pn S U i ph pu pt O tt rv z
    e o r f p s l q x y
private lemma uk(q s c:ℕ)(l:32 < s)(g: ¬ 16∣s)
    (e:c=32+s\/(s < 64/\c=96)):
    Function.Injective (fun j:Fin 9=>
      ![q,q+64,q+32,q+s,q+2*s,q+64+s,q+64+2*s,q+c,q+32+2*s] j % 128):=by
  have k:s%16≠0:=fun h=>g (Nat.dvd_of_mod_eq_zero h)
  rcases e with f|⟨_,f⟩
  ·rw[f]
   let u:Fin 9->Fin 12:=![0,1,2,4,8,5,9,6,10]
   have a:∀i j,u i=u j->i=j:=by unfold u;decide
   have b:=wQ 32 q (q+s) (q+2*s) oQ oT oT oT
   have d:∀i:Fin 9,![q,q+64,q+32,q+s,q+2*s,q+64+s,q+64+2*s,q+(32+s),q+32+2*s] i=wP 32 q (q+s) (q+2*s) (u i):=by
    intro i;fin_cases i<;>simp[wP,u,add_assoc,add_left_comm,add_comm]
   intro i j h
   apply a i j
   apply b
   simpa only[d] using h
  ·rw[f]
   let u:Fin 9->Fin 12:=![0,1,2,4,8,5,9,3,10]
   have a:∀i j,u i=u j->i=j:=by unfold u;decide
   have b:=wQ 32 q (q+s) (q+2*s) oQ oT oT oT
   have d:∀i:Fin 9,![q,q+64,q+32,q+s,q+2*s,q+64+s,q+64+2*s,q+96,q+32+2*s] i=wP 32 q (q+s) (q+2*s) (u i):=by
    intro i;fin_cases i<;>simp[wP,u,add_assoc,add_left_comm,add_comm]
   intro i j h
   apply a i j
   apply b
   simpa only[d] using h
lemma eoB{E L T R V W a b c d g h u j k:F[X]}{s:ℕ}
    (en:E≠0)(O:L.natDegree=64)(dt:T.natDegree=32)
    (dv:V.natDegree=E.natDegree+s)(dw:W.natDegree=2*E.natDegree+2*s)
    (hs:32 < s)(wd: ¬ 16∣s)(h64:a≠0->s≠64)
    (da:a.natDegree=0)(db:b.natDegree=0)(dd:d.natDegree=0)
    (dg:g.natDegree=0)(dh:h.natDegree=0)
    (pa:O6 a)(pj:O6 j)(pk:O6 k)(pc:O6 c)(pu:O6 u)
    (ll:L^2=T+j*L+k)
    (rv:R=V+(a*L+b*T+c)*E)
    (wh:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (p t v r n w f e m:F[X])
    (J:p^128*E^2+t^128*R*E+v^128*R^2 +
      r^128*L*E^2+n^128*L*R*E+w^128*L*R^2 +
      f^128*L^2*E^2+e^128*L^2*R*E+m^128*L^2*R^2=0):
    p=0/\t=0/\v=0/\r=0/\n=0/\w=0/\f=0/\e=0/\m=0:=by
  have P:=wM O oQ
  have tn:=wM dt oQ
  have vn:=wM dv oT
  have wn:=wM dw oT
  have e2:=pow_ne_zero 2 en
  let K:=V*E+b*T*E^2
  let z:=W+h*(V*E)+d*L*E^2+g*T*E^2
  let M:=T*(V*E+a*L*E^2+b*T*E^2)
  have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul P e2,d0,O];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+32:=by rw[natDegree_mul tn e2,d0,dt];omega
  have G:(V*E).natDegree=2*E.natDegree+s:=by rw[natDegree_mul vn en,dv];omega
  have D:K.natDegree=2*E.natDegree+s:=by
    have l:(b*T*E^2).natDegree<=2*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
    unfold K;exact(natDegree_add_eq_left_of_natDegree_lt oT).trans G
  have wa:=wM D oT
  have x:z.natDegree=2*E.natDegree+2*s:=by
    have l1:(h*(V*E)).natDegree<=2*E.natDegree+s:=natDegree_mul_le.trans oT
    have l2:(d*L*E^2).natDegree<=2*E.natDegree+64:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
    have l3:(g*T*E^2).natDegree<=2*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
    have h1:(W+h*(V*E)).natDegree=2*E.natDegree+2*s:=
      (natDegree_add_eq_left_of_natDegree_lt oT).trans dw
    have h2:(W+h*(V*E)+d*L*E^2).natDegree=2*E.natDegree+2*s:=
      (natDegree_add_eq_left_of_natDegree_lt oT).trans h1
    unfold z;exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h2
  have I:=wM x oT
  have A:(L*K).natDegree=2*E.natDegree+64+s:=by
    rw[natDegree_mul P wa,O,D];omega
  have B:(L*z).natDegree=2*E.natDegree+64+2*s:=by
    rw[natDegree_mul P I,O,x];omega
  have C:(T*z).natDegree=2*E.natDegree+32+2*s:=by
    rw[natDegree_mul tn I,dt,x];omega
  obtain⟨d7,hd7,dtr⟩ : ∃ d7,(d7=32+s\/(s < 64/\d7=96))/\M.natDegree=2*E.natDegree+d7:=by
    have wi:(b*T*E^2).natDegree<=2*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
    by_cases az:a=0
    · refine⟨32+s, .inl rfl, ?_⟩
      have N:(V*E+a*L*E^2+b*T*E^2).natDegree=2*E.natDegree+s:=by
        simp only[az,zero_mul,add_zero]
        exact(natDegree_add_eq_left_of_natDegree_lt oT).trans G
      unfold M;rw[natDegree_mul tn (wM N oT),dt,N];omega
    · have hl:(a*L*E^2).natDegree=2*E.natDegree+64:=by
        rw[natDegree_mul (mul_ne_zero az P) e2,natDegree_mul az P,da,O,d0];omega
      have wc:=h64 az
      by_cases wb:s < 64
      · refine⟨96, .inr ⟨wb,rfl⟩, ?_⟩
        have N:(V*E+a*L*E^2).natDegree=2*E.natDegree+64:=
          (natDegree_add_eq_right_of_natDegree_lt oT).trans hl
        have s2:(V*E+a*L*E^2+b*T*E^2).natDegree=2*E.natDegree+64:=
          (natDegree_add_eq_left_of_natDegree_lt oT).trans N
        unfold M;rw[natDegree_mul tn (wM s2 oT),dt,s2];omega
      · refine⟨32+s, .inl rfl, ?_⟩
        have N:(V*E+a*L*E^2).natDegree=2*E.natDegree+s:=
          (natDegree_add_eq_left_of_natDegree_lt oT).trans G
        have s2:(V*E+a*L*E^2+b*T*E^2).natDegree=2*E.natDegree+s:=
          (natDegree_add_eq_left_of_natDegree_lt oT).trans N
        unfold M;rw[natDegree_mul tn (wM s2 oT),dt,s2];omega
  have o:=O6.pow (F:=F)
  let X0:=p^128+k*f^128;let X1:=r^128+j*f^128;let X2:=f^128
  let Y0:=t^128+k*e^128;let Y1:=n^128+j*e^128;let Y2:=e^128
  let Z0:=v^128+k*m^128;let Z1:=w^128+j*m^128;let Z2:=m^128
  have we:O6 X0:=(o p).add (pk.mul (o f))
  have wf:O6 X1:=(o r).add (pj.mul (o f))
  have wg:O6 X2:=o f
  have H:O6 Y0:=(o t).add (pk.mul (o e))
  have y:O6 Y1:=(o n).add (pj.mul (o e))
  have Q:O6 Y2:=o e
  have S:O6 Z0:=(o v).add (pk.mul (o m))
  have U:O6 Z1:=(o w).add (pj.mul (o m))
  have i:O6 Z2:=o m
  have q:=wV
    (((we.add (pc.mul H)).add ((pa.mul pk).mul y)).add (pu.mul S))
    (((wf.add (pa.mul H)).add (((pa.mul pj).add pc).mul y)).add (pu.mul U))
    (((wg.add (pa.mul y)).add (pc.mul Q)).add (pu.mul i))
    H S y U Q i
    (E^2) (L*E^2) (T*E^2) K z (L*K) (L*z) M (T*z)
    ⟨e2,wM d1 oT,wM d2 oT,wa,I,
      wM A oT,wM B oT,wM dtr oT,wM C oT⟩
    (by rw[d0,d1,d2,D,x,A,B,dtr,C];exact uk _ s d7 hs wd hd7)
    (by
      unfold K z M X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2
      rw[ll] at J;rw[wh,rv] at J
      linear_combination J-a*(n^128+j*e^128)*E^2*ll)
  obtain⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩ := q
  simp only[r3,r4,r5,r6,r7,r8,mul_zero,zero_mul,add_zero] at r0 r1 r2
  dsimp only[X0,X1,X2,Y0,Y1,Y2,Z0,Z1,Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only[r2,r7,r8,mul_zero,add_zero] at r0 r1 r3 r4 r5 r6
  exact⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r4,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r7,eq_zero_of_pow_eq_zero r8⟩
private lemma uj(q v w:ℕ)(g:0 < v)(f:v < 32)(k:v < w)(l:w < 64)
    (e:w≠32)(d:w < v+32):
    Function.Injective (fun j:Fin 9=>
      ![q,q+64,q+32,q+v,q+64+v,q+96,q+w,q+64+w,q+32+w] j % 128):=by
  let u:Fin 9->Fin 12:=![0,1,2,4,5,3,8,9,10]
  have a:∀i j,u i=u j->i=j:=by unfold u;decide
  have b:=wQ 32 q (q+v) (q+w) oQ oT oT oT
  have c:∀i:Fin 9,![q,q+64,q+32,q+v,q+64+v,q+96,q+w,q+64+w,q+32+w] i=wP 32 q (q+v) (q+w) (u i):=by
   intro i;fin_cases i<;>simp[wP,u,add_assoc,add_left_comm,add_comm]
  intro i j h
  apply a i j
  apply b
  simpa only[c] using h
lemma iui{E L T R V W N a c d g h u j k m n t:F[X]}{v w:ℕ}
    (en:E≠0)(dl:L.natDegree=64)(dt:T.natDegree=32)
    (dv:V.natDegree=E.natDegree+v)(dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree<=16)(vp:0 < v)(vl:v < 32)(vw:v < w)(wl:w < 64)
    (nw:w≠32)(lt:w < v+32)(U:a≠0)
    (da:a.natDegree=0)(dd:d.natDegree=0)(dg:g.natDegree=0)(dh:h.natDegree=0)
    (D:O6 a)(pj:O6 j)(pk:O6 k)(pm:O6 m)(pn:O6 n)
    (pc:O6 c)(pd:O6 d)(pg:O6 g)(ph:O6 h)(pu:O6 u)(pt:O6 t)
    (ll:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+c)*E)
    (wj:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (s y z x o p f e b:F[X])
    (wc:s^128*E^2+y^128*R*E+z^128*R^2 +
      x^128*L*E^2+o^128*L*R*E+p^128*L*R^2 +
      f^128*L^2*E^2+e^128*L^2*R*E+b^128*L^2*R^2=0):
    s=0/\y=0/\z=0/\x=0/\o=0/\p=0/\f=0/\e=0/\b=0:=by
  have i:=wM dl oQ
  have tn:=wM dt oQ
  have vn:=wM dv oT
  have wn:=wM dw oT
  have e2:=pow_ne_zero 2 en
  let Q1:=V*E
  let TR:=a*L*T*E^2+T*(V*E)
  let H:=W+h*(V*E)
  let I:=a*(L*H)-g*T*(V*E)
  let J:=a*(T*H+g*N*E^2)-d*T*(V*E)
  have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul i e2,d0,dl];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+32:=by rw[natDegree_mul tn e2,d0,dt];omega
  have C:Q1.natDegree=2*E.natDegree+v:=by unfold Q1;rw[natDegree_mul vn en,dv];omega
  have we:(V*E).natDegree=2*E.natDegree+v:=C
  have wb:=wM C oT
  have P:(L*Q1).natDegree=2*E.natDegree+64+v:=by rw[natDegree_mul i wb,dl,C];omega
  have wd:TR.natDegree=2*E.natDegree+96:=by
    have h1:(a*L*T*E^2).natDegree=2*E.natDegree+96:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero U i) tn) e2,
        natDegree_mul (mul_ne_zero U i) tn,natDegree_mul U i,da,dl,dt,d0];omega
    have h2:(T*(V*E)).natDegree=2*E.natDegree+32+v:=by
      rw[natDegree_mul tn wb,dt,C];omega
    unfold TR;exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h1
  have K:H.natDegree=2*E.natDegree+w:=by
    have l:(h*(V*E)).natDegree<=2*E.natDegree+v:=natDegree_mul_le.trans oT
    unfold H;exact(natDegree_add_eq_left_of_natDegree_lt oT).trans dw
  have O:=wM K oT
  have Q:I.natDegree=2*E.natDegree+64+w:=by
    have h1:(a*(L*H)).natDegree=2*E.natDegree+64+w:=by
      rw[natDegree_mul U (mul_ne_zero i O),natDegree_mul i O,da,dl,K];omega
    have h2:(g*T*(V*E)).natDegree<=2*E.natDegree+32+v:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[dg,dt,we];omega))
    unfold I;exact(natDegree_sub_eq_left_of_natDegree_lt oT).trans h1
  have S:J.natDegree=2*E.natDegree+32+w:=by
    have h1:(T*H).natDegree=2*E.natDegree+32+w:=by rw[natDegree_mul tn O,dt,K];omega
    have l1:(g*N*E^2).natDegree<=2*E.natDegree+16:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[dg,d0];omega))
    have s1:(T*H+g*N*E^2).natDegree=2*E.natDegree+32+w:=
      (natDegree_add_eq_left_of_natDegree_lt oT).trans h1
    have h2:(a*(T*H+g*N*E^2)).natDegree=2*E.natDegree+32+w:=by
      rw[natDegree_mul U (wM s1 oT),da,s1];omega
    have l2:(d*T*(V*E)).natDegree<=2*E.natDegree+32+v:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[dd,dt,we];omega))
    unfold J;exact(natDegree_sub_eq_left_of_natDegree_lt oT).trans h2
  have r:=O6.pow (F:=F)
  let X0:=s^128+k*f^128;let X1:=x^128+j*f^128;let X2:=f^128
  let Y0:=y^128+k*e^128;let Y1:=o^128+j*e^128;let Y2:=e^128
  let Z0:=z^128+k*b^128;let Z1:=p^128+j*b^128;let Z2:=b^128
  have wg:O6 X0:=(r s).add (pk.mul (r f))
  have wh:O6 X1:=(r x).add (pj.mul (r f))
  have wi:O6 X2:=r f
  have wa:O6 Y0:=(r y).add (pk.mul (r e))
  have G:O6 Y1:=(r o).add (pj.mul (r e))
  have wf:O6 Y2:=r e
  have M:O6 Z0:=(r z).add (pk.mul (r b))
  have A:O6 Z1:=(r p).add (pj.mul (r b))
  have B:O6 Z2:=r b
  have q:=wV
    (D.mul (((wg.add (pc.mul wa)).add (pu.mul M)).add
      ((pk.mul ((D.mul G).add (pd.mul A))).add (pt.mul (pg.mul B)))))
    (D.mul (((wh.add ((D.mul wa).add (pd.mul M))).add ((pc.mul G).add (pu.mul A))).add
      ((pj.mul ((D.mul G).add (pd.mul A))).add (pn.mul (pg.mul B)))))
    (D.mul (((wi.add (pg.mul M)).add ((D.mul G).add (pd.mul A))).add
      (((pc.mul wf).add (pu.mul B)).add (pm.mul (pg.mul B)))))
    (D.mul wa) (D.mul G) ((D.mul wf).add ((pg.mul A).add (pd.mul B)))
    (D.mul M) A B
    (E^2) (L*E^2) (T*E^2) Q1 (L*Q1) TR H I J
    ⟨e2,wM d1 oT,wM d2 oT,wb,wM P oT,
      wM wd oT,O,wM Q oT,wM S oT⟩
    (by rw[d0,d1,d2,C,P,wd,K,Q,S];exact uj _ v w vp vl vw wl nw lt)
    (by
      unfold Q1 TR H I J X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2
      rw[ll] at wc;rw[wj,rv] at wc
      linear_combination a*(wc-(a*(o^128+j*e^128)+d*(p^128+j*b^128))*E^2*ll -
        g*b^128*E^2*tt))
  obtain⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩ := q
  simp only[U,mul_eq_zero,false_or] at r0 r1 r2 r3 r4 r6
  simp only[r7,r8,mul_zero,zero_mul,add_zero] at r5
  simp only[U,mul_eq_zero,false_or] at r5
  simp only[r3,r4,r5,r6,r7,r8,mul_zero,zero_mul,add_zero] at r0 r1 r2
  dsimp only[X0,X1,X2,Y0,Y1,Y2,Z0,Z1,Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only[r2,r5,r8,mul_zero,add_zero] at r0 r1 r3 r4 r6 r7
  exact⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r8⟩
private lemma ui(q v w:ℕ)(g:16<=v)(f:v < 32)(k:v < w)(l:w < 64)
    (e:w≠32)(d:w < v+32):
    Function.Injective (fun j:Fin 9=>
      ![q,q+64,q+32,q+v,q+96,q+32+v,q+w,q+64+w,q+64+v] j % 128):=by
  let u:Fin 9->Fin 12:=![0,1,2,4,3,6,8,9,5]
  have a:∀i j,u i=u j->i=j:=by unfold u;decide
  have b:=wQ 32 q (q+v) (q+w) oQ oT oT oT
  have c:∀i:Fin 9,![q,q+64,q+32,q+v,q+96,q+32+v,q+w,q+64+w,q+64+v] i=wP 32 q (q+v) (q+w) (u i):=by
   intro i;fin_cases i<;>simp[wP,u,add_assoc,add_left_comm,add_comm]
  intro i j h
  apply a i j
  apply b
  simpa only[c] using h
lemma iuh{E L T R V W N b c d g h u j k m n t:F[X]}{v w:ℕ}
    (en:E≠0)(dl:L.natDegree=64)(dt:T.natDegree=32)
    (dv:V.natDegree=E.natDegree+v)(dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree<=16)(vp:16<=v)(vl:v < 32)(vw:v < w)(wl:w < 64)
    (nw:w≠32)(lt:w < v+32)(bn:b≠0)(we:d≠0)
    (db:b.natDegree=0)(dd:d.natDegree=0)(dg:g.natDegree=0)(dh:h.natDegree=0)
    (D:O6 b)(pj:O6 j)(pk:O6 k)(pm:O6 m)(pn:O6 n)
    (pc:O6 c)(pd:O6 d)(pg:O6 g)(ph:O6 h)(pu:O6 u)(pt:O6 t)
    (ll:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(b*T+c)*E)
    (wk:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (r x z s y o f e a:F[X])
    (wc:r^128*E^2+x^128*R*E+z^128*R^2 +
      s^128*L*E^2+y^128*L*R*E+o^128*L*R^2 +
      f^128*L^2*E^2+e^128*L^2*R*E+a^128*L^2*R^2=0):
    r=0/\x=0/\z=0/\s=0/\y=0/\o=0/\f=0/\e=0/\a=0:=by
  have O:=wM dl oQ
  have tn:=wM dt oQ
  have vn:=wM dv oT
  have wn:=wM dw oT
  have e2:=pow_ne_zero 2 en
  let Q1:=V*E
  let LR:=b*L*T*E^2+L*(V*E)
  let J:=T*(V*E)+b*N*E^2
  let H:=W+h*(V*E)
  let I:=b*(L*H)-g*L*(V*E)
  let K:=b*(T*H+g*N*E^2)-d*L*(V*E)
  have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul O e2,d0,dl];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+32:=by rw[natDegree_mul tn e2,d0,dt];omega
  have A:Q1.natDegree=2*E.natDegree+v:=by unfold Q1;rw[natDegree_mul vn en,dv];omega
  have wg:(V*E).natDegree=2*E.natDegree+v:=A
  have Q:=wM A oT
  have wd:LR.natDegree=2*E.natDegree+96:=by
    have h1:(b*L*T*E^2).natDegree=2*E.natDegree+96:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero bn O) tn) e2,
        natDegree_mul (mul_ne_zero bn O) tn,natDegree_mul bn O,db,dl,dt,d0];omega
    have h2:(L*(V*E)).natDegree=2*E.natDegree+64+v:=by
      rw[natDegree_mul O Q,dl,A];omega
    unfold LR;exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h1
  have i:J.natDegree=2*E.natDegree+32+v:=by
    have h1:(T*(V*E)).natDegree=2*E.natDegree+32+v:=by rw[natDegree_mul tn Q,dt,A];omega
    have l1:(b*N*E^2).natDegree<=2*E.natDegree+16:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[db,d0];omega))
    unfold J;exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h1
  have M:H.natDegree=2*E.natDegree+w:=by
    have l:(h*(V*E)).natDegree<=2*E.natDegree+v:=natDegree_mul_le.trans oT
    unfold H;exact(natDegree_add_eq_left_of_natDegree_lt oT).trans dw
  have S:=wM M oT
  have U:I.natDegree=2*E.natDegree+64+w:=by
    have h1:(b*(L*H)).natDegree=2*E.natDegree+64+w:=by
      rw[natDegree_mul bn (mul_ne_zero O S),natDegree_mul O S,db,dl,M];omega
    have h2:(g*L*(V*E)).natDegree<=2*E.natDegree+64+v:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[dg,dl,wg];omega))
    unfold I;exact(natDegree_sub_eq_left_of_natDegree_lt oT).trans h1
  have wa:K.natDegree=2*E.natDegree+64+v:=by
    have h1:(b*(T*H+g*N*E^2)).natDegree<=2*E.natDegree+32+w:=by
      have s1:(T*H).natDegree=2*E.natDegree+32+w:=by rw[natDegree_mul tn S,dt,M];omega
      have s2:(g*N*E^2).natDegree<=2*E.natDegree+16:=
        natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[dg,d0];omega))
      exact natDegree_mul_le.trans (by have:=natDegree_add_le (T*H) (g*N*E^2);omega)
    have h2:(d*L*(V*E)).natDegree=2*E.natDegree+64+v:=by
      rw[natDegree_mul (mul_ne_zero we O) Q,natDegree_mul we O,dd,dl,A];omega
    unfold K;exact(natDegree_sub_eq_right_of_natDegree_lt oT).trans h2
  have p:=O6.pow (F:=F)
  let X0:=r^128+k*f^128;let X1:=s^128+j*f^128;let X2:=f^128
  let Y0:=x^128+k*e^128;let Y1:=y^128+j*e^128;let Y2:=e^128
  let Z0:=z^128+k*a^128;let Z1:=o^128+j*a^128;let Z2:=a^128
  have wh:O6 X0:=(p r).add (pk.mul (p f))
  have wi:O6 X1:=(p s).add (pj.mul (p f))
  have wj:O6 X2:=p f
  have wb:O6 Y0:=(p x).add (pk.mul (p e))
  have wf:O6 Y1:=(p y).add (pj.mul (p e))
  have G:O6 Y2:=p e
  have P:O6 Z0:=(p z).add (pk.mul (p a))
  have B:O6 Z1:=(p o).add (pj.mul (p a))
  have C:O6 Z2:=p a
  have q:=wV
    (D.mul (((wh.add (pc.mul wb)).add (pu.mul P)).add
      ((pk.mul (pd.mul B)).add (pt.mul ((D.mul G).add (pg.mul C))))))
    (D.mul (((wi.add (pd.mul P)).add ((pc.mul wf).add (pu.mul B))).add
      ((pj.mul (pd.mul B)).add (pn.mul ((D.mul G).add (pg.mul C))))))
    (D.mul (((wj.add ((D.mul wb).add (pg.mul P))).add (pd.mul B)).add
      (((pc.mul G).add (pu.mul C)).add (pm.mul ((D.mul G).add (pg.mul C))))))
    (D.mul wb) ((D.mul wf).add ((pg.mul B).add (pd.mul C))) (D.mul G)
    (D.mul P) B C
    (E^2) (L*E^2) (T*E^2) Q1 LR J H I K
    ⟨e2,wM d1 oT,wM d2 oT,Q,wM wd oT,
      wM i oT,S,wM U oT,wM wa oT⟩
    (by rw[d0,d1,d2,A,wd,i,M,U,wa];exact ui _ v w vp vl vw wl nw lt)
    (by
      unfold Q1 LR J H I K X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2
      rw[ll] at wc;rw[wk,rv] at wc
      linear_combination b*(wc-d*(o^128+j*a^128)*E^2*ll -
        (b*e^128+g*a^128)*E^2*tt))
  obtain⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩ := q
  simp only[bn,mul_eq_zero,false_or] at r0 r1 r2 r3 r5 r6
  simp only[r7,r8,mul_zero,zero_mul,add_zero] at r4
  simp only[bn,mul_eq_zero,false_or] at r4
  simp only[r3,r4,r5,r6,r7,r8,mul_zero,zero_mul,add_zero] at r0 r1 r2
  dsimp only[X0,X1,X2,Y0,Y1,Y2,Z0,Z1,Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only[r2,r5,r8,mul_zero,add_zero] at r0 r1 r3 r4 r6 r7
  exact⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r8⟩
lemma bGz[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(E:e≠0)
    (S:p.natDegree < e.natDegree+32)
    (I:p.natDegree≠e.natDegree+4)(J:p.natDegree≠e.natDegree+8)
    (D:p.natDegree≠e.natDegree+16)
    (f s A l y B o z C:F[X])
    (G:let L:=linear η Cz;let r:=e*linear η Kl+p
      f^128*e^2+s^128*r*e+A^128*r^2 +
      l^128*L*e^2+y^128*L*r*e+B^128*L*r^2 +
      o^128*L^2*e^2+z^128*L^2*r*e+C^128*L^2*r^2=0):
    f=0/\s=0/\A=0/\l=0/\y=0/\B=0/\o=0/\z=0/\C=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,_⟩:=Hq
  let L:=linear η Cz;let R:=e*linear η Kl+p
  have K:L.natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e
  let v:=max 16 (p.natDegree-e.natDegree)
  let w:=max 8 (2*p.natDegree-2*e.natDegree)
  have M:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul E (wM dv0 oQ)
    unfold V v
    by_cases a:p.natDegree < e.natDegree+16
    ·rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
    ·rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
  have O:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 E) (wM dw0 oQ)
    rw[natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have P:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree < e.natDegree+4
      ·rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
      ·rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
    unfold W;unfold w at *
    rw[natDegree_sub_eq_left_of_natDegree_lt oT];omega
  have Q:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have H:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact fUv E K dt M O dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt Q H f s A l y B o z C G
private def wZ{K:Type} [Field K](h a b c d:K):=
 ((a^2+h^2*b)^2+h^6*c)^2+h^14*d
private lemma uw:
  wZ azu (Gg aFg 0) (Gg aFg 1) (Gg aFg 2) (Gg aFg 3)≠0:=by
 decide+kernel
private lemma uD(h b a c:F):
  wZ h (h*b) (b^2+h*a) (a^2+h*c) (c^2)=0:=by
 unfold wZ
 have d:(h*b)^2+h^2*(b^2+h*a)=h^3*a:=by
  rw[mul_pow,mul_add, <- add_assoc,CharTwo.add_self_eq_zero];ring
 have e:(h^3*a)^2+h^6*(a^2+h*c)=h^7*c:=by
  rw[mul_pow, <- pow_mul,show 3*2=6 by decide,mul_add, <- add_assoc,CharTwo.add_self_eq_zero];ring
 rw[d,e,mul_pow, <- pow_mul,show 7*2=14 by decide,CharTwo.add_self_eq_zero]
private lemma uy(η:BF64 →+* F)(A:F[X])(d:A.natDegree<=4):
  0 < (linear η aFg+A^2-C (η azu)*A).natDegree:=by
 by_contra! e
 have a (n:ℕ):η (Gg aFg n)=(A^2).coeff (2^n)+η azu*A.coeff (2^n):=by
  have b:=coeff_eq_zero_of_natDegree_lt (e.trans_lt (show 0 < 2^n by positivity))
  rw[coeff_sub,coeff_add,uek,coeff_C_mul] at b
  have t:=eq_sub_of_add_eq (sub_eq_zero.mp b)
  rw[t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have c:=(map_ne_zero η).mpr uw
 simp only[wZ,map_add,map_mul,map_pow,a,bWC] at c
 apply c
 norm_num[coeff_eq_zero_of_natDegree_lt (d.trans_lt (show 4 < 8 by decide))]
 exact uD _ _ _ _
private lemma w6(η:BF64 →+* F){e p:F[X]}(c:0 < e.natDegree)
    (f:p.natDegree<=e.natDegree+4):
    2*e.natDegree < (e^2*linear η aFg+p^2-C (η azu)*p*e).natDegree:=by
  obtain⟨A,B,bl,ef⟩ := brf e p c
  have b:e≠0:=by intro z;rw[z,natDegree_zero] at c;omega
  have d:=cNt A B e p _ b f bl.le ef
  have o:=uy η A d
  have g:linear η aFg+A^2-C (η azu)*A≠0:=by
    intro z;rw[z,natDegree_zero] at o;omega
  have h:=natDegree_mul (pow_ne_zero 2 b) g
  rw[natDegree_pow] at h
  have t:(B^2-C (η azu)*B*e).natDegree<=2*e.natDegree:=by
    apply(natDegree_sub_le _ _).trans
    rw[natDegree_pow]
    exact max_le oT
      (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans oT))
  have a:e^2*linear η aFg+p^2-C (η azu)*p*e=
      e^2*(linear η aFg+A^2-C (η azu)*A)+(B^2-C (η azu)*B*e):=by
    rw[<- ef,add_pow_char _ _ 2];ring
  rw[a,natDegree_add_eq_left_of_natDegree_lt oT];omega
lemma cRZ[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(E:e≠0)
    (i:16384 < max (128*e.natDegree+64) (128*p.natDegree))
    (B:p.natDegree=e.natDegree+4)
    (f q x l s y o v A:F[X])
    (C:let L:=linear η Cz;let r:=e*linear η Kl+p
      f^128*e^2+q^128*r*e+x^128*r^2 +
      l^128*L*e^2+s^128*L*r*e+y^128*L*r^2 +
      o^128*L^2*e^2+v^128*L^2*r*e+A^128*L^2*r^2=0):
    f=0/\q=0/\x=0/\l=0/\s=0/\y=0/\o=0/\v=0/\A=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq
  let L:=linear η Cz;let R:=e*linear η Kl+p
  have J:L.natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e
  have P:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have K:V.natDegree=e.natDegree+16:=by
    have k:=natDegree_mul E P;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
  have O:0 < e.natDegree:=by omega
  have U:2*e.natDegree < W.natDegree:=by
    unfold W;rw[w₀,h₀];exact w6 η O B.le
  have S:W.natDegree<=2*e.natDegree+8:=by
    have G:(e^2*W₀).natDegree<=2*e.natDegree+8:=
      natDegree_mul_le.trans (by rw[natDegree_pow];omega)
    have H:(p^2).natDegree<=2*e.natDegree+8:=by rw[natDegree_pow];omega
    have I:(h*p*e).natDegree<=2*e.natDegree+8:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
    unfold W
    exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le G H)) I)
  let w:=W.natDegree-2*e.natDegree
  have M:W.natDegree=2*e.natDegree+w:=by unfold w;omega
  have Q:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have D:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact fUv E J dt K M dn oQ oQ
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt Q D f q x l s y o v A C
lemma bYX[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(D:e≠0)
    {s:ℕ}(J:p.natDegree=e.natDegree+s)(O:32 < s)(C: ¬ 16∣s)
    (f v z l w A o y B:F[X])
    (G:let L:=linear η Cz;let r:=e*linear η Kl+p
      f^128*e^2+v^128*r*e+z^128*r^2 +
      l^128*L*e^2+w^128*L*r*e+A^128*L*r^2 +
      o^128*L^2*e^2+y^128*L^2*r*e+B^128*L^2*r^2=0):
    f=0/\v=0/\z=0/\l=0/\w=0/\A=0/\o=0/\y=0/\B=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,_⟩:=Hq
  let L:=linear η Cz;let R:=e*linear η Kl+p
  have I:L.natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e
  have K:V.natDegree=e.natDegree+s:=by
    have j:=natDegree_mul D (wM dv0 oQ)
    unfold V;rw[natDegree_add_eq_right_of_natDegree_lt oT,J]
  have M:W.natDegree=2*e.natDegree+2*s:=by
    have j:=natDegree_mul (pow_ne_zero 2 D) (wM dw0 oQ)
    rw[natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have P:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+2*s:=by
      rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
    unfold W;rw[natDegree_sub_eq_left_of_natDegree_lt oT];exact x
  have Q:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have H:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact eoB D I dt K M O C (fun _ E=>C ⟨4,E⟩) da db dd dg dh
    pa pj pk pc pu ll Q H f v z l w A o y B G
lemma iug[IsAlgClosed F](η:BF64 →+* F){e p p1:F[X]}(α:F)(M:e≠0)
    (hp:p=C α*linear η Cz*e+p1)
    {B:ℕ}(K:p1.natDegree=e.natDegree+B)(P:32 < B)(wd:B < 64)(Q: ¬ 16∣B)
    (f s y l v z o w A:F[X])
    (i:let L:=linear η Cz;let r:=e*linear η Kl+p
      f^128*e^2+s^128*r*e+y^128*r^2 +
      l^128*L*e^2+v^128*L*r*e+z^128*L*r^2 +
      o^128*L^2*e^2+w^128*L^2*r*e+A^128*L^2*r^2=0):
    f=0/\s=0/\y=0/\l=0/\v=0/\z=0/\o=0/\w=0/\A=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,_,_,_,_,_,_,ej,_⟩:=Hq
  let L:=linear η Cz;let R:=e*linear η Kl+p
  have dl:L.natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  let E:=a+C α;let G:=d+(C α)^2*j;let O:=g+(C α)^2;let u':=u+(C α)^2*k
  let V:=e*V₀+p1;let W:=e^2*W₀+p1^2-h*p1*e
  have H:E.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[da,natDegree_C];omega))
  have wb:((C α)^2).natDegree=0:=by rw[<- map_pow,natDegree_C]
  have dj:j.natDegree=0:=by rw[ej];exact natDegree_C _
  have I:G.natDegree=0:=by
    have:((C α)^2*j).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_mul_le.trans oT)
    exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans oT)
  have J:O.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans oT)
  have S:O6 E:=pa.add (wN α)
  have D:O6 ((C α)^2):=by rw[pow_two];exact(wN α).mul (wN α)
  have U:O6 u':=pu.add (D.mul pk)
  have dv:V.natDegree=e.natDegree+B:=by
    have j0:=natDegree_mul M (wM dv0 oQ)
    unfold V;rw[natDegree_add_eq_right_of_natDegree_lt oT,K]
  have dw:W.natDegree=2*e.natDegree+2*B:=by
    have j0:=natDegree_mul (pow_ne_zero 2 M) (wM dw0 oQ)
    rw[natDegree_pow] at j0
    have d0:=natDegree_pow p1 2
    have we:=(natDegree_mul_le (p:=h*p1) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p1^2).natDegree=2*e.natDegree+2*B:=by
      rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
    unfold W;rw[natDegree_sub_eq_left_of_natDegree_lt oT];exact x
  have rv:R=V+(E*L+b*T+c)*e:=by
    unfold R V L E;rw[hp,rr];ring
  have wa:R^2=W+h*(V*e)+(G*L+O*T+u')*e^2:=by
    unfold R W V L G O u'
    rw[hp,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,ss,ll]
    ring
  exact eoB M dl dt dv dw P Q (fun _ wc=>by omega) H db I J dh
    S pj pk pc U ll rv wa f s y l v z o w A i
lemma fEs[IsAlgClosed F]{e l L:F[X]}(α:F)
    (s: ∀ h a d j b f k c g:F[X],
      h^128*e^2+a^128*l*e+d^128*l^2 +
      j^128*L*e^2+b^128*L*l*e+f^128*L*l^2 +
      k^128*L^2*e^2+c^128*L^2*l*e+g^128*L^2*l^2=0 ->
      h=0/\a=0/\d=0/\j=0/\b=0/\f=0/\k=0/\c=0/\g=0):
    let r:=l+C α*Polynomial.X^128*e
    ∀ h a d j b f k c g:F[X],
      h^128*e^2+a^128*r*e+d^128*r^2 +
      j^128*L*e^2+b^128*L*r*e+f^128*L*r^2 +
      k^128*L^2*e^2+c^128*L^2*r*e+g^128*L^2*r^2=0 ->
      h=0/\a=0/\d=0/\j=0/\b=0/\f=0/\k=0/\c=0/\g=0:=by
  obtain⟨β,hβ⟩ := IsAlgClosed.exists_pow_nat_eq α (n:=128) oQ
  let t:F[X]:=C β*Polynomial.X
  have z:t^128=C α*Polynomial.X^128:=by
    unfold t;rw[mul_pow, <- map_pow,hβ]
  intro r h a d j b f k c g o
  have m (u v w:F[X]):(u+v*t+w*t^2)^128=u^128+v^128*t^128+w^128*(t^128)^2:=by
    have q:(t^2)^128=(t^128)^2:=by rw[<- pow_mul,mul_comm,pow_mul]
    rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
      show (2:ℕ)^7=128 by decide,mul_pow v t,mul_pow w (t^2),q]
  have p:(h+a*t+d*t^2)^128*e^2+a^128*l*e+d^128*l^2 +
      (j+b*t+f*t^2)^128*L*e^2+b^128*L*l*e+f^128*L*l^2 +
      (k+c*t+g*t^2)^128*L^2*e^2+c^128*L^2*l*e+g^128*L^2*l^2=0:=by
    rw[m,m,m,z]
    have y:r=l+C α*Polynomial.X^128*e:=rfl
    have x:r^2=l^2+(C α*Polynomial.X^128)^2*e^2:=by
      rw[y,add_pow_char _ _ 2,mul_pow]
    rw[y,x] at o;linear_combination o
  obtain⟨h0,rfl,rfl,h1,rfl,rfl,h2,rfl,rfl⟩ := s _ _ _ _ _ _ _ _ _ p
  simp only[zero_mul,add_zero] at h0 h1 h2
  exact⟨h0,rfl,rfl,h1,rfl,rfl,h2,rfl,rfl⟩
private lemma uc:aNL*a5Q+aA8*aW9≠0:=by decide+kernel
private lemma uo:Gg anr 4*aW9+aNL*Gg aJ0 4≠0:=by decide+kernel
private lemma up:Gg anr 4*a5Q+aA8*Gg aJ0 4≠0:=by decide+kernel
private lemma ud:cYU*aW9^2+aNL^2*cxl≠0:=by decide+kernel
lemma fPg[IsAlgClosed F](η:BF64 →+* F){e p Q:F[X]}(α:F)(en:e≠0)
    (hp:p=C α*linear η avn*e+Q)
    {q:ℕ}(dq:Q.natDegree=e.natDegree+q)
    (wb:(32 < q/\q < 64 /\ ¬ 16∣q)\/(8 < q/\q < 32 /\ ¬ 4∣q))
    (x A E y B G z D H:F[X])
    (wf:let L:=linear η Cz;let r:=e*linear η Kl+p
      x^128*e^2+A^128*r*e+E^128*r^2 +
      y^128*L*e^2+B^128*L*r*e+G^128*L*r^2 +
      z^128*L^2*e^2+D^128*L^2*r*e+H^128*L^2*r^2=0):
    x=0/\A=0/\E=0/\y=0/\B=0/\G=0/\z=0/\D=0/\H=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η Cz;let R:=e*linear η Kl+p
  have dl:L.natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have wo:linear η avn=linear η aJ0+C (η aW9)*L+C (η a5Q)*T+Polynomial.X^128:=by
    let σ:BF64 →+* F[X]:=C.comp η
    change Fq.leval σ avn Polynomial.X=_
    rw[us,Fq.afO,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,Fq.avk]
    simp[L,eT,linear,Fq.leval,σ]
  have ws:(linear η avn)^2=linear η bQs+C (η cev)*V₀ +
      C (η cxl)*L+C (η eBs)*T+(linear η eBt)^128:=by
    let σ:BF64 →+* F[X]:=C.comp η
    change (Fq.leval σ avn Polynomial.X)^2=_
    rw[<- Fq.lsq,uF,Fq.afO,Fq.afO,Fq.afO,Fq.afO,
      Fq.amJ,Fq.amJ,Fq.amJ,Fq.avk]
    simp[L,eT,eV,linear,σ]
  let a':=a+C α*C (η aW9)
  let b':=b+C α*C (η a5Q)
  let c':=c+C α*Polynomial.X^128
  let d':=d+(C α)^2*C (η cxl)
  let g':=g+(C α)^2*C (η eBs)
  let u':=u+(C α)^2*(linear η eBt)^128
  let f:=V₀+C α*linear η aJ0
  let V:=e*f+Q
  let W:=e^2*(W₀+(C α)^2*linear η bQs+(C α)^2*C (η cev)*V₀ -
    h*C α*linear η aJ0)+Q^2-h*Q*e
  have wh:a'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[da, <- map_mul,natDegree_C];omega))
  have wi:b'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[db, <- map_mul,natDegree_C];omega))
  have P:d'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[dd, <- map_pow, <- map_mul,natDegree_C];omega))
  have S:g'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[dg, <- map_pow, <- map_mul,natDegree_C];omega))
  have wk:O6 a':=pa.add ((wN α).mul (wN _))
  have wr:O6 b':=pb.add ((wN α).mul (wN _))
  have wd:O6 c':=pc.add ((wN α).mul ⟨Polynomial.X,rfl⟩)
  have wa:O6 ((C α)^2):=by rw[pow_two];exact(wN α).mul (wN α)
  have wl:O6 d':=pd.add (wa.mul (wN _))
  have wm:O6 g':=pg.add (wa.mul (wN _))
  have we:O6 u':=pu.add (wa.mul ⟨_,rfl⟩)
  have wu:(linear η aJ0).natDegree<=16:=ujC η aJ0 4 oQ
  have K:f.natDegree<=16:=(natDegree_add_le _ _).trans (max_le dv0.le ((natDegree_C_mul_le _ _).trans wu))
  have wC:(linear η bQs).natDegree<=8:=ujC η bQs 3 oQ
  have wI:(W₀+(C α)^2*linear η bQs+(C α)^2*C (η cev)*V₀ -
      h*C α*linear η aJ0).natDegree<=16:=by
    have h1:((C α)^2*linear η bQs).natDegree<=8:=by rw[<- map_pow];exact(natDegree_C_mul_le _ _).trans wC
    have h2:((C α)^2*C (η cev)*V₀).natDegree<=16:=by
      rw[<- map_pow, <- map_mul];exact(natDegree_C_mul_le _ _).trans dv0.le
    have h3:(h*C α*linear η aJ0).natDegree<=16:=by
      rw[eh, <- map_mul];exact(natDegree_C_mul_le _ _).trans wu
    exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le oT oT)) h2)) h3)
  have rv:R=V+(a'*L+b'*T+c')*e:=by
    unfold R V f a' b' c' L;rw[hp,rr,wo];ring
  have wg:R^2=W+h*(V*e)+(d'*L+g'*T+u')*e^2:=by
    unfold R W V f d' g' u' L
    rw[hp,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,ss,ws];ring
  have dw:W.natDegree=2*e.natDegree+2*q:=by
    have h1:(e^2*(W₀+(C α)^2*linear η bQs+(C α)^2*C (η cev)*V₀ -
        h*C α*linear η aJ0)).natDegree<=2*e.natDegree+16:=
      natDegree_mul_le.trans (by rw[natDegree_pow];omega)
    have h2:(Q^2).natDegree=2*e.natDegree+2*q:=by rw[natDegree_pow,dq];omega
    have h3:(h*Q*e).natDegree<=2*e.natDegree+q:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
    have wL:8 < q:=by rcases wb with ⟨h,_,_⟩ | ⟨h,_,_⟩<;>omega
    have s1:(e^2*(W₀+(C α)^2*linear η bQs+(C α)^2*C (η cev)*V₀ -
        h*C α*linear η aJ0)+Q^2).natDegree=2*e.natDegree+2*q:=
      (natDegree_add_eq_right_of_natDegree_lt oT).trans h2
    unfold W;exact(natDegree_sub_eq_left_of_natDegree_lt oT).trans s1
  rcases wb with ⟨hs,hl,wc⟩ | ⟨hs,hl,n4⟩
  · have dv:V.natDegree=e.natDegree+q:=by
      have l:(e*f).natDegree<=e.natDegree+16:=natDegree_mul_le.trans oT
      unfold V;rw[natDegree_add_eq_right_of_natDegree_lt oT,dq]
    exact eoB en dl dt dv dw hs wc (fun _ wJ=>by omega) wh wi P S dh
      wk pj pk wd we ll rv wg x A E y B G z D H wf
  ·
    have wc: ¬ 16∣q:=fun⟨k,hk⟩ => n4 ⟨4*k,by omega⟩
    have I:f.coeff 16=η (Gg anr 4)+α*η (Gg aJ0 4):=by
      unfold f;rw[eV,coeff_add,coeff_C_mul,show (16:ℕ)=2^4 by decide,uek,uek]
    have wp:a'≠0\/b'≠0:=by
      by_contra U;push_neg at U
      rcases U with ⟨J,O⟩
      have wj:η aNL+α*η aW9=0:=by
        have:=congrArg (fun p:F[X]=>p.coeff 0) J
        simp[a',ea] at this;exact this
      have wq:η aA8+α*η a5Q=0:=by
        have:=congrArg (fun p:F[X]=>p.coeff 0) O
        simp[b',eb] at this;exact this
      apply(map_ne_zero η).mpr uc
      rw[map_add,map_mul,map_mul, <- CharTwo.sub_eq_add]
      linear_combination η a5Q*wj-η aW9*wq
    by_cases J:a'=0
    · have wB:b'≠0:=by rcases wp with h | h;exact(h J).elim;exact h
      have wj:η aNL+α*η aW9=0:=by
        have:=congrArg (fun p:F[X]=>p.coeff 0) J
        simp[a',ea] at this;exact this
      have wv:d'≠0:=by
        intro wE
        have wD:η cYU+α^2*η cxl=0:=by
          have:=congrArg (fun p:F[X]=>p.coeff 0) wE
          simp[d',ed, <- map_pow] at this;exact this
        apply(map_ne_zero η).mpr ud
        rw[map_add,map_mul,map_mul,map_pow,map_pow, <- CharTwo.sub_eq_add]
        have wA:(η aNL+α*η aW9)^2=0:=by rw[wj];ring
        rw[add_pow_char _ _ 2,mul_pow] at wA
        linear_combination (η aW9)^2*wD-η cxl*wA
      have M:f.coeff 16≠0:=by
        rw[I];intro hz
        apply(map_ne_zero η).mpr uo
        rw[map_add,map_mul,map_mul, <- CharTwo.sub_eq_add]
        linear_combination η aW9*hz-η (Gg aJ0 4)*wj
      have o:f.natDegree=16:=le_antisymm K (le_natDegree_of_ne_zero M)
      let v:=max 16 q
      have dv:V.natDegree=e.natDegree+v:=by
        have h1:(e*f).natDegree=e.natDegree+16:=by
          rw[natDegree_mul en (wM o oQ),o]
        unfold V v
        by_cases wy:q < 16
        ·rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
        · have wz:q≠16:=fun h=>wc ⟨1,h⟩
          rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
      have wt:R=V+(b'*T+c')*e:=by rw[rv,J,zero_mul,zero_add]
      exact iuh en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
        (by unfold v;omega) oT oT (by unfold v;omega) wB wv
        wi P S dh wr pj pk pm pn wd wl wm ph we pt ll tt wt wg
        x A E y B G z D H wf
    · by_cases O:b'=0
      · have wq:η aA8+α*η a5Q=0:=by
          have:=congrArg (fun p:F[X]=>p.coeff 0) O
          simp[b',eb] at this;exact this
        have M:f.coeff 16≠0:=by
          rw[I];intro hz
          apply(map_ne_zero η).mpr up
          rw[map_add,map_mul,map_mul, <- CharTwo.sub_eq_add]
          linear_combination η a5Q*hz-η (Gg aJ0 4)*wq
        have o:f.natDegree=16:=le_antisymm K (le_natDegree_of_ne_zero M)
        let v:=max 16 q
        have dv:V.natDegree=e.natDegree+v:=by
          have h1:(e*f).natDegree=e.natDegree+16:=by
            rw[natDegree_mul en (wM o oQ),o]
          unfold V v
          by_cases wy:q < 16
          ·rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
          · have wz:q≠16:=fun h=>wc ⟨1,h⟩
            rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
        have wt:R=V+(a'*L+c')*e:=by rw[rv,O,zero_mul,add_zero]
        exact iui en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
          (by unfold v;omega) oT oT (by unfold v;omega) J
          wh P S dh wk pj pk pm pn wd wl wm ph we pt ll tt wt wg
          x A E y B G z D H wf
      ·
        by_cases M:f.coeff 16=0
        ·
          have wH:f.natDegree<=8:=by
            apply natDegree_le_iff_coeff_eq_zero.mpr;intro k hk
            by_cases ww:k=16
            ·rw[ww];exact M
            · by_cases wx:16 < k
              ·exact coeff_eq_zero_of_natDegree_lt (K.trans_lt wx)
              ·
                unfold f;rw[eV,coeff_add,coeff_C_mul]
                have s: ∀ i:ℕ,2^i≠k:=by
                  intro i hi
                  have wK:i<=4:=by
                    by_contra h4;push_neg at h4
                    have:=Nat.pow_le_pow_right (by decide:1<=2) h4;omega
                  interval_cases i<;>omega
                have wF:(linear η anr).coeff k=0:=by
                  by_contra h;obtain⟨i,hi⟩ := ueW η anr k oT h;exact s i hi.symm
                have wG:(linear η aJ0).coeff k=0:=by
                  by_contra h;obtain⟨i,hi⟩ := ueW η aJ0 k oT h;exact s i hi.symm
                rw[wF,wG,mul_zero,add_zero]
          have dv:V.natDegree=e.natDegree+q:=by
            have l:(e*f).natDegree<=e.natDegree+8:=natDegree_mul_le.trans oT
            unfold V;rw[natDegree_add_eq_right_of_natDegree_lt oT,dq]
          have vn:=wM dv oT
          have wn:=wM dw oT
          exact dAb en dl dt (v:=2*e.natDegree+q) (w:=2*e.natDegree+2*q)
            oT dw dn vn wn oT oT oT oT
            oT oT oT oT oT oT
            J O wh wi P S dh wk wr pj pk pm pn wd wl wm ph we pt
            ll tt rv wg x A E y B G z D H wf
        · have o:f.natDegree=16:=le_antisymm K (le_natDegree_of_ne_zero M)
          let v:=max 16 q
          have dv:V.natDegree=e.natDegree+v:=by
            have h1:(e*f).natDegree=e.natDegree+16:=by
              rw[natDegree_mul en (wM o oQ),o]
            unfold V v
            by_cases wy:q < 16
            ·rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
            · have wz:q≠16:=fun h=>wc ⟨1,h⟩
              rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
          have vn:=wM dv (by unfold v;omega)
          have wn:=wM dw oT
          exact dAb en dl dt (v:=2*e.natDegree+v) (w:=2*e.natDegree+2*q)
            (by unfold v;omega) dw dn vn wn (by unfold v;omega) (by unfold v;omega)
            oT oT oT (by unfold v;omega) (by unfold v;omega)
            (by unfold v;omega) (by unfold v;omega) oT
            J O wh wi P S dh wk wr pj pk pm pn wd wl wm ph we pt
            ll tt rv wg x A E y B G z D H wf
private def w7(p q r s u v w z:F[X]):Prop:=
 ∀ ⦃a b c d e f g h:F[X]⦄,
  O6 a->O6 b->O6 c->O6 d->O6 e->O6 f->O6 g->O6 h ->
  a*p+b*q+c*r+d*s+e*u+f*v+g*w+h*z=0 ->
  a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0
private lemma uf{p q r s u v w z:F[X]}{k t:ℕ}
    (U:p≠0)(J:p.natDegree=k)(C:q.natDegree=k+64)
    (D:r.natDegree=k+32)(ds:s.natDegree=k+t)
    (du:u.natDegree=k+96)(E:v.natDegree=k+64+t)
    (G:w.natDegree=k+32+t)(H:z.natDegree=k+96+t)
    (tp:0 < t)(W:t < 32):w7 p q r s u v w z:=by
  intro a b c d e f g h M N O P Q R S T L
  obtain⟨a,rfl⟩ := M;obtain⟨b,rfl⟩ := N;obtain⟨c,rfl⟩ := O;obtain⟨d,rfl⟩ := P
  obtain⟨e,rfl⟩ := Q;obtain⟨f,rfl⟩ := R;obtain⟨g,rfl⟩ := S;obtain⟨h,rfl⟩ := T
  let m:=if t=1 then 2 else 1
  have V:m≠t/\0 < m/\m < 32:=by unfold m;split<;>omega
  have o {A:F[X]}{n:ℕ}(bd:A.natDegree=n)(pos:0 < n):A≠0:=by
    intro x;rw[x,natDegree_zero] at bd;omega
  have B:Function.Injective (fun j:Fin 9=>
      ![p.natDegree,q.natDegree,r.natDegree,s.natDegree,u.natDegree,v.natDegree,
        w.natDegree,z.natDegree,((Polynomial.X:F[X])^(k+m)).natDegree] j % 128):=by
    rw[J,C,D,ds,du,E,G,H,natDegree_X_pow]
    let l:Fin 9->Fin 12:=![0,1,2,4,3,5,6,7,8]
    have y:∀i j,l i=l j->i=j:=by unfold l;decide
    have I:=wQ 32 k (k+t) (k+m) oQ oT oT oT
    have K:∀i:Fin 9,![k,k+64,k+32,k+t,k+96,k+64+t,k+32+t,k+96+t,k+m] i=wP 32 k (k+t) (k+m) (l i):=by
     intro i;fin_cases i<;>simp[wP,l,add_assoc,add_left_comm,add_comm]
    intro i j h
    apply y i j
    apply I
    simpa only[K] using h
  obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ :=
    fN9 a b c d e f g h 0 p q r s u v w z _
      ⟨U,o C oT,o D oT,o ds oT,
        o du oT,o E oT,o G oT,o H oT,
        pow_ne_zero _ X_ne_zero⟩ B (by simp[L])
  simp
private lemma uh{A M E L T a D j:F[X]}{v:ℕ}(g:E≠0)
    (e:L.natDegree=64)(dt:T.natDegree=32)
    (k:A.natDegree=E.natDegree+32)(l:M.natDegree=2*E.natDegree+v)
    (R:a.natDegree=0)(Q:D.natDegree=0)(S:j.natDegree=0)
    (K:0 < v)(J:v < 32):
    w7 (E^3) (L*E^3) (A*E^2) (M*E)
      (L*A*E^2+a*T*E^3) (L*M*E+D*T*E^3) (A*M-a*D*T*E^3)
      (L*(A*M)+a*T*M*E+D*T*A*E^2+a*D*L*T*E^3-a*D*j*T*E^3):=by
  have o {B:F[X]}{n:ℕ}(bd:B.natDegree=n)(pos:0 < n):B≠0:=by
    intro x;rw[x,natDegree_zero] at bd;omega
  have c:=o e oQ;have d:=o k oT;have f:=o l oT
  have p:=pow_ne_zero 2 g;have q:=pow_ne_zero 3 g
  have r:=natDegree_pow E 2;have s:=natDegree_pow E 3
  have t:=natDegree_mul d f;have h:=mul_ne_zero d f
  have u:(E^3).natDegree=3*E.natDegree:=s
  have w:(L*E^3).natDegree=3*E.natDegree+64:=by rw[natDegree_mul c q,e,s];omega
  have y:(A*E^2).natDegree=3*E.natDegree+32:=by rw[natDegree_mul d p,k,r];omega
  have z:(M*E).natDegree=3*E.natDegree+v:=by rw[natDegree_mul f g,l];omega
  have C:(L*A*E^2+a*T*E^3).natDegree=3*E.natDegree+96:=by
    have b:(L*A*E^2).natDegree=3*E.natDegree+96:=by
      rw[natDegree_mul (mul_ne_zero c d) p,natDegree_mul c d,e,k,r];omega
    have m:(a*T*E^3).natDegree<=3*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans b
  have G:(L*M*E+D*T*E^3).natDegree=3*E.natDegree+64+v:=by
    have b:(L*M*E).natDegree=3*E.natDegree+64+v:=by
      rw[natDegree_mul (mul_ne_zero c f) g,natDegree_mul c f,e,l];omega
    have m:(D*T*E^3).natDegree<=3*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans b
  have H:(A*M-a*D*T*E^3).natDegree=3*E.natDegree+32+v:=by
    have b:(A*M).natDegree=3*E.natDegree+32+v:=by omega
    have m:(a*D*T*E^3).natDegree<=3*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans oT)
    exact(natDegree_sub_eq_left_of_natDegree_lt oT).trans b
  have I:(L*(A*M)+a*T*M*E+D*T*A*E^2+a*D*L*T*E^3 -
      a*D*j*T*E^3).natDegree=3*E.natDegree+96+v:=by
    have U:(L*(A*M)).natDegree=3*E.natDegree+96+v:=by rw[natDegree_mul c h,e,t];omega
    have b:(a*T*M*E).natDegree<=3*E.natDegree+32+v:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans oT)
    have m:(D*T*A*E^2).natDegree<=3*E.natDegree+64:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans oT)
    have V:(a*D*L*T*E^3).natDegree<=3*E.natDegree+96:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)) le_rfl).trans oT)
    have W:(a*D*j*T*E^3).natDegree<=3*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)) le_rfl).trans oT)
    have N:=natDegree_add_eq_left_of_natDegree_lt (show (a*T*M*E).natDegree < (L*(A*M)).natDegree by omega)
    have O:=natDegree_add_eq_left_of_natDegree_lt (show (D*T*A*E^2).natDegree < (L*(A*M)+a*T*M*E).natDegree by omega)
    have P:=natDegree_add_eq_left_of_natDegree_lt (show (a*D*L*T*E^3).natDegree < (L*(A*M)+a*T*M*E+D*T*A*E^2).natDegree by omega)
    rw[natDegree_sub_eq_left_of_natDegree_lt oT];omega
  exact uf q u w y z C G H I K J
private def w3(E L P Q:F[X]):Prop:=
 ∀ ⦃x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃:F[X]⦄,
  O6 x₀->O6 x₁->O6 x₂->O6 x₃ ->
  O6 y₀->O6 y₁->O6 y₂->O6 y₃ ->
  (x₀+y₀*L)*E^3+(x₁+y₁*L)*P*E^2+(x₂+y₂*L)*Q*E+(x₃+y₃*L)*P*Q=0 ->
  x₀=0/\x₁=0/\x₂=0/\x₃=0/\y₀=0/\y₁=0/\y₂=0/\y₃=0
private lemma uz{A M E L T a D j k:F[X]}{v:ℕ}(S:E≠0)
    (R:L.natDegree=64)(dt:T.natDegree=32)
    (K:A.natDegree=E.natDegree+32)(O:M.natDegree=2*E.natDegree+v)
    (P:a.natDegree=0)(N:D.natDegree=0)(Q:j.natDegree=0)
    (i:0 < v)(W:v < 32)(n:O6 a)(m:O6 D)(t:O6 j)(u:O6 k)
    (V:L^2=T+j*L+k):w3 E L (A+a*L*E) (M+D*L*E^2):=by
  intro G H I q J r s h o d e c p f g b U
  have l:=uh S R dt K O P N Q i W
  have B:=n.mul b;have C:=m.mul b;have x:=n.mul m
  have z:=(((n.mul f).add (m.mul g)).add (x.mul c)).add ((x.mul t).mul b)
  have w:=(((n.mul d).add (m.mul e)).add p).add ((x.mul u).mul b)
  have y:=l (o.add (z.mul u)) (w.add (z.mul t))
    (d.add (C.mul u)) (e.add (B.mul u))
    ((f.add (m.mul c)).add (C.mul t))
    ((g.add (n.mul c)).add (B.mul t))
    c b (by
      linear_combination U-((a*r+D*s+a*D*q+a*D*j*h)*E^3 +
        h*(a*M*E+D*A*E^2+a*D*L*E^3))*V)
  obtain⟨z0,z1,z2,z3,z4,z5,rfl,rfl⟩ := y
  simp only[mul_zero,zero_mul,add_zero] at z2 z3 z4 z5
  simp only[z2,z3,z4,z5,mul_zero,zero_mul,add_zero,zero_add] at z0 z1
  exact⟨z0,z2,z3,rfl,z1,z4,z5,rfl⟩
private lemma uE{E L P Q R b c g u:F[X]}
    (V:w3 E L P Q)(S:b≠0)(z:O6 b)(G:O6 c)
    (K:O6 g)(pu:O6 u)
    (T:P=R-c*E)(U:Q=b*R^2-g*R*E+(g*c-b*u)*E^2):
    ∀ h j m n k l o p:F[X],
      h^128*E^3+j^128*R*E^2+m^128*R^2*E+n^128*R^3 +
        k^128*L*E^3+l^128*L*R*E^2+o^128*L*R^2*E+p^128*L*R^3=0 ->
      h=0/\j=0/\m=0/\n=0/\k=0/\l=0/\o=0/\p=0:=by
  intro h j m n k l o p i
  let A:=h^128;let B:=j^128;let e:=m^128;let a:=n^128
  let C:=k^128;let D:=l^128;let f:=o^128;let d:=p^128
  have N:(A+C*L)*E^3+(B+D*L)*R*E^2 +
      (e+f*L)*R^2*E+(a+d*L)*R^3=0:=by
    unfold A B e a C D f d;linear_combination i
  clear i
  have v (x:F[X]):O6 (x^128):=⟨_,rfl⟩
  have J:=(K.mul G).sub (z.mul pu)
  have W:=K.add (G.mul z)
  have ms:=J.add (G.mul K)
  have O:=z.mul z
  have r:O6 (b*a):=z.mul (v _)
  have q:O6 (b*e+(g+c*b)*a):=(z.mul (v _)).add (W.mul (v _))
  have w:=((O.mul (v j)).add (K.mul q)).sub (ms.mul r)
  have H:=(((O.mul (v h)).add (G.mul w)).sub (J.mul q)).add ((G.mul J).mul r)
  have t:O6 (b*d):=z.mul (v _)
  have s:O6 (b*f+(g+c*b)*d):=(z.mul (v _)).add (W.mul (v _))
  have y:=((O.mul (v l)).add (K.mul s)).sub (ms.mul t)
  have I:=(((O.mul (v k)).add (G.mul y)).sub (J.mul s)).add ((G.mul J).mul t)
  have M:=V H w q r I y s t (by
    rw[T,U]
    change (h^128+k^128*L)*E^3+(j^128+l^128*L)*R*E^2 +
      (e+f*L)*R^2*E+(a+d*L)*R^3=0 at N
    linear_combination b*b*N)
  obtain⟨A0,A1,A2,A3,B0,B1,B2,B3⟩ := M
  simp only[e,a,f,d,S,mul_eq_zero,or_false,false_or,pow_eq_zero_iff (by decide:128≠0)] at A3 B3
  simp only[e,a,f,d,A3,B3,zero_pow (by decide:128≠0),mul_zero,add_zero,S,
    mul_eq_zero,false_or,pow_eq_zero_iff (by decide:128≠0)] at A2 B2
  simp only[e,a,f,d,A2,A3,B2,B3,zero_pow (by decide:128≠0),mul_zero,add_zero,sub_zero,S,
    mul_eq_zero,false_or,pow_eq_zero_iff (by decide:128≠0)] at A1 B1
  simp only[e,a,f,d,A1,A2,A3,B1,B2,B3,zero_pow (by decide:128≠0),mul_zero,add_zero,sub_zero,S,
    mul_eq_zero,false_or,pow_eq_zero_iff (by decide:128≠0)] at A0 B0
  exact⟨A0,A1,A2,A3,B0,B1,B2,B3⟩
private lemma w4{E L T R V W a b c d g h u j k:F[X]}{v:ℕ}
  (l:E≠0)(K:L.natDegree=64)(dt:T.natDegree=32)
  (N:V.natDegree=E.natDegree+v)(dw:W.natDegree<=2*E.natDegree)
  (vp:0 < v)(vl:v < 32)(f:b≠0)(o:b*h-g≠0)
  (r:a.natDegree=0)(db:b.natDegree=0)(H:d.natDegree=0)(dg:g.natDegree=0)
  (I:h.natDegree=0)(J:j.natDegree=0)
  (s:O6 a)(w:O6 b)(U:O6 j)(i:O6 k)
  (Q:O6 c)(S:O6 d)(x:O6 g)(ph:O6 h)(pu:O6 u)
  (O:L^2=T+j*L+k)
  (y:R=V+(a*L+b*T+c)*E)
  (n:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2):
  ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃:F[X],
   a₀^128*E^3+a₁^128*R*E^2+a₂^128*R^2*E+a₃^128*R^3 +
    b₀^128*L*E^3+b₁^128*L*R*E^2+b₂^128*L*R^2*E+b₃^128*L*R^3=0 ->
   a₀=0/\a₁=0/\a₂=0/\a₃=0/\b₀=0/\b₁=0/\b₂=0/\b₃=0:=by
 let A:=V+b*T*E;let M:=(b*h-g)*V*E+b*W;let D:=b*d-g*a
 have m {p q:F[X]}(dp:p.natDegree=0)(dq:q.natDegree=0):(p*q).natDegree=0:=
  Nat.eq_zero_of_le_zero (natDegree_mul_le.trans oT)
 have sub {p q:F[X]}(dp:p.natDegree=0)(dq:q.natDegree=0):(p-q).natDegree=0:=
  Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans oT)
 have P:D.natDegree=0:=sub (m db H) (m dg r)
 have z:=wM dt oQ;have B:=wM N oT
 have C:A.natDegree=E.natDegree+32:=by
  have t:=natDegree_mul (mul_ne_zero f z) l
  rw[natDegree_mul f z] at t;unfold A
  rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
 have G:M.natDegree=2*E.natDegree+v:=by
  have t:=natDegree_mul (mul_ne_zero o B) l
  rw[natDegree_mul o B,sub (m db I) dg] at t
  have u0:=natDegree_mul_le (p:=b) (q:=W);unfold M
  rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
 have e:=uz l K dt C G r P J vp vl s
  ((w.mul S).sub (x.mul s)) U i O
 apply uE e f w Q x pu
 ·unfold A;rw[y];ring
 ·unfold M D;rw[n,y];ring
private def wU(n:ℕ):BF64:=
 aA8^2*Gg aFg n+aA8*(bIZ+aA8*azu)*Gg anr n
private def wY{K:Type} [Field K](h a b c d e:K):=
 (((a^2+h^2*b)^2+h^6*c)^2+h^14*d)^2+h^30*e
private lemma uv:wY bIZ (wU 0) (wU 1) (wU 2) (wU 3) (wU 4)≠0:=by decide+kernel
private lemma uC(h c a b d:F):
  wY h (h*c) (c^2+h*a) (a^2+h*b) (b^2+h*d) (d^2)=0:=by
 unfold wY
 have e:(h*c)^2+h^2*(c^2+h*a)=h^3*a:=by
  rw[mul_pow,mul_add, <- add_assoc,CharTwo.add_self_eq_zero];ring
 have f:(h^3*a)^2+h^6*(a^2+h*b)=h^7*b:=by
  rw[mul_pow, <- pow_mul,show 3*2=6 by decide,mul_add, <- add_assoc,CharTwo.add_self_eq_zero];ring
 have g:(h^7*b)^2+h^14*(b^2+h*d)=h^15*d:=by
  rw[mul_pow, <- pow_mul,show 7*2=14 by decide,mul_add, <- add_assoc,CharTwo.add_self_eq_zero];ring
 rw[e,f,g,mul_pow, <- pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]
private lemma ux(η:BF64 →+* F)(A:F[X])(e:A.natDegree<=8)
  {H:F[X]}(g:C (η aA8)*H=C (η bIZ)):
  0 < (linear η aFg-(H-C (η azu))*linear η anr+A^2-H*A).natDegree:=by
 by_contra! h
 let a:=C (η aA8)*A
 have f:a.natDegree<=8:=(natDegree_C_mul_le _ _).trans e
 have k:=natDegree_mul_le (p:=(C (η aA8))^2)
  (q:=linear η aFg-(H-C (η azu))*linear η anr+A^2-H*A)
 rw[natDegree_pow,natDegree_C] at k
 have v:(C (η aA8))^2*(linear η aFg-(H-C (η azu))*linear η anr+A^2-H*A)=
   C (η (aA8^2))*linear η aFg+C (η (aA8*(bIZ+aA8*azu)))*linear η anr +
   a^2+C (η bIZ)*a:=by
  simp only[a,sub_eq_add_neg,CharTwo.neg_eq,map_pow,map_mul,map_add]
  rw[<- g];ring
 rw[v] at k
 have b (n:ℕ):η (wU n)=(a^2).coeff (2^n)+η bIZ*a.coeff (2^n):=by
  have c:=coeff_eq_zero_of_natDegree_lt (n:=2^n) (k.trans_lt (by have:=(show 0 < (2:ℕ)^n by positivity);omega))
  rw[coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,uek,uek] at c
  rw[wU,map_add,map_mul,map_mul]
  rw[add_assoc] at c
  exact(eq_neg_of_add_eq_zero_left c).trans (CharTwo.neg_eq _)
 have d:=(map_ne_zero η).mpr uv
 simp only[wY,map_add,map_mul,map_pow,b,bWC] at d
 apply d
 norm_num[coeff_eq_zero_of_natDegree_lt (f.trans_lt (show 8 < 16 by decide))]
 exact uC _ _ _ _ _
private lemma w5(η:BF64 →+* F){e p:F[X]}(f:0 < e.natDegree)
    (k:p.natDegree<=e.natDegree+8){H:F[X]}(c:C (η aA8)*H=C (η bIZ)):
    2*e.natDegree < (e^2*linear η aFg+p^2-C (η azu)*p*e -
      (H-C (η azu))*(e*linear η anr+p)*e).natDegree:=by
  obtain⟨A,B,bl,ef⟩ := brf e p f
  have b:e≠0:=by intro z;rw[z,natDegree_zero] at f;omega
  have j:=cNt A B e p _ b k bl.le ef
  have o:=ux η A j c
  have l:linear η aFg-(H-C (η azu))*linear η anr+A^2-H*A≠0:=by
    intro z;rw[z,natDegree_zero] at o;omega
  have h:=natDegree_mul (pow_ne_zero 2 b) l
  rw[natDegree_pow] at h
  have g:η aA8≠0:=(map_ne_zero η).mpr (by decide+kernel)
  have d:=congrArg natDegree c
  rw[natDegree_C_mul g,natDegree_C] at d
  have t:(B^2-H*B*e).natDegree<=2*e.natDegree:=by
    apply(natDegree_sub_le _ _).trans
    rw[natDegree_pow]
    exact max_le oT
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT))
  have a:e^2*linear η aFg+p^2-C (η azu)*p*e -
      (H-C (η azu))*(e*linear η anr+p)*e=
      e^2*(linear η aFg-(H-C (η azu))*linear η anr+A^2-H*A) +
      (B^2-H*B*e):=by
    rw[<- ef,add_pow_char _ _ 2];ring
  rw[a,natDegree_add_eq_left_of_natDegree_lt oT];omega
private lemma uQ:Gg aFg 0+azu*Gg anr 0≠0:=by decide+kernel
private lemma w2(η:BF64 →+* F){e p B J:F[X]}
  (n:0 < e.natDegree)(g:IsCoprime p e)
  (b:B.natDegree=0)(j:J.natDegree=0)
  (V W:F[X])(v:V=e*linear η anr+p)
  (w:W=e^2*linear η aFg+p^2-C (η azu)*p*e-B*(V*e)-J*e^2):
  e.natDegree<=W.natDegree:=by
 by_contra! a
 obtain⟨U,R,rl,eq⟩ := brf e p n
 have l:e≠0:=by intro z;rw[z,natDegree_zero] at n;omega
 have t:R≠0:=by
  intro z
  have D:e∣p:=⟨U,by rw[<- eq,z,zero_add]⟩
  have k:=g.isUnit_of_dvd' D (dvd_refl e)
  have:=natDegree_eq_zero_of_isUnit k;omega
 let H:=C (η azu)+B
 let P:=linear η aFg+U^2-C (η azu)*U-B*(linear η anr+U)-J
 have r:W=e^2*P+(R^2-H*R*e):=by
  rw[w,v, <- eq,add_pow_char _ _ 2];unfold H P;ring
 have u:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
 have G:(R^2-H*R*e).natDegree < 2*e.natDegree:=by
  have E:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  rw[natDegree_pow];omega
 have s:P=0:=by
  by_contra y
  have d:=natDegree_mul (pow_ne_zero 2 l) y
  rw[natDegree_pow] at d
  rw[r,natDegree_add_eq_left_of_natDegree_lt oT] at a;omega
 have A:H=0:=by
  by_contra o
  have d:=natDegree_mul (mul_ne_zero o t) l
  rw[natDegree_mul o t,u] at d
  have:=natDegree_pow R 2
  rw[r,s,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt oT] at a;omega
 have x:B=C (η azu):=by rw[eq_neg_of_add_eq_zero_right A,CharTwo.neg_eq]
 have q:linear η aFg+C (η azu)*linear η anr+J+U^2=0:=by
  have h:P=0:=s
  unfold P at h;rw[x] at h
  have m:(2:F[X])=0:=CharTwo.two_eq_zero
  linear_combination h+C (η azu)*U*m+(C (η azu)*linear η anr+J)*m
 have c:=congrArg (fun f:F[X]=>f.coeff 1) q
 rw[coeff_zero,coeff_add,coeff_add,coeff_add,coeff_C_mul,bWC,
  coeff_eq_zero_of_natDegree_lt (by omega:J.natDegree < 1),
  show (1:ℕ)=2^0 by decide,uek,uek] at c
 simp only[show ¬ (2∣(2:ℕ)^0) by decide, ↓reduceIte,add_zero] at c
 exact(map_ne_zero η).mpr uQ (by rw[map_add,map_mul];exact c)
private lemma wX(A B:F[X])(c:0 < B.natDegree):
    ∃ K:F[X],K.natDegree=0/\(A-K*B).natDegree<=A.natDegree /\
      (A-K*B).natDegree≠B.natDegree/\((A-K*B)=A\/(A-K*B).natDegree < B.natDegree):=by
  by_cases a:A.natDegree=B.natDegree
  · let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B≠0:=by intro e;rw[e,natDegree_zero] at c;omega
    have r:(A-K*B).coeff B.natDegree=0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul, <- a,coeff_natDegree,a,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A-K*B).natDegree<=A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans a.ge))
    have n:(A-K*B).natDegree≠B.natDegree:=by
      intro h;rw[<- h,coeff_natDegree,leadingCoeff_eq_zero] at r;rw[r,natDegree_zero] at h;omega
    exact⟨K,natDegree_C _,l,n, .inr oT⟩
  ·exact⟨0,by simp,by simp,by simpa using a,Or.inl (by simp)⟩
private lemma w8(A B D:F[X])(b:0 < B.natDegree)(c:0 < D.natDegree)
    (h:D.natDegree≠B.natDegree):
    ∃ K J:F[X],K.natDegree=0/\J.natDegree=0/\(A-K*B-J*D).natDegree<=A.natDegree /\
      (A-K*B-J*D).natDegree≠B.natDegree/\(A-K*B-J*D).natDegree≠D.natDegree:=by
  by_cases d:D.natDegree < B.natDegree
  · obtain⟨K,k,kl,kn,_⟩ := wX A B b
    obtain⟨J,j,jl,jn,t⟩ := wX (A-K*B) D c
    refine⟨K,J,k,j,jl.trans kl, ?_,jn⟩
    rcases t with t | t;rw[t];exact kn;omega
  · obtain⟨J,j,jl,jn,_⟩ := wX A D c
    obtain⟨K,k,kl,kn,t⟩ := wX (A-J*D) B b
    have a:A-K*B-J*D=A-J*D-K*B:=by ring
    refine⟨K,J,k,j, ?_, ?_, ?_⟩
    ·rw[a];exact kl.trans jl
    ·rw[a];exact kn
    ·rw[a];rcases t with t | t;rw[t];exact jn;omega
lemma iPS[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(w:e≠0)(y:IsCoprime p e)
    (lo:16384 < max (128*e.natDegree+64) (128*p.natDegree))
    (G:p.natDegree=e.natDegree+8):
    (∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X],
      let L:=linear η Cz;let r:=e*linear η Kl+p
      a₀^128*e^2+b₀^128*r*e+c₀^128*r^2 +
      a₁^128*L*e^2+b₁^128*L*r*e+c₁^128*L*r^2 +
      a₂^128*L^2*e^2+b₂^128*L^2*r*e+c₂^128*L^2*r^2=0 ->
      a₀=0/\b₀=0/\c₀=0/\a₁=0/\b₁=0/\c₁=0/\a₂=0/\b₂=0/\c₂=0) \/
    (∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃:F[X],
      let L:=linear η Cz;let r:=e*linear η Kl+p
      a₀^128*e^3+a₁^128*r*e^2+a₂^128*r^2*e+a₃^128*r^3 +
        b₀^128*L*e^3+b₁^128*L*r*e^2+b₂^128*L*r^2*e+b₃^128*L*r^3=0 ->
      a₀=0/\a₁=0/\a₂=0/\a₃=0/\b₀=0/\b₁=0/\b₂=0/\b₃=0):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η Cz;let R:=e*linear η Kl+p
  have I:L.natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have M:0 < e.natDegree:=by omega
  have dj:j.natDegree=0:=by rw[ej];exact natDegree_C _
  let V:=e*V₀+p
  have A:V.natDegree=e.natDegree+16:=by
    have z:=natDegree_mul w (wM dv0 oQ)
    unfold V;rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
  have S:=wM A oT
  let f:=e^2*W₀+p^2-h*p*e
  have wd:f.natDegree<=2*e.natDegree+16:=by
    have a1:(e^2*W₀).natDegree<=2*e.natDegree+16:=natDegree_mul_le.trans (by rw[natDegree_pow];omega)
    have a2:(p^2).natDegree<=2*e.natDegree+16:=by rw[natDegree_pow];omega
    have a3:(h*p*e).natDegree<=2*e.natDegree+16:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
    unfold f;exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le a1 a2)) a3)
  have wc:(V*e).natDegree=2*e.natDegree+16:=by rw[natDegree_mul S w,A];omega
  have wb:(e^2).natDegree=2*e.natDegree:=natDegree_pow e 2
  obtain⟨B,J,dB,dJ,wle,wnv,wne⟩ := w8 f (V*e) (e^2) oT oT oT
  let W:=f-B*(V*e)-J*e^2
  have U:W.natDegree<=f.natDegree:=wle
  have wa:W.natDegree≠(V*e).natDegree:=wnv
  have i:W.natDegree≠(e^2).natDegree:=wne
  have O:V=e*linear η anr+p:=by unfold V;rw[eV]
  have P:W=e^2*linear η aFg+p^2-C (η azu)*p*e-B*(V*e)-J*e^2:=by
    unfold W f;rw[eW,eh]
  have H:=w2 η M y dB dJ V W O P
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at H;omega
  have Q:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw[rr];ring
  have v:R^2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W f V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  have q:O6 (h+B):=ph.add (wW dB)
  have s:O6 (u+J):=pu.add (wW dJ)
  have o:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases x:2*e.natDegree < W.natDegree+16
  · left
    exact dAb w I dt (V:=V) (W:=W) rfl rfl dn S wn oT oT x
      oT oT oT oT oT oT oT
      an bn da db dd dg o pa pb pj pk pm pn pc pd pg q s pt ll tt Q v
  · right
    have D:b*(h+B)-g≠0:=by
      intro z
      have K:=sub_eq_zero.mp z
      rw[eb,eg] at K
      have l:=w5 η M G.le K
      have E:e^2*linear η aFg+p^2-C (η azu)*p*e -
          ((h+B)-C (η azu))*(e*linear η anr+p)*e=W+J*e^2:=by
        rw[<- eh,P,O, <- eh];ring
      rw[E] at l
      have t0:(W+J*e^2).natDegree<=2*e.natDegree:=
        (natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
      omega
    exact w4 w I dt A (W:=W) oT oQ oQ
      bn D da db dd dg o dj pa pb pj pk pc pd pg q s ll Q v
private lemma ue{ι:Type} [Fintype ι](w P:ι->F[X])
    (m: ∀ j,P j≠0)
    (d:Function.Injective (fun j=>(P j).natDegree % 128))
    (p:(∑ j,(w j)^128*P j)=0): ∀ j,w j=0:=by
  classical
  intro k;by_contra n
  have r:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
  let a:=fun i=>((w i)^128*P i).natDegree
  have l (i:ι)(h:w i≠0):a i % 128=(P i).natDegree % 128:=by
    unfold a;rw[natDegree_mul (pow_ne_zero _ h) (m i),natDegree_pow];omega
  obtain⟨i,hi,top⟩ := Finset.exists_max_image _ a r
  have o:=(Finset.mem_filter.mp hi).2
  have e:=congrArg (fun f:F[X]=>f.coeff (a i)) p
  rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
  ·exact(leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 128 o) (m i))) e
  · intro j _ c
    by_cases g:w j=0
    ·simp[g]
    apply coeff_eq_zero_of_natDegree_lt
    have q:=top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)
    apply lt_of_le_of_ne q
    intro b
    exact c (d (by dsimp only;rw[<- l j g, <- l i o,b]))
  ·simp
private lemma ug{x0 x1 x2 x3 y0 h k l m n o p:F[X]}
    (p0:O6 x0)(p1:O6 x1)(p2:O6 x2)(D:O6 x3)
    (E:O6 y0)(G:O6 h)(H:O6 k)(I:O6 l)
    (J:O6 m)(K:O6 n)(e:O6 o)(f:O6 p)
    (P:Fin 12->F[X])
    (C: ∀ j,P j≠0)
    (g:Function.Injective (fun j:Fin 12=>(P j).natDegree % 128))
    (q:x0*P 0+x1*P 1+x2*P 2+x3*P 3 +
          y0*P 4+h*P 5+k*P 6+l*P 7 +
          m*P 8+n*P 9+o*P 10+p*P 11=0):
    x0=0/\x1=0/\x2=0/\x3=0 /\
    y0=0/\h=0/\k=0/\l=0 /\
    m=0/\n=0/\o=0/\p=0:=by
  obtain⟨a0,rfl⟩ := p0;obtain⟨a1,rfl⟩ := p1;obtain⟨a2,rfl⟩ := p2;obtain⟨a3,rfl⟩ := D
  obtain⟨b0,rfl⟩ := E;obtain⟨b1,rfl⟩ := G;obtain⟨b2,rfl⟩ := H;obtain⟨b3,rfl⟩ := I
  obtain⟨c0,rfl⟩ := J;obtain⟨c1,rfl⟩ := K;obtain⟨c2,rfl⟩ := e;obtain⟨c3,rfl⟩ := f
  let w:Fin 12->F[X]:= ![a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3]
  have b:(∑ j:Fin 12,(w j)^128*P j)=0:=by
    rw[show (∑ j:Fin 12,(w j)^128*P j)=
      a0^128*P 0+a1^128*P 1+a2^128*P 2+a3^128*P 3 +
      b0^128*P 4+b1^128*P 5+b2^128*P 6+b3^128*P 7 +
      c0^128*P 8+c1^128*P 9+c2^128*P 10+c3^128*P 11 by
      simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,w,
        Matrix.cons_val_zero,Matrix.cons_val_succ]
      change a0^128*P 0+(a1^128*P 1+(a2^128*P 2+(a3^128*P 3 +
        (b0^128*P 4+(b1^128*P 5+(b2^128*P 6+(b3^128*P 7 +
        (c0^128*P 8+(c1^128*P 9+(c2^128*P 10+c3^128*P 11))))))))))=_
      ring]
    exact q
  have a:=ue w P C g b
  have r:a0=0:=a 0;have s:a1=0:=a 1;have t:a2=0:=a 2;have u:a3=0:=a 3
  have v:b0=0:=a 4;have x:b1=0:=a 5;have y:b2=0:=a 6;have z:b3=0:=a 7
  have A:c0=0:=a 8;have B:c1=0:=a 9;have c:c2=0:=a 10;have d:c3=0:=a 11
  simp[r,s,t,u,v,x,y,z,A,B,c,d]
private lemma um(q v w:ℕ)
    (g:q < v+16)(f:v < q+32)(k:q < w+16)(h:w < q+64)
    (e:w≠q+32)(b:w≠v)(a:w < v+32)(c:v < w+32)
    (d:v≠q)(nu:w≠q):
    Function.Injective (fun j:Fin 12=>
      ![q,q+64,q+32,q+96,v,64+v,32+v,96+v,
        w,64+w,32+w,96+w] j % 128):=by
  exact wQ 32 q v w oQ oT oT oT
private lemma uq{E L T V W N a b D G:F[X]}{v w:ℕ}
    (m:E≠0)(k:L.natDegree=64)(dt:T.natDegree=32)
    (dv:V.natDegree+E.natDegree=v)(u:W.natDegree=w)
    (dn:N.natDegree<=16)(n:V≠0)(s:W≠0)
    (vp:2*E.natDegree < v+16)(wp:2*E.natDegree < w+16)
    (A:Function.Injective (fun i:Fin 12=> ![2*E.natDegree,2*E.natDegree+64,2*E.natDegree+32,
        2*E.natDegree+96,v,64+v,32+v,96+v,w,64+w,32+w,96+w] i % 128))
    (da:a.natDegree=0)(db:b.natDegree=0)(dD:D.natDegree=0)(R:G.natDegree=0)
    {x0 x1 x2 x3 y0 B C H I J K M:F[X]}
    (p0:O6 x0)(p1:O6 x1)(p2:O6 x2)(p3:O6 x3)
    (p4:O6 y0)(p5:O6 B)(p6:O6 C)(p7:O6 H)
    (p8:O6 I)(p9:O6 J)(y:O6 K)(z:O6 M)
    (eq:x0*E^2+x1*(L*E^2)+x2*(T*E^2)+x3*(L*T*E^2) +
          y0*(V*E)+B*(L*(V*E)) +
          C*(T*(V*E)+b*N*E^2) +
          H*(L*T*(V*E)+a*N*E^2+b*L*N*E^2) +
          I*W+J*(L*W) +
          K*(T*W+G*N*E^2) +
          M*(L*T*W+D*N*E^2+G*L*N*E^2)=0):
    x0=0/\x1=0/\x2=0/\x3=0 /\
    y0=0/\B=0/\C=0/\H=0 /\
    I=0/\J=0/\K=0/\M=0:=by
  have e:=wM k oQ
  have g:=wM dt oQ
  have l:=pow_ne_zero 2 m
  have o:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul e l,o,k];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+32:=by rw[natDegree_mul g l,o,dt];omega
  have d3:(L*T*E^2).natDegree=2*E.natDegree+96:=by
    rw[natDegree_mul (mul_ne_zero e g) l,natDegree_mul e g,o,k,dt];omega
  have t:(V*E).natDegree=v:=by rw[natDegree_mul n m];omega
  have d5:(L*(V*E)).natDegree=64+v:=by rw[natDegree_mul e (mul_ne_zero n m),k,t]
  have d (c:F[X])(hc:c.natDegree=0):(c*N*E^2).natDegree<=2*E.natDegree+16:=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
  have f (c:F[X])(hc:c.natDegree=0):(c*L*N*E^2).natDegree<=2*E.natDegree+80:=by
    have S:(c*L).natDegree<=64:=natDegree_mul_le.trans oT
    have U:(c*L*N).natDegree<=80:=natDegree_mul_le.trans oT
    exact natDegree_mul_le.trans (by rw[o];omega)
  have O:(T*(V*E)+b*N*E^2).natDegree=32+v:=by
    have h:(T*(V*E)).natDegree=32+v:=by rw[natDegree_mul g (mul_ne_zero n m),dt,t]
    have:=d b db
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h
  have Q:(L*T*(V*E)+a*N*E^2+b*L*N*E^2).natDegree=96+v:=by
    have h:(L*T*(V*E)).natDegree=96+v:=by
      rw[natDegree_mul (mul_ne_zero e g) (mul_ne_zero n m),natDegree_mul e g,k,dt,t]
    have S:=d a da
    have U:=f b db
    have x:(L*T*(V*E)+a*N*E^2).natDegree=96+v:=
      (natDegree_add_eq_left_of_natDegree_lt oT).trans h
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans x
  have d9:(L*W).natDegree=64+w:=by rw[natDegree_mul e s,k,u]
  have p:(T*W+G*N*E^2).natDegree=32+w:=by
    have h:(T*W).natDegree=32+w:=by rw[natDegree_mul g s,dt,u]
    have:=d G R
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans h
  have q:(L*T*W+D*N*E^2+G*L*N*E^2).natDegree=96+w:=by
    have h:(L*T*W).natDegree=96+w:=by
      rw[natDegree_mul (mul_ne_zero e g) s,natDegree_mul e g,k,dt,u]
    have S:=d D dD
    have U:=f G R
    have x:(L*T*W+D*N*E^2).natDegree=96+w:=
      (natDegree_add_eq_left_of_natDegree_lt oT).trans h
    exact(natDegree_add_eq_left_of_natDegree_lt oT).trans x
  let P:Fin 12->F[X]:= ![E^2,L*E^2,T*E^2,L*T*E^2,
    V*E,L*(V*E),T*(V*E)+b*N*E^2,
    L*T*(V*E)+a*N*E^2+b*L*N*E^2,
    W,L*W,T*W+G*N*E^2,L*T*W+D*N*E^2+G*L*N*E^2]
  have nn: ∀ j:Fin 12,P j≠0:=by
    intro j;fin_cases j
    ·exact l
    ·exact mul_ne_zero e l
    ·exact mul_ne_zero g l
    ·exact mul_ne_zero (mul_ne_zero e g) l
    ·exact mul_ne_zero n m
    ·exact mul_ne_zero e (mul_ne_zero n m)
    ·exact wM O oT
    ·exact wM Q oT
    ·exact s
    ·exact mul_ne_zero e s
    ·exact wM p oT
    ·exact wM q oT
  have r:(fun j:Fin 12=>(P j).natDegree % 128)=
      (fun j:Fin 12=> ![2*E.natDegree,2*E.natDegree+64,2*E.natDegree+32,
        2*E.natDegree+96,v,64+v,32+v,96+v,
        w,64+w,32+w,96+w] j % 128):=by
    funext j;fin_cases j<;>simp[P,o,d1,d2,d3,t,d5,O,Q,u,d9,p,q]
  refine ug p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 y z P nn ?_ eq
  rw[r]
  exact A
private lemma ut{E L T R V W N a b c d g h u j k m n t:F[X]}{v w:ℕ}
    (en:E≠0)(dl:L.natDegree=64)(dt:T.natDegree=32)
    (dv:V.natDegree+E.natDegree=v)(dw:W.natDegree=w)
    (dn:N.natDegree<=16)(vn:V≠0)(wn:W≠0)
    (vp:2*E.natDegree < v+16)(wp:2*E.natDegree < w+16)
    (wf:Function.Injective (fun i:Fin 12=> ![2*E.natDegree,2*E.natDegree+64,2*E.natDegree+32,
        2*E.natDegree+96,v,64+v,32+v,96+v,w,64+w,32+w,96+w] i % 128))
    (da:a.natDegree=0)(db:b.natDegree=0)(dd:d.natDegree=0)(dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:O6 a)(pb:O6 b)(pj:O6 j)(pk:O6 k)(pm:O6 m)
    (M:O6 n)(pc:O6 c)(pd:O6 d)(pg:O6 g)(ph:O6 h)
    (pu:O6 u)(pt:O6 t)
    (ll:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (we:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    {x0 x1 x2 x3 y0 A B C D G H I:F[X]}
    (p0:O6 x0)(p1:O6 x1)(p2:O6 x2)(p3:O6 x3)
    (U:O6 y0)(p5:O6 A)(p6:O6 B)(p7:O6 C)
    (J:O6 D)(K:O6 G)(e:O6 H)(f:O6 I)
    (eq:(x0+x1*L+x2*T+x3*L*T)*E^2 +
          (y0+A*L+B*T+C*L*T)*R*E +
          (D+G*L+H*T+I*L*T)*R^2=0):
    x0=0/\x1=0/\x2=0/\x3=0 /\
    y0=0/\A=0/\B=0/\C=0 /\
    D=0/\G=0/\H=0/\I=0:=by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans oT)))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans oT)))
  let O:=a*y0+d*D;let Q:=b*y0+g*D
  let s:=a*A+d*G;let S:=b*A+g*G
  let P:=a*B+d*H;let x:=b*B+g*H
  let l:=a*C+d*I;let o:=b*C+g*I
  have wa:O6 O:=(pa.mul U).add (pd.mul J)
  have wc:O6 Q:=(pb.mul U).add (pg.mul J)
  have y:O6 s:=(pa.mul p5).add (pd.mul K)
  have wd:O6 S:=(pb.mul p5).add (pg.mul K)
  have wb:O6 P:=(pa.mul p6).add (pd.mul e)
  have z:O6 x:=(pb.mul p6).add (pg.mul e)
  have p:O6 l:=(pa.mul p7).add (pd.mul f)
  have r:O6 o:=(pb.mul p7).add (pg.mul f)
  have A0:O6 (x0+c*y0+u*D+s*k+x*t+l*t+o*(n*k)):=
    (((((p0.add (pc.mul U)).add (pu.mul J)).add (y.mul pk)).add (z.mul pt)).add (p.mul pt)).add (r.mul (M.mul pk))
  have A1:O6 (x1+c*A+u*G+O+s*j+x*n+l*n+o*(n*j+t)):=
    ((((((p1.add (pc.mul p5)).add (pu.mul K)).add wa).add (y.mul pj)).add (z.mul M)).add (p.mul M)).add (r.mul ((M.mul pj).add pt))
  have A2:O6 (x2+c*B+u*H+Q+s+x*m+l*(m+k)+o*n):=
    ((((((p2.add (pc.mul p6)).add (pu.mul e)).add wc).add y).add (z.mul pm)).add (p.mul (pm.add pk))).add (r.mul M)
  have A3:O6 (x3+c*C+u*I+S+P+l*j+o*m):=
    (((((p3.add (pc.mul p7)).add (pu.mul f)).add wd).add wb).add (p.mul pj)).add (r.mul pm)
  have q:=uq en dl dt dv dw dn vn wn vp wp wf da db dD dG
    A0 A1 A2 A3 (U.add (ph.mul J)) (p5.add (ph.mul K)) (p6.add (ph.mul e)) (p7.add (ph.mul f))
    J K e f (by
      rw[we,rv] at eq
      unfold O Q s S P x l o
      linear_combination eq-(s+o*n+l*T)*E^2*ll-(x+l+o*L)*E^2*tt)
  obtain⟨r0,r1,r2,r3,r4,r5,r6,r7,rfl,rfl,rfl,rfl⟩ := q
  simp only[mul_zero,add_zero] at r4 r5 r6 r7
  simp only[O,Q,s,S,P,x,l,o,r4,r5,r6,r7,mul_zero,zero_mul,add_zero] at r0 r1 r2 r3
  exact⟨r0,r1,r2,r3,r4,r5,r6,r7,rfl,rfl,rfl,rfl⟩
lemma b1k{E L T R V W N a b c d g h u j k m n t:F[X]}{v w:ℕ}
    (S:E≠0)(M:L.natDegree=64)(dt:T.natDegree=32)
    (P:V.natDegree+E.natDegree=v)(Q:W.natDegree=w)
    (O:N.natDegree<=16)(vn:V≠0)(wn:W≠0)
    (vp:2*E.natDegree < v+16)(wp:2*E.natDegree < w+16)
    (C:Function.Injective (fun i:Fin 12=> ![2*E.natDegree,2*E.natDegree+64,2*E.natDegree+32,
        2*E.natDegree+96,v,64+v,32+v,96+v,w,64+w,32+w,96+w] i % 128))
    (I:a.natDegree=0)(db:b.natDegree=0)(J:d.natDegree=0)(dg:g.natDegree=0)
    (K:h.natDegree=0)
    (pa:O6 a)(pb:O6 b)(l:O6 j)(p:O6 k)(pm:O6 m)
    (pn:O6 n)(pc:O6 c)(pd:O6 d)(pg:O6 g)(ph:O6 h)
    (pu:O6 u)(pt:O6 t)
    (A:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (B:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x0 y0 G x1 D H x2 y z x3 r s:F[X])
    (x:x0^128*E^2+y0^128*R*E+G^128*R^2 +
           x1^128*L*E^2+D^128*L*R*E+H^128*L*R^2 +
           x2^128*L^2*E^2+y^128*L^2*R*E+z^128*L^2*R^2 +
           x3^128*L^3*E^2+r^128*L^3*R*E+s^128*L^3*R^2=0):
    x0=0/\y0=0/\G=0/\x1=0/\D=0/\H=0 /\
    x2=0/\y=0/\z=0/\x3=0/\r=0/\s=0:=by
  have e:=O6.pow (F:=F)
  have U:L^3=L*T+j*T+(j*j+k)*L+j*k:=by
    linear_combination (L+j)*A
  have f:O6 (j*j+k):=(l.mul l).add p
  have o:O6 (j*k):=l.mul p
  have q:=ut S M dt P Q O vn wn vp wp C I db J dg K
    pa pb l p pm pn pc pd pg ph pu pt A tt rv B
    (((e x0).add (p.mul (e x2))).add (o.mul (e x3)))
    (((e x1).add (l.mul (e x2))).add (f.mul (e x3)))
    ((e x2).add (l.mul (e x3))) (e x3)
    (((e y0).add (p.mul (e y))).add (o.mul (e r)))
    (((e D).add (l.mul (e y))).add (f.mul (e r)))
    ((e y).add (l.mul (e r))) (e r)
    (((e G).add (p.mul (e z))).add (o.mul (e s)))
    (((e H).add (l.mul (e z))).add (f.mul (e s)))
    ((e z).add (l.mul (e s))) (e s) (by
      rw[U,A] at x
      linear_combination x)
  obtain⟨hx0,hx1,hx2,hx3,hy0,hy1,hy2,hy3,hz0,hz1,hz2,hz3⟩ := q
  simp only[hx3,hy3,hz3,mul_zero,add_zero] at hx2 hy2 hz2 hx1 hy1 hz1 hx0 hy0 hz0
  simp only[hx2,hy2,hz2,mul_zero,add_zero] at hx1 hy1 hz1 hx0 hy0 hz0
  exact⟨eq_zero_of_pow_eq_zero hx0,eq_zero_of_pow_eq_zero hy0,eq_zero_of_pow_eq_zero hz0,
    eq_zero_of_pow_eq_zero hx1,eq_zero_of_pow_eq_zero hy1,eq_zero_of_pow_eq_zero hz1,
    eq_zero_of_pow_eq_zero hx2,eq_zero_of_pow_eq_zero hy2,eq_zero_of_pow_eq_zero hz2,
    eq_zero_of_pow_eq_zero hx3,eq_zero_of_pow_eq_zero hy3,eq_zero_of_pow_eq_zero hz3⟩
lemma ep3{E L T R V W N a b c d g h u j k m n t:F[X]}{v w:ℕ}
    (J:E≠0)(D:L.natDegree=64)(dt:T.natDegree=32)
    (H:V.natDegree+E.natDegree=v)(I:W.natDegree=w)
    (G:N.natDegree<=16)(vn:V≠0)(wn:W≠0)
    (y:2*E.natDegree < v+16)(vl:v < 2*E.natDegree+32)
    (z:2*E.natDegree < w+16)(wl:w < 2*E.natDegree+64)
    (S:w≠2*E.natDegree+32)(O:w≠v)(M:w < v+32)(P:v < w+32)
    (Q:v≠2*E.natDegree)(nu:w≠2*E.natDegree)
    (A:a.natDegree=0)(db:b.natDegree=0)(B:d.natDegree=0)(dg:g.natDegree=0)
    (C:h.natDegree=0)
    (U:O6 a)(i:O6 b)(pj:O6 j)(pk:O6 k)(pm:O6 m)
    (pn:O6 n)(pc:O6 c)(pd:O6 d)(pg:O6 g)(ph:O6 h)
    (pu:O6 u)(pt:O6 t)
    (K:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (f:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x0 y0 q x1 l r x2 o s x3 p x:F[X])
    (e:x0^128*E^2+y0^128*R*E+q^128*R^2 +
           x1^128*L*E^2+l^128*L*R*E+r^128*L*R^2 +
           x2^128*L^2*E^2+o^128*L^2*R*E+s^128*L^2*R^2 +
           x3^128*L^3*E^2+p^128*L^3*R*E+x^128*L^3*R^2=0):
    x0=0/\y0=0/\q=0/\x1=0/\l=0/\r=0 /\
    x2=0/\o=0/\s=0/\x3=0/\p=0/\x=0:=by
  exact b1k J D dt H I G vn wn y z
    (um (2*E.natDegree) v w y vl z wl S O M P Q nu)
    A db B dg C U i pj pk pm pn pc pd pg ph pu pt K tt rv f
    x0 y0 q x1 l r x2 o s x3 p x e
private lemma ul(q s:ℕ)(a: ¬16∣s):
    Function.Injective (fun i:Fin 12=> ![q,q+64,q+32,q+96,q+s,64+(q+s),32+(q+s),96+(q+s),
      q+2*s,64+(q+2*s),32+(q+2*s),96+(q+2*s)] i % 128):=by
  have b:s%16≠0:=fun h=>a (Nat.dvd_of_mod_eq_zero h)
  exact wQ 32 q (q+s) (q+2*s) oQ oT oT oT
private lemma ub(q s:ℕ)(sp:8 < s)(a:s < 16):
    Function.Injective (fun i:Fin 12=> ![q,q+64,q+32,q+96,q+16,64+(q+16),32+(q+16),96+(q+16),
      q+2*s,64+(q+2*s),32+(q+2*s),96+(q+2*s)] i % 128):=by
  exact wQ 32 q (q+16) (q+2*s) oQ oT oT oT
lemma f3t{s:ℕ} [IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(en:e≠0)
    (q D:F[X])(pD:O6 D)(δ α β:F)
    (G:linear η Kl*e+p=
      (C δ*linear η Kl+C α*linear η Cz+C β*linear η ao3+D)*e+q)
    (hs:q.natDegree=e.natDegree+s)(sp:8 < s)(sn: ¬ 16∣s)
    (H M S I O U J P i K Q c3:F[X])
    (wb:let L:=linear η Cz;let r:=e*linear η Kl+p
      H^128*e^2+M^128*r*e+S^128*r^2 +
      I^128*L*e^2+O^128*L*r*e+U^128*L*r^2 +
      J^128*L^2*e^2+P^128*L^2*r*e+i^128*L^2*r^2 +
      K^128*L^3*e^2+Q^128*L^3*r*e+c3^128*L^3*r^2=0):
    H=0/\M=0/\S=0/\I=0/\O=0/\U=0 /\
    J=0/\P=0/\i=0/\K=0/\Q=0/\c3=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,T0,_,_,_,_,_,ej,_,em,eqn,_⟩:=Hq
  let L:=linear η Cz;let R:=e*linear η Kl+p
  have dl:L.natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  let V:=e*(C δ*V₀)+q
  let z:=C δ^2*W₀+C β^2*N
  let W:=e^2*z+q^2-(C δ*h)*q*e
  have hv: ∃ r,V.natDegree=e.natDegree+r/\(r=s\/(r=16/\s < 16)):=by
    by_cases zd:δ=0
    ·exact⟨s,by simp[V,zd,hs],Or.inl rfl⟩
    have hh:=natDegree_mul en (mul_ne_zero (C_ne_zero.mpr zd) (wM dv0 oQ))
    rw[natDegree_C_mul (p:=V₀) zd] at hh
    have ne:s≠16:=by rintro rfl;exact sn (dvd_refl _)
    rcases lt_or_gt_of_ne ne with wa|we
    · refine⟨16, ?_,Or.inr ⟨rfl,wa⟩⟩
      unfold V;rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
    · refine⟨s, ?_,Or.inl rfl⟩
      unfold V;rw[natDegree_add_eq_right_of_natDegree_lt oT,hs]
  obtain⟨r,dv,rs⟩ := hv
  have f (x y:F[X])(hx:x.natDegree=0)(hy:y.natDegree=0):
      (x*y).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_mul_le.trans oT)
  have l (x y:F[X])(hx:x.natDegree=0)(hy:y.natDegree=0):
      (x+y).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans oT)
  have E (x:F):(C x:F[X]).natDegree=0:=natDegree_C _
  have B (x:F):(C x^2:F[X]).natDegree=0:=by rw[<-map_pow,natDegree_C]
  have dw:W.natDegree=2*e.natDegree+2*s:=by
    have wd:z.natDegree<=16:=by
      have tδ:=B δ
      have wf:=B β
      refine(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))<;>omega
    have j:=(natDegree_mul_le (p:=e^2) (q:=z))
    rw[natDegree_pow] at j
    have d0:=natDegree_pow q 2
    have dz:=f _ _ (E δ) dh
    have low:=(natDegree_mul_le (p:=(C δ*h)*q) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    unfold W
    have x:(e^2*z+q^2).natDegree=2*e.natDegree+2*s:=by
      rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
    rw[natDegree_sub_eq_left_of_natDegree_lt oT];omega
  let a':=C δ*a+C α
  let b':=C δ*b+C β
  let c':=C δ*c+D
  let d':=C δ^2*d+C α^2*j+C β^2*n
  let g':=C δ^2*g+C α^2+C β^2*m
  let u':=C δ^2*u+C α^2*k+C β^2*t+D^2
  have rv:R=V+(a'*L+b'*T+c')*e:=by
    unfold R V L a' b' c';rw[mul_comm e,G, <- T0,rr];ring
  have wc:R^2=W+C δ*h*(V*e)+(d'*L+g'*T+u')*e^2:=by
    unfold R W V z L d' g' u'
    rw[mul_comm e,G, <- T0,add_pow_char _ _ 2,mul_pow,
      add_pow_char _ _ 2,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,ss,ll,tt]
    ring
  have dj:j.natDegree=0:=by rw[ej];exact natDegree_C _
  have dm:m.natDegree=0:=by rw[em];exact natDegree_C _
  have du:n.natDegree=0:=by rw[eqn];exact natDegree_C _
  have A (x:F):=wN (F:=F) x
  have p2 (x:F[X])(y:O6 x):O6 (x^2):=by rw[pow_two];exact y.mul y
  have o (x:F):=p2 _ (A x)
  have vn:=wM dv oT
  have wn:=wM dw oT
  refine b1k en dl dt (V:=V) (W:=W) (v:=2*e.natDegree+r) (w:=2*e.natDegree+2*s)
    oT dw dn vn wn oT oT ?_
    (l _ _ (f _ _ (E δ) da) (E α)) (l _ _ (f _ _ (E δ) db) (E β))
    (l _ _ (l _ _ (f _ _ (B δ) dd) (f _ _ (B α) dj)) (f _ _ (B β) du))
    (l _ _ (l _ _ (f _ _ (B δ) dg) (B α)) (f _ _ (B β) dm))
    (f _ _ (E δ) dh)
    (((A δ).mul pa).add (A α)) (((A δ).mul pb).add (A β)) pj pk pm pn
    (((A δ).mul pc).add pD)
    ((((o δ).mul pd).add ((o α).mul pj)).add ((o β).mul pn))
    ((((o δ).mul pg).add (o α)).add ((o β).mul pm))
    ((A δ).mul ph)
    (((((o δ).mul pu).add ((o α).mul pk)).add ((o β).mul pt)).add (p2 _ pD))
    pt ll tt rv wc H M S I O U J P i K Q c3 wb
  rcases rs with rfl|⟨rfl,lt⟩
  ·exact ul _ _ sn
  ·exact ub _ _ sp lt
lemma btQ{e t p:F[X]}{d:ℕ}(f:e≠0)(dt:t.natDegree=d)(l:0<d)(c:p.natDegree<=e.natDegree+d):
    ∃ (α:F)(q:F[X]),p=C α*t*e+q/\q.natDegree<e.natDegree+d:=by
  rcases lt_or_eq_of_le c with h|h
  ·exact⟨0,p,by simp,h⟩
  have g:=wM dt l
  let α:=p.leadingCoeff/(t.leadingCoeff*e.leadingCoeff)
  let q:=p-C α*t*e
  refine⟨α,q,by unfold q;ring,?_⟩
  have j:(t*e).natDegree=e.natDegree+d:=by rw[natDegree_mul g f,dt,add_comm]
  have k:(C α*t*e).natDegree<=e.natDegree+d:=by
    rw[mul_assoc];exact(natDegree_C_mul_le _ _).trans j.le
  have a:=(natDegree_sub_le p (C α*t*e)).trans (max_le c k)
  apply lt_of_le_of_ne a
  intro b
  have z:q.coeff (e.natDegree+d)=0:=by
    unfold q α
    rw[coeff_sub,mul_assoc,coeff_C_mul,<- h,coeff_natDegree,show p.natDegree=(t*e).natDegree by omega,
        coeff_natDegree,leadingCoeff_mul,div_mul_cancel₀ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr g)
          (leadingCoeff_ne_zero.mpr f)),sub_self]
  change q.natDegree=_ at b
  rw[<-b,coeff_natDegree,leadingCoeff_eq_zero] at z
  rw[z,natDegree_zero] at b
  omega
lemma ey3[IsAlgClosed F](η:BF64 →+* F){e p q:F[X]}(l:e≠0)(α β γ:F)
    (o:p=(C α*linear η Cz+C β*linear η ao3+C γ*linear η anr)*e+q)
    {s:ℕ}(v:q.natDegree=e.natDegree+s)(sp:8<s)(x:¬16∣s):
    ∀ (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3:F[X]),
    (let L:=linear η Cz;let r:=e*linear η Kl+p
      a0^128*e^2+b0^128*r*e+c0^128*r^2 +
      a1^128*L*e^2+b1^128*L*r*e+c1^128*L*r^2 +
      a2^128*L^2*e^2+b2^128*L^2*r*e+c2^128*L^2*r^2 +
      a3^128*L^3*e^2+b3^128*L^3*r*e+c3^128*L^3*r^2=0) ->
    a0=0/\b0=0/\c0=0/\a1=0/\b1=0/\c1=0 /\
    a2=0/\b2=0/\c2=0/\a3=0/\b3=0/\c3=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,pc,_,_,_,_,_,_,_,rr,_,te,ve,_,_,ae,be,_⟩:=Hq
  let D:=C (-γ)*c
  have w:O6 D:=(wN _).mul pc
  have f:linear η Kl*e+p=
      (C (1+γ)*linear η Kl+C (α-γ*(η aNL))*linear η Cz +
       C (β-γ*(η aA8))*linear η ao3+D)*e+q:=by
    unfold D
    rw[o,rr,te,ve,ae,be,map_add,map_one,map_sub,map_sub,map_mul,map_mul,map_neg]
    ring
  exact f3t η l q D w _ _ _ f v sp x
lemma ii4[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(I:e≠0)
    (hi:p.natDegree < e.natDegree+32)
    (M:p.natDegree≠e.natDegree+4)(O:p.natDegree≠e.natDegree+8)
    (C:p.natDegree≠e.natDegree+16)
    (f y D l z E o A G s B H:F[X])
    (J:let L:=linear η Cz;let r:=e*linear η Kl+p
      f^128*e^2+y^128*r*e+D^128*r^2 +
      l^128*L*e^2+z^128*L*r*e+E^128*L*r^2 +
      o^128*L^2*e^2+A^128*L^2*r*e+G^128*L^2*r^2 +
      s^128*L^3*e^2+B^128*L^3*r*e+H^128*L^3*r^2=0):
    f=0/\y=0/\D=0/\l=0/\z=0/\E=0 /\
    o=0/\A=0/\G=0/\s=0/\B=0/\H=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,_⟩:=Hq
  let L:=linear η Cz;let R:=e*linear η Kl+p
  have Q:L.natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e
  let v:=max 16 (p.natDegree-e.natDegree)
  let w:=max 8 (2*p.natDegree-2*e.natDegree)
  have S:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul I (wM dv0 oQ)
    unfold V v
    by_cases a:p.natDegree < e.natDegree+16
    ·rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
    ·rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
  have P:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 I) (wM dw0 oQ)
    rw[natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have U:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree < e.natDegree+4
      ·rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
      ·rw[natDegree_add_eq_right_of_natDegree_lt oT];omega
    unfold W;unfold w at *
    rw[natDegree_sub_eq_left_of_natDegree_lt oT];omega
  have vn:=wM S (by unfold v;omega)
  have wn:=wM P (by unfold w;omega)
  have i:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have K:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact ep3 I Q dt (V:=V) (W:=W) (v:=2*e.natDegree+v) (w:=2*e.natDegree+w)
    oT P dn vn wn
    (by unfold v;omega) (by unfold v;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) (by unfold v w;omega) (by unfold v w;omega) (by unfold v w;omega)
    (by unfold v;omega) (by unfold w;omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt i K
    f y D l z E o A G s B H J
lemma im0[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(J:e≠0)
    (O:0 < e.natDegree)(G:p.natDegree=e.natDegree+4)
    (f s B l x C o y D q A E:F[X])
    (H:let L:=linear η Cz;let r:=e*linear η Kl+p
      f^128*e^2+s^128*r*e+B^128*r^2 +
      l^128*L*e^2+x^128*L*r*e+C^128*L*r^2 +
      o^128*L^2*e^2+y^128*L^2*r*e+D^128*L^2*r^2 +
      q^128*L^3*e^2+A^128*L^3*r*e+E^128*L^3*r^2=0):
    f=0/\s=0/\B=0/\l=0/\x=0/\C=0 /\
    o=0/\y=0/\D=0/\q=0/\A=0/\E=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq
  let L:=linear η Cz;let R:=e*linear η Kl+p
  have K:L.natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e
  have P:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have M:V.natDegree=e.natDegree+16:=by
    have k:=natDegree_mul J P;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
  have U:2*e.natDegree < W.natDegree:=by
    unfold W;rw[w₀,h₀];exact w6 η O G.le
  have S:W.natDegree<=2*e.natDegree+8:=by
    apply(natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (by rw[natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
  have vn:=wM M oT
  have i:=wM (rfl:W.natDegree=W.natDegree) oT
  have Q:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have I:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact ep3 J K dt (V:=V) (W:=W) (v:=2*e.natDegree+16) (w:=W.natDegree)
    oT rfl dn vn i
    oT oT oT oT
    oT oT oT oT oT oT
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt Q I
    f s B l x C o y D q A E H
lemma im3[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(A:e≠0)(G:IsCoprime p e)
    (Q:0 < e.natDegree)(K:p.natDegree=e.natDegree+8):
    (∀ a0 b0 c0 w b1 c1 x b2 c2 y b3 c3:F[X],
      let L:=linear η Cz;let r:=e*linear η Kl+p
      a0^128*e^2+b0^128*r*e+c0^128*r^2 +
      w^128*L*e^2+b1^128*L*r*e+c1^128*L*r^2 +
      x^128*L^2*e^2+b2^128*L^2*r*e+c2^128*L^2*r^2 +
      y^128*L^3*e^2+b3^128*L^3*r*e+c3^128*L^3*r^2=0 ->
      a0=0/\b0=0/\c0=0/\w=0/\b1=0/\c1=0 /\
      x=0/\b2=0/\c2=0/\y=0/\b3=0/\c3=0) \/
    (∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃:F[X],
      let L:=linear η Cz;let r:=e*linear η Kl+p
      a₀^128*e^3+a₁^128*r*e^2+a₂^128*r^2*e+a₃^128*r^3 +
        b₀^128*L*e^3+b₁^128*L*r*e^2+b₂^128*L*r^2*e+b₃^128*L*r^3=0 ->
      a₀=0/\a₁=0/\a₂=0/\a₃=0/\b₀=0/\b₁=0/\b₂=0/\b₃=0):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η Cz;let R:=e*linear η Kl+p
  have O:L.natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have dj:j.natDegree=0:=by rw[ej];exact natDegree_C _
  let V:=e*V₀+p
  have H:V.natDegree=e.natDegree+16:=by
    have z:=natDegree_mul A (wM dv0 oQ)
    unfold V;rw[natDegree_add_eq_left_of_natDegree_lt oT];omega
  have vn:=wM H oT
  let f:=e^2*W₀+p^2-h*p*e
  have wf:f.natDegree<=2*e.natDegree+16:=by
    have w:(e^2*W₀).natDegree<=2*e.natDegree+16:=natDegree_mul_le.trans (by rw[natDegree_pow];omega)
    have x:(p^2).natDegree<=2*e.natDegree+16:=by rw[natDegree_pow];omega
    have y:(h*p*e).natDegree<=2*e.natDegree+16:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans oT)
    unfold f;exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le w x)) y)
  have we:(V*e).natDegree=2*e.natDegree+16:=by rw[natDegree_mul vn A,H];omega
  have wd:(e^2).natDegree=2*e.natDegree:=natDegree_pow e 2
  obtain⟨B,J,dB,dJ,wle,wnv,wne⟩ := w8 f (V*e) (e^2) oT oT oT
  let W:=f-B*(V*e)-J*e^2
  have wa:W.natDegree<=f.natDegree:=wle
  have wc:W.natDegree≠(V*e).natDegree:=wnv
  have wb:W.natDegree≠(e^2).natDegree:=wne
  have S:V=e*linear η anr+p:=by unfold V;rw[eV]
  have U:W=e^2*linear η aFg+p^2-C (η azu)*p*e-B*(V*e)-J*e^2:=by
    unfold W f;rw[eW,eh]
  have M:=w2 η Q G dB dJ V W S U
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at M;omega
  have i:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw[rr];ring
  have v:R^2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W f V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  have q:O6 (h+B):=ph.add (wW dB)
  have s:O6 (u+J):=pu.add (wW dJ)
  have o:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases E:2*e.natDegree < W.natDegree+16
  · left
    exact ep3 A O dt (V:=V) (W:=W) rfl rfl dn vn wn oT oT E
      oT oT oT oT oT oT oT
      da db dd dg o pa pb pj pk pm pn pc pd pg q s pt ll tt i v
  · right
    have D:b*(h+B)-g≠0:=by
      intro z
      have P:=sub_eq_zero.mp z
      rw[eb,eg] at P
      have l:=w5 η Q K.le P
      have I:e^2*linear η aFg+p^2-C (η azu)*p*e -
          ((h+B)-C (η azu))*(e*linear η anr+p)*e=W+J*e^2:=by
        rw[<- eh,U,S, <- eh];ring
      rw[I] at l
      have t0:(W+J*e^2).natDegree<=2*e.natDegree:=
        (natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
      omega
    exact w4 A O dt H (W:=W) oT oQ oQ
      bn D da db dd dg o dj pa pb pj pk pc pd pg q s ll i v
