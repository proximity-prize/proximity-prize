import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.AffineRank71
set_option Elab.async false
set_option linter.all false
section UnitNarrow62Coord
section EarlierProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial
open scoped BigOperators Classical
variable {F:Type} [Field F]
theorem u2Q [CharP F 2] {a b:F[X]} (h:∃ x:F[X],a=x^256)
    (g:∃ y:F[X],b=y^256):∃ z:F[X],a+b=z^256:=by
  obtain ⟨x,rfl⟩:=h
  obtain ⟨y,rfl⟩:=g
  exact ⟨x+y,by rw [show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2]⟩
theorem Avy [CharP F 2] {a b:F[X]} (h:∃ x:F[X],a=x^256)
    (g:∃ y:F[X],b=y^256):∃ z:F[X],a*b=z^256:=by
  obtain ⟨x,rfl⟩:=h
  obtain ⟨y,rfl⟩:=g
  exact ⟨x*y,by rw [mul_pow]⟩
private theorem GZX (q:ℕ) (hq:q ≠ 0) {ι:Type} [Fintype ι] (w P:ι ->F[X])
    (nn:∀ j,P j ≠ 0)
    (sep:Function.Injective (fun j=>(P j).natDegree % q))
    (eq:(∑ j,(w j)^q*P j)=0):∀ j,w j=0:=by
  classical
  intro k;by_contra n
  have ne:(Finset.univ.filter (fun i=>w i ≠ 0)).Nonempty:=
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
  let deg:=fun i=>((w i)^q*P i).natDegree
  have md (i:ι) (h:w i ≠ 0):deg i % q=(P i).natDegree % q:=by
    unfold deg;rw [natDegree_mul (pow_ne_zero _ h) (nn i),natDegree_pow,Nat.mul_add_mod]
  obtain ⟨i,hi,top⟩:=Finset.exists_max_image _ deg ne
  have wi:=(Finset.mem_filter.mp hi).2
  have e:=congrArg (fun f:F[X]=>f.coeff (deg i)) eq
  rw [finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
  . exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero q wi) (nn i))) e
  . intro j _ hji
    by_cases wj:w j=0
    . simp [wj,zero_pow hq]
    apply coeff_eq_zero_of_natDegree_lt
    have le:=top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)
    apply lt_of_le_of_ne le
    intro oY
    exact hji (sep (by dsimp only;rw [<-md j wj, <-md i wi,oY]))
  . simp
theorem SLo {ι:Type} [Fintype ι] (w P:ι ->F[X])
    (nn:∀ j,P j ≠ 0)
    (sep:Function.Injective (fun j=>(P j).natDegree % 256))
    (eq:(∑ j,(w j)^256*P j)=0):∀ j,w j=0:=
  GZX 256 (by decide) w P nn sep eq
set_option maxHeartbeats 1000000 in
private theorem MT (q:ℕ) (hq:q ≠ 0) (a b c d e f g h i A B C D E G H J K:F[X])
    (nn:A≠0/\ B≠0/\ C≠0/\ D≠0/\ E≠0/\ G≠0/\ H≠0/\ J≠0/\ K≠0)
    (sep:Function.Injective (fun j:Fin 9=>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j % q))
    (eq:a^q*A+b^q*B+c^q*C+d^q*D+e^q*E+f^q*G+g^q*H+h^q*J+i^q*K=0):
    a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0:=by
  let P:Fin 9 ->F[X]:=![A,B,C,D,E,G,H,J,K]
  let w:Fin 9 ->F[X]:=![a,b,c,d,e,f,g,h,i]
  have nonzero:∀ j,P j ≠ 0:=by simp [P,Fin.forall_fin_succ];exact nn
  have distinct:Function.Injective (fun j=>(P j).natDegree % q):=by
    have ident:(fun j=>(P j).natDegree % q)=
        (fun j:Fin 9=>![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,
          G.natDegree,H.natDegree,J.natDegree,K.natDegree] j % q):=by
      funext j;fin_cases j<;>rfl
    rw [ident];exact sep
  have total:(∑ j,(w j)^q*P j)=0:=by simpa [Fin.sum_univ_succ,w,P,add_assoc] using eq
  have h0:=GZX q hq w P nonzero distinct total
  exact ⟨h0 0,h0 1,h0 2,h0 3,h0 4,h0 5,h0 6,h0 7,h0 8⟩
theorem O1x (a b c d e f g h i A B C D E G H J K:F[X])
    (nn:A≠0/\ B≠0/\ C≠0/\ D≠0/\ E≠0/\ G≠0/\ H≠0/\ J≠0/\ K≠0)
    (sep:Function.Injective (fun j:Fin 9=>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j %256))
    (eq:a^256*A+b^256*B+c^256*C+d^256*D+e^256*E+f^256*G+g^256*H+h^256*J+i^256*K=0):
    a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0:=
  MT 256 (by decide) a b c d e f g h i A B C D E G H J K nn sep eq
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
def BCk:List BF64:=[HE 11514205241521327094,HE 13882058297921451800,HE 3523549151193694166,HE 17251925224209711922,HE 18424978675751467944,HE 2199721683974577723,HE 13937705101553825206]
def Aen:List BF64:=[HE 8726280712008958303,HE 11029343062314147498,HE 17348851961250754092,HE 9917150692430176809,HE 7700410121209112377,HE 1108027264790146869]
def Akt:List BF64:=[HE 17549120773025786521,HE 16448562884191515321,HE 6062244813411805756,HE 11220593152255590862,HE 8241460155509842265]
def C7L:List BF64:=[HE 5416493476324243984,HE 8000060096150541630,HE 5900978283620214582,HE 12503627828839866642,HE 10759816446114113425,HE 11585814640840578162]
def Gbl:BF64:=HE 11677124383326883216
def Cc9:BF64:=HE 9576953425637492254
def DoX:BF64:=HE 377910841720274611
def CqX:List BF64:=[HE 14420655465752952238]
def Ita:BF64:=HE 1686471137281040391
def Itc:BF64:=HE 9846875927718274361
def CyV:List BF64:=[HE 9365273550423700524,HE 12196315139988160447,HE 4351768033929145628,HE 13314419174675038603,HE 17020920402517488704,HE 1]
def D2o:BF64:=HE 2050277389904451117
def CdA:BF64:=HE 18073301694001084946
def AdA:BF64:=HE 6602781286094946561
def C7M:List BF64:=[HE 14507540657468855355,HE 9605351795903344506,HE 12650599774402462991,HE 6999958194050891920,HE 11585076597524068211,HE 5720810528518376241,HE 1]
private theorem Sq:sq ABx=
    plus (plus BCk (scale DoX ABx)) (shift 8 CqX):=by decide+kernel
private theorem Sm:sq BCk=
    plus (plus C7L (scale Ita BCk)) (scale Itc ABx):=by decide+kernel
private theorem Sz:AAZ=
    plus (plus (plus Aen (scale Gbl ABx)) (scale Cc9 BCk)) (shift 8 CyV):=by decide+kernel
private theorem T4:sq AAZ=
    plus (plus (plus (plus Akt (scale AdA Aen)) (scale D2o ABx))
      (scale CdA BCk)) (shift 8 C7M):=by decide+kernel
variable {F:Type} [Field F] [CharP F 2] [IsAlgClosed F]
private theorem L7 (z:F):∃ q:F[X],C z=q^256:=by
  obtain ⟨q,e⟩:=IsAlgClosed.exists_pow_nat_eq z (n:=256) (by decide)
  exact ⟨C q,by rw [<-map_pow,e]⟩
theorem CUO (η:BF64→+*F):
    let L:=linear η ABx
    let R:=linear η AAZ
    ∃ T V W N a b j k m n c d g h u t:F[X],
    T.natDegree=64/\ V.natDegree=32/\ W.natDegree=16/\ N.natDegree<=32/\
    a≠0/\ b≠0/\ (d-a*h)≠0/\ a.natDegree=0/\ b.natDegree=0/\ d.natDegree=0/\
    g.natDegree=0/\ h.natDegree=0/\ (∃x,a=x^256)/\ (∃x,b=x^256)/\
    (∃x,j=x^256)/\ (∃x,k=x^256)/\ (∃x,m=x^256)/\ (∃x,n=x^256)/\
    (∃x,c=x^256)/\ (∃x,d=x^256)/\ (∃x,g=x^256)/\ (∃x,h=x^256)/\
    (∃x,u=x^256)/\ (∃x,t=x^256)/\
    L^2=T+j*L+k/\ T^2=N+m*T+n*L+t/\
    R=V+a*L+b*T+c/\ R^2=W+h*V+d*L+g*T+u/\
    T=linear η BCk/\
    V=linear η Aen/\
    W=linear η Akt/\
    N=linear η C7L/\
    a=C (η Gbl)/\
    b=C (η Cc9)/\
    j=C (η DoX)/\
    k=(linear η CqX)^256/\
    m=C (η Ita)/\
    n=C (η Itc)/\
    c=(linear η CyV)^256/\
    d=C (η D2o)/\
    g=C (η CdA)/\
    h=C (η AdA)/\
    u=(linear η C7M)^256/\
    t=0:=by
  let σ:BF64→+*F[X]:=C.comp η
  have nz {c:BF64} (n:c ≠ 0):σ c ≠ 0:=
    C_ne_zero.mpr ((map_ne_zero η).mpr n)
  refine ⟨linear η BCk,linear η Aen,linear η Akt,linear η C7L,
    σ Gbl,σ Cc9,σ DoX,(linear η CqX)^256,σ Ita,σ Itc,
    (linear η CyV)^256,σ D2o,σ CdA,σ AdA,(linear η C7M)^256,0,
    udv η BCk 6 (by decide) (by decide+kernel),
    udv η Aen 5 (by decide) (by decide+kernel),
    udv η Akt 4 (by decide) (by decide+kernel),
    ujC η C7L 5 (by decide),
    nz (by decide+kernel),nz (by decide+kernel),?_,
    natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,
    L7 _,L7 _,L7 _,⟨_,rfl⟩,L7 _,L7 _,⟨_,rfl⟩,
    L7 _,L7 _,L7 _,⟨_,rfl⟩,⟨0,by simp⟩,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  . rw [<-map_mul,<-map_sub]
    exact nz (by decide+kernel)
  . change (ucw.leval σ ABx Polynomial.X)^2=_
    rw [<-ucw.lsq,Sq,ucw.Agc,ucw.Agc,ucw.A4J,ucw.BXK]
    rfl
  . change (ucw.leval σ BCk Polynomial.X)^2=_
    rw [<-ucw.lsq,Sm,ucw.Agc,ucw.Agc,ucw.A4J,ucw.A4J,add_zero]
    rfl
  . change ucw.leval σ AAZ Polynomial.X=_
    rw [Sz,ucw.Agc,ucw.Agc,ucw.Agc,ucw.A4J,ucw.A4J,ucw.BXK]
    rfl
  . change (ucw.leval σ AAZ Polynomial.X)^2=_
    rw [<-ucw.lsq,T4,ucw.Agc,ucw.Agc,ucw.Agc,ucw.Agc,ucw.A4J,ucw.A4J,ucw.A4J,ucw.BXK]
    rfl
theorem Jtf (η:BF64→+*F):
    let L:=linear η ABx
    let R:=linear η AAZ
    ∃ T V W N a b j k m n c d g h u t:F[X],
    T.natDegree=64/\ V.natDegree=32/\ W.natDegree=16/\ N.natDegree<=32/\
    a≠0/\ b≠0/\ (d-a*h)≠0/\ a.natDegree=0/\ b.natDegree=0/\ d.natDegree=0/\
    g.natDegree=0/\ h.natDegree=0/\ (∃x,a=x^256)/\ (∃x,b=x^256)/\
    (∃x,j=x^256)/\ (∃x,k=x^256)/\ (∃x,m=x^256)/\ (∃x,n=x^256)/\
    (∃x,c=x^256)/\ (∃x,d=x^256)/\ (∃x,g=x^256)/\ (∃x,h=x^256)/\
    (∃x,u=x^256)/\ (∃x,t=x^256)/\
    L^2=T+j*L+k/\ T^2=N+m*T+n*L+t/\
    R=V+a*L+b*T+c/\ R^2=W+h*V+d*L+g*T+u:=by
  obtain ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,Hq⟩:=CUO η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,_⟩:=Hq
  exact ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Coord
section UnitNarrow62Grid
set_option maxRecDepth 9200
set_option maxHeartbeats 3200000
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private abbrev K2 (q:ℕ) (a:F[X]):=∃ z:F[X],a=z ^ q
private theorem K2.add {e:ℕ} {a b:F[X]} (u:K2 (2 ^ e) a) (v:K2 (2 ^ e) b):
    K2 (2 ^ e) (a+b):=by
  obtain ⟨x,rfl⟩:=u;obtain ⟨y,rfl⟩:=v
  exact ⟨x+y,by rw [add_pow_char_pow _ _ 2]⟩
private theorem K2.sub {e:ℕ} {a b:F[X]} (u:K2 (2 ^ e) a) (v:K2 (2 ^ e) b):
    K2 (2 ^ e) (a -b):=by
  rw [sub_eq_add_neg,CharTwo.neg_eq];exact K2.add u v
private theorem K2.mul {q:ℕ} {a b:F[X]} (u:K2 q a) (v:K2 q b):
    K2 q (a*b):=by
  obtain ⟨x,rfl⟩:=u;obtain ⟨y,rfl⟩:=v;exact ⟨x*y,by rw [mul_pow]⟩
private theorem K2.pow (q:ℕ) (a:F[X]):K2 q (a ^ q):=⟨a,rfl⟩
def udn (a:F[X]):=∃ z:F[X],a=z^256
private theorem udn.add {a b:F[X]} (u:udn a) (v:udn b):udn (a+b):=u2Q u v
private theorem udn.sub {a b:F[X]} (u:udn a) (v:udn b):udn (a-b):=K2.sub (e:=8) u v
private theorem udn.mul {a b:F[X]} (u:udn a) (v:udn b):udn (a*b):=Avy u v
private theorem udn.pow (a:F[X]):udn (a^256):=⟨a,rfl⟩
private theorem Mc (q:ℕ) (hq:q ≠ 0) {a b c d e f g h i:F[X]}
    (pa:K2 q a) (pb:K2 q b) (pc:K2 q c) (pd:K2 q d) (pe:K2 q e)
    (pf:K2 q f) (pg:K2 q g) (ph:K2 q h) (pi:K2 q i)
    (A B C D E G H J K:F[X])
    (nn:A≠0/\ B≠0/\ C≠0/\ D≠0/\ E≠0/\ G≠0/\ H≠0/\ J≠0/\ K≠0)
    (sep:Function.Injective (fun j:Fin 9=>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j % q))
    (eq:a*A+b*B+c*C+d*D+e*E+f*G+g*H+h*J+i*K=0):
    a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0:=by
  obtain ⟨a,rfl⟩:=pa;obtain ⟨b,rfl⟩:=pb;obtain ⟨c,rfl⟩:=pc
  obtain ⟨d,rfl⟩:=pd;obtain ⟨e,rfl⟩:=pe;obtain ⟨f,rfl⟩:=pf
  obtain ⟨g,rfl⟩:=pg;obtain ⟨h,rfl⟩:=ph;obtain ⟨i,rfl⟩:=pi
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=MT q hq a b c d e f g h i A B C D E G H J K nn sep eq
  simp [zero_pow hq]
private theorem Q6 {m q x y:ℕ} (hx:x<m) (hy:y<m)
    (h:(q+x) % m=(q+y) % m):x=y:=by
  have h2:x % m=y % m:=Nat.ModEq.add_left_cancel' q h
  rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h2
private theorem Nn {m a b:ℕ} (hm:0<m) (h:a % m=b % m)
    (hab:a<b+2*m) (hba:b<a+2*m):
    a=b \/a+m=b \/b+m=a:=by
  have h1:m*(a/m)+a % m=a:=Nat.div_add_mod a m
  have h2:m*(b/m)+b % m=b:=Nat.div_add_mod b m
  have EeG:a/m<b/m+2:=by nlinarith
  have Cle:b/m<a/m+2:=by nlinarith
  have hc:a/m=b/m \/a/m+1=b/m \/b/m+1=a/m:=by omega
  rcases hc with e | e | e
  . left;nlinarith
  . right;left;nlinarith
  . right;right;nlinarith
private theorem T8 (M q v w:ℕ) (hM:0<M) (vp:0<v) (vl:v<2*M) (wp:0<w) (wl:w<4*M)
    (nw:w≠2*M) (ne:w≠v) (lt:w<v+2*M):
    Function.Injective (fun j:Fin 9=>
      ![q,q+4*M,q+2*M,q+v,q+w,q+6*M,q+4*M+v,q+4*M+w,q+2*M+max v w] j % (8*M)):=by
  let P:Fin 9->ℕ:=![0,4*M,2*M,v,w,6*M,4*M+v,4*M+w,2*M+max v w]
  have pi:Function.Injective P:=by intro i j;fin_cases i<;>fin_cases j<;>simp [P]<;>omega
  have bd (j:Fin 9):P j<8*M:=by fin_cases j<;>simp [P]<;>omega
  have eq:![q,q+4*M,q+2*M,q+v,q+w,q+6*M,q+4*M+v,q+4*M+w,q+2*M+max v w]=
      fun j=>q+P j:=by funext j;fin_cases j<;>simp [P,add_assoc]
  intro i j h;rw [eq] at h
  exact pi (Q6 (bd i) (bd j) h)
private theorem K4 {p:F[X]} {n:ℕ} (eq:p.natDegree=n) (h:0<n):p≠0:=by
  intro z;rw [z,natDegree_zero] at eq;omega
noncomputable section
private def K6 (T V N E b:F[X]):=T*(V*E)+b*N*E^2
private theorem Te (M e:ℕ) (hM:0<M) (hq:8*M=2 ^ e)
    {E L T V W N a b D G:F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=4*M) (dt:T.natDegree=2*M)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree<=M) (vp:0<v) (vl:v<2*M) (wp:0<w) (wl:w<4*M)
    (nw:w≠2*M) (ne:w≠v) (lt:w<v+2*M)
    (an:a≠0) (bn:b≠0) (Dn:D≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    {AFb ALm ANG Aye x₄ x₅ x₆ x₇ x₈:F[X]}
    (p₀:K2 (2^e) AFb) (AlY:K2 (2^e) ALm) (A9Z:K2 (2^e) ANG)
    (DAT:K2 (2^e) Aye) (Mo:K2 (2^e) x₄) (Mp:K2 (2^e) x₅)
    (Mr:K2 (2^e) x₆) (Mx:K2 (2^e) x₇) (N0:K2 (2^e) x₈)
    (eq:AFb*E^2+ALm*(L*E^2)+ANG*(T*E^2)+Aye*(V*E)+x₄*W+
      x₅*(a*L*T*E^2+K6 T V N E b)+
      x₆*(a*L*(V*E)-b*K6 T V N E b)+
      x₇*(a*L*W-G*K6 T V N E b)+
      x₈*(a*(T*W+G*N*E^2)-D*K6 T V N E b)=0):
    AFb=0/\ALm=0/\ANG=0/\Aye=0/\x₄=0/\x₅=0/\x₆=0/\x₇=0/\x₈=0:=by
  have ln:=K4 dl (by omega)
  have tn:=K4 dt (by omega)
  have vn:=K4 dv (by omega)
  have wn:=K4 dw (by omega)
  have e2:=pow_ne_zero 2 en
  let U:=K6 T V N E b
  have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+4*M:=by rw[natDegree_mul ln e2,d0,dl];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+2*M:=by rw[natDegree_mul tn e2,d0,dt];omega
  have d3:(V*E).natDegree=2*E.natDegree+v:=by rw[natDegree_mul vn en,dv];omega
  have nlow (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree<=2*E.natDegree+M:=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du:U.natDegree=2*E.natDegree+2*M+v:=by
    have h:(T*(V*E)).natDegree=2*E.natDegree+2*M+v:=by
      rw[natDegree_mul tn (mul_ne_zero vn en),dt,d3];omega
    have:=nlow b db;unfold U K6
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un:=K4 du (by omega)
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+6*M:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+6*M:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn,natDegree_mul an ln,d0,dt,da,dl];omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=2*E.natDegree+4*M+v:=by
    have h:(a*L*(V*E)).natDegree=2*E.natDegree+4*M+v:=by
      rw[natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en),natDegree_mul an ln,da,dl,d3];omega
    have low:=natDegree_mul_le (p:=b) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7:(a*L*W-G*U).natDegree=2*E.natDegree+4*M+w:=by
    have h:(a*L*W).natDegree=2*E.natDegree+4*M+w:=by
      rw[natDegree_mul (mul_ne_zero an ln) wn,natDegree_mul an ln,da,dl,dw];omega
    have low:=natDegree_mul_le (p:=G) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=2*E.natDegree+2*M+max v w:=by
    have h:(T*W).natDegree=2*E.natDegree+2*M+w:=by rw[natDegree_mul tn wn,dt,dw];omega
    have:=nlow G dG
    have h':(T*W+G*N*E^2).natDegree=2*E.natDegree+2*M+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    have ha:=natDegree_mul an (K4 h' (by omega))
    have hd:=natDegree_mul Dn un
    by_cases hv:v<w
    . rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
    rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)];omega
  refine Mc (2^e) (pow_ne_zero e (by decide)) p₀ AlY A9Z DAT Mo Mp Mr Mx N0 (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
      K4 d5 (by omega),K4 d6 (by omega),K4 d7 (by omega),K4 d8 (by omega)⟩ ?_ eq
  rw [d0,d1,d2,d3,dw,d5,d6,d7,d8,<-hq]
  exact T8 M _ _ _ hM vp vl wp wl nw ne lt
private theorem P9 (M e:ℕ) (hM:0<M) (hq:8*M=2 ^ e)
    {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=4*M) (dt:T.natDegree=2*M)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree<=M) (vp:0<v) (vl:v<2*M) (wp:0<w) (wl:w<4*M)
    (nw:w≠2*M) (ne:w≠v) (lt:w<v+2*M)
    (an:a≠0) (bn:b≠0) (Dn:d-a*h≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:K2 (2^e) a) (pb:K2 (2^e) b) (pj:K2 (2^e) j) (pk:K2 (2^e) k) (pm:K2 (2^e) m)
    (pn:K2 (2^e) n) (pc:K2 (2^e) c) (pd:K2 (2^e) d) (pg:K2 (2^e) g) (ph:K2 (2^e) h)
    (pu:K2 (2^e) u) (pt:K2 (2^e) t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (AFb y₀ AF7 ALm AQK AeX ANG ATB Am4:F[X])
    (rel:AFb^(2^e)*E^2+y₀^(2^e)*R*E+AF7^(2^e)*R^2+
       ALm^(2^e)*L*E^2+AQK^(2^e)*L*R*E+AeX^(2^e)*L*R^2+
       ANG^(2^e)*L^2*E^2+ATB^(2^e)*L^2*R*E+Am4^(2^e)*L^2*R^2=0):
    AFb=0/\y₀=0/\AF7=0/\ALm=0/\AQK=0/\AeX=0/\ANG=0/\ATB=0/\Am4=0:=by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  let pw:=K2.pow (F:=F) (2^e)
  let px0:=K2.add (pw AFb) (K2.mul pk (pw ANG))
  let px1:=K2.add (pw ALm) (K2.mul pj (pw ANG))
  let px2:=pw ANG
  let py0:=K2.add (pw y₀) (K2.mul pk (pw ATB))
  let py1:=K2.add (pw AQK) (K2.mul pj (pw ATB))
  let py2:=pw ATB
  let pz0:=K2.add (pw AF7) (K2.mul pk (pw Am4))
  let pz1:=K2.add (pw AeX) (K2.mul pj (pw Am4))
  let pz2:=pw Am4
  have pB:=K2.add (K2.mul pa py1) (K2.mul pd pz1)
  have pC:=K2.add (K2.mul pb py2) (K2.mul pg pz2)
  have pD:=K2.sub pd (K2.mul pa ph)
  have pG:=K2.sub pg (K2.mul pb ph)
  have A0:=K2.add (K2.add (K2.add (K2.add px0 (K2.mul pc py0)) (K2.mul pu pz0)) (K2.mul pB pk)) (K2.mul pC pt)
  have A1:=K2.add (K2.add (K2.add (K2.add (K2.add px1 (K2.mul pc py1)) (K2.mul pu pz1)) (K2.add (K2.mul pa py0) (K2.mul pd pz0))) (K2.mul pB pj)) (K2.mul pC pn)
  have A2:=K2.add (K2.add (K2.add (K2.add (K2.add px2 (K2.mul pc py2)) (K2.mul pu pz2)) (K2.add (K2.mul pb py0) (K2.mul pg pz0))) pB) (K2.mul pC pm)
  have N8:=K2.add py0 (K2.mul ph pz0)
  have Ln:=K2.add py1 (K2.mul ph pz1)
  have N9:=K2.add py2 (K2.mul ph pz2)
  have N6:=K2.add (K2.add (K2.add (K2.mul pb Ln) (K2.mul pa N9)) (K2.mul pG pz1)) (K2.mul pD pz2)
  have q:=Te M e hM hq en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dD dG
    (K2.mul pa A0) (K2.mul pa A1) (K2.mul pa A2) (K2.mul pa N8) (K2.mul pa pz0) N6 Ln pz1 pz2 (by
      unfold K6;rw [ll] at rel;rw [rw0,rv] at rel
      linear_combination a*(rel -(a*(AQK^(2^e)+j*ATB^(2^e))+d*(AeX^(2^e)+j*Am4^(2^e)))*E^2*ll -
        (b*ATB^(2^e)+g*Am4^(2^e))*E^2*tt))
  obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
  simp only [an,mul_eq_zero,false_or] at r0 r1 r2 r3 r6
  rw [r4,r7,r8] at r
  simp only [mul_zero,zero_mul,add_zero,zero_add,an,mul_eq_zero,false_or] at r
  simp only [r8,mul_zero,zero_mul,add_zero,zero_add] at r7 r6
  simp only [r,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r4
  simp only [r,r6,r8,mul_zero,zero_mul,add_zero,zero_add] at r3
  simp only [r,r3,r4,r6,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r2
  simp only [r,r2,r3,r4,r6,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r1 r0
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r,eq_zero_of_pow_eq_zero r8⟩
theorem IFB {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree<=32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:d-a*h≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
    (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
    (pu:udn u) (pt:udn t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (AFb y₀ AF7 ALm AQK AeX ANG ATB Am4:F[X])
    (rel:AFb^256*E^2+y₀^256*R*E+AF7^256*R^2+
       ALm^256*L*E^2+AQK^256*L*R*E+AeX^256*L*R^2+
       ANG^256*L^2*E^2+ATB^256*L^2*R*E+Am4^256*L^2*R^2=0):
    AFb=0/\y₀=0/\AF7=0/\ALm=0/\AQK=0/\AeX=0/\ANG=0/\ATB=0/\Am4=0:=
  P9 32 8 (by decide) rfl en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0 AFb y₀ AF7 ALm AQK AeX ANG ATB Am4 rel
open ucw uoI
theorem HDS [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0) (HnA:IsCoprime p e)
    (_lo:8192<max (256*e.natDegree+128) (256*p.natDegree))
    (hi:max e.natDegree p.natDegree<=58)
    (Aa6:p.natDegree≠e.natDegree+8) (Ls:p.natDegree≠e.natDegree+16)
    (PR:p.natDegree≠e.natDegree+32)
    (XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X])
    (rel:let L:=linear η ABx;let r:=e*linear η AAZ+p
         XY^256*e^2+AVr^256*r*e+AF5^256*r^2+
         jS^256*L*e^2+AZK^256*L*r*e+c₁^256*L*r^2+
         jO^256*L^2*e^2+Ahd^256*L^2*r*e+c₂^256*L^2*r^2=0):
    XY=0/\AVr=0/\AF5=0/\jS=0/\AZK=0/\c₁=0/\jO=0/\Ahd=0/\c₂=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=Jtf η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩:=Hq
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  let V:=e*ALt+p
  let W:=e^2*W₀+p^2-h*p*e
  let v:=max 32 (p.natDegree-e.natDegree)
  let w:=max 16 (2*p.natDegree-2*e.natDegree)
  have dv:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul en (K4 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree<e.natDegree+32
    . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (K4 dw0 (by decide))
    rw[natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+8
      . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W
    unfold w at*
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have rw0:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact IFB en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
theorem HXp [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0) (HnA:IsCoprime p e)
    (_lo:8192<max (256*e.natDegree+128) (256*p.natDegree))
    (hi:p.natDegree<e.natDegree+64)
    (Aa6:p.natDegree≠e.natDegree+8) (Ls:p.natDegree≠e.natDegree+16)
    (PR:p.natDegree≠e.natDegree+32)
    (XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X])
    (rel:let L:=linear η ABx;let r:=e*linear η AAZ+p
         XY^256*e^2+AVr^256*r*e+AF5^256*r^2+
         jS^256*L*e^2+AZK^256*L*r*e+c₁^256*L*r^2+
         jO^256*L^2*e^2+Ahd^256*L^2*r*e+c₂^256*L^2*r^2=0):
    XY=0/\AVr=0/\AF5=0/\jS=0/\AZK=0/\c₁=0/\jO=0/\Ahd=0/\c₂=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=Jtf η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩:=Hq
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  let V:=e*ALt+p
  let W:=e^2*W₀+p^2-h*p*e
  let v:=max 32 (p.natDegree-e.natDegree)
  let w:=max 16 (2*p.natDegree-2*e.natDegree)
  have dv:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul en (K4 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree<e.natDegree+32
    . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (K4 dw0 (by decide))
    rw[natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+8
      . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W
    unfold w at*
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have rw0:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact IFB en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
private theorem T9 (M q v w r:ℕ) (hM:0<M)
    (vp:q<v+M) (vl:v<q+2*M) (wp:q<w+M) (wl:w<q+4*M)
    (nw:w≠q+2*M) (ne:w≠v) (lt:w<v+2*M) (nl:v<w+2*M)
    (nv:v≠q) (nu:w≠q) (dr:r=w\/r=max v w):
    Function.Injective (fun j:Fin 9=>
      ![q,q+4*M,q+2*M,v,w,q+6*M,4*M+v,4*M+w,2*M+r] j % (8*M)):=by
  have Uj:q<r+M/\ r<q+4*M/\ r≠q/\ r≠q+2*M/\ w<r+2*M/\ v<r+2*M/\ r<w+2*M/\ r<v+2*M:=by omega
  clear dr
  intro i j h
  fin_cases i<;>fin_cases j<;>simp at h ⊢<;>first | rfl | (have:=Nn (by omega:0<8*M) h (by omega) (by omega);omega)
private theorem TH (M e:ℕ) (hM:0<M) (hq:8*M=2 ^ e)
    {E L T V W N a b D G:F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=4*M) (dt:T.natDegree=2*M)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree<=M) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+M) (vl:v<2*E.natDegree+2*M) (wp:2*E.natDegree<w+M) (wl:w<2*E.natDegree+4*M)
    (nw:w≠2*E.natDegree+2*M) (ne:w≠v) (lt:w<v+2*M) (nl:v<w+2*M)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    {AFb ALm ANG Aye x₄ x₅ x₆ x₇ x₈:F[X]}
    (p₀:K2 (2^e) AFb) (AlY:K2 (2^e) ALm) (A9Z:K2 (2^e) ANG)
    (DAT:K2 (2^e) Aye) (Mo:K2 (2^e) x₄) (Mp:K2 (2^e) x₅)
    (Mr:K2 (2^e) x₆) (Mx:K2 (2^e) x₇) (N0:K2 (2^e) x₈)
    (eq:AFb*E^2+ALm*(L*E^2)+ANG*(T*E^2)+Aye*(V*E)+x₄*W+
      x₅*(a*L*T*E^2+K6 T V N E b)+
      x₆*(a*L*(V*E)-b*K6 T V N E b)+
      x₇*(a*L*W-G*K6 T V N E b)+
      x₈*(a*(T*W+G*N*E^2)-D*K6 T V N E b)=0):
    AFb=0/\ALm=0/\ANG=0/\Aye=0/\x₄=0/\x₅=0/\x₆=0/\x₇=0/\x₈=0:=by
  have ln:=K4 dl (by omega)
  have tn:=K4 dt (by omega)
  have e2:=pow_ne_zero 2 en
  let U:=K6 T V N E b
  have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+4*M:=by rw[natDegree_mul ln e2,d0,dl];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+2*M:=by rw[natDegree_mul tn e2,d0,dt];omega
  have d3:(V*E).natDegree=v:=by rw[natDegree_mul vn en,dv]
  have nlow (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree<=2*E.natDegree+M:=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du:U.natDegree=2*M+v:=by
    have h:(T*(V*E)).natDegree=2*M+v:=by rw[natDegree_mul tn (mul_ne_zero vn en),dt,d3]
    have:=nlow b db;unfold U K6
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un:=K4 du (by omega)
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+6*M:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+6*M:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn,natDegree_mul an ln,d0,dt,da,dl];omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=4*M+v:=by
    have h:(a*L*(V*E)).natDegree=4*M+v:=by
      rw[natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en),natDegree_mul an ln,da,dl,d3];omega
    have low:=natDegree_mul_le (p:=b) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7:(a*L*W-G*U).natDegree=4*M+w:=by
    have h:(a*L*W).natDegree=4*M+w:=by
      rw[natDegree_mul (mul_ne_zero an ln) wn,natDegree_mul an ln,da,dl,dw];omega
    have low:=natDegree_mul_le (p:=G) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  let r:=if D=0 then w else max v w
  have dr:r=w\/r=max v w:=by unfold r;split<;>simp
  have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=2*M+r:=by
    have h:(T*W).natDegree=2*M+w:=by rw[natDegree_mul tn wn,dt,dw]
    have:=nlow G dG
    have h':(T*W+G*N*E^2).natDegree=2*M+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    have ha:=natDegree_mul an (K4 h' (by omega))
    by_cases Dn:D=0
    . unfold r;rw [if_pos Dn,Dn,zero_mul,sub_zero];omega
    unfold r;rw[if_neg Dn]
    have hd:=natDegree_mul Dn un
    by_cases hv:v<w
    . rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
    rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)];omega
  refine Mc (2^e) (pow_ne_zero e (by decide)) p₀ AlY A9Z DAT Mo Mp Mr Mx N0 (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
      K4 d5 (by omega),K4 d6 (by omega),K4 d7 (by omega),K4 d8 (by omega)⟩ ?_ eq
  rw [d5,d6,d7,d8,d1,d2,d3,dw,d0,<-hq]
  exact T9 M _ _ _ _ hM vp vl wp wl nw ne lt nl nv nu dr
private theorem PL (M e:ℕ) (hM:0<M) (hq:8*M=2 ^ e)
    {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=4*M) (dt:T.natDegree=2*M)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree<=M) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+M) (vl:v<2*E.natDegree+2*M) (wp:2*E.natDegree<w+M) (wl:w<2*E.natDegree+4*M)
    (nw:w≠2*E.natDegree+2*M) (ne:w≠v) (lt:w<v+2*M) (nl:v<w+2*M)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:K2 (2^e) a) (pb:K2 (2^e) b) (pj:K2 (2^e) j) (pk:K2 (2^e) k) (pm:K2 (2^e) m)
    (pn:K2 (2^e) n) (pc:K2 (2^e) c) (pd:K2 (2^e) d) (pg:K2 (2^e) g) (ph:K2 (2^e) h)
    (pu:K2 (2^e) u) (pt:K2 (2^e) t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (AFb y₀ AF7 ALm AQK AeX ANG ATB Am4:F[X])
    (rel:AFb^(2^e)*E^2+y₀^(2^e)*R*E+AF7^(2^e)*R^2+
       ALm^(2^e)*L*E^2+AQK^(2^e)*L*R*E+AeX^(2^e)*L*R^2+
       ANG^(2^e)*L^2*E^2+ATB^(2^e)*L^2*R*E+Am4^(2^e)*L^2*R^2=0):
    AFb=0/\y₀=0/\AF7=0/\ALm=0/\AQK=0/\AeX=0/\ANG=0/\ATB=0/\Am4=0:=by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  let pw:=K2.pow (F:=F) (2^e)
  let px0:=K2.add (pw AFb) (K2.mul pk (pw ANG))
  let px1:=K2.add (pw ALm) (K2.mul pj (pw ANG))
  let px2:=pw ANG
  let py0:=K2.add (pw y₀) (K2.mul pk (pw ATB))
  let py1:=K2.add (pw AQK) (K2.mul pj (pw ATB))
  let py2:=pw ATB
  let pz0:=K2.add (pw AF7) (K2.mul pk (pw Am4))
  let pz1:=K2.add (pw AeX) (K2.mul pj (pw Am4))
  let pz2:=pw Am4
  have pB:=K2.add (K2.mul pa py1) (K2.mul pd pz1)
  have pC:=K2.add (K2.mul pb py2) (K2.mul pg pz2)
  have pD:=K2.sub pd (K2.mul pa ph)
  have pG:=K2.sub pg (K2.mul pb ph)
  have A0:=K2.add (K2.add (K2.add (K2.add px0 (K2.mul pc py0)) (K2.mul pu pz0)) (K2.mul pB pk)) (K2.mul pC pt)
  have A1:=K2.add (K2.add (K2.add (K2.add (K2.add px1 (K2.mul pc py1)) (K2.mul pu pz1)) (K2.add (K2.mul pa py0) (K2.mul pd pz0))) (K2.mul pB pj)) (K2.mul pC pn)
  have A2:=K2.add (K2.add (K2.add (K2.add (K2.add px2 (K2.mul pc py2)) (K2.mul pu pz2)) (K2.add (K2.mul pb py0) (K2.mul pg pz0))) pB) (K2.mul pC pm)
  have N8:=K2.add py0 (K2.mul ph pz0)
  have Ln:=K2.add py1 (K2.mul ph pz1)
  have N9:=K2.add py2 (K2.mul ph pz2)
  have N6:=K2.add (K2.add (K2.add (K2.mul pb Ln) (K2.mul pa N9)) (K2.mul pG pz1)) (K2.mul pD pz2)
  have q:=TH M e hM hq en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    (K2.mul pa A0) (K2.mul pa A1) (K2.mul pa A2) (K2.mul pa N8) (K2.mul pa pz0) N6 Ln pz1 pz2 (by
      unfold K6;rw [ll] at rel;rw [rw0,rv] at rel
      linear_combination a*(rel -(a*(AQK^(2^e)+j*ATB^(2^e))+d*(AeX^(2^e)+j*Am4^(2^e)))*E^2*ll -
        (b*ATB^(2^e)+g*Am4^(2^e))*E^2*tt))
  obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
  simp only [an,mul_eq_zero,false_or] at r0 r1 r2 r3 r6
  rw [r4,r7,r8] at r
  simp only [mul_zero,zero_mul,add_zero,zero_add,an,mul_eq_zero,false_or] at r
  simp only [r8,mul_zero,zero_mul,add_zero,zero_add] at r7 r6
  simp only [r,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r4
  simp only [r,r6,r8,mul_zero,zero_mul,add_zero,zero_add] at r3
  simp only [r,r3,r4,r6,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r2
  simp only [r,r2,r3,r4,r6,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r1 r0
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r,eq_zero_of_pow_eq_zero r8⟩
theorem M2E {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree<=32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
    (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
    (pu:udn u) (pt:udn t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (AFb y₀ AF7 ALm AQK AeX ANG ATB Am4:F[X])
    (rel:AFb^256*E^2+y₀^256*R*E+AF7^256*R^2+
       ALm^256*L*E^2+AQK^256*L*R*E+AeX^256*L*R^2+
       ANG^256*L^2*E^2+ATB^256*L^2*R*E+Am4^256*L^2*R^2=0):
    AFb=0/\y₀=0/\AF7=0/\ALm=0/\AQK=0/\AeX=0/\ANG=0/\ATB=0/\Am4=0:=
  PL 32 8 (by decide) rfl en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0 AFb y₀ AF7 ALm AQK AeX ANG ATB Am4 rel
private theorem RK (q:ℕ) (hq:q ≠ 0) {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3:F[X]}
    (p0:K2 q x0) (p1:K2 q x1) (p2:K2 q x2) (p3:K2 q x3)
    (p4:K2 q y0) (p5:K2 q y1) (p6:K2 q y2) (p7:K2 q y3)
    (p8:K2 q z0) (p9:K2 q z1) (Nh:K2 q z2) (Ns:K2 q z3)
    (P:Fin 12 ->F[X])
    (nn:∀ j,P j ≠ 0)
    (sep:Function.Injective (fun j:Fin 12=>(P j).natDegree % q))
    (eq:x0*P 0+x1*P 1+x2*P 2+x3*P 3+
          y0*P 4+y1*P 5+y2*P 6+y3*P 7+
          z0*P 8+z1*P 9+z2*P 10+z3*P 11=0):
    x0=0/\ x1=0/\ x2=0/\ x3=0/\
    y0=0/\ y1=0/\ y2=0/\ y3=0/\
    z0=0/\ z1=0/\ z2=0/\ z3=0:=by
  obtain ⟨a0,rfl⟩:=p0;obtain ⟨a1,rfl⟩:=p1;obtain ⟨a2,rfl⟩:=p2;obtain ⟨a3,rfl⟩:=p3
  obtain ⟨b0,rfl⟩:=p4;obtain ⟨b1,rfl⟩:=p5;obtain ⟨b2,rfl⟩:=p6;obtain ⟨b3,rfl⟩:=p7
  obtain ⟨c0,rfl⟩:=p8;obtain ⟨c1,rfl⟩:=p9;obtain ⟨c2,rfl⟩:=Nh;obtain ⟨c3,rfl⟩:=Ns
  let w:Fin 12 ->F[X]:=![a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3]
  have ACa:(∑ j:Fin 12,(w j) ^ q*P j)=0:=by
    rw [show (∑ j:Fin 12,(w j) ^ q*P j)=
      a0 ^ q*P 0+a1 ^ q*P 1+a2 ^ q*P 2+a3 ^ q*P 3+
      b0 ^ q*P 4+b1 ^ q*P 5+b2 ^ q*P 6+b3 ^ q*P 7+
      c0 ^ q*P 8+c1 ^ q*P 9+c2 ^ q*P 10+c3 ^ q*P 11 by
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,w,
        Matrix.cons_val_zero,Matrix.cons_val_succ]
      change a0 ^ q*P 0+(a1 ^ q*P 1+(a2 ^ q*P 2+(a3 ^ q*P 3+
        (b0 ^ q*P 4+(b1 ^ q*P 5+(b2 ^ q*P 6+(b3 ^ q*P 7+
        (c0 ^ q*P 8+(c1 ^ q*P 9+(c2 ^ q*P 10+c3 ^ q*P 11))))))))))=_
      ring]
    exact eq
  have hz:=GZX q hq w P nn sep ACa
  have h0:a0=0:=hz 0;have h1:a1=0:=hz 1;have h2:a2=0:=hz 2;have h3:a3=0:=hz 3
  have h4:b0=0:=hz 4;have h5:b1=0:=hz 5;have h6:b2=0:=hz 6;have h7:b3=0:=hz 7
  have h8:c0=0:=hz 8;have h9:c1=0:=hz 9;have TD:c2=0:=hz 10;have Qr:c3=0:=hz 11
  simp [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,TD,Qr,zero_pow hq]
private theorem Rt (M q v w:ℕ) (hM:0<M)
    (vp:q<v+M) (vl:v<q+2*M) (wp:q<w+M) (wl:w<q+4*M)
    (nw:w ≠ q+2*M) (ne:w ≠ v) (lt:w<v+2*M) (nl:v<w+2*M)
    (nv:v ≠ q) (nu:w ≠ q):
    Function.Injective (fun j:Fin 12=>
      ![q,q+4*M,q+2*M,q+6*M,v,4*M+v,2*M+v,6*M+v,
        w,4*M+w,2*M+w,6*M+w] j % (8*M)):=by
  intro i j h
  fin_cases i<;>fin_cases j<;>simp at h ⊢<;>first | rfl | (have:=Nn (by omega:0<8*M) h (by omega) (by omega);omega)
private theorem Rd (M e:ℕ) (hM:0<M) (hq:8*M=2 ^ e)
    {E L T V W N a b D G:F[X]} {v w:ℕ}
    (en:E ≠ 0) (dl:L.natDegree=4*M) (dt:T.natDegree=2*M)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree<=M) (vn:V ≠ 0) (wn:W ≠ 0)
    (vp:2*E.natDegree<v+M) (vl:v<2*E.natDegree+2*M)
    (wp:2*E.natDegree<w+M) (wl:w<2*E.natDegree+4*M)
    (nw:w ≠ 2*E.natDegree+2*M) (ne:w ≠ v) (lt:w<v+2*M) (nl:v<w+2*M)
    (nv:v ≠ 2*E.natDegree) (nu:w ≠ 2*E.natDegree)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3:F[X]}
    (p0:K2 (2 ^ e) x0) (p1:K2 (2 ^ e) x1) (p2:K2 (2 ^ e) x2) (p3:K2 (2 ^ e) x3)
    (p4:K2 (2 ^ e) y0) (p5:K2 (2 ^ e) y1) (p6:K2 (2 ^ e) y2) (p7:K2 (2 ^ e) y3)
    (p8:K2 (2 ^ e) z0) (p9:K2 (2 ^ e) z1) (Nh:K2 (2 ^ e) z2) (Ns:K2 (2 ^ e) z3)
    (eq:x0*E ^ 2+x1*(L*E ^ 2)+x2*(T*E ^ 2)+x3*(L*T*E ^ 2)+
          y0*(V*E)+y1*(L*(V*E))+
          y2*(T*(V*E)+b*N*E ^ 2)+
          y3*(L*T*(V*E)+a*N*E ^ 2+b*L*N*E ^ 2)+
          z0*W+z1*(L*W)+
          z2*(T*W+G*N*E ^ 2)+
          z3*(L*T*W+D*N*E ^ 2+G*L*N*E ^ 2)=0):
    x0=0/\ x1=0/\ x2=0/\ x3=0/\
    y0=0/\ y1=0/\ y2=0/\ y3=0/\
    z0=0/\ z1=0/\ z2=0/\ z3=0:=by
  have ln:=K4 dl (by omega)
  have tn:=K4 dt (by omega)
  have e2:=pow_ne_zero 2 en
  have d0:(E ^ 2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E ^ 2).natDegree=2*E.natDegree+4*M:=by rw [natDegree_mul ln e2,d0,dl];omega
  have d2:(T*E ^ 2).natDegree=2*E.natDegree+2*M:=by rw [natDegree_mul tn e2,d0,dt];omega
  have d3:(L*T*E ^ 2).natDegree=2*E.natDegree+6*M:=by
    rw [natDegree_mul (mul_ne_zero ln tn) e2,natDegree_mul ln tn,d0,dl,dt];omega
  have d4:(V*E).natDegree=v:=by rw [natDegree_mul vn en];omega
  have d5:(L*(V*E)).natDegree=4*M+v:=by rw [natDegree_mul ln (mul_ne_zero vn en),dl,d4]
  have nlow (c:F[X]) (hc:c.natDegree=0):(c*N*E ^ 2).natDegree<=2*E.natDegree+M:=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have lnlow (c:F[X]) (hc:c.natDegree=0):(c*L*N*E ^ 2).natDegree<=2*E.natDegree+5*M:=by
    have h1:(c*L).natDegree<=4*M:=natDegree_mul_le.trans (by omega)
    have h2:(c*L*N).natDegree<=5*M:=natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by rw [d0];omega)
  have d6:(T*(V*E)+b*N*E ^ 2).natDegree=2*M+v:=by
    have h:(T*(V*E)).natDegree=2*M+v:=by rw [natDegree_mul tn (mul_ne_zero vn en),dt,d4]
    have:=nlow b db
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d7:(L*T*(V*E)+a*N*E ^ 2+b*L*N*E ^ 2).natDegree=6*M+v:=by
    have h:(L*T*(V*E)).natDegree=6*M+v:=by
      rw [natDegree_mul (mul_ne_zero ln tn) (mul_ne_zero vn en),natDegree_mul ln tn,dl,dt,d4];omega
    have h1:=nlow a da;have h2:=lnlow b db
    have h3:(L*T*(V*E)+a*N*E ^ 2).natDegree=6*M+v:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h3
  have d9:(L*W).natDegree=4*M+w:=by rw [natDegree_mul ln wn,dl,dw]
  have d10:(T*W+G*N*E ^ 2).natDegree=2*M+w:=by
    have h:(T*W).natDegree=2*M+w:=by rw [natDegree_mul tn wn,dt,dw]
    have:=nlow G dG
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d11:(L*T*W+D*N*E ^ 2+G*L*N*E ^ 2).natDegree=6*M+w:=by
    have h:(L*T*W).natDegree=6*M+w:=by
      rw [natDegree_mul (mul_ne_zero ln tn) wn,natDegree_mul ln tn,dl,dt,dw];omega
    have h1:=nlow D dD;have h2:=lnlow G dG
    have h3:(L*T*W+D*N*E ^ 2).natDegree=6*M+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h3
  let P:Fin 12 ->F[X]:=![E ^ 2,L*E ^ 2,T*E ^ 2,L*T*E ^ 2,
    V*E,L*(V*E),T*(V*E)+b*N*E ^ 2,
    L*T*(V*E)+a*N*E ^ 2+b*L*N*E ^ 2,
    W,L*W,T*W+G*N*E ^ 2,L*T*W+D*N*E ^ 2+G*L*N*E ^ 2]
  have nn:∀ j:Fin 12,P j ≠ 0:=by
    intro j;fin_cases j
    . exact e2
    . exact mul_ne_zero ln e2
    . exact mul_ne_zero tn e2
    . exact mul_ne_zero (mul_ne_zero ln tn) e2
    . exact mul_ne_zero vn en
    . exact mul_ne_zero ln (mul_ne_zero vn en)
    . exact K4 d6 (by omega)
    . exact K4 d7 (by omega)
    . exact wn
    . exact mul_ne_zero ln wn
    . exact K4 d10 (by omega)
    . exact K4 d11 (by omega)
  have A09:(fun j:Fin 12=>(P j).natDegree % (2 ^ e))=
      (fun j:Fin 12=>![2*E.natDegree,2*E.natDegree+4*M,2*E.natDegree+2*M,
        2*E.natDegree+6*M,v,4*M+v,2*M+v,6*M+v,
        w,4*M+w,2*M+w,6*M+w] j % (2 ^ e)):=by
    funext j;fin_cases j<;>simp [P,d0,d1,d2,d3,d4,d5,d6,d7,dw,d9,d10,d11]
  refine RK (2 ^ e) (pow_ne_zero e (by decide)) p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 Nh Ns P nn ?_ eq
  rw [A09, <-hq]
  exact Rt M (2*E.natDegree) v w hM vp vl wp wl nw ne lt nl nv nu
private theorem O2 (M e:ℕ) (hM:0<M) (hq:8*M=2 ^ e)
    {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
    (en:E ≠ 0) (dl:L.natDegree=4*M) (dt:T.natDegree=2*M)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree<=M) (vn:V ≠ 0) (wn:W ≠ 0)
    (vp:2*E.natDegree<v+M) (vl:v<2*E.natDegree+2*M)
    (wp:2*E.natDegree<w+M) (wl:w<2*E.natDegree+4*M)
    (nw:w ≠ 2*E.natDegree+2*M) (ne:w ≠ v) (lt:w<v+2*M) (nl:v<w+2*M)
    (nv:v ≠ 2*E.natDegree) (nu:w ≠ 2*E.natDegree)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:K2 (2 ^ e) a) (pb:K2 (2 ^ e) b) (pj:K2 (2 ^ e) j) (pk:K2 (2 ^ e) k) (pm:K2 (2 ^ e) m)
    (pn:K2 (2 ^ e) n) (pc:K2 (2 ^ e) c) (pd:K2 (2 ^ e) d) (pg:K2 (2 ^ e) g) (ph:K2 (2 ^ e) h)
    (pu:K2 (2 ^ e) u) (pt:K2 (2 ^ e) t)
    (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2)
    (x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3:F[X])
    (rel:x0 ^ (2 ^ e)*E ^ 2+y0 ^ (2 ^ e)*R*E+z0 ^ (2 ^ e)*R ^ 2+
           x1 ^ (2 ^ e)*L*E ^ 2+y1 ^ (2 ^ e)*L*R*E+z1 ^ (2 ^ e)*L*R ^ 2+
           x2 ^ (2 ^ e)*L ^ 2*E ^ 2+y2 ^ (2 ^ e)*L ^ 2*R*E+z2 ^ (2 ^ e)*L ^ 2*R ^ 2+
           x3 ^ (2 ^ e)*L ^ 3*E ^ 2+y3 ^ (2 ^ e)*L ^ 3*R*E+z3 ^ (2 ^ e)*L ^ 3*R ^ 2=0):
    x0=0/\ y0=0/\ z0=0/\ x1=0/\ y1=0/\ z1=0/\
    x2=0/\ y2=0/\ z2=0/\ x3=0/\ y3=0/\ z3=0:=by
  have dD:(d -a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g -b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  let pw:=K2.pow (F:=F) (2 ^ e)
  have l3:L ^ 3=L*T+j*T+(j*j+k)*L+j*k:=by linear_combination (L+j)*ll
  have Md:=K2.add (K2.mul pj pj) pk
  have N7:=K2.mul pj pk
  let X0:=x0 ^ (2 ^ e)+k*x2 ^ (2 ^ e)+(j*k)*x3 ^ (2 ^ e)
  let X1:=x1 ^ (2 ^ e)+j*x2 ^ (2 ^ e)+(j*j+k)*x3 ^ (2 ^ e)
  let X2:=x2 ^ (2 ^ e)+j*x3 ^ (2 ^ e);let X3:=x3 ^ (2 ^ e)
  let Y0:=y0 ^ (2 ^ e)+k*y2 ^ (2 ^ e)+(j*k)*y3 ^ (2 ^ e)
  let Y1:=y1 ^ (2 ^ e)+j*y2 ^ (2 ^ e)+(j*j+k)*y3 ^ (2 ^ e)
  let Y2:=y2 ^ (2 ^ e)+j*y3 ^ (2 ^ e);let Y3:=y3 ^ (2 ^ e)
  let Z0:=z0 ^ (2 ^ e)+k*z2 ^ (2 ^ e)+(j*k)*z3 ^ (2 ^ e)
  let Z1:=z1 ^ (2 ^ e)+j*z2 ^ (2 ^ e)+(j*j+k)*z3 ^ (2 ^ e)
  let Z2:=z2 ^ (2 ^ e)+j*z3 ^ (2 ^ e);let Z3:=z3 ^ (2 ^ e)
  have p0:K2 (2 ^ e) X0:=K2.add (K2.add (pw x0) (K2.mul pk (pw x2))) (K2.mul N7 (pw x3))
  have p1:K2 (2 ^ e) X1:=K2.add (K2.add (pw x1) (K2.mul pj (pw x2))) (K2.mul Md (pw x3))
  have p2:K2 (2 ^ e) X2:=K2.add (pw x2) (K2.mul pj (pw x3))
  have p3:K2 (2 ^ e) X3:=pw x3
  have p4:K2 (2 ^ e) Y0:=K2.add (K2.add (pw y0) (K2.mul pk (pw y2))) (K2.mul N7 (pw y3))
  have p5:K2 (2 ^ e) Y1:=K2.add (K2.add (pw y1) (K2.mul pj (pw y2))) (K2.mul Md (pw y3))
  have p6:K2 (2 ^ e) Y2:=K2.add (pw y2) (K2.mul pj (pw y3))
  have p7:K2 (2 ^ e) Y3:=pw y3
  have p8:K2 (2 ^ e) Z0:=K2.add (K2.add (pw z0) (K2.mul pk (pw z2))) (K2.mul N7 (pw z3))
  have p9:K2 (2 ^ e) Z1:=K2.add (K2.add (pw z1) (K2.mul pj (pw z2))) (K2.mul Md (pw z3))
  have Nh:K2 (2 ^ e) Z2:=K2.add (pw z2) (K2.mul pj (pw z3))
  have Ns:K2 (2 ^ e) Z3:=pw z3
  let B0:=a*Y0+d*Z0;let C0:=b*Y0+g*Z0
  let B1:=a*Y1+d*Z1;let C1:=b*Y1+g*Z1
  let B2:=a*Y2+d*Z2;let C2:=b*Y2+g*Z2
  let B3:=a*Y3+d*Z3;let C3:=b*Y3+g*Z3
  have UE:K2 (2 ^ e) B0:=K2.add (K2.mul pa p4) (K2.mul pd p8)
  have UR:K2 (2 ^ e) C0:=K2.add (K2.mul pb p4) (K2.mul pg p8)
  have N4:K2 (2 ^ e) B1:=K2.add (K2.mul pa p5) (K2.mul pd p9)
  have Ua:K2 (2 ^ e) C1:=K2.add (K2.mul pb p5) (K2.mul pg p9)
  have UN:K2 (2 ^ e) B2:=K2.add (K2.mul pa p6) (K2.mul pd Nh)
  have N5:K2 (2 ^ e) C2:=K2.add (K2.mul pb p6) (K2.mul pg Nh)
  have MN:K2 (2 ^ e) B3:=K2.add (K2.mul pa p7) (K2.mul pd Ns)
  have MP:K2 (2 ^ e) C3:=K2.add (K2.mul pb p7) (K2.mul pg Ns)
  have A0:=K2.add (K2.add (K2.add (K2.add (K2.add (K2.add p0 (K2.mul pc p4)) (K2.mul pu p8)) (K2.mul N4 pk)) (K2.mul N5 pt)) (K2.mul MN pt)) (K2.mul MP (K2.mul pn pk))
  have A1:=K2.add (K2.add (K2.add (K2.add (K2.add (K2.add (K2.add p1 (K2.mul pc p5)) (K2.mul pu p9)) UE) (K2.mul N4 pj)) (K2.mul N5 pn)) (K2.mul MN pn)) (K2.mul MP (K2.add (K2.mul pn pj) pt))
  have A2:=K2.add (K2.add (K2.add (K2.add (K2.add (K2.add (K2.add p2 (K2.mul pc p6)) (K2.mul pu Nh)) UR) N4) (K2.mul N5 pm)) (K2.mul MN (K2.add pm pk))) (K2.mul MP pn)
  have A3:=K2.add (K2.add (K2.add (K2.add (K2.add (K2.add p3 (K2.mul pc p7)) (K2.mul pu Ns)) Ua) UN) (K2.mul MN pj)) (K2.mul MP pm)
  have q:=Rd M e hM hq en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu da db dD dG
    A0 A1 A2 A3 (K2.add p4 (K2.mul ph p8)) (K2.add p5 (K2.mul ph p9)) (K2.add p6 (K2.mul ph Nh)) (K2.add p7 (K2.mul ph Ns))
    p8 p9 Nh Ns (by
      have Clh:(X0+X1*L+X2*T+X3*L*T)*E ^ 2+
            (Y0+Y1*L+Y2*T+Y3*L*T)*R*E+
            (Z0+Z1*L+Z2*T+Z3*L*T)*R ^ 2=0:=by
        dsimp only [X0,X1,X2,X3,Y0,Y1,Y2,Y3,Z0,Z1,Z2,Z3]
        rw [l3,ll] at rel;linear_combination rel
      rw [rw0,rv] at Clh;unfold B0 C0 B1 C1 B2 C2 B3 C3
      linear_combination Clh -(B1+C3*n+B3*T)*E ^ 2*ll -(C2+B3+C3*L)*E ^ 2*tt)
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,NG,NZ⟩:=q
  simp only [r8,r9,NG,NZ,mul_zero,add_zero] at r4 r5 r6 r7
  simp only [B0,C0,B1,C1,B2,C2,B3,C3,r4,r5,r6,r7,r8,r9,NG,NZ,mul_zero,zero_mul,add_zero] at r0 r1 r2 r3
  dsimp only [X0,X1,X2,X3,Y0,Y1,Y2,Y3,Z0,Z1,Z2,Z3] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 NG NZ
  simp only [r3,r7,NZ,mul_zero,add_zero] at r2 r6 NG r1 r5 r9 r0 r4 r8
  simp only [r2,r6,NG,mul_zero,add_zero] at r1 r5 r9 r0 r4 r8
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r8,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r9,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r6,eq_zero_of_pow_eq_zero NG,
    eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r7,eq_zero_of_pow_eq_zero NZ⟩
theorem FIO {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
    (en:E ≠ 0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree<=32) (vn:V ≠ 0) (wn:W ≠ 0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64)
    (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w ≠ 2*E.natDegree+64) (ne:w ≠ v) (lt:w<v+64) (nl:v<w+64)
    (nv:v ≠ 2*E.natDegree) (nu:w ≠ 2*E.natDegree)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
    (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
    (pu:udn u) (pt:udn t)
    (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2)
    (x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3:F[X])
    (rel:x0 ^ 256*E ^ 2+y0 ^ 256*R*E+z0 ^ 256*R ^ 2+
           x1 ^ 256*L*E ^ 2+y1 ^ 256*L*R*E+z1 ^ 256*L*R ^ 2+
           x2 ^ 256*L ^ 2*E ^ 2+y2 ^ 256*L ^ 2*R*E+z2 ^ 256*L ^ 2*R ^ 2+
           x3 ^ 256*L ^ 3*E ^ 2+y3 ^ 256*L ^ 3*R*E+z3 ^ 256*L ^ 3*R ^ 2=0):
    x0=0/\ y0=0/\ z0=0/\ x1=0/\ y1=0/\ z1=0/\
    x2=0/\ y2=0/\ z2=0/\ x3=0/\ y3=0/\ z3=0:=
  O2 32 8 (by decide) rfl en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0 x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 rel
theorem OgI [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0)
    (hi:p.natDegree<e.natDegree+64)
    (Aa6:p.natDegree ≠ e.natDegree+8) (Ls:p.natDegree ≠ e.natDegree+16)
    (PR:p.natDegree ≠ e.natDegree+32)
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3:F[X])
    (rel:let L:=linear η ABx;let r:=e*linear η AAZ+p
      a0 ^ 256*e ^ 2+b0 ^ 256*r*e+c0 ^ 256*r ^ 2+
      a1 ^ 256*L*e ^ 2+b1 ^ 256*L*r*e+c1 ^ 256*L*r ^ 2+
      a2 ^ 256*L ^ 2*e ^ 2+b2 ^ 256*L ^ 2*r*e+c2 ^ 256*L ^ 2*r ^ 2+
      a3 ^ 256*L ^ 3*e ^ 2+b3 ^ 256*L ^ 3*r*e+c3 ^ 256*L ^ 3*r ^ 2=0):
    a0=0/\ b0=0/\ c0=0/\ a1=0/\ b1=0/\ c1=0/\
    a2=0/\ b2=0/\ c2=0/\ a3=0/\ b3=0/\ c3=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=Jtf η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩:=Hq
  let L:=linear η ABx;let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  let V:=e*ALt+p;let W:=e ^ 2*W₀+p ^ 2 -h*p*e
  let v:=max 32 (p.natDegree -e.natDegree)
  let w:=max 16 (2*p.natDegree -2*e.natDegree)
  have dv:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul en (K4 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree<e.natDegree+32
    . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    . rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (K4 dw0 (by decide))
    rw [natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e ^ 2*W₀+p ^ 2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+8
      . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      . rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;unfold w at*
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have vn:=K4 dv (by unfold v;omega)
  have wn:=K4 dw (by unfold w;omega)
  have rv:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw [rr];ring
  have rw0:R ^ 2=W+h*(V*e)+(d*L+g*T+u)*e ^ 2:=by
    unfold R W V L;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  exact FIO en dl dt (V:=V) (W:=W) (v:=2*e.natDegree+v) (w:=2*e.natDegree+w)
    (by omega) dw dn vn wn
    (by unfold v;omega) (by unfold v;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) (by unfold v w;omega) (by unfold v w;omega) (by unfold v w;omega)
    (by unfold v;omega) (by unfold w;omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 rel
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Grid
section UnitNarrow62Eight
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
noncomputable section
theorem EgX (p:F[X]) (n:ℕ):
 (p^2).coeff n=if 2∣n then (p.coeff (n/2))^2 else 0:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
   rw [add_pow_char _ _ 2,coeff_add,hp,hq,coeff_add,add_pow_char _ _ 2]
   split<;>simp
 | monomial j x=>
   rw [<-C_mul_X_pow_eq_monomial,mul_pow,<-pow_mul,<-map_pow,C_mul_X_pow_eq_monomial,
     C_mul_X_pow_eq_monomial]
   by_cases h:j*2=n
   . subst n
     simp [coeff_monomial,Finsupp.single_apply]
   . rw [coeff_monomial,Finsupp.single_apply,ite_eq_right h]
     split
     . rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (show j ≠ n/2 by omega)]
       simp
     . rfl
private def M8 {K:Type} [Field K] (h AQi AzK CFP Cfy Ctw:K):=
 (((AQi^2+h^2*AzK)^2+h^6*CFP)^2+h^14*Cfy)^2+h^30*Ctw
private theorem Tu:
 M8 AdA (pI Akt 0) (pI Akt 1) (pI Akt 2)
  (pI Akt 3) (pI Akt 4) ≠ 0:=by decide+kernel
private theorem U1 (h AFb ALm ANG Aye:F):
 M8 h (h*AFb) (AFb^2+h*ALm) (ALm^2+h*ANG) (ANG^2+h*Aye) (Aye^2)=0:=by
 unfold M8
 have h1:(h*AFb)^2+h^2*(AFb^2+h*ALm)=h^3*ALm:=by
  rw [mul_pow,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h2:(h^3*ALm)^2+h^6*(ALm^2+h*ANG)=h^7*ANG:=by
  rw [mul_pow,<-pow_mul,show 3*2=6 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h3:(h^7*ANG)^2+h^14*(ANG^2+h*Aye)=h^15*Aye:=by
  rw [mul_pow,<-pow_mul,show 7*2=14 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,mul_pow,<-pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]
private theorem Pn (η:BF64→+*F) (A:F[X]) (da:A.natDegree<=8):
 0<(linear η Akt+A^2-C (η AdA)*A).natDegree:=by
 by_contra! lo
 have step (n:ℕ):η (pI Akt n)=(A^2).coeff (2^n)+η AdA*A.coeff (2^n):=by
  have hi:=coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0<2^n by positivity))
  rw [coeff_sub,coeff_add,uek,coeff_C_mul] at hi
  have t:=eq_sub_of_add_eq (sub_eq_zero.mp hi)
  rw [t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have no:=(map_ne_zero η).mpr Tu
 simp only [M8,map_add,map_mul,map_pow,step,EgX] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (da.trans_lt (show 8<16 by decide))]
 exact U1 _ _ _ _ _
theorem GBx (A B e p:F[X]) (d:ℕ)
 (de:e≠0) (dp:p.natDegree<=e.natDegree+d) (hB:B.natDegree<=e.natDegree)
 (eq:B+e*A=p):A.natDegree<=d:=by
 by_cases an:A=0
 .simp [an]
 have t:e*A=p-B:=eq_sub_of_add_eq' eq
 have h:=natDegree_sub_le p B
 rw [<-t,natDegree_mul de an] at h
 omega
theorem Dgq (e p:F[X]) (he:0<e.natDegree):
 ∃ A B:F[X],B.natDegree<e.natDegree/\ B+e*A=p:=by
 exact ⟨p/e,p%e,natDegree_mod_lt p (by omega),EuclideanDomain.mod_add_div _ _⟩
private theorem N1 (η:BF64→+*F) {e p:F[X]} (he:0<e.natDegree)
 (dp:p.natDegree<=e.natDegree+8):
 2*e.natDegree<(e^2*linear η Akt+p^2-C (η AdA)*p*e).natDegree:=by
 obtain ⟨A,B,bl,ef⟩:=Dgq e p he
 have en:e≠0:=by intro z;rw [z,natDegree_zero] at he;omega
 have da:=GBx A B e p _ en dp bl.le ef
 have o:=Pn η A da
 have nz:linear η Akt+A^2 -C (η AdA)*A ≠0:=by
  intro z;rw [z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 en) nz
 rw [natDegree_pow] at h
 have t:(B^2-C (η AdA)*B*e).natDegree<=2*e.natDegree:=by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
 have eq:e^2*linear η Akt+p^2-C (η AdA)*p*e=
   e^2*(linear η Akt+A^2-C (η AdA)*A)+(B^2-C (η AdA)*B*e):=by
  rw [<-ef,add_pow_char _ _ 2];ring
 rw [eq,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
theorem GBt [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0) (HnA:IsCoprime p e)
    (lo:8192<max (256*e.natDegree+128) (256*p.natDegree))
    (hi:max e.natDegree p.natDegree<=55)
    (O1:p.natDegree=e.natDegree+8)
    (XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X])
    (rel:let L:=linear η ABx;let r:=e*linear η AAZ+p
         XY^256*e^2+AVr^256*r*e+AF5^256*r^2+
         jS^256*L*e^2+AZK^256*L*r*e+c₁^256*L*r^2+
         jO^256*L^2*e^2+Ahd^256*L^2*r*e+c₂^256*L^2*r^2=0):
    XY=0/\AVr=0/\AF5=0/\jS=0/\AZK=0/\c₁=0/\jO=0/\Ahd=0/\c₂=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=CUO η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,_,_,AQi,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  let V:=e*ALt+p
  let W:=e^2*W₀+p^2-h*p*e
  have nz:ALt≠0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have low:2*e.natDegree<W.natDegree:=by
    unfold W
    rw [AQi,h₀]
    exact N1 η (by omega) O1.le
  have high:W.natDegree<=2*e.natDegree+16:=by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_pow];omega)) (by rw [natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  let w:=W.natDegree-2*e.natDegree
  have dw:W.natDegree=2*e.natDegree+w:=by unfold w;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have rw0:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact IFB en dl dt dv dw dn (by decide) (by decide)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
theorem O5J [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0) (HnA:IsCoprime p e)
    (lo:8192<max (256*e.natDegree+128) (256*p.natDegree))
    (O1:p.natDegree=e.natDegree+8)
    (XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X])
    (rel:let L:=linear η ABx;let r:=e*linear η AAZ+p
         XY^256*e^2+AVr^256*r*e+AF5^256*r^2+
         jS^256*L*e^2+AZK^256*L*r*e+c₁^256*L*r^2+
         jO^256*L^2*e^2+Ahd^256*L^2*r*e+c₂^256*L^2*r^2=0):
    XY=0/\AVr=0/\AF5=0/\jS=0/\AZK=0/\c₁=0/\jO=0/\Ahd=0/\c₂=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=CUO η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,_,_,AQi,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  let V:=e*ALt+p
  let W:=e^2*W₀+p^2-h*p*e
  have nz:ALt≠0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have low:2*e.natDegree<W.natDegree:=by
    unfold W
    rw [AQi,h₀]
    exact N1 η (by omega) O1.le
  have high:W.natDegree<=2*e.natDegree+16:=by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_pow];omega)) (by rw [natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  let w:=W.natDegree-2*e.natDegree
  have dw:W.natDegree=2*e.natDegree+w:=by unfold w;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have rw0:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact IFB en dl dt dv dw dn (by decide) (by decide)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
theorem Okc [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0)
    (he:0<e.natDegree) (O1:p.natDegree=e.natDegree+8)
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3:F[X])
    (rel:let L:=linear η ABx;let r:=e*linear η AAZ+p
      a0 ^ 256*e ^ 2+b0 ^ 256*r*e+c0 ^ 256*r ^ 2+
      a1 ^ 256*L*e ^ 2+b1 ^ 256*L*r*e+c1 ^ 256*L*r ^ 2+
      a2 ^ 256*L ^ 2*e ^ 2+b2 ^ 256*L ^ 2*r*e+c2 ^ 256*L ^ 2*r ^ 2+
      a3 ^ 256*L ^ 3*e ^ 2+b3 ^ 256*L ^ 3*r*e+c3 ^ 256*L ^ 3*r ^ 2=0):
    a0=0/\ b0=0/\ c0=0/\ a1=0/\ b1=0/\ c1=0/\
    a2=0/\ b2=0/\ c2=0/\ a3=0/\ b3=0/\ c3=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=CUO η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,_,_,AQi,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq
  let L:=linear η ABx;let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  let V:=e*ALt+p;let W:=e ^ 2*W₀+p ^ 2 -h*p*e
  have nz:ALt ≠ 0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul en nz;unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have low:2*e.natDegree<W.natDegree:=by
    unfold W;rw [AQi,h₀];exact N1 η he O1.le
  have high:W.natDegree<=2*e.natDegree+16:=by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_pow];omega)) (by rw [natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have vn:V ≠ 0:=by intro z;rw [z,natDegree_zero] at dv;omega
  have wn:W ≠ 0:=by intro z;rw [z,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw [rr];ring
  have rw0:R ^ 2=W+h*(V*e)+(d*L+g*T+u)*e ^ 2:=by
    unfold R W V L;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  exact FIO en dl dt (V:=V) (W:=W) (v:=2*e.natDegree+32) (w:=W.natDegree)
    (by omega) rfl dn vn wn
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 rel
private theorem To (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0) (de:e.natDegree=0)
    (dp:p.natDegree<=8):
    0<(e ^ 2*linear η Akt+p ^ 2 -C (η AdA)*p*e).natDegree:=by
  set c:F:=e.coeff 0
  have he:e=C c:=eq_C_of_natDegree_eq_zero de
  have hc:c ≠ 0:=by
    intro z;apply en;rw [he,z,map_zero]
  let A:F[X]:=C c⁻¹*p
  have ef:e*A=p:=by
    dsimp only [A];rw [he, <-mul_assoc, <-map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have da:A.natDegree<=8:=(natDegree_C_mul_le _ _).trans dp
  have o:=Pn η A da
  have nz:linear η Akt+A ^ 2 -C (η AdA)*A ≠ 0:=by
    intro z;rw [z,natDegree_zero] at o;omega
  have h:=natDegree_mul (pow_ne_zero 2 en) nz
  have eq:e ^ 2*linear η Akt+p ^ 2 -C (η AdA)*p*e=
      e ^ 2*(linear η Akt+A ^ 2 -C (η AdA)*A):=by
    rw [<-ef];ring
  rw [eq,h];omega
theorem OUW [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0)
    (de:e.natDegree=0) (O1:p.natDegree=8)
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3:F[X])
    (rel:let L:=linear η ABx;let r:=e*linear η AAZ+p
      a0 ^ 256*e ^ 2+b0 ^ 256*r*e+c0 ^ 256*r ^ 2+
      a1 ^ 256*L*e ^ 2+b1 ^ 256*L*r*e+c1 ^ 256*L*r ^ 2+
      a2 ^ 256*L ^ 2*e ^ 2+b2 ^ 256*L ^ 2*r*e+c2 ^ 256*L ^ 2*r ^ 2+
      a3 ^ 256*L ^ 3*e ^ 2+b3 ^ 256*L ^ 3*r*e+c3 ^ 256*L ^ 3*r ^ 2=0):
    a0=0/\ b0=0/\ c0=0/\ a1=0/\ b1=0/\ c1=0/\
    a2=0/\ b2=0/\ c2=0/\ a3=0/\ b3=0/\ c3=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=CUO η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,_,_,AQi,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq
  let L:=linear η ABx;let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  let V:=e*ALt+p;let W:=e ^ 2*W₀+p ^ 2 -h*p*e
  have nz:ALt ≠ 0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=32:=by
    have k:=natDegree_mul en nz;unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have low:0<W.natDegree:=by
    unfold W;rw [AQi,h₀];exact To η en de O1.le
  have high:W.natDegree<=16:=by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_pow];omega)) (by rw [natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have vn:V ≠ 0:=by intro z;rw [z,natDegree_zero] at dv;omega
  have wn:W ≠ 0:=by intro z;rw [z,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw [rr];ring
  have rw0:R ^ 2=W+h*(V*e)+(d*L+g*T+u)*e ^ 2:=by
    unfold R W V L;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  exact FIO en dl dt (V:=V) (W:=W) (v:=32) (w:=W.natDegree)
    (by omega) rfl dn vn wn
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 rel
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Eight
section UnitNarrow32Joint
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
def BSJ:List BF64:=[HE 1303618024835544134,HE 5684479608514716914,HE 14794250692487772167,HE 3932708424563777137,HE 14419344604273111850,HE 17767548665829407787]
def BMK:List BF64:=[HE 14608929239452998791,HE 11816834735794750373,HE 26768567744636499,HE 14867416058248082883,HE 4864107176016921103]
def Brv:List BF64:=[HE 7766846860330507597,HE 13936145131238072881,HE 15579076690186077993,HE 8395405377498867834]
def HeI:List BF64:=[HE 15280965353600664308,HE 16603442231987070788,HE 1915903065863907817,HE 12016253143573823205,HE 7214403359884645075]
def CMZ:BF64:=HE 12569172795180910173
def Bmg:BF64:=HE 11811154227172110532
def ItX:BF64:=HE 7912219416426136313
def ItY:List BF64:=[HE 18433010755362860723]
def ItZ:BF64:=HE 13754472596262200021
def Itb:BF64:=HE 1387671194695260064
def BXP:List BF64:=[HE 5350820038331330747,HE 8613978429838502255,HE 14261670969345297925,HE 12254737762656960975,HE 10182419844843396460,HE 17961042017278059423,HE 17727181491632236913,HE 1]
def Gbm:BF64:=HE 7572150027690956926
def EIs:BF64:=HE 14847642483420755496
def BdG:BF64:=HE 8250708895999700540
def Ite:List BF64:=[HE 3192246520781038585,HE 17864900152441799813,HE 14091994952967955538,HE 6987629168795609943,HE 12373743710590356244,HE 15221013431744596438,HE 4674724511101453951,HE 6308770283568019696,HE 1]
def Ccv:BF64:=HE 9317277711172954353
def Cxx:BF64:=HE 1014553175250223455
def B5A:List BF64:=[HE 14714214906279710186,HE 4724853406371499650,HE 4352456575774891901,HE 16806738586440887878,HE 13354448639265047883]
def EYI:List BF64:=[HE 8411255325102345257,HE 3388987981239511474,HE 12972780144255618525,HE 6619006039618417618]
def Fol:BF64:=HE 16160149930810731262
def Ikt:BF64:=HE 10151654092731221564
def FHd:BF64:=HE 2073763880975900195
def Iku:List BF64:=[HE 1601722681089154974,HE 1]
private theorem Sn:sq ZN=
    plus (plus BSJ (scale ItX ZN)) (shift 7 ItY):=by decide+kernel
private theorem SW:sq BSJ=
    plus (plus HeI (scale ItZ BSJ)) (scale Itb ZN):=by decide+kernel
private theorem Su:AHY=
    plus (plus (plus BMK (scale CMZ ZN)) (scale Bmg BSJ)) (shift 7 BXP):=by decide+kernel
private theorem T2:sq AHY=
    plus (plus (plus (plus Brv (scale BdG BMK)) (scale Gbm ZN))
      (scale EIs BSJ)) (shift 7 Ite):=by decide+kernel
private theorem Re:BXP=
    plus (plus (plus B5A (scale Ccv ZN)) (scale Cxx BSJ)) (shift 7 [1]):=by decide+kernel
private theorem SS:sq BXP=
    plus (plus (plus (plus EYI (scale FHd BMK)) (scale Fol ZN))
      (scale Ikt BSJ)) (shift 7 Iku):=by decide+kernel
variable {F:Type} [Field F] [CharP F 2]
def AIt (a:F[X]):=∃ z:F[X],a=z ^ 128
private theorem AIt.add {a b:F[X]} (u:AIt a) (v:AIt b):AIt (a+b):=by
  obtain ⟨x,rfl⟩:=u;obtain ⟨y,rfl⟩:=v
  exact ⟨x+y,by rw [show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2]⟩
private theorem AIt.sub {a b:F[X]} (u:AIt a) (v:AIt b):AIt (a -b):=by
  rw [sub_eq_add_neg,CharTwo.neg_eq];exact u.add v
private theorem AIt.mul {a b:F[X]} (u:AIt a) (v:AIt b):AIt (a*b):=by
  obtain ⟨x,rfl⟩:=u;obtain ⟨y,rfl⟩:=v
  exact ⟨x*y,by rw [mul_pow]⟩
private theorem AIt.pow (a:F[X]):AIt (a ^ 128):=⟨a,rfl⟩
private theorem CHC [IsAlgClosed F] (z:F):AIt (C z):=by
  obtain ⟨q,e⟩:=IsAlgClosed.exists_pow_nat_eq z (n:=128) (by decide)
  exact ⟨C q,by rw [<-map_pow,e]⟩
private theorem Lo [IsAlgClosed F] {a:F[X]} (d:a.natDegree=0):AIt a:=by
  rw [eq_C_of_natDegree_eq_zero d];exact CHC _
theorem Oed (a b c d e f g h i A B C D E G H J K:F[X])
    (nn:A ≠ 0/\ B ≠ 0/\ C ≠ 0/\ D ≠ 0/\ E ≠ 0/\ G ≠ 0/\ H ≠ 0/\ J ≠ 0/\ K ≠ 0)
    (sep:Function.Injective (fun j:Fin 9=>
      ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
        H.natDegree,J.natDegree,K.natDegree] j % 128))
    (eq:a ^ 128*A+b ^ 128*B+c ^ 128*C+d ^ 128*D+e ^ 128*E+
      f ^ 128*G+g ^ 128*H+h ^ 128*J+i ^ 128*K=0):
    a=0/\ b=0/\ c=0/\ d=0/\ e=0/\ f=0/\ g=0/\ h=0/\ i=0:=
  MT 128 (by decide) a b c d e f g h i A B C D E G H J K nn sep eq
private theorem MZ {a b c d e f g h i:F[X]}
    (pa:AIt a) (pb:AIt b) (pc:AIt c) (pd:AIt d) (pe:AIt e)
    (pf:AIt f) (pg:AIt g) (ph:AIt h) (pi:AIt i)
    (A B C D E G H J K:F[X])
    (nn:A ≠ 0/\ B ≠ 0/\ C ≠ 0/\ D ≠ 0/\ E ≠ 0/\ G ≠ 0/\ H ≠ 0/\ J ≠ 0/\ K ≠ 0)
    (sep:Function.Injective (fun j:Fin 9=>
      ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
        H.natDegree,J.natDegree,K.natDegree] j % 128))
    (eq:a*A+b*B+c*C+d*D+e*E+f*G+g*H+h*J+i*K=0):
    a=0/\ b=0/\ c=0/\ d=0/\ e=0/\ f=0/\ g=0/\ h=0/\ i=0:=
  Mc 128 (by decide) pa pb pc pd pe pf pg ph pi A B C D E G H J K nn sep eq
private theorem K3 {p:F[X]} {n:ℕ} (eq:p.natDegree=n) (h:0<n):p ≠ 0:=
  K4 eq h
theorem EG8 [IsAlgClosed F] (η:BF64→+*F):
    let L:=linear η ZN
    let R:=linear η AHY
    ∃ T V W N a b j k m n c d g h u t:F[X],
    T.natDegree=32/\ V.natDegree=16/\ W.natDegree=8/\ N.natDegree<=16/\
    a ≠ 0/\ b ≠ 0/\ (d -a*h) ≠ 0/\ a.natDegree=0/\ b.natDegree=0/\ d.natDegree=0/\
    g.natDegree=0/\ h.natDegree=0/\ AIt a/\ AIt b/\
    AIt j/\ AIt k/\ AIt m/\ AIt n/\
    AIt c/\ AIt d/\ AIt g/\ AIt h/\
    AIt u/\ AIt t/\
    L ^ 2=T+j*L+k/\ T ^ 2=N+m*T+n*L+t/\
    R=V+a*L+b*T+c/\ R ^ 2=W+h*V+d*L+g*T+u/\
    T=linear η BSJ/\ V=linear η BMK/\ W=linear η Brv/\ N=linear η HeI/\
    a=C (η CMZ)/\ b=C (η Bmg)/\ j=C (η ItX)/\ k=(linear η ItY) ^ 128/\
    m=C (η ItZ)/\ n=C (η Itb)/\ c=(linear η BXP) ^ 128/\ d=C (η Gbm)/\
    g=C (η EIs)/\ h=C (η BdG)/\ u=(linear η Ite) ^ 128/\ t=0:=by
  let σ:BF64→+*F[X]:=C.comp η
  have nz {c:BF64} (n:c ≠ 0):σ c ≠ 0:=C_ne_zero.mpr ((map_ne_zero η).mpr n)
  refine ⟨linear η BSJ,linear η BMK,linear η Brv,linear η HeI,
    σ CMZ,σ Bmg,σ ItX,(linear η ItY) ^ 128,σ ItZ,σ Itb,
    (linear η BXP) ^ 128,σ Gbm,σ EIs,σ BdG,(linear η Ite) ^ 128,0,
    udv η BSJ 5 (by decide) (by decide+kernel),
    udv η BMK 4 (by decide) (by decide+kernel),
    udv η Brv 3 (by decide) (by decide+kernel),
    ujC η HeI 4 (by decide),
    nz (by decide+kernel),nz (by decide+kernel),?_,
    natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,
    CHC _,CHC _,CHC _,⟨_,rfl⟩,CHC _,CHC _,⟨_,rfl⟩,
    CHC _,CHC _,CHC _,⟨_,rfl⟩,⟨0,by simp⟩,
    ?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  . rw [<-map_mul, <-map_sub];exact nz (by decide+kernel)
  . change (ucw.leval σ ZN Polynomial.X) ^ 2=_
    rw [<-ucw.lsq,Sn,ucw.Agc,ucw.Agc,ucw.A4J,ucw.BXK];rfl
  . change (ucw.leval σ BSJ Polynomial.X) ^ 2=_
    rw [<-ucw.lsq,SW,ucw.Agc,ucw.Agc,ucw.A4J,ucw.A4J,add_zero];rfl
  . change ucw.leval σ AHY Polynomial.X=_
    rw [Su,ucw.Agc,ucw.Agc,ucw.Agc,ucw.A4J,ucw.A4J,ucw.BXK];rfl
  . change (ucw.leval σ AHY Polynomial.X) ^ 2=_
    rw [<-ucw.lsq,T2,ucw.Agc,ucw.Agc,ucw.Agc,ucw.Agc,
      ucw.A4J,ucw.A4J,ucw.A4J,ucw.BXK];rfl
theorem LLB {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
    (en:E ≠ 0) (dl:L.natDegree=64) (dt:T.natDegree=32)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree<=16) (vp:0<v) (vl:v<32) (wp:0<w) (wl:w<64)
    (nw:w ≠ 32) (ne:w ≠ v) (lt:w<v+32)
    (an:a ≠ 0) (bn:b ≠ 0) (Dn:d -a*h ≠ 0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:AIt a) (pb:AIt b) (pj:AIt j) (pk:AIt k) (pm:AIt m)
    (pn:AIt n) (pc:AIt c) (pd:AIt d) (pg:AIt g) (ph:AIt h)
    (pu:AIt u) (pt:AIt t)
    (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2)
    (AFb y₀ AF7 ALm AQK AeX ANG ATB Am4:F[X])
    (rel:AFb ^ 128*E ^ 2+y₀ ^ 128*R*E+AF7 ^ 128*R ^ 2+
      ALm ^ 128*L*E ^ 2+AQK ^ 128*L*R*E+AeX ^ 128*L*R ^ 2+
      ANG ^ 128*L ^ 2*E ^ 2+ATB ^ 128*L ^ 2*R*E+Am4 ^ 128*L ^ 2*R ^ 2=0):
    AFb=0/\ y₀=0/\ AF7=0/\ ALm=0/\ AQK=0/\ AeX=0/\ ANG=0/\ ATB=0/\ Am4=0:=
  P9 16 7 (by decide) rfl en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0 AFb y₀ AF7 ALm AQK AeX ANG ATB Am4 rel
theorem Ifh {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
    (en:E ≠ 0) (dl:L.natDegree=64) (dt:T.natDegree=32)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree<=16) (vn:V ≠ 0) (wn:W ≠ 0)
    (vp:2*E.natDegree<v+16) (vl:v<2*E.natDegree+32)
    (wp:2*E.natDegree<w+16) (wl:w<2*E.natDegree+64)
    (nw:w ≠ 2*E.natDegree+32) (ne:w ≠ v) (lt:w<v+32) (nl:v<w+32)
    (nv:v ≠ 2*E.natDegree) (nu:w ≠ 2*E.natDegree)
    (an:a ≠ 0) (bn:b ≠ 0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:AIt a) (pb:AIt b) (pj:AIt j) (pk:AIt k) (pm:AIt m)
    (pn:AIt n) (pc:AIt c) (pd:AIt d) (pg:AIt g) (ph:AIt h)
    (pu:AIt u) (pt:AIt t)
    (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2)
    (AFb y₀ AF7 ALm AQK AeX ANG ATB Am4:F[X])
    (rel:AFb ^ 128*E ^ 2+y₀ ^ 128*R*E+AF7 ^ 128*R ^ 2+
      ALm ^ 128*L*E ^ 2+AQK ^ 128*L*R*E+AeX ^ 128*L*R ^ 2+
      ANG ^ 128*L ^ 2*E ^ 2+ATB ^ 128*L ^ 2*R*E+Am4 ^ 128*L ^ 2*R ^ 2=0):
    AFb=0/\ y₀=0/\ AF7=0/\ ALm=0/\ AQK=0/\ AeX=0/\ ANG=0/\ ATB=0/\ Am4=0:=
  PL 16 7 (by decide) rfl en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0 AFb y₀ AF7 ALm AQK AeX ANG ATB Am4 rel
private theorem QL (q s d7:ℕ) (hs:32<s) (n16:¬ 16∣s)
    (N2:d7=32+s \/(s<64/\ d7=96)):
    Function.Injective (fun j:Fin 9=>
      ![q,q+64,q+32,q+s,q+2*s,q+64+s,q+64+2*s,q+d7,q+32+2*s] j % 128):=by
  have hm:s % 16 ≠ 0:=fun h=>n16 (Nat.dvd_of_mod_eq_zero h)
  rcases N2 with rfl | ⟨hlt,rfl⟩
  . intro i j h;fin_cases i<;>fin_cases j<;>simp at h ⊢<;>omega
  . intro i j h;fin_cases i<;>fin_cases j<;>simp at h ⊢<;>omega
theorem Ibb {E L T R V W a b c d g h u j k:F[X]} {s:ℕ}
    (en:E ≠ 0) (dl:L.natDegree=64) (dt:T.natDegree=32)
    (dv:V.natDegree=E.natDegree+s) (dw:W.natDegree=2*E.natDegree+2*s)
    (hs:32<s) (n16:¬ 16∣s) (h64:a ≠ 0 ->s ≠ 64)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0)
    (dg:g.natDegree=0) (dh:h.natDegree=0)
    (pa:AIt a) (pj:AIt j) (pk:AIt k) (pc:AIt c) (pu:AIt u)
    (ll:L ^ 2=T+j*L+k)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2)
    (AFb y₀ AF7 ALm AQK AeX ANG ATB Am4:F[X])
    (rel:AFb ^ 128*E ^ 2+y₀ ^ 128*R*E+AF7 ^ 128*R ^ 2+
      ALm ^ 128*L*E ^ 2+AQK ^ 128*L*R*E+AeX ^ 128*L*R ^ 2+
      ANG ^ 128*L ^ 2*E ^ 2+ATB ^ 128*L ^ 2*R*E+Am4 ^ 128*L ^ 2*R ^ 2=0):
    AFb=0/\ y₀=0/\ AF7=0/\ ALm=0/\ AQK=0/\ AeX=0/\ ANG=0/\ ATB=0/\ Am4=0:=by
  have ln:=K3 dl (by decide)
  have tn:=K3 dt (by decide)
  have vn:=K3 dv (by omega)
  have wn:=K3 dw (by omega)
  have e2:=pow_ne_zero 2 en
  let Q1:=V*E+b*T*E ^ 2
  let Q2:=W+h*(V*E)+d*L*E ^ 2+g*T*E ^ 2
  let TR:=T*(V*E+a*L*E ^ 2+b*T*E ^ 2)
  have d0:(E ^ 2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E ^ 2).natDegree=2*E.natDegree+64:=by rw [natDegree_mul ln e2,d0,dl];omega
  have d2:(T*E ^ 2).natDegree=2*E.natDegree+32:=by rw [natDegree_mul tn e2,d0,dt];omega
  have dve:(V*E).natDegree=2*E.natDegree+s:=by rw [natDegree_mul vn en,dv];omega
  have dq1:Q1.natDegree=2*E.natDegree+s:=by
    have l:(b*T*E ^ 2).natDegree<=2*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold Q1;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dve
  have q1n:=K3 dq1 (by omega)
  have dq2:Q2.natDegree=2*E.natDegree+2*s:=by
    have l1:(h*(V*E)).natDegree<=2*E.natDegree+s:=natDegree_mul_le.trans (by omega)
    have l2:(d*L*E ^ 2).natDegree<=2*E.natDegree+64:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    have l3:(g*T*E ^ 2).natDegree<=2*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    have h1:(W+h*(V*E)).natDegree=2*E.natDegree+2*s:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dw
    have h2:(W+h*(V*E)+d*L*E ^ 2).natDegree=2*E.natDegree+2*s:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
    unfold Q2;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h2
  have K7:=K3 dq2 (by omega)
  have LL:(L*Q1).natDegree=2*E.natDegree+64+s:=by
    rw [natDegree_mul ln q1n,dl,dq1];omega
  have L5:(L*Q2).natDegree=2*E.natDegree+64+2*s:=by
    rw [natDegree_mul ln K7,dl,dq2];omega
  have L6:(T*Q2).natDegree=2*E.natDegree+32+2*s:=by
    rw [natDegree_mul tn K7,dt,dq2];omega
  obtain ⟨d7,N2,Lg⟩:∃ d7,(d7=32+s \/(s<64/\ d7=96))/\ TR.natDegree=2*E.natDegree+d7:=by
    have Um:(b*T*E ^ 2).natDegree<=2*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    by_cases az:a=0
    . refine ⟨32+s, .inl rfl,?_⟩
      have s1:(V*E+a*L*E ^ 2+b*T*E ^ 2).natDegree=2*E.natDegree+s:=by
        simp only [az,zero_mul,add_zero]
        exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dve
      unfold TR;rw [natDegree_mul tn (K3 s1 (by omega)),dt,s1];omega
    . have hl:(a*L*E ^ 2).natDegree=2*E.natDegree+64:=by
        rw [natDegree_mul (mul_ne_zero az ln) e2,natDegree_mul az ln,da,dl,d0];omega
      have Ud:=h64 az
      by_cases hlt:s<64
      . refine ⟨96, .inr ⟨hlt,rfl⟩,?_⟩
        have s1:(V*E+a*L*E ^ 2).natDegree=2*E.natDegree+64:=
          (natDegree_add_eq_right_of_natDegree_lt (by omega)).trans hl
        have s2:(V*E+a*L*E ^ 2+b*T*E ^ 2).natDegree=2*E.natDegree+64:=
          (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans s1
        unfold TR;rw [natDegree_mul tn (K3 s2 (by omega)),dt,s2];omega
      . refine ⟨32+s, .inl rfl,?_⟩
        have s1:(V*E+a*L*E ^ 2).natDegree=2*E.natDegree+s:=
          (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dve
        have s2:(V*E+a*L*E ^ 2+b*T*E ^ 2).natDegree=2*E.natDegree+s:=
          (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans s1
        unfold TR;rw [natDegree_mul tn (K3 s2 (by omega)),dt,s2];omega
  have pw:=AIt.pow (F:=F)
  let X0:=AFb ^ 128+k*ANG ^ 128;let X1:=ALm ^ 128+j*ANG ^ 128;let X2:=ANG ^ 128
  let Y0:=y₀ ^ 128+k*ATB ^ 128;let Y1:=AQK ^ 128+j*ATB ^ 128;let Y2:=ATB ^ 128
  let Z0:=AF7 ^ 128+k*Am4 ^ 128;let Z1:=AeX ^ 128+j*Am4 ^ 128;let Z2:=Am4 ^ 128
  have px0:AIt X0:=(pw AFb).add (pk.mul (pw ANG))
  have px1:AIt X1:=(pw ALm).add (pj.mul (pw ANG))
  have px2:AIt X2:=pw ANG
  have py0:AIt Y0:=(pw y₀).add (pk.mul (pw ATB))
  have py1:AIt Y1:=(pw AQK).add (pj.mul (pw ATB))
  have py2:AIt Y2:=pw ATB
  have pz0:AIt Z0:=(pw AF7).add (pk.mul (pw Am4))
  have pz1:AIt Z1:=(pw AeX).add (pj.mul (pw Am4))
  have pz2:AIt Z2:=pw Am4
  have q:=MZ
    (((px0.add (pc.mul py0)).add ((pa.mul pk).mul py1)).add (pu.mul pz0))
    (((px1.add (pa.mul py0)).add (((pa.mul pj).add pc).mul py1)).add (pu.mul pz1))
    (((px2.add (pa.mul py1)).add (pc.mul py2)).add (pu.mul pz2))
    py0 pz0 py1 pz1 py2 pz2
    (E ^ 2) (L*E ^ 2) (T*E ^ 2) Q1 Q2 (L*Q1) (L*Q2) TR (T*Q2)
    ⟨e2,K3 d1 (by omega),K3 d2 (by omega),q1n,K7,
      K3 LL (by omega),K3 L5 (by omega),K3 Lg (by omega),K3 L6 (by omega)⟩
    (by rw [d0,d1,d2,dq1,dq2,LL,L5,Lg,L6];exact QL _ s d7 hs n16 N2)
    (by
      unfold Q1 Q2 TR X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2
      rw [ll] at rel;rw [rw0,rv] at rel
      linear_combination rel -a*(AQK ^ 128+j*ATB ^ 128)*E ^ 2*ll)
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩:=q
  simp only [r3,r4,r5,r6,r7,r8,mul_zero,zero_mul,add_zero] at r0 r1 r2
  dsimp only [X0,X1,X2,Y0,Y1,Y2,Z0,Z1,Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only [r2,r7,r8,mul_zero,add_zero] at r0 r1 r3 r4 r5 r6
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r4,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r7,eq_zero_of_pow_eq_zero r8⟩
private theorem Q9 (q v w:ℕ) (vp:0<v) (vl:v<32) (vw:v<w) (wl:w<64)
    (nw:w ≠ 32) (lt:w<v+32):
    Function.Injective (fun j:Fin 9=>
      ![q,q+64,q+32,q+v,q+64+v,q+96,q+w,q+64+w,q+32+w] j % 128):=by
  intro i j h;fin_cases i<;>fin_cases j<;>simp at h ⊢<;>omega
theorem OZk {E L T R V W N a c d g h u j k m n t:F[X]} {v w:ℕ}
    (en:E ≠ 0) (dl:L.natDegree=64) (dt:T.natDegree=32)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree<=16) (vp:0<v) (vl:v<32) (vw:v<w) (wl:w<64)
    (nw:w ≠ 32) (lt:w<v+32) (an:a ≠ 0)
    (da:a.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0) (dh:h.natDegree=0)
    (pa:AIt a) (pj:AIt j) (pk:AIt k) (pm:AIt m) (pn:AIt n)
    (pc:AIt c) (pd:AIt d) (pg:AIt g) (ph:AIt h) (pu:AIt u) (pt:AIt t)
    (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t)
    (rv:R=V+(a*L+c)*E)
    (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2)
    (AFb y₀ AF7 ALm AQK AeX ANG ATB Am4:F[X])
    (rel:AFb ^ 128*E ^ 2+y₀ ^ 128*R*E+AF7 ^ 128*R ^ 2+
      ALm ^ 128*L*E ^ 2+AQK ^ 128*L*R*E+AeX ^ 128*L*R ^ 2+
      ANG ^ 128*L ^ 2*E ^ 2+ATB ^ 128*L ^ 2*R*E+Am4 ^ 128*L ^ 2*R ^ 2=0):
    AFb=0/\ y₀=0/\ AF7=0/\ ALm=0/\ AQK=0/\ AeX=0/\ ANG=0/\ ATB=0/\ Am4=0:=by
  have ln:=K3 dl (by decide)
  have tn:=K3 dt (by decide)
  have vn:=K3 dv (by omega)
  have wn:=K3 dw (by omega)
  have e2:=pow_ne_zero 2 en
  let Q1:=V*E
  let TR:=a*L*T*E ^ 2+T*(V*E)
  let Q2:=W+h*(V*E)
  let K8:=a*(L*Q2) -g*T*(V*E)
  let K9:=a*(T*Q2+g*N*E ^ 2) -d*T*(V*E)
  have d0:(E ^ 2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E ^ 2).natDegree=2*E.natDegree+64:=by rw [natDegree_mul ln e2,d0,dl];omega
  have d2:(T*E ^ 2).natDegree=2*E.natDegree+32:=by rw [natDegree_mul tn e2,d0,dt];omega
  have dq1:Q1.natDegree=2*E.natDegree+v:=by unfold Q1;rw [natDegree_mul vn en,dv];omega
  have MM:(V*E).natDegree=2*E.natDegree+v:=dq1
  have q1n:=K3 dq1 (by omega)
  have LL:(L*Q1).natDegree=2*E.natDegree+64+v:=by rw [natDegree_mul ln q1n,dl,dq1];omega
  have Lg:TR.natDegree=2*E.natDegree+96:=by
    have h1:(a*L*T*E ^ 2).natDegree=2*E.natDegree+96:=by
      rw [natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn,natDegree_mul an ln,da,dl,dt,d0];omega
    have h2:(T*(V*E)).natDegree=2*E.natDegree+32+v:=by
      rw [natDegree_mul tn q1n,dt,dq1];omega
    unfold TR;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have dq2:Q2.natDegree=2*E.natDegree+w:=by
    have l:(h*(V*E)).natDegree<=2*E.natDegree+v:=natDegree_mul_le.trans (by omega)
    unfold Q2;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dw
  have K7:=K3 dq2 (by omega)
  have L5:K8.natDegree=2*E.natDegree+64+w:=by
    have h1:(a*(L*Q2)).natDegree=2*E.natDegree+64+w:=by
      rw [natDegree_mul an (mul_ne_zero ln K7),natDegree_mul ln K7,da,dl,dq2];omega
    have h2:(g*T*(V*E)).natDegree<=2*E.natDegree+32+v:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [dg,dt,MM];omega))
    unfold K8;exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h1
  have L6:K9.natDegree=2*E.natDegree+32+w:=by
    have h1:(T*Q2).natDegree=2*E.natDegree+32+w:=by rw [natDegree_mul tn K7,dt,dq2];omega
    have l1:(g*N*E ^ 2).natDegree<=2*E.natDegree+16:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [dg,d0];omega))
    have s1:(T*Q2+g*N*E ^ 2).natDegree=2*E.natDegree+32+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
    have h2:(a*(T*Q2+g*N*E ^ 2)).natDegree=2*E.natDegree+32+w:=by
      rw [natDegree_mul an (K3 s1 (by omega)),da,s1];omega
    have l2:(d*T*(V*E)).natDegree<=2*E.natDegree+32+v:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [dd,dt,MM];omega))
    unfold K9;exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h2
  have pw:=AIt.pow (F:=F)
  let X0:=AFb ^ 128+k*ANG ^ 128;let X1:=ALm ^ 128+j*ANG ^ 128;let X2:=ANG ^ 128
  let Y0:=y₀ ^ 128+k*ATB ^ 128;let Y1:=AQK ^ 128+j*ATB ^ 128;let Y2:=ATB ^ 128
  let Z0:=AF7 ^ 128+k*Am4 ^ 128;let Z1:=AeX ^ 128+j*Am4 ^ 128;let Z2:=Am4 ^ 128
  have px0:AIt X0:=(pw AFb).add (pk.mul (pw ANG))
  have px1:AIt X1:=(pw ALm).add (pj.mul (pw ANG))
  have px2:AIt X2:=pw ANG
  have py0:AIt Y0:=(pw y₀).add (pk.mul (pw ATB))
  have py1:AIt Y1:=(pw AQK).add (pj.mul (pw ATB))
  have py2:AIt Y2:=pw ATB
  have pz0:AIt Z0:=(pw AF7).add (pk.mul (pw Am4))
  have pz1:AIt Z1:=(pw AeX).add (pj.mul (pw Am4))
  have pz2:AIt Z2:=pw Am4
  have q:=MZ
    (pa.mul (((px0.add (pc.mul py0)).add (pu.mul pz0)).add
      ((pk.mul ((pa.mul py1).add (pd.mul pz1))).add (pt.mul (pg.mul pz2)))))
    (pa.mul (((px1.add ((pa.mul py0).add (pd.mul pz0))).add ((pc.mul py1).add (pu.mul pz1))).add
      ((pj.mul ((pa.mul py1).add (pd.mul pz1))).add (pn.mul (pg.mul pz2)))))
    (pa.mul (((px2.add (pg.mul pz0)).add ((pa.mul py1).add (pd.mul pz1))).add
      (((pc.mul py2).add (pu.mul pz2)).add (pm.mul (pg.mul pz2)))))
    (pa.mul py0) (pa.mul py1) ((pa.mul py2).add ((pg.mul pz1).add (pd.mul pz2)))
    (pa.mul pz0) pz1 pz2
    (E ^ 2) (L*E ^ 2) (T*E ^ 2) Q1 (L*Q1) TR Q2 K8 K9
    ⟨e2,K3 d1 (by omega),K3 d2 (by omega),q1n,K3 LL (by omega),
      K3 Lg (by omega),K7,K3 L5 (by omega),K3 L6 (by omega)⟩
    (by rw [d0,d1,d2,dq1,LL,Lg,dq2,L5,L6];exact Q9 _ v w vp vl vw wl nw lt)
    (by
      unfold Q1 TR Q2 K8 K9 X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2
      rw [ll] at rel;rw [rw0,rv] at rel
      linear_combination a*(rel -(a*(AQK ^ 128+j*ATB ^ 128)+d*(AeX ^ 128+j*Am4 ^ 128))*E ^ 2*ll -
        g*Am4 ^ 128*E ^ 2*tt))
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩:=q
  simp only [an,mul_eq_zero,false_or] at r0 r1 r2 r3 r4 r6
  simp only [r7,r8,mul_zero,zero_mul,add_zero] at r5
  simp only [an,mul_eq_zero,false_or] at r5
  simp only [r3,r4,r5,r6,r7,r8,mul_zero,zero_mul,add_zero] at r0 r1 r2
  dsimp only [X0,X1,X2,Y0,Y1,Y2,Z0,Z1,Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only [r2,r5,r8,mul_zero,add_zero] at r0 r1 r3 r4 r6 r7
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r8⟩
private theorem Q8 (q v w:ℕ) (vp:16<=v) (vl:v<32) (vw:v<w) (wl:w<64)
    (nw:w ≠ 32) (lt:w<v+32):
    Function.Injective (fun j:Fin 9=>
      ![q,q+64,q+32,q+v,q+96,q+32+v,q+w,q+64+w,q+64+v] j % 128):=by
  intro i j h;fin_cases i<;>fin_cases j<;>simp at h ⊢<;>omega
theorem OZj {E L T R V W N b c d g h u j k m n t:F[X]} {v w:ℕ}
    (en:E ≠ 0) (dl:L.natDegree=64) (dt:T.natDegree=32)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree<=16) (vp:16<=v) (vl:v<32) (vw:v<w) (wl:w<64)
    (nw:w ≠ 32) (lt:w<v+32) (bn:b ≠ 0) (Py:d ≠ 0)
    (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0) (dh:h.natDegree=0)
    (pb:AIt b) (pj:AIt j) (pk:AIt k) (pm:AIt m) (pn:AIt n)
    (pc:AIt c) (pd:AIt d) (pg:AIt g) (ph:AIt h) (pu:AIt u) (pt:AIt t)
    (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t)
    (rv:R=V+(b*T+c)*E)
    (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2)
    (AFb y₀ AF7 ALm AQK AeX ANG ATB Am4:F[X])
    (rel:AFb ^ 128*E ^ 2+y₀ ^ 128*R*E+AF7 ^ 128*R ^ 2+
      ALm ^ 128*L*E ^ 2+AQK ^ 128*L*R*E+AeX ^ 128*L*R ^ 2+
      ANG ^ 128*L ^ 2*E ^ 2+ATB ^ 128*L ^ 2*R*E+Am4 ^ 128*L ^ 2*R ^ 2=0):
    AFb=0/\ y₀=0/\ AF7=0/\ ALm=0/\ AQK=0/\ AeX=0/\ ANG=0/\ ATB=0/\ Am4=0:=by
  have ln:=K3 dl (by decide)
  have tn:=K3 dt (by decide)
  have vn:=K3 dv (by omega)
  have wn:=K3 dw (by omega)
  have e2:=pow_ne_zero 2 en
  let Q1:=V*E
  let LR:=b*L*T*E ^ 2+L*(V*E)
  let M9:=T*(V*E)+b*N*E ^ 2
  let Q2:=W+h*(V*E)
  let K8:=b*(L*Q2) -g*L*(V*E)
  let K9:=b*(T*Q2+g*N*E ^ 2) -d*L*(V*E)
  have d0:(E ^ 2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E ^ 2).natDegree=2*E.natDegree+64:=by rw [natDegree_mul ln e2,d0,dl];omega
  have d2:(T*E ^ 2).natDegree=2*E.natDegree+32:=by rw [natDegree_mul tn e2,d0,dt];omega
  have dq1:Q1.natDegree=2*E.natDegree+v:=by unfold Q1;rw [natDegree_mul vn en,dv];omega
  have MM:(V*E).natDegree=2*E.natDegree+v:=dq1
  have q1n:=K3 dq1 (by omega)
  have Pq:LR.natDegree=2*E.natDegree+96:=by
    have h1:(b*L*T*E ^ 2).natDegree=2*E.natDegree+96:=by
      rw [natDegree_mul (mul_ne_zero (mul_ne_zero bn ln) tn) e2,
        natDegree_mul (mul_ne_zero bn ln) tn,natDegree_mul bn ln,db,dl,dt,d0];omega
    have h2:(L*(V*E)).natDegree=2*E.natDegree+64+v:=by
      rw [natDegree_mul ln q1n,dl,dq1];omega
    unfold LR;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have Pe:M9.natDegree=2*E.natDegree+32+v:=by
    have h1:(T*(V*E)).natDegree=2*E.natDegree+32+v:=by rw [natDegree_mul tn q1n,dt,dq1];omega
    have l1:(b*N*E ^ 2).natDegree<=2*E.natDegree+16:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [db,d0];omega))
    unfold M9;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have dq2:Q2.natDegree=2*E.natDegree+w:=by
    have l:(h*(V*E)).natDegree<=2*E.natDegree+v:=natDegree_mul_le.trans (by omega)
    unfold Q2;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dw
  have K7:=K3 dq2 (by omega)
  have L5:K8.natDegree=2*E.natDegree+64+w:=by
    have h1:(b*(L*Q2)).natDegree=2*E.natDegree+64+w:=by
      rw [natDegree_mul bn (mul_ne_zero ln K7),natDegree_mul ln K7,db,dl,dq2];omega
    have h2:(g*L*(V*E)).natDegree<=2*E.natDegree+64+v:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [dg,dl,MM];omega))
    unfold K8;exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h1
  have L6:K9.natDegree=2*E.natDegree+64+v:=by
    have h1:(b*(T*Q2+g*N*E ^ 2)).natDegree<=2*E.natDegree+32+w:=by
      have s1:(T*Q2).natDegree=2*E.natDegree+32+w:=by rw [natDegree_mul tn K7,dt,dq2];omega
      have s2:(g*N*E ^ 2).natDegree<=2*E.natDegree+16:=
        natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [dg,d0];omega))
      exact natDegree_mul_le.trans (by have:=natDegree_add_le (T*Q2) (g*N*E ^ 2);omega)
    have h2:(d*L*(V*E)).natDegree=2*E.natDegree+64+v:=by
      rw [natDegree_mul (mul_ne_zero Py ln) q1n,natDegree_mul Py ln,dd,dl,dq1];omega
    unfold K9;exact (natDegree_sub_eq_right_of_natDegree_lt (by omega)).trans h2
  have pw:=AIt.pow (F:=F)
  let X0:=AFb ^ 128+k*ANG ^ 128;let X1:=ALm ^ 128+j*ANG ^ 128;let X2:=ANG ^ 128
  let Y0:=y₀ ^ 128+k*ATB ^ 128;let Y1:=AQK ^ 128+j*ATB ^ 128;let Y2:=ATB ^ 128
  let Z0:=AF7 ^ 128+k*Am4 ^ 128;let Z1:=AeX ^ 128+j*Am4 ^ 128;let Z2:=Am4 ^ 128
  have px0:AIt X0:=(pw AFb).add (pk.mul (pw ANG))
  have px1:AIt X1:=(pw ALm).add (pj.mul (pw ANG))
  have px2:AIt X2:=pw ANG
  have py0:AIt Y0:=(pw y₀).add (pk.mul (pw ATB))
  have py1:AIt Y1:=(pw AQK).add (pj.mul (pw ATB))
  have py2:AIt Y2:=pw ATB
  have pz0:AIt Z0:=(pw AF7).add (pk.mul (pw Am4))
  have pz1:AIt Z1:=(pw AeX).add (pj.mul (pw Am4))
  have pz2:AIt Z2:=pw Am4
  have q:=MZ
    (pb.mul (((px0.add (pc.mul py0)).add (pu.mul pz0)).add
      ((pk.mul (pd.mul pz1)).add (pt.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pb.mul (((px1.add (pd.mul pz0)).add ((pc.mul py1).add (pu.mul pz1))).add
      ((pj.mul (pd.mul pz1)).add (pn.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pb.mul (((px2.add ((pb.mul py0).add (pg.mul pz0))).add (pd.mul pz1)).add
      (((pc.mul py2).add (pu.mul pz2)).add (pm.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pb.mul py0) ((pb.mul py1).add ((pg.mul pz1).add (pd.mul pz2))) (pb.mul py2)
    (pb.mul pz0) pz1 pz2
    (E ^ 2) (L*E ^ 2) (T*E ^ 2) Q1 LR M9 Q2 K8 K9
    ⟨e2,K3 d1 (by omega),K3 d2 (by omega),q1n,K3 Pq (by omega),
      K3 Pe (by omega),K7,K3 L5 (by omega),K3 L6 (by omega)⟩
    (by rw [d0,d1,d2,dq1,Pq,Pe,dq2,L5,L6];exact Q8 _ v w vp vl vw wl nw lt)
    (by
      unfold Q1 LR M9 Q2 K8 K9 X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2
      rw [ll] at rel;rw [rw0,rv] at rel
      linear_combination b*(rel -d*(AeX ^ 128+j*Am4 ^ 128)*E ^ 2*ll -
        (b*ATB ^ 128+g*Am4 ^ 128)*E ^ 2*tt))
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩:=q
  simp only [bn,mul_eq_zero,false_or] at r0 r1 r2 r3 r5 r6
  simp only [r7,r8,mul_zero,zero_mul,add_zero] at r4
  simp only [bn,mul_eq_zero,false_or] at r4
  simp only [r3,r4,r5,r6,r7,r8,mul_zero,zero_mul,add_zero] at r0 r1 r2
  dsimp only [X0,X1,X2,Y0,Y1,Y2,Z0,Z1,Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only [r2,r5,r8,mul_zero,add_zero] at r0 r1 r3 r4 r6 r7
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r8⟩
theorem HUy [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0)
    (hi:p.natDegree<e.natDegree+32)
    (AYq:p.natDegree ≠ e.natDegree+4) (Aa6:p.natDegree ≠ e.natDegree+8)
    (Ls:p.natDegree ≠ e.natDegree+16)
    (XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X])
    (rel:let L:=linear η ZN;let r:=e*linear η AHY+p
      XY ^ 128*e ^ 2+AVr ^ 128*r*e+AF5 ^ 128*r ^ 2+
      jS ^ 128*L*e ^ 2+AZK ^ 128*L*r*e+c₁ ^ 128*L*r ^ 2+
      jO ^ 128*L ^ 2*e ^ 2+Ahd ^ 128*L ^ 2*r*e+c₂ ^ 128*L ^ 2*r ^ 2=0):
    XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\ jO=0/\ Ahd=0/\ c₂=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=EG8 η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,_⟩:=Hq
  let L:=linear η ZN;let R:=e*linear η AHY+p
  have dl:L.natDegree=64:=udv η ZN 6 unQ.1 unQ.2
  let V:=e*ALt+p;let W:=e ^ 2*W₀+p ^ 2 -h*p*e
  let v:=max 16 (p.natDegree -e.natDegree)
  let w:=max 8 (2*p.natDegree -2*e.natDegree)
  have dv:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul en (K3 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree<e.natDegree+16
    . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    . rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (K3 dw0 (by decide))
    rw [natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e ^ 2*W₀+p ^ 2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+4
      . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      . rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;unfold w at*
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw [rr];ring
  have rw0:R ^ 2=W+h*(V*e)+(d*L+g*T+u)*e ^ 2:=by
    unfold R W V L;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  exact LLB en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
private def Lx {K:Type} [Field K] (h AQi AzK CFP Cfy:K):=
  ((AQi ^ 2+h ^ 2*AzK) ^ 2+h ^ 6*CFP) ^ 2+h ^ 14*Cfy
private theorem Rh:
    Lx BdG (pI Brv 0) (pI Brv 1) (pI Brv 2) (pI Brv 3) ≠ 0:=by
  decide+kernel
private theorem SE (h AFb ALm ANG:F):
    Lx h (h*AFb) (AFb ^ 2+h*ALm) (ALm ^ 2+h*ANG) (ANG ^ 2)=0:=by
  unfold Lx
  have h1:(h*AFb) ^ 2+h ^ 2*(AFb ^ 2+h*ALm)=h ^ 3*ALm:=by
    rw [mul_pow,mul_add, <-add_assoc,CharTwo.add_self_eq_zero];ring
  have h2:(h ^ 3*ALm) ^ 2+h ^ 6*(ALm ^ 2+h*ANG)=h ^ 7*ANG:=by
    rw [mul_pow, <-pow_mul,show 3*2=6 by decide,mul_add, <-add_assoc,CharTwo.add_self_eq_zero];ring
  rw [h1,h2,mul_pow, <-pow_mul,show 7*2=14 by decide,CharTwo.add_self_eq_zero]
private theorem S0 (η:BF64→+*F) (A:F[X]) (da:A.natDegree<=4):
    0<(linear η Brv+A ^ 2 -C (η BdG)*A).natDegree:=by
  by_contra! lo
  have step (n:ℕ):η (pI Brv n)=(A ^ 2).coeff (2 ^ n)+η BdG*A.coeff (2 ^ n):=by
    have hi:=coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0<2 ^ n by positivity))
    rw [coeff_sub,coeff_add,uek,coeff_C_mul] at hi
    have t:=eq_sub_of_add_eq (sub_eq_zero.mp hi)
    rw [t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  have no:=(map_ne_zero η).mpr Rh
  simp only [Lx,map_add,map_mul,map_pow,step,EgX] at no
  apply no
  norm_num [coeff_eq_zero_of_natDegree_lt (da.trans_lt (show 4<8 by decide))]
  exact SE _ _ _ _
private theorem P5 (η:BF64→+*F) {e p:F[X]} (he:0<e.natDegree)
    (dp:p.natDegree<=e.natDegree+4):
    2*e.natDegree<(e ^ 2*linear η Brv+p ^ 2 -C (η BdG)*p*e).natDegree:=by
  obtain ⟨A,B,bl,ef⟩:=Dgq e p he
  have en:e ≠ 0:=by intro z;rw [z,natDegree_zero] at he;omega
  have da:=GBx A B e p _ en dp bl.le ef
  have o:=S0 η A da
  have nz:linear η Brv+A ^ 2 -C (η BdG)*A ≠ 0:=by
    intro z;rw [z,natDegree_zero] at o;omega
  have h:=natDegree_mul (pow_ne_zero 2 en) nz
  rw [natDegree_pow] at h
  have t:(B ^ 2 -C (η BdG)*B*e).natDegree<=2*e.natDegree:=by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_pow]
    exact max_le (by omega)
      (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
  have eq':e ^ 2*linear η Brv+p ^ 2 -C (η BdG)*p*e=
      e ^ 2*(linear η Brv+A ^ 2 -C (η BdG)*A)+(B ^ 2 -C (η BdG)*B*e):=by
    rw [<-ef,add_pow_char _ _ 2];ring
  rw [eq',natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
theorem LLA [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0)
    (lo:16384<max (128*e.natDegree+64) (128*p.natDegree))
    (O1:p.natDegree=e.natDegree+4)
    (XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X])
    (rel:let L:=linear η ZN;let r:=e*linear η AHY+p
      XY ^ 128*e ^ 2+AVr ^ 128*r*e+AF5 ^ 128*r ^ 2+
      jS ^ 128*L*e ^ 2+AZK ^ 128*L*r*e+c₁ ^ 128*L*r ^ 2+
      jO ^ 128*L ^ 2*e ^ 2+Ahd ^ 128*L ^ 2*r*e+c₂ ^ 128*L ^ 2*r ^ 2=0):
    XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\ jO=0/\ Ahd=0/\ c₂=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=EG8 η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,_,_,AQi,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq
  let L:=linear η ZN;let R:=e*linear η AHY+p
  have dl:L.natDegree=64:=udv η ZN 6 unQ.1 unQ.2
  let V:=e*ALt+p;let W:=e ^ 2*W₀+p ^ 2 -h*p*e
  have nz:ALt ≠ 0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+16:=by
    have k:=natDegree_mul en nz;unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have he:0<e.natDegree:=by omega
  have wlo:2*e.natDegree<W.natDegree:=by
    unfold W;rw [AQi,h₀];exact P5 η he O1.le
  have Uc:W.natDegree<=2*e.natDegree+8:=by
    have a1:(e ^ 2*W₀).natDegree<=2*e.natDegree+8:=
      natDegree_mul_le.trans (by rw [natDegree_pow];omega)
    have a2:(p ^ 2).natDegree<=2*e.natDegree+8:=by rw [natDegree_pow];omega
    have a3:(h*p*e).natDegree<=2*e.natDegree+8:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold W
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le a1 a2)) a3)
  let w:=W.natDegree -2*e.natDegree
  have dw:W.natDegree=2*e.natDegree+w:=by unfold w;omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw [rr];ring
  have rw0:R ^ 2=W+h*(V*e)+(d*L+g*T+u)*e ^ 2:=by
    unfold R W V L;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  exact LLB en dl dt dv dw dn (by decide) (by decide)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
theorem GSj [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0)
    {s:ℕ} (dp:p.natDegree=e.natDegree+s) (hs:32<s) (n16:¬ 16∣s)
    (XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X])
    (rel:let L:=linear η ZN;let r:=e*linear η AHY+p
      XY ^ 128*e ^ 2+AVr ^ 128*r*e+AF5 ^ 128*r ^ 2+
      jS ^ 128*L*e ^ 2+AZK ^ 128*L*r*e+c₁ ^ 128*L*r ^ 2+
      jO ^ 128*L ^ 2*e ^ 2+Ahd ^ 128*L ^ 2*r*e+c₂ ^ 128*L ^ 2*r ^ 2=0):
    XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\ jO=0/\ Ahd=0/\ c₂=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=EG8 η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,_⟩:=Hq
  let L:=linear η ZN;let R:=e*linear η AHY+p
  have dl:L.natDegree=64:=udv η ZN 6 unQ.1 unQ.2
  let V:=e*ALt+p;let W:=e ^ 2*W₀+p ^ 2 -h*p*e
  have dv:V.natDegree=e.natDegree+s:=by
    have j:=natDegree_mul en (K3 dv0 (by decide))
    unfold V;rw [natDegree_add_eq_right_of_natDegree_lt (by omega),dp]
  have dw:W.natDegree=2*e.natDegree+2*s:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (K3 dw0 (by decide))
    rw [natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e ^ 2*W₀+p ^ 2).natDegree=2*e.natDegree+2*s:=by
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact x
  have rv:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw [rr];ring
  have rw0:R ^ 2=W+h*(V*e)+(d*L+g*T+u)*e ^ 2:=by
    unfold R W V L;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  exact Ibb en dl dt dv dw hs n16 (fun _ h64=>n16 ⟨4,h64⟩) da db dd dg dh
    pa pj pk pc pu ll rv rw0 XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
theorem Iba [IsAlgClosed F] (η:BF64→+*F) {e p p1:F[X]} (α:F) (en:e ≠ 0)
    (hp:p=C α*linear η ZN*e+p1)
    {s1:ℕ} (dp1:p1.natDegree=e.natDegree+s1) (hs1:32<s1) (hl1:s1<64) (n16:¬ 16∣s1)
    (XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X])
    (rel:let L:=linear η ZN;let r:=e*linear η AHY+p
      XY ^ 128*e ^ 2+AVr ^ 128*r*e+AF5 ^ 128*r ^ 2+
      jS ^ 128*L*e ^ 2+AZK ^ 128*L*r*e+c₁ ^ 128*L*r ^ 2+
      jO ^ 128*L ^ 2*e ^ 2+Ahd ^ 128*L ^ 2*r*e+c₂ ^ 128*L ^ 2*r ^ 2=0):
    XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\ jO=0/\ Ahd=0/\ c₂=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=EG8 η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,_,_,_,_,_,_,ej,_⟩:=Hq
  let L:=linear η ZN;let R:=e*linear η AHY+p
  have dl:L.natDegree=64:=udv η ZN 6 unQ.1 unQ.2
  let a':=a+C α;let d':=d+(C α) ^ 2*j;let g':=g+(C α) ^ 2;let u':=u+(C α) ^ 2*k
  let V:=e*ALt+p1;let W:=e ^ 2*W₀+p1 ^ 2 -h*p1*e
  have LC:a'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [da,natDegree_C];omega))
  have Uh:((C α) ^ 2).natDegree=0:=by rw [<-map_pow,natDegree_C]
  have dj:j.natDegree=0:=by rw [ej];exact natDegree_C _
  have dd':d'.natDegree=0:=by
    have:((C α) ^ 2*j).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
    exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by omega))
  have dg':g'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by omega))
  have LI:AIt a':=pa.add (CHC α)
  have LP:AIt ((C α) ^ 2):=by rw [pow_two];exact (CHC α).mul (CHC α)
  have pu':AIt u':=pu.add (LP.mul pk)
  have dv:V.natDegree=e.natDegree+s1:=by
    have j0:=natDegree_mul en (K3 dv0 (by decide))
    unfold V;rw [natDegree_add_eq_right_of_natDegree_lt (by omega),dp1]
  have dw:W.natDegree=2*e.natDegree+2*s1:=by
    have j0:=natDegree_mul (pow_ne_zero 2 en) (K3 dw0 (by decide))
    rw [natDegree_pow] at j0
    have d0:=natDegree_pow p1 2
    have low:=(natDegree_mul_le (p:=h*p1) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e ^ 2*W₀+p1 ^ 2).natDegree=2*e.natDegree+2*s1:=by
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact x
  have rv:R=V+(a'*L+b*T+c)*e:=by
    unfold R V L a';rw [hp,rr];ring
  have rw0:R ^ 2=W+h*(V*e)+(d'*L+g'*T+u')*e ^ 2:=by
    unfold R W V L d' g' u'
    rw [hp,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,ss,ll]
    ring
  exact Ibb en dl dt dv dw hs1 n16 (fun _ h64=>by omega) LC db dd' dg' dh
    LI pj pk pc pu' ll rv rw0 XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
theorem LEn [IsAlgClosed F] {e r1 L:F[X]} (α:F)
    (ind:∀ XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X],
      XY ^ 128*e ^ 2+AVr ^ 128*r1*e+AF5 ^ 128*r1 ^ 2+
      jS ^ 128*L*e ^ 2+AZK ^ 128*L*r1*e+c₁ ^ 128*L*r1 ^ 2+
      jO ^ 128*L ^ 2*e ^ 2+Ahd ^ 128*L ^ 2*r1*e+c₂ ^ 128*L ^ 2*r1 ^ 2=0 ->
      XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\ jO=0/\ Ahd=0/\ c₂=0):
    let r:=r1+C α*Polynomial.X ^ 128*e
    ∀ XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X],
      XY ^ 128*e ^ 2+AVr ^ 128*r*e+AF5 ^ 128*r ^ 2+
      jS ^ 128*L*e ^ 2+AZK ^ 128*L*r*e+c₁ ^ 128*L*r ^ 2+
      jO ^ 128*L ^ 2*e ^ 2+Ahd ^ 128*L ^ 2*r*e+c₂ ^ 128*L ^ 2*r ^ 2=0 ->
      XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\ jO=0/\ Ahd=0/\ c₂=0:=by
  obtain ⟨β,hβ⟩:=IsAlgClosed.exists_pow_nat_eq α (n:=128) (by decide)
  let t:F[X]:=C β*Polynomial.X
  have ht:t ^ 128=C α*Polynomial.X ^ 128:=by
    unfold t;rw [mul_pow, <-map_pow,hβ]
  intro r XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
  have BnX (u v w:F[X]):(u+v*t+w*t ^ 2) ^ 128=u ^ 128+v ^ 128*t ^ 128+w ^ 128*(t ^ 128) ^ 2:=by
    have hp2:(t ^ 2) ^ 128=(t ^ 128) ^ 2:=by rw [<-pow_mul,mul_comm,pow_mul]
    rw [show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
      show (2:ℕ) ^ 7=128 by decide,mul_pow v t,mul_pow w (t ^ 2),hp2]
  have EOW:(XY+AVr*t+AF5*t ^ 2) ^ 128*e ^ 2+AVr ^ 128*r1*e+AF5 ^ 128*r1 ^ 2+
      (jS+AZK*t+c₁*t ^ 2) ^ 128*L*e ^ 2+AZK ^ 128*L*r1*e+c₁ ^ 128*L*r1 ^ 2+
      (jO+Ahd*t+c₂*t ^ 2) ^ 128*L ^ 2*e ^ 2+Ahd ^ 128*L ^ 2*r1*e+c₂ ^ 128*L ^ 2*r1 ^ 2=0:=by
    rw [BnX,BnX,BnX,ht]
    have rr:r=r1+C α*Polynomial.X ^ 128*e:=rfl
    have rr2:r ^ 2=r1 ^ 2+(C α*Polynomial.X ^ 128) ^ 2*e ^ 2:=by
      rw [rr,add_pow_char _ _ 2,mul_pow]
    rw [rr,rr2] at rel;linear_combination rel
  obtain ⟨h0,rfl,rfl,h1,rfl,rfl,h2,rfl,rfl⟩:=ind _ _ _ _ _ _ _ _ _ EOW
  simp only [zero_mul,add_zero] at h0 h1 h2
  exact ⟨h0,rfl,rfl,h1,rfl,rfl,h2,rfl,rfl⟩
private theorem Q0:CMZ*Cxx+Bmg*Ccv ≠ 0:=by decide+kernel
private theorem Qn:pI BMK 4*Ccv+CMZ*pI B5A 4 ≠ 0:=by decide+kernel
private theorem Qv:pI BMK 4*Cxx+Bmg*pI B5A 4 ≠ 0:=by decide+kernel
private theorem Q3:Gbm*Ccv ^ 2+CMZ ^ 2*Fol ≠ 0:=by decide+kernel
theorem LH1 [IsAlgClosed F] (η:BF64→+*F) {e p Q:F[X]} (α:F) (en:e ≠ 0)
    (hp:p=C α*linear η BXP*e+Q)
    {s':ℕ} (dq:Q.natDegree=e.natDegree+s')
    (ATR:(32<s'/\ s'<64/\ ¬ 16∣s') \/(8<s'/\ s'<32/\ ¬ 4∣s'))
    (XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X])
    (rel:let L:=linear η ZN;let r:=e*linear η AHY+p
      XY ^ 128*e ^ 2+AVr ^ 128*r*e+AF5 ^ 128*r ^ 2+
      jS ^ 128*L*e ^ 2+AZK ^ 128*L*r*e+c₁ ^ 128*L*r ^ 2+
      jO ^ 128*L ^ 2*e ^ 2+Ahd ^ 128*L ^ 2*r*e+c₂ ^ 128*L ^ 2*r ^ 2=0):
    XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\ jO=0/\ Ahd=0/\ c₂=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=EG8 η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η ZN;let R:=e*linear η AHY+p
  have dl:L.natDegree=64:=udv η ZN 6 unQ.1 unQ.2
  have T7:linear η BXP=linear η B5A+C (η Ccv)*L+C (η Cxx)*T+Polynomial.X ^ 128:=by
    let σ:BF64→+*F[X]:=C.comp η
    change ucw.leval σ BXP Polynomial.X=_
    rw [Re,ucw.Agc,ucw.Agc,ucw.Agc,ucw.A4J,ucw.A4J,ucw.BXK]
    simp [L,eT,linear,ucw.leval,σ]
  have Tf:(linear η BXP) ^ 2=linear η EYI+C (η FHd)*ALt+
      C (η Fol)*L+C (η Ikt)*T+(linear η Iku) ^ 128:=by
    let σ:BF64→+*F[X]:=C.comp η
    change (ucw.leval σ BXP Polynomial.X) ^ 2=_
    rw [<-ucw.lsq,SS,ucw.Agc,ucw.Agc,ucw.Agc,ucw.Agc,
      ucw.A4J,ucw.A4J,ucw.A4J,ucw.BXK]
    simp [L,eT,eV,linear,σ]
  let a':=a+C α*C (η Ccv)
  let b':=b+C α*C (η Cxx)
  let c':=c+C α*Polynomial.X ^ 128
  let d':=d+(C α) ^ 2*C (η Fol)
  let g':=g+(C α) ^ 2*C (η Ikt)
  let u':=u+(C α) ^ 2*(linear η Iku) ^ 128
  let K5:=ALt+C α*linear η B5A
  let V:=e*K5+Q
  let W:=e ^ 2*(W₀+(C α) ^ 2*linear η EYI+(C α) ^ 2*C (η FHd)*ALt -
    h*C α*linear η B5A)+Q ^ 2 -h*Q*e
  have LC:a'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [da, <-map_mul,natDegree_C];omega))
  have db':b'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [db, <-map_mul,natDegree_C];omega))
  have dd':d'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [dd, <-map_pow, <-map_mul,natDegree_C];omega))
  have dg':g'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [dg, <-map_pow, <-map_mul,natDegree_C];omega))
  have LI:AIt a':=pa.add ((CHC α).mul (CHC _))
  have pb':AIt b':=pb.add ((CHC α).mul (CHC _))
  have pc':AIt c':=pc.add ((CHC α).mul ⟨Polynomial.X,rfl⟩)
  have LP:AIt ((C α) ^ 2):=by rw [pow_two];exact (CHC α).mul (CHC α)
  have pd':AIt d':=pd.add (LP.mul (CHC _))
  have pg':AIt g':=pg.add (LP.mul (CHC _))
  have pu':AIt u':=pu.add (LP.mul ⟨_,rfl⟩)
  have Po:(linear η B5A).natDegree<=16:=ujC η B5A 4 (by decide)
  have M5:K5.natDegree<=16:=(natDegree_add_le _ _).trans (max_le dv0.le ((natDegree_C_mul_le _ _).trans Po))
  have UD:(linear η EYI).natDegree<=8:=ujC η EYI 3 (by decide)
  have Ug:(W₀+(C α) ^ 2*linear η EYI+(C α) ^ 2*C (η FHd)*ALt -
      h*C α*linear η B5A).natDegree<=16:=by
    have h1:((C α) ^ 2*linear η EYI).natDegree<=8:=by rw [<-map_pow];exact (natDegree_C_mul_le _ _).trans UD
    have h2:((C α) ^ 2*C (η FHd)*ALt).natDegree<=16:=by
      rw [<-map_pow, <-map_mul];exact (natDegree_C_mul_le _ _).trans dv0.le
    have h3:(h*C α*linear η B5A).natDegree<=16:=by
      rw [eh, <-map_mul];exact (natDegree_C_mul_le _ _).trans Po
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) h2)) h3)
  have rv:R=V+(a'*L+b'*T+c')*e:=by
    unfold R V K5 a' b' c' L;rw [hp,rr,T7];ring
  have rw0:R ^ 2=W+h*(V*e)+(d'*L+g'*T+u')*e ^ 2:=by
    unfold R W V K5 d' g' u' L
    rw [hp,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,ss,Tf];ring
  have dw:W.natDegree=2*e.natDegree+2*s':=by
    have h1:(e ^ 2*(W₀+(C α) ^ 2*linear η EYI+(C α) ^ 2*C (η FHd)*ALt -
        h*C α*linear η B5A)).natDegree<=2*e.natDegree+16:=
      natDegree_mul_le.trans (by rw [natDegree_pow];omega)
    have h2:(Q ^ 2).natDegree=2*e.natDegree+2*s':=by rw [natDegree_pow,dq];omega
    have h3:(h*Q*e).natDegree<=2*e.natDegree+s':=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    have Ul:8<s':=by rcases ATR with ⟨h,_,_⟩ | ⟨h,_,_⟩<;>omega
    have s1:(e ^ 2*(W₀+(C α) ^ 2*linear η EYI+(C α) ^ 2*C (η FHd)*ALt -
        h*C α*linear η B5A)+Q ^ 2).natDegree=2*e.natDegree+2*s':=
      (natDegree_add_eq_right_of_natDegree_lt (by omega)).trans h2
    unfold W;exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans s1
  rcases ATR with ⟨hs,hl,n16⟩ | ⟨hs,hl,n4⟩
  . have dv:V.natDegree=e.natDegree+s':=by
      have l:(e*K5).natDegree<=e.natDegree+16:=natDegree_mul_le.trans (by omega)
      unfold V;rw [natDegree_add_eq_right_of_natDegree_lt (by omega),dq]
    exact Ibb en dl dt dv dw hs n16 (fun _ h64=>by omega) LC db' dd' dg' dh
      LI pj pk pc' pu' ll rv rw0 XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
  .
    have n16:¬ 16∣s':=fun ⟨k,hk⟩=>n4 ⟨4*k,by omega⟩
    have P7:K5.coeff 16=η (pI BMK 4)+α*η (pI B5A 4):=by
      unfold K5;rw [eV,coeff_add,coeff_C_mul,show (16:ℕ)=2 ^ 4 by decide,uek,uek]
    have Td:a' ≠ 0 \/b' ≠ 0:=by
      by_contra hboth;push_neg at hboth
      rcases hboth with ⟨ha0,hb0⟩
      have ha':η CMZ+α*η Ccv=0:=by
        have:=congrArg (fun p:F[X]=>p.coeff 0) ha0
        simp [a',ea] at this;exact this
      have hb':η Bmg+α*η Cxx=0:=by
        have:=congrArg (fun p:F[X]=>p.coeff 0) hb0
        simp [b',eb] at this;exact this
      apply (map_ne_zero η).mpr Q0
      rw [map_add,map_mul,map_mul, <-CharTwo.sub_eq_add]
      linear_combination η Cxx*ha' -η Ccv*hb'
    by_cases ha0:a'=0
    . have bn':b' ≠ 0:=by rcases Td with h | h;exact (h ha0).elim;exact h
      have ha':η CMZ+α*η Ccv=0:=by
        have:=congrArg (fun p:F[X]=>p.coeff 0) ha0
        simp [a',ea] at this;exact this
      have Tq:d' ≠ 0:=by
        intro hd0
        have hd':η Gbm+α ^ 2*η Fol=0:=by
          have:=congrArg (fun p:F[X]=>p.coeff 0) hd0
          simp [d',ed, <-map_pow] at this;exact this
        apply (map_ne_zero η).mpr Q3
        rw [map_add,map_mul,map_mul,map_pow,map_pow, <-CharTwo.sub_eq_add]
        have hsq:(η CMZ+α*η Ccv) ^ 2=0:=by rw [ha'];ring
        rw [add_pow_char _ _ 2,mul_pow] at hsq
        linear_combination (η Ccv) ^ 2*hd' -η Fol*hsq
      have L9:K5.coeff 16 ≠ 0:=by
        rw [P7];intro hz
        apply (map_ne_zero η).mpr Qn
        rw [map_add,map_mul,map_mul, <-CharTwo.sub_eq_add]
        linear_combination η Ccv*hz -η (pI B5A 4)*ha'
      have Kj:K5.natDegree=16:=le_antisymm M5 (le_natDegree_of_ne_zero L9)
      let v:=max 16 s'
      have dv:V.natDegree=e.natDegree+v:=by
        have h1:(e*K5).natDegree=e.natDegree+16:=by
          rw [natDegree_mul en (K3 Kj (by decide)),Kj]
        unfold V v
        by_cases hlt:s'<16
        . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
        . have UA:s' ≠ 16:=fun h=>n16 ⟨1,h⟩
          rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
      have NL:R=V+(b'*T+c')*e:=by rw [rv,ha0,zero_mul,zero_add]
      exact OZj en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
        (by unfold v;omega) (by omega) (by omega) (by unfold v;omega) bn' Tq
        db' dd' dg' dh pb' pj pk pm pn pc' pd' pg' ph pu' pt ll tt NL rw0
        XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
    . by_cases hb0:b'=0
      . have hb':η Bmg+α*η Cxx=0:=by
          have:=congrArg (fun p:F[X]=>p.coeff 0) hb0
          simp [b',eb] at this;exact this
        have L9:K5.coeff 16 ≠ 0:=by
          rw [P7];intro hz
          apply (map_ne_zero η).mpr Qv
          rw [map_add,map_mul,map_mul, <-CharTwo.sub_eq_add]
          linear_combination η Cxx*hz -η (pI B5A 4)*hb'
        have Kj:K5.natDegree=16:=le_antisymm M5 (le_natDegree_of_ne_zero L9)
        let v:=max 16 s'
        have dv:V.natDegree=e.natDegree+v:=by
          have h1:(e*K5).natDegree=e.natDegree+16:=by
            rw [natDegree_mul en (K3 Kj (by decide)),Kj]
          unfold V v
          by_cases hlt:s'<16
          . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
          . have UA:s' ≠ 16:=fun h=>n16 ⟨1,h⟩
            rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
        have NL:R=V+(a'*L+c')*e:=by rw [rv,hb0,zero_mul,add_zero]
        exact OZk en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
          (by unfold v;omega) (by omega) (by omega) (by unfold v;omega) ha0
          LC dd' dg' dh LI pj pk pm pn pc' pd' pg' ph pu' pt ll tt NL rw0
          XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
      .
        by_cases L9:K5.coeff 16=0
        .
          have Ue:K5.natDegree<=8:=by
            apply natDegree_le_iff_coeff_eq_zero.mpr;intro k hk
            by_cases hk16:k=16
            . rw [hk16];exact L9
            . by_cases hk17:16<k
              . exact coeff_eq_zero_of_natDegree_lt (M5.trans_lt hk17)
              .
                unfold K5;rw [eV,coeff_add,coeff_C_mul]
                have Nr:∀ i:ℕ,2 ^ i ≠ k:=by
                  intro i hi
                  have Uk:i<=4:=by
                    by_contra h4;push_neg at h4
                    have:=Nat.pow_le_pow_right (by decide:1<=2) h4;omega
                  interval_cases i<;>omega
                have sp1:(linear η BMK).coeff k=0:=by
                  by_contra h;obtain ⟨i,hi⟩:=ueW η BMK k (by omega) h;exact Nr i hi.symm
                have Ub:(linear η B5A).coeff k=0:=by
                  by_contra h;obtain ⟨i,hi⟩:=ueW η B5A k (by omega) h;exact Nr i hi.symm
                rw [sp1,Ub,mul_zero,add_zero]
          have dv:V.natDegree=e.natDegree+s':=by
            have l:(e*K5).natDegree<=e.natDegree+8:=natDegree_mul_le.trans (by omega)
            unfold V;rw [natDegree_add_eq_right_of_natDegree_lt (by omega),dq]
          have vn:=K3 dv (by omega)
          have wn:=K3 dw (by omega)
          exact Ifh en dl dt (v:=2*e.natDegree+s') (w:=2*e.natDegree+2*s')
            (by omega) dw dn vn wn (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            ha0 hb0 LC db' dd' dg' dh LI pb' pj pk pm pn pc' pd' pg' ph pu' pt
            ll tt rv rw0 XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
        . have Kj:K5.natDegree=16:=le_antisymm M5 (le_natDegree_of_ne_zero L9)
          let v:=max 16 s'
          have dv:V.natDegree=e.natDegree+v:=by
            have h1:(e*K5).natDegree=e.natDegree+16:=by
              rw [natDegree_mul en (K3 Kj (by decide)),Kj]
            unfold V v
            by_cases hlt:s'<16
            . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
            . have UA:s' ≠ 16:=fun h=>n16 ⟨1,h⟩
              rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
          have vn:=K3 dv (by unfold v;omega)
          have wn:=K3 dw (by omega)
          exact Ifh en dl dt (v:=2*e.natDegree+v) (w:=2*e.natDegree+2*s')
            (by unfold v;omega) dw dn vn wn (by unfold v;omega) (by unfold v;omega)
            (by omega) (by omega) (by omega) (by unfold v;omega) (by unfold v;omega)
            (by unfold v;omega) (by unfold v;omega) (by omega)
            ha0 hb0 LC db' dd' dg' dh LI pb' pj pk pm pn pc' pd' pg' ph pu' pt
            ll tt rv rw0 XY AVr AF5 jS AZK c₁ jO Ahd c₂ rel
private def P6 (p q r s u v w z:F[X]):Prop:=
  ∀ ⦃a b c d e f g h:F[X]⦄,
    AIt a ->AIt b ->AIt c ->AIt d ->AIt e ->AIt f ->AIt g ->AIt h ->
    a*p+b*q+c*r+d*s+e*u+f*v+g*w+h*z=0 ->
    a=0/\ b=0/\ c=0/\ d=0/\ e=0/\ f=0/\ g=0/\ h=0
private theorem Q4 {p q r s u v w z:F[X]} {k t:ℕ}
    (pn:p ≠ 0) (dp:p.natDegree=k) (dq:q.natDegree=k+64)
    (dr:r.natDegree=k+32) (ds:s.natDegree=k+t)
    (du:u.natDegree=k+96) (dv:v.natDegree=k+64+t)
    (dw:w.natDegree=k+32+t) (dz:z.natDegree=k+96+t)
    (tp:0<t) (tl:t<32):P6 p q r s u v w z:=by
  intro a b c d e f g h pa pb pc pd pe pf pg ph he
  obtain ⟨a,rfl⟩:=pa;obtain ⟨b,rfl⟩:=pb;obtain ⟨c,rfl⟩:=pc;obtain ⟨d,rfl⟩:=pd
  obtain ⟨e,rfl⟩:=pe;obtain ⟨f,rfl⟩:=pf;obtain ⟨g,rfl⟩:=pg;obtain ⟨h,rfl⟩:=ph
  let m:=if t=1 then 2 else 1
  have mm:m ≠ t/\ 0<m/\ m<32:=by unfold m;split<;>omega
  have nz {A:F[X]} {n:ℕ} (bd:A.natDegree=n) (pos:0<n):A ≠ 0:=by
    intro x;rw [x,natDegree_zero] at bd;omega
  have sep:Function.Injective (fun j:Fin 9=>
      ![p.natDegree,q.natDegree,r.natDegree,s.natDegree,u.natDegree,v.natDegree,
        w.natDegree,z.natDegree,((Polynomial.X:F[X]) ^ (k+m)).natDegree] j % 128):=by
    rw [dp,dq,dr,ds,du,dv,dw,dz,natDegree_X_pow]
    let T:Fin 9 ->ℕ:=![0,64,32,t,96,64+t,32+t,96+t,m]
    have ih:Function.Injective T:=by intro x y;fin_cases x<;>fin_cases y<;>simp [T]<;>omega
    have bd (x:Fin 9):T x<128:=by fin_cases x<;>simp [T]<;>omega
    have eq:![k,k+64,k+32,k+t,k+96,k+64+t,k+32+t,k+96+t,k+m]=
        fun j=>k+T j:=by funext j;fin_cases j<;>simp [T,add_assoc]
    intro i j h;rw [eq] at h;change (k+T i) % 128=(k+T j) % 128 at h
    have:=bd i;have:=bd j;apply ih;omega
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩:=
    Oed a b c d e f g h 0 p q r s u v w z _
      ⟨pn,nz dq (by omega),nz dr (by omega),nz ds (by omega),
        nz du (by omega),nz dv (by omega),nz dw (by omega),nz dz (by omega),
        pow_ne_zero _ X_ne_zero⟩ sep (by simp [he])
  simp
private theorem Q7 {A M E L T a D j:F[X]} {v:ℕ} (en:E ≠ 0)
    (dl:L.natDegree=64) (dt:T.natDegree=32)
    (dA:A.natDegree=E.natDegree+32) (dM:M.natDegree=2*E.natDegree+v)
    (da:a.natDegree=0) (dD:D.natDegree=0) (dj:j.natDegree=0)
    (vp:0<v) (vl:v<32):
    P6 (E ^ 3) (L*E ^ 3) (A*E ^ 2) (M*E)
      (L*A*E ^ 2+a*T*E ^ 3) (L*M*E+D*T*E ^ 3) (A*M -a*D*T*E ^ 3)
      (L*(A*M)+a*T*M*E+D*T*A*E ^ 2+a*D*L*T*E ^ 3 -a*D*j*T*E ^ 3):=by
  have nz {B:F[X]} {n:ℕ} (bd:B.natDegree=n) (pos:0<n):B ≠ 0:=by
    intro x;rw [x,natDegree_zero] at bd;omega
  have ln:=nz dl (by decide);have an:=nz dA (by omega);have mn:=nz dM (by omega)
  have e2:=pow_ne_zero 2 en;have e3:=pow_ne_zero 3 en
  have f2:=natDegree_pow E 2;have f3:=natDegree_pow E 3
  have am:=natDegree_mul an mn;have amn:=mul_ne_zero an mn
  have d0:(E ^ 3).natDegree=3*E.natDegree:=f3
  have d1:(L*E ^ 3).natDegree=3*E.natDegree+64:=by rw [natDegree_mul ln e3,dl,f3];omega
  have d2:(A*E ^ 2).natDegree=3*E.natDegree+32:=by rw [natDegree_mul an e2,dA,f2];omega
  have d3:(M*E).natDegree=3*E.natDegree+v:=by rw [natDegree_mul mn en,dM];omega
  have d4:(L*A*E ^ 2+a*T*E ^ 3).natDegree=3*E.natDegree+96:=by
    have h1:(L*A*E ^ 2).natDegree=3*E.natDegree+96:=by
      rw [natDegree_mul (mul_ne_zero ln an) e2,natDegree_mul ln an,dl,dA,f2];omega
    have h2:(a*T*E ^ 3).natDegree<=3*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have d5:(L*M*E+D*T*E ^ 3).natDegree=3*E.natDegree+64+v:=by
    have h1:(L*M*E).natDegree=3*E.natDegree+64+v:=by
      rw [natDegree_mul (mul_ne_zero ln mn) en,natDegree_mul ln mn,dl,dM];omega
    have h2:(D*T*E ^ 3).natDegree<=3*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have d6:(A*M -a*D*T*E ^ 3).natDegree=3*E.natDegree+32+v:=by
    have h1:(A*M).natDegree=3*E.natDegree+32+v:=by omega
    have h2:(a*D*T*E ^ 3).natDegree<=3*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans (by omega))
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h1
  have d7:(L*(A*M)+a*T*M*E+D*T*A*E ^ 2+a*D*L*T*E ^ 3 -
      a*D*j*T*E ^ 3).natDegree=3*E.natDegree+96+v:=by
    have h0:(L*(A*M)).natDegree=3*E.natDegree+96+v:=by rw [natDegree_mul ln amn,dl,am];omega
    have h1:(a*T*M*E).natDegree<=3*E.natDegree+32+v:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans (by omega))
    have h2:(D*T*A*E ^ 2).natDegree<=3*E.natDegree+64:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans (by omega))
    have h3:(a*D*L*T*E ^ 3).natDegree<=3*E.natDegree+96:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)) le_rfl).trans (by omega))
    have h4:(a*D*j*T*E ^ 3).natDegree<=3*E.natDegree+32:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)) le_rfl).trans (by omega))
    have a1:=natDegree_add_eq_left_of_natDegree_lt (show (a*T*M*E).natDegree<(L*(A*M)).natDegree by omega)
    have a2:=natDegree_add_eq_left_of_natDegree_lt (show (D*T*A*E ^ 2).natDegree<(L*(A*M)+a*T*M*E).natDegree by omega)
    have a3:=natDegree_add_eq_left_of_natDegree_lt (show (a*D*L*T*E ^ 3).natDegree<(L*(A*M)+a*T*M*E+D*T*A*E ^ 2).natDegree by omega)
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  exact Q4 e3 d0 d1 d2 d3 d4 d5 d6 d7 vp vl
private def Nz (E L P Q:F[X]):Prop:=
  ∀ ⦃AFb ALm ANG Aye y₀ AQK ATB Bi0:F[X]⦄,
    AIt AFb ->AIt ALm ->AIt ANG ->AIt Aye ->
    AIt y₀ ->AIt AQK ->AIt ATB ->AIt Bi0 ->
    (AFb+y₀*L)*E ^ 3+(ALm+AQK*L)*P*E ^ 2+(ANG+ATB*L)*Q*E+(Aye+Bi0*L)*P*Q=0 ->
    AFb=0/\ ALm=0/\ ANG=0/\ Aye=0/\ y₀=0/\ AQK=0/\ ATB=0/\ Bi0=0
private theorem S3 {A M E L T a D j k:F[X]} {v:ℕ} (en:E ≠ 0)
    (dl:L.natDegree=64) (dt:T.natDegree=32)
    (dA:A.natDegree=E.natDegree+32) (dM:M.natDegree=2*E.natDegree+v)
    (da:a.natDegree=0) (dD:D.natDegree=0) (dj:j.natDegree=0)
    (vp:0<v) (vl:v<32) (pa:AIt a) (pD:AIt D) (pj:AIt j) (pk:AIt k)
    (ll:L ^ 2=T+j*L+k):Nz E L (A+a*L*E) (M+D*L*E ^ 2):=by
  intro AFb ALm ANG Aye y₀ AQK ATB Bi0 p₀ AlY A9Z DAT q₀ DAU CZ0 q₃ he
  have gram:=Q7 en dl dt dA dM da dD dj vp vl
  have aq:=pa.mul q₃;have dq:=pD.mul q₃;have ad:=pa.mul pD
  have z:=(((pa.mul DAU).add (pD.mul CZ0)).add (ad.mul DAT)).add ((ad.mul pj).mul q₃)
  have w:=(((pa.mul AlY).add (pD.mul A9Z)).add q₀).add ((ad.mul pk).mul q₃)
  have ans:=gram (p₀.add (z.mul pk)) (w.add (z.mul pj))
    (AlY.add (dq.mul pk)) (A9Z.add (aq.mul pk))
    ((DAU.add (pD.mul DAT)).add (dq.mul pj))
    ((CZ0.add (pa.mul DAT)).add (aq.mul pj))
    DAT q₃ (by
      linear_combination he -((a*AQK+D*ATB+a*D*Aye+a*D*j*Bi0)*E ^ 3+
        Bi0*(a*M*E+D*A*E ^ 2+a*D*L*E ^ 3))*ll)
  obtain ⟨z0,z1,z2,z3,z4,z5,rfl,rfl⟩:=ans
  simp only [mul_zero,zero_mul,add_zero] at z2 z3 z4 z5
  simp only [z2,z3,z4,z5,mul_zero,zero_mul,add_zero,zero_add] at z0 z1
  exact ⟨z0,z2,z3,rfl,z1,z4,z5,rfl⟩
private theorem SF {E L P Q R b c g u:F[X]}
    (nst:Nz E L P Q) (bn:b ≠ 0) (pb:AIt b) (pc:AIt c)
    (pg:AIt g) (pu:AIt u)
    (eqP:P=R -c*E) (eqQ:Q=b*R ^ 2 -g*R*E+(g*c -b*u)*E ^ 2):
    ∀ XY jS jO AGk AVr AZK Ahd BiF:F[X],
      XY ^ 128*E ^ 3+jS ^ 128*R*E ^ 2+jO ^ 128*R ^ 2*E+AGk ^ 128*R ^ 3+
        AVr ^ 128*L*E ^ 3+AZK ^ 128*L*R*E ^ 2+Ahd ^ 128*L*R ^ 2*E+BiF ^ 128*L*R ^ 3=0 ->
      XY=0/\ jS=0/\ jO=0/\ AGk=0/\ AVr=0/\ AZK=0/\ Ahd=0/\ BiF=0:=by
  intro XY jS jO AGk AVr AZK Ahd BiF he
  let AFb:=XY ^ 128;let ALm:=jS ^ 128;let ANG:=jO ^ 128;let Aye:=AGk ^ 128
  let y₀:=AVr ^ 128;let AQK:=AZK ^ 128;let ATB:=Ahd ^ 128;let Bi0:=BiF ^ 128
  have src:(AFb+y₀*L)*E ^ 3+(ALm+AQK*L)*R*E ^ 2+
      (ANG+ATB*L)*R ^ 2*E+(Aye+Bi0*L)*R ^ 3=0:=by
    unfold AFb ALm ANG Aye y₀ AQK ATB Bi0;linear_combination he
  clear he
  have pw (x:F[X]):AIt (x ^ 128):=⟨_,rfl⟩
  have mx:=(pg.mul pc).sub (pb.mul pu)
  have gb:=pg.add (pc.mul pb)
  have ms:=mx.add (pc.mul pg)
  have bb:=pb.mul pb
  have FRV:AIt (b*Aye):=pb.mul (pw _)
  have f₂:AIt (b*ANG+(g+c*b)*Aye):=(pb.mul (pw _)).add (gb.mul (pw _))
  have f₁:=((bb.mul (pw jS)).add (pg.mul f₂)).sub (ms.mul FRV)
  have BPi:=(((bb.mul (pw XY)).add (pc.mul f₁)).sub (mx.mul f₂)).add ((pc.mul mx).mul FRV)
  have FRY:AIt (b*Bi0):=pb.mul (pw _)
  have B6e:AIt (b*ATB+(g+c*b)*Bi0):=(pb.mul (pw _)).add (gb.mul (pw _))
  have KI:=((bb.mul (pw AZK)).add (pg.mul B6e)).sub (ms.mul FRY)
  have BGU:=(((bb.mul (pw AVr)).add (pc.mul KI)).sub (mx.mul B6e)).add ((pc.mul mx).mul FRY)
  have JgO:=nst BPi f₁ f₂ FRV BGU KI B6e FRY (by
    rw [eqP,eqQ]
    change (XY ^ 128+AVr ^ 128*L)*E ^ 3+(jS ^ 128+AZK ^ 128*L)*R*E ^ 2+
      (ANG+ATB*L)*R ^ 2*E+(Aye+Bi0*L)*R ^ 3=0 at src
    linear_combination b*b*src)
  obtain ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩:=JgO
  simp only [ANG,Aye,ATB,Bi0,bn,mul_eq_zero,or_false,false_or,pow_eq_zero_iff (by decide:128 ≠ 0)] at A3 B3
  simp only [ANG,Aye,ATB,Bi0,A3,B3,zero_pow (by decide:128 ≠ 0),mul_zero,add_zero,bn,
    mul_eq_zero,false_or,pow_eq_zero_iff (by decide:128 ≠ 0)] at A2 B2
  simp only [ANG,Aye,ATB,Bi0,A2,A3,B2,B3,zero_pow (by decide:128 ≠ 0),mul_zero,add_zero,sub_zero,bn,
    mul_eq_zero,false_or,pow_eq_zero_iff (by decide:128 ≠ 0)] at A1 B1
  simp only [ANG,Aye,ATB,Bi0,A1,A2,A3,B1,B2,B3,zero_pow (by decide:128 ≠ 0),mul_zero,add_zero,sub_zero,bn,
    mul_eq_zero,false_or,pow_eq_zero_iff (by decide:128 ≠ 0)] at A0 B0
  exact ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩
private theorem O0 {E L T R V W a b c d g h u j k:F[X]} {v:ℕ}
    (en:E ≠ 0) (dl:L.natDegree=64) (dt:T.natDegree=32)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree<=2*E.natDegree)
    (vp:0<v) (vl:v<32) (bn:b ≠ 0) (Dn:b*h -g ≠ 0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0) (dj:j.natDegree=0)
    (pa:AIt a) (pb:AIt b) (pj:AIt j) (pk:AIt k)
    (pc:AIt c) (pd:AIt d) (pg:AIt g) (ph:AIt h) (pu:AIt u)
    (ll:L ^ 2=T+j*L+k)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2):
    ∀ XY jS jO AGk AVr AZK Ahd BiF:F[X],
      XY ^ 128*E ^ 3+jS ^ 128*R*E ^ 2+jO ^ 128*R ^ 2*E+AGk ^ 128*R ^ 3+
        AVr ^ 128*L*E ^ 3+AZK ^ 128*L*R*E ^ 2+Ahd ^ 128*L*R ^ 2*E+BiF ^ 128*L*R ^ 3=0 ->
      XY=0/\ jS=0/\ jO=0/\ AGk=0/\ AVr=0/\ AZK=0/\ Ahd=0/\ BiF=0:=by
  let A:=V+b*T*E;let M:=(b*h -g)*V*E+b*W;let D:=b*d -g*a
  have nd {p q:F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0):(p*q).natDegree=0:=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
  have sub {p q:F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0):(p -q).natDegree=0:=
    Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
  have nD:D.natDegree=0:=sub (nd db dd) (nd dg da)
  have tn:=K3 dt (by decide);have vn:=K3 dv (by omega)
  have dA:A.natDegree=E.natDegree+32:=by
    have t:=natDegree_mul (mul_ne_zero bn tn) en
    rw [natDegree_mul bn tn] at t;unfold A
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dM:M.natDegree=2*E.natDegree+v:=by
    have t:=natDegree_mul (mul_ne_zero Dn vn) en
    rw [natDegree_mul Dn vn,sub (nd db dh) dg] at t
    have u0:=natDegree_mul_le (p:=b) (q:=W);unfold M
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have base:=S3 en dl dt dA dM da nD dj vp vl pa
    ((pb.mul pd).sub (pg.mul pa)) pj pk ll
  apply SF base bn pb pc pg pu
  . unfold A;rw [rv];ring
  . unfold M D;rw [rw0,rv];ring
private def L8 (n:ℕ):BF64:=
  Bmg ^ 2*pI Brv n+Bmg*(EIs+Bmg*BdG)*pI BMK n
private def Lw {K:Type} [Field K] (h AQi AzK CFP Cfy Ctw:K):=
  (((AQi ^ 2+h ^ 2*AzK) ^ 2+h ^ 6*CFP) ^ 2+h ^ 14*Cfy) ^ 2+h ^ 30*Ctw
private theorem Rf:Lw EIs (L8 0) (L8 1) (L8 2) (L8 3) (L8 4) ≠ 0:=by decide+kernel
private theorem S5 (h AFb ALm ANG Aye:F):
    Lw h (h*AFb) (AFb ^ 2+h*ALm) (ALm ^ 2+h*ANG) (ANG ^ 2+h*Aye) (Aye ^ 2)=0:=by
  unfold Lw
  have h1:(h*AFb) ^ 2+h ^ 2*(AFb ^ 2+h*ALm)=h ^ 3*ALm:=by
    rw [mul_pow,mul_add, <-add_assoc,CharTwo.add_self_eq_zero];ring
  have h2:(h ^ 3*ALm) ^ 2+h ^ 6*(ALm ^ 2+h*ANG)=h ^ 7*ANG:=by
    rw [mul_pow, <-pow_mul,show 3*2=6 by decide,mul_add, <-add_assoc,CharTwo.add_self_eq_zero];ring
  have h3:(h ^ 7*ANG) ^ 2+h ^ 14*(ANG ^ 2+h*Aye)=h ^ 15*Aye:=by
    rw [mul_pow, <-pow_mul,show 7*2=14 by decide,mul_add, <-add_assoc,CharTwo.add_self_eq_zero];ring
  rw [h1,h2,h3,mul_pow, <-pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]
private theorem Rv (η:BF64→+*F) (A:F[X]) (da:A.natDegree<=8)
    {H:F[X]} (eq:C (η Bmg)*H=C (η EIs)):
    0<(linear η Brv -(H -C (η BdG))*linear η BMK+A ^ 2 -H*A).natDegree:=by
  by_contra! lo
  let DdP:=C (η Bmg)*A
  have dz:DdP.natDegree<=8:=(natDegree_C_mul_le _ _).trans da
  have k:=natDegree_mul_le (p:=(C (η Bmg)) ^ 2)
    (q:=linear η Brv -(H -C (η BdG))*linear η BMK+A ^ 2 -H*A)
  rw [natDegree_pow,natDegree_C] at k
  have v:(C (η Bmg)) ^ 2*(linear η Brv -(H -C (η BdG))*linear η BMK+A ^ 2 -H*A)=
      C (η (Bmg ^ 2))*linear η Brv+C (η (Bmg*(EIs+Bmg*BdG)))*linear η BMK+
      DdP ^ 2+C (η EIs)*DdP:=by
    simp only [DdP,sub_eq_add_neg,CharTwo.neg_eq,map_pow,map_mul,map_add]
    rw [<-eq];ring
  rw [v] at k
  have step (n:ℕ):η (L8 n)=(DdP ^ 2).coeff (2 ^ n)+η EIs*DdP.coeff (2 ^ n):=by
    have hi:=coeff_eq_zero_of_natDegree_lt (n:=2 ^ n) (k.trans_lt (by have:=(show 0<(2:ℕ) ^ n by positivity);omega))
    rw [coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,uek,uek] at hi
    rw [L8,map_add,map_mul,map_mul]
    rw [add_assoc] at hi
    exact (eq_neg_of_add_eq_zero_left hi).trans (CharTwo.neg_eq _)
  have no:=(map_ne_zero η).mpr Rf
  simp only [Lw,map_add,map_mul,map_pow,step,EgX] at no
  apply no
  norm_num [coeff_eq_zero_of_natDegree_lt (dz.trans_lt (show 8<16 by decide))]
  exact S5 _ _ _ _ _
private theorem On (η:BF64→+*F) {e p:F[X]} (he:0<e.natDegree)
    (dp:p.natDegree<=e.natDegree+8) {H:F[X]} (eq:C (η Bmg)*H=C (η EIs)):
    2*e.natDegree<(e ^ 2*linear η Brv+p ^ 2 -C (η BdG)*p*e -
      (H -C (η BdG))*(e*linear η BMK+p)*e).natDegree:=by
  obtain ⟨A,B,bl,ef⟩:=Dgq e p he
  have en:e ≠ 0:=by intro z;rw [z,natDegree_zero] at he;omega
  have da:=GBx A B e p _ en dp bl.le ef
  have o:=Rv η A da eq
  have nz:linear η Brv -(H -C (η BdG))*linear η BMK+A ^ 2 -H*A ≠ 0:=by
    intro z;rw [z,natDegree_zero] at o;omega
  have h:=natDegree_mul (pow_ne_zero 2 en) nz
  rw [natDegree_pow] at h
  have b0:η Bmg ≠ 0:=(map_ne_zero η).mpr (by decide+kernel)
  have d:=congrArg natDegree eq
  rw [natDegree_C_mul b0,natDegree_C] at d
  have t:(B ^ 2 -H*B*e).natDegree<=2*e.natDegree:=by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_pow]
    exact max_le (by omega)
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have eq':e ^ 2*linear η Brv+p ^ 2 -C (η BdG)*p*e -
      (H -C (η BdG))*(e*linear η BMK+p)*e=
      e ^ 2*(linear η Brv -(H -C (η BdG))*linear η BMK+A ^ 2 -H*A)+
      (B ^ 2 -H*B*e):=by
    rw [<-ef,add_pow_char _ _ 2];ring
  rw [eq',natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
private theorem TT:pI Brv 0+BdG*pI BMK 0 ≠ 0:=by decide+kernel
private theorem Nt (η:BF64→+*F) {e p B J:F[X]}
    (he:0<e.natDegree) (WU:IsCoprime p e)
    (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η BMK+p)
    (w:W=e ^ 2*linear η Brv+p ^ 2 -C (η BdG)*p*e -B*(V*e) -J*e ^ 2):
    e.natDegree<=W.natDegree:=by
  by_contra! low
  obtain ⟨U,R,rl,eq⟩:=Dgq e p he
  have en:e ≠ 0:=by intro z;rw [z,natDegree_zero] at he;omega
  have rn:R ≠ 0:=by
    intro z
    have nd:e∣p:=⟨U,by rw [<-eq,z,zero_add]⟩
    have uni:=WU.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni;omega
  let H:=C (η BdG)+B
  let P:=linear η Brv+U ^ 2 -C (η BdG)*U -B*(linear η BMK+U) -J
  have id:W=e ^ 2*P+(R ^ 2 -H*R*e):=by
    rw [w,v, <-eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R ^ 2 -H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow];omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw [natDegree_pow] at d
    rw [id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low;omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw [natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw [id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low;omega
  have eb:B=C (η BdG):=by rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η Brv+C (η BdG)*linear η BMK+J+U ^ 2=0:=by
    have p0:P=0:=pz
    unfold P at p0;rw [eb] at p0
    have h2:(2:F[X])=0:=CharTwo.two_eq_zero
    linear_combination p0+C (η BdG)*U*h2+(C (η BdG)*linear η BMK+J)*h2
  have c1:=congrArg (fun f:F[X]=>f.coeff 1) q
  rw [coeff_zero,coeff_add,coeff_add,coeff_add,coeff_C_mul,EgX,
    coeff_eq_zero_of_natDegree_lt (by omega:J.natDegree<1),
    show (1:ℕ)=2 ^ 0 by decide,uek,uek] at c1
  simp only [show ¬ (2∣(2:ℕ) ^ 0) by decide,↓reduceIte,add_zero] at c1
  exact (map_ne_zero η).mpr TT (by rw [map_add,map_mul];exact c1)
private theorem Lq (A B:F[X]) (hb:0<B.natDegree):
    ∃ K:F[X],K.natDegree=0/\ (A -K*B).natDegree<=A.natDegree/\
      (A -K*B).natDegree ≠ B.natDegree/\ ((A -K*B)=A \/(A -K*B).natDegree<B.natDegree):=by
  by_cases eq:A.natDegree=B.natDegree
  . let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B ≠ 0:=by intro e;rw [e,natDegree_zero] at hb;omega
    have r:(A -K*B).coeff B.natDegree=0:=by
      unfold K
      rw [coeff_sub,coeff_C_mul, <-eq,coeff_natDegree,eq,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A -K*B).natDegree<=A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans eq.ge))
    have n:(A -K*B).natDegree ≠ B.natDegree:=by
      intro h;rw [<-h,coeff_natDegree,leadingCoeff_eq_zero] at r;rw [r,natDegree_zero] at h;omega
    exact ⟨K,natDegree_C _,l,n, .inr (by omega)⟩
  . exact ⟨0,by simp,by simp,by simpa using eq,Or.inl (by simp)⟩
private theorem P8 (A B D:F[X]) (hb:0<B.natDegree) (hd:0<D.natDegree)
    (h:D.natDegree ≠ B.natDegree):
    ∃ K J:F[X],K.natDegree=0/\ J.natDegree=0/\ (A -K*B -J*D).natDegree<=A.natDegree/\
      (A -K*B -J*D).natDegree ≠ B.natDegree/\ (A -K*B -J*D).natDegree ≠ D.natDegree:=by
  by_cases lt:D.natDegree<B.natDegree
  . obtain ⟨K,k,kl,kn,_⟩:=Lq A B hb
    obtain ⟨J,j,jl,jn,t⟩:=Lq (A -K*B) D hd
    refine ⟨K,J,k,j,jl.trans kl,?_,jn⟩
    rcases t with t | t;rw [t];exact kn;omega
  . obtain ⟨J,j,jl,jn,_⟩:=Lq A D hd
    obtain ⟨K,k,kl,kn,t⟩:=Lq (A -J*D) B hb
    have sw:A -K*B -J*D=A -J*D -K*B:=by ring
    refine ⟨K,J,k,j,?_,?_,?_⟩
    . rw [sw];exact kl.trans jl
    . rw [sw];exact kn
    . rw [sw];rcases t with t | t;rw [t];exact jn;omega
theorem Opl [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0) (WU:IsCoprime p e)
    (lo:16384<max (128*e.natDegree+64) (128*p.natDegree))
    (O1:p.natDegree=e.natDegree+8):
    (∀ XY AVr AF5 jS AZK c₁ jO Ahd c₂:F[X],
      let L:=linear η ZN;let r:=e*linear η AHY+p
      XY ^ 128*e ^ 2+AVr ^ 128*r*e+AF5 ^ 128*r ^ 2+
      jS ^ 128*L*e ^ 2+AZK ^ 128*L*r*e+c₁ ^ 128*L*r ^ 2+
      jO ^ 128*L ^ 2*e ^ 2+Ahd ^ 128*L ^ 2*r*e+c₂ ^ 128*L ^ 2*r ^ 2=0 ->
      XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\ jO=0/\ Ahd=0/\ c₂=0) \/
    (∀ XY jS jO AGk AVr AZK Ahd BiF:F[X],
      let L:=linear η ZN;let r:=e*linear η AHY+p
      XY ^ 128*e ^ 3+jS ^ 128*r*e ^ 2+jO ^ 128*r ^ 2*e+AGk ^ 128*r ^ 3+
        AVr ^ 128*L*e ^ 3+AZK ^ 128*L*r*e ^ 2+Ahd ^ 128*L*r ^ 2*e+BiF ^ 128*L*r ^ 3=0 ->
      XY=0/\ jS=0/\ jO=0/\ AGk=0/\ AVr=0/\ AZK=0/\ Ahd=0/\ BiF=0):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=EG8 η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η ZN;let R:=e*linear η AHY+p
  have dl:L.natDegree=64:=udv η ZN 6 unQ.1 unQ.2
  have he:0<e.natDegree:=by omega
  have dj:j.natDegree=0:=by rw [ej];exact natDegree_C _
  let V:=e*ALt+p
  have dv:V.natDegree=e.natDegree+16:=by
    have z:=natDegree_mul en (K3 dv0 (by decide))
    unfold V;rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have vn:=K3 dv (by omega)
  let AT4:=e ^ 2*W₀+p ^ 2 -h*p*e
  have dw1:AT4.natDegree<=2*e.natDegree+16:=by
    have a1:(e ^ 2*W₀).natDegree<=2*e.natDegree+16:=natDegree_mul_le.trans (by rw [natDegree_pow];omega)
    have a2:(p ^ 2).natDegree<=2*e.natDegree+16:=by rw [natDegree_pow];omega
    have a3:(h*p*e).natDegree<=2*e.natDegree+16:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold AT4;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le a1 a2)) a3)
  have dve:(V*e).natDegree=2*e.natDegree+16:=by rw [natDegree_mul vn en,dv];omega
  have de2:(e ^ 2).natDegree=2*e.natDegree:=natDegree_pow e 2
  obtain ⟨B,J,dB,dJ,wle,wnv,wne⟩:=P8 AT4 (V*e) (e ^ 2) (by omega) (by omega) (by omega)
  let W:=AT4 -B*(V*e) -J*e ^ 2
  have U4:W.natDegree<=AT4.natDegree:=wle
  have U7:W.natDegree ≠ (V*e).natDegree:=wnv
  have U6:W.natDegree ≠ (e ^ 2).natDegree:=wne
  have pv:V=e*linear η BMK+p:=by unfold V;rw [eV]
  have pw:W=e ^ 2*linear η Brv+p ^ 2 -C (η BdG)*p*e -B*(V*e) -J*e ^ 2:=by
    unfold W AT4;rw [eW,eh]
  have low:=Nt η he WU dB dJ V W pv pw
  have wn:W ≠ 0:=by intro wz;rw [wz,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw [rr];ring
  have rw0:R ^ 2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e ^ 2:=by
    unfold W AT4 V L R;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  have ph':AIt (h+B):=ph.add (Lo dB)
  have pu':AIt (u+J):=pu.add (Lo dJ)
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases Qm:2*e.natDegree<W.natDegree+16
  . left
    exact Ifh en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) Qm
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      an bn da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  . right
    have D:b*(h+B) -g ≠ 0:=by
      intro z
      have eq:=sub_eq_zero.mp z
      rw [eb,eg] at eq
      have FPg:=On η he O1.le eq
      have eq':e ^ 2*linear η Brv+p ^ 2 -C (η BdG)*p*e -
          ((h+B) -C (η BdG))*(e*linear η BMK+p)*e=W+J*e ^ 2:=by
        rw [<-eh,pw,pv, <-eh];ring
      rw [eq'] at FPg
      have t0:(W+J*e ^ 2).natDegree<=2*e.natDegree:=
        (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      omega
    exact O0 en dl dt dv (W:=W) (by omega) (by decide) (by decide)
      bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0
theorem Icd {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
    (en:E ≠ 0) (dl:L.natDegree=64) (dt:T.natDegree=32)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree<=16) (vn:V ≠ 0) (wn:W ≠ 0)
    (vp:2*E.natDegree<v+16) (vl:v<2*E.natDegree+32)
    (wp:2*E.natDegree<w+16) (wl:w<2*E.natDegree+64)
    (nw:w ≠ 2*E.natDegree+32) (ne:w ≠ v) (lt:w<v+32) (nl:v<w+32)
    (nv:v ≠ 2*E.natDegree) (nu:w ≠ 2*E.natDegree)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:AIt a) (pb:AIt b) (pj:AIt j) (pk:AIt k) (pm:AIt m)
    (pn:AIt n) (pc:AIt c) (pd:AIt d) (pg:AIt g) (ph:AIt h)
    (pu:AIt u) (pt:AIt t)
    (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2)
    (x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3:F[X])
    (rel:x0 ^ 128*E ^ 2+y0 ^ 128*R*E+z0 ^ 128*R ^ 2+
           x1 ^ 128*L*E ^ 2+y1 ^ 128*L*R*E+z1 ^ 128*L*R ^ 2+
           x2 ^ 128*L ^ 2*E ^ 2+y2 ^ 128*L ^ 2*R*E+z2 ^ 128*L ^ 2*R ^ 2+
           x3 ^ 128*L ^ 3*E ^ 2+y3 ^ 128*L ^ 3*R*E+z3 ^ 128*L ^ 3*R ^ 2=0):
    x0=0/\ y0=0/\ z0=0/\ x1=0/\ y1=0/\ z1=0/\
    x2=0/\ y2=0/\ z2=0/\ x3=0/\ y3=0/\ z3=0:=
  O2 16 7 (by decide) rfl en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0 x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 rel
theorem OOM [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0)
    (hi:p.natDegree<e.natDegree+32)
    (AYq:p.natDegree ≠ e.natDegree+4) (Aa6:p.natDegree ≠ e.natDegree+8)
    (Ls:p.natDegree ≠ e.natDegree+16)
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3:F[X])
    (rel:let L:=linear η ZN;let r:=e*linear η AHY+p
      a0 ^ 128*e ^ 2+b0 ^ 128*r*e+c0 ^ 128*r ^ 2+
      a1 ^ 128*L*e ^ 2+b1 ^ 128*L*r*e+c1 ^ 128*L*r ^ 2+
      a2 ^ 128*L ^ 2*e ^ 2+b2 ^ 128*L ^ 2*r*e+c2 ^ 128*L ^ 2*r ^ 2+
      a3 ^ 128*L ^ 3*e ^ 2+b3 ^ 128*L ^ 3*r*e+c3 ^ 128*L ^ 3*r ^ 2=0):
    a0=0/\ b0=0/\ c0=0/\ a1=0/\ b1=0/\ c1=0/\
    a2=0/\ b2=0/\ c2=0/\ a3=0/\ b3=0/\ c3=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=EG8 η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,_⟩:=Hq
  let L:=linear η ZN;let R:=e*linear η AHY+p
  have dl:L.natDegree=64:=udv η ZN 6 unQ.1 unQ.2
  let V:=e*ALt+p;let W:=e ^ 2*W₀+p ^ 2 -h*p*e
  let v:=max 16 (p.natDegree -e.natDegree)
  let w:=max 8 (2*p.natDegree -2*e.natDegree)
  have dv:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul en (K3 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree<e.natDegree+16
    . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    . rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (K3 dw0 (by decide))
    rw [natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e ^ 2*W₀+p ^ 2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+4
      . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      . rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;unfold w at*
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have vn:=K3 dv (by unfold v;omega)
  have wn:=K3 dw (by unfold w;omega)
  have rv:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw [rr];ring
  have rw0:R ^ 2=W+h*(V*e)+(d*L+g*T+u)*e ^ 2:=by
    unfold R W V L;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  exact Icd en dl dt (V:=V) (W:=W) (v:=2*e.natDegree+v) (w:=2*e.natDegree+w)
    (by omega) dw dn vn wn
    (by unfold v;omega) (by unfold v;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) (by unfold v w;omega) (by unfold v w;omega) (by unfold v w;omega)
    (by unfold v;omega) (by unfold w;omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 rel
theorem OSS [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0)
    (he:0<e.natDegree) (O1:p.natDegree=e.natDegree+4)
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3:F[X])
    (rel:let L:=linear η ZN;let r:=e*linear η AHY+p
      a0 ^ 128*e ^ 2+b0 ^ 128*r*e+c0 ^ 128*r ^ 2+
      a1 ^ 128*L*e ^ 2+b1 ^ 128*L*r*e+c1 ^ 128*L*r ^ 2+
      a2 ^ 128*L ^ 2*e ^ 2+b2 ^ 128*L ^ 2*r*e+c2 ^ 128*L ^ 2*r ^ 2+
      a3 ^ 128*L ^ 3*e ^ 2+b3 ^ 128*L ^ 3*r*e+c3 ^ 128*L ^ 3*r ^ 2=0):
    a0=0/\ b0=0/\ c0=0/\ a1=0/\ b1=0/\ c1=0/\
    a2=0/\ b2=0/\ c2=0/\ a3=0/\ b3=0/\ c3=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=EG8 η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,_,_,AQi,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq
  let L:=linear η ZN;let R:=e*linear η AHY+p
  have dl:L.natDegree=64:=udv η ZN 6 unQ.1 unQ.2
  let V:=e*ALt+p;let W:=e ^ 2*W₀+p ^ 2 -h*p*e
  have nz:ALt ≠ 0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+16:=by
    have k:=natDegree_mul en nz;unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have wlo:2*e.natDegree<W.natDegree:=by
    unfold W;rw [AQi,h₀];exact P5 η he O1.le
  have Uc:W.natDegree<=2*e.natDegree+8:=by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_pow];omega)) (by rw [natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have vn:=K3 dv (by omega)
  have wn:=K3 (rfl:W.natDegree=W.natDegree) (by omega)
  have rv:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw [rr];ring
  have rw0:R ^ 2=W+h*(V*e)+(d*L+g*T+u)*e ^ 2:=by
    unfold R W V L;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  exact Icd en dl dt (V:=V) (W:=W) (v:=2*e.natDegree+16) (w:=W.natDegree)
    (by omega) rfl dn vn wn
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 rel
theorem OST [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0) (WU:IsCoprime p e)
    (he:0<e.natDegree) (O1:p.natDegree=e.natDegree+8):
    (∀ a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3:F[X],
      let L:=linear η ZN;let r:=e*linear η AHY+p
      a0 ^ 128*e ^ 2+b0 ^ 128*r*e+c0 ^ 128*r ^ 2+
      a1 ^ 128*L*e ^ 2+b1 ^ 128*L*r*e+c1 ^ 128*L*r ^ 2+
      a2 ^ 128*L ^ 2*e ^ 2+b2 ^ 128*L ^ 2*r*e+c2 ^ 128*L ^ 2*r ^ 2+
      a3 ^ 128*L ^ 3*e ^ 2+b3 ^ 128*L ^ 3*r*e+c3 ^ 128*L ^ 3*r ^ 2=0 ->
      a0=0/\ b0=0/\ c0=0/\ a1=0/\ b1=0/\ c1=0/\
      a2=0/\ b2=0/\ c2=0/\ a3=0/\ b3=0/\ c3=0) \/
    (∀ XY jS jO AGk AVr AZK Ahd BiF:F[X],
      let L:=linear η ZN;let r:=e*linear η AHY+p
      XY ^ 128*e ^ 3+jS ^ 128*r*e ^ 2+jO ^ 128*r ^ 2*e+AGk ^ 128*r ^ 3+
        AVr ^ 128*L*e ^ 3+AZK ^ 128*L*r*e ^ 2+Ahd ^ 128*L*r ^ 2*e+BiF ^ 128*L*r ^ 3=0 ->
      XY=0/\ jS=0/\ jO=0/\ AGk=0/\ AVr=0/\ AZK=0/\ Ahd=0/\ BiF=0):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=EG8 η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η ZN;let R:=e*linear η AHY+p
  have dl:L.natDegree=64:=udv η ZN 6 unQ.1 unQ.2
  have dj:j.natDegree=0:=by rw [ej];exact natDegree_C _
  let V:=e*ALt+p
  have dv:V.natDegree=e.natDegree+16:=by
    have z:=natDegree_mul en (K3 dv0 (by decide))
    unfold V;rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have vn:=K3 dv (by omega)
  let AT4:=e ^ 2*W₀+p ^ 2 -h*p*e
  have dw1:AT4.natDegree<=2*e.natDegree+16:=by
    have a1:(e ^ 2*W₀).natDegree<=2*e.natDegree+16:=natDegree_mul_le.trans (by rw [natDegree_pow];omega)
    have a2:(p ^ 2).natDegree<=2*e.natDegree+16:=by rw [natDegree_pow];omega
    have a3:(h*p*e).natDegree<=2*e.natDegree+16:=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold AT4;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le a1 a2)) a3)
  have dve:(V*e).natDegree=2*e.natDegree+16:=by rw [natDegree_mul vn en,dv];omega
  have de2:(e ^ 2).natDegree=2*e.natDegree:=natDegree_pow e 2
  obtain ⟨B,J,dB,dJ,wle,wnv,wne⟩:=P8 AT4 (V*e) (e ^ 2) (by omega) (by omega) (by omega)
  let W:=AT4 -B*(V*e) -J*e ^ 2
  have U4:W.natDegree<=AT4.natDegree:=wle
  have U7:W.natDegree ≠ (V*e).natDegree:=wnv
  have U6:W.natDegree ≠ (e ^ 2).natDegree:=wne
  have pv:V=e*linear η BMK+p:=by unfold V;rw [eV]
  have pw:W=e ^ 2*linear η Brv+p ^ 2 -C (η BdG)*p*e -B*(V*e) -J*e ^ 2:=by
    unfold W AT4;rw [eW,eh]
  have low:=Nt η he WU dB dJ V W pv pw
  have wn:W ≠ 0:=by intro wz;rw [wz,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw [rr];ring
  have rw0:R ^ 2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e ^ 2:=by
    unfold W AT4 V L R;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  have ph':AIt (h+B):=ph.add (Lo dB)
  have pu':AIt (u+J):=pu.add (Lo dJ)
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases Qm:2*e.natDegree<W.natDegree+16
  . left
    exact Icd en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) Qm
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  . right
    have D:b*(h+B) -g ≠ 0:=by
      intro z
      have eq:=sub_eq_zero.mp z
      rw [eb,eg] at eq
      have FPg:=On η he O1.le eq
      have eq':e ^ 2*linear η Brv+p ^ 2 -C (η BdG)*p*e -
          ((h+B) -C (η BdG))*(e*linear η BMK+p)*e=W+J*e ^ 2:=by
        rw [<-eh,pw,pv, <-eh];ring
      rw [eq'] at FPg
      have t0:(W+J*e ^ 2).natDegree<=2*e.natDegree:=
        (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      omega
    exact O0 en dl dt dv (W:=W) (by omega) (by decide) (by decide)
      bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow32Joint
