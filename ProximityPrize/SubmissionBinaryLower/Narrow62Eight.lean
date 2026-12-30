import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.AffineRank71
import ProximityPrize.SubmissionBinaryLower.Projection68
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
lemma u2Q [CharP F 2] {a b:F[X]}(h : ∃ x:F[X],a = x^256)(g : ∃ y:F[X],b = y^256) : ∃ z:F[X],a+b = z^256:=by obtain ⟨x,rfl⟩:=h;obtain ⟨y,rfl⟩:=g;exact ⟨x+y,by rw[show (256:ℕ) = 2^8 by decide,add_pow_char_pow _ _ 2]⟩
lemma uAiU [CharP F 2] {a b:F[X]}(h : ∃ x:F[X],a = x^256)(g : ∃ y:F[X],b = y^256) : ∃ z:F[X],a*b = z^256:=by obtain ⟨x,rfl⟩:=h;obtain ⟨y,rfl⟩:=g;exact ⟨x*y,by rw[mul_pow]⟩
private lemma uCOC_G (q:ℕ)(l:q ≠ 0) {ι:Type} [Fintype ι](w P : ι -> F[X])(b : ∀ j,P j ≠ 0)(d:Function.Injective (fun j=>(P j).natDegree % q))(g : (∑ j,(w j)^q*P j) = 0) : ∀ j,w j = 0:=by
  classical
  intro k;by_contra n
  have m : (Finset.univ.filter (fun i=>w i ≠ 0)).Nonempty :=
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
  let deg:=fun i=>((w i)^q * P i).natDegree
  have a (i : ι) (h:w i ≠ 0) : deg i % q = (P i).natDegree % q:=by
    unfold deg;rw[natDegree_mul (pow_ne_zero _ h) (b i),natDegree_pow,Nat.mul_add_mod]
  obtain ⟨i,hi,top⟩:=Finset.exists_max_image _ deg m;have wi:=(Finset.mem_filter.mp hi).2;have e:=congrArg (fun f:F[X]=>f.coeff (deg i)) g
  rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
  . exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero q wi) (b i))) e
  . intro j _ hji
    by_cases wj:w j = 0
    . simp[wj,zero_pow l]
    apply coeff_eq_zero_of_natDegree_lt;have le:=top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩);apply lt_of_le_of_ne le;intro c;exact hji (d (by dsimp only;rw[<- a j wj,<- a i wi,c]))
  . simp
lemma uCOC {ι:Type} [Fintype ι](w P : ι -> F[X])(c : ∀ j,P j ≠ 0)(a:Function.Injective (fun j=>(P j).natDegree % 256))(b : (∑ j,(w j)^256*P j) = 0) : ∀ j,w j = 0 :=
  uCOC_G 256 (by decide) w P c a b
set_option maxHeartbeats 1000000 in
private lemma indep9_G (q:ℕ)(r:q ≠ 0)(a b c d e f g h i A B C D E G H J K:F[X])(s:A≠0 /\ B≠0 /\ C≠0 /\ D≠0 /\ E≠0 /\ G≠0 /\ H≠0 /\ J≠0 /\ K≠0)(o:Function.Injective (fun j:Fin 9 =>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j % q))(p:a^q*A+b^q*B+c^q*C+d^q*D+e^q*E+f^q*G+g^q*H+h^q*J+i^q*K=0):
    a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0:=by
  let P:Fin 9 -> F[X]:=![A,B,C,D,E,G,H,J,K];let w:Fin 9 -> F[X]:=![a,b,c,d,e,f,g,h,i];have l : ∀ j,P j ≠ 0:=by simp[P,Fin.forall_fin_succ];exact s
  have k:Function.Injective (fun j=>(P j).natDegree % q):=by
    have m : (fun j=>(P j).natDegree % q) =
        (fun j:Fin 9=>![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,
          G.natDegree,H.natDegree,J.natDegree,K.natDegree] j % q):=by
      funext j;fin_cases j <;> rfl
    rw[m];exact o
  have n : (∑ j,(w j)^q*P j) = 0:=by simpa [Fin.sum_univ_succ,w,P,add_assoc] using p
  have h0:=uCOC_G q r w P l k n;exact ⟨h0 0,h0 1,h0 2,h0 3,h0 4,h0 5,h0 6,h0 7,h0 8⟩
lemma indep9 (a b c d e f g h i A B C D E G H J K:F[X])(m:A≠0 /\ B≠0 /\ C≠0 /\ D≠0 /\ E≠0 /\ G≠0 /\ H≠0 /\ J≠0 /\ K≠0)(k:Function.Injective (fun j:Fin 9 =>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j %256))(l:a^256*A+b^256*B+c^256*C+d^256*D+e^256*E+f^256*G+g^256*H+h^256*J+i^256*K=0):
    a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0 :=
  indep9_G 256 (by decide) a b c d e f g h i A B C D E G H J K m k l
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
def coT62:List BF64:=[elt 0x9fcaaca98bd1cbf6,elt 0xc0a6fa78bedf3718,elt 0x30e62948d1877fd6,elt 0xef6b2696389f0332,elt 0xffb2ac7c62503ba8,elt 0x1e86fb378a075e3b,elt 0xc16cacf1da43f5b6]
def coV62:List BF64:=[elt 0x7919fa12e1a3015f,elt 0x9910191447275eaa,elt 0xf0c380f0cb30ae2c,elt 0x89a0cc02ee51e229,elt 0x6add5a34eb7de739,elt 0xf6080ed3f43af35]
def coW62:List BF64:=[elt 0xf38b005d24a16a99,elt 0xe44508cb81e8f2b9,elt 0x54216b89e4dd6a3c,elt 0x9bb78e05d16001ce,elt 0x725f8c58a7b32159]
def coN62:List BF64:=[elt 0x4b2b401e7086fa10,elt 0x6f05ec4574d4953e,elt 0x51e47c7bf67a2736,elt 0xad85cf4365b06112,elt 0x95528c0cbf09a791,elt 0xa0c9150814d29472]
def coa62:BF64:=elt 0xa20d7ac232404d90
def cob62:BF64:=elt 0x84e82c665595461e
def coj62:BF64:=elt 0x53e9be885817eb3
def cok62:List BF64:=[elt 0xc82075be007ffdae]
def com62:BF64:=elt 0x17678c906595e007
def con62:BF64:=elt 0x88a7217c3afe2539
def coc62:List BF64:=[elt 0x81f822acbd5db42c,elt 0xa94204003fb67fbf,elt 0x3c6495f85f3f2d1c,elt 0xb8c651b25127c18b,elt 0xec3674ece640f440,elt 1]
def cod62:BF64:=elt 0x1c740c6c5c45162d
def cog62:BF64:=elt 0xfad144225d667a12
def coh62:BF64:=elt 0x5ba1ca98bf494101
def cou62:List BF64:=[elt 0xc955235d1cf7d43b,elt 0x854d1091297aaf7a,elt 0xaf8ff57814e5450f,elt 0x6124d8e3defd0090,elt 0xa0c675c8fb1cf773,elt 0x4f6466dd93a70b31,elt 1]
private lemma rowT62:sq low6 =
    plus (plus coT62 (scale coj62 low6)) (shift 8 cok62):=by decide +kernel
private lemma rowN62:sq coT62 =
    plus (plus coN62 (scale com62 coT62)) (scale con62 low6):=by decide +kernel
private lemma rowV62:high6 =
    plus (plus (plus coV62 (scale coa62 low6)) (scale cob62 coT62)) (shift 8 coc62):=by decide +kernel
private lemma rowW62:sq high6 =
    plus (plus (plus (plus coW62 (scale coh62 coV62)) (scale cod62 low6))
      (scale cog62 coT62)) (shift 8 cou62):=by decide +kernel
variable {F:Type} [Field F] [CharP F 2] [IsAlgClosed F]
private lemma u34 (z:F) : ∃ q:F[X],C z = q^256:=by obtain ⟨q,e⟩:=IsAlgClosed.exists_pow_nat_eq z (n:=256) (by decide);exact ⟨C q,by rw[<- map_pow,e]⟩
lemma uASq (η:BF64 →+* F) :
    let L:=linear η low6;let R:=linear η high6
    ∃ T V W N a b j k m n c d g h u t:F[X],
    T.natDegree=64 /\ V.natDegree=32 /\ W.natDegree=16 /\ N.natDegree<=32 /\
    a≠0 /\ b≠0 /\ (d-a*h)≠0 /\ a.natDegree=0 /\ b.natDegree=0 /\ d.natDegree=0 /\
    g.natDegree=0 /\ h.natDegree=0 /\ (∃x,a=x^256) /\ (∃x,b=x^256) /\
    (∃x,j=x^256) /\ (∃x,k=x^256) /\ (∃x,m=x^256) /\ (∃x,n=x^256) /\
    (∃x,c=x^256) /\ (∃x,d=x^256) /\ (∃x,g=x^256) /\ (∃x,h=x^256) /\
    (∃x,u=x^256) /\ (∃x,t=x^256) /\
    L^2 = T + j*L + k /\ T^2 = N + m*T+n*L+t /\
    R= V + a*L+b*T+c /\ R^2= W+h*V+d*L+g*T+u /\
    T=linear η coT62 /\
    V=linear η coV62 /\
    W=linear η coW62 /\
    N=linear η coN62 /\
    a=C (η coa62) /\
    b=C (η cob62) /\
    j=C (η coj62) /\
    k=(linear η cok62)^256 /\
    m=C (η com62) /\
    n=C (η con62) /\
    c=(linear η coc62)^256 /\
    d=C (η cod62) /\
    g=C (η cog62) /\
    h=C (η coh62) /\
    u=(linear η cou62)^256 /\
    t=0:=by
  let σ:BF64 →+* F[X]:=C.comp η
  have e {c:BF64} (n:c ≠ 0) : σ c ≠ 0 :=
    C_ne_zero.mpr ((map_ne_zero η).mpr n)
  refine ⟨linear η coT62,linear η coV62,linear η coW62,linear η coN62,
    σ coa62,σ cob62,σ coj62,(linear η cok62)^256,σ com62,σ con62,
    (linear η coc62)^256,σ cod62,σ cog62,σ coh62,(linear η cou62)^256,0,
    udv η coT62 6 (by decide) (by decide +kernel),
    udv η coV62 5 (by decide) (by decide +kernel),
    udv η coW62 4 (by decide) (by decide +kernel),
    ujC η coN62 5 (by decide),
    e (by decide +kernel),e (by decide +kernel),?_,
    natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,
    u34 _,u34 _,u34 _,⟨_,rfl⟩,u34 _,u34 _,⟨_,rfl⟩,
    u34 _,u34 _,u34 _,⟨_,rfl⟩,⟨0,by simp⟩,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  . rw[<- map_mul,<- map_sub]
    exact e (by decide +kernel)
  . change (ucw.leval σ low6 Polynomial.X)^2 = _
    rw[<- ucw.lsq,rowT62,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lshift]
    rfl
  . change (ucw.leval σ coT62 Polynomial.X)^2 = _
    rw[<- ucw.lsq,rowN62,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,add_zero]
    rfl
  . change ucw.leval σ high6 Polynomial.X = _
    rw[rowV62,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lshift]
    rfl
  . change (ucw.leval σ high6 Polynomial.X)^2 = _
    rw[<- ucw.lsq,rowW62,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lscale,ucw.lshift]
    rfl
lemma uBhp (η:BF64 →+* F) :
    let L:=linear η low6;let R:=linear η high6
    ∃ T V W N a b j k m n c d g h u t:F[X],
    T.natDegree=64 /\ V.natDegree=32 /\ W.natDegree=16 /\ N.natDegree<=32 /\
    a≠0 /\ b≠0 /\ (d-a*h)≠0 /\ a.natDegree=0 /\ b.natDegree=0 /\ d.natDegree=0 /\
    g.natDegree=0 /\ h.natDegree=0 /\ (∃x,a=x^256) /\ (∃x,b=x^256) /\
    (∃x,j=x^256) /\ (∃x,k=x^256) /\ (∃x,m=x^256) /\ (∃x,n=x^256) /\
    (∃x,c=x^256) /\ (∃x,d=x^256) /\ (∃x,g=x^256) /\ (∃x,h=x^256) /\
    (∃x,u=x^256) /\ (∃x,t=x^256) /\
    L^2 = T + j*L + k /\ T^2 = N + m*T+n*L+t /\
    R= V + a*L+b*T+c /\ R^2= W+h*V+d*L+g*T+u:=by
  obtain ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,Hq⟩:=uASq η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,_⟩:=Hq;exact ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩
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
private abbrev udnG (q:ℕ)(a:F[X]):=∃ z:F[X],a = z ^ q
private lemma udnG.add {e:ℕ} {a b:F[X]}(u:udnG (2 ^ e) a)(v:udnG (2 ^ e) b) :
    udnG (2 ^ e) (a + b):=by obtain ⟨x,rfl⟩:=u;obtain ⟨y,rfl⟩:=v;exact ⟨x + y,by rw[add_pow_char_pow _ _ 2]⟩
private lemma udnG.sub {e:ℕ} {a b:F[X]}(u:udnG (2 ^ e) a)(v:udnG (2 ^ e) b) :
    udnG (2 ^ e) (a - b):=by
  rw[sub_eq_add_neg,CharTwo.neg_eq];exact udnG.add u v
private lemma udnG.mul {q:ℕ} {a b:F[X]}(u:udnG q a)(v:udnG q b) :
    udnG q (a * b):=by
  obtain ⟨x,rfl⟩:=u;obtain ⟨y,rfl⟩:=v;exact ⟨x * y,by rw[mul_pow]⟩
private lemma udnG.pow (q:ℕ)(a:F[X]) : udnG q (a ^ q):=⟨a,rfl⟩
def udn (a:F[X]):=∃ z:F[X],a = z^256
private lemma udn.add {a b:F[X]}(u:udn a)(v:udn b) : udn (a+b):=u2Q u v
private lemma udn.sub {a b:F[X]}(u:udn a)(v:udn b) : udn (a-b):=udnG.sub (e:=8) u v
private lemma udn.mul {a b:F[X]}(u:udn a)(v:udn b) : udn (a*b):=uAiU u v
private lemma udn.pow (a:F[X]) : udn (a^256):=⟨a,rfl⟩
private lemma uAz8_G (q:ℕ)(k:q ≠ 0) {a b c d e f g h i:F[X]}(o:udnG q a)(p:udnG q b)(r:udnG q c)(s:udnG q d)(t:udnG q e)(v:udnG q f)(w:udnG q g)(x:udnG q h)(y:udnG q i)(A B C D E G H J K:F[X])(n:A≠0 /\ B≠0 /\ C≠0 /\ D≠0 /\ E≠0 /\ G≠0 /\ H≠0 /\ J≠0 /\ K≠0)(l:Function.Injective (fun j:Fin 9 =>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j % q))(m:a*A+b*B+c*C+d*D+e*E+f*G+g*H+h*J+i*K=0):
    a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0:=by obtain ⟨a,rfl⟩:=o;obtain ⟨b,rfl⟩:=p;obtain ⟨c,rfl⟩:=r;obtain ⟨d,rfl⟩:=s;obtain ⟨e,rfl⟩:=t;obtain ⟨f,rfl⟩:=v;obtain ⟨g,rfl⟩:=w;obtain ⟨h,rfl⟩:=x;obtain ⟨i,rfl⟩:=y;obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=indep9_G q k a b c d e f g h i A B C D E G H J K n l m;simp[zero_pow k]
private lemma mod_add_inj {m q x y:ℕ}(a:x < m)(b:y < m)(h : (q + x) % m = (q + y) % m) : x = y:=by have h2:x % m = y % m:=Nat.ModEq.add_left_cancel' q h;rwa[Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at h2
private lemma mod_diff_lt2 {m a b:ℕ}(j : 0 < m)(h:a % m = b % m)(g:a < b + 2 * m)(i:b < a + 2 * m) :
    a = b \/ a + m = b \/ b + m = a:=by
  have h1:m * (a / m) + a % m = a:=Nat.div_add_mod a m;have h2:m * (b / m) + b % m = b:=Nat.div_add_mod b m;have d:a / m < b / m + 2:=by nlinarith
  have f:b / m < a / m + 2:=by nlinarith
  have c:a / m = b / m \/ a / m + 1 = b / m \/ b / m + 1 = a / m:=by omega
  rcases c with e | e | e
  . left;nlinarith
  . right;left;nlinarith
  . right;right;nlinarith
private lemma uBky_G (M q v w:ℕ)(d:0<M)(l:0<v)(k:v<2*M)(wp:0<w)(wl:w<4*M)(g:w≠2*M)(f:w≠v)(e:w<v+2*M) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q+4*M,q+2*M,q+v,q+w,q+6*M,q+4*M+v,q+4*M+w,q+2*M+max v w] j % (8*M)):=by
  let P:Fin 9->ℕ:=![0,4*M,2*M,v,w,6*M,4*M+v,4*M+w,2*M+max v w];have c:Function.Injective P:=by intro i j;fin_cases i <;> fin_cases j <;> simp[P] <;> omega
  have a (j:Fin 9) : P j < 8*M:=by fin_cases j <;> simp[P] <;> omega
  have b:![q,q+4*M,q+2*M,q+v,q+w,q+6*M,q+4*M+v,q+4*M+w,q+2*M+max v w] =
      fun j=>q+P j:=by funext j;fin_cases j <;> simp[P,add_assoc]
  intro i j h;rw[b] at h
  exact c (mod_add_inj (a i) (a j) h)
private lemma ndne62 {p:F[X]} {n:ℕ}(a:p.natDegree=n)(h:0<n) : p≠0:=by intro z;rw[z,natDegree_zero] at a;omega
noncomputable section
private def help62 (T V N E b:F[X]):=T*(V*E)+b*N*E^2
private lemma gridG (M e:ℕ)(hM : 0 < M)(hq : 8 * M = 2 ^ e)
    {E L T V W N a b D G:F[X]} {v w:ℕ}(k:E≠0)(j:L.natDegree=4*M)(dt:T.natDegree=2*M)(dv:V.natDegree=E.natDegree+v)(m:W.natDegree=2*E.natDegree+w)(dn:N.natDegree<=M)(vp:0<v)(vl:v<2*M)(wp:0<w)(wl:w<4*M)(nw:w≠2*M)(ne:w≠v)(lt:w<v+2*M)(f:a≠0)(bn:b≠0)(Dn:D≠0)(da:a.natDegree=0)(db:b.natDegree=0)(dD:D.natDegree=0)(dG:G.natDegree=0)
    {o r s t x y z aa ab:F[X]}(ad:udnG (2^e) o)(ae:udnG (2^e) r)(af:udnG (2^e) s)(ag:udnG (2^e) t)(ah:udnG (2^e) x)(ai:udnG (2^e) y)(aj:udnG (2^e) z)(ak:udnG (2^e) aa)(al:udnG (2^e) ab)(eq:o*E^2+r*(L*E^2)+s*(T*E^2)+t*(V*E)+x*W+
      y*(a*L*T*E^2+help62 T V N E b)+
      z*(a*L*(V*E)-b*help62 T V N E b)+
      aa*(a*L*W-G*help62 T V N E b)+
      ab*(a*(T*W+G*N*E^2)-D*help62 T V N E b)=0):
    o=0/\r=0/\s=0/\t=0/\x=0/\y=0/\z=0/\aa=0/\ab=0:=by
  have d:=ndne62 j (by omega)
  have i:=ndne62 dt (by omega)
  have n:=ndne62 dv (by omega)
  have wn:=ndne62 m (by omega)
  have g:=pow_ne_zero 2 k;let U:=help62 T V N E b;have l:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2;have d1:(L*E^2).natDegree=2*E.natDegree+4*M:=by rw[natDegree_mul d g,l,j];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+2*M:=by rw[natDegree_mul i g,l,dt];omega
  have d3:(V*E).natDegree=2*E.natDegree+v:=by rw[natDegree_mul n k,dv];omega
  have ac (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree<=2*E.natDegree+M :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du:U.natDegree=2*E.natDegree+2*M+v:=by
    have h:(T*(V*E)).natDegree=2*E.natDegree+2*M+v:=by
      rw[natDegree_mul i (mul_ne_zero n k),dt,d3];omega
    have:=ac b db;unfold U help62
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un:=ndne62 du (by omega)
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+6*M:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+6*M:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero f d) i) g,
        natDegree_mul (mul_ne_zero f d) i,natDegree_mul f d,l,dt,da,j];omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=2*E.natDegree+4*M+v:=by
    have h:(a*L*(V*E)).natDegree=2*E.natDegree+4*M+v:=by
      rw[natDegree_mul (mul_ne_zero f d) (mul_ne_zero n k),natDegree_mul f d,da,j,d3];omega
    have am:=natDegree_mul_le (p:=b) (q:=U);exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7:(a*L*W-G*U).natDegree=2*E.natDegree+4*M+w:=by
    have h:(a*L*W).natDegree=2*E.natDegree+4*M+w:=by
      rw[natDegree_mul (mul_ne_zero f d) wn,natDegree_mul f d,da,j,m];omega
    have am:=natDegree_mul_le (p:=G) (q:=U);exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=2*E.natDegree+2*M+max v w:=by
    have h:(T*W).natDegree=2*E.natDegree+2*M+w:=by rw[natDegree_mul i wn,dt,m];omega
    have:=ac G dG
    have h':(T*W+G*N*E^2).natDegree=2*E.natDegree+2*M+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    have ha:=natDegree_mul f (ndne62 h' (by omega))
    have hd:=natDegree_mul Dn un
    by_cases hv:v<w
    . rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
    rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)];omega
  refine uAz8_G (2^e) (pow_ne_zero e (by decide)) ad ae af ag ah ai aj ak al (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨g,mul_ne_zero d g,mul_ne_zero i g,mul_ne_zero n k,wn,
      ndne62 d5 (by omega),ndne62 d6 (by omega),ndne62 d7 (by omega),ndne62 d8 (by omega)⟩ ?_ eq
  rw[l,d1,d2,d3,m,d5,d6,d7,d8,<-hq];exact uBky_G M _ _ _ hM vp vl wp wl nw ne lt
private lemma uBAX_G (M e:ℕ)(hM : 0 < M)(hq : 8 * M = 2 ^ e)
    {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}(en:E≠0)(dl:L.natDegree=4*M)(dt:T.natDegree=2*M)(dv:V.natDegree=E.natDegree+v)(dw:W.natDegree=2*E.natDegree+w)(dn:N.natDegree<=M)(vp:0<v)(vl:v<2*M)(wp:0<w)(wl:w<4*M)(nw:w≠2*M)(ne:w≠v)(lt:w<v+2*M)(an:a≠0)(bn:b≠0)(Dn:d-a*h≠0)(da:a.natDegree=0)(db:b.natDegree=0)(dd:d.natDegree=0)(dg:g.natDegree=0)(dh:h.natDegree=0)(i:udnG (2^e) a)(pb:udnG (2^e) b)(pj:udnG (2^e) j)(pk:udnG (2^e) k)(pm:udnG (2^e) m)(pn:udnG (2^e) n)(pc:udnG (2^e) c)(pd:udnG (2^e) d)(pg:udnG (2^e) g)(z:udnG (2^e) h)(pu:udnG (2^e) u)(pt:udnG (2^e) t)(ll:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)(rv:R=V+(a*L+b*T+c)*E)(au:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)(ad af ag ae aa ab p l o:F[X])(aj:ad^(2^e)*E^2+af^(2^e)*R*E+ag^(2^e)*R^2+
       ae^(2^e)*L*E^2+aa^(2^e)*L*R*E+ab^(2^e)*L*R^2+
       p^(2^e)*L^2*E^2+l^(2^e)*L^2*R*E+o^(2^e)*L^2*R^2=0):
    ad=0/\af=0/\ag=0/\ae=0/\aa=0/\ab=0/\p=0/\l=0/\o=0:=by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  let f:=udnG.pow (F:=F) (2^e);let am:=udnG.add (f ad) (udnG.mul pk (f p));let ao:=udnG.add (f ae) (udnG.mul pj (f p));let ap:=f p;let ac:=udnG.add (f af) (udnG.mul pk (f l));let ah:=udnG.add (f aa) (udnG.mul pj (f l));let ai:=f l;let s:=udnG.add (f ag) (udnG.mul pk (f o));let x:=udnG.add (f ab) (udnG.mul pj (f o));let y:=f o;have pB:=udnG.add (udnG.mul i ah) (udnG.mul pd x);have pC:=udnG.add (udnG.mul pb ai) (udnG.mul pg y);have pD:=udnG.sub pd (udnG.mul i z);have pG:=udnG.sub pg (udnG.mul pb z);have A0:=udnG.add (udnG.add (udnG.add (udnG.add am (udnG.mul pc ac)) (udnG.mul pu s)) (udnG.mul pB pk)) (udnG.mul pC pt);have A1:=udnG.add (udnG.add (udnG.add (udnG.add (udnG.add ao (udnG.mul pc ah)) (udnG.mul pu x)) (udnG.add (udnG.mul i ac) (udnG.mul pd s))) (udnG.mul pB pj)) (udnG.mul pC pn);have A2:=udnG.add (udnG.add (udnG.add (udnG.add (udnG.add ap (udnG.mul pc ai)) (udnG.mul pu y)) (udnG.add (udnG.mul pb ac) (udnG.mul pg s))) pB) (udnG.mul pC pm);have aq:=udnG.add ac (udnG.mul z s);have ak:=udnG.add ah (udnG.mul z x);have ar:=udnG.add ai (udnG.mul z y);have al:=udnG.add (udnG.add (udnG.add (udnG.mul pb ak) (udnG.mul i ar)) (udnG.mul pG x)) (udnG.mul pD y)
  have q:=gridG M e hM hq en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dD dG
    (udnG.mul i A0) (udnG.mul i A1) (udnG.mul i A2) (udnG.mul i aq) (udnG.mul i s) al ak x y (by
      unfold help62;rw[ll] at aj;rw[au,rv] at aj
      linear_combination a * (aj - (a * (aa^(2^e) + j * l^(2^e)) + d * (ab^(2^e) + j * o^(2^e))) * E^2 * ll -
        (b * l^(2^e) + g * o^(2^e)) * E^2 * tt))
  obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q;simp only[an,mul_eq_zero,false_or] at r0 r1 r2 r3 r6;rw[r4,r7,r8] at r;simp only[mul_zero,zero_mul,add_zero,zero_add,an,mul_eq_zero,false_or] at r;simp only[r8,mul_zero,zero_mul,add_zero,zero_add] at r7 r6;simp only[r,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r4;simp only[r,r6,r8,mul_zero,zero_mul,add_zero,zero_add] at r3;simp only[r,r3,r4,r6,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r2;simp only[r,r2,r3,r4,r6,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r1 r0
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r,eq_zero_of_pow_eq_zero r8⟩
lemma uBAX {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}(en:E≠0)(dl:L.natDegree=128)(dt:T.natDegree=64)(dv:V.natDegree=E.natDegree+v)(dw:W.natDegree=2*E.natDegree+w)(dn:N.natDegree<=32)(vp:0<v)(vl:v<64)(wp:0<w)(wl:w<128)(nw:w≠64)(ne:w≠v)(lt:w<v+64)(an:a≠0)(bn:b≠0)(z:d-a*h≠0)(da:a.natDegree=0)(db:b.natDegree=0)(dd:d.natDegree=0)(dg:g.natDegree=0)(dh:h.natDegree=0)(pa:udn a)(pb:udn b)(pj:udn j)(pk:udn k)(pm:udn m)(pn:udn n)(pc:udn c)(pd:udn d)(pg:udn g)(ph:udn h)(pu:udn u)(pt:udn t)(ll:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)(rv:R=V+(a*L+b*T+c)*E)(y:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)(e l q f o r i p s:F[X])(x:e^256*E^2+l^256*R*E+q^256*R^2+
       f^256*L*E^2+o^256*L*R*E+r^256*L*R^2+
       i^256*L^2*E^2+p^256*L^2*R*E+s^256*L^2*R^2=0):
    e=0/\l=0/\q=0/\f=0/\o=0/\r=0/\i=0/\p=0/\s=0:=
  uBAX_G 32 8 (by decide) rfl en dl dt dv dw dn vp vl wp wl nw ne lt an bn z da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv y e l q f o r i p s x
open ucw uoI
lemma uAz7 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e≠0)(_cop:IsCoprime p e)(_lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))(hi:max e.natDegree p.natDegree <= 58)(ag:p.natDegree≠e.natDegree+8)(ae:p.natDegree≠e.natDegree+16)(af:p.natDegree≠e.natDegree+32)(f o z i s aa l y ab:F[X])(ac:let L:=linear η low6;let r:=e*linear η high6+p
         f^256*e^2+o^256*r*e+z^256*r^2+
         i^256*L*e^2+s^256*L*r*e+aa^256*L*r^2+
         l^256*L^2*e^2+y^256*L^2*r*e+ab^256*L^2*r^2=0):
    f=0/\o=0/\z=0/\i=0/\s=0/\aa=0/\l=0/\y=0/\ab=0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uBhp η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩:=Hq;let L:=linear η low6;let R:=e*linear η high6+p;have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2;let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e;let v:=max 32 (p.natDegree-e.natDegree);let w:=max 16 (2*p.natDegree-2*e.natDegree)
  have dv:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul en (ndne62 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree<e.natDegree+32
    . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (ndne62 dw0 (by decide))
    rw[natDegree_pow] at j;have d0:=natDegree_pow p 2;have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+8
      . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;unfold w at *;rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L;rw[rr];ring
  have ad:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAX en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv ad f o z i s aa l y ab ac
lemma uAz7_75 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e≠0)(_cop:IsCoprime p e)(_lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))(hi:p.natDegree < e.natDegree + 64)(ag:p.natDegree≠e.natDegree+8)(ae:p.natDegree≠e.natDegree+16)(af:p.natDegree≠e.natDegree+32)(f o z i s aa l y ab:F[X])(ac:let L:=linear η low6;let r:=e*linear η high6+p
         f^256*e^2+o^256*r*e+z^256*r^2+
         i^256*L*e^2+s^256*L*r*e+aa^256*L*r^2+
         l^256*L^2*e^2+y^256*L^2*r*e+ab^256*L^2*r^2=0):
    f=0/\o=0/\z=0/\i=0/\s=0/\aa=0/\l=0/\y=0/\ab=0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uBhp η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩:=Hq;let L:=linear η low6;let R:=e*linear η high6+p;have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2;let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e;let v:=max 32 (p.natDegree-e.natDegree);let w:=max 16 (2*p.natDegree-2*e.natDegree)
  have dv:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul en (ndne62 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree<e.natDegree+32
    . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (ndne62 dw0 (by decide))
    rw[natDegree_pow] at j;have d0:=natDegree_pow p 2;have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+8
      . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;unfold w at *;rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L;rw[rr];ring
  have ad:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAX en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv ad f o z i s aa l y ab ac
private lemma uCno_G (M q v w r:ℕ)(c:0<M)(m:q<v+M)(l:v<q+2*M)(wp:q<w+M)(wl:w<q+4*M)(k:w≠q+2*M)(e:w≠v)(d:w<v+2*M)(f:v<w+2*M)(g:v≠q)(nu:w≠q)(a:r=w\/r=max v w) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q+4*M,q+2*M,v,w,q+6*M,4*M+v,4*M+w,2*M+r] j % (8*M)):=by
  have b:q<r+M /\ r<q+4*M /\ r≠q /\ r≠q+2*M /\ w<r+2*M /\ v<r+2*M /\ r<w+2*M /\ r<v+2*M:=by omega
  clear a;intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | rfl | (have:=mod_diff_lt2 (by omega : 0 < 8*M) h (by omega) (by omega);omega)
private lemma uCnw_G (M e:ℕ)(hM : 0 < M)(hq : 8 * M = 2 ^ e)
    {E L T V W N a b D G:F[X]} {v w:ℕ}(k:E≠0)(j:L.natDegree=4*M)(dt:T.natDegree=2*M)(dv:V.natDegree+E.natDegree=v)(dw:W.natDegree=w)(dn:N.natDegree<=M)(n:V≠0)(wn:W≠0)(vp:2*E.natDegree<v+M)(vl:v<2*E.natDegree+2*M)(wp:2*E.natDegree<w+M)(wl:w<2*E.natDegree+4*M)(nw:w≠2*E.natDegree+2*M)(ne:w≠v)(lt:w<v+2*M)(nl:v<w+2*M)(nv:v≠2*E.natDegree)(nu:w≠2*E.natDegree)(f:a≠0)(bn:b≠0)(da:a.natDegree=0)(db:b.natDegree=0)(dD:D.natDegree=0)(dG:G.natDegree=0)
    {o s t x y z aa ab ac:F[X]}(ae:udnG (2^e) o)(af:udnG (2^e) s)(ag:udnG (2^e) t)(ah:udnG (2^e) x)(ai:udnG (2^e) y)(aj:udnG (2^e) z)(ak:udnG (2^e) aa)(al:udnG (2^e) ab)(am:udnG (2^e) ac)(eq:o*E^2+s*(L*E^2)+t*(T*E^2)+x*(V*E)+y*W+
      z*(a*L*T*E^2+help62 T V N E b)+
      aa*(a*L*(V*E)-b*help62 T V N E b)+
      ab*(a*L*W-G*help62 T V N E b)+
      ac*(a*(T*W+G*N*E^2)-D*help62 T V N E b)=0):
    o=0/\s=0/\t=0/\x=0/\y=0/\z=0/\aa=0/\ab=0/\ac=0:=by
  have d:=ndne62 j (by omega)
  have i:=ndne62 dt (by omega)
  have g:=pow_ne_zero 2 k;let U:=help62 T V N E b;have m:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2;have d1:(L*E^2).natDegree=2*E.natDegree+4*M:=by rw[natDegree_mul d g,m,j];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+2*M:=by rw[natDegree_mul i g,m,dt];omega
  have d3:(V*E).natDegree=v:=by rw[natDegree_mul n k,dv]
  have ad (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree<=2*E.natDegree+M :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du:U.natDegree=2*M+v:=by
    have h:(T*(V*E)).natDegree=2*M+v:=by rw[natDegree_mul i (mul_ne_zero n k),dt,d3]
    have:=ad b db;unfold U help62
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un:=ndne62 du (by omega)
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+6*M:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+6*M:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero f d) i) g,
        natDegree_mul (mul_ne_zero f d) i,natDegree_mul f d,m,dt,da,j];omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=4*M+v:=by
    have h:(a*L*(V*E)).natDegree=4*M+v:=by
      rw[natDegree_mul (mul_ne_zero f d) (mul_ne_zero n k),natDegree_mul f d,da,j,d3];omega
    have an:=natDegree_mul_le (p:=b) (q:=U);exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7:(a*L*W-G*U).natDegree=4*M+w:=by
    have h:(a*L*W).natDegree=4*M+w:=by
      rw[natDegree_mul (mul_ne_zero f d) wn,natDegree_mul f d,da,j,dw];omega
    have an:=natDegree_mul_le (p:=G) (q:=U);exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  let r:=if D=0 then w else max v w;have dr:r=w\/r=max v w:=by unfold r;split<;>simp
  have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=2*M+r:=by
    have h:(T*W).natDegree=2*M+w:=by rw[natDegree_mul i wn,dt,dw]
    have:=ad G dG
    have h':(T*W+G*N*E^2).natDegree=2*M+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    have ha:=natDegree_mul f (ndne62 h' (by omega))
    by_cases l:D=0
    . unfold r;rw[if_pos l,l,zero_mul,sub_zero];omega
    unfold r;rw[if_neg l]
    have hd:=natDegree_mul l un
    by_cases hv:v<w
    . rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
    rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)];omega
  refine uAz8_G (2^e) (pow_ne_zero e (by decide)) ae af ag ah ai aj ak al am (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨g,mul_ne_zero d g,mul_ne_zero i g,mul_ne_zero n k,wn,
      ndne62 d5 (by omega),ndne62 d6 (by omega),ndne62 d7 (by omega),ndne62 d8 (by omega)⟩ ?_ eq
  rw[d5,d6,d7,d8,d1,d2,d3,dw,m,<-hq];exact uCno_G M _ _ _ _ hM vp vl wp wl nw ne lt nl nv nu dr
private lemma uBAw_G (M e:ℕ)(hM : 0 < M)(hq : 8 * M = 2 ^ e)
    {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}(en:E≠0)(dl:L.natDegree=4*M)(dt:T.natDegree=2*M)(dv:V.natDegree+E.natDegree=v)(dw:W.natDegree=w)(dn:N.natDegree<=M)(vn:V≠0)(wn:W≠0)(vp:2*E.natDegree<v+M)(vl:v<2*E.natDegree+2*M)(wp:2*E.natDegree<w+M)(wl:w<2*E.natDegree+4*M)(nw:w≠2*E.natDegree+2*M)(ne:w≠v)(lt:w<v+2*M)(nl:v<w+2*M)(nv:v≠2*E.natDegree)(nu:w≠2*E.natDegree)(an:a≠0)(bn:b≠0)(da:a.natDegree=0)(db:b.natDegree=0)(dd:d.natDegree=0)(dg:g.natDegree=0)(dh:h.natDegree=0)(i:udnG (2^e) a)(pb:udnG (2^e) b)(pj:udnG (2^e) j)(pk:udnG (2^e) k)(pm:udnG (2^e) m)(pn:udnG (2^e) n)(pc:udnG (2^e) c)(pd:udnG (2^e) d)(pg:udnG (2^e) g)(z:udnG (2^e) h)(pu:udnG (2^e) u)(pt:udnG (2^e) t)(ll:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)(rv:R=V+(a*L+b*T+c)*E)(au:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)(ad af ag ae aa ab p l o:F[X])(aj:ad^(2^e)*E^2+af^(2^e)*R*E+ag^(2^e)*R^2+
       ae^(2^e)*L*E^2+aa^(2^e)*L*R*E+ab^(2^e)*L*R^2+
       p^(2^e)*L^2*E^2+l^(2^e)*L^2*R*E+o^(2^e)*L^2*R^2=0):
    ad=0/\af=0/\ag=0/\ae=0/\aa=0/\ab=0/\p=0/\l=0/\o=0:=by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  let f:=udnG.pow (F:=F) (2^e);let am:=udnG.add (f ad) (udnG.mul pk (f p));let ao:=udnG.add (f ae) (udnG.mul pj (f p));let ap:=f p;let ac:=udnG.add (f af) (udnG.mul pk (f l));let ah:=udnG.add (f aa) (udnG.mul pj (f l));let ai:=f l;let s:=udnG.add (f ag) (udnG.mul pk (f o));let x:=udnG.add (f ab) (udnG.mul pj (f o));let y:=f o;have pB:=udnG.add (udnG.mul i ah) (udnG.mul pd x);have pC:=udnG.add (udnG.mul pb ai) (udnG.mul pg y);have pD:=udnG.sub pd (udnG.mul i z);have pG:=udnG.sub pg (udnG.mul pb z);have A0:=udnG.add (udnG.add (udnG.add (udnG.add am (udnG.mul pc ac)) (udnG.mul pu s)) (udnG.mul pB pk)) (udnG.mul pC pt);have A1:=udnG.add (udnG.add (udnG.add (udnG.add (udnG.add ao (udnG.mul pc ah)) (udnG.mul pu x)) (udnG.add (udnG.mul i ac) (udnG.mul pd s))) (udnG.mul pB pj)) (udnG.mul pC pn);have A2:=udnG.add (udnG.add (udnG.add (udnG.add (udnG.add ap (udnG.mul pc ai)) (udnG.mul pu y)) (udnG.add (udnG.mul pb ac) (udnG.mul pg s))) pB) (udnG.mul pC pm);have aq:=udnG.add ac (udnG.mul z s);have ak:=udnG.add ah (udnG.mul z x);have ar:=udnG.add ai (udnG.mul z y);have al:=udnG.add (udnG.add (udnG.add (udnG.mul pb ak) (udnG.mul i ar)) (udnG.mul pG x)) (udnG.mul pD y)
  have q:=uCnw_G M e hM hq en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    (udnG.mul i A0) (udnG.mul i A1) (udnG.mul i A2) (udnG.mul i aq) (udnG.mul i s) al ak x y (by
      unfold help62;rw[ll] at aj;rw[au,rv] at aj
      linear_combination a * (aj - (a * (aa^(2^e) + j * l^(2^e)) + d * (ab^(2^e) + j * o^(2^e))) * E^2 * ll -
        (b * l^(2^e) + g * o^(2^e)) * E^2 * tt))
  obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q;simp only[an,mul_eq_zero,false_or] at r0 r1 r2 r3 r6;rw[r4,r7,r8] at r;simp only[mul_zero,zero_mul,add_zero,zero_add,an,mul_eq_zero,false_or] at r;simp only[r8,mul_zero,zero_mul,add_zero,zero_add] at r7 r6;simp only[r,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r4;simp only[r,r6,r8,mul_zero,zero_mul,add_zero,zero_add] at r3;simp only[r,r3,r4,r6,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r2;simp only[r,r2,r3,r4,r6,r7,r8,mul_zero,zero_mul,add_zero,zero_add] at r1 r0
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r,eq_zero_of_pow_eq_zero r8⟩
lemma uBAw {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}(en:E≠0)(dl:L.natDegree=128)(dt:T.natDegree=64)(dv:V.natDegree+E.natDegree=v)(dw:W.natDegree=w)(dn:N.natDegree<=32)(vn:V≠0)(wn:W≠0)(vp:2*E.natDegree<v+32)(vl:v<2*E.natDegree+64)(wp:2*E.natDegree<w+32)(wl:w<2*E.natDegree+128)(nw:w≠2*E.natDegree+64)(ne:w≠v)(lt:w<v+64)(nl:v<w+64)(nv:v≠2*E.natDegree)(nu:w≠2*E.natDegree)(z:a≠0)(bn:b≠0)(da:a.natDegree=0)(db:b.natDegree=0)(dd:d.natDegree=0)(dg:g.natDegree=0)(dh:h.natDegree=0)(pa:udn a)(pb:udn b)(pj:udn j)(pk:udn k)(pm:udn m)(pn:udn n)(pc:udn c)(pd:udn d)(pg:udn g)(ph:udn h)(pu:udn u)(pt:udn t)(ll:L^2=T+j*L+k)(tt:T^2=N+m*T+n*L+t)(rv:R=V+(a*L+b*T+c)*E)(y:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)(e l q f o r i p s:F[X])(x:e^256*E^2+l^256*R*E+q^256*R^2+
       f^256*L*E^2+o^256*L*R*E+r^256*L*R^2+
       i^256*L^2*E^2+p^256*L^2*R*E+s^256*L^2*R^2=0):
    e=0/\l=0/\q=0/\f=0/\o=0/\r=0/\i=0/\p=0/\s=0:=
  uBAw_G 32 8 (by decide) rfl en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu z bn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv y e l q f o r i p s x
private lemma uAz8_12_G (q:ℕ)(i:q ≠ 0) {x0 x1 x2 x3 y0 b c d e f g h:F[X]}(p0:udnG q x0)(p1:udnG q x1)(p2:udnG q x2)(r:udnG q x3)(s:udnG q y0)(t:udnG q b)(v:udnG q c)(x:udnG q d)(y:udnG q e)(z:udnG q f)(l:udnG q g)(m:udnG q h)(P:Fin 12 -> F[X])(p : ∀ j,P j ≠ 0)(n:Function.Injective (fun j:Fin 12=>(P j).natDegree % q))(o:x0 * P 0 + x1 * P 1 + x2 * P 2 + x3 * P 3 +
          y0 * P 4 + b * P 5 + c * P 6 + d * P 7 +
          e * P 8 + f * P 9 + g * P 10 + h * P 11 = 0) :
    x0 = 0 /\ x1 = 0 /\ x2 = 0 /\ x3 = 0 /\
    y0 = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\
    e = 0 /\ f = 0 /\ g = 0 /\ h = 0:=by
  obtain ⟨a0,rfl⟩:=p0;obtain ⟨a1,rfl⟩:=p1;obtain ⟨a2,rfl⟩:=p2;obtain ⟨a3,rfl⟩:=r
  obtain ⟨b0,rfl⟩:=s;obtain ⟨b1,rfl⟩:=t;obtain ⟨b2,rfl⟩:=v;obtain ⟨b3,rfl⟩:=x
  obtain ⟨c0,rfl⟩:=y;obtain ⟨c1,rfl⟩:=z;obtain ⟨c2,rfl⟩:=l;obtain ⟨c3,rfl⟩:=m
  let w:Fin 12 -> F[X]:=![a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3]
  have k : (∑ j:Fin 12,(w j) ^ q * P j) = 0:=by
    rw[show (∑ j:Fin 12,(w j) ^ q * P j) =
      a0 ^ q * P 0 + a1 ^ q * P 1 + a2 ^ q * P 2 + a3 ^ q * P 3 +
      b0 ^ q * P 4 + b1 ^ q * P 5 + b2 ^ q * P 6 + b3 ^ q * P 7 +
      c0 ^ q * P 8 + c1 ^ q * P 9 + c2 ^ q * P 10 + c3 ^ q * P 11 by
      simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,w,
        Matrix.cons_val_zero,Matrix.cons_val_succ]
      change a0 ^ q * P 0 + (a1 ^ q * P 1 + (a2 ^ q * P 2 + (a3 ^ q * P 3 +
        (b0 ^ q * P 4 + (b1 ^ q * P 5 + (b2 ^ q * P 6 + (b3 ^ q * P 7 +
        (c0 ^ q * P 8 + (c1 ^ q * P 9 + (c2 ^ q * P 10 + c3 ^ q * P 11)))))))))) = _
      ring]
    exact o
  have a:=uCOC_G q i w P p n k;have h0:a0 = 0:=a 0;have h1:a1 = 0:=a 1;have h2:a2 = 0:=a 2;have h3:a3 = 0:=a 3
  have h4:b0 = 0:=a 4;have h5:b1 = 0:=a 5;have h6:b2 = 0:=a 6;have h7:b3 = 0:=a 7
  have h8:c0 = 0:=a 8;have h9:c1 = 0:=a 9;have h10:c2 = 0:=a 10;have h11:c3 = 0:=a 11
  simp[h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,zero_pow i]
private lemma uBky34_G (M q v w:ℕ)(a : 0 < M)(k:q < v + M)(g:v < q + 2 * M)(wp:q < w + M)(wl:w < q + 4 * M)(f:w ≠ q + 2 * M)(c:w ≠ v)(b:w < v + 2 * M)(d:v < w + 2 * M)(e:v ≠ q)(nu:w ≠ q) :
    Function.Injective (fun j:Fin 12 =>
      ![q,q + 4 * M,q + 2 * M,q + 6 * M,v,4 * M + v,2 * M + v,6 * M + v,
        w,4 * M + w,2 * M + w,6 * M + w] j % (8 * M)):=by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | rfl | (have:=mod_diff_lt2 (by omega : 0 < 8 * M) h (by omega) (by omega);omega)
private lemma gridG_34 (M e:ℕ)(hM : 0 < M)(hq : 8 * M = 2 ^ e)
    {E L T V W N a b D G:F[X]} {v w:ℕ}(k:E ≠ 0)(g:L.natDegree = 4 * M)(dt:T.natDegree = 2 * M)(dv:V.natDegree + E.natDegree = v)(q:W.natDegree = w)(dn:N.natDegree <= M)(l:V ≠ 0)(n:W ≠ 0)(vp : 2 * E.natDegree < v + M)(vl:v < 2 * E.natDegree + 2 * M)(wp : 2 * E.natDegree < w + M)(wl:w < 2 * E.natDegree + 4 * M)(nw:w ≠ 2 * E.natDegree + 2 * M)(ne:w ≠ v)(lt:w < v + 2 * M)(nl:v < w + 2 * M)(nv:v ≠ 2 * E.natDegree)(nu:w ≠ 2 * E.natDegree)(da:a.natDegree = 0)(db:b.natDegree = 0)(dD:D.natDegree = 0)(dG:G.natDegree = 0)
    {x0 x1 x2 x3 y0 r s t x y z z3:F[X]}(p0:udnG (2 ^ e) x0)(p1:udnG (2 ^ e) x1)(p2:udnG (2 ^ e) x2)(p3:udnG (2 ^ e) x3)(p4:udnG (2 ^ e) y0)(p5:udnG (2 ^ e) r)(p6:udnG (2 ^ e) s)(p7:udnG (2 ^ e) t)(p8:udnG (2 ^ e) x)(p9:udnG (2 ^ e) y)(ae:udnG (2 ^ e) z)(af:udnG (2 ^ e) z3)(eq:x0 * E ^ 2 + x1 * (L * E ^ 2) + x2 * (T * E ^ 2) + x3 * (L * T * E ^ 2) +
          y0 * (V * E) + r * (L * (V * E)) +
          s * (T * (V * E) + b * N * E ^ 2) +
          t * (L * T * (V * E) + a * N * E ^ 2 + b * L * N * E ^ 2) +
          x * W + y * (L * W) +
          z * (T * W + G * N * E ^ 2) +
          z3 * (L * T * W + D * N * E ^ 2 + G * L * N * E ^ 2) = 0) :
    x0 = 0 /\ x1 = 0 /\ x2 = 0 /\ x3 = 0 /\
    y0 = 0 /\ r = 0 /\ s = 0 /\ t = 0 /\
    x = 0 /\ y = 0 /\ z = 0 /\ z3 = 0:=by
  have d:=ndne62 g (by omega)
  have f:=ndne62 dt (by omega)
  have i:=pow_ne_zero 2 k;have m : (E ^ 2).natDegree = 2 * E.natDegree:=natDegree_pow E 2;have d1 : (L * E ^ 2).natDegree = 2 * E.natDegree + 4 * M:=by rw[natDegree_mul d i,m,g];omega
  have d2 : (T * E ^ 2).natDegree = 2 * E.natDegree + 2 * M:=by rw[natDegree_mul f i,m,dt];omega
  have d3 : (L * T * E ^ 2).natDegree = 2 * E.natDegree + 6 * M:=by
    rw[natDegree_mul (mul_ne_zero d f) i,natDegree_mul d f,m,g,dt];omega
  have p : (V * E).natDegree = v:=by rw[natDegree_mul l k];omega
  have d5 : (L * (V * E)).natDegree = 4 * M + v:=by rw[natDegree_mul d (mul_ne_zero l k),g,p]
  have o (c:F[X]) (hc:c.natDegree = 0) : (c * N * E ^ 2).natDegree <= 2 * E.natDegree + M :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have aa (c:F[X]) (hc:c.natDegree = 0) : (c * L * N * E ^ 2).natDegree <= 2 * E.natDegree + 5 * M:=by
    have h1 : (c * L).natDegree <= 4 * M:=natDegree_mul_le.trans (by omega)
    have h2 : (c * L * N).natDegree <= 5 * M:=natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by rw[m];omega)
  have d6 : (T * (V * E) + b * N * E ^ 2).natDegree = 2 * M + v:=by
    have h : (T * (V * E)).natDegree = 2 * M + v:=by rw[natDegree_mul f (mul_ne_zero l k),dt,p]
    have:=o b db;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d7 : (L * T * (V * E) + a * N * E ^ 2 + b * L * N * E ^ 2).natDegree = 6 * M + v:=by
    have h : (L * T * (V * E)).natDegree = 6 * M + v:=by
      rw[natDegree_mul (mul_ne_zero d f) (mul_ne_zero l k),natDegree_mul d f,g,dt,p];omega
    have h1:=o a da;have h2:=aa b db
    have h3 : (L * T * (V * E) + a * N * E ^ 2).natDegree = 6 * M + v :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h3
  have d9 : (L * W).natDegree = 4 * M + w:=by rw[natDegree_mul d n,g,q]
  have ab : (T * W + G * N * E ^ 2).natDegree = 2 * M + w:=by
    have h : (T * W).natDegree = 2 * M + w:=by rw[natDegree_mul f n,dt,q]
    have:=o G dG;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have ac : (L * T * W + D * N * E ^ 2 + G * L * N * E ^ 2).natDegree = 6 * M + w:=by
    have h : (L * T * W).natDegree = 6 * M + w:=by
      rw[natDegree_mul (mul_ne_zero d f) n,natDegree_mul d f,g,dt,q];omega
    have h1:=o D dD;have h2:=aa G dG
    have h3 : (L * T * W + D * N * E ^ 2).natDegree = 6 * M + w :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h3
  let P:Fin 12 -> F[X]:=![E ^ 2,L * E ^ 2,T * E ^ 2,L * T * E ^ 2,
    V * E,L * (V * E),T * (V * E) + b * N * E ^ 2,
    L * T * (V * E) + a * N * E ^ 2 + b * L * N * E ^ 2,
    W,L * W,T * W + G * N * E ^ 2,L * T * W + D * N * E ^ 2 + G * L * N * E ^ 2]
  have nn : ∀ j:Fin 12,P j ≠ 0:=by
    intro j;fin_cases j
    . exact i
    . exact mul_ne_zero d i
    . exact mul_ne_zero f i
    . exact mul_ne_zero (mul_ne_zero d f) i
    . exact mul_ne_zero l k
    . exact mul_ne_zero d (mul_ne_zero l k)
    . exact ndne62 d6 (by omega)
    . exact ndne62 d7 (by omega)
    . exact n
    . exact mul_ne_zero d n
    . exact ndne62 ab (by omega)
    . exact ndne62 ac (by omega)
  have ad : (fun j:Fin 12=>(P j).natDegree % (2 ^ e)) =
      (fun j:Fin 12=>![2 * E.natDegree,2 * E.natDegree + 4 * M,2 * E.natDegree + 2 * M,
        2 * E.natDegree + 6 * M,v,4 * M + v,2 * M + v,6 * M + v,
        w,4 * M + w,2 * M + w,6 * M + w] j % (2 ^ e)):=by
    funext j;fin_cases j <;> simp[P,m,d1,d2,d3,p,d5,d6,d7,q,d9,ab,ac]
  refine uAz8_12_G (2 ^ e) (pow_ne_zero e (by decide)) p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 ae af P nn ?_ eq
  rw[ad,<- hq];exact uBky34_G M (2 * E.natDegree) v w hM vp vl wp wl nw ne lt nl nv nu
private lemma uBAw34_G (M e:ℕ)(hM : 0 < M)(hq : 8 * M = 2 ^ e)
    {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}(en:E ≠ 0)(dl:L.natDegree = 4 * M)(dt:T.natDegree = 2 * M)(dv:V.natDegree + E.natDegree = v)(dw:W.natDegree = w)(dn:N.natDegree <= M)(vn:V ≠ 0)(wn:W ≠ 0)(vp : 2 * E.natDegree < v + M)(vl:v < 2 * E.natDegree + 2 * M)(wp : 2 * E.natDegree < w + M)(wl:w < 2 * E.natDegree + 4 * M)(nw:w ≠ 2 * E.natDegree + 2 * M)(ne:w ≠ v)(lt:w < v + 2 * M)(nl:v < w + 2 * M)(nv:v ≠ 2 * E.natDegree)(nu:w ≠ 2 * E.natDegree)(da:a.natDegree = 0)(db:b.natDegree = 0)(dd:d.natDegree = 0)(dg:g.natDegree = 0)(dh:h.natDegree = 0)(pa:udnG (2 ^ e) a)(pb:udnG (2 ^ e) b)(i:udnG (2 ^ e) j)(p:udnG (2 ^ e) k)(pm:udnG (2 ^ e) m)(pn:udnG (2 ^ e) n)(pc:udnG (2 ^ e) c)(pd:udnG (2 ^ e) d)(pg:udnG (2 ^ e) g)(ph:udnG (2 ^ e) h)(pu:udnG (2 ^ e) u)(pt:udnG (2 ^ e) t)(ll:L ^ 2 = T + j * L + k)(tt:T ^ 2 = N + m * T + n * L + t)(rv:R = V + (a * L + b * T + c) * E)(ao:R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)(x0 y0 z0 x1 y1 z1 x2 r s x3 l o:F[X])(aj:x0 ^ (2 ^ e) * E ^ 2 + y0 ^ (2 ^ e) * R * E + z0 ^ (2 ^ e) * R ^ 2 +
           x1 ^ (2 ^ e) * L * E ^ 2 + y1 ^ (2 ^ e) * L * R * E + z1 ^ (2 ^ e) * L * R ^ 2 +
           x2 ^ (2 ^ e) * L ^ 2 * E ^ 2 + r ^ (2 ^ e) * L ^ 2 * R * E + s ^ (2 ^ e) * L ^ 2 * R ^ 2 +
           x3 ^ (2 ^ e) * L ^ 3 * E ^ 2 + l ^ (2 ^ e) * L ^ 3 * R * E + o ^ (2 ^ e) * L ^ 3 * R ^ 2 = 0) :
    x0 = 0 /\ y0 = 0 /\ z0 = 0 /\ x1 = 0 /\ y1 = 0 /\ z1 = 0 /\
    x2 = 0 /\ r = 0 /\ s = 0 /\ x3 = 0 /\ l = 0 /\ o = 0:=by
  have dD : (d - a * h).natDegree = 0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG : (g - b * h).natDegree = 0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  let f:=udnG.pow (F:=F) (2 ^ e);have l3:L ^ 3 = L * T + j * T + (j * j + k) * L + j * k:=by linear_combination (L + j) * ll
  have ae:=udnG.add (udnG.mul i i) p;have ah:=udnG.mul i p;let X0:=x0 ^ (2 ^ e) + k * x2 ^ (2 ^ e) + (j * k) * x3 ^ (2 ^ e);let X1:=x1 ^ (2 ^ e) + j * x2 ^ (2 ^ e) + (j * j + k) * x3 ^ (2 ^ e);let X2:=x2 ^ (2 ^ e) + j * x3 ^ (2 ^ e);let X3:=x3 ^ (2 ^ e)
  let x:=y0 ^ (2 ^ e) + k * r ^ (2 ^ e) + (j * k) * l ^ (2 ^ e);let y:=y1 ^ (2 ^ e) + j * r ^ (2 ^ e) + (j * j + k) * l ^ (2 ^ e);let z:=r ^ (2 ^ e) + j * l ^ (2 ^ e);let Y3:=l ^ (2 ^ e)
  let Z0:=z0 ^ (2 ^ e) + k * s ^ (2 ^ e) + (j * k) * o ^ (2 ^ e);let Z1:=z1 ^ (2 ^ e) + j * s ^ (2 ^ e) + (j * j + k) * o ^ (2 ^ e);let Z2:=s ^ (2 ^ e) + j * o ^ (2 ^ e);let Z3:=o ^ (2 ^ e)
  have p0:udnG (2 ^ e) X0:=udnG.add (udnG.add (f x0) (udnG.mul p (f x2))) (udnG.mul ah (f x3));have p1:udnG (2 ^ e) X1:=udnG.add (udnG.add (f x1) (udnG.mul i (f x2))) (udnG.mul ae (f x3));have p2:udnG (2 ^ e) X2:=udnG.add (f x2) (udnG.mul i (f x3));have p3:udnG (2 ^ e) X3:=f x3;have p4:udnG (2 ^ e) x:=udnG.add (udnG.add (f y0) (udnG.mul p (f r))) (udnG.mul ah (f l));have p5:udnG (2 ^ e) y:=udnG.add (udnG.add (f y1) (udnG.mul i (f r))) (udnG.mul ae (f l));have p6:udnG (2 ^ e) z:=udnG.add (f r) (udnG.mul i (f l));have p7:udnG (2 ^ e) Y3:=f l;have p8:udnG (2 ^ e) Z0:=udnG.add (udnG.add (f z0) (udnG.mul p (f s))) (udnG.mul ah (f o));have p9:udnG (2 ^ e) Z1:=udnG.add (udnG.add (f z1) (udnG.mul i (f s))) (udnG.mul ae (f o));have aa:udnG (2 ^ e) Z2:=udnG.add (f s) (udnG.mul i (f o));have ab:udnG (2 ^ e) Z3:=f o;let B0:=a * x + d * Z0;let C0:=b * x + g * Z0
  let B1:=a * y + d * Z1;let C1:=b * y + g * Z1
  let B2:=a * z + d * Z2;let C2:=b * z + g * Z2
  let B3:=a * Y3 + d * Z3;let C3:=b * Y3 + g * Z3
  have ak:udnG (2 ^ e) B0:=udnG.add (udnG.mul pa p4) (udnG.mul pd p8);have am:udnG (2 ^ e) C0:=udnG.add (udnG.mul pb p4) (udnG.mul pg p8);have af:udnG (2 ^ e) B1:=udnG.add (udnG.mul pa p5) (udnG.mul pd p9);have an:udnG (2 ^ e) C1:=udnG.add (udnG.mul pb p5) (udnG.mul pg p9);have al:udnG (2 ^ e) B2:=udnG.add (udnG.mul pa p6) (udnG.mul pd aa);have ag:udnG (2 ^ e) C2:=udnG.add (udnG.mul pb p6) (udnG.mul pg aa);have ac:udnG (2 ^ e) B3:=udnG.add (udnG.mul pa p7) (udnG.mul pd ab);have ad:udnG (2 ^ e) C3:=udnG.add (udnG.mul pb p7) (udnG.mul pg ab);have A0:=udnG.add (udnG.add (udnG.add (udnG.add (udnG.add (udnG.add p0 (udnG.mul pc p4)) (udnG.mul pu p8)) (udnG.mul af p)) (udnG.mul ag pt)) (udnG.mul ac pt)) (udnG.mul ad (udnG.mul pn p));have A1:=udnG.add (udnG.add (udnG.add (udnG.add (udnG.add (udnG.add (udnG.add p1 (udnG.mul pc p5)) (udnG.mul pu p9)) ak) (udnG.mul af i)) (udnG.mul ag pn)) (udnG.mul ac pn)) (udnG.mul ad (udnG.add (udnG.mul pn i) pt));have A2:=udnG.add (udnG.add (udnG.add (udnG.add (udnG.add (udnG.add (udnG.add p2 (udnG.mul pc p6)) (udnG.mul pu aa)) am) af) (udnG.mul ag pm)) (udnG.mul ac (udnG.add pm p))) (udnG.mul ad pn);have A3:=udnG.add (udnG.add (udnG.add (udnG.add (udnG.add (udnG.add p3 (udnG.mul pc p7)) (udnG.mul pu ab)) an) al) (udnG.mul ac i)) (udnG.mul ad pm)
  have q:=gridG_34 M e hM hq en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu da db dD dG
    A0 A1 A2 A3 (udnG.add p4 (udnG.mul ph p8)) (udnG.add p5 (udnG.mul ph p9)) (udnG.add p6 (udnG.mul ph aa)) (udnG.add p7 (udnG.mul ph ab))
    p8 p9 aa ab (by
      have ai : (X0 + X1 * L + X2 * T + X3 * L * T) * E ^ 2 +
            (x + y * L + z * T + Y3 * L * T) * R * E +
            (Z0 + Z1 * L + Z2 * T + Z3 * L * T) * R ^ 2 = 0:=by
        dsimp only[X0,X1,X2,X3,x,y,z,Y3,Z0,Z1,Z2,Z3];rw[l3,ll] at aj;linear_combination aj
      rw[ao,rv] at ai;unfold B0 C0 B1 C1 B2 C2 B3 C3
      linear_combination ai - (B1 + C3 * n + B3 * T) * E ^ 2 * ll - (C2 + B3 + C3 * L) * E ^ 2 * tt)
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩:=q;simp only[r8,r9,r10,r11,mul_zero,add_zero] at r4 r5 r6 r7;simp only[B0,C0,B1,C1,B2,C2,B3,C3,r4,r5,r6,r7,r8,r9,r10,r11,mul_zero,zero_mul,add_zero] at r0 r1 r2 r3;dsimp only[X0,X1,X2,X3,x,y,z,Y3,Z0,Z1,Z2,Z3] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11;simp only[r3,r7,r11,mul_zero,add_zero] at r2 r6 r10 r1 r5 r9 r0 r4 r8;simp only[r2,r6,r10,mul_zero,add_zero] at r1 r5 r9 r0 r4 r8
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r8,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r9,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r6,eq_zero_of_pow_eq_zero r10,
    eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r7,eq_zero_of_pow_eq_zero r11⟩
lemma uBAw34 {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}(en:E ≠ 0)(dl:L.natDegree = 128)(dt:T.natDegree = 64)(dv:V.natDegree + E.natDegree = v)(dw:W.natDegree = w)(dn:N.natDegree <= 32)(vn:V ≠ 0)(wn:W ≠ 0)(vp : 2 * E.natDegree < v + 32)(vl:v < 2 * E.natDegree + 64)(wp : 2 * E.natDegree < w + 32)(wl:w < 2 * E.natDegree + 128)(nw:w ≠ 2 * E.natDegree + 64)(ne:w ≠ v)(lt:w < v + 64)(nl:v < w + 64)(nv:v ≠ 2 * E.natDegree)(nu:w ≠ 2 * E.natDegree)(x:a.natDegree = 0)(db:b.natDegree = 0)(y:d.natDegree = 0)(z:g.natDegree = 0)(dh:h.natDegree = 0)(pa:udn a)(pb:udn b)(pj:udn j)(pk:udn k)(pm:udn m)(pn:udn n)(pc:udn c)(pd:udn d)(pg:udn g)(ph:udn h)(pu:udn u)(pt:udn t)(ll:L ^ 2 = T + j * L + k)(tt:T ^ 2 = N + m * T + n * L + t)(rv:R = V + (a * L + b * T + c) * E)(s:R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)(x0 y0 l x1 e o x2 f p x3 i q:F[X])(r:x0 ^ 256 * E ^ 2 + y0 ^ 256 * R * E + l ^ 256 * R ^ 2 +
           x1 ^ 256 * L * E ^ 2 + e ^ 256 * L * R * E + o ^ 256 * L * R ^ 2 +
           x2 ^ 256 * L ^ 2 * E ^ 2 + f ^ 256 * L ^ 2 * R * E + p ^ 256 * L ^ 2 * R ^ 2 +
           x3 ^ 256 * L ^ 3 * E ^ 2 + i ^ 256 * L ^ 3 * R * E + q ^ 256 * L ^ 3 * R ^ 2 = 0) :
    x0 = 0 /\ y0 = 0 /\ l = 0 /\ x1 = 0 /\ e = 0 /\ o = 0 /\
    x2 = 0 /\ f = 0 /\ p = 0 /\ x3 = 0 /\ i = 0 /\ q = 0 :=
  uBAw34_G 32 8 (by decide) rfl en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu x db y z dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv s x0 y0 l x1 e o x2 f p x3 i q r
lemma uAz7_76_34 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e ≠ 0)(hi:p.natDegree < e.natDegree + 64)(ae:p.natDegree ≠ e.natDegree + 8)(ac:p.natDegree ≠ e.natDegree + 16)(ad:p.natDegree ≠ e.natDegree + 32)(f s c0 i y c1 l z c2 o b3 c3:F[X])(aa:let L:=linear η low6;let r:=e * linear η high6 + p
      f ^ 256 * e ^ 2 + s ^ 256 * r * e + c0 ^ 256 * r ^ 2 +
      i ^ 256 * L * e ^ 2 + y ^ 256 * L * r * e + c1 ^ 256 * L * r ^ 2 +
      l ^ 256 * L ^ 2 * e ^ 2 + z ^ 256 * L ^ 2 * r * e + c2 ^ 256 * L ^ 2 * r ^ 2 +
      o ^ 256 * L ^ 3 * e ^ 2 + b3 ^ 256 * L ^ 3 * r * e + c3 ^ 256 * L ^ 3 * r ^ 2 = 0) :
    f = 0 /\ s = 0 /\ c0 = 0 /\ i = 0 /\ y = 0 /\ c1 = 0 /\
    l = 0 /\ z = 0 /\ c2 = 0 /\ o = 0 /\ b3 = 0 /\ c3 = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uBhp η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩:=Hq;let L:=linear η low6;let R:=e * linear η high6 + p
  have dl:L.natDegree = 128:=udv η low6 7 ujt.1 ujt.2;let V:=e * V₀ + p;let W:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  let v:=max 32 (p.natDegree - e.natDegree);let w:=max 16 (2 * p.natDegree - 2 * e.natDegree)
  have dv:V.natDegree = e.natDegree + v:=by
    have j:=natDegree_mul en (ndne62 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree < e.natDegree + 32
    . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    . rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree = 2 * e.natDegree + w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (ndne62 dw0 (by decide))
    rw[natDegree_pow] at j;have d0:=natDegree_pow p 2;have low:=(natDegree_mul_le (p:=h * p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x : (e ^ 2 * W₀ + p ^ 2).natDegree = 2 * e.natDegree + w:=by
      unfold w
      by_cases a:p.natDegree < e.natDegree + 8
      . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      . rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;unfold w at *
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have vn:=ndne62 dv (by unfold v;omega)
  have wn:=ndne62 dw (by unfold w;omega)
  have rv:R = V + (a * L + b * T + c) * e:=by unfold R V L;rw[rr];ring
  have ab:R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAw34 en dl dt (V:=V) (W:=W) (v:=2 * e.natDegree + v) (w:=2 * e.natDegree + w)
    (by omega) dw dn vn wn
    (by unfold v;omega) (by unfold v;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) (by unfold v w;omega) (by unfold v w;omega) (by unfold v w;omega)
    (by unfold v;omega) (by unfold w;omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv ab
    f s c0 i y c1 l z c2 o b3 c3 aa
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
lemma uAry (p:F[X])(n:ℕ) :
 (p^2).coeff n = if 2 ∣ n then (p.coeff (n/2))^2 else 0:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
   rw[add_pow_char _ _ 2,coeff_add,hp,hq,coeff_add,add_pow_char _ _ 2]
   split <;>simp
 | monomial j x =>
   rw[<- C_mul_X_pow_eq_monomial,mul_pow,<-pow_mul,<-map_pow,C_mul_X_pow_eq_monomial,
     C_mul_X_pow_eq_monomial]
   by_cases h:j*2=n
   . subst n
     simp[coeff_monomial,Finsupp.single_apply]
   . rw[coeff_monomial,Finsupp.single_apply,ite_eq_right h]
     split
     . rw[coeff_monomial,Finsupp.single_apply,ite_eq_right (show j ≠ n/2 by omega)]
       simp
     . rfl
private def uAVr {K:Type} [Field K](h a b c d e:K) :=
 (((a^2+h^2*b)^2+h^6*c)^2+h^14*d)^2+h^30*e
private lemma uBUc :
 uAVr coh62 (atIndex coW62 0) (atIndex coW62 1) (atIndex coW62 2)
  (atIndex coW62 3) (atIndex coW62 4) ≠ 0:=by decide +kernel
private lemma uD0y (h c a b d:F) :
 uAVr h (h*c) (c^2+h*a) (a^2+h*b) (b^2+h*d) (d^2)=0:=by
 unfold uAVr
 have h1 : (h*c)^2+h^2*(c^2+h*a)=h^3*a:=by
  rw[mul_pow,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h2 : (h^3*a)^2+h^6*(a^2+h*b)=h^7*b:=by
  rw[mul_pow,<-pow_mul,show 3*2=6 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h3 : (h^7*b)^2+h^14*(b^2+h*d)=h^15*d:=by
  rw[mul_pow,<-pow_mul,show 7*2=14 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 rw[h1,h2,h3,mul_pow,<-pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]
private lemma uCb4 (η:BF64 →+* F)(A:F[X])(c:A.natDegree<=8) :
 0 < (linear η coW62+A^2-C (η coh62)*A).natDegree:=by
 by_contra! lo
 have b (n:ℕ) : η (atIndex coW62 n) = (A^2).coeff (2^n) + η coh62*A.coeff (2^n):=by
  have a:=coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0 < 2^n by positivity))
  rw[coeff_sub,coeff_add,uek,coeff_C_mul] at a;have t:=eq_sub_of_add_eq (sub_eq_zero.mp a);rw[t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have no:=(map_ne_zero η).mpr uBUc;simp only[uAVr,map_add,map_mul,map_pow,b,uAry] at no;apply no;norm_num[coeff_eq_zero_of_natDegree_lt (c.trans_lt (show 8<16 by decide))]
 exact uD0y _ _ _ _ _
lemma uBCZ (A B e p:F[X])(d:ℕ)(b:e≠0)(f:p.natDegree<=e.natDegree+d)(g:B.natDegree<=e.natDegree)(c:B+e*A=p) : A.natDegree<=d:=by by_cases a:A=0;{simp[a]};have t:e*A = p-B:=eq_sub_of_add_eq' c;have h:=natDegree_sub_le p B;rw[<-t,natDegree_mul b a] at h;omega
lemma uASy (e p:F[X])(a : 0<e.natDegree) :
 ∃ A B:F[X],B.natDegree < e.natDegree /\ B+e*A=p:=by
 exact ⟨p/e,p%e,natDegree_mod_lt p (by omega),EuclideanDomain.mod_add_div _ _⟩
private lemma uBko (η:BF64 →+* F) {e p:F[X]}(b : 0<e.natDegree)(d:p.natDegree <= e.natDegree+8) :
 2*e.natDegree < (e^2*linear η coW62+p^2-C (η coh62)*p*e).natDegree:=by
 obtain ⟨A,B,bl,ef⟩:=uASy e p b;have a:e≠0:=by intro z;rw[z,natDegree_zero] at b;omega
 have c:=uBCZ A B e p _ a d bl.le ef;have o:=uCb4 η A c
 have g:linear η coW62 + A^2 - C (η coh62)*A ≠0:=by
  intro z;rw[z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 a) g;rw[natDegree_pow] at h
 have t : (B^2-C (η coh62)*B*e).natDegree<=2*e.natDegree:=by
   apply (natDegree_sub_le _ _).trans;rw[natDegree_pow];exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
 have f:e^2*linear η coW62+p^2-C (η coh62)*p*e =
   e^2*(linear η coW62+A^2-C (η coh62)*A)+(B^2-C (η coh62)*B*e):=by
  rw[<- ef,add_pow_char _ _ 2];ring
 rw[f,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
lemma uAuI [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e≠0)(_cop:IsCoprime p e)(lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))(hi:max e.natDegree p.natDegree <= 55)(aa:p.natDegree=e.natDegree+8)(f o v i q x l s y:F[X])(ab:let L:=linear η low6;let r:=e*linear η high6+p
         f^256*e^2+o^256*r*e+v^256*r^2+
         i^256*L*e^2+q^256*L*r*e+x^256*L*r^2+
         l^256*L^2*e^2+s^256*L^2*r*e+y^256*L^2*r^2=0):
    f=0/\o=0/\v=0/\i=0/\q=0/\x=0/\l=0/\s=0/\y=0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq;let L:=linear η low6;let R:=e*linear η high6+p;have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2;let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e;have nz:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul en nz;unfold V;rw[natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have low : 2*e.natDegree < W.natDegree:=by
    unfold W;rw[w₀,h₀];exact uBko η (by omega) aa.le
  have high:W.natDegree <= 2*e.natDegree+16:=by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (by rw[natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  let w:=W.natDegree-2*e.natDegree;have dw:W.natDegree=2*e.natDegree+w:=by unfold w;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L;rw[rr];ring
  have ac:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAX en dl dt dv dw dn (by decide) (by decide)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv ac f o v i q x l s y ab
lemma uAuI75 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e≠0)(_cop:IsCoprime p e)(lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))(aa:p.natDegree=e.natDegree+8)(f o v i q x l s y:F[X])(ab:let L:=linear η low6;let r:=e*linear η high6+p
         f^256*e^2+o^256*r*e+v^256*r^2+
         i^256*L*e^2+q^256*L*r*e+x^256*L*r^2+
         l^256*L^2*e^2+s^256*L^2*r*e+y^256*L^2*r^2=0):
    f=0/\o=0/\v=0/\i=0/\q=0/\x=0/\l=0/\s=0/\y=0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq;let L:=linear η low6;let R:=e*linear η high6+p;have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2;let V:=e*V₀+p;let W:=e^2*W₀+p^2-h*p*e;have nz:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul en nz;unfold V;rw[natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have low : 2*e.natDegree < W.natDegree:=by
    unfold W;rw[w₀,h₀];exact uBko η (by omega) aa.le
  have high:W.natDegree <= 2*e.natDegree+16:=by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (by rw[natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  let w:=W.natDegree-2*e.natDegree;have dw:W.natDegree=2*e.natDegree+w:=by unfold w;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L;rw[rr];ring
  have ac:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAX en dl dt dv dw dn (by decide) (by decide)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv ac f o v i q x l s y ab
lemma uAuI76_34 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e ≠ 0)(he : 0 < e.natDegree)(aa:p.natDegree = e.natDegree + 8)(f q c0 i s c1 l x c2 o y c3:F[X])(ab:let L:=linear η low6;let r:=e * linear η high6 + p
      f ^ 256 * e ^ 2 + q ^ 256 * r * e + c0 ^ 256 * r ^ 2 +
      i ^ 256 * L * e ^ 2 + s ^ 256 * L * r * e + c1 ^ 256 * L * r ^ 2 +
      l ^ 256 * L ^ 2 * e ^ 2 + x ^ 256 * L ^ 2 * r * e + c2 ^ 256 * L ^ 2 * r ^ 2 +
      o ^ 256 * L ^ 3 * e ^ 2 + y ^ 256 * L ^ 3 * r * e + c3 ^ 256 * L ^ 3 * r ^ 2 = 0) :
    f = 0 /\ q = 0 /\ c0 = 0 /\ i = 0 /\ s = 0 /\ c1 = 0 /\
    l = 0 /\ x = 0 /\ c2 = 0 /\ o = 0 /\ y = 0 /\ c3 = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq;let L:=linear η low6;let R:=e * linear η high6 + p
  have dl:L.natDegree = 128:=udv η low6 7 ujt.1 ujt.2;let V:=e * V₀ + p;let W:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  have nz:V₀ ≠ 0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have dv:V.natDegree = e.natDegree + 32:=by
    have k:=natDegree_mul en nz;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have low : 2 * e.natDegree < W.natDegree:=by
    unfold W;rw[w₀,h₀];exact uBko η he aa.le
  have high:W.natDegree <= 2 * e.natDegree + 16:=by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (by rw[natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have vn:V ≠ 0:=by intro z;rw[z,natDegree_zero] at dv;omega
  have wn:W ≠ 0:=by intro z;rw[z,natDegree_zero] at low;omega
  have rv:R = V + (a * L + b * T + c) * e:=by unfold R V L;rw[rr];ring
  have ac:R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAw34 en dl dt (V:=V) (W:=W) (v:=2 * e.natDegree + 32) (w:=W.natDegree)
    (by omega) rfl dn vn wn
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv ac
    f q c0 i s c1 l x c2 o y c3 ab
private lemma uBko0 (η:BF64 →+* F) {e p:F[X]}(a:e ≠ 0)(d:e.natDegree = 0)(f:p.natDegree <= 8) :
    0 < (e ^ 2 * linear η coW62 + p ^ 2 - C (η coh62) * p * e).natDegree:=by
  set c:F:=e.coeff 0
  have j:e = C c:=eq_C_of_natDegree_eq_zero d
  have g:c ≠ 0:=by
    intro z;apply a;rw[j,z,map_zero]
  let A:F[X]:=C c⁻¹ * p
  have ef:e * A = p:=by
    dsimp only[A];rw[j,<- mul_assoc,<- map_mul,mul_inv_cancel₀ g,map_one,one_mul]
  have b:A.natDegree <= 8:=(natDegree_C_mul_le _ _).trans f;have o:=uCb4 η A b
  have i:linear η coW62 + A ^ 2 - C (η coh62) * A ≠ 0:=by
    intro z;rw[z,natDegree_zero] at o;omega
  have h:=natDegree_mul (pow_ne_zero 2 a) i
  have eq:e ^ 2 * linear η coW62 + p ^ 2 - C (η coh62) * p * e =
      e ^ 2 * (linear η coW62 + A ^ 2 - C (η coh62) * A):=by
    rw[<- ef];ring
  rw[eq,h];omega
lemma uAuI76_34_z0 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e ≠ 0)(de:e.natDegree = 0)(aa:p.natDegree = 8)(f q c0 i s c1 l x c2 o y c3:F[X])(ab:let L:=linear η low6;let r:=e * linear η high6 + p
      f ^ 256 * e ^ 2 + q ^ 256 * r * e + c0 ^ 256 * r ^ 2 +
      i ^ 256 * L * e ^ 2 + s ^ 256 * L * r * e + c1 ^ 256 * L * r ^ 2 +
      l ^ 256 * L ^ 2 * e ^ 2 + x ^ 256 * L ^ 2 * r * e + c2 ^ 256 * L ^ 2 * r ^ 2 +
      o ^ 256 * L ^ 3 * e ^ 2 + y ^ 256 * L ^ 3 * r * e + c3 ^ 256 * L ^ 3 * r ^ 2 = 0) :
    f = 0 /\ q = 0 /\ c0 = 0 /\ i = 0 /\ s = 0 /\ c1 = 0 /\
    l = 0 /\ x = 0 /\ c2 = 0 /\ o = 0 /\ y = 0 /\ c3 = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq;let L:=linear η low6;let R:=e * linear η high6 + p
  have dl:L.natDegree = 128:=udv η low6 7 ujt.1 ujt.2;let V:=e * V₀ + p;let W:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  have nz:V₀ ≠ 0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have dv:V.natDegree = 32:=by
    have k:=natDegree_mul en nz;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have low : 0 < W.natDegree:=by
    unfold W;rw[w₀,h₀];exact uBko0 η en de aa.le
  have high:W.natDegree <= 16:=by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (by rw[natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have vn:V ≠ 0:=by intro z;rw[z,natDegree_zero] at dv;omega
  have wn:W ≠ 0:=by intro z;rw[z,natDegree_zero] at low;omega
  have rv:R = V + (a * L + b * T + c) * e:=by unfold R V L;rw[rr];ring
  have ac:R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAw34 en dl dt (V:=V) (W:=W) (v:=32) (w:=W.natDegree)
    (by omega) rfl dn vn wn
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv ac
    f q c0 i s c1 l x c2 o y c3 ab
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
def coT32:List BF64:=[elt 0x121761afcd1e7446,elt 0x4ee354161678a4f2,elt 0xcd4fbc9f1bcf7807,elt 0x3693c979cb4f5e71,elt 0xc81bcd8547a4f32a,elt 0xf6930360043a3c2b]
def coV32:List BF64:=[elt 0xcabd57bdea69dc87,elt 0xa3fdd4957c8b03a5,elt 0x5f19dedb90a653,elt 0xce53ac224fd0b5c3,elt 0x4380c7b497eac20f]
def coW32:List BF64:=[elt 0x6bc96211a6db9d4d,elt 0xc1672228f5bc2231,elt 0xd833ffb54f1c0729,elt 0x748278b5c739687a]
def coN32:List BF64:=[elt 0xd410e506ee6b42f4,elt 0xe66b46bdbe4ee744,elt 0x1a96a7b000e669e9,elt 0xa6c24e91b9e37ee5,elt 0x641eb5a1dc4f12d3]
def coa32:BF64:=elt 0xae6eac101943065d
def cob32:BF64:=elt 0xa3e9a63101f270c4
def coj32:BF64:=elt 0x6dcdd9a3750742f9
def cok32:List BF64:=[elt 0xffcf359ea65baeb3]
def com32:BF64:=elt 0xbee1b3f3b50da2d5
def con32:BF64:=elt 0x1341ff9970da57a0
def coc32:List BF64:=[elt 0x4a41ee7999c7f0bb,elt 0x778affbe3d66a96f,elt 0xc5eba22f5f53ce05,elt 0xaa11931116bbc1cf,elt 0x8d4f38e66dc75d6c,elt 0xf942708d93b9639f,elt 0xf60399a4dd9e6971,elt 1]
def cod32:BF64:=elt 0x6915ae54ca7bd87e
def cog32:BF64:=elt 0xce0d6c2c284af628
def coh32:BF64:=elt 0x72806806db37ae3c
def cou32:List BF64:=[elt 0x2c4d234c22a163f9,elt 0xf7ece0094e1d8485,elt 0xc390d2bf4440a452,elt 0x60f90bb4fc386b57,elt 0xabb85e588b764b14,elt 0xd33be712609609d6,elt 0x40dff52cd303867f,elt 0x578d4125c99cb8f0,elt 1]
def cor032:BF64:=elt 0x814d9eb69820e8f1
def cor132:BF64:=elt 0xe146abcd088c15f
def coR032:List BF64:=[elt 0xcc33647f7d8f4dea,elt 0x41920d23c6914e82,elt 0x3c67083203601f7d,elt 0xe93d87b2cda8ee46,elt 0xb95488485297854b]
def coWR32:List BF64:=[elt 0x74bac82747d68c29,elt 0x2f081a9d01d969b2,elt 0xb40892cef798cddd,elt 0x5bdb6eec8d9ef3d2]
def cord32:BF64:=elt 0xe04462bdef06eafe
def corg32:BF64:=elt 0x8ce1eb9c8fe2863c
def corh32:BF64:=elt 0x1cc77d43319a9e23
def coru32:List BF64:=[elt 0x163a764acb015f9e,elt 1]
private lemma rowT32:sq low5 =
    plus (plus coT32 (scale coj32 low5)) (shift 7 cok32):=by decide +kernel
private lemma rowN32:sq coT32 =
    plus (plus coN32 (scale com32 coT32)) (scale con32 low5):=by decide +kernel
private lemma rowV32:high5 =
    plus (plus (plus coV32 (scale coa32 low5)) (scale cob32 coT32)) (shift 7 coc32):=by decide +kernel
private lemma rowW32:sq high5 =
    plus (plus (plus (plus coW32 (scale coh32 coV32)) (scale cod32 low5))
      (scale cog32 coT32)) (shift 7 cou32):=by decide +kernel
private lemma rowTop32:coc32 =
    plus (plus (plus coR032 (scale cor032 low5)) (scale cor132 coT32)) (shift 7 [1]):=by decide +kernel
private lemma rowR232:sq coc32 =
    plus (plus (plus (plus coWR32 (scale corh32 coV32)) (scale cord32 low5))
      (scale corg32 coT32)) (shift 7 coru32):=by decide +kernel
variable {F:Type} [Field F] [CharP F 2]
def udn128 (a:F[X]):=∃ z:F[X],a = z ^ 128
private lemma udn128.add {a b:F[X]}(u:udn128 a)(v:udn128 b) : udn128 (a + b):=by obtain ⟨x,rfl⟩:=u;obtain ⟨y,rfl⟩:=v;exact ⟨x + y,by rw[show (128:ℕ) = 2 ^ 7 by decide,add_pow_char_pow _ _ 2]⟩
private lemma udn128.sub {a b:F[X]}(u:udn128 a)(v:udn128 b) : udn128 (a - b):=by rw[sub_eq_add_neg,CharTwo.neg_eq];exact u.add v
private lemma udn128.mul {a b:F[X]}(u:udn128 a)(v:udn128 b) : udn128 (a * b):=by obtain ⟨x,rfl⟩:=u;obtain ⟨y,rfl⟩:=v;exact ⟨x * y,by rw[mul_pow]⟩
private lemma udn128.pow (a:F[X]) : udn128 (a ^ 128):=⟨a,rfl⟩
private lemma u34_128 [IsAlgClosed F](z:F) : udn128 (C z):=by obtain ⟨q,e⟩:=IsAlgClosed.exists_pow_nat_eq z (n:=128) (by decide);exact ⟨C q,by rw[<- map_pow,e]⟩
private lemma u6g_128 [IsAlgClosed F] {a:F[X]}(d:a.natDegree = 0) : udn128 a:=by rw[eq_C_of_natDegree_eq_zero d];exact u34_128 _
lemma indep9_128 (a b c d e f g h i A B C D E G H J K:F[X])(m:A ≠ 0 /\ B ≠ 0 /\ C ≠ 0 /\ D ≠ 0 /\ E ≠ 0 /\ G ≠ 0 /\ H ≠ 0 /\ J ≠ 0 /\ K ≠ 0)(k:Function.Injective (fun j:Fin 9 =>
      ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
        H.natDegree,J.natDegree,K.natDegree] j % 128))(l:a ^ 128 * A + b ^ 128 * B + c ^ 128 * C + d ^ 128 * D + e ^ 128 * E +
      f ^ 128 * G + g ^ 128 * H + h ^ 128 * J + i ^ 128 * K = 0) :
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ e = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 :=
  indep9_G 128 (by decide) a b c d e f g h i A B C D E G H J K m k l
private lemma uAz8_128 {a b c d e f g h i:F[X]}(n:udn128 a)(o:udn128 b)(p:udn128 c)(q:udn128 d)(r:udn128 e)(s:udn128 f)(t:udn128 g)(v:udn128 h)(w:udn128 i)(A B C D E G H J K:F[X])(m:A ≠ 0 /\ B ≠ 0 /\ C ≠ 0 /\ D ≠ 0 /\ E ≠ 0 /\ G ≠ 0 /\ H ≠ 0 /\ J ≠ 0 /\ K ≠ 0)(k:Function.Injective (fun j:Fin 9 =>
      ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
        H.natDegree,J.natDegree,K.natDegree] j % 128))(l:a * A + b * B + c * C + d * D + e * E + f * G + g * H + h * J + i * K = 0) :
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ e = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 :=
  uAz8_G 128 (by decide) n o p q r s t v w A B C D E G H J K m k l
private lemma ndne32 {p:F[X]} {n:ℕ}(a:p.natDegree = n)(h : 0 < n) : p ≠ 0 :=
  ndne62 a h
lemma uASq_128 [IsAlgClosed F](η:BF64 →+* F) :
    let L:=linear η low5;let R:=linear η high5
    ∃ T V W N a b j k m n c d g h u t:F[X],
    T.natDegree = 32 /\ V.natDegree = 16 /\ W.natDegree = 8 /\ N.natDegree <= 16 /\
    a ≠ 0 /\ b ≠ 0 /\ (d - a * h) ≠ 0 /\ a.natDegree = 0 /\ b.natDegree = 0 /\ d.natDegree = 0 /\
    g.natDegree = 0 /\ h.natDegree = 0 /\ udn128 a /\ udn128 b /\
    udn128 j /\ udn128 k /\ udn128 m /\ udn128 n /\
    udn128 c /\ udn128 d /\ udn128 g /\ udn128 h /\
    udn128 u /\ udn128 t /\
    L ^ 2 = T + j * L + k /\ T ^ 2 = N + m * T + n * L + t /\
    R = V + a * L + b * T + c /\ R ^ 2 = W + h * V + d * L + g * T + u /\
    T = linear η coT32 /\ V = linear η coV32 /\ W = linear η coW32 /\ N = linear η coN32 /\
    a = C (η coa32) /\ b = C (η cob32) /\ j = C (η coj32) /\ k = (linear η cok32) ^ 128 /\
    m = C (η com32) /\ n = C (η con32) /\ c = (linear η coc32) ^ 128 /\ d = C (η cod32) /\
    g = C (η cog32) /\ h = C (η coh32) /\ u = (linear η cou32) ^ 128 /\ t = 0:=by
  let σ:BF64 →+* F[X]:=C.comp η;have e {c:BF64} (n:c ≠ 0) : σ c ≠ 0:=C_ne_zero.mpr ((map_ne_zero η).mpr n)
  refine ⟨linear η coT32,linear η coV32,linear η coW32,linear η coN32,
    σ coa32,σ cob32,σ coj32,(linear η cok32) ^ 128,σ com32,σ con32,
    (linear η coc32) ^ 128,σ cod32,σ cog32,σ coh32,(linear η cou32) ^ 128,0,
    udv η coT32 5 (by decide) (by decide +kernel),
    udv η coV32 4 (by decide) (by decide +kernel),
    udv η coW32 3 (by decide) (by decide +kernel),
    ujC η coN32 4 (by decide),
    e (by decide +kernel),e (by decide +kernel),?_,
    natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,
    u34_128 _,u34_128 _,u34_128 _,⟨_,rfl⟩,u34_128 _,u34_128 _,⟨_,rfl⟩,
    u34_128 _,u34_128 _,u34_128 _,⟨_,rfl⟩,⟨0,by simp⟩,
    ?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  . rw[<- map_mul,<- map_sub];exact e (by decide +kernel)
  . change (ucw.leval σ low5 Polynomial.X) ^ 2 = _
    rw[<- ucw.lsq,rowT32,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lshift];rfl
  . change (ucw.leval σ coT32 Polynomial.X) ^ 2 = _
    rw[<- ucw.lsq,rowN32,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,add_zero];rfl
  . change ucw.leval σ high5 Polynomial.X = _
    rw[rowV32,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lshift];rfl
  . change (ucw.leval σ high5 Polynomial.X) ^ 2 = _
    rw[<- ucw.lsq,rowW32,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lplus,
      ucw.lscale,ucw.lscale,ucw.lscale,ucw.lshift];rfl
lemma uBAX_128 {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}(en:E ≠ 0)(dl:L.natDegree = 64)(dt:T.natDegree = 32)(dv:V.natDegree = E.natDegree + v)(dw:W.natDegree = 2 * E.natDegree + w)(dn:N.natDegree <= 16)(vp : 0 < v)(vl:v < 32)(wp : 0 < w)(wl:w < 64)(nw:w ≠ 32)(ne:w ≠ v)(lt:w < v + 32)(an:a ≠ 0)(bn:b ≠ 0)(z:d - a * h ≠ 0)(da:a.natDegree = 0)(db:b.natDegree = 0)(dd:d.natDegree = 0)(dg:g.natDegree = 0)(dh:h.natDegree = 0)(pa:udn128 a)(pb:udn128 b)(pj:udn128 j)(pk:udn128 k)(pm:udn128 m)(pn:udn128 n)(pc:udn128 c)(pd:udn128 d)(pg:udn128 g)(ph:udn128 h)(pu:udn128 u)(pt:udn128 t)(ll:L ^ 2 = T + j * L + k)(tt:T ^ 2 = N + m * T + n * L + t)(rv:R = V + (a * L + b * T + c) * E)(y:R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)(e l q f o r i p s:F[X])(x:e ^ 128 * E ^ 2 + l ^ 128 * R * E + q ^ 128 * R ^ 2 +
      f ^ 128 * L * E ^ 2 + o ^ 128 * L * R * E + r ^ 128 * L * R ^ 2 +
      i ^ 128 * L ^ 2 * E ^ 2 + p ^ 128 * L ^ 2 * R * E + s ^ 128 * L ^ 2 * R ^ 2 = 0) :
    e = 0 /\ l = 0 /\ q = 0 /\ f = 0 /\ o = 0 /\ r = 0 /\ i = 0 /\ p = 0 /\ s = 0 :=
  uBAX_G 16 7 (by decide) rfl en dl dt dv dw dn vp vl wp wl nw ne lt an bn z da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv y e l q f o r i p s x
lemma uBAw_128 {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}(en:E ≠ 0)(dl:L.natDegree = 64)(dt:T.natDegree = 32)(dv:V.natDegree + E.natDegree = v)(dw:W.natDegree = w)(dn:N.natDegree <= 16)(vn:V ≠ 0)(wn:W ≠ 0)(vp : 2 * E.natDegree < v + 16)(vl:v < 2 * E.natDegree + 32)(wp : 2 * E.natDegree < w + 16)(wl:w < 2 * E.natDegree + 64)(nw:w ≠ 2 * E.natDegree + 32)(ne:w ≠ v)(lt:w < v + 32)(nl:v < w + 32)(nv:v ≠ 2 * E.natDegree)(nu:w ≠ 2 * E.natDegree)(z:a ≠ 0)(bn:b ≠ 0)(da:a.natDegree = 0)(db:b.natDegree = 0)(dd:d.natDegree = 0)(dg:g.natDegree = 0)(dh:h.natDegree = 0)(pa:udn128 a)(pb:udn128 b)(pj:udn128 j)(pk:udn128 k)(pm:udn128 m)(pn:udn128 n)(pc:udn128 c)(pd:udn128 d)(pg:udn128 g)(ph:udn128 h)(pu:udn128 u)(pt:udn128 t)(ll:L ^ 2 = T + j * L + k)(tt:T ^ 2 = N + m * T + n * L + t)(rv:R = V + (a * L + b * T + c) * E)(y:R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)(e l q f o r i p s:F[X])(x:e ^ 128 * E ^ 2 + l ^ 128 * R * E + q ^ 128 * R ^ 2 +
      f ^ 128 * L * E ^ 2 + o ^ 128 * L * R * E + r ^ 128 * L * R ^ 2 +
      i ^ 128 * L ^ 2 * E ^ 2 + p ^ 128 * L ^ 2 * R * E + s ^ 128 * L ^ 2 * R ^ 2 = 0) :
    e = 0 /\ l = 0 /\ q = 0 /\ f = 0 /\ o = 0 /\ r = 0 /\ i = 0 /\ p = 0 /\ s = 0 :=
  uBAw_G 16 7 (by decide) rfl en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu z bn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv y e l q f o r i p s x
private lemma sep_hi_128 (q s a:ℕ)(e : 32 < s)(c : ¬ 16 ∣ s)(b:a = 32 + s \/ (s < 64 /\ a = 96)) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q + 64,q + 32,q + s,q + 2 * s,q + 64 + s,q + 64 + 2 * s,q + a,q + 32 + 2 * s] j % 128):=by have d:s % 16 ≠ 0:=fun h=>c (Nat.dvd_of_mod_eq_zero h);rcases b with rfl | ⟨hlt,rfl⟩;{intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega};{intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega}
lemma uBAX_hi_128 {E L T R V W a b c d g h u j k:F[X]} {s:ℕ}(en:E ≠ 0)(v:L.natDegree = 64)(dt:T.natDegree = 32)(dv:V.natDegree = E.natDegree + s)(dw:W.natDegree = 2 * E.natDegree + 2 * s)(hs : 32 < s)(aw : ¬ 16 ∣ s)(h64:a ≠ 0 -> s ≠ 64)(da:a.natDegree = 0)(db:b.natDegree = 0)(dd:d.natDegree = 0)(dg:g.natDegree = 0)(dh:h.natDegree = 0)(pa:udn128 a)(pj:udn128 j)(pk:udn128 k)(pc:udn128 c)(pu:udn128 u)(ll:L ^ 2 = T + j * L + k)(rv:R = V + (a * L + b * T + c) * E)(aB:R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)(z ab ac aa t ad i f m:F[X])(ak:z ^ 128 * E ^ 2 + ab ^ 128 * R * E + ac ^ 128 * R ^ 2 +
      aa ^ 128 * L * E ^ 2 + t ^ 128 * L * R * E + ad ^ 128 * L * R ^ 2 +
      i ^ 128 * L ^ 2 * E ^ 2 + f ^ 128 * L ^ 2 * R * E + m ^ 128 * L ^ 2 * R ^ 2 = 0) :
    z = 0 /\ ab = 0 /\ ac = 0 /\ aa = 0 /\ t = 0 /\ ad = 0 /\ i = 0 /\ f = 0 /\ m = 0:=by
  have w:=ndne32 v (by decide)
  have y:=ndne32 dt (by decide)
  have vn:=ndne32 dv (by omega)
  have wn:=ndne32 dw (by omega)
  have e2:=pow_ne_zero 2 en;let o:=V * E + b * T * E ^ 2;let n:=W + h * (V * E) + d * L * E ^ 2 + g * T * E ^ 2;let p:=T * (V * E + a * L * E ^ 2 + b * T * E ^ 2);have d0 : (E ^ 2).natDegree = 2 * E.natDegree:=natDegree_pow E 2;have d1 : (L * E ^ 2).natDegree = 2 * E.natDegree + 64:=by rw[natDegree_mul w e2,d0,v];omega
  have d2 : (T * E ^ 2).natDegree = 2 * E.natDegree + 32:=by rw[natDegree_mul y e2,d0,dt];omega
  have ah : (V * E).natDegree = 2 * E.natDegree + s:=by rw[natDegree_mul vn en,dv];omega
  have ag:o.natDegree = 2 * E.natDegree + s:=by
    have l : (b * T * E ^ 2).natDegree <= 2 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold o;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans ah
  have au:=ndne32 ag (by omega)
  have ae:n.natDegree = 2 * E.natDegree + 2 * s:=by
    have l1 : (h * (V * E)).natDegree <= 2 * E.natDegree + s:=natDegree_mul_le.trans (by omega)
    have l2 : (d * L * E ^ 2).natDegree <= 2 * E.natDegree + 64 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    have l3 : (g * T * E ^ 2).natDegree <= 2 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    have h1 : (W + h * (V * E)).natDegree = 2 * E.natDegree + 2 * s :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dw
    have h2 : (W + h * (V * E) + d * L * E ^ 2).natDegree = 2 * E.natDegree + 2 * s :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
    unfold n;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h2
  have aj:=ndne32 ae (by omega)
  have al : (L * o).natDegree = 2 * E.natDegree + 64 + s:=by
    rw[natDegree_mul w au,v,ag];omega
  have am : (L * n).natDegree = 2 * E.natDegree + 64 + 2 * s:=by
    rw[natDegree_mul w aj,v,ae];omega
  have an : (T * n).natDegree = 2 * E.natDegree + 32 + 2 * s:=by
    rw[natDegree_mul y aj,dt,ae];omega
  obtain ⟨d7,hd7,dtr⟩ : ∃ d7,(d7 = 32 + s \/ (s < 64 /\ d7 = 96)) /\ p.natDegree = 2 * E.natDegree + d7:=by
    have aD : (b * T * E ^ 2).natDegree <= 2 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    by_cases az:a = 0
    . refine ⟨32 + s,.inl rfl,?_⟩
      have r : (V * E + a * L * E ^ 2 + b * T * E ^ 2).natDegree = 2 * E.natDegree + s:=by
        simp only[az,zero_mul,add_zero];exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans ah
      unfold p;rw[natDegree_mul y (ndne32 r (by omega)),dt,r];omega
    . have hl : (a * L * E ^ 2).natDegree = 2 * E.natDegree + 64:=by
        rw[natDegree_mul (mul_ne_zero az w) e2,natDegree_mul az w,da,v,d0];omega
      have aC:=h64 az
      by_cases av:s < 64
      . refine ⟨96,.inr ⟨av,rfl⟩,?_⟩
        have r : (V * E + a * L * E ^ 2).natDegree = 2 * E.natDegree + 64 :=
          (natDegree_add_eq_right_of_natDegree_lt (by omega)).trans hl
        have x : (V * E + a * L * E ^ 2 + b * T * E ^ 2).natDegree = 2 * E.natDegree + 64 :=
          (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans r
        unfold p;rw[natDegree_mul y (ndne32 x (by omega)),dt,x];omega
      . refine ⟨32 + s,.inl rfl,?_⟩
        have r : (V * E + a * L * E ^ 2).natDegree = 2 * E.natDegree + s :=
          (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans ah
        have x : (V * E + a * L * E ^ 2 + b * T * E ^ 2).natDegree = 2 * E.natDegree + s :=
          (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans r
        unfold p;rw[natDegree_mul y (ndne32 x (by omega)),dt,x];omega
  have e:=udn128.pow (F:=F);let X0:=z ^ 128 + k * i ^ 128;let X1:=aa ^ 128 + j * i ^ 128;let X2:=i ^ 128
  let Y0:=ab ^ 128 + k * f ^ 128;let Y1:=t ^ 128 + j * f ^ 128;let Y2:=f ^ 128
  let Z0:=ac ^ 128 + k * m ^ 128;let Z1:=ad ^ 128 + j * m ^ 128;let Z2:=m ^ 128
  have ax:udn128 X0:=(e z).add (pk.mul (e i));have ay:udn128 X1:=(e aa).add (pj.mul (e i));have aA:udn128 X2:=e i;have ai:udn128 Y0:=(e ab).add (pk.mul (e f));have af:udn128 Y1:=(e t).add (pj.mul (e f));have ao:udn128 Y2:=e f;have ap:udn128 Z0:=(e ac).add (pk.mul (e m));have aq:udn128 Z1:=(e ad).add (pj.mul (e m));have ar:udn128 Z2:=e m
  have q:=uAz8_128
    (((ax.add (pc.mul ai)).add ((pa.mul pk).mul af)).add (pu.mul ap))
    (((ay.add (pa.mul ai)).add (((pa.mul pj).add pc).mul af)).add (pu.mul aq))
    (((aA.add (pa.mul af)).add (pc.mul ao)).add (pu.mul ar))
    ai ap af aq ao ar
    (E ^ 2) (L * E ^ 2) (T * E ^ 2) o n (L * o) (L * n) p (T * n)
    ⟨e2,ndne32 d1 (by omega),ndne32 d2 (by omega),au,aj,
      ndne32 al (by omega),ndne32 am (by omega),ndne32 dtr (by omega),ndne32 an (by omega)⟩
    (by rw[d0,d1,d2,ag,ae,al,am,dtr,an];exact sep_hi_128 _ s d7 hs aw hd7)
    (by
      unfold o n p X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2;rw[ll] at ak;rw[aB,rv] at ak
      linear_combination ak - a * (t ^ 128 + j * f ^ 128) * E ^ 2 * ll)
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩:=q;simp only[r3,r4,r5,r6,r7,r8,mul_zero,zero_mul,add_zero] at r0 r1 r2;dsimp only[X0,X1,X2,Y0,Y1,Y2,Z0,Z1,Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8;simp only[r2,r7,r8,mul_zero,add_zero] at r0 r1 r3 r4 r5 r6
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r4,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r7,eq_zero_of_pow_eq_zero r8⟩
private lemma sep_b0_128 (q v w:ℕ)(d : 0 < v)(c:v < 32)(e:v < w)(wl:w < 64)(b:w ≠ 32)(a:w < v + 32) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q + 64,q + 32,q + v,q + 64 + v,q + 96,q + w,q + 64 + w,q + 32 + w] j % 128):=by
  intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
lemma uBAw_b0_128 {E L T R V W N a c d g h u j k m n t:F[X]} {v w:ℕ}(en:E ≠ 0)(dl:L.natDegree = 64)(dt:T.natDegree = 32)(dv:V.natDegree = E.natDegree + v)(dw:W.natDegree = 2 * E.natDegree + w)(dn:N.natDegree <= 16)(vp : 0 < v)(vl:v < 32)(vw:v < w)(wl:w < 64)(nw:w ≠ 32)(lt:w < v + 32)(r:a ≠ 0)(da:a.natDegree = 0)(dd:d.natDegree = 0)(dg:g.natDegree = 0)(dh:h.natDegree = 0)(e:udn128 a)(pj:udn128 j)(pk:udn128 k)(pm:udn128 m)(pn:udn128 n)(pc:udn128 c)(pd:udn128 d)(pg:udn128 g)(ph:udn128 h)(pu:udn128 u)(pt:udn128 t)(ll:L ^ 2 = T + j * L + k)(tt:T ^ 2 = N + m * T + n * L + t)(rv:R = V + (a * L + c) * E)(aC:R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)(ae ag ah af aa ab p o f:F[X])(aq:ae ^ 128 * E ^ 2 + ag ^ 128 * R * E + ah ^ 128 * R ^ 2 +
      af ^ 128 * L * E ^ 2 + aa ^ 128 * L * R * E + ab ^ 128 * L * R ^ 2 +
      p ^ 128 * L ^ 2 * E ^ 2 + o ^ 128 * L ^ 2 * R * E + f ^ 128 * L ^ 2 * R ^ 2 = 0) :
    ae = 0 /\ ag = 0 /\ ah = 0 /\ af = 0 /\ aa = 0 /\ ab = 0 /\ p = 0 /\ o = 0 /\ f = 0:=by
  have s:=ndne32 dl (by decide)
  have tn:=ndne32 dt (by decide)
  have vn:=ndne32 dv (by omega)
  have wn:=ndne32 dw (by omega)
  have e2:=pow_ne_zero 2 en;let z:=V * E;let TR:=a * L * T * E ^ 2 + T * (V * E);let i:=W + h * (V * E);let ai:=a * (L * i) - g * T * (V * E);let aj:=a * (T * i + g * N * E ^ 2) - d * T * (V * E);have d0 : (E ^ 2).natDegree = 2 * E.natDegree:=natDegree_pow E 2;have d1 : (L * E ^ 2).natDegree = 2 * E.natDegree + 64:=by rw[natDegree_mul s e2,d0,dl];omega
  have d2 : (T * E ^ 2).natDegree = 2 * E.natDegree + 32:=by rw[natDegree_mul tn e2,d0,dt];omega
  have ac:z.natDegree = 2 * E.natDegree + v:=by unfold z;rw[natDegree_mul vn en,dv];omega
  have ax : (V * E).natDegree = 2 * E.natDegree + v:=ac;have ap:=ndne32 ac (by omega)
  have ar : (L * z).natDegree = 2 * E.natDegree + 64 + v:=by rw[natDegree_mul s ap,dl,ac];omega
  have aw:TR.natDegree = 2 * E.natDegree + 96:=by
    have h1 : (a * L * T * E ^ 2).natDegree = 2 * E.natDegree + 96:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero r s) tn) e2,
        natDegree_mul (mul_ne_zero r s) tn,natDegree_mul r s,da,dl,dt,d0];omega
    have h2 : (T * (V * E)).natDegree = 2 * E.natDegree + 32 + v:=by
      rw[natDegree_mul tn ap,dt,ac];omega
    unfold TR;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have ak:i.natDegree = 2 * E.natDegree + w:=by
    have l : (h * (V * E)).natDegree <= 2 * E.natDegree + v:=natDegree_mul_le.trans (by omega)
    unfold i;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dw
  have am:=ndne32 ak (by omega)
  have au:ai.natDegree = 2 * E.natDegree + 64 + w:=by
    have h1 : (a * (L * i)).natDegree = 2 * E.natDegree + 64 + w:=by
      rw[natDegree_mul r (mul_ne_zero s am),natDegree_mul s am,da,dl,ak];omega
    have h2 : (g * T * (V * E)).natDegree <= 2 * E.natDegree + 32 + v :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[dg,dt,ax];omega))
    unfold ai;exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h1
  have av:aj.natDegree = 2 * E.natDegree + 32 + w:=by
    have h1 : (T * i).natDegree = 2 * E.natDegree + 32 + w:=by rw[natDegree_mul tn am,dt,ak];omega
    have l1 : (g * N * E ^ 2).natDegree <= 2 * E.natDegree + 16 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[dg,d0];omega))
    have s1 : (T * i + g * N * E ^ 2).natDegree = 2 * E.natDegree + 32 + w :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
    have h2 : (a * (T * i + g * N * E ^ 2)).natDegree = 2 * E.natDegree + 32 + w:=by
      rw[natDegree_mul r (ndne32 s1 (by omega)),da,s1];omega
    have l2 : (d * T * (V * E)).natDegree <= 2 * E.natDegree + 32 + v :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[dd,dt,ax];omega))
    unfold aj;exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h2
  have b:=udn128.pow (F:=F);let X0:=ae ^ 128 + k * p ^ 128;let X1:=af ^ 128 + j * p ^ 128;let X2:=p ^ 128
  let Y0:=ag ^ 128 + k * o ^ 128;let Y1:=aa ^ 128 + j * o ^ 128;let Y2:=o ^ 128
  let Z0:=ah ^ 128 + k * f ^ 128;let Z1:=ab ^ 128 + j * f ^ 128;let Z2:=f ^ 128
  have az:udn128 X0:=(b ae).add (pk.mul (b p));have aA:udn128 X1:=(b af).add (pj.mul (b p));have aB:udn128 X2:=b p;have ao:udn128 Y0:=(b ag).add (pk.mul (b o));have ad:udn128 Y1:=(b aa).add (pj.mul (b o));have ay:udn128 Y2:=b o;have al:udn128 Z0:=(b ah).add (pk.mul (b f));have x:udn128 Z1:=(b ab).add (pj.mul (b f));have y:udn128 Z2:=b f
  have q:=uAz8_128
    (e.mul (((az.add (pc.mul ao)).add (pu.mul al)).add
      ((pk.mul ((e.mul ad).add (pd.mul x))).add (pt.mul (pg.mul y)))))
    (e.mul (((aA.add ((e.mul ao).add (pd.mul al))).add ((pc.mul ad).add (pu.mul x))).add
      ((pj.mul ((e.mul ad).add (pd.mul x))).add (pn.mul (pg.mul y)))))
    (e.mul (((aB.add (pg.mul al)).add ((e.mul ad).add (pd.mul x))).add
      (((pc.mul ay).add (pu.mul y)).add (pm.mul (pg.mul y)))))
    (e.mul ao) (e.mul ad) ((e.mul ay).add ((pg.mul x).add (pd.mul y)))
    (e.mul al) x y
    (E ^ 2) (L * E ^ 2) (T * E ^ 2) z (L * z) TR i ai aj
    ⟨e2,ndne32 d1 (by omega),ndne32 d2 (by omega),ap,ndne32 ar (by omega),
      ndne32 aw (by omega),am,ndne32 au (by omega),ndne32 av (by omega)⟩
    (by rw[d0,d1,d2,ac,ar,aw,ak,au,av];exact sep_b0_128 _ v w vp vl vw wl nw lt)
    (by
      unfold z TR i ai aj X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2;rw[ll] at aq;rw[aC,rv] at aq
      linear_combination a * (aq - (a * (aa ^ 128 + j * o ^ 128) + d * (ab ^ 128 + j * f ^ 128)) * E ^ 2 * ll -
        g * f ^ 128 * E ^ 2 * tt))
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩:=q;simp only[r,mul_eq_zero,false_or] at r0 r1 r2 r3 r4 r6;simp only[r7,r8,mul_zero,zero_mul,add_zero] at r5;simp only[r,mul_eq_zero,false_or] at r5;simp only[r3,r4,r5,r6,r7,r8,mul_zero,zero_mul,add_zero] at r0 r1 r2;dsimp only[X0,X1,X2,Y0,Y1,Y2,Z0,Z1,Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8;simp only[r2,r5,r8,mul_zero,add_zero] at r0 r1 r3 r4 r6 r7
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r8⟩
private lemma sep_a0_128 (q v w:ℕ)(d : 16 <= v)(c:v < 32)(e:v < w)(wl:w < 64)(b:w ≠ 32)(a:w < v + 32) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q + 64,q + 32,q + v,q + 96,q + 32 + v,q + w,q + 64 + w,q + 64 + v] j % 128):=by
  intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
lemma uBAw_a0_128 {E L T R V W N b c d g h u j k m n t:F[X]} {v w:ℕ}(en:E ≠ 0)(s:L.natDegree = 64)(dt:T.natDegree = 32)(dv:V.natDegree = E.natDegree + v)(dw:W.natDegree = 2 * E.natDegree + w)(dn:N.natDegree <= 16)(vp : 16 <= v)(vl:v < 32)(vw:v < w)(wl:w < 64)(nw:w ≠ 32)(lt:w < v + 32)(bn:b ≠ 0)(aw:d ≠ 0)(db:b.natDegree = 0)(dd:d.natDegree = 0)(dg:g.natDegree = 0)(dh:h.natDegree = 0)(e:udn128 b)(pj:udn128 j)(pk:udn128 k)(pm:udn128 m)(pn:udn128 n)(pc:udn128 c)(pd:udn128 d)(pg:udn128 g)(ph:udn128 h)(pu:udn128 u)(pt:udn128 t)(ll:L ^ 2 = T + j * L + k)(tt:T ^ 2 = N + m * T + n * L + t)(rv:R = V + (b * T + c) * E)(aC:R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)(ac ae ag ad af aa r o f:F[X])(ap:ac ^ 128 * E ^ 2 + ae ^ 128 * R * E + ag ^ 128 * R ^ 2 +
      ad ^ 128 * L * E ^ 2 + af ^ 128 * L * R * E + aa ^ 128 * L * R ^ 2 +
      r ^ 128 * L ^ 2 * E ^ 2 + o ^ 128 * L ^ 2 * R * E + f ^ 128 * L ^ 2 * R ^ 2 = 0) :
    ac = 0 /\ ae = 0 /\ ag = 0 /\ ad = 0 /\ af = 0 /\ aa = 0 /\ r = 0 /\ o = 0 /\ f = 0:=by
  have p:=ndne32 s (by decide)
  have tn:=ndne32 dt (by decide)
  have vn:=ndne32 dv (by omega)
  have wn:=ndne32 dw (by omega)
  have e2:=pow_ne_zero 2 en;let Q1:=V * E;let LR:=b * L * T * E ^ 2 + L * (V * E);let ai:=T * (V * E) + b * N * E ^ 2;let i:=W + h * (V * E);let ah:=b * (L * i) - g * L * (V * E);let aj:=b * (T * i + g * N * E ^ 2) - d * L * (V * E);have d0 : (E ^ 2).natDegree = 2 * E.natDegree:=natDegree_pow E 2;have d1 : (L * E ^ 2).natDegree = 2 * E.natDegree + 64:=by rw[natDegree_mul p e2,d0,s];omega
  have d2 : (T * E ^ 2).natDegree = 2 * E.natDegree + 32:=by rw[natDegree_mul tn e2,d0,dt];omega
  have x:Q1.natDegree = 2 * E.natDegree + v:=by unfold Q1;rw[natDegree_mul vn en,dv];omega
  have ay : (V * E).natDegree = 2 * E.natDegree + v:=x;have am:=ndne32 x (by omega)
  have av:LR.natDegree = 2 * E.natDegree + 96:=by
    have h1 : (b * L * T * E ^ 2).natDegree = 2 * E.natDegree + 96:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero bn p) tn) e2,
        natDegree_mul (mul_ne_zero bn p) tn,natDegree_mul bn p,db,s,dt,d0];omega
    have h2 : (L * (V * E)).natDegree = 2 * E.natDegree + 64 + v:=by
      rw[natDegree_mul p am,s,x];omega
    unfold LR;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have ar:ai.natDegree = 2 * E.natDegree + 32 + v:=by
    have h1 : (T * (V * E)).natDegree = 2 * E.natDegree + 32 + v:=by rw[natDegree_mul tn am,dt,x];omega
    have l1 : (b * N * E ^ 2).natDegree <= 2 * E.natDegree + 16 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[db,d0];omega))
    unfold ai;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have ak:i.natDegree = 2 * E.natDegree + w:=by
    have l : (h * (V * E)).natDegree <= 2 * E.natDegree + v:=natDegree_mul_le.trans (by omega)
    unfold i;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dw
  have an:=ndne32 ak (by omega)
  have aq:ah.natDegree = 2 * E.natDegree + 64 + w:=by
    have h1 : (b * (L * i)).natDegree = 2 * E.natDegree + 64 + w:=by
      rw[natDegree_mul bn (mul_ne_zero p an),natDegree_mul p an,db,s,ak];omega
    have h2 : (g * L * (V * E)).natDegree <= 2 * E.natDegree + 64 + v :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[dg,s,ay];omega))
    unfold ah;exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h1
  have au:aj.natDegree = 2 * E.natDegree + 64 + v:=by
    have h1 : (b * (T * i + g * N * E ^ 2)).natDegree <= 2 * E.natDegree + 32 + w:=by
      have s1 : (T * i).natDegree = 2 * E.natDegree + 32 + w:=by rw[natDegree_mul tn an,dt,ak];omega
      have s2 : (g * N * E ^ 2).natDegree <= 2 * E.natDegree + 16 :=
        natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw[dg,d0];omega))
      exact natDegree_mul_le.trans (by have:=natDegree_add_le (T * i) (g * N * E ^ 2);omega)
    have h2 : (d * L * (V * E)).natDegree = 2 * E.natDegree + 64 + v:=by
      rw[natDegree_mul (mul_ne_zero aw p) am,natDegree_mul aw p,dd,s,x];omega
    unfold aj;exact (natDegree_sub_eq_right_of_natDegree_lt (by omega)).trans h2
  have a:=udn128.pow (F:=F);let X0:=ac ^ 128 + k * r ^ 128;let X1:=ad ^ 128 + j * r ^ 128;let X2:=r ^ 128
  let Y0:=ae ^ 128 + k * o ^ 128;let Y1:=af ^ 128 + j * o ^ 128;let Y2:=o ^ 128
  let Z0:=ag ^ 128 + k * f ^ 128;let Z1:=aa ^ 128 + j * f ^ 128;let Z2:=f ^ 128
  have az:udn128 X0:=(a ac).add (pk.mul (a r));have aA:udn128 X1:=(a ad).add (pj.mul (a r));have aB:udn128 X2:=a r;have ao:udn128 Y0:=(a ae).add (pk.mul (a o));have ax:udn128 Y1:=(a af).add (pj.mul (a o));have ab:udn128 Y2:=a o;have al:udn128 Z0:=(a ag).add (pk.mul (a f));have y:udn128 Z1:=(a aa).add (pj.mul (a f));have z:udn128 Z2:=a f
  have q:=uAz8_128
    (e.mul (((az.add (pc.mul ao)).add (pu.mul al)).add
      ((pk.mul (pd.mul y)).add (pt.mul ((e.mul ab).add (pg.mul z))))))
    (e.mul (((aA.add (pd.mul al)).add ((pc.mul ax).add (pu.mul y))).add
      ((pj.mul (pd.mul y)).add (pn.mul ((e.mul ab).add (pg.mul z))))))
    (e.mul (((aB.add ((e.mul ao).add (pg.mul al))).add (pd.mul y)).add
      (((pc.mul ab).add (pu.mul z)).add (pm.mul ((e.mul ab).add (pg.mul z))))))
    (e.mul ao) ((e.mul ax).add ((pg.mul y).add (pd.mul z))) (e.mul ab)
    (e.mul al) y z
    (E ^ 2) (L * E ^ 2) (T * E ^ 2) Q1 LR ai i ah aj
    ⟨e2,ndne32 d1 (by omega),ndne32 d2 (by omega),am,ndne32 av (by omega),
      ndne32 ar (by omega),an,ndne32 aq (by omega),ndne32 au (by omega)⟩
    (by rw[d0,d1,d2,x,av,ar,ak,aq,au];exact sep_a0_128 _ v w vp vl vw wl nw lt)
    (by
      unfold Q1 LR ai i ah aj X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2;rw[ll] at ap;rw[aC,rv] at ap
      linear_combination b * (ap - d * (aa ^ 128 + j * f ^ 128) * E ^ 2 * ll -
        (b * o ^ 128 + g * f ^ 128) * E ^ 2 * tt))
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩:=q;simp only[bn,mul_eq_zero,false_or] at r0 r1 r2 r3 r5 r6;simp only[r7,r8,mul_zero,zero_mul,add_zero] at r4;simp only[bn,mul_eq_zero,false_or] at r4;simp only[r3,r4,r5,r6,r7,r8,mul_zero,zero_mul,add_zero] at r0 r1 r2;dsimp only[X0,X1,X2,Y0,Y1,Y2,Z0,Z1,Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8;simp only[r2,r5,r8,mul_zero,add_zero] at r0 r1 r3 r4 r6 r7
  exact ⟨eq_zero_of_pow_eq_zero r0,eq_zero_of_pow_eq_zero r3,eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1,eq_zero_of_pow_eq_zero r4,eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2,eq_zero_of_pow_eq_zero r5,eq_zero_of_pow_eq_zero r8⟩
lemma uAz7_128 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e ≠ 0)(hi:p.natDegree < e.natDegree + 32)(af:p.natDegree ≠ e.natDegree + 4)(ag:p.natDegree ≠ e.natDegree + 8)(ae:p.natDegree ≠ e.natDegree + 16)(f o z i s aa l y ab:F[X])(ac:let L:=linear η low5;let r:=e * linear η high5 + p
      f ^ 128 * e ^ 2 + o ^ 128 * r * e + z ^ 128 * r ^ 2 +
      i ^ 128 * L * e ^ 2 + s ^ 128 * L * r * e + aa ^ 128 * L * r ^ 2 +
      l ^ 128 * L ^ 2 * e ^ 2 + y ^ 128 * L ^ 2 * r * e + ab ^ 128 * L ^ 2 * r ^ 2 = 0) :
    f = 0 /\ o = 0 /\ z = 0 /\ i = 0 /\ s = 0 /\ aa = 0 /\ l = 0 /\ y = 0 /\ ab = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq_128 η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,_⟩:=Hq;let L:=linear η low5;let R:=e * linear η high5 + p
  have dl:L.natDegree = 64:=udv η low5 6 unQ.1 unQ.2;let V:=e * V₀ + p;let W:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  let v:=max 16 (p.natDegree - e.natDegree);let w:=max 8 (2 * p.natDegree - 2 * e.natDegree)
  have dv:V.natDegree = e.natDegree + v:=by
    have j:=natDegree_mul en (ndne32 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree < e.natDegree + 16
    . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    . rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree = 2 * e.natDegree + w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (ndne32 dw0 (by decide))
    rw[natDegree_pow] at j;have d0:=natDegree_pow p 2;have low:=(natDegree_mul_le (p:=h * p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x : (e ^ 2 * W₀ + p ^ 2).natDegree = 2 * e.natDegree + w:=by
      unfold w
      by_cases a:p.natDegree < e.natDegree + 4
      . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      . rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;unfold w at *
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have rv:R = V + (a * L + b * T + c) * e:=by unfold R V L;rw[rr];ring
  have ad:R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAX_128 en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv ad f o z i s aa l y ab ac
private def uAVr4 {K:Type} [Field K](h a b c d:K) :=
  ((a ^ 2 + h ^ 2 * b) ^ 2 + h ^ 6 * c) ^ 2 + h ^ 14 * d
private lemma uBUc_128 :
    uAVr4 coh32 (atIndex coW32 0) (atIndex coW32 1) (atIndex coW32 2) (atIndex coW32 3) ≠ 0:=by
  decide +kernel
private lemma uD0y_128 (h b a c:F) :
    uAVr4 h (h * b) (b ^ 2 + h * a) (a ^ 2 + h * c) (c ^ 2) = 0:=by
  unfold uAVr4
  have h1 : (h * b) ^ 2 + h ^ 2 * (b ^ 2 + h * a) = h ^ 3 * a:=by
    rw[mul_pow,mul_add,<- add_assoc,CharTwo.add_self_eq_zero];ring
  have h2 : (h ^ 3 * a) ^ 2 + h ^ 6 * (a ^ 2 + h * c) = h ^ 7 * c:=by
    rw[mul_pow,<- pow_mul,show 3 * 2 = 6 by decide,mul_add,<- add_assoc,CharTwo.add_self_eq_zero];ring
  rw[h1,h2,mul_pow,<- pow_mul,show 7 * 2 = 14 by decide,CharTwo.add_self_eq_zero]
private lemma uCb4_128 (η:BF64 →+* F)(A:F[X])(c:A.natDegree <= 4) :
    0 < (linear η coW32 + A ^ 2 - C (η coh32) * A).natDegree:=by
  by_contra! lo
  have b (n:ℕ) : η (atIndex coW32 n) = (A ^ 2).coeff (2 ^ n) + η coh32 * A.coeff (2 ^ n):=by
    have a:=coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0 < 2 ^ n by positivity))
    rw[coeff_sub,coeff_add,uek,coeff_C_mul] at a;have t:=eq_sub_of_add_eq (sub_eq_zero.mp a);rw[t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  have no:=(map_ne_zero η).mpr uBUc_128;simp only[uAVr4,map_add,map_mul,map_pow,b,uAry] at no;apply no;norm_num[coeff_eq_zero_of_natDegree_lt (c.trans_lt (show 4 < 8 by decide))]
  exact uD0y_128 _ _ _ _
private lemma uBko_128 (η:BF64 →+* F) {e p:F[X]}(b : 0 < e.natDegree)(f:p.natDegree <= e.natDegree + 4) :
    2 * e.natDegree < (e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e).natDegree:=by
  obtain ⟨A,B,bl,ef⟩:=uASy e p b;have a:e ≠ 0:=by intro z;rw[z,natDegree_zero] at b;omega
  have d:=uBCZ A B e p _ a f bl.le ef;have o:=uCb4_128 η A d
  have g:linear η coW32 + A ^ 2 - C (η coh32) * A ≠ 0:=by
    intro z;rw[z,natDegree_zero] at o;omega
  have h:=natDegree_mul (pow_ne_zero 2 a) g;rw[natDegree_pow] at h
  have t : (B ^ 2 - C (η coh32) * B * e).natDegree <= 2 * e.natDegree:=by
    apply (natDegree_sub_le _ _).trans;rw[natDegree_pow]
    exact max_le (by omega)
      (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
  have c:e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e =
      e ^ 2 * (linear η coW32 + A ^ 2 - C (η coh32) * A) + (B ^ 2 - C (η coh32) * B * e):=by
    rw[<- ef,add_pow_char _ _ 2];ring
  rw[c,natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
lemma uAuI_128 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e ≠ 0)(lo : 16384 < max (128 * e.natDegree + 64) (128 * p.natDegree))(aa:p.natDegree = e.natDegree + 4)(f o v i q x l s y:F[X])(ab:let L:=linear η low5;let r:=e * linear η high5 + p
      f ^ 128 * e ^ 2 + o ^ 128 * r * e + v ^ 128 * r ^ 2 +
      i ^ 128 * L * e ^ 2 + q ^ 128 * L * r * e + x ^ 128 * L * r ^ 2 +
      l ^ 128 * L ^ 2 * e ^ 2 + s ^ 128 * L ^ 2 * r * e + y ^ 128 * L ^ 2 * r ^ 2 = 0) :
    f = 0 /\ o = 0 /\ v = 0 /\ i = 0 /\ q = 0 /\ x = 0 /\ l = 0 /\ s = 0 /\ y = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq_128 η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq;let L:=linear η low5;let R:=e * linear η high5 + p
  have dl:L.natDegree = 64:=udv η low5 6 unQ.1 unQ.2;let V:=e * V₀ + p;let W:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  have nz:V₀ ≠ 0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have dv:V.natDegree = e.natDegree + 16:=by
    have k:=natDegree_mul en nz;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have he : 0 < e.natDegree:=by omega
  have ae : 2 * e.natDegree < W.natDegree:=by
    unfold W;rw[w₀,h₀];exact uBko_128 η he aa.le
  have ad:W.natDegree <= 2 * e.natDegree + 8:=by
    have a1 : (e ^ 2 * W₀).natDegree <= 2 * e.natDegree + 8 :=
      natDegree_mul_le.trans (by rw[natDegree_pow];omega)
    have a2 : (p ^ 2).natDegree <= 2 * e.natDegree + 8:=by rw[natDegree_pow];omega
    have a3 : (h * p * e).natDegree <= 2 * e.natDegree + 8 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold W;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le a1 a2)) a3)
  let w:=W.natDegree - 2 * e.natDegree;have dw:W.natDegree = 2 * e.natDegree + w:=by unfold w;omega
  have rv:R = V + (a * L + b * T + c) * e:=by unfold R V L;rw[rr];ring
  have ac:R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAX_128 en dl dt dv dw dn (by decide) (by decide)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv ac f o v i q x l s y ab
lemma uAz7_hi_128 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e ≠ 0)
    {s:ℕ}(dp:p.natDegree = e.natDegree + s)(hs : 32 < s)(ab : ¬ 16 ∣ s)(f o y i v z l w aa:F[X])(ac:let L:=linear η low5;let r:=e * linear η high5 + p
      f ^ 128 * e ^ 2 + o ^ 128 * r * e + y ^ 128 * r ^ 2 +
      i ^ 128 * L * e ^ 2 + v ^ 128 * L * r * e + z ^ 128 * L * r ^ 2 +
      l ^ 128 * L ^ 2 * e ^ 2 + w ^ 128 * L ^ 2 * r * e + aa ^ 128 * L ^ 2 * r ^ 2 = 0) :
    f = 0 /\ o = 0 /\ y = 0 /\ i = 0 /\ v = 0 /\ z = 0 /\ l = 0 /\ w = 0 /\ aa = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq_128 η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,_⟩:=Hq;let L:=linear η low5;let R:=e * linear η high5 + p
  have dl:L.natDegree = 64:=udv η low5 6 unQ.1 unQ.2;let V:=e * V₀ + p;let W:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  have dv:V.natDegree = e.natDegree + s:=by
    have j:=natDegree_mul en (ndne32 dv0 (by decide))
    unfold V;rw[natDegree_add_eq_right_of_natDegree_lt (by omega),dp]
  have dw:W.natDegree = 2 * e.natDegree + 2 * s:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (ndne32 dw0 (by decide))
    rw[natDegree_pow] at j;have d0:=natDegree_pow p 2;have low:=(natDegree_mul_le (p:=h * p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x : (e ^ 2 * W₀ + p ^ 2).natDegree = 2 * e.natDegree + 2 * s:=by
      rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact x
  have rv:R = V + (a * L + b * T + c) * e:=by unfold R V L;rw[rr];ring
  have ad:R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAX_hi_128 en dl dt dv dw hs ab (fun _ h64=>ab ⟨4,h64⟩) da db dd dg dh
    pa pj pk pc pu ll rv ad f o y i v z l w aa ac
lemma uAz7_64_128 [IsAlgClosed F](η:BF64 →+* F) {e p p1:F[X]}(α:F)(en:e ≠ 0)(hp:p = C α * linear η low5 * e + p1)
    {f:ℕ}(ag:p1.natDegree = e.natDegree + f)(ah : 32 < f)(ap:f < 64)(ai : ¬ 16 ∣ f)(l v z o w aa s y ab:F[X])(al:let L:=linear η low5;let r:=e * linear η high5 + p
      l ^ 128 * e ^ 2 + v ^ 128 * r * e + z ^ 128 * r ^ 2 +
      o ^ 128 * L * e ^ 2 + w ^ 128 * L * r * e + aa ^ 128 * L * r ^ 2 +
      s ^ 128 * L ^ 2 * e ^ 2 + y ^ 128 * L ^ 2 * r * e + ab ^ 128 * L ^ 2 * r ^ 2 = 0) :
    l = 0 /\ v = 0 /\ z = 0 /\ o = 0 /\ w = 0 /\ aa = 0 /\ s = 0 /\ y = 0 /\ ab = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq_128 η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,_,_,_,_,_,_,ej,_⟩:=Hq;let L:=linear η low5;let R:=e * linear η high5 + p
  have dl:L.natDegree = 64:=udv η low5 6 unQ.1 unQ.2;let i:=a + C α;let d':=d + (C α) ^ 2 * j;let g':=g + (C α) ^ 2;let u':=u + (C α) ^ 2 * k
  let V:=e * V₀ + p1;let W:=e ^ 2 * W₀ + p1 ^ 2 - h * p1 * e
  have ad:i.natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[da,natDegree_C];omega))
  have ao : ((C α) ^ 2).natDegree = 0:=by rw[<- map_pow,natDegree_C]
  have dj:j.natDegree = 0:=by rw[ej];exact natDegree_C _
  have ae:d'.natDegree = 0:=by
    have : ((C α) ^ 2 * j).natDegree = 0:=Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
    exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by omega))
  have af:g'.natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by omega))
  have aj:udn128 i:=pa.add (u34_128 α);have ac:udn128 ((C α) ^ 2):=by rw[pow_two];exact (u34_128 α).mul (u34_128 α)
  have ak:udn128 u':=pu.add (ac.mul pk)
  have dv:V.natDegree = e.natDegree + f:=by
    have j0:=natDegree_mul en (ndne32 dv0 (by decide))
    unfold V;rw[natDegree_add_eq_right_of_natDegree_lt (by omega),ag]
  have dw:W.natDegree = 2 * e.natDegree + 2 * f:=by
    have j0:=natDegree_mul (pow_ne_zero 2 en) (ndne32 dw0 (by decide))
    rw[natDegree_pow] at j0;have d0:=natDegree_pow p1 2;have low:=(natDegree_mul_le (p:=h * p1) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x : (e ^ 2 * W₀ + p1 ^ 2).natDegree = 2 * e.natDegree + 2 * f:=by
      rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact x
  have rv:R = V + (i * L + b * T + c) * e:=by
    unfold R V L i;rw[hp,rr];ring
  have am:R ^ 2 = W + h * (V * e) + (d' * L + g' * T + u') * e ^ 2:=by
    unfold R W V L d' g' u';rw[hp,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,ss,ll];ring
  exact uBAX_hi_128 en dl dt dv dw ah ai (fun _ h64=>by omega) ad db ae af dh
    aj pj pk pc ak ll rv am l v z o w aa s y ab al
lemma indep128_shift [IsAlgClosed F] {e a L:F[X]}(α:F)(g : ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X],
      a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * a * e + c₀ ^ 128 * a ^ 2 +
      a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * a * e + c₁ ^ 128 * L * a ^ 2 +
      a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * a * e + c₂ ^ 128 * L ^ 2 * a ^ 2 = 0 ->
      a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\ a₂ = 0 /\ b₂ = 0 /\ c₂ = 0) :
    let r:=a + C α * Polynomial.X ^ 128 * e
    ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X],
      a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
      a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
      a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 = 0 ->
      a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\ a₂ = 0 /\ b₂ = 0 /\ c₂ = 0:=by
  obtain ⟨β,hβ⟩:=IsAlgClosed.exists_pow_nat_eq α (n:=128) (by decide)
  let t:F[X]:=C β * Polynomial.X
  have i:t ^ 128 = C α * Polynomial.X ^ 128:=by
    unfold t;rw[mul_pow,<- map_pow,hβ]
  intro r a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel
  have b (u v w:F[X]) : (u + v * t + w * t ^ 2) ^ 128 = u ^ 128 + v ^ 128 * t ^ 128 + w ^ 128 * (t ^ 128) ^ 2:=by
    have f : (t ^ 2) ^ 128 = (t ^ 128) ^ 2:=by rw[<- pow_mul,mul_comm,pow_mul]
    rw[show (128:ℕ) = 2 ^ 7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
      show (2:ℕ) ^ 7 = 128 by decide,mul_pow v t,mul_pow w (t ^ 2),f]
  have d : (a₀ + b₀ * t + c₀ * t ^ 2) ^ 128 * e ^ 2 + b₀ ^ 128 * a * e + c₀ ^ 128 * a ^ 2 +
      (a₁ + b₁ * t + c₁ * t ^ 2) ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * a * e + c₁ ^ 128 * L * a ^ 2 +
      (a₂ + b₂ * t + c₂ * t ^ 2) ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * a * e + c₂ ^ 128 * L ^ 2 * a ^ 2 = 0:=by
    rw[b,b,b,i];have c:r = a + C α * Polynomial.X ^ 128 * e:=rfl
    have h:r ^ 2 = a ^ 2 + (C α * Polynomial.X ^ 128) ^ 2 * e ^ 2:=by
      rw[c,add_pow_char _ _ 2,mul_pow]
    rw[c,h] at rel;linear_combination rel
  obtain ⟨h0,rfl,rfl,h1,rfl,rfl,h2,rfl,rfl⟩:=g _ _ _ _ _ _ _ _ _ d;simp only[zero_mul,add_zero] at h0 h1 h2;exact ⟨h0,rfl,rfl,h1,rfl,rfl,h2,rfl,rfl⟩
private lemma ab_nondeg_32:coa32 * cor132 + cob32 * cor032 ≠ 0:=by decide +kernel
private lemma Va4_nz_32:atIndex coV32 4 * cor032 + coa32 * atIndex coR032 4 ≠ 0:=by decide +kernel
private lemma Vb4_nz_32:atIndex coV32 4 * cor132 + cob32 * atIndex coR032 4 ≠ 0:=by decide +kernel
private lemma dpp_a0_nz_32:cod32 * cor032 ^ 2 + coa32 ^ 2 * cord32 ≠ 0:=by decide +kernel
lemma uAz7_128_Q [IsAlgClosed F](η:BF64 →+* F) {e p Q:F[X]}(α:F)(y:e ≠ 0)(hp:p = C α * linear η coc32 * e + Q)
    {f:ℕ}(dq:Q.natDegree = e.natDegree + f)(aF : (32 < f /\ f < 64 /\ ¬ 16 ∣ f) \/ (8 < f /\ f < 32 /\ ¬ 4 ∣ f))(z ac af aa ad ag ab ae ah:F[X])(ao:let L:=linear η low5;let r:=e * linear η high5 + p
      z ^ 128 * e ^ 2 + ac ^ 128 * r * e + af ^ 128 * r ^ 2 +
      aa ^ 128 * L * e ^ 2 + ad ^ 128 * L * r * e + ag ^ 128 * L * r ^ 2 +
      ab ^ 128 * L ^ 2 * e ^ 2 + ae ^ 128 * L ^ 2 * r * e + ah ^ 128 * L ^ 2 * r ^ 2 = 0) :
    z = 0 /\ ac = 0 /\ af = 0 /\ aa = 0 /\ ad = 0 /\ ag = 0 /\ ab = 0 /\ ae = 0 /\ ah = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq_128 η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq;let L:=linear η low5;let R:=e * linear η high5 + p
  have dl:L.natDegree = 64:=udv η low5 6 unQ.1 unQ.2
  have aK:linear η coc32 = linear η coR032 + C (η cor032) * L + C (η cor132) * T + Polynomial.X ^ 128:=by
    let σ:BF64 →+* F[X]:=C.comp η;change ucw.leval σ coc32 Polynomial.X = _;rw[rowTop32,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lshift];simp[L,eT,linear,ucw.leval,σ]
  have aM : (linear η coc32) ^ 2 = linear η coWR32 + C (η corh32) * V₀ +
      C (η cord32) * L + C (η corg32) * T + (linear η coru32) ^ 128:=by
    let σ:BF64 →+* F[X]:=C.comp η;change (ucw.leval σ coc32 Polynomial.X) ^ 2 = _
    rw[<- ucw.lsq,rowR232,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lplus,
      ucw.lscale,ucw.lscale,ucw.lscale,ucw.lshift]
    simp[L,eT,eV,linear,σ]
  let s:=a + C α * C (η cor032);let q:=b + C α * C (η cor132);let c':=c + C α * Polynomial.X ^ 128;let d':=d + (C α) ^ 2 * C (η cord32);let g':=g + (C α) ^ 2 * C (η corg32);let u':=u + (C α) ^ 2 * (linear η coru32) ^ 128;let o:=V₀ + C α * linear η coR032;let V:=e * o + Q
  let W:=e ^ 2 * (W₀ + (C α) ^ 2 * linear η coWR32 + (C α) ^ 2 * C (η corh32) * V₀ -
    h * C α * linear η coR032) + Q ^ 2 - h * Q * e
  have ar:s.natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[da,<- map_mul,natDegree_C];omega))
  have au:q.natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[db,<- map_mul,natDegree_C];omega))
  have aj:d'.natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[dd,<- map_pow,<- map_mul,natDegree_C];omega))
  have ak:g'.natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[dg,<- map_pow,<- map_mul,natDegree_C];omega))
  have aw:udn128 s:=pa.add ((u34_128 α).mul (u34_128 _));have aB:udn128 q:=pb.add ((u34_128 α).mul (u34_128 _));have al:udn128 c':=pc.add ((u34_128 α).mul ⟨Polynomial.X,rfl⟩);have az:udn128 ((C α) ^ 2):=by rw[pow_two];exact (u34_128 α).mul (u34_128 α)
  have ax:udn128 d':=pd.add (az.mul (u34_128 _));have ay:udn128 g':=pg.add (az.mul (u34_128 _));have am:udn128 u':=pu.add (az.mul ⟨_,rfl⟩);have aG : (linear η coR032).natDegree <= 16:=ujC η coR032 4 (by decide)
  have aq:o.natDegree <= 16:=(natDegree_add_le _ _).trans (max_le dv0.le ((natDegree_C_mul_le _ _).trans aG));have aR : (linear η coWR32).natDegree <= 8:=ujC η coWR32 3 (by decide)
  have aX : (W₀ + (C α) ^ 2 * linear η coWR32 + (C α) ^ 2 * C (η corh32) * V₀ -
      h * C α * linear η coR032).natDegree <= 16:=by
    have h1 : ((C α) ^ 2 * linear η coWR32).natDegree <= 8:=by rw[<- map_pow];exact (natDegree_C_mul_le _ _).trans aR
    have h2 : ((C α) ^ 2 * C (η corh32) * V₀).natDegree <= 16:=by
      rw[<- map_pow,<- map_mul];exact (natDegree_C_mul_le _ _).trans dv0.le
    have h3 : (h * C α * linear η coR032).natDegree <= 16:=by
      rw[eh,<- map_mul];exact (natDegree_C_mul_le _ _).trans aG
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) h2)) h3)
  have rv:R = V + (s * L + q * T + c') * e:=by
    unfold R V o s q c' L;rw[hp,rr,aK];ring
  have ap:R ^ 2 = W + h * (V * e) + (d' * L + g' * T + u') * e ^ 2:=by
    unfold R W V o d' g' u' L;rw[hp,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,ss,aM];ring
  have dw:W.natDegree = 2 * e.natDegree + 2 * f:=by
    have h1 : (e ^ 2 * (W₀ + (C α) ^ 2 * linear η coWR32 + (C α) ^ 2 * C (η corh32) * V₀ -
        h * C α * linear η coR032)).natDegree <= 2 * e.natDegree + 16 :=
      natDegree_mul_le.trans (by rw[natDegree_pow];omega)
    have h2 : (Q ^ 2).natDegree = 2 * e.natDegree + 2 * f:=by rw[natDegree_pow,dq];omega
    have h3 : (h * Q * e).natDegree <= 2 * e.natDegree + f :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    have aZ : 8 < f:=by rcases aF with ⟨h,_,_⟩ | ⟨h,_,_⟩ <;> omega
    have s1 : (e ^ 2 * (W₀ + (C α) ^ 2 * linear η coWR32 + (C α) ^ 2 * C (η corh32) * V₀ -
        h * C α * linear η coR032) + Q ^ 2).natDegree = 2 * e.natDegree + 2 * f :=
      (natDegree_add_eq_right_of_natDegree_lt (by omega)).trans h2
    unfold W;exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans s1
  rcases aF with ⟨hs,hl,n16⟩ | ⟨hs,hl,n4⟩
  . have dv:V.natDegree = e.natDegree + f:=by
      have l : (e * o).natDegree <= e.natDegree + 16:=natDegree_mul_le.trans (by omega)
      unfold V;rw[natDegree_add_eq_right_of_natDegree_lt (by omega),dq]
    exact uBAX_hi_128 y dl dt dv dw hs n16 (fun _ h64=>by omega) ar au aj ak dh
      aw pj pk al am ll rv ap z ac af aa ad ag ab ae ah ao
  .
    have n16 : ¬ 16 ∣ f:=fun ⟨k,hk⟩=>n4 ⟨4 * k,by omega⟩
    have aE:o.coeff 16 = η (atIndex coV32 4) + α * η (atIndex coR032 4):=by
      unfold o;rw[eV,coeff_add,coeff_C_mul,show (16:ℕ) = 2 ^ 4 by decide,uek,uek]
    have aL:s ≠ 0 \/ q ≠ 0:=by
      by_contra hboth;push_neg at hboth
      rcases hboth with ⟨ha0,hb0⟩
      have av : η coa32 + α * η cor032 = 0:=by
        have:=congrArg (fun p:F[X]=>p.coeff 0) ha0
        simp[s,ea] at this;exact this
      have aA : η cob32 + α * η cor132 = 0:=by
        have:=congrArg (fun p:F[X]=>p.coeff 0) hb0
        simp[q,eb] at this;exact this
      apply (map_ne_zero η).mpr ab_nondeg_32;rw[map_add,map_mul,map_mul,<- CharTwo.sub_eq_add];linear_combination η cor132 * av - η cor032 * aA
    by_cases ha0:s = 0
    . have aQ:q ≠ 0:=by rcases aL with h | h;exact (h ha0).elim;exact h
      have av : η coa32 + α * η cor032 = 0:=by
        have:=congrArg (fun p:F[X]=>p.coeff 0) ha0
        simp[s,ea] at this;exact this
      have aN:d' ≠ 0:=by
        intro aT
        have aS : η cod32 + α ^ 2 * η cord32 = 0:=by
          have:=congrArg (fun p:F[X]=>p.coeff 0) aT
          simp[d',ed,<- map_pow] at this;exact this
        apply (map_ne_zero η).mpr dpp_a0_nz_32;rw[map_add,map_mul,map_mul,map_pow,map_pow,<- CharTwo.sub_eq_add];have aJ : (η coa32 + α * η cor032) ^ 2 = 0:=by rw[av];ring
        rw[add_pow_char _ _ 2,mul_pow] at aJ;linear_combination (η cor032) ^ 2 * aS - η cord32 * aJ
      have ai:o.coeff 16 ≠ 0:=by
        rw[aE];intro hz
        apply (map_ne_zero η).mpr Va4_nz_32;rw[map_add,map_mul,map_mul,<- CharTwo.sub_eq_add];linear_combination η cor032 * hz - η (atIndex coR032 4) * av
      have x:o.natDegree = 16:=le_antisymm aq (le_natDegree_of_ne_zero ai);let v:=max 16 f
      have dv:V.natDegree = e.natDegree + v:=by
        have h1 : (e * o).natDegree = e.natDegree + 16:=by
          rw[natDegree_mul y (ndne32 x (by decide)),x]
        unfold V v
        by_cases aH:f < 16
        . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
        . have aI:f ≠ 16:=fun h=>n16 ⟨1,h⟩
          rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
      have aC:R = V + (q * T + c') * e:=by rw[rv,ha0,zero_mul,zero_add]
      exact uBAw_a0_128 y dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
        (by unfold v;omega) (by omega) (by omega) (by unfold v;omega) aQ aN
        au aj ak dh aB pj pk pm pn al ax ay ph am pt ll tt aC ap
        z ac af aa ad ag ab ae ah ao
    . by_cases hb0:q = 0
      . have aA : η cob32 + α * η cor132 = 0:=by
          have:=congrArg (fun p:F[X]=>p.coeff 0) hb0
          simp[q,eb] at this;exact this
        have ai:o.coeff 16 ≠ 0:=by
          rw[aE];intro hz
          apply (map_ne_zero η).mpr Vb4_nz_32;rw[map_add,map_mul,map_mul,<- CharTwo.sub_eq_add];linear_combination η cor132 * hz - η (atIndex coR032 4) * aA
        have x:o.natDegree = 16:=le_antisymm aq (le_natDegree_of_ne_zero ai);let v:=max 16 f
        have dv:V.natDegree = e.natDegree + v:=by
          have h1 : (e * o).natDegree = e.natDegree + 16:=by
            rw[natDegree_mul y (ndne32 x (by decide)),x]
          unfold V v
          by_cases aH:f < 16
          . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
          . have aI:f ≠ 16:=fun h=>n16 ⟨1,h⟩
            rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
        have aC:R = V + (s * L + c') * e:=by rw[rv,hb0,zero_mul,add_zero]
        exact uBAw_b0_128 y dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
          (by unfold v;omega) (by omega) (by omega) (by unfold v;omega) ha0
          ar aj ak dh aw pj pk pm pn al ax ay ph am pt ll tt aC ap
          z ac af aa ad ag ab ae ah ao
      .
        by_cases ai:o.coeff 16 = 0
        .
          have aW:o.natDegree <= 8:=by
            apply natDegree_le_iff_coeff_eq_zero.mpr;intro k hk
            by_cases aO:k = 16
            . rw[aO];exact ai
            . by_cases aP : 16 < k
              . exact coeff_eq_zero_of_natDegree_lt (aq.trans_lt aP)
              .
                unfold o;rw[eV,coeff_add,coeff_C_mul]
                have aD : ∀ i:ℕ,2 ^ i ≠ k:=by
                  intro i hi
                  have aY:i <= 4:=by
                    by_contra h4;push_neg at h4
                    have:=Nat.pow_le_pow_right (by decide : 1 <= 2) h4;omega
                  interval_cases i <;> omega
                have aU : (linear η coV32).coeff k = 0:=by
                  by_contra h;obtain ⟨i,hi⟩:=ueW η coV32 k (by omega) h;exact aD i hi.symm
                have aV : (linear η coR032).coeff k = 0:=by
                  by_contra h;obtain ⟨i,hi⟩:=ueW η coR032 k (by omega) h;exact aD i hi.symm
                rw[aU,aV,mul_zero,add_zero]
          have dv:V.natDegree = e.natDegree + f:=by
            have l : (e * o).natDegree <= e.natDegree + 8:=natDegree_mul_le.trans (by omega)
            unfold V;rw[natDegree_add_eq_right_of_natDegree_lt (by omega),dq]
          have vn:=ndne32 dv (by omega)
          have wn:=ndne32 dw (by omega)
          exact uBAw_128 y dl dt (v:=2 * e.natDegree + f) (w:=2 * e.natDegree + 2 * f)
            (by omega) dw dn vn wn (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            ha0 hb0 ar au aj ak dh aw aB pj pk pm pn al ax ay ph am pt
            ll tt rv ap z ac af aa ad ag ab ae ah ao
        . have x:o.natDegree = 16:=le_antisymm aq (le_natDegree_of_ne_zero ai)
          let v:=max 16 f
          have dv:V.natDegree = e.natDegree + v:=by
            have h1 : (e * o).natDegree = e.natDegree + 16:=by
              rw[natDegree_mul y (ndne32 x (by decide)),x]
            unfold V v
            by_cases aH:f < 16
            . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
            . have aI:f ≠ 16:=fun h=>n16 ⟨1,h⟩
              rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
          have vn:=ndne32 dv (by unfold v;omega)
          have wn:=ndne32 dw (by omega)
          exact uBAw_128 y dl dt (v:=2 * e.natDegree + v) (w:=2 * e.natDegree + 2 * f)
            (by unfold v;omega) dw dn vn wn (by unfold v;omega) (by unfold v;omega)
            (by omega) (by omega) (by omega) (by unfold v;omega) (by unfold v;omega)
            (by unfold v;omega) (by unfold v;omega) (by omega)
            ha0 hb0 ar au aj ak dh aw aB pj pk pm pn al ax ay ph am pt
            ll tt rv ap z ac af aa ad ag ab ae ah ao
private def Free128 (p q r s u v w z:F[X]) : Prop :=
  ∀ ⦃a b c d e f g h:F[X]⦄,
    udn128 a -> udn128 b -> udn128 c -> udn128 d -> udn128 e -> udn128 f -> udn128 g -> udn128 h ->
    a * p + b * q + c * r + d * s + e * u + f * v + g * w + h * z = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ e = 0 /\ f = 0 /\ g = 0 /\ h = 0
private lemma baseFree128 {p q r s u v w z:F[X]} {k t:ℕ}(pn:p ≠ 0)(dp:p.natDegree = k)(o:q.natDegree = k + 64)(dr:r.natDegree = k + 32)(ds:s.natDegree = k + t)(du:u.natDegree = k + 96)(dv:v.natDegree = k + 64 + t)(dw:w.natDegree = k + 32 + t)(dz:z.natDegree = k + 96 + t)(tp : 0 < t)(tl:t < 32) : Free128 p q r s u v w z:=by
  intro a b c d e f g h pa pb pc pd pe pf pg ph he;obtain ⟨a,rfl⟩:=pa;obtain ⟨b,rfl⟩:=pb;obtain ⟨c,rfl⟩:=pc;obtain ⟨d,rfl⟩:=pd
  obtain ⟨e,rfl⟩:=pe;obtain ⟨f,rfl⟩:=pf;obtain ⟨g,rfl⟩:=pg;obtain ⟨h,rfl⟩:=ph
  let m:=if t = 1 then 2 else 1;have mm:m ≠ t /\ 0 < m /\ m < 32:=by unfold m;split <;> omega
  have l {A:F[X]} {n:ℕ} (bd:A.natDegree = n) (pos : 0 < n) : A ≠ 0:=by
    intro x;rw[x,natDegree_zero] at bd;omega
  have aa:Function.Injective (fun j:Fin 9 =>
      ![p.natDegree,q.natDegree,r.natDegree,s.natDegree,u.natDegree,v.natDegree,
        w.natDegree,z.natDegree,((Polynomial.X:F[X]) ^ (k + m)).natDegree] j % 128):=by
    rw[dp,o,dr,ds,du,dv,dw,dz,natDegree_X_pow];let T:Fin 9 -> ℕ:=![0,64,32,t,96,64 + t,32 + t,96 + t,m];have ih:Function.Injective T:=by intro x y;fin_cases x <;> fin_cases y <;> simp[T] <;> omega
    have bd (x:Fin 9) : T x < 128:=by fin_cases x <;> simp[T] <;> omega
    have eq : ![k,k + 64,k + 32,k + t,k + 96,k + 64 + t,k + 32 + t,k + 96 + t,k + m] =
        fun j=>k + T j:=by funext j;fin_cases j <;> simp[T,add_assoc]
    intro i j h;rw[eq] at h;change (k + T i) % 128 = (k + T j) % 128 at h
    have:=bd i;have:=bd j;apply ih;omega
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ :=
    indep9_128 a b c d e f g h 0 p q r s u v w z _
      ⟨pn,l o (by omega),l dr (by omega),l ds (by omega),
        l du (by omega),l dv (by omega),l dw (by omega),l dz (by omega),
        pow_ne_zero _ X_ne_zero⟩ aa (by simp[he])
  simp
private lemma gram31_128 {A M E L T a D j:F[X]} {v:ℕ}(f:E ≠ 0)(d:L.natDegree = 64)(dt:T.natDegree = 32)(g:A.natDegree = E.natDegree + 32)(h:M.natDegree = 2 * E.natDegree + v)(da:a.natDegree = 0)(dD:D.natDegree = 0)(dj:j.natDegree = 0)(vp : 0 < v)(vl:v < 32) :
    Free128 (E ^ 3) (L * E ^ 3) (A * E ^ 2) (M * E)
      (L * A * E ^ 2 + a * T * E ^ 3) (L * M * E + D * T * E ^ 3) (A * M - a * D * T * E ^ 3)
      (L * (A * M) + a * T * M * E + D * T * A * E ^ 2 + a * D * L * T * E ^ 3 - a * D * j * T * E ^ 3):=by
  have i {B:F[X]} {n:ℕ} (bd:B.natDegree = n) (pos : 0 < n) : B ≠ 0:=by
    intro x;rw[x,natDegree_zero] at bd;omega
  have b:=i d (by decide);have c:=i g (by omega);have e:=i h (by omega)
  have k:=pow_ne_zero 2 f;have l:=pow_ne_zero 3 f
  have m:=natDegree_pow E 2;have o:=natDegree_pow E 3
  have am:=natDegree_mul c e;have p:=mul_ne_zero c e
  have q : (E ^ 3).natDegree = 3 * E.natDegree:=o;have r : (L * E ^ 3).natDegree = 3 * E.natDegree + 64:=by rw[natDegree_mul b l,d,o];omega
  have s : (A * E ^ 2).natDegree = 3 * E.natDegree + 32:=by rw[natDegree_mul c k,g,m];omega
  have t : (M * E).natDegree = 3 * E.natDegree + v:=by rw[natDegree_mul e f,h];omega
  have w : (L * A * E ^ 2 + a * T * E ^ 3).natDegree = 3 * E.natDegree + 96:=by
    have h1 : (L * A * E ^ 2).natDegree = 3 * E.natDegree + 96:=by
      rw[natDegree_mul (mul_ne_zero b c) k,natDegree_mul b c,d,g,m];omega
    have h2 : (a * T * E ^ 3).natDegree <= 3 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have y : (L * M * E + D * T * E ^ 3).natDegree = 3 * E.natDegree + 64 + v:=by
    have h1 : (L * M * E).natDegree = 3 * E.natDegree + 64 + v:=by
      rw[natDegree_mul (mul_ne_zero b e) f,natDegree_mul b e,d,h];omega
    have h2 : (D * T * E ^ 3).natDegree <= 3 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have z : (A * M - a * D * T * E ^ 3).natDegree = 3 * E.natDegree + 32 + v:=by
    have h1 : (A * M).natDegree = 3 * E.natDegree + 32 + v:=by omega
    have h2 : (a * D * T * E ^ 3).natDegree <= 3 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans (by omega))
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h1
  have d7 : (L * (A * M) + a * T * M * E + D * T * A * E ^ 2 + a * D * L * T * E ^ 3 -
      a * D * j * T * E ^ 3).natDegree = 3 * E.natDegree + 96 + v:=by
    have h0 : (L * (A * M)).natDegree = 3 * E.natDegree + 96 + v:=by rw[natDegree_mul b p,d,am];omega
    have h1 : (a * T * M * E).natDegree <= 3 * E.natDegree + 32 + v :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans (by omega))
    have h2 : (D * T * A * E ^ 2).natDegree <= 3 * E.natDegree + 64 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans (by omega))
    have h3 : (a * D * L * T * E ^ 3).natDegree <= 3 * E.natDegree + 96 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)) le_rfl).trans (by omega))
    have h4 : (a * D * j * T * E ^ 3).natDegree <= 3 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)) le_rfl).trans (by omega))
    have a1:=natDegree_add_eq_left_of_natDegree_lt (show (a * T * M * E).natDegree < (L * (A * M)).natDegree by omega)
    have a2:=natDegree_add_eq_left_of_natDegree_lt (show (D * T * A * E ^ 2).natDegree < (L * (A * M) + a * T * M * E).natDegree by omega)
    have a3:=natDegree_add_eq_left_of_natDegree_lt (show (a * D * L * T * E ^ 3).natDegree < (L * (A * M) + a * T * M * E + D * T * A * E ^ 2).natDegree by omega)
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  exact baseFree128 l q r s t w y z d7 vp vl
private def uAoA_128 (E L P Q:F[X]) : Prop :=
  ∀ ⦃x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃:F[X]⦄,
    udn128 x₀ -> udn128 x₁ -> udn128 x₂ -> udn128 x₃ ->
    udn128 y₀ -> udn128 y₁ -> udn128 y₂ -> udn128 y₃ ->
    (x₀ + y₀ * L) * E ^ 3 + (x₁ + y₁ * L) * P * E ^ 2 + (x₂ + y₂ * L) * Q * E + (x₃ + y₃ * L) * P * Q = 0 ->
    x₀ = 0 /\ x₁ = 0 /\ x₂ = 0 /\ x₃ = 0 /\ y₀ = 0 /\ y₁ = 0 /\ y₂ = 0 /\ y₃ = 0
private lemma uCbu_128 {A M E L T a D j k:F[X]} {v:ℕ}(s:E ≠ 0)(r:L.natDegree = 64)(dt:T.natDegree = 32)(m:A.natDegree = E.natDegree + 32)(o:M.natDegree = 2 * E.natDegree + v)(p:a.natDegree = 0)(n:D.natDegree = 0)(q:j.natDegree = 0)(y : 0 < v)(x:v < 32)(c:udn128 a)(b:udn128 D)(d:udn128 j)(e:udn128 k)(t:L ^ 2 = T + j * L + k) : uAoA_128 E L (A + a * L * E) (M + D * L * E ^ 2):=by
  intro aa x₁ x₂ x₃ y₀ y₁ y₂ y₃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ he;have i:=gram31_128 s r dt m o p n q y x;have g:=c.mul q₃;have h:=b.mul q₃;have f:=c.mul b
  have z:=(((c.mul q₁).add (b.mul q₂)).add (f.mul p₃)).add ((f.mul d).mul q₃);have w:=(((c.mul p₁).add (b.mul p₂)).add q₀).add ((f.mul e).mul q₃)
  have l:=i (p₀.add (z.mul e)) (w.add (z.mul d))
    (p₁.add (h.mul e)) (p₂.add (g.mul e))
    ((q₁.add (b.mul p₃)).add (h.mul d))
    ((q₂.add (c.mul p₃)).add (g.mul d))
    p₃ q₃ (by
      linear_combination he - ((a * y₁ + D * y₂ + a * D * x₃ + a * D * j * y₃) * E ^ 3 +
        y₃ * (a * M * E + D * A * E ^ 2 + a * D * L * E ^ 3)) * t)
  obtain ⟨z0,z1,z2,z3,z4,z5,rfl,rfl⟩:=l;simp only[mul_zero,zero_mul,add_zero] at z2 z3 z4 z5;simp only[z2,z3,z4,z5,mul_zero,zero_mul,add_zero,zero_add] at z0 z1;exact ⟨z0,z2,z3,rfl,z1,z4,z5,rfl⟩
private lemma uDjW_128 {E L P Q R b c g u:F[X]}(af:uAoA_128 E L P Q)(m:b ≠ 0)(i:udn128 b)(j:udn128 c)(k:udn128 g)(pu:udn128 u)(ad:P = R - c * E)(ae:Q = b * R ^ 2 - g * R * E + (g * c - b * u) * E ^ 2) :
    ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃:F[X],
      a₀ ^ 128 * E ^ 3 + a₁ ^ 128 * R * E ^ 2 + a₂ ^ 128 * R ^ 2 * E + a₃ ^ 128 * R ^ 3 +
        b₀ ^ 128 * L * E ^ 3 + b₁ ^ 128 * L * R * E ^ 2 + b₂ ^ 128 * L * R ^ 2 * E + b₃ ^ 128 * L * R ^ 3 = 0 ->
      a₀ = 0 /\ a₁ = 0 /\ a₂ = 0 /\ a₃ = 0 /\ b₀ = 0 /\ b₁ = 0 /\ b₂ = 0 /\ b₃ = 0:=by
  intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ he;let s:=a₀ ^ 128;let t:=a₁ ^ 128;let f:=a₂ ^ 128;let d:=a₃ ^ 128
  let v:=b₀ ^ 128;let w:=b₁ ^ 128;let h:=b₂ ^ 128;let e:=b₃ ^ 128
  have y : (s + v * L) * E ^ 3 + (t + w * L) * R * E ^ 2 +
      (f + h * L) * R ^ 2 * E + (d + e * L) * R ^ 3 = 0:=by
    unfold s t f d v w h e;linear_combination he
  clear he;have a (x:F[X]) : udn128 (x ^ 128):=⟨_,rfl⟩;have mx:=(k.mul j).sub (i.mul pu);have z:=k.add (j.mul i);have ms:=mx.add (j.mul k);have l:=i.mul i;have o:udn128 (b * d):=i.mul (a _);have n:udn128 (b * f + (g + c * b) * d):=(i.mul (a _)).add (z.mul (a _));have r:=((l.mul (a a₁)).add (k.mul n)).sub (ms.mul o);have aa:=(((l.mul (a a₀)).add (j.mul r)).sub (mx.mul n)).add ((j.mul mx).mul o);have q:udn128 (b * e):=i.mul (a _);have p:udn128 (b * h + (g + c * b) * e):=(i.mul (a _)).add (z.mul (a _));have g₁:=((l.mul (a b₁)).add (k.mul p)).sub (ms.mul q);have ab:=(((l.mul (a b₀)).add (j.mul g₁)).sub (mx.mul p)).add ((j.mul mx).mul q)
  have ac:=af aa r n o ab g₁ p q (by
    rw[ad,ae]
    change (a₀ ^ 128 + b₀ ^ 128 * L) * E ^ 3 + (a₁ ^ 128 + b₁ ^ 128 * L) * R * E ^ 2 +
      (f + h * L) * R ^ 2 * E + (d + e * L) * R ^ 3 = 0 at y
    linear_combination b * b * y)
  obtain ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩:=ac;simp only[f,d,h,e,m,mul_eq_zero,or_false,false_or,pow_eq_zero_iff (by decide : 128 ≠ 0)] at A3 B3
  simp only[f,d,h,e,A3,B3,zero_pow (by decide : 128 ≠ 0),mul_zero,add_zero,m,
    mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 128 ≠ 0)] at A2 B2
  simp only[f,d,h,e,A2,A3,B2,B3,zero_pow (by decide : 128 ≠ 0),mul_zero,add_zero,sub_zero,m,
    mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 128 ≠ 0)] at A1 B1
  simp only[f,d,h,e,A1,A2,A3,B1,B2,B3,zero_pow (by decide : 128 ≠ 0),mul_zero,add_zero,sub_zero,m,
    mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 128 ≠ 0)] at A0 B0
  exact ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩
private lemma uAz6_128 {E L T R V W a b c d g h u j k:F[X]} {v:ℕ}(f:E ≠ 0)(dl:L.natDegree = 64)(dt:T.natDegree = 32)(dv:V.natDegree = E.natDegree + v)(dw:W.natDegree <= 2 * E.natDegree)(vp : 0 < v)(vl:v < 32)(e:b ≠ 0)(l:b * h - g ≠ 0)(m:a.natDegree = 0)(db:b.natDegree = 0)(dd:d.natDegree = 0)(n:g.natDegree = 0)(dh:h.natDegree = 0)(dj:j.natDegree = 0)(o:udn128 a)(r:udn128 b)(pj:udn128 j)(pk:udn128 k)(pc:udn128 c)(pd:udn128 d)(s:udn128 g)(ph:udn128 h)(pu:udn128 u)(ll:L ^ 2 = T + j * L + k)(w:R = V + (a * L + b * T + c) * E)(z:R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2) :
    ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃:F[X],
      a₀ ^ 128 * E ^ 3 + a₁ ^ 128 * R * E ^ 2 + a₂ ^ 128 * R ^ 2 * E + a₃ ^ 128 * R ^ 3 +
        b₀ ^ 128 * L * E ^ 3 + b₁ ^ 128 * L * R * E ^ 2 + b₂ ^ 128 * L * R ^ 2 * E + b₃ ^ 128 * L * R ^ 3 = 0 ->
      a₀ = 0 /\ a₁ = 0 /\ a₂ = 0 /\ a₃ = 0 /\ b₀ = 0 /\ b₁ = 0 /\ b₂ = 0 /\ b₃ = 0:=by
  let A:=V + b * T * E;let M:=(b * h - g) * V * E + b * W;let D:=b * d - g * a
  have i {p q:F[X]} (dp:p.natDegree = 0) (dq:q.natDegree = 0) : (p * q).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
  have sub {p q:F[X]} (dp:p.natDegree = 0) (dq:q.natDegree = 0) : (p - q).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
  have nD:D.natDegree = 0:=sub (i db dd) (i n m);have x:=ndne32 dt (by decide);have y:=ndne32 dv (by omega)
  have dA:A.natDegree = E.natDegree + 32:=by
    have t:=natDegree_mul (mul_ne_zero e x) f;rw[natDegree_mul e x] at t;unfold A
    rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dM:M.natDegree = 2 * E.natDegree + v:=by
    have t:=natDegree_mul (mul_ne_zero l y) f;rw[natDegree_mul l y,sub (i db dh) n] at t;have u0:=natDegree_mul_le (p:=b) (q:=W);unfold M
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have base:=uCbu_128 f dl dt dA dM m nD dj vp vl o
    ((r.mul pd).sub (s.mul o)) pj pk ll
  apply uDjW_128 base e r pc s pu
  . unfold A;rw[w];ring
  . unfold M D;rw[z,w];ring
private def at8 (n:ℕ) : BF64 :=
  cob32 ^ 2 * atIndex coW32 n + cob32 * (cog32 + cob32 * coh32) * atIndex coV32 n
private def uAVq8 {K:Type} [Field K](h a b c d e:K) :=
  (((a ^ 2 + h ^ 2 * b) ^ 2 + h ^ 6 * c) ^ 2 + h ^ 14 * d) ^ 2 + h ^ 30 * e
private lemma uBUb_128:uAVq8 cog32 (at8 0) (at8 1) (at8 2) (at8 3) (at8 4) ≠ 0:=by decide +kernel
private lemma uD0t_128 (h c a b d:F) :
    uAVq8 h (h * c) (c ^ 2 + h * a) (a ^ 2 + h * b) (b ^ 2 + h * d) (d ^ 2) = 0:=by
  unfold uAVq8
  have h1 : (h * c) ^ 2 + h ^ 2 * (c ^ 2 + h * a) = h ^ 3 * a:=by
    rw[mul_pow,mul_add,<- add_assoc,CharTwo.add_self_eq_zero];ring
  have h2 : (h ^ 3 * a) ^ 2 + h ^ 6 * (a ^ 2 + h * b) = h ^ 7 * b:=by
    rw[mul_pow,<- pow_mul,show 3 * 2 = 6 by decide,mul_add,<- add_assoc,CharTwo.add_self_eq_zero];ring
  have h3 : (h ^ 7 * b) ^ 2 + h ^ 14 * (b ^ 2 + h * d) = h ^ 15 * d:=by
    rw[mul_pow,<- pow_mul,show 7 * 2 = 14 by decide,mul_add,<- add_assoc,CharTwo.add_self_eq_zero];ring
  rw[h1,h2,h3,mul_pow,<- pow_mul,show 15 * 2 = 30 by decide,CharTwo.add_self_eq_zero]
private lemma uCb3_128 (η:BF64 →+* F)(A:F[X])(d:A.natDegree <= 8)
    {H:F[X]}(f:C (η cob32) * H = C (η cog32)) :
    0 < (linear η coW32 - (H - C (η coh32)) * linear η coV32 + A ^ 2 - H * A).natDegree:=by
  by_contra! lo
  let a:=C (η cob32) * A;have e:a.natDegree <= 8:=(natDegree_C_mul_le _ _).trans d
  have k:=natDegree_mul_le (p:=(C (η cob32)) ^ 2)
    (q:=linear η coW32 - (H - C (η coh32)) * linear η coV32 + A ^ 2 - H * A)
  rw[natDegree_pow,natDegree_C] at k
  have v : (C (η cob32)) ^ 2 * (linear η coW32 - (H - C (η coh32)) * linear η coV32 + A ^ 2 - H * A) =
      C (η (cob32 ^ 2)) * linear η coW32 + C (η (cob32 * (cog32 + cob32 * coh32))) * linear η coV32 +
      a ^ 2 + C (η cog32) * a:=by
    simp only[a,sub_eq_add_neg,CharTwo.neg_eq,map_pow,map_mul,map_add];rw[<- f];ring
  rw[v] at k
  have c (n:ℕ) : η (at8 n) = (a ^ 2).coeff (2 ^ n) + η cog32 * a.coeff (2 ^ n):=by
    have b:=coeff_eq_zero_of_natDegree_lt (n:=2 ^ n) (k.trans_lt (by have:=(show 0 < (2:ℕ) ^ n by positivity);omega))
    rw[coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,uek,uek] at b;rw[at8,map_add,map_mul,map_mul];rw[add_assoc] at b;exact (eq_neg_of_add_eq_zero_left b).trans (CharTwo.neg_eq _)
  have no:=(map_ne_zero η).mpr uBUb_128;simp only[uAVq8,map_add,map_mul,map_pow,c,uAry] at no;apply no;norm_num[coeff_eq_zero_of_natDegree_lt (e.trans_lt (show 8 < 16 by decide))]
  exact uD0t_128 _ _ _ _ _
private lemma uBkm_128 (η:BF64 →+* F) {e p:F[X]}(c : 0 < e.natDegree)(j:p.natDegree <= e.natDegree + 8) {H:F[X]}(b:C (η cob32) * H = C (η cog32)) :
    2 * e.natDegree < (e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e -
      (H - C (η coh32)) * (e * linear η coV32 + p) * e).natDegree:=by
  obtain ⟨A,B,bl,ef⟩:=uASy e p c;have a:e ≠ 0:=by intro z;rw[z,natDegree_zero] at c;omega
  have i:=uBCZ A B e p _ a j bl.le ef;have o:=uCb3_128 η A i b
  have k:linear η coW32 - (H - C (η coh32)) * linear η coV32 + A ^ 2 - H * A ≠ 0:=by
    intro z;rw[z,natDegree_zero] at o;omega
  have h:=natDegree_mul (pow_ne_zero 2 a) k;rw[natDegree_pow] at h;have g : η cob32 ≠ 0:=(map_ne_zero η).mpr (by decide +kernel)
  have d:=congrArg natDegree b;rw[natDegree_C_mul g,natDegree_C] at d
  have t : (B ^ 2 - H * B * e).natDegree <= 2 * e.natDegree:=by
    apply (natDegree_sub_le _ _).trans;rw[natDegree_pow]
    exact max_le (by omega)
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have f:e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e -
      (H - C (η coh32)) * (e * linear η coV32 + p) * e =
      e ^ 2 * (linear η coW32 - (H - C (η coh32)) * linear η coV32 + A ^ 2 - H * A) +
      (B ^ 2 - H * B * e):=by
    rw[<- ef,add_pow_char _ _ 2];ring
  rw[f,natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
private lemma wlin32:atIndex coW32 0 + coh32 * atIndex coV32 0 ≠ 0:=by decide +kernel
private lemma low8_128 (η:BF64 →+* F) {e p B J:F[X]}(g : 0 < e.natDegree)(k:IsCoprime p e)(b:B.natDegree = 0)(j:J.natDegree = 0)(V W:F[X])(v:V = e * linear η coV32 + p)(w:W = e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e - B * (V * e) - J * e ^ 2) :
    e.natDegree <= W.natDegree:=by
  by_contra! low
  obtain ⟨U,R,rl,eq⟩:=uASy e p g;have c:e ≠ 0:=by intro z;rw[z,natDegree_zero] at g;omega
  have i:R ≠ 0:=by
    intro z;have o:e ∣ p:=⟨U,by rw[<- eq,z,zero_add]⟩
    have uni:=k.isUnit_of_dvd' o (dvd_refl e);have:=natDegree_eq_zero_of_isUnit uni;omega
  let H:=C (η coh32) + B;let P:=linear η coW32 + U ^ 2 - C (η coh32) * U - B * (linear η coV32 + U) - J
  have id:W = e ^ 2 * P + (R ^ 2 - H * R * e):=by
    rw[w,v,<- eq,add_pow_char _ _ 2];unfold H P;ring
  have l:H.natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv : (R ^ 2 - H * R * e).natDegree < 2 * e.natDegree:=by
    have r:=(natDegree_mul_le (p:=H * R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl);apply lt_of_le_of_lt (natDegree_sub_le _ _);rw[natDegree_pow];omega
  have h:P = 0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 c) hp;rw[natDegree_pow] at d;rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low;omega
  have n:H = 0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn i) c;rw[natDegree_mul hn i,l] at d;have:=natDegree_pow R 2;rw[id,h,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low;omega
  have m:B = C (η coh32):=by rw[eq_neg_of_add_eq_zero_right n,CharTwo.neg_eq]
  have q:linear η coW32 + C (η coh32) * linear η coV32 + J + U ^ 2 = 0:=by
    have p0:P = 0:=h;unfold P at p0;rw[m] at p0
    have h2 : (2:F[X]) = 0:=CharTwo.two_eq_zero;linear_combination p0 + C (η coh32) * U * h2 + (C (η coh32) * linear η coV32 + J) * h2
  have a:=congrArg (fun f:F[X]=>f.coeff 1) q
  rw[coeff_zero,coeff_add,coeff_add,coeff_add,coeff_C_mul,uAry,
    coeff_eq_zero_of_natDegree_lt (by omega:J.natDegree < 1),
    show (1:ℕ) = 2 ^ 0 by decide,uek,uek] at a
  simp only[show ¬ (2 ∣ (2:ℕ) ^ 0) by decide,↓reduceIte,add_zero] at a
  exact (map_ne_zero η).mpr wlin32 (by rw[map_add,map_mul];exact a)
private lemma drop32 (A B:F[X])(c : 0 < B.natDegree) :
    ∃ K:F[X],K.natDegree = 0 /\ (A - K * B).natDegree <= A.natDegree /\
      (A - K * B).natDegree ≠ B.natDegree /\ ((A - K * B) = A \/ (A - K * B).natDegree < B.natDegree):=by
  by_cases a:A.natDegree = B.natDegree
  . let K:=C (A.leadingCoeff / B.leadingCoeff)
    have b:B ≠ 0:=by intro e;rw[e,natDegree_zero] at c;omega
    have r : (A - K * B).coeff B.natDegree = 0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul,<- a,coeff_natDegree,a,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l : (A - K * B).natDegree <= A.natDegree :=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans a.ge))
    have n : (A - K * B).natDegree ≠ B.natDegree:=by
      intro h;rw[<- h,coeff_natDegree,leadingCoeff_eq_zero] at r;rw[r,natDegree_zero] at h;omega
    exact ⟨K,natDegree_C _,l,n,.inr (by omega)⟩
  . exact ⟨0,by simp,by simp,by simpa using a,Or.inl (by simp)⟩
private lemma uAt5_32 (A B D:F[X])(b : 0 < B.natDegree)(c : 0 < D.natDegree)(h:D.natDegree ≠ B.natDegree) :
    ∃ K J:F[X],K.natDegree = 0 /\ J.natDegree = 0 /\ (A - K * B - J * D).natDegree <= A.natDegree /\
      (A - K * B - J * D).natDegree ≠ B.natDegree /\ (A - K * B - J * D).natDegree ≠ D.natDegree:=by
  by_cases d:D.natDegree < B.natDegree
  . obtain ⟨K,k,kl,kn,_⟩:=drop32 A B b
    obtain ⟨J,j,jl,jn,t⟩:=drop32 (A - K * B) D c;refine ⟨K,J,k,j,jl.trans kl,?_,jn⟩;rcases t with t | t;rw[t];exact kn;omega
  . obtain ⟨J,j,jl,jn,_⟩:=drop32 A D c
    obtain ⟨K,k,kl,kn,t⟩:=drop32 (A - J * D) B b;have a:A - K * B - J * D = A - J * D - K * B:=by ring
    refine ⟨K,J,k,j,?_,?_,?_⟩
    . rw[a];exact kl.trans jl
    . rw[a];exact kn
    . rw[a];rcases t with t | t;rw[t];exact jn;omega
lemma uDPm_128 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(i:e ≠ 0)(ab:IsCoprime p e)(lo : 16384 < max (128 * e.natDegree + 64) (128 * p.natDegree))(ad:p.natDegree = e.natDegree + 8) :
    (∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X],
      let L:=linear η low5;let r:=e * linear η high5 + p
      a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
      a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
      a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 = 0 ->
      a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\ a₂ = 0 /\ b₂ = 0 /\ c₂ = 0) \/
    (∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃:F[X],
      let L:=linear η low5;let r:=e * linear η high5 + p
      a₀ ^ 128 * e ^ 3 + a₁ ^ 128 * r * e ^ 2 + a₂ ^ 128 * r ^ 2 * e + a₃ ^ 128 * r ^ 3 +
        b₀ ^ 128 * L * e ^ 3 + b₁ ^ 128 * L * r * e ^ 2 + b₂ ^ 128 * L * r ^ 2 * e + b₃ ^ 128 * L * r ^ 3 = 0 ->
      a₀ = 0 /\ a₁ = 0 /\ a₂ = 0 /\ a₃ = 0 /\ b₀ = 0 /\ b₁ = 0 /\ b₂ = 0 /\ b₃ = 0):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq_128 η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq;let L:=linear η low5;let R:=e * linear η high5 + p
  have v:L.natDegree = 64:=udv η low5 6 unQ.1 unQ.2;have he : 0 < e.natDegree:=by omega
  have dj:j.natDegree = 0:=by rw[ej];exact natDegree_C _
  let V:=e * V₀ + p
  have dv:V.natDegree = e.natDegree + 16:=by
    have z:=natDegree_mul i (ndne32 dv0 (by decide))
    unfold V;rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have vn:=ndne32 dv (by omega)
  let f:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  have aj:f.natDegree <= 2 * e.natDegree + 16:=by
    have a1 : (e ^ 2 * W₀).natDegree <= 2 * e.natDegree + 16:=natDegree_mul_le.trans (by rw[natDegree_pow];omega)
    have a2 : (p ^ 2).natDegree <= 2 * e.natDegree + 16:=by rw[natDegree_pow];omega
    have a3 : (h * p * e).natDegree <= 2 * e.natDegree + 16 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold f;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le a1 a2)) a3)
  have ai : (V * e).natDegree = 2 * e.natDegree + 16:=by rw[natDegree_mul vn i,dv];omega
  have ah : (e ^ 2).natDegree = 2 * e.natDegree:=natDegree_pow e 2;obtain ⟨B,J,dB,dJ,wle,wnv,wne⟩:=uAt5_32 f (V * e) (e ^ 2) (by omega) (by omega) (by omega)
  let W:=f - B * (V * e) - J * e ^ 2;have ae:W.natDegree <= f.natDegree:=wle;have ag:W.natDegree ≠ (V * e).natDegree:=wnv;have af:W.natDegree ≠ (e ^ 2).natDegree:=wne;have w:V = e * linear η coV32 + p:=by unfold V;rw[eV]
  have x:W = e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e - B * (V * e) - J * e ^ 2:=by
    unfold W f;rw[eW,eh]
  have low:=low8_128 η he ab dB dJ V W w x;have wn:W ≠ 0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have y:R = V + (a * L + b * T + c) * e:=by unfold V L R;rw[rr];ring
  have s:R ^ 2 = W + (h + B) * (V * e) + (d * L + g * T + (u + J)) * e ^ 2:=by
    unfold W f V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  have o:udn128 (h + B):=ph.add (u6g_128 dB);have q:udn128 (u + J):=pu.add (u6g_128 dJ);have l : (h + B).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases big : 2 * e.natDegree < W.natDegree + 16
  . left
    exact uBAw_128 i v dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      an bn da db dd dg l pa pb pj pk pm pn pc pd pg o q pt ll tt y s
  . right
    have D:b * (h + B) - g ≠ 0:=by
      intro z;have eq:=sub_eq_zero.mp z;rw[eb,eg] at eq;have aa:=uBkm_128 η he ad.le eq
      have ac:e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e -
          ((h + B) - C (η coh32)) * (e * linear η coV32 + p) * e = W + J * e ^ 2:=by
        rw[<- eh,x,w,<- eh];ring
      rw[ac] at aa
      have t0 : (W + J * e ^ 2).natDegree <= 2 * e.natDegree :=
        (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      omega
    exact uAz6_128 i v dt dv (W:=W) (by omega) (by decide) (by decide)
      bn D da db dd dg l dj pa pb pj pk pc pd pg o q ll y s
lemma uBAw34_128 {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}(en:E ≠ 0)(dl:L.natDegree = 64)(dt:T.natDegree = 32)(dv:V.natDegree + E.natDegree = v)(dw:W.natDegree = w)(dn:N.natDegree <= 16)(vn:V ≠ 0)(wn:W ≠ 0)(vp : 2 * E.natDegree < v + 16)(vl:v < 2 * E.natDegree + 32)(wp : 2 * E.natDegree < w + 16)(wl:w < 2 * E.natDegree + 64)(nw:w ≠ 2 * E.natDegree + 32)(ne:w ≠ v)(lt:w < v + 32)(nl:v < w + 32)(nv:v ≠ 2 * E.natDegree)(nu:w ≠ 2 * E.natDegree)(x:a.natDegree = 0)(db:b.natDegree = 0)(y:d.natDegree = 0)(z:g.natDegree = 0)(dh:h.natDegree = 0)(pa:udn128 a)(pb:udn128 b)(pj:udn128 j)(pk:udn128 k)(pm:udn128 m)(pn:udn128 n)(pc:udn128 c)(pd:udn128 d)(pg:udn128 g)(ph:udn128 h)(pu:udn128 u)(pt:udn128 t)(ll:L ^ 2 = T + j * L + k)(tt:T ^ 2 = N + m * T + n * L + t)(rv:R = V + (a * L + b * T + c) * E)(s:R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)(x0 y0 l x1 e o x2 f p x3 i q:F[X])(r:x0 ^ 128 * E ^ 2 + y0 ^ 128 * R * E + l ^ 128 * R ^ 2 +
           x1 ^ 128 * L * E ^ 2 + e ^ 128 * L * R * E + o ^ 128 * L * R ^ 2 +
           x2 ^ 128 * L ^ 2 * E ^ 2 + f ^ 128 * L ^ 2 * R * E + p ^ 128 * L ^ 2 * R ^ 2 +
           x3 ^ 128 * L ^ 3 * E ^ 2 + i ^ 128 * L ^ 3 * R * E + q ^ 128 * L ^ 3 * R ^ 2 = 0) :
    x0 = 0 /\ y0 = 0 /\ l = 0 /\ x1 = 0 /\ e = 0 /\ o = 0 /\
    x2 = 0 /\ f = 0 /\ p = 0 /\ x3 = 0 /\ i = 0 /\ q = 0 :=
  uBAw34_G 16 7 (by decide) rfl en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu x db y z dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv s x0 y0 l x1 e o x2 f p x3 i q r
lemma uAz7_76_34_128 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e ≠ 0)(hi:p.natDegree < e.natDegree + 32)(ad:p.natDegree ≠ e.natDegree + 4)(ae:p.natDegree ≠ e.natDegree + 8)(ac:p.natDegree ≠ e.natDegree + 16)(f s c0 i y c1 l z c2 o b3 c3:F[X])(aa:let L:=linear η low5;let r:=e * linear η high5 + p
      f ^ 128 * e ^ 2 + s ^ 128 * r * e + c0 ^ 128 * r ^ 2 +
      i ^ 128 * L * e ^ 2 + y ^ 128 * L * r * e + c1 ^ 128 * L * r ^ 2 +
      l ^ 128 * L ^ 2 * e ^ 2 + z ^ 128 * L ^ 2 * r * e + c2 ^ 128 * L ^ 2 * r ^ 2 +
      o ^ 128 * L ^ 3 * e ^ 2 + b3 ^ 128 * L ^ 3 * r * e + c3 ^ 128 * L ^ 3 * r ^ 2 = 0) :
    f = 0 /\ s = 0 /\ c0 = 0 /\ i = 0 /\ y = 0 /\ c1 = 0 /\
    l = 0 /\ z = 0 /\ c2 = 0 /\ o = 0 /\ b3 = 0 /\ c3 = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq_128 η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,_⟩:=Hq;let L:=linear η low5;let R:=e * linear η high5 + p
  have dl:L.natDegree = 64:=udv η low5 6 unQ.1 unQ.2;let V:=e * V₀ + p;let W:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  let v:=max 16 (p.natDegree - e.natDegree);let w:=max 8 (2 * p.natDegree - 2 * e.natDegree)
  have dv:V.natDegree = e.natDegree + v:=by
    have j:=natDegree_mul en (ndne32 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree < e.natDegree + 16
    . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    . rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree = 2 * e.natDegree + w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (ndne32 dw0 (by decide))
    rw[natDegree_pow] at j;have d0:=natDegree_pow p 2;have low:=(natDegree_mul_le (p:=h * p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x : (e ^ 2 * W₀ + p ^ 2).natDegree = 2 * e.natDegree + w:=by
      unfold w
      by_cases a:p.natDegree < e.natDegree + 4
      . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      . rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W;unfold w at *
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have vn:=ndne32 dv (by unfold v;omega)
  have wn:=ndne32 dw (by unfold w;omega)
  have rv:R = V + (a * L + b * T + c) * e:=by unfold R V L;rw[rr];ring
  have ab:R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAw34_128 en dl dt (V:=V) (W:=W) (v:=2 * e.natDegree + v) (w:=2 * e.natDegree + w)
    (by omega) dw dn vn wn
    (by unfold v;omega) (by unfold v;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) (by unfold v w;omega) (by unfold v w;omega) (by unfold v w;omega)
    (by unfold v;omega) (by unfold w;omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv ab
    f s c0 i y c1 l z c2 o b3 c3 aa
lemma uAuI76_34_128 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e ≠ 0)(he : 0 < e.natDegree)(aa:p.natDegree = e.natDegree + 4)(f q c0 i s c1 l x c2 o y c3:F[X])(ab:let L:=linear η low5;let r:=e * linear η high5 + p
      f ^ 128 * e ^ 2 + q ^ 128 * r * e + c0 ^ 128 * r ^ 2 +
      i ^ 128 * L * e ^ 2 + s ^ 128 * L * r * e + c1 ^ 128 * L * r ^ 2 +
      l ^ 128 * L ^ 2 * e ^ 2 + x ^ 128 * L ^ 2 * r * e + c2 ^ 128 * L ^ 2 * r ^ 2 +
      o ^ 128 * L ^ 3 * e ^ 2 + y ^ 128 * L ^ 3 * r * e + c3 ^ 128 * L ^ 3 * r ^ 2 = 0) :
    f = 0 /\ q = 0 /\ c0 = 0 /\ i = 0 /\ s = 0 /\ c1 = 0 /\
    l = 0 /\ x = 0 /\ c2 = 0 /\ o = 0 /\ y = 0 /\ c3 = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq_128 η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=Hq;let L:=linear η low5;let R:=e * linear η high5 + p
  have dl:L.natDegree = 64:=udv η low5 6 unQ.1 unQ.2;let V:=e * V₀ + p;let W:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  have nz:V₀ ≠ 0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have dv:V.natDegree = e.natDegree + 16:=by
    have k:=natDegree_mul en nz;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have ae : 2 * e.natDegree < W.natDegree:=by
    unfold W;rw[w₀,h₀];exact uBko_128 η he aa.le
  have ad:W.natDegree <= 2 * e.natDegree + 8:=by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (by rw[natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have vn:=ndne32 dv (by omega)
  have wn:=ndne32 (rfl:W.natDegree = W.natDegree) (by omega)
  have rv:R = V + (a * L + b * T + c) * e:=by unfold R V L;rw[rr];ring
  have ac:R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2:=by
    unfold R W V L;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  exact uBAw34_128 en dl dt (V:=V) (W:=W) (v:=2 * e.natDegree + 16) (w:=W.natDegree)
    (by omega) rfl dn vn wn
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv ac
    f q c0 i s c1 l x c2 o y c3 ab
lemma uDPm76_34_128 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(i:e ≠ 0)(ab:IsCoprime p e)(w : 0 < e.natDegree)(ad:p.natDegree = e.natDegree + 8) :
    (∀ a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3:F[X],
      let L:=linear η low5;let r:=e * linear η high5 + p
      a0 ^ 128 * e ^ 2 + b0 ^ 128 * r * e + c0 ^ 128 * r ^ 2 +
      a1 ^ 128 * L * e ^ 2 + b1 ^ 128 * L * r * e + c1 ^ 128 * L * r ^ 2 +
      a2 ^ 128 * L ^ 2 * e ^ 2 + b2 ^ 128 * L ^ 2 * r * e + c2 ^ 128 * L ^ 2 * r ^ 2 +
      a3 ^ 128 * L ^ 3 * e ^ 2 + b3 ^ 128 * L ^ 3 * r * e + c3 ^ 128 * L ^ 3 * r ^ 2 = 0 ->
      a0 = 0 /\ b0 = 0 /\ c0 = 0 /\ a1 = 0 /\ b1 = 0 /\ c1 = 0 /\
      a2 = 0 /\ b2 = 0 /\ c2 = 0 /\ a3 = 0 /\ b3 = 0 /\ c3 = 0) \/
    (∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃:F[X],
      let L:=linear η low5;let r:=e * linear η high5 + p
      a₀ ^ 128 * e ^ 3 + a₁ ^ 128 * r * e ^ 2 + a₂ ^ 128 * r ^ 2 * e + a₃ ^ 128 * r ^ 3 +
        b₀ ^ 128 * L * e ^ 3 + b₁ ^ 128 * L * r * e ^ 2 + b₂ ^ 128 * L * r ^ 2 * e + b₃ ^ 128 * L * r ^ 3 = 0 ->
      a₀ = 0 /\ a₁ = 0 /\ a₂ = 0 /\ a₃ = 0 /\ b₀ = 0 /\ b₁ = 0 /\ b₂ = 0 /\ b₃ = 0):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq_128 η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq;let L:=linear η low5;let R:=e * linear η high5 + p
  have v:L.natDegree = 64:=udv η low5 6 unQ.1 unQ.2;have dj:j.natDegree = 0:=by rw[ej];exact natDegree_C _
  let V:=e * V₀ + p
  have dv:V.natDegree = e.natDegree + 16:=by
    have z:=natDegree_mul i (ndne32 dv0 (by decide))
    unfold V;rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have vn:=ndne32 dv (by omega)
  let f:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  have aj:f.natDegree <= 2 * e.natDegree + 16:=by
    have a1 : (e ^ 2 * W₀).natDegree <= 2 * e.natDegree + 16:=natDegree_mul_le.trans (by rw[natDegree_pow];omega)
    have a2 : (p ^ 2).natDegree <= 2 * e.natDegree + 16:=by rw[natDegree_pow];omega
    have a3 : (h * p * e).natDegree <= 2 * e.natDegree + 16 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold f;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le a1 a2)) a3)
  have ai : (V * e).natDegree = 2 * e.natDegree + 16:=by rw[natDegree_mul vn i,dv];omega
  have ah : (e ^ 2).natDegree = 2 * e.natDegree:=natDegree_pow e 2;obtain ⟨B,J,dB,dJ,wle,wnv,wne⟩:=uAt5_32 f (V * e) (e ^ 2) (by omega) (by omega) (by omega)
  let W:=f - B * (V * e) - J * e ^ 2;have ae:W.natDegree <= f.natDegree:=wle;have ag:W.natDegree ≠ (V * e).natDegree:=wnv;have af:W.natDegree ≠ (e ^ 2).natDegree:=wne;have x:V = e * linear η coV32 + p:=by unfold V;rw[eV]
  have y:W = e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e - B * (V * e) - J * e ^ 2:=by
    unfold W f;rw[eW,eh]
  have low:=low8_128 η w ab dB dJ V W x y;have wn:W ≠ 0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have rv:R = V + (a * L + b * T + c) * e:=by unfold V L R;rw[rr];ring
  have s:R ^ 2 = W + (h + B) * (V * e) + (d * L + g * T + (u + J)) * e ^ 2:=by
    unfold W f V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  have o:udn128 (h + B):=ph.add (u6g_128 dB);have q:udn128 (u + J):=pu.add (u6g_128 dJ);have l : (h + B).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases big : 2 * e.natDegree < W.natDegree + 16
  . left
    exact uBAw34_128 i v dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      da db dd dg l pa pb pj pk pm pn pc pd pg o q pt ll tt rv s
  . right
    have D:b * (h + B) - g ≠ 0:=by
      intro z;have eq:=sub_eq_zero.mp z;rw[eb,eg] at eq;have aa:=uBkm_128 η w ad.le eq
      have ac:e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e -
          ((h + B) - C (η coh32)) * (e * linear η coV32 + p) * e = W + J * e ^ 2:=by
        rw[<- eh,y,x,<- eh];ring
      rw[ac] at aa
      have t0 : (W + J * e ^ 2).natDegree <= 2 * e.natDegree :=
        (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      omega
    exact uAz6_128 i v dt dv (W:=W) (by omega) (by decide) (by decide)
      bn D da db dd dg l dj pa pb pj pk pc pd pg o q ll rv s
end
