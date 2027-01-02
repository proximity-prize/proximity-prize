import ProximityPrize.SubmissionBinaryLower.MassSeedG69
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.DE.hCQ
open Polynomial Fq uoI
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation (priority:=high) "X" => Polynomial.X
local notation "Hi" => linear η FY
local notation "Lo" => linear η Ih
private def P:List BF64:=[iU 13236086554595669924,iU 16074664927088864708,
 iU 3101288186067323443,iU 7712670178082088654,iU 17559111414312254341]
private lemma wf:acv η 3 P Hi=1:=by
 rw[ui0,show dot 3 P FY=1 by decide+kernel,map_one]
private lemma wh(k:ℕ)(a:k<=3):acv η 3 P (Lo^(2^k))=0:=by
 rw[ujc,ui0]
 have z:dot 3 P (shift k Ih)=0:=by interval_cases k<;>decide+kernel
 rw[z,map_zero]
private lemma wb{a b c:ℕ}{q:F[X]}(n:GQ S a b c q)
 (g:S.e.natDegree=0)(j:S.e≠0):GQ S 0 0 c q:=by
 let u:=S.e.coeff 0
 have d:S.e=C u:=eq_C_of_natDegree_eq_zero g
 have o:u≠0:=by intro z;apply j;rw[d,z,C_0]
 obtain⟨W,dw,h⟩:=n
 refine⟨C (C ((u^a)⁻¹*u^b))*W,(natDegree_C_mul_le ..).trans dw,?_⟩
 intro R _ _ σ x y nil k l m
 have f:=h R σ x y nil k l m
 rw[d,eval₂_C] at f
 rw[pow_zero,one_mul,one_mul,map_mul,bY4,map_mul,map_pow,mul_assoc,<-f]
 rw[<-mul_assoc,<-map_pow σ u a,<-map_mul,inv_mul_cancel₀ (pow_ne_zero _ o),map_one,one_mul]
private def O(q:F[X]):Prop:=
 ∀ i,128< i -> ¬256∣i->q.coeff i=0
private lemma O.addScaled{x y:F[X]}(a:O x)(b:O y)(z:F):
 O (x+C z*y):=by
 intro i c d
 rw[coeff_add,coeff_C_mul,a i c d,b i c d,mul_zero,add_zero]
private lemma O.cRN{q:F[X]}(c:O q)(a:128<q.natDegree):
 256∣q.natDegree:=by
 by_contra b
 have d:q≠0:=by intro z;rw[z,natDegree_zero] at a;omega
 exact leadingCoeff_ne_zero.mpr d (c _ a b)
private lemma wa(xs:List BF64):O (linear η xs):=by
 intro i a d
 by_contra c
 obtain⟨j,rfl⟩:=usv η xs i c
 have b:8<=j:=by
  by_contra! e
  interval_cases j<;>norm_num at a
 exact d (pow_dvd_pow 2 b)
private lemma wj(f:Frame S 256 8192 Hi Lo p)(c:S.e.natDegree=0)
 (dy:S.U.natDegree=1024):
 GQ S 0 0 4 S.J/\O S.J/\acv η 3 P S.J≠0 /\
 GQ S 0 0 0 S.U /\
 (∀ k:ℕ,k<=3->O (S.U^(2^k))/\acv η 3 P (S.U^(2^k))=0):=by
 have h:=f.top
 have q:p.natDegree<=4:=by omega
 have n:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
 obtain⟨pj,_,pu,_⟩:=f.pack n
 refine⟨wb pj c f.en,?_,?_,wb pu c f.en,?_⟩
 · intro i d l
   rw[f.ej,eq_C_of_natDegree_eq_zero c,mul_comm,coeff_add,coeff_C_mul,
     wa η FY i d l,coeff_eq_zero_of_natDegree_lt (show p.natDegree< i by omega),mul_zero,zero_add]
 · have a:acv η 3 P p=0:=by
    rw[<-aJP η 3 P]
    apply aLq
    intro j m d
    have b:8<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) m
    rw[coeff_zero,coeff_eq_zero_of_natDegree_lt oT]
   rw[f.ej,eq_C_of_natDegree_eq_zero c,mul_comm,awk,auM,wf,a,mul_one,add_zero]
   intro z
   exact f.en (by rw[eq_C_of_natDegree_eq_zero c,z,C_0])
 · intro k o
   let u:=S.e.coeff 0
   have g:S.U^(2^k)=C ((u^256)^(2^k))*Lo^(2^k)+(p^(2^k))^(2^8):=by
    rw[f.eu,f.len,show S.e=C u from eq_C_of_natDegree_eq_zero c,<-map_pow (C:F →+* F[X]) u 256,mul_comm Lo,
     add_pow_char_pow _ _ 2,mul_pow,<-map_pow (C:F →+* F[X]) (u^256),<-pow_mul p 256,<-pow_mul p (2^k),Nat.mul_comm 256]
    try rfl
   rw[g]
   constructor
   ·intro i d l
    rw[coeff_add,coeff_C_mul,a5k _ 8 i l,ujc,wa η _ i d l,mul_zero,add_zero]
   ·rw[awk,auM,wh η k o,mul_zero,zero_add,<-aJP η 3 P]
    apply aLq
    intro j m d
    have h:j<8:=d
    rw[coeff_zero,a5k _ 8 _ (by interval_cases j<;>decide)]
private lemma wk{q:F[X]}(r:acv η 3 P q≠0):8<=q.natDegree:=by
 by_contra! h
 apply r
 rw[<-aJP η 3 P]
 apply aLq
 intro j a c
 have b:8<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) a
 rw[coeff_zero,coeff_eq_zero_of_natDegree_lt oT]
private lemma V(x y:F[X])(d:ℕ)(a:x.natDegree=d)(b:y.natDegree=d)(g:0<d):
 ∃ z:F,z≠0/\(x+C z*y).natDegree<d:=by
 have j:x≠0:=by intro n;rw[n,natDegree_zero] at a;omega
 have e:y≠0:=by intro n;rw[n,natDegree_zero] at b;omega
 refine⟨-x.leadingCoeff/y.leadingCoeff,div_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr j))
   (leadingCoeff_ne_zero.mpr e),?_⟩
 let z:= -x.leadingCoeff/y.leadingCoeff
 have le:(x+C z*y).natDegree<=d:=
  (natDegree_add_le ..).trans (max_le a.le ((natDegree_C_mul_le ..).trans b.le))
 change (x+C z*y).natDegree<d
 by_contra! h
 have c:=le_antisymm le h
 have f:x+C z*y≠0:=by intro u;rw[u,natDegree_zero] at c;omega
 apply leadingCoeff_ne_zero.mpr f
 rw[leadingCoeff,c,coeff_add,coeff_C_mul,show x.coeff d=x.leadingCoeff by rw[<-a];rfl,
   show y.coeff d=y.leadingCoeff by rw[<-b];rfl]
 exact(congrArg (x.leadingCoeff+·) (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr e))).trans (add_neg_cancel _)
private lemma wm(f:Frame S 256 8192 Hi Lo p)(r:S.e.natDegree=0)(dy:S.U.natDegree=1024)
 (x:F[X])(n:O x)(q:x.natDegree=3072):
 ∃ z:F,2176<=(x+C z*S.U^3).natDegree/\(x+C z*S.U^3).natDegree<=2816:=by
 obtain⟨z,nz,dz⟩:=V x (S.U^3) 3072 q (by rw[natDegree_pow,dy]) oQ
 let y:=Lo*S.e^256
 have k:y.natDegree=128:=by
  have l:(Lo).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have s:Lo≠0:=by intro h;rw[h,natDegree_zero] at l;omega
  unfold y
  rw[natDegree_mul s (pow_ne_zero _ f.en),natDegree_pow,r,l]
 have m:y≠0:=by intro h;rw[h,natDegree_zero] at k;omega
 have d:(S.U^2*y).natDegree=2176:=by
  rw[natDegree_mul (pow_ne_zero _ f.un) m,natDegree_pow,dy,k]
 have v:(y^2*p^256).natDegree<=1280:=by
  apply natDegree_mul_le.trans
  have:=f.top
  rw[natDegree_pow,natDegree_pow,k]
  omega
 have u:S.U=y+p^256:=by rw[f.eu,f.len]
 have j:S.U^3=S.U^2*y+y^2*p^256+(p^3)^(2^8):=by
  rw[show S.U^3=S.U^2*S.U from pow_succ ..]
  nth_rw 2 [u]
  rw[mul_add,add_assoc]
  congr 1
  rw[u,add_pow_char _ _ 2,add_mul]
  rw[<-pow_mul p 256 2,<-pow_add,<-pow_mul p 3]
  try rfl
 have a (i:ℕ)(hi:2176<=i)(ni:¬256∣i):
   (x+C z*S.U^3).coeff i=z*(S.U^2*y).coeff i:=by
  rw[coeff_add,coeff_C_mul,j,coeff_add,coeff_add,n i oT ni,
   coeff_eq_zero_of_natDegree_lt (show (y^2*p^256).natDegree< i by omega),
   a5k _ 8 _ ni,add_zero,add_zero,zero_add]
 refine⟨z,?_,?_⟩
 · by_contra! b
   have g:=a 2176 le_rfl oQ
   rw[coeff_eq_zero_of_natDegree_lt b,<-d] at g
   exact mul_ne_zero nz (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 f.un) m)) g.symm
 · by_contra! c
   have g:=a (x+C z*S.U^3).natDegree oT oT
   rw[coeff_eq_zero_of_natDegree_lt (show (S.U^2*y).natDegree<(x+C z*S.U^3).natDegree by omega),
     mul_zero] at g
   have t:x+C z*S.U^3≠0:=by intro o;rw[o,natDegree_zero] at c;omega
   exact leadingCoeff_ne_zero.mpr t g
private def wl(d:ℕ):Prop:= ∀ i:ℕ,d+32<=1024*i\/1024*i+32<=d
private lemma T(u:abG S 0 0 0 0 1024)(e:S.ℓ=256)
 {x:F[X]}(o:GQ S 0 0 4 x)(h:8<=x.natDegree)
 (l:x.natDegree<=8192)(f:x.natDegree<128\/wl x.natDegree):
 Pb S 768:=by
 have m:x≠0:=by intro n;rw[n,natDegree_zero] at h;omega
 have a:abG S 0 0 4 0 x.natDegree:=
  ⟨(flat S).1.raise oQ,x,m,by rw[zero_add],o⟩
 rcases f with g|d
 · apply FU u a (flat S) 1 1 0 7 2 _ oQ (by rw[e];decide)
   · rintro⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
     dsimp only at eq
     have c:j.val=0\/j.val=1:=by omega
     have b:j'.val=0\/j'.val=1:=by omega
     rcases c with c|c<;>rcases b with b|b<;>
      simp only[c,b] at eq<;>ext<;>dsimp only<;>omega
   ·omega
   ·decide
 apply FU u a (flat S) 142 1 0 31 254 _ oQ (by rw[e];decide)
 · rintro⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
   dsimp only at eq
   have c:j.val=0\/j.val=1:=by omega
   have b:j'.val=0\/j'.val=1:=by omega
   have s:=d (i.val-i'.val)
   have p:=d (i'.val-i.val)
   rcases c with c|c<;>rcases b with b|b<;>
    simp only[c,b] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private lemma wi(xs:List BF64)(i:ℕ)(EV:1024< i)(a:¬2048∣i):
 (linear η xs).coeff i=0:=by
 by_contra c
 obtain⟨j,rfl⟩:=usv η xs i c
 have b:11<=j:=by
  by_contra! d
  interval_cases j<;>norm_num at EV
 exact a (pow_dvd_pow 2 b)
private lemma wg(f:Frame S 256 8192 Hi Lo p)(c:S.e.natDegree=0)
 (dy:S.U.natDegree=1024)(z:F)(x:F[X])(g:x=S.J+C z*S.U^8)(EV:1024<x.natDegree):
 2048∣x.natDegree:=by
 by_contra a
 have j:x≠0:=by intro w;rw[w,natDegree_zero] at EV;omega
 apply leadingCoeff_ne_zero.mpr j
 let i:=x.natDegree
 have d:p.natDegree< i:=by have:=f.top;omega
 have k:(Lo*S.e^256).natDegree<=128:=by
  apply natDegree_mul_le.trans
  have h:(Lo).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  rw[h,natDegree_pow,c]
 have b:((Lo*S.e^256)^8).natDegree< i:=by rw[natDegree_pow];omega
 change x.coeff i=0
 rw[g,coeff_add,coeff_C_mul,f.eu,f.len,show (8:ℕ)=2^3 from rfl,add_pow_char_pow _ _ 2,
   coeff_add,show (2^3:ℕ)=8 by decide,coeff_eq_zero_of_natDegree_lt b,<-pow_mul,show (256*8:ℕ)=2^11 by decide,a5k _ 11 _ a,
   f.ej,eq_C_of_natDegree_eq_zero c,mul_comm Hi,coeff_add,coeff_C_mul,
   wi η FY i EV a,coeff_eq_zero_of_natDegree_lt d]
 ring
private def Q:List BF64:=[iU 5149165486786560771,iU 9750926821521175300]
private lemma we(u z w:F)(k:u≠0)(n:z≠0):
 ∃ l:F,64<=(C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256).natDegree /\
   (C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256).natDegree<256:=by
 let y:=C u*Lo
 have m:y.natDegree=128:=by
  rw[show y=C u*Lo from rfl,natDegree_C_mul k]
  exact Kt η Ih 7 ujt.1 ujt.2
 have d:(C z*y^2+C w*y).natDegree=256:=by
  have l:(C z*y^2).natDegree=256:=by rw[natDegree_C_mul n,natDegree_pow,m]
  have r:(C w*y).natDegree<=128:=(natDegree_C_mul_le ..).trans m.le
  rw[natDegree_add_eq_left_of_natDegree_lt oT,l]
 obtain⟨l,_,e⟩:=V _ (X^256) 256 d (natDegree_X_pow _) oQ
 refine⟨l,?_,e⟩
 have a:acv η 6 Q Lo=0:=by
  rw[ui0,show dot 6 Q Ih=0 by decide+kernel,map_zero]
 have b:acv η 6 Q (Lo^2)=1:=by
  rw[show Lo^2=Lo^(2^1) from rfl,ujc,ui0,
    show dot 6 Q (shift 1 Ih)=1 by decide+kernel,map_one]
 have c:acv η 6 Q (X^256)=0:=by
  rw[<-aJP η 6 Q]
  apply aLq
  intro j f o
  have p:j<8:=o
  interval_cases j<;>norm_num[coeff_X_pow]
 by_contra! g
 have h:acv η 6 Q (C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256)=0:=by
  rw[<-aJP η 6 Q]
  apply aLq
  intro j f _
  have q:64<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) f
  rw[coeff_zero,coeff_eq_zero_of_natDegree_lt oT]
 rw[awk,awk,auM,auM,auM,mul_pow,<-map_pow,auM,
    auM,a,b,c,mul_zero,mul_zero,mul_zero,mul_one,add_zero,add_zero] at h
 exact mul_ne_zero n (pow_ne_zero 2 k) h
private lemma wc(f:Frame S 256 8192 Hi Lo p)(q:S.e.natDegree=0)
 (dy:S.U.natDegree=1024)(x:F[X])(D:O x)(z w:F)(I:z≠0):
 let r:=x+C z*S.U^6+C w*S.U^5
 4160<=r.natDegree/\(r.natDegree<=4351\/256∣r.natDegree):=by
 let u:=(S.e.coeff 0)^256
 have A:u≠0:=by
  apply pow_ne_zero
  intro n;apply f.en;rw[eq_C_of_natDegree_eq_zero q,n,C_0]
 let y:=C u*Lo
 have d:p.natDegree=4:=by have:=f.top;omega
 have t:p≠0:=by intro n;rw[n,natDegree_zero] at d;omega
 have B:y.natDegree=128:=by
  rw[show y=C u*Lo from rfl,natDegree_C_mul A]
  exact Kt η Ih 7 ujt.1 ujt.2
 have m:S.U=y+p^256:=by
  rw[f.eu,f.len,eq_C_of_natDegree_eq_zero q,<-map_pow,mul_comm Lo]
 have v:S.U^4=y^4+p^1024:=by
  rw[m,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2,<-pow_mul,show (256*2^2:ℕ)=1024 by decide]
 have K:S.U^2=y^2+p^512:=by
  rw[m,add_pow_char _ _ 2,<-pow_mul]
 obtain⟨l,lo,hi⟩:=we η u z w A I
 let g:=C z*y^2+C w*y+C l*X^256
 change 64<=g.natDegree at lo
 change g.natDegree<256 at hi
 have s:g≠0:=by intro n;rw[n,natDegree_zero] at lo;omega
 let a:=p^1024*g
 have L:a.natDegree=4096+g.natDegree:=by
  unfold a;rw[natDegree_mul (pow_ne_zero _ t) s,natDegree_pow,d]
 have N:(y^4*S.U^2).natDegree<=2560:=by
  apply natDegree_mul_le.trans
  rw[natDegree_pow,natDegree_pow,B,dy]
 have M:(y^4*S.U).natDegree<=1536:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow,B,dy]
 let r:=x+C z*S.U^6+C w*S.U^5
 have H:S.U^6=y^4*S.U^2+p^1024*y^2+(p^6)^(2^8):=by
  calc
   _=S.U^4*S.U^2:=by ring
   _=y^4*S.U^2+p^1024*S.U^2:=by rw[v,add_mul]
   _=_:=by rw[K];ring
 have G:S.U^5=y^4*S.U+p^1024*y+(p^5)^(2^8):=by
  calc
   _=S.U^4*S.U:=by ring
   _=y^4*S.U+p^1024*S.U:=by rw[v,add_mul]
   _=_:=by rw[m];ring
 have E:r=x+C z*(y^4*S.U^2)+C w*(y^4*S.U)+a+
    C z*(p^6)^(2^8)+C w*(p^5)^(2^8)-C l*(p^4*X)^(2^8):=by
  unfold r a g
  rw[H,G,mul_pow (p^4) X]
  ring
 have h (i:ℕ)(EV:4160<=i)(c:¬256∣i):r.coeff i=a.coeff i:=by
  rw[E]
  simp only[coeff_sub,coeff_add,coeff_C_mul,D i oT c,
    coeff_eq_zero_of_natDegree_lt (show (y^4*S.U^2).natDegree< i by omega),
    coeff_eq_zero_of_natDegree_lt (show (y^4*S.U).natDegree< i by omega),
    a5k (p^6) 8 i c,a5k (p^5) 8 i c,a5k (p^4*X) 8 i c,
    mul_zero,add_zero,zero_add,sub_zero]
 have o:a≠0:=mul_ne_zero (pow_ne_zero _ t) s
 have j:a.natDegree<=r.natDegree:=by
  by_contra! n
  have e:=h a.natDegree oT oT
  rw[coeff_eq_zero_of_natDegree_lt n] at e
  exact leadingCoeff_ne_zero.mpr o e.symm
 refine⟨le_trans (by omega:4160<=a.natDegree) j,?_⟩
 by_cases b:r.natDegree<=4351
 ·exact Or.inl b
 right
 by_contra c
 have k:=h r.natDegree oT c
 rw[coeff_eq_zero_of_natDegree_lt (show a.natDegree<r.natDegree by omega)] at k
 have J:r≠0:=by intro n;rw[n,natDegree_zero] at b;omega
 exact leadingCoeff_ne_zero.mpr J k
private lemma wd(f:Frame S 256 8192 Hi Lo p)(d:S.e.natDegree=0)
 (dy:S.U.natDegree=1024)(u:abG S 0 0 0 0 1024)(j:GQ S 0 0 0 S.U)
 (x:F[X])(c:O x)(l:GQ S 0 0 4 x)(k:x.natDegree=6144):
 Pb S 768:=by
 obtain⟨z,nz,dd⟩:=V x (S.U^6) 6144 k (by rw[natDegree_pow,dy]) oQ
 let g:=x+C z*S.U^6
 have v:GQ S 0 0 0 (S.U^6):=j.pow 6
 have h:GQ S 0 0 4 g:=l.add ((v.scale z).raise oQ)
 change g.natDegree<6144 at dd
 by_cases b:g.natDegree=5120
 · obtain⟨w,_,dw⟩:=V g (S.U^5) 5120 b (by rw[natDegree_pow,dy]) oQ
   have r:GQ S 0 0 0 (S.U^5):=j.pow 5
   obtain⟨lb,st⟩:=wc η f d dy x c z w nz
   change 4160<=(g+C w*S.U^5).natDegree at lb
   change (g+C w*S.U^5).natDegree<=4351\/256∣(g+C w*S.U^5).natDegree at st
   apply T u f.len (h.add ((r.scale w).raise oQ)) oT oT
   right;intro i;omega
 have a:=wc η f d dy x c z 0 nz
 simp only[map_zero,zero_mul,add_zero] at a
 change 4160<=g.natDegree/\(g.natDegree<=4351\/256∣g.natDegree) at a
 apply T u f.len h oT oT
 right;intro i;omega
lemma MS(f:Frame S 256 8192 Hi Lo p)(j:S.e.natDegree=0)(dy:S.U.natDegree=1024):
 Pb S 768:=by
 obtain⟨pj,cj,rj,pu,cu⟩:=wj η f j dy
 have u:abG S 0 0 0 0 1024:=⟨(flat S).1,S.U,f.un,dy,pu⟩
 have n (x:F[X])(px:GQ S 0 0 4 x)(cx:O x)(rx:acv η 3 P x≠0)
   (k:ℕ)(hk:k<=3)(dx:x.natDegree=2^k*1024):
   ∃ z:F, ∃ y:F[X],y=x+C z*S.U^(2^k)/\GQ S 0 0 4 y/\O y /\
     acv η 3 P y≠0/\y.natDegree<2^k*1024:=by
  obtain⟨z,_,dz⟩:=V x (S.U^(2^k)) _ dx (by rw[natDegree_pow,dy]) (by positivity)
  obtain⟨c,r⟩:=cu k hk
  have A:GQ S 0 0 0 (S.U^(2^k)):=by simpa using pu.pow (2^k)
  refine⟨z,_,rfl,px.add ((A.scale z).raise oQ),cx.addScaled c z,?_,dz⟩
  rw[awk,auM,r,mul_zero,add_zero];exact rx
 obtain⟨a,x,eq,px,cx,rx,dx⟩:=n S.J pj cj rj 3 oQ (by rw[f.jd,j];decide)
 have D:x.natDegree<=1024\/2048∣x.natDegree:=by
  by_cases t:1024<x.natDegree
  ·exact Or.inr (wg η f j dy a x eq t)
  exact Or.inl oT
 by_cases s:x.natDegree=6144
 ·exact wd η f j dy u pu x cx px s
 obtain⟨y,py,cy,ry,iy⟩:∃ y:F[X],GQ S 0 0 4 y/\O y /\
   acv η 3 P y≠0/\y.natDegree<4096:=by
  by_cases d:x.natDegree=4096
  ·obtain⟨_,y,_,py,cy,ry,dy'⟩:=n x px cx rx 2 oQ d
   exact⟨y,py,cy,ry,dy'⟩
  exact⟨x,px,cx,rx,by norm_num at dx;omega⟩
 have g (q:F[X])(c:O q):q.natDegree<=128\/256∣q.natDegree:=by
  by_cases b:128<q.natDegree
  ·exact Or.inr (c.cRN b)
  exact Or.inl oT
 have G:=g y cy
 by_cases o:y.natDegree=3072
 · obtain⟨z,l,r⟩:=wm η f j dy y cy o
   have v:GQ S 0 0 0 (S.U^3):=pu.pow 3
   apply T u f.len (py.add ((v.scale z).raise oQ)) oT oT
   right;intro i;omega
 by_cases w:y.natDegree>2048
 ·apply T u f.len py oT oT
  right;intro i;omega
 obtain⟨z,pz,cz,rz,iz⟩:∃ z:F[X],GQ S 0 0 4 z/\O z /\
   acv η 3 P z≠0/\z.natDegree<2048:=by
  by_cases d:y.natDegree=2048
  ·obtain⟨_,z,_,pz,cz,rz,dz⟩:=n y py cy ry 1 oQ d
   exact⟨z,pz,cz,rz,dz⟩
  exact⟨y,py,cy,ry,by omega⟩
 have h (v:F[X])(pv:GQ S 0 0 4 v)(cv:O v)(rv:acv η 3 P v≠0)
    (iv:v.natDegree<2048)(ne:v.natDegree≠1024):Pb S 768:=by
  have E:=g v cv
  apply T u f.len pv (wk η rv) oT
  by_cases B:v.natDegree<128
  ·exact Or.inl B
  right;intro i;omega
 by_cases m:z.natDegree=1024
 ·obtain⟨_,v,_,pv,cv,rv,dv⟩:=n z pz cz rz 0 oQ m
  exact h v pv cv rv (by norm_num at dv;omega) (by norm_num at dv;omega)
 exact h z pz cz rz iz m
