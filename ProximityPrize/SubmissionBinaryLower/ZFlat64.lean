import ProximityPrize.SubmissionBinaryLower.MassSeedG69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uAYn
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]}(η:BF64 →+* F)
local notation (priority := high) "X" => Polynomial.X
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
private def vec:List BF64:=[elt 0xb7b00697f6ffb7a4,elt 0xdf14ae957e8fedc4,
 elt 0x2b09fd2c84a88a33,elt 0x6b08e8a9da54e6ce,elt 0xf3ae7ecc9596bb85]
private lemma readHigh:readVec η 3 vec Hi=1:=by rw[ui0,show dot 3 vec high6=1 by decide +kernel,map_one]
private lemma readLow (k:ℕ)(a:k<=3):readVec η 3 vec (Lo^(2^k))=0:=by
 rw[ujc,ui0];have z:dot 3 vec (shift k low6)=0:=by interval_cases k<;>decide +kernel
 rw[z,map_zero]
private lemma normalise {a b c:ℕ} {q:F[X]}(i:Packed S a b c q)(f:S.e.natDegree=0)(g:S.e≠0) : Packed S 0 0 c q:=by
 let u:=S.e.coeff 0;have d:S.e=C u:=eq_C_of_natDegree_eq_zero f;have un:u≠0:=by intro z;apply g;rw[d,z,C_0]
 obtain ⟨W,dw,h⟩:=i;refine ⟨C (C ((u^a)⁻¹*u^b))*W,(natDegree_C_mul_le ..).trans dw,?_⟩;intro R _ _ σ x y nil hJ hU he;have eq:=h R σ x y nil hJ hU he;rw[d,eval₂_C] at eq;rw[pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow,mul_assoc,<-eq];rw[<-mul_assoc,<-map_pow σ u a,<-map_mul,inv_mul_cancel₀ (pow_ne_zero _ un),map_one,one_mul]
private def Clean (q:F[X]) : Prop :=
 ∀ i,128< i -> ¬256∣i -> q.coeff i=0
private lemma Clean.addScaled {x y:F[X]}(a:Clean x)(b:Clean y)(z:F):
 Clean (x+C z*y):=by
 intro i hi ni;rw[coeff_add,coeff_C_mul,a i hi ni,b i hi ni,mul_zero,add_zero]
private lemma Clean.multiple {q:F[X]}(c:Clean q)(a:128<q.natDegree):
 256∣q.natDegree:=by
 by_contra ne
 have b:q≠0:=by intro z;rw[z,natDegree_zero] at a;omega
 exact leadingCoeff_ne_zero.mpr b (c _ a ne)
private lemma cleanLinear (xs:List BF64):Clean (linear η xs):=by
 intro i hi ni
 by_contra ne
 obtain ⟨j,rfl⟩:=usv η xs i ne
 have a:8<=j:=by
  by_contra! lo
  interval_cases j <;> norm_num at hi
 exact ni (pow_dvd_pow 2 a)
private lemma basis (f:Frame S 256 8192 Hi Lo p)(a:S.e.natDegree=0)(dy:S.U.natDegree=1024) :
 Packed S 0 0 4 S.J /\ Clean S.J /\ readVec η 3 vec S.J≠0 /\
 Packed S 0 0 0 S.U /\
 (∀ k:ℕ,k<=3 -> Clean (S.U^(2^k)) /\ readVec η 3 vec (S.U^(2^k))=0):=by
 have h:=f.top;have l:p.natDegree<=4:=by omega
 have g:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
 obtain ⟨pj,_,pu,_⟩:=f.pack g;refine ⟨normalise pj a f.en,?_,?_,normalise pu a f.en,?_⟩
 . intro i hi ni
   rw[f.ej,eq_C_of_natDegree_eq_zero a,mul_comm,coeff_add,coeff_C_mul,
     cleanLinear η high6 i hi ni,coeff_eq_zero_of_natDegree_lt (show p.natDegree< i by omega),mul_zero,zero_add]
 . have c:readVec η 3 vec p=0:=by
    rw[<-read_zero η 3 vec];apply read_agree;intro j lo hi;have b:8<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
    rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
   rw[f.ej,eq_C_of_natDegree_eq_zero a,mul_comm,read_add,read_scale,readHigh,c,mul_one,add_zero];intro z;exact f.en (by rw[eq_C_of_natDegree_eq_zero a,z,C_0])
 . intro k hk
   let u:=S.e.coeff 0
   have d:S.U^(2^k)=C ((u^256)^(2^k))*Lo^(2^k)+(p^(2^k))^(2^8):=by
    rw[f.eu,f.len,show S.e=C u from eq_C_of_natDegree_eq_zero a,<-map_pow (C:F →+* F[X]) u 256,mul_comm Lo,
     add_pow_char_pow _ _ 2,mul_pow,<-map_pow (C:F →+* F[X]) (u^256),<-pow_mul p 256,<-pow_mul p (2^k),Nat.mul_comm 256]
    try rfl
   rw[d];constructor
   .intro i hi ni
    rw[coeff_add,coeff_C_mul,pure_coeff _ 8 i ni,ujc,cleanLinear η _ i hi ni,mul_zero,add_zero]
   .rw[read_add,read_scale,readLow η k hk,mul_zero,zero_add,<-read_zero η 3 vec]
    apply read_agree;intro j lo hi;have h:j<8:=hi;rw[coeff_zero,pure_coeff _ 8 _ (by interval_cases j<;>decide)]
private lemma lower {q:F[X]}(r:readVec η 3 vec q≠0):8<=q.natDegree:=by
 by_contra! h
 apply r;rw[<-read_zero η 3 vec];apply read_agree;intro j lo hi;have b:8<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
 rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
private lemma cutTop (x y:F[X])(d:ℕ)(a:x.natDegree=d)(b:y.natDegree=d)(g:0<d):
 ∃ z:F,z≠0 /\ (x+C z*y).natDegree<d:=by
 have f:x≠0:=by intro n;rw[n,natDegree_zero] at a;omega
 have yn:y≠0:=by intro n;rw[n,natDegree_zero] at b;omega
 refine ⟨-x.leadingCoeff/y.leadingCoeff,div_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr f))
   (leadingCoeff_ne_zero.mpr yn),?_⟩
 let z:=-x.leadingCoeff/y.leadingCoeff
 have le:(x+C z*y).natDegree<=d:=
  (natDegree_add_le ..).trans (max_le a.le ((natDegree_C_mul_le ..).trans b.le))
 change (x+C z*y).natDegree<d
 by_contra! h
 have c:=le_antisymm le h
 have e:x+C z*y≠0:=by intro u;rw[u,natDegree_zero] at c;omega
 apply leadingCoeff_ne_zero.mpr e
 rw[leadingCoeff,c,coeff_add,coeff_C_mul,show x.coeff d=x.leadingCoeff by rw[<-a];rfl,
   show y.coeff d=y.leadingCoeff by rw[<-b];rfl]
 exact (congrArg (x.leadingCoeff+·) (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr yn))).trans (add_neg_cancel _)
private lemma cube (f:Frame S 256 8192 Hi Lo p)(m:S.e.natDegree=0)(dy:S.U.natDegree=1024)(x:F[X])(k:Clean x)(l:x.natDegree=3072):
 ∃ z:F,2176<=(x+C z*S.U^3).natDegree /\ (x+C z*S.U^3).natDegree<=2816:=by
 obtain ⟨z,nz,dz⟩:=cutTop x (S.U^3) 3072 l (by rw[natDegree_pow,dy]) (by decide)
 let y:=Lo*S.e^256
 have a:y.natDegree=128:=by
  have c:(Lo).natDegree=128:=udv η low6 7 ujt.1 ujt.2;have n:Lo≠0:=by intro h;rw[h,natDegree_zero] at c;omega
  unfold y;rw[natDegree_mul n (pow_ne_zero _ f.en),natDegree_pow,m,c]
 have j:y≠0:=by intro h;rw[h,natDegree_zero] at a;omega
 have d:(S.U^2*y).natDegree=2176:=by
  rw[natDegree_mul (pow_ne_zero _ f.un) j,natDegree_pow,dy,a]
 have r:(y^2*p^256).natDegree<=1280:=by
  apply natDegree_mul_le.trans;have:=f.top;rw[natDegree_pow,natDegree_pow,a];omega
 have u:S.U=y+p^256:=by rw[f.eu,f.len]
 have cub:S.U^3=S.U^2*y+y^2*p^256+(p^3)^(2^8):=by
  rw[show S.U^3=S.U^2*S.U from pow_succ ..]
  nth_rw 2 [u]
  rw[mul_add,add_assoc];congr 1;rw[u,add_pow_char _ _ 2,add_mul];rw[<-pow_mul p 256 2,<-pow_add,<-pow_mul p 3]
  try rfl
 have b (i:ℕ) (hi:2176<= i) (ni:¬256∣i):
   (x+C z*S.U^3).coeff i=z*(S.U^2*y).coeff i:=by
  rw[coeff_add,coeff_C_mul,cub,coeff_add,coeff_add,k i (by omega) ni,
   coeff_eq_zero_of_natDegree_lt (show (y^2*p^256).natDegree< i by omega),
   pure_coeff _ 8 _ ni,add_zero,add_zero,zero_add]
 refine ⟨z,?_,?_⟩
 . by_contra! small
   have g:=b 2176 le_rfl (by decide)
   rw[coeff_eq_zero_of_natDegree_lt small,<-d] at g;exact mul_ne_zero nz (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 f.un) j)) g.symm
 . by_contra! high
   have g:=b (x+C z*S.U^3).natDegree (by omega) (by omega)
   rw[coeff_eq_zero_of_natDegree_lt (show (S.U^2*y).natDegree<(x+C z*S.U^3).natDegree by omega),
     mul_zero] at g
   have q:x+C z*S.U^3≠0:=by intro o;rw[o,natDegree_zero] at high;omega
   exact leadingCoeff_ne_zero.mpr q g
private def sep64 (d:ℕ) : Prop:=∀ i:ℕ,d+32<=1024*i \/ 1024*i+32<=d
private lemma priceAxis (u:Axis S 0 0 0 0 1024)(d:S.ℓ=256)
 {x:F[X]}(h:Packed S 0 0 4 x)(f:8<=x.natDegree)(l:x.natDegree<=8192)(e:x.natDegree<128 \/ sep64 x.natDegree):
 Cut S 768:=by
 have g:x≠0:=by intro n;rw[n,natDegree_zero] at f;omega
 have a:Axis S 0 0 4 0 x.natDegree:=
  ⟨(flat S).1.raise (by decide),x,g,by rw[zero_add],h⟩
 rcases e with small|big
 . apply grid u a (flat S) 1 1 0 7 2 _ (by decide) (by rw[d];decide)
   . rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
     dsimp only at eq;have c:j.val=0\/j.val=1:=by omega
     have b:j'.val=0\/j'.val=1:=by omega
     rcases c with c|c<;>rcases b with b|b <;>
      simp only[c,b] at eq<;>ext<;>dsimp only<;>omega
   . omega
   . decide
 apply grid u a (flat S) 142 1 0 31 254 _ (by decide) (by rw[d];decide)
 . rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
   dsimp only at eq;have c:j.val=0\/j.val=1:=by omega
   have b:j'.val=0\/j'.val=1:=by omega
   have s:=big (i.val-i'.val);have m:=big (i'.val-i.val)
   rcases c with c|c<;>rcases b with b|b <;>
    simp only[c,b] at eq<;>ext<;>dsimp only<;>omega
 . omega
 . decide
private lemma dyadic (xs:List BF64)(i:ℕ)(big:1024< i)(a:¬2048∣i):
 (linear η xs).coeff i=0:=by
 by_contra ne
 obtain ⟨j,rfl⟩:=usv η xs i ne
 have b:11<=j:=by
  by_contra! hj
  interval_cases j <;>norm_num at big
 exact a (pow_dvd_pow 2 b)
private lemma topSplit (f:Frame S 256 8192 Hi Lo p)(a:S.e.natDegree=0)(dy:S.U.natDegree=1024)(z:F)(x:F[X])(c:x=S.J+C z*S.U^8)(big:1024<x.natDegree):
 2048∣x.natDegree:=by
 by_contra miss
 have h:x≠0:=by intro w;rw[w,natDegree_zero] at big;omega
 apply leadingCoeff_ne_zero.mpr h;let i:=x.natDegree;have d:p.natDegree< i:=by have:=f.top;omega
 have j:(Lo*S.e^256).natDegree<=128:=by
  apply natDegree_mul_le.trans;have g:(Lo).natDegree=128:=udv η low6 7 ujt.1 ujt.2;rw[g,natDegree_pow,a]
 have b:((Lo*S.e^256)^8).natDegree< i:=by rw[natDegree_pow];omega
 change x.coeff i=0
 rw[c,coeff_add,coeff_C_mul,f.eu,f.len,show (8:ℕ)=2^3 from rfl,add_pow_char_pow _ _ 2,
    coeff_add,show (2^3:ℕ)=8 by decide,coeff_eq_zero_of_natDegree_lt b,<-pow_mul,show (256*8:ℕ)=2^11 by decide,pure_coeff _ 11 _ miss,
    f.ej,eq_C_of_natDegree_eq_zero a,mul_comm Hi,coeff_add,coeff_C_mul,
    dyadic η high6 i big miss,coeff_eq_zero_of_natDegree_lt d]
 ring
private def pivot:List BF64:=[elt 0x477582ba919d4303,elt 0x8752404813993304]
private lemma diagonal (u z w:F)(un:u≠0)(f:z≠0) :
 ∃ l:F,64<=(C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256).natDegree /\
   (C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256).natDegree<256:=by
 let y:=C u*Lo
 have yd:y.natDegree=128:=by
  rw[show y=C u*Lo from rfl,natDegree_C_mul un];exact udv η low6 7 ujt.1 ujt.2
 have d:(C z*y^2+C w*y).natDegree=256:=by
  have l:(C z*y^2).natDegree=256:=by rw[natDegree_C_mul f,natDegree_pow,yd]
  have r:(C w*y).natDegree<=128:=(natDegree_C_mul_le ..).trans yd.le;rw[natDegree_add_eq_left_of_natDegree_lt (by omega),l]
 obtain ⟨l,_,e⟩:=cutTop _ (X^256) 256 d (natDegree_X_pow _) (by decide)
 refine ⟨l,?_,e⟩
 have a:readVec η 6 pivot Lo=0:=by
  rw[ui0,show dot 6 pivot low6=0 by decide +kernel,map_zero]
 have b:readVec η 6 pivot (Lo^2)=1:=by
  rw[show Lo^2=Lo^(2^1) from rfl,ujc,ui0,
    show dot 6 pivot (shift 1 low6)=1 by decide +kernel,map_one]
 have c:readVec η 6 pivot (X^256)=0:=by
  rw[<-read_zero η 6 pivot];apply read_agree;intro j hj jk;have h:j<8:=jk
  interval_cases j<;>norm_num[coeff_X_pow]
 by_contra! g
 have p0:readVec η 6 pivot (C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256)=0:=by
  rw[<-read_zero η 6 pivot];apply read_agree;intro j hj _;have i:64<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) hj
  rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
 rw[read_add,read_add,read_scale,read_scale,read_scale,mul_pow,<-map_pow,read_scale,
    read_scale,a,b,c,mul_zero,mul_zero,mul_zero,mul_one,add_zero,add_zero] at p0
 exact mul_ne_zero f (pow_ne_zero 2 un) p0
private lemma sixth (f:Frame S 256 8192 Hi Lo p)(h:S.e.natDegree=0)(dy:S.U.natDegree=1024)(x:F[X])(s:Clean x)(z w:F)(nz:z≠0):
 let r:=x+C z*S.U^6+C w*S.U^5
 4160<=r.natDegree /\ (r.natDegree<=4351 \/ 256∣r.natDegree):=by
 let u:=(S.e.coeff 0)^256
 have un:u≠0:=by
  apply pow_ne_zero
  intro n;apply f.en;rw[eq_C_of_natDegree_eq_zero h,n,C_0]
 let y:=C u*Lo
 have d:p.natDegree=4:=by have:=f.top;omega
 have m:p≠0:=by intro n;rw[n,natDegree_zero] at d;omega
 have yd:y.natDegree=128:=by
  rw[show y=C u*Lo from rfl,natDegree_C_mul un]
  exact udv η low6 7 ujt.1 ujt.2
 have he:S.U=y+p^256:=by
  rw[f.eu,f.len,eq_C_of_natDegree_eq_zero h,<-map_pow,mul_comm Lo]
 have u4:S.U^4=y^4+p^1024:=by
  rw[he,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2,<-pow_mul,show (256*2^2:ℕ)=1024 by decide]
 have u2:S.U^2=y^2+p^512:=by
  rw[he,add_pow_char _ _ 2,<-pow_mul]
 obtain ⟨l,lo,hi⟩:=diagonal η u z w un nz
 let g:=C z*y^2+C w*y+C l*X^256
 change 64<=g.natDegree at lo
 change g.natDegree<256 at hi
 have j:g≠0:=by intro n;rw[n,natDegree_zero] at lo;omega
 let a:=p^1024*g
 have dg:a.natDegree=4096+g.natDegree:=by
  unfold a;rw[natDegree_mul (pow_ne_zero _ m) j,natDegree_pow,d]
 have tr:(y^4*S.U^2).natDegree<=2560:=by
  apply natDegree_mul_le.trans
  rw[natDegree_pow,natDegree_pow,yd,dy]
 have sr:(y^4*S.U).natDegree<=1536:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow,yd,dy]
 let r:=x+C z*S.U^6+C w*S.U^5
 have v:S.U^6=y^4*S.U^2+p^1024*y^2+(p^6)^(2^8):=by
  calc
   _ = S.U^4*S.U^2:=by ring
   _ = y^4*S.U^2+p^1024*S.U^2:=by rw[u4,add_mul]
   _ = _:=by rw[u2];ring
 have t:S.U^5=y^4*S.U+p^1024*y+(p^5)^(2^8):=by
  calc
   _ = S.U^4*S.U:=by ring
   _ = y^4*S.U+p^1024*S.U:=by rw[u4,add_mul]
   _ = _:=by rw[he];ring
 have eq:r=x+C z*(y^4*S.U^2)+C w*(y^4*S.U)+a+
    C z*(p^6)^(2^8)+C w*(p^5)^(2^8)-C l*(p^4*X)^(2^8):=by
  unfold r a g
  rw[v,t,mul_pow (p^4) X]
  ring
 have c (i:ℕ) (big:4160<= i) (miss:¬256∣i):r.coeff i=a.coeff i:=by
  rw[eq]
  simp only[coeff_sub,coeff_add,coeff_C_mul,s i (by omega) miss,
    coeff_eq_zero_of_natDegree_lt (show (y^4*S.U^2).natDegree< i by omega),
    coeff_eq_zero_of_natDegree_lt (show (y^4*S.U).natDegree< i by omega),
    pure_coeff (p^6) 8 i miss,pure_coeff (p^5) 8 i miss,pure_coeff (p^4*X) 8 i miss,
    mul_zero,add_zero,zero_add,sub_zero]
 have q:a≠0:=mul_ne_zero (pow_ne_zero _ m) j
 have o:a.natDegree<=r.natDegree:=by
  by_contra! n
  have e:=c a.natDegree (by omega) (by omega)
  rw[coeff_eq_zero_of_natDegree_lt n] at e
  exact leadingCoeff_ne_zero.mpr q e.symm
 refine ⟨le_trans (by omega : 4160<=a.natDegree) o,?_⟩
 by_cases b:r.natDegree<=4351
 . exact Or.inl b
 right
 by_contra miss
 have k:=c r.natDegree (by omega) miss
 rw[coeff_eq_zero_of_natDegree_lt (show a.natDegree<r.natDegree by omega)] at k
 have rn:r≠0:=by intro n;rw[n,natDegree_zero] at b;omega
 exact leadingCoeff_ne_zero.mpr rn k
private lemma sixthPrice (f:Frame S 256 8192 Hi Lo p)(b:S.e.natDegree=0)(dy:S.U.natDegree=1024)(u:Axis S 0 0 0 0 1024)(d:Packed S 0 0 0 S.U)(x:F[X])(a:Clean x)(k:Packed S 0 0 4 x)(j:x.natDegree=6144):
 Cut S 768:=by
 obtain ⟨z,nz,dd⟩:=cutTop x (S.U^6) 6144 j (by rw[natDegree_pow,dy]) (by decide)
 let g:=x+C z*S.U^6;have v:Packed S 0 0 0 (S.U^6):=d.pow 6;have c:Packed S 0 0 4 g:=k.add ((v.scale z).raise (by decide))
 change g.natDegree<6144 at dd
 by_cases h:g.natDegree=5120
 . obtain ⟨w,_,dw⟩:=cutTop g (S.U^5) 5120 h (by rw[natDegree_pow,dy]) (by decide)
   have r:Packed S 0 0 0 (S.U^5):=d.pow 5;obtain ⟨lb,st⟩:=sixth η f b dy x a z w nz;change 4160<=(g+C w*S.U^5).natDegree at lb;change (g+C w*S.U^5).natDegree<=4351 \/ 256∣(g+C w*S.U^5).natDegree at st;apply priceAxis u f.len (c.add ((r.scale w).raise (by decide))) (by omega) (by omega)
   right;intro i;omega
 have six:=sixth η f b dy x a z 0 nz;simp only[map_zero,zero_mul,add_zero] at six;change 4160<=g.natDegree /\ (g.natDegree<=4351 \/ 256∣g.natDegree) at six;apply priceAxis u f.len c (by omega) (by omega)
 right;intro i;omega
lemma price (f:Frame S 256 8192 Hi Lo p)(g:S.e.natDegree=0)(dy:S.U.natDegree=1024):
 Cut S 768:=by
 obtain ⟨pj,cj,rj,pu,cu⟩:=basis η f g dy;have u:Axis S 0 0 0 0 1024:=⟨(flat S).1,S.U,f.un,dy,pu⟩
 have go (x:F[X]) (px:Packed S 0 0 4 x) (cx:Clean x) (rx:readVec η 3 vec x≠0)
   (k:ℕ) (hk:k<=3) (dx:x.natDegree=2^k*1024):
   ∃ z:F,∃ y:F[X],y=x+C z*S.U^(2^k) /\ Packed S 0 0 4 y /\ Clean y /\
     readVec η 3 vec y≠0 /\ y.natDegree<2^k*1024:=by
  obtain ⟨z,_,dz⟩:=cutTop x (S.U^(2^k)) _ dx (by rw[natDegree_pow,dy]) (by positivity)
  obtain ⟨c,r⟩:=cu k hk;have s:Packed S 0 0 0 (S.U^(2^k)):=by simpa using pu.pow (2^k)
  refine ⟨z,_,rfl,px.add ((s.scale z).raise (by decide)),cx.addScaled c z,?_,dz⟩
  rw[read_add,read_scale,r,mul_zero,add_zero];exact rx
 obtain ⟨a,x,eq,px,cx,rx,dx⟩:=go S.J pj cj rj 3 (by decide) (by rw[f.jd,g];decide)
 have bx:x.natDegree<=1024 \/ 2048∣x.natDegree:=by
  by_cases o:1024<x.natDegree
  .exact Or.inr (topSplit η f g dy a x eq o)
  exact Or.inl (by omega)
 by_cases n:x.natDegree=6144
 .exact sixthPrice η f g dy u pu x cx px n
 obtain ⟨y,py,cy,ry,iy⟩:∃ y:F[X],Packed S 0 0 4 y /\ Clean y /\
   readVec η 3 vec y≠0 /\ y.natDegree<4096:=by
  by_cases d:x.natDegree=4096
  .obtain ⟨_,y,_,py,cy,ry,dy'⟩:=go x px cx rx 2 (by decide) d
   exact ⟨y,py,cy,ry,dy'⟩
  exact ⟨x,px,cx,rx,by norm_num at dx;omega⟩
 have h (q:F[X]) (c:Clean q):q.natDegree<=128 \/ 256∣q.natDegree:=by
  by_cases b:128<q.natDegree
  .exact Or.inr (c.multiple b)
  exact Or.inl (by omega)
 have hy:=h y cy
 by_cases big:y.natDegree=3072
 . obtain ⟨z,l,r⟩:=cube η f g dy y cy big
   have v:Packed S 0 0 0 (S.U^3):=pu.pow 3;apply priceAxis u f.len (py.add ((v.scale z).raise (by decide))) (by omega) (by omega)
   right;intro i;omega
 by_cases w:y.natDegree>2048
 .apply priceAxis u f.len py (by omega) (by omega)
  right;intro i;omega
 obtain ⟨z,pz,cz,rz,iz⟩:∃ z:F[X],Packed S 0 0 4 z /\ Clean z /\
   readVec η 3 vec z≠0 /\ z.natDegree<2048:=by
  by_cases d:y.natDegree=2048
  .obtain ⟨_,z,_,pz,cz,rz,dz⟩:=go y py cy ry 1 (by decide) d
   exact ⟨z,pz,cz,rz,dz⟩
  exact ⟨y,py,cy,ry,by omega⟩
 have j (v:F[X]) (pv:Packed S 0 0 4 v) (cv:Clean v) (rv:readVec η 3 vec v≠0)
    (iv:v.natDegree<2048) (ne:v.natDegree≠1024):Cut S 768:=by
  have hv:=h v cv;apply priceAxis u f.len pv (lower η rv) (by omega)
  by_cases t:v.natDegree<128
  .exact Or.inl t
  right;intro i;omega
 by_cases m:z.natDegree=1024
 .obtain ⟨_,v,_,pv,cv,rv,dv⟩:=go z pz cz rz 0 (by decide) m
  exact j v pv cv rv (by norm_num at dv;omega) (by norm_num at dv;omega)
 exact j z pz cz rz iz m
end
end ProximityPrize.SubmissionBinaryLower.ucG.uAYn
