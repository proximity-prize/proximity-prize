import ProximityPrize.SubmissionBinaryLower.ZFlat64
set_option Elab.async false
set_option linter.all false
section EarlierProof
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.DE.hCP
open Polynomial Fq uoI
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η FY
local notation "Lo" => linear η Ih
private def vec:List BF64:=[iU 10791671675667486613,iU 15333871742774600047,
 iU 4559076489600499328,iU 13685908500578007561]
private lemma iOB:acv η 4 vec Hi=1:=by
 rw[ui0,show dot 4 vec FY=1 by decide+kernel,map_one]
private lemma iYn(k:ℕ)(a:k<=2):acv η 4 vec (Lo^(2^k))=0:=by
 rw[ujc,ui0]
 have z:dot 4 vec (shift k Ih)=0:=by interval_cases k<;>decide+kernel
 rw[z,map_zero]
private lemma fQN{a b c:ℕ}{q:F[X]}(n:GQ S a b c q)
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
private def aXg(q:F[X]):Prop:=
 ∀ i,128< i -> ¬256∣i->q.coeff i=0
private lemma aXg.addScaled{x y:F[X]}(a:aXg x)(b:aXg y)(z:F):
 aXg (x+C z*y):=by
 intro i c d
 rw[coeff_add,coeff_C_mul,a i c d,b i c d,mul_zero,add_zero]
private lemma aXg.cRN{q:F[X]}(c:aXg q)(a:128<q.natDegree):
 256∣q.natDegree:=by
 by_contra b
 have d:q≠0:=by intro z;rw[z,natDegree_zero] at a;omega
 exact leadingCoeff_ne_zero.mpr d (c _ a b)
private lemma fIY(xs:List BF64):aXg (linear η xs):=by
 intro i a d
 by_contra c
 obtain⟨j,rfl⟩:=usv η xs i c
 have b:8<=j:=by
  by_contra! e
  interval_cases j<;>norm_num at a
 exact d (pow_dvd_pow 2 b)
private lemma basis(f:Frame S 256 8192 Hi Lo p)(c:S.e.natDegree=0)
 (dy:S.U.natDegree=2048):
 GQ S 0 0 8 S.J/\aXg S.J/\acv η 4 vec S.J≠0 /\
 GQ S 0 0 0 S.U /\
 (∀ k:ℕ,k<=2->aXg (S.U^(2^k))/\acv η 4 vec (S.U^(2^k))=0):=by
 have h:=f.top
 have q:p.natDegree<=8:=by omega
 have n:S.e.natDegree+max S.e.natDegree p.natDegree<=8:=by omega
 obtain⟨pj,_,pu,_⟩:=f.pack n
 refine⟨fQN pj c f.en,?_,?_,fQN pu c f.en,?_⟩
 · intro i d l
   rw[f.ej,eq_C_of_natDegree_eq_zero c,mul_comm,coeff_add,coeff_C_mul,
     fIY η FY i d l,coeff_eq_zero_of_natDegree_lt (show p.natDegree< i by omega),mul_zero,zero_add]
 · have a:acv η 4 vec p=0:=by
    rw[<-aJP η 4 vec]
    apply aLq
    intro j m d
    have b:16<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) m
    rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
   rw[f.ej,eq_C_of_natDegree_eq_zero c,mul_comm,awk,auM,iOB,a,mul_one,add_zero]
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
    rw[coeff_add,coeff_C_mul,a5k _ 8 i l,ujc,fIY η _ i d l,mul_zero,add_zero]
   ·rw[awk,auM,iYn η k o,mul_zero,zero_add,<-aJP η 4 vec]
    apply aLq
    intro j m d
    have h:j<8:=d
    rw[coeff_zero,a5k _ 8 _ (by interval_cases j<;>decide)]
private lemma lower{q:F[X]}(r:acv η 4 vec q≠0):16<=q.natDegree:=by
 by_contra! h
 apply r
 rw[<-aJP η 4 vec]
 apply aLq
 intro j a c
 have b:16<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) a
 rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
private lemma f8X(x y:F[X])(d:ℕ)(a:x.natDegree=d)(b:y.natDegree=d)(g:0<d):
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
private lemma XL(f:Frame S 256 8192 Hi Lo p)(r:S.e.natDegree=0)(dy:S.U.natDegree=2048)
 (x:F[X])(n:aXg x)(q:x.natDegree=6144):
 ∃ z:F,4224<=(x+C z*S.U^3).natDegree/\(x+C z*S.U^3).natDegree<=5888:=by
 obtain⟨z,nz,dz⟩:=f8X x (S.U^3) 6144 q (by rw[natDegree_pow,dy]) (by decide)
 let y:=Lo*S.e^256
 have k:y.natDegree=128:=by
  have l:(Lo).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have s:Lo≠0:=by intro h;rw[h,natDegree_zero] at l;omega
  unfold y
  rw[natDegree_mul s (pow_ne_zero _ f.en),natDegree_pow,r,l]
 have m:y≠0:=by intro h;rw[h,natDegree_zero] at k;omega
 have d:(S.U^2*y).natDegree=4224:=by
  rw[natDegree_mul (pow_ne_zero _ f.un) m,natDegree_pow,dy,k]
 have v:(y^2*p^256).natDegree<=2304:=by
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
 have a (i:ℕ)(hi:4224<=i)(ni:¬256∣i):
   (x+C z*S.U^3).coeff i=z*(S.U^2*y).coeff i:=by
  rw[coeff_add,coeff_C_mul,j,coeff_add,coeff_add,n i (by omega) ni,
   coeff_eq_zero_of_natDegree_lt (show (y^2*p^256).natDegree< i by omega),
   a5k _ 8 _ ni,add_zero,add_zero,zero_add]
 refine⟨z,?_,?_⟩
 · by_contra! b
   have g:=a 4224 le_rfl (by decide)
   rw[coeff_eq_zero_of_natDegree_lt b,<-d] at g
   exact mul_ne_zero nz (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 f.un) m)) g.symm
 · by_contra! c
   have g:=a (x+C z*S.U^3).natDegree (by omega) (by omega)
   rw[coeff_eq_zero_of_natDegree_lt (show (S.U^2*y).natDegree<(x+C z*S.U^3).natDegree by omega),
     mul_zero] at g
   have t:x+C z*S.U^3≠0:=by intro o;rw[o,natDegree_zero] at c;omega
   exact leadingCoeff_ne_zero.mpr t g
private lemma dyS(u:abG S 0 0 0 0 2048)(d:S.ℓ=256)
 {x:F[X]}(h:GQ S 0 0 8 x)(f:16<=x.natDegree)
 (l:x.natDegree<=1920\/2176<=x.natDegree/\x.natDegree<=3968 \/
   4224<=x.natDegree/\x.natDegree<=6016\/6272<=x.natDegree/\x.natDegree<=7936):
 Pb S 1112:=by
 have g:x≠0:=by intro n;rw[n,natDegree_zero] at f;omega
 have a:abG S 0 0 8 0 x.natDegree:=
  ⟨(flat S).1.raise (by decide),x,g,by rw[zero_add],h⟩
 by_cases e:x.natDegree<128
 · apply FU u a (flat S) 1 1 0 15 2 _ (by decide) (by rw[d];decide)
   · rintro⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
     dsimp only at eq
     have c:j.val=0\/j.val=1:=by omega
     have b:j'.val=0\/j'.val=1:=by omega
     rcases c with c|c<;>rcases b with b|b<;>
      simp only[c,b] at eq<;>ext<;>dsimp only<;>omega
   ·omega
   ·decide
 apply FU u a (flat S) 133 1 0 127 252 _ (by decide) (by rw[d];decide)
 · rintro⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
   dsimp only at eq
   have c:j.val=0\/j.val=1:=by omega
   have b:j'.val=0\/j'.val=1:=by omega
   rcases c with c|c<;>rcases b with b|b<;>
    simp only[c,b] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
lemma MS(f:Frame S 256 8192 Hi Lo p)(h:S.e.natDegree=0)(dy:S.U.natDegree=2048):
 Pb S 1112:=by
 obtain⟨pj,cj,rj,pu,cu⟩:=basis η f h dy
 have u:abG S 0 0 0 0 2048:=⟨(flat S).1,S.U,f.un,dy,pu⟩
 have j (x:F[X])(px:GQ S 0 0 8 x)(cx:aXg x)(rx:acv η 4 vec x≠0)
   (k:ℕ)(hk:k<=2)(dx:x.natDegree=2^k*2048):
   ∃ y:F[X],GQ S 0 0 8 y/\aXg y/\acv η 4 vec y≠0/\y.natDegree<2^k*2048:=by
  obtain⟨z,_,dz⟩:=f8X x (S.U^(2^k)) _ dx (by rw[natDegree_pow,dy]) (by positivity)
  obtain⟨c,r⟩:=cu k hk
  have n:GQ S 0 0 0 (S.U^(2^k)):=by simpa using pu.pow (2^k)
  refine⟨_,px.add ((n.scale z).raise (by decide)),cx.addScaled c z,?_,dz⟩
  rw[awk,auM,r,mul_zero,add_zero];exact rx
 obtain⟨x,px,cx,rx,dx⟩:=j S.J pj cj rj 2 (by decide) (by rw[f.jd,h];decide)
 have a (y:F[X])(c:aXg y):y.natDegree<=128\/256∣y.natDegree:=by
  by_cases b:128<y.natDegree
  ·exact Or.inr (c.cRN b)
  exact Or.inl (by omega)
 have q:=a x cx
 by_cases g:x.natDegree=6144
 · obtain⟨z,l,r⟩:=XL η f h dy x cx g
   have v:GQ S 0 0 0 (S.U^3):=pu.pow 3
   exact dyS u f.len (px.add ((v.scale z).raise (by decide))) (by omega) (by omega)
 by_cases o:x.natDegree>4096
 ·exact dyS u f.len px (by omega) (by omega)
 obtain⟨y,py,cy,ry,dy'⟩:∃ y:F[X],GQ S 0 0 8 y/\aXg y/\acv η 4 vec y≠0/\y.natDegree<4096:=by
  by_cases d:x.natDegree=4096
  ·exact j x px cx rx 1 (by decide) d
  exact⟨x,px,cx,rx,by omega⟩
 have s:=a y cy
 by_cases m:y.natDegree=2048
 · obtain⟨z,pz,cz,rz,dz⟩:=j y py cy ry 0 (by decide) m
   have t:=a z cz
   exact dyS u f.len pz (lower η rz) (by omega)
 exact dyS u f.len py (lower η ry) (by omega)
