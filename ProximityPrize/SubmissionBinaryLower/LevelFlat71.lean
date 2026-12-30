import ProximityPrize.SubmissionBinaryLower.ZFlat64
set_option Elab.async false
set_option linter.all false
section EarlierProof
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uAYm
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
private def vec:List BF64:=[elt 0x95c3b83658ce1795,elt 0xd4ccdb1b937ae16f,
 elt 0x3f4517e98a78fe80,elt 0xbdee1d452d737a09]
private lemma readHigh:readVec η 4 vec Hi=1:=by rw[ui0,show dot 4 vec high6=1 by decide +kernel,map_one]
private lemma readLow (k:ℕ)(a:k<=2):readVec η 4 vec (Lo^(2^k))=0:=by
 rw[ujc,ui0];have z:dot 4 vec (shift k low6)=0:=by interval_cases k<;>decide +kernel
 rw[z,map_zero]
private lemma normalise {a b c:ℕ} {q:F[X]}(i:Packed S a b c q)(f:S.e.natDegree=0)(g:S.e≠0) : Packed S 0 0 c q:=by
 let u:=S.e.coeff 0;have d:S.e=C u:=eq_C_of_natDegree_eq_zero f;have un:u≠0:=by intro z;apply g;rw[d,z,C_0]
 obtain ⟨W,dw,h⟩:=i;refine ⟨C (C ((u^a)⁻¹*u^b))*W,(natDegree_C_mul_le ..).trans dw,?_⟩;intro R _ _ σ x y nil hJ hU he;have eq:=h R σ x y nil hJ hU he;rw[d,eval₂_C] at eq;rw[pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow,mul_assoc,<-eq];rw[<-mul_assoc,<-map_pow σ u a,<-map_mul,inv_mul_cancel₀ (pow_ne_zero _ un),map_one,one_mul]
private def Clean (q:F[X]) : Prop :=
 ∀ i,128< i -> ¬256∣i -> q.coeff i=0
private lemma Clean.addScaled {x y:F[X]}(a:Clean x)(b:Clean y)(z:F):
 Clean (x+C z*y):=by intro i hi ni;rw[coeff_add,coeff_C_mul,a i hi ni,b i hi ni,mul_zero,add_zero]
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
private lemma basis (f:Frame S 256 8192 Hi Lo p)(a:S.e.natDegree=0)(dy:S.U.natDegree=2048) :
 Packed S 0 0 8 S.J /\ Clean S.J /\ readVec η 4 vec S.J≠0 /\
 Packed S 0 0 0 S.U /\
 (∀ k:ℕ,k<=2 -> Clean (S.U^(2^k)) /\ readVec η 4 vec (S.U^(2^k))=0):=by
 have h:=f.top;have l:p.natDegree<=8:=by omega
 have g:S.e.natDegree+max S.e.natDegree p.natDegree<=8:=by omega
 obtain ⟨pj,_,pu,_⟩:=f.pack g;refine ⟨normalise pj a f.en,?_,?_,normalise pu a f.en,?_⟩
 . intro i hi ni
   rw[f.ej,eq_C_of_natDegree_eq_zero a,mul_comm,coeff_add,coeff_C_mul,
     cleanLinear η high6 i hi ni,coeff_eq_zero_of_natDegree_lt (show p.natDegree< i by omega),mul_zero,zero_add]
 . have c:readVec η 4 vec p=0:=by
    rw[<-read_zero η 4 vec];apply read_agree;intro j lo hi;have b:16<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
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
   .rw[read_add,read_scale,readLow η k hk,mul_zero,zero_add,<-read_zero η 4 vec]
    apply read_agree;intro j lo hi;have h:j<8:=hi;rw[coeff_zero,pure_coeff _ 8 _ (by interval_cases j<;>decide)]
private lemma lower {q:F[X]}(r:readVec η 4 vec q≠0):16<=q.natDegree:=by
 by_contra! h
 apply r;rw[<-read_zero η 4 vec];apply read_agree;intro j lo hi;have b:16<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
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
private lemma cube (f:Frame S 256 8192 Hi Lo p)(m:S.e.natDegree=0)(dy:S.U.natDegree=2048)(x:F[X])(k:Clean x)(l:x.natDegree=6144):
 ∃ z:F,4224<=(x+C z*S.U^3).natDegree /\ (x+C z*S.U^3).natDegree<=5888:=by
 obtain ⟨z,nz,dz⟩:=cutTop x (S.U^3) 6144 l (by rw[natDegree_pow,dy]) (by decide)
 let y:=Lo*S.e^256
 have a:y.natDegree=128:=by
  have c:(Lo).natDegree=128:=udv η low6 7 ujt.1 ujt.2;have n:Lo≠0:=by intro h;rw[h,natDegree_zero] at c;omega
  unfold y;rw[natDegree_mul n (pow_ne_zero _ f.en),natDegree_pow,m,c]
 have j:y≠0:=by intro h;rw[h,natDegree_zero] at a;omega
 have d:(S.U^2*y).natDegree=4224:=by
  rw[natDegree_mul (pow_ne_zero _ f.un) j,natDegree_pow,dy,a]
 have r:(y^2*p^256).natDegree<=2304:=by
  apply natDegree_mul_le.trans;have:=f.top;rw[natDegree_pow,natDegree_pow,a];omega
 have u:S.U=y+p^256:=by rw[f.eu,f.len]
 have cub:S.U^3=S.U^2*y+y^2*p^256+(p^3)^(2^8):=by
  rw[show S.U^3=S.U^2*S.U from pow_succ ..]
  nth_rw 2 [u]
  rw[mul_add,add_assoc];congr 1;rw[u,add_pow_char _ _ 2,add_mul];rw[<-pow_mul p 256 2,<-pow_add,<-pow_mul p 3]
  try rfl
 have b (i:ℕ) (hi:4224<= i) (ni:¬256∣i):
   (x+C z*S.U^3).coeff i=z*(S.U^2*y).coeff i:=by
  rw[coeff_add,coeff_C_mul,cub,coeff_add,coeff_add,k i (by omega) ni,
   coeff_eq_zero_of_natDegree_lt (show (y^2*p^256).natDegree< i by omega),
   pure_coeff _ 8 _ ni,add_zero,add_zero,zero_add]
 refine ⟨z,?_,?_⟩
 . by_contra! small
   have g:=b 4224 le_rfl (by decide)
   rw[coeff_eq_zero_of_natDegree_lt small,<-d] at g;exact mul_ne_zero nz (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 f.un) j)) g.symm
 . by_contra! high
   have g:=b (x+C z*S.U^3).natDegree (by omega) (by omega)
   rw[coeff_eq_zero_of_natDegree_lt (show (S.U^2*y).natDegree<(x+C z*S.U^3).natDegree by omega),
     mul_zero] at g
   have q:x+C z*S.U^3≠0:=by intro o;rw[o,natDegree_zero] at high;omega
   exact leadingCoeff_ne_zero.mpr q g
private lemma priceAxis (u:Axis S 0 0 0 0 2048)(d:S.ℓ=256)
 {x:F[X]}(g:Packed S 0 0 8 x)(e:16<=x.natDegree)(l:x.natDegree<=1920 \/ 2176<=x.natDegree /\ x.natDegree<=3968 \/
   4224<=x.natDegree /\ x.natDegree<=6016 \/ 6272<=x.natDegree /\ x.natDegree<=7936):
 Cut S 1112:=by
 have f:x≠0:=by intro n;rw[n,natDegree_zero] at e;omega
 have a:Axis S 0 0 8 0 x.natDegree:=
  ⟨(flat S).1.raise (by decide),x,f,by rw[zero_add],g⟩
 by_cases h:x.natDegree<128
 . apply grid u a (flat S) 1 1 0 15 2 _ (by decide) (by rw[d];decide)
   . rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
     dsimp only at eq;have c:j.val=0\/j.val=1:=by omega
     have b:j'.val=0\/j'.val=1:=by omega
     rcases c with c|c<;>rcases b with b|b <;>
      simp only[c,b] at eq<;>ext<;>dsimp only<;>omega
   . omega
   . decide
 apply grid u a (flat S) 133 1 0 127 252 _ (by decide) (by rw[d];decide)
 . rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
   dsimp only at eq;have c:j.val=0\/j.val=1:=by omega
   have b:j'.val=0\/j'.val=1:=by omega
   rcases c with c|c<;>rcases b with b|b <;>
    simp only[c,b] at eq<;>ext<;>dsimp only<;>omega
 . omega
 . decide
lemma price (f:Frame S 256 8192 Hi Lo p)(g:S.e.natDegree=0)(dy:S.U.natDegree=2048):
 Cut S 1112:=by
 obtain ⟨pj,cj,rj,pu,cu⟩:=basis η f g dy;have u:Axis S 0 0 0 0 2048:=⟨(flat S).1,S.U,f.un,dy,pu⟩
 have go (x:F[X]) (px:Packed S 0 0 8 x) (cx:Clean x) (rx:readVec η 4 vec x≠0)
   (k:ℕ) (hk:k<=2) (dx:x.natDegree=2^k*2048):
   ∃ y:F[X],Packed S 0 0 8 y /\ Clean y /\ readVec η 4 vec y≠0 /\ y.natDegree<2^k*2048:=by
  obtain ⟨z,_,dz⟩:=cutTop x (S.U^(2^k)) _ dx (by rw[natDegree_pow,dy]) (by positivity)
  obtain ⟨c,r⟩:=cu k hk;have i:Packed S 0 0 0 (S.U^(2^k)):=by simpa using pu.pow (2^k)
  refine ⟨_,px.add ((i.scale z).raise (by decide)),cx.addScaled c z,?_,dz⟩
  rw[read_add,read_scale,r,mul_zero,add_zero];exact rx
 obtain ⟨x,px,cx,rx,dx⟩:=go S.J pj cj rj 2 (by decide) (by rw[f.jd,g];decide)
 have a (y:F[X]) (c:Clean y) : y.natDegree<=128 \/ 256∣y.natDegree:=by
  by_cases b:128<y.natDegree
  .exact Or.inr (c.multiple b)
  exact Or.inl (by omega)
 have ix:=a x cx
 by_cases big:x.natDegree=6144
 . obtain ⟨z,l,r⟩:=cube η f g dy x cx big
   have v:Packed S 0 0 0 (S.U^3):=pu.pow 3;exact priceAxis u f.len (px.add ((v.scale z).raise (by decide))) (by omega) (by omega)
 by_cases top:x.natDegree>4096
 . exact priceAxis u f.len px (by omega) (by omega)
 obtain ⟨y,py,cy,ry,dy'⟩:∃ y:F[X],Packed S 0 0 8 y /\ Clean y /\ readVec η 4 vec y≠0 /\ y.natDegree<4096:=by
  by_cases d:x.natDegree=4096
  .exact go x px cx rx 1 (by decide) d
  exact ⟨x,px,cx,rx,by omega⟩
 have j:=a y cy
 by_cases h:y.natDegree=2048
 . obtain ⟨z,pz,cz,rz,dz⟩:=go y py cy ry 0 (by decide) h
   have m:=a z cz;exact priceAxis u f.len pz (lower η rz) (by omega)
 exact priceAxis u f.len py (lower η ry) (by omega)
end
