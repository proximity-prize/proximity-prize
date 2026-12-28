import ProximityPrize.SubmissionBinaryLower.MassSeedG69
import ProximityPrize.SubmissionBinaryLower.BinPack36
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uAYn
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation (priority := high) "X" => Polynomial.X
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
private def vec:List BF64:=[elt 13236086554595669924,elt 16074664927088864708,
 elt 3101288186067323443,elt 7712670178082088654,elt 17559111414312254341]

/-- Detect the high term independently of the four Frobenius powers of the lower one. -/
private theorem readHigh:readVec η 3 vec Hi=1:=by
 rw[ui0,show dot 3 vec high6=1 by decide +kernel,map_one]
private theorem readLow (k:ℕ) (hk:k≤3):readVec η 3 vec (Lo^(2^k))=0:=by
 rw[ujc,ui0]
 have z:dot 3 vec (shift k low6)=0:=by interval_cases k<;>decide +kernel
 rw[z,map_zero]

private theorem normalise {a b c:ℕ} {q:F[X]} (pk:Packed S a b c q)
 (ed:S.e.natDegree=0) (en:S.e≠0) : Packed S 0 0 c q:=by
 let u:=S.e.coeff 0
 have ec:S.e=C u:=eq_C_of_natDegree_eq_zero ed
 have un:u≠0:=by intro z;apply en;rw[ec,z,C_0]
 obtain ⟨W,dw,h⟩:=pk
 refine ⟨C (C ((u^a)⁻¹*u^b))*W,(natDegree_C_mul_le ..).trans dw,?_⟩
 intro R _ _ σ x y nil hJ hU he
 have eq:=h R σ x y nil hJ hU he
 rw[ec,eval₂_C] at eq
 rw[pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow, mul_assoc,←eq]
 rw[←mul_assoc,←map_pow σ u a,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ un),map_one,one_mul]

private def Clean (q:F[X]) : Prop :=
 ∀ i,128< i → ¬256∣i → q.coeff i=0
private theorem Clean.addScaled {x y:F[X]} (a:Clean x) (b:Clean y) (z:F):
 Clean (x+C z*y):=by
 intro i hi ni
 rw[coeff_add,coeff_C_mul,a i hi ni,b i hi ni,mul_zero,add_zero]
private theorem Clean.multiple {q:F[X]} (c:Clean q) (hi:128<q.natDegree):
 256∣q.natDegree:=by
 by_contra ne
 have nz:q≠0:=by intro z;rw[z,natDegree_zero] at hi;omega
 exact leadingCoeff_ne_zero.mpr nz (c _ hi ne)
private theorem cleanLinear (xs:List BF64):Clean (linear η xs):=by
 intro i hi ni
 by_contra ne
 obtain ⟨j,rfl⟩:=usv η xs i ne
 have j8:8≤j:=by
  by_contra! lo
  interval_cases j <;> norm_num at hi
 exact ni (pow_dvd_pow 2 j8)

private theorem basis (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=1024) :
 Packed S 0 0 4 S.J ∧ Clean S.J ∧ readVec η 3 vec S.J≠0 ∧
 Packed S 0 0 0 S.U ∧
 (∀ k:ℕ,k≤3 → Clean (S.U^(2^k)) ∧ readVec η 3 vec (S.U^(2^k))=0) :=by
 have h:=f.top
 have pd:p.natDegree≤4:=by omega
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤4:=by omega
 obtain ⟨pj,_,pu,_⟩:=f.pack cc
 refine ⟨normalise pj ed f.en,?_,?_,normalise pu ed f.en,?_⟩
 · intro i hi ni
   rw[f.ej,eq_C_of_natDegree_eq_zero ed,mul_comm,coeff_add,coeff_C_mul,
     cleanLinear η high6 i hi ni,coeff_eq_zero_of_natDegree_lt (show p.natDegree< i by omega),mul_zero,zero_add]
 · have small:readVec η 3 vec p=0:=by
    rw[←read_zero η 3 vec]
    apply read_agree
    intro j lo hi
    have b:8≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
    rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
   rw[f.ej,eq_C_of_natDegree_eq_zero ed,mul_comm,read_add,read_scale,readHigh,small,mul_one,add_zero]
   intro z
   exact f.en (by rw[eq_C_of_natDegree_eq_zero ed,z,C_0])
 · intro k hk
   let u:=S.e.coeff 0
   have form:S.U^(2^k)=C ((u^256)^(2^k))*Lo^(2^k)+(p^(2^k))^(2^8):=by
    rw[f.eu,f.len,show S.e=C u from eq_C_of_natDegree_eq_zero ed,←map_pow (C:F →+* F[X]) u 256,mul_comm Lo,
     add_pow_char_pow _ _ 2,mul_pow,←map_pow (C:F →+* F[X]) (u^256),←pow_mul p 256,←pow_mul p (2^k),Nat.mul_comm 256]
    try rfl
   rw[form]
   constructor
   ·intro i hi ni
    rw[coeff_add,coeff_C_mul,pure_coeff _ 8 i ni,ujc,cleanLinear η _ i hi ni,mul_zero,add_zero]
   ·rw[read_add,read_scale,readLow η k hk,mul_zero,zero_add,←read_zero η 3 vec]
    apply read_agree
    intro j lo hi
    have h:j<8:=hi
    rw[coeff_zero,pure_coeff _ 8 _ (by interval_cases j<;>decide)]

private theorem lower {q:F[X]} (r:readVec η 3 vec q≠0):8≤q.natDegree:=by
 by_contra! h
 apply r
 rw[←read_zero η 3 vec]
 apply read_agree
 intro j lo hi
 have b:8≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
 rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem cutTop (x y:F[X]) (d:ℕ) (hx:x.natDegree=d) (hy:y.natDegree=d) (pos:0<d):
 ∃ z:F,z≠0 ∧ (x+C z*y).natDegree<d:=by
 have xn:x≠0:=by intro n;rw[n,natDegree_zero] at hx;omega
 have yn:y≠0:=by intro n;rw[n,natDegree_zero] at hy;omega
 refine ⟨-x.leadingCoeff/y.leadingCoeff,div_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr xn))
   (leadingCoeff_ne_zero.mpr yn),?_⟩
 let z:= -x.leadingCoeff/y.leadingCoeff
 have le:(x+C z*y).natDegree≤d:=
  (natDegree_add_le ..).trans (max_le hx.le ((natDegree_C_mul_le ..).trans hy.le))
 change (x+C z*y).natDegree<d
 by_contra! h
 have eq:=le_antisymm le h
 have nz:x+C z*y≠0:=by intro u;rw[u,natDegree_zero] at eq;omega
 apply leadingCoeff_ne_zero.mpr nz
 rw[leadingCoeff,eq,coeff_add,coeff_C_mul,show x.coeff d=x.leadingCoeff by rw[←hx];rfl,
   show y.coeff d=y.leadingCoeff by rw[←hy];rfl]
 exact (congrArg (x.leadingCoeff+·) (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr yn))).trans (add_neg_cancel _)

private theorem cube (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0) (dy:S.U.natDegree=1024)
 (x:F[X]) (cx:Clean x) (dx:x.natDegree=3072):
 ∃ z:F,2176≤(x+C z*S.U^3).natDegree ∧ (x+C z*S.U^3).natDegree≤2816:=by
 obtain ⟨z,nz,dz⟩:=cutTop x (S.U^3) 3072 dx (by rw[natDegree_pow,dy]) (by decide)
 let y:=Lo*S.e^256
 have yl:y.natDegree=128:=by
  have dl:(Lo).natDegree=128:=udv η low6 7 ujt.1 ujt.2
  have ln:Lo≠0:=by intro h;rw[h,natDegree_zero] at dl;omega
  unfold y
  rw[natDegree_mul ln (pow_ne_zero _ f.en),natDegree_pow,ed,dl]
 have yt:y≠0:=by intro h;rw[h,natDegree_zero] at yl;omega
 have d:(S.U^2*y).natDegree=2176:=by
  rw[natDegree_mul (pow_ne_zero _ f.un) yt,natDegree_pow,dy,yl]
 have dc:(y^2*p^256).natDegree≤1280:=by
  apply natDegree_mul_le.trans
  have:=f.top
  rw[natDegree_pow,natDegree_pow,yl]
  omega
 have u:S.U=y+p^256:=by rw[f.eu,f.len]
 have cub:S.U^3=S.U^2*y+y^2*p^256+(p^3)^(2^8):=by
  rw[show S.U^3=S.U^2*S.U from pow_succ ..]
  nth_rw 2 [u]
  rw[mul_add,add_assoc]
  congr 1
  rw[u,add_pow_char _ _ 2,add_mul]
  rw[←pow_mul p 256 2,←pow_add,←pow_mul p 3]
  try rfl
 have kill (i:ℕ) (hi:2176≤ i) (ni:¬256∣i):
   (x+C z*S.U^3).coeff i=z*(S.U^2*y).coeff i:=by
  rw[coeff_add,coeff_C_mul,cub,coeff_add,coeff_add,cx i (by omega) ni,
   coeff_eq_zero_of_natDegree_lt (show (y^2*p^256).natDegree< i by omega),
   pure_coeff _ 8 _ ni,add_zero,add_zero,zero_add]
 refine ⟨z,?_,?_⟩
 · by_contra! small
   have g:=kill 2176 le_rfl (by decide)
   rw[coeff_eq_zero_of_natDegree_lt small,←d] at g
   exact mul_ne_zero nz (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 f.un) yt)) g.symm
 · by_contra! high
   have g:=kill (x+C z*S.U^3).natDegree (by omega) (by omega)
   rw[coeff_eq_zero_of_natDegree_lt (show (S.U^2*y).natDegree<(x+C z*S.U^3).natDegree by omega),
     mul_zero] at g
   have nn:x+C z*S.U^3≠0:=by intro o;rw[o,natDegree_zero] at high;omega
   exact leadingCoeff_ne_zero.mpr nn g


private def sep64 (d:ℕ) : Prop := ∀ i:ℕ, d+32≤1024*i ∨ 1024*i+32≤d

private theorem priceAxis (u:Axis S 0 0 0 0 1024) (len:S.ℓ=256)
 {x:F[X]} (pk:Packed S 0 0 4 x) (dx:8≤x.natDegree)
 (lim:x.natDegree≤8192) (sep:x.natDegree<128 ∨ sep64 x.natDegree):
 Cut S 768:=by
 have nz:x≠0:=by intro n;rw[n,natDegree_zero] at dx;omega
 have a:Axis S 0 0 4 0 x.natDegree:=
  ⟨(flat S).1.raise (by decide),x,nz,by rw[zero_add],pk⟩
 rcases sep with small|big
 · apply grid u a (flat S) 1 1 0 7 2 _ (by decide) (by rw[len];decide)
   · rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
     dsimp only at eq
     have hj:j.val=0∨j.val=1:=by omega
     have hj':j'.val=0∨j'.val=1:=by omega
     rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
      simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
   · omega
   · decide
 apply grid u a (flat S) 142 1 0 31 254 _ (by decide) (by rw[len];decide)
 · rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   have s:=big (i.val-i'.val)
   have s':=big (i'.val-i.val)
   rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
    simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 · omega
 · decide

private theorem dyadic (xs:List BF64) (i:ℕ) (big:1024< i) (miss:¬2048∣i):
 (linear η xs).coeff i=0:=by
 by_contra ne
 obtain ⟨j,rfl⟩:=usv η xs i ne
 have b:11≤j:=by
  by_contra! hj
  interval_cases j <;>norm_num at big
 exact miss (pow_dvd_pow 2 b)

private theorem topSplit (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=1024) (z:F) (x:F[X]) (eq:x=S.J+C z*S.U^8) (big:1024<x.natDegree):
 2048∣x.natDegree:=by
 by_contra miss
 have nz:x≠0:=by intro w;rw[w,natDegree_zero] at big;omega
 apply leadingCoeff_ne_zero.mpr nz
 let i:=x.natDegree
 have d:p.natDegree< i:=by have:=f.top;omega
 have hd:(Lo*S.e^256).natDegree≤128:=by
  apply natDegree_mul_le.trans
  have ld:(Lo).natDegree=128:=udv η low6 7 ujt.1 ujt.2
  rw[ld,natDegree_pow,ed]
 have dy8:((Lo*S.e^256)^8).natDegree< i:=by rw[natDegree_pow];omega
 change x.coeff i=0
 rw[eq,coeff_add,coeff_C_mul,f.eu,f.len,show (8:ℕ)=2^3 from rfl,add_pow_char_pow _ _ 2,
    coeff_add,show (2^3:ℕ)=8 by decide,coeff_eq_zero_of_natDegree_lt dy8,←pow_mul,show (256*8:ℕ)=2^11 by decide,pure_coeff _ 11 _ miss,
    f.ej,eq_C_of_natDegree_eq_zero ed,mul_comm Hi,coeff_add,coeff_C_mul,
    dyadic η high6 i big miss,coeff_eq_zero_of_natDegree_lt d]
 ring

private def pivot:List BF64:=[elt 5149165486786560771,elt 9750926821521175300]

/-- Project to the coefficients of degrees 64 and 128. This projection
separates the square of the lower polynomial from the lower polynomial
itself, even after deletion of the coefficient of degree 256. -/
private theorem diagonal (u z w:F) (un:u≠0) (zn:z≠0) :
 ∃ l:F,64≤(C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256).natDegree ∧
   (C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256).natDegree<256:=by
 let y:=C u*Lo
 have yd:y.natDegree=128:=by
  rw[show y=C u*Lo from rfl,natDegree_C_mul un]
  exact udv η low6 7 ujt.1 ujt.2
 have d:(C z*y^2+C w*y).natDegree=256:=by
  have l:(C z*y^2).natDegree=256:=by rw[natDegree_C_mul zn,natDegree_pow,yd]
  have r:(C w*y).natDegree≤128:=(natDegree_C_mul_le ..).trans yd.le
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega),l]
 obtain ⟨l,_,e⟩:=cutTop _ (X^256) 256 d (natDegree_X_pow _) (by decide)
 refine ⟨l,?_,e⟩
 have a:readVec η 6 pivot Lo=0:=by
  rw[ui0,show dot 6 pivot low6=0 by decide +kernel,map_zero]
 have b:readVec η 6 pivot (Lo^2)=1:=by
  rw[show Lo^2=Lo^(2^1) from rfl,ujc,ui0,
    show dot 6 pivot (shift 1 low6)=1 by decide +kernel,map_one]
 have c:readVec η 6 pivot (X^256)=0:=by
  rw[←read_zero η 6 pivot]
  apply read_agree
  intro j hj jk
  have jk':j<8:=jk
  interval_cases j<;>norm_num[coeff_X_pow]
 by_contra! g
 have p0:readVec η 6 pivot (C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256)=0:=by
  rw[←read_zero η 6 pivot]
  apply read_agree
  intro j hj _
  have b0:64≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) hj
  rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
 rw[read_add,read_add,read_scale,read_scale,read_scale,mul_pow,←map_pow,read_scale,
    read_scale,a,b,c,mul_zero,mul_zero,mul_zero,mul_one,add_zero,add_zero] at p0
 exact mul_ne_zero zn (pow_ne_zero 2 un) p0

private theorem sixth (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=1024) (x:F[X]) (cx:Clean x) (z w:F) (nz:z≠0):
 let r:=x+C z*S.U^6+C w*S.U^5
 4160≤r.natDegree ∧ (r.natDegree≤4351 ∨ 256∣r.natDegree):=by
 let u:=(S.e.coeff 0)^256
 have un:u≠0:=by
  apply pow_ne_zero
  intro n;apply f.en;rw[eq_C_of_natDegree_eq_zero ed,n,C_0]
 let y:=C u*Lo
 have d:p.natDegree=4:=by have:=f.top;omega
 have pn:p≠0:=by intro n;rw[n,natDegree_zero] at d;omega
 have yd:y.natDegree=128:=by
  rw[show y=C u*Lo from rfl,natDegree_C_mul un]
  exact udv η low6 7 ujt.1 ujt.2
 have he:S.U=y+p^256:=by
  rw[f.eu,f.len,eq_C_of_natDegree_eq_zero ed,←map_pow,mul_comm Lo]
 have u4:S.U^4=y^4+p^1024:=by
  rw[he,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2,←pow_mul,show (256*2^2:ℕ)=1024 by decide]
 have u2:S.U^2=y^2+p^512:=by
  rw[he,add_pow_char _ _ 2,←pow_mul]
 obtain ⟨l,lo,hi⟩:=diagonal η u z w un nz
 let g:=C z*y^2+C w*y+C l*X^256
 change 64≤g.natDegree at lo
 change g.natDegree<256 at hi
 have gn:g≠0:=by intro n;rw[n,natDegree_zero] at lo;omega
 let main:=p^1024*g
 have dg:main.natDegree=4096+g.natDegree:=by
  unfold main;rw[natDegree_mul (pow_ne_zero _ pn) gn,natDegree_pow,d]
 have tr:(y^4*S.U^2).natDegree≤2560:=by
  apply natDegree_mul_le.trans
  rw[natDegree_pow,natDegree_pow,yd,dy]
 have sr:(y^4*S.U).natDegree≤1536:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow,yd,dy]
 let r:=x+C z*S.U^6+C w*S.U^5
 have f6:S.U^6=y^4*S.U^2+p^1024*y^2+(p^6)^(2^8):=by
  calc
   _ = S.U^4*S.U^2:=by ring
   _ = y^4*S.U^2+p^1024*S.U^2:=by rw[u4,add_mul]
   _ = _:=by rw[u2];ring
 have f5:S.U^5=y^4*S.U+p^1024*y+(p^5)^(2^8):=by
  calc
   _ = S.U^4*S.U:=by ring
   _ = y^4*S.U+p^1024*S.U:=by rw[u4,add_mul]
   _ = _:=by rw[he];ring
 have eq:r=x+C z*(y^4*S.U^2)+C w*(y^4*S.U)+main+
    C z*(p^6)^(2^8)+C w*(p^5)^(2^8)-C l*(p^4*X)^(2^8):=by
  unfold r main g
  rw[f6,f5,mul_pow (p^4) X]
  ring
 have keep (i:ℕ) (big:4160≤ i) (miss:¬256∣i):r.coeff i=main.coeff i:=by
  rw[eq]
  simp only [coeff_sub,coeff_add,coeff_C_mul,cx i (by omega) miss,
    coeff_eq_zero_of_natDegree_lt (show (y^4*S.U^2).natDegree< i by omega),
    coeff_eq_zero_of_natDegree_lt (show (y^4*S.U).natDegree< i by omega),
    pure_coeff (p^6) 8 i miss,pure_coeff (p^5) 8 i miss,pure_coeff (p^4*X) 8 i miss,
    mul_zero,add_zero,zero_add,sub_zero]
 have nz0:main≠0:=mul_ne_zero (pow_ne_zero _ pn) gn
 have large:main.natDegree≤r.natDegree:=by
  by_contra! n
  have e:=keep main.natDegree (by omega) (by omega)
  rw[coeff_eq_zero_of_natDegree_lt n] at e
  exact leadingCoeff_ne_zero.mpr nz0 e.symm
 refine ⟨le_trans (by omega : 4160≤main.natDegree) large,?_⟩
 by_cases b:r.natDegree≤4351
 · exact Or.inl b
 right
 by_contra miss
 have k:=keep r.natDegree (by omega) miss
 rw[coeff_eq_zero_of_natDegree_lt (show main.natDegree<r.natDegree by omega)] at k
 have rn:r≠0:=by intro n;rw[n,natDegree_zero] at b;omega
 exact leadingCoeff_ne_zero.mpr rn k

private theorem sixthPrice (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=1024) (u:Axis S 0 0 0 0 1024) (pu:Packed S 0 0 0 S.U)
 (x:F[X]) (cx:Clean x) (px:Packed S 0 0 4 x) (dx:x.natDegree=6144):
 Cut S 768:=by
 obtain ⟨z,nz,dd⟩:=cutTop x (S.U^6) 6144 dx (by rw[natDegree_pow,dy]) (by decide)
 let g:=x+C z*S.U^6
 have v:Packed S 0 0 0 (S.U^6):=pu.pow 6
 have pk:Packed S 0 0 4 g:=px.add ((v.scale z).raise (by decide))
 change g.natDegree<6144 at dd
 by_cases hit:g.natDegree=5120
 · obtain ⟨w,_,dw⟩:=cutTop g (S.U^5) 5120 hit (by rw[natDegree_pow,dy]) (by decide)
   have r:Packed S 0 0 0 (S.U^5):=pu.pow 5
   obtain ⟨lb,st⟩:=sixth η f ed dy x cx z w nz
   change 4160≤(g+C w*S.U^5).natDegree at lb
   change (g+C w*S.U^5).natDegree≤4351 ∨ 256∣(g+C w*S.U^5).natDegree at st
   apply priceAxis u f.len (pk.add ((r.scale w).raise (by decide))) (by omega) (by omega)
   right;intro i;omega
 have six:=sixth η f ed dy x cx z 0 nz
 simp only [map_zero,zero_mul,add_zero] at six
 change 4160≤g.natDegree ∧ (g.natDegree≤4351 ∨ 256∣g.natDegree) at six
 apply priceAxis u f.len pk (by omega) (by omega)
 right;intro i;omega

/-- With constant denominator and lower degree 1024, subtract powers of
the lower polynomial from the higher polynomial. At degree 6144 the
sixth power can leave a degree 5120 term, removed by the fifth power.
The two-coordinate projection controls the remainder in either case. -/
theorem price (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0) (dy:S.U.natDegree=1024):
 Cut S 768:=by
 obtain ⟨pj,cj,rj,pu,cu⟩:=basis η f ed dy
 have u:Axis S 0 0 0 0 1024:=⟨(flat S).1,S.U,f.un,dy,pu⟩
 have go (x:F[X]) (px:Packed S 0 0 4 x) (cx:Clean x) (rx:readVec η 3 vec x≠0)
   (k:ℕ) (hk:k≤3) (dx:x.natDegree=2^k*1024):
   ∃ z:F, ∃ y:F[X], y=x+C z*S.U^(2^k) ∧ Packed S 0 0 4 y ∧ Clean y ∧
     readVec η 3 vec y≠0 ∧ y.natDegree<2^k*1024:=by
  obtain ⟨z,_,dz⟩:=cutTop x (S.U^(2^k)) _ dx (by rw[natDegree_pow,dy]) (by positivity)
  obtain ⟨c,r⟩:=cu k hk
  have pk:Packed S 0 0 0 (S.U^(2^k)):=by simpa using pu.pow (2^k)
  refine ⟨z,_,rfl,px.add ((pk.scale z).raise (by decide)),cx.addScaled c z,?_,dz⟩
  rw[read_add,read_scale,r,mul_zero,add_zero];exact rx
 obtain ⟨a,x,eq,px,cx,rx,dx⟩:=go S.J pj cj rj 3 (by decide) (by rw[f.jd,ed];decide)
 have bx:x.natDegree≤1024 ∨ 2048∣x.natDegree:=by
  by_cases hi:1024<x.natDegree
  ·exact Or.inr (topSplit η f ed dy a x eq hi)
  exact Or.inl (by omega)
 by_cases six:x.natDegree=6144
 ·exact sixthPrice η f ed dy u pu x cx px six
 obtain ⟨y,py,cy,ry,iy⟩:∃ y:F[X],Packed S 0 0 4 y ∧ Clean y ∧
   readVec η 3 vec y≠0 ∧ y.natDegree<4096:=by
  by_cases d:x.natDegree=4096
  ·obtain ⟨_,y,_,py,cy,ry,dy'⟩:=go x px cx rx 2 (by decide) d
   exact ⟨y,py,cy,ry,dy'⟩
  exact ⟨x,px,cx,rx,by norm_num at dx;omega⟩
 have interval (q:F[X]) (c:Clean q):q.natDegree≤128 ∨ 256∣q.natDegree:=by
  by_cases b:128<q.natDegree
  ·exact Or.inr (c.multiple b)
  exact Or.inl (by omega)
 have hy:=interval y cy
 by_cases big:y.natDegree=3072
 · obtain ⟨z,l,r⟩:=cube η f ed dy y cy big
   have v:Packed S 0 0 0 (S.U^3):=pu.pow 3
   apply priceAxis u f.len (py.add ((v.scale z).raise (by decide))) (by omega) (by omega)
   right;intro i;omega
 by_cases mid:y.natDegree>2048
 ·apply priceAxis u f.len py (by omega) (by omega)
  right;intro i;omega
 obtain ⟨z,pz,cz,rz,iz⟩:∃ z:F[X],Packed S 0 0 4 z ∧ Clean z ∧
   readVec η 3 vec z≠0 ∧ z.natDegree<2048:=by
  by_cases d:y.natDegree=2048
  ·obtain ⟨_,z,_,pz,cz,rz,dz⟩:=go y py cy ry 1 (by decide) d
   exact ⟨z,pz,cz,rz,dz⟩
  exact ⟨y,py,cy,ry,by omega⟩
 have endcase (v:F[X]) (pv:Packed S 0 0 4 v) (cv:Clean v) (rv:readVec η 3 vec v≠0)
    (iv:v.natDegree<2048) (ne:v.natDegree≠1024):Cut S 768:=by
  have hv:=interval v cv
  apply priceAxis u f.len pv (lower η rv) (by omega)
  by_cases sm:v.natDegree<128
  ·exact Or.inl sm
  right;intro i;omega
 by_cases hit:z.natDegree=1024
 ·obtain ⟨_,v,_,pv,cv,rv,dv⟩:=go z pz cz rz 0 (by decide) hit
  exact endcase v pv cv rv (by norm_num at dv;omega) (by norm_num at dv;omega)
 exact endcase z pz cz rz iz hit
end
end ProximityPrize.SubmissionBinaryLower.ucG.uAYn
end
section
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace ut4
variable {F:Type} [Field F] [CharP F 2] {S:Source F}
variable {a b c P D:ℕ} {p q h l:F[X]}
private theorem plain (pk:Packed S a b c p) (e:S.e.natDegree=0) (en:S.e≠0):
  Packed S 0 0 c p:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro hc;apply en;rw[←hz,hc,map_zero]
 obtain ⟨W,dw,hw⟩:=pk
 refine ⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩
 intro R _ _ σ x y nil hJ hU he
 have v:=hw R σ x y nil hJ hU he
 rw[←hz,eval₂_C] at v
 rw[pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow,mul_assoc,←v,
  ←map_pow,←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ zn),map_one,one_mul]
private theorem axis (pk:Packed S 0 0 c p) {n:ℕ} (dn:p.natDegree=n) (pos:0<n):
  Axis S 0 0 c 0 n:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at dn;omega
 exact ⟨⟨1,one_ne_zero,natDegree_one,by simpa using (Packed.const S 1).raise (Nat.zero_le c)⟩,
     ⟨p,pn,by omega,pk⟩⟩
private theorem trim {n:ℕ} (nz:q.coeff n≠0) (p:F[X]):
  ∃ z:F,(p+C z*q).coeff n=0:=by
 exact ⟨-p.coeff n/q.coeff n,by rw[coeff_add,coeff_C_mul,div_mul_cancel₀ _ nz,add_neg_cancel]⟩
private theorem topHit {n:ℕ} (dn:p.natDegree=n) (pos:0<n):p.coeff n≠0:=by
 subst n
 apply leadingCoeff_ne_zero.mpr
 intro z
 rw[z,natDegree_zero] at pos
 omega
private theorem jbit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  (sp:Sparse h) {j:ℕ} (lo:p.natDegree<j) (ne:S.J.coeff j≠0):∃ k,j=2^k:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 rw[f.ej,←hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt lo,add_zero] at ne
 exact sp j (by omega) (left_ne_zero_of_mul ne)
private theorem ubit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  {i:ℕ} (pow:P=2^i) {j:ℕ} (lo:l.natDegree<j) (ne:S.U.coeff j≠0):P∣j:=by
 have lt:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,f.len,pow] at ne
 obtain ⟨k,hk,_⟩:=uiL _ _ _ ne
 exact ⟨k,by rw[pow,hk,Nat.mul_comm]⟩

private theorem winPower (t:ℕ) (lo:5≤t) (hi:t<9):32≤2^t ∧ 2^t<512:=
 ⟨Nat.pow_le_pow_right (by decide:0<2) lo,Nat.pow_lt_pow_right (by decide:1<2) hi⟩
private theorem vanished (k:ℕ) (hk:9≤k) (q:F[X]) (t:ℕ) (ht:5≤t) (tp:t<9):
 (q^(2^k)).coeff (2^t)=0:=by
 by_contra ne
 obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
 have hl:=winPower t ht tp
 have hk':512≤2^k:=Nat.pow_le_pow_right (by decide:0<2) hk
 have h:r≠0:=by intro z;rw[z,zero_mul] at hr;omega
 have:=Nat.le_mul_of_pos_left (2^k) (Nat.pos_of_ne_zero h)
 omega
variable (η:BF64 →+* F)
local notation "Hi" => linear η high7
local notation "Lo" => linear η low7
private def vec5:List BF64:=[elt 9959144423440614003,elt 6308273566375083937,elt 6097963848548429257,elt 4358875223550155960]
private theorem read5 (f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0) (d:p.natDegree≤8) :
 readVec η 5 vec5 (S.J^2)≠0 ∧ readVec η 5 vec5 S.J=0 ∧ readVec η 5 vec5 S.U=0 ∧ readVec η 5 vec5 (S.U^2)=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro h;apply f.en;rw[←hz,h,map_zero]
 have hh:readVec η 5 vec5 (Hi^(2^1))=1:=by
  rw[ujc,ui0,show dot 5 vec5 (shift 1 high7)=1 by decide +kernel,map_one]
 have hj:readVec η 5 vec5 Hi=0:=by
  rw[ui0,show dot 5 vec5 high7=0 by decide +kernel,map_zero]
 have hu:readVec η 5 vec5 Lo=0:=by
  rw[ui0,show dot 5 vec5 low7=0 by decide +kernel,map_zero]
 have small (q:F[X]) (h:q.natDegree<2^5) : readVec η 5 vec5 q=0:=by
  rw[←read_zero η 5 vec5]
  apply read_agree
  intro m hm _
  rw[coeff_eq_zero_of_natDegree_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hm)),coeff_zero]
 have away (k:ℕ) (hk:9≤k):readVec η 5 vec5 (p^(2^k))=0:=by
  rw[←read_zero η 5 vec5]
  apply read_agree
  intro m hm hm'
  change m<5+4 at hm'
  rw[vanished k hk p m (by omega) (by omega),coeff_zero]
 have js:S.J=C z*Hi+p:=by rw[f.ej,←hz,mul_comm]
 have us:S.U=C (z^512)*Lo+p^(2^9):=by rw[f.eu,←hz,f.len,map_pow,mul_comm Lo,show (2:ℕ)^9=512 by decide]
 refine ⟨?_,?_,?_,?_⟩
 ·rw[js,show (2:ℕ)=2^1 by decide,add_pow_char_pow _ _ 2,mul_pow,←map_pow,read_add,read_scale,hh,
    small _ (by rw[natDegree_pow];omega),add_zero,mul_one]
  exact pow_ne_zero _ zn
 ·rw[js,read_add,read_scale,hj,small _ (by omega),mul_zero,add_zero]
 ·rw[us,read_add,read_scale,hu,away 9 le_rfl,mul_zero,add_zero]
 ·have h2:readVec η 5 vec5 (Lo^(2^1))=0:=by
   rw[ujc,ui0,show dot 5 vec5 (shift 1 low7)=0 by decide +kernel,map_zero]
  change readVec η 5 vec5 (S.U^(2^1))=0
  rw[us,add_pow_char_pow _ _ 2,mul_pow,←map_pow,←pow_mul p,
   read_add,read_scale,h2,show (2:ℕ)^9*2^1=2^10 by decide,away 10 (by decide),mul_zero,add_zero]
private def vec6:List BF64:=[elt 3227057134488530523,elt 6552194486264937417,elt 3691073527086031813]
private theorem read6 (f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0) (d:p.natDegree≤16) :
 readVec η 6 vec6 (S.J^2)≠0 ∧ readVec η 6 vec6 S.J=0 ∧ readVec η 6 vec6 S.U=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro h;apply f.en;rw[←hz,h,map_zero]
 have hh:readVec η 6 vec6 (Hi^(2^1))=1:=by
  rw[ujc,ui0,show dot 6 vec6 (shift 1 high7)=1 by decide +kernel,map_one]
 have hj:readVec η 6 vec6 Hi=0:=by
  rw[ui0,show dot 6 vec6 high7=0 by decide +kernel,map_zero]
 have hu:readVec η 6 vec6 Lo=0:=by
  rw[ui0,show dot 6 vec6 low7=0 by decide +kernel,map_zero]
 have small (q:F[X]) (h:q.natDegree<2^6) : readVec η 6 vec6 q=0:=by
  rw[←read_zero η 6 vec6]
  apply read_agree
  intro m hm _
  rw[coeff_eq_zero_of_natDegree_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hm)),coeff_zero]
 have away (k:ℕ) (hk:9≤k):readVec η 6 vec6 (p^(2^k))=0:=by
  rw[←read_zero η 6 vec6]
  apply read_agree
  intro m hm hm'
  change m<6+3 at hm'
  rw[vanished k hk p m (by omega) (by omega),coeff_zero]
 have js:S.J=C z*Hi+p:=by rw[f.ej,←hz,mul_comm]
 have us:S.U=C (z^512)*Lo+p^(2^9):=by rw[f.eu,←hz,f.len,map_pow,mul_comm Lo,show (2:ℕ)^9=512 by decide]
 refine ⟨?_,?_,?_⟩
 ·rw[js,show (2:ℕ)=2^1 by decide,add_pow_char_pow _ _ 2,mul_pow,←map_pow,read_add,read_scale,hh,
    small _ (by rw[natDegree_pow];omega),add_zero,mul_one]
  exact pow_ne_zero _ zn
 ·rw[js,read_add,read_scale,hj,small _ (by omega),mul_zero,add_zero]
 ·rw[us,read_add,read_scale,hu,away 9 le_rfl,mul_zero,add_zero]

/-- Above the bottom eight binary places, both axes have only indices
    that are multiples of 512. This property survives cancellation. -/
private def Lattice (q:F[X]):Prop := ∀ j,256<j → q.coeff j≠0 → 512∣j
private theorem Lattice.mix (x:Lattice p) (y:Lattice q) (z:F):Lattice (p+C z*q):=by
 intro j lo nz
 by_cases e:p.coeff j=0
 ·rw[coeff_add,coeff_C_mul,e,zero_add] at nz
  exact y _ lo (right_ne_zero_of_mul nz)
 exact x _ lo e
private theorem Lattice.square (x:Lattice p) {j:ℕ} (lo:512<j) (nz:(p^2).coeff j≠0) :
  512∣j:=by
 obtain ⟨r,hr,nr⟩:=uiL p 1 j nz
 have := x r (by omega) nr
 omega
private theorem lattices (f:Frame S 512 4096 Hi Lo p) (e:S.e.natDegree=0) (d:p.natDegree≤16):
 Lattice S.J ∧ Lattice S.U:=by
 constructor
 ·intro j lo nz
  obtain ⟨k,hk⟩:=jbit f e (ueW η high7) (by omega) nz
  have le:9≤k:=by
   by_contra! lt
   have h:2^k≤256:=Nat.pow_le_pow_right (by decide:0<2) (show k≤8 by omega)
   omega
  rw[hk]
  exact pow_dvd_pow (2:ℕ) le
 intro j lo nz
 have ld:(Lo).natDegree≤256:=ujC η _ 8 (by decide)
 exact ubit f e (i:=9) (by decide) (by omega) nz
private theorem read_pos {i:ℕ} {v:List BF64} (y:readVec η i v p≠0):2^i≤p.natDegree:=by
 by_contra! bad
 apply y
 rw[←read_zero η i v]
 apply read_agree
 intro m hm _
 rw[coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le bad (Nat.pow_le_pow_right (by decide) ‹i≤m›)),coeff_zero]
private theorem smallCut (pk:Packed S 0 0 c p) (pos:c<p.natDegree)
 (M:ℕ) (hi:p.natDegree+c≤M) (len:S.ℓ=512) : Cut S M:=by
 apply grid (axis pk rfl (by omega)) (flat S) (flat S) 1 0 0 c 1 _ (by decide) (by omega)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have l:i.val=0∨i.val=1:=by omega
  have r:i'.val=0∨i'.val=1:=by omega
  rcases l with l|l <;> rcases r with r|r <;> simp only [l,r,zero_mul,one_mul,add_zero] at eq <;>
   ext<;>dsimp only<;>omega
 ·omega
 ·omega
private theorem uAze (u:Axis S 0 512 0 (512*0) 4096) {n:ℕ} (v:Axis S 0 0 16 0 n)
 (len:S.ℓ=512) (lo:1024<n) (hi:n<4096) (dv:512∣n) (ne:n≠2048)
 :Cut S 1084:=by
 have which:n=1536∨n=2560∨n=3072∨n=3584:=by omega
 rcases which with rfl|rfl|rfl|rfl
 ·apply grid u v (flat S) 74 7 0 510 492 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have eq1:8*i.val+3*j.val=8*i'.val+3*j'.val:=by omega
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
 ·apply grid u v (flat S) 76 7 0 509 505 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have eq1:8*i.val+5*j.val=8*i'.val+5*j'.val:=by omega
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
 ·apply grid u v (flat S) 127 3 0 1020 489 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have eq1:8*i.val+6*j.val=8*i'.val+6*j'.val:=by omega
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
 ·apply grid u v (flat S) 76 7 0 509 505 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have eq1:8*i.val+7*j.val=8*i'.val+7*j'.val:=by omega
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
private theorem uCMu (u:Axis S 0 0 16 0 4096) {n:ℕ} (v:Axis S 0 0 32 0 n)
 (len:S.ℓ=512) (lo:2840<n) (hi:n<8192) (dv:512∣n)
 (no:n≠4096):Cut S 2872:=by
 have which:n=3072∨n=3584∨n=4608∨n=5120∨n=5632∨n=6144∨n=6656∨n=7168∨n=7680:=by omega
 rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·apply grid u v (flat S) 1 1 0 511 3 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
 ·apply grid u v (flat S) 1 1 0 511 3 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
 ·apply grid u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
 ·apply grid u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
 ·apply grid u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
 ·apply grid u v (flat S) 2 2 0 1023 8 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
 ·apply grid u v (flat S) 4 2 0 511 11 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
 ·apply grid u v (flat S) 4 1 0 1023 9 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·decide
  ·decide
 ·apply grid u v (flat S) 5 2 0 511 14 _ (by decide) (by rw[len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·decide
  ·decide

private def Upper (p:F[X]):Prop:=∀ j,512<j → p.coeff j≠0 → 512∣j
private theorem Upper.mix (x:Upper p) (y:Lattice q) (z:F):Upper (p+C z*q):=by
 intro j lo nz
 by_cases e:p.coeff j=0
 ·rw[coeff_add,coeff_C_mul,e,zero_add] at nz
  exact y _ (by omega) (right_ne_zero_of_mul nz)
 exact x _ lo e
private theorem Upper.top (x:Upper p) (lo:512<p.natDegree):512∣p.natDegree:=
 x _ lo (topHit rfl (by omega))
private theorem Lattice.sq (x:Lattice p):Upper (p^2):=fun _ lo nz=>x.square lo nz
private theorem mix_bound {n:ℕ} (u:p.natDegree≤n) (v:q.natDegree≤n) (z:F) :
 (p+C z*q).natDegree≤n:=natDegree_add_le _ _ |>.trans (max_le u ((natDegree_C_mul_le _ _).trans v))
private theorem trim_bound {n:ℕ} (u:p.natDegree≤n) (v:q.natDegree≤n) (pos:0<n)
 {z:F} (eq:(p+C z*q).coeff n=0) : (p+C z*q).natDegree<n:=by
 have h:=mix_bound u v z
 exact lt_of_le_of_ne h (fun e=>topHit e pos eq)

private theorem cutSecond (f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0) (d:p.natDegree≤8)
 (ax:Axis S 0 512 0 (512*0) 4096) (jpk:Packed S 0 0 8 S.J)
 (z:F) (pk:Packed S 0 0 8 (S.J+C z*S.U))
 (deg:(S.J+C z*S.U).natDegree=2048):Cut S 1084:=by
 let W:=S.J+C z*S.U
 have dw:W.natDegree=2048:=deg
 have dj:S.J.natDegree=4096:=by rw[f.jd,e]
 obtain ⟨a,ha⟩:=trim (topHit dj (by decide)) (W^2)
 obtain ⟨b,hb⟩:=trim (topHit dw (by decide)) (W^2+C a*S.J)
 let V:=W^2+C a*S.J+C b*W
 have vp:Packed S 0 0 16 V:=((pk.pow 2).add ((jpk.scale a).raise (by decide))).add ((pk.scale b).raise (by decide))
 have vh:V.natDegree<4096:=by
  have s:(W^2).natDegree=4096:=by rw[natDegree_pow,dw]
  have h:=trim_bound s.le dj.le (by decide) ha
  exact mix_bound (show _≤4095 from Nat.le_of_lt_succ h) (show W.natDegree≤4095 by omega) b |>.trans_lt (by decide)
 obtain ⟨sq,dj0,du0,su⟩:=read5 η f e d
 have nw:readVec η 5 vec5 W=0:=by rw[show W=S.J+C z*S.U from rfl,read_add,read_scale,dj0,du0,mul_zero,zero_add]
 have nu:readVec η 5 vec5 (W^2)≠0:=by
  unfold W
  change readVec η 5 vec5 ((S.J+C z*S.U)^(2^1))≠0
  rw[add_pow_char_pow _ _ 2,mul_pow,←map_pow,read_add,read_scale,
   show (2:ℕ)^1=2 by decide,su,mul_zero,add_zero]
  exact sq
 have nv:readVec η 5 vec5 V≠0:=by
  unfold V
  rw[read_add,read_add,read_scale,read_scale,dj0,nw,mul_zero,mul_zero,add_zero,add_zero]
  exact nu
 have vl:32≤V.natDegree:=read_pos η nv
 obtain ⟨j,uy⟩:=lattices η f e (by omega)
 have wm:Lattice W:=j.mix uy z
 have vm:Upper V:=(wm.sq.mix j a).mix wm b
 by_cases low:V.natDegree≤1024
 ·exact smallCut vp (by omega) _ (by omega) f.len
 have dv:=vm.top (by omega)
 have ne:V.natDegree≠2048:=fun eq=>topHit eq (by decide) hb
 exact uAze ax (axis vp rfl (by omega)) f.len
   (by omega) vh dv ne

theorem uAsp (f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0) (dy:S.U.natDegree=4096):Cut S 1084:=by
 have dj:S.J.natDegree=4096:=by rw[f.jd,e]
 have d:p.natDegree≤8:=by have t:=f.top;omega
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=8) (by omega)
 have jpk:=plain pack e f.en
 have ax:=(f.axes e (T:=4096) (c:=8) (by omega) (by omega)).2
 obtain ⟨z,hz⟩:=trim (topHit dy (by decide)) S.J
 let W:=S.J+C z*S.U
 have pk:Packed S 0 0 8 W:=jpk.add (((plain pu e f.en).scale z).raise (by decide))
 have wh:W.natDegree<4096:=trim_bound dj.le dy.le (by decide) hz
 obtain ⟨sq,_,_,su⟩:=read5 η f e d
 have nu:readVec η 5 vec5 (W^2)≠0:=by
  change readVec η 5 vec5 ((S.J+C z*S.U)^(2^1))≠0
  rw[add_pow_char_pow _ _ 2,mul_pow,←map_pow,read_add,read_scale,
   show (2:ℕ)^1=2 by decide,su,mul_zero,add_zero]
  exact sq
 have wl:32≤(W^2).natDegree:=read_pos η nu
 rw[natDegree_pow] at wl
 by_cases low:W.natDegree≤1024
 ·exact smallCut pk (by omega) _ (by omega) f.len
 obtain ⟨j,uy⟩:=lattices η f e (by omega)
 have wm:Lattice W:=j.mix uy z
 have dv:512∣W.natDegree:=wm _ (by omega) (topHit rfl (by omega))
 by_cases eq:W.natDegree=2048
 ·exact cutSecond η f e d ax jpk z pk eq
 exact uAze ax (axis (pk.raise (show 8≤16 by decide)) rfl (by omega)) f.len
   (by omega) wh dv eq

theorem uAsq (f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0) (dy:S.U.natDegree=8192):Cut S 2872:=by
 have dj:S.J.natDegree=4096:=by rw[f.jd,e]
 have d:p.natDegree≤16:=by have t:=f.top;omega
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=16) (by omega)
 have jpk:=plain pack e f.en
 have ax:=axis jpk dj (by decide)
 obtain ⟨z,hz⟩:=trim (topHit dy (by decide)) (S.J^2)
 obtain ⟨a,ha⟩:=trim (topHit dj (by decide)) (S.J^2+C z*S.U)
 let V:=S.J^2+C z*S.U+C a*S.J
 have pk:Packed S 0 0 32 V:=((jpk.pow 2).add (((plain pu e f.en).scale z).raise (by decide))).add
  ((jpk.scale a).raise (by decide))
 have vh:V.natDegree<8192:=by
  have s:(S.J^2).natDegree=8192:=by rw[natDegree_pow,dj]
  have h:=trim_bound s.le dy.le (by decide) hz
  exact mix_bound (show _≤8191 from Nat.le_of_lt_succ h) (show S.J.natDegree≤8191 by omega) a |>.trans_lt (by decide)
 obtain ⟨sq,dj0,du0⟩:=read6 η f e d
 have nv:readVec η 6 vec6 V≠0:=by
  unfold V
  rw[read_add,read_add,read_scale,read_scale,dj0,du0,mul_zero,mul_zero,add_zero,add_zero]
  exact sq
 have vl:64≤V.natDegree:=read_pos η nv
 by_cases low:V.natDegree≤2840
 ·exact smallCut pk (by omega) _ (by omega) f.len
 obtain ⟨j,uy⟩:=lattices η f e d
 have vm:Upper V:=(j.sq.mix uy z).mix j a
 have ne:V.natDegree≠4096:=fun eq=>topHit eq (by decide) ha
 exact uCMu ax (axis pk rfl (by omega)) f.len (by omega) vh (vm.top (by omega)) ne
private def uASR:uk4.Certificate 6 3 high7:=
 ⟨[elt 16521101737638755413,elt 2422357957737611825,elt 2990545450162614354],
  [elt 522772852359635064,elt 14325103950853898170,elt 11365852732186767204],by decide,by decide,by decide +kernel,by decide +kernel⟩


theorem across (f:Frame S 512 4096 Hi Lo p)
  (lo:1536<S.U.natDegree) (hi:S.U.natDegree≤8192):
  Cut S ((2*S.U.natDegree+400)/5):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 by_cases ep:0<S.e.natDegree
 ·have hd:(linear η high7).natDegree=4096:=udv η high7 12 (by decide) (by decide +kernel)
  exact Frame.uv6 η uASR f hd ep 7 63 16 176 512 _
   (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
 have e:S.e.natDegree=0:=by omega
 by_cases d4:p.natDegree=4
 ·by_cases miss:p.coeff 3=0
  ·exact unL.relax (utN.rank74 η f e d4.le miss) (by omega)
  exact unL.relax (u1Z.cut74 η f e d4 miss) (by omega)
 by_cases d8:p.natDegree=8
 ·exact unL.relax (uAsp η f e (by omega)) (by omega)
 by_cases d16:p.natDegree=16
 ·exact unL.relax (uAsq η f e (by omega)) (by omega)
 by_cases d5:p.natDegree=5
 ·obtain ⟨u,v⟩:=f.axes e (T:=2560) (c:=5) (by omega) (by omega)
  apply grid u v (flat S) 3 6 0 511 27 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d6:p.natDegree=6
 ·obtain ⟨u,v⟩:=f.axes e (T:=3072) (c:=6) (by omega) (by omega)
  apply grid u v (flat S) 6 3 0 1023 27 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d7:p.natDegree=7
 ·obtain ⟨u,v⟩:=f.axes e (T:=3584) (c:=7) (by omega) (by omega)
  apply grid u v (flat S) 3 4 0 511 19 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d9:p.natDegree=9
 ·obtain ⟨u,v⟩:=f.axes e (T:=4608) (c:=9) (by omega) (by omega)
  apply grid u v (flat S) 3 3 0 511 15 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d10:p.natDegree=10
 ·obtain ⟨u,v⟩:=f.axes e (T:=5120) (c:=10) (by omega) (by omega)
  apply grid u v (flat S) 3 3 0 1023 15 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d11:p.natDegree=11
 ·obtain ⟨u,v⟩:=f.axes e (T:=5632) (c:=11) (by omega) (by omega)
  apply grid u v (flat S) 3 2 0 511 11 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d12:p.natDegree=12
 ·obtain ⟨u,v⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
  apply grid u v (flat S) 2 4 0 2047 14 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d13:p.natDegree=13
 ·obtain ⟨u,v⟩:=f.axes e (T:=6656) (c:=13) (by omega) (by omega)
  apply grid u v (flat S) 3 2 0 511 11 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d14:p.natDegree=14
 ·obtain ⟨u,v⟩:=f.axes e (T:=7168) (c:=14) (by omega) (by omega)
  apply grid u v (flat S) 3 1 0 1023 7 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d15:p.natDegree=15
 ·obtain ⟨u,v⟩:=f.axes e (T:=7680) (c:=15) (by omega) (by omega)
  apply grid u v (flat S) 3 1 0 511 7 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 omega

theorem pole70 (f:Frame S 512 4096 Hi Lo p) (ep:0<S.e.natDegree)
  (M c n r:ℕ) (cc:max S.e.natDegree p.natDegree≤c) (rp:0<r) (rl:r≤512)
  (high:28735+n*S.U.natDegree<(M+1)*r) (size:(7*c+64)*r<(n+1)*512):Cut S M:=by
 have hd:(linear η high7).natDegree=4096:=udv η high7 12 (by decide) (by decide +kernel)
 exact Frame.uv6 η uASR f hd ep 7 63 c n r M
   (by decide) (by decide) cc rp rl high (by omega)
theorem span70 (f:Frame S 512 4096 Hi Lo p)
  (lo:2304≤S.U.natDegree) (hi:S.U.natDegree≤7680):
  Cut S ((S.U.natDegree-(if S.U.natDegree≤3840 then 1370 else 1460))/2):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have tip:(if S.U.natDegree≤3840 then 1370 else 1460 : ℕ)≤1460 ∧ (3840<S.U.natDegree ∨ (if S.U.natDegree≤3840 then 1370 else 1460 : ℕ)=1370):=by split <;> omega
 by_cases ep:0<S.e.natDegree
 ·by_cases c4:S.U.natDegree≤2304
  ·exact pole70 η f ep _ 4 90 506 (by omega) (by decide) (by decide) (by omega) (by decide)
  by_cases c5:S.U.natDegree≤2816
  ·exact pole70 η f ep _ 5 99 512 (by omega) (by decide) (by decide) (by omega) (by decide)
  by_cases c6:S.U.natDegree≤3840
  ·exact pole70 η f ep _ 7 113 512 (by omega) (by decide) (by decide) (by omega) (by decide)
  by_cases c11:S.U.natDegree≤5888
  ·exact pole70 η f ep _ 11 141 512 (by omega) (by decide) (by decide) (by omega) (by decide)
  exact pole70 η f ep _ 15 169 512 (by omega) (by decide) (by decide) (by omega) (by decide)
 have e:S.e.natDegree=0:=by omega
 by_cases d5:p.natDegree=5
 ·exact unL.relax (f.uAzf e (by omega)) (by omega)
 by_cases d6:p.natDegree=6
 ·exact unL.relax (u1Z.uBj6 η f e (by omega)) (by omega)
 by_cases d7:p.natDegree=7
 ·exact unL.relax (f.uAzg e (by omega)) (by omega)
 by_cases d8:p.natDegree=8
 ·exact unL.relax (uAsp η f e (by omega)) (by omega)
 by_cases d9:p.natDegree=9
 ·exact unL.relax (f.uCM1 e (by omega)) (by omega)
 by_cases d10:p.natDegree=10
 ·exact unL.relax (f.uCMw e (by omega)) (by omega)
 by_cases d11:p.natDegree=11
 ·exact unL.relax (f.uCMx e (by omega)) (by omega)
 by_cases d12:p.natDegree=12
 ·exact unL.relax (f.uCMy e (by omega)) (by omega)
 by_cases d13:p.natDegree=13
 ·exact unL.relax (f.uAg4 e (by omega)) (by omega)
 by_cases d14:p.natDegree=14
 ·exact unL.relax (f.uAg5 e (by omega)) (by omega)
 by_cases d15:p.natDegree=15
 ·exact unL.relax (f.uAg6 e (by omega)) (by omega)
 omega
end ut4
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
end
