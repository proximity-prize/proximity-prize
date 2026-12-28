import ProximityPrize.SubmissionBinaryLower.BinPack38
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uASU
  (flat71:∀ {S:Source K} {a:K[X]}, Frame S 128 16384 (linear emb high5) (linear emb low5) a →
    S.e.natDegree=0 → S.U.natDegree=2048 → Cut S 1800 ∨ S.J.derivative.natDegree=0)
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  ((2^j:ℕ):ℤ)=32 → (U.natDegree:ℤ)=2048 → (B.den.natDegree:ℤ)=0 →
  Mass (A.secondG B) U sites≤1800 ∨ (∑ x∈sites,uf0 j J x)≤0:=by
 intro U hj hy hz
 have hp:j=5:=Nat.pow_right_injective (by decide:2>(1:ℕ))
    (show (2:ℕ)^j=2^5 by norm_num;omega)
 subst j
 obtain ⟨S,a,f,ej,_,dy,sep,dz,bound⟩:=uAHP A B 5 J e Jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 rcases flat71 f (by omega) (by omega) with cut|deg
 ·left
  exact bound 1800 (f.witness cut)
 right
 rw[ej] at deg
 have he:e.natDegree=0:=by rw[ed,natDegree_pow] at hz;omega
 have dd:(J*e).derivative.natDegree=0:=by
  rw[eq_C_of_natDegree_eq_zero he,derivative_mul,derivative_C,mul_zero,add_zero]
  have h:=natDegree_mul_le (p:=J.derivative) (q:=C (e.coeff 0))
  rw[deg,natDegree_C] at h
  exact Nat.eq_zero_of_le_zero h
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have J0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have e0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[← Polynomial.map_mul,derivative_map]
 have nz:(J.map jK*e.map jK).derivative≠0:=by
  rw[diff]; exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have hmass:=uAd5 (J.map jK) (e.map jK) J0 e0 nz sites
 rw[diff,natDegree_map_eq_of_injective hjK,dd,Nat.cast_zero] at hmass
 unfold uf0
 rw[← Finset.mul_sum]
 exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hmass
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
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
private def vec:List BF64:=[elt 10791671675667486613,elt 15333871742774600047,
 elt 4559076489600499328,elt 13685908500578007561]

/-- Detect the high part on the four coordinates 16 through 128. -/
private theorem readHigh:readVec η 4 vec Hi=1:=by
 rw[ui0,show dot 4 vec high6=1 by decide +kernel,map_one]
private theorem readLow (k:ℕ) (hk:k≤2):readVec η 4 vec (Lo^(2^k))=0:=by
 rw[ujc,ui0]
 have z:dot 4 vec (shift k low6)=0:=by interval_cases k<;>decide +kernel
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
 (dy:S.U.natDegree=2048) :
 Packed S 0 0 8 S.J ∧ Clean S.J ∧ readVec η 4 vec S.J≠0 ∧
 Packed S 0 0 0 S.U ∧
 (∀ k:ℕ,k≤2 → Clean (S.U^(2^k)) ∧ readVec η 4 vec (S.U^(2^k))=0) :=by
 have h:=f.top
 have pd:p.natDegree≤8:=by omega
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤8:=by omega
 obtain ⟨pj,_,pu,_⟩:=f.pack cc
 refine ⟨normalise pj ed f.en,?_,?_,normalise pu ed f.en,?_⟩
 · intro i hi ni
   rw[f.ej,eq_C_of_natDegree_eq_zero ed,mul_comm,coeff_add,coeff_C_mul,
     cleanLinear η high6 i hi ni,coeff_eq_zero_of_natDegree_lt (show p.natDegree< i by omega),mul_zero,zero_add]
 · have small:readVec η 4 vec p=0:=by
    rw[←read_zero η 4 vec]
    apply read_agree
    intro j lo hi
    have b:16≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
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
   ·rw[read_add,read_scale,readLow η k hk,mul_zero,zero_add,←read_zero η 4 vec]
    apply read_agree
    intro j lo hi
    have h:j<8:=hi
    rw[coeff_zero,pure_coeff _ 8 _ (by interval_cases j<;>decide)]

private theorem lower {q:F[X]} (r:readVec η 4 vec q≠0):16≤q.natDegree:=by
 by_contra! h
 apply r
 rw[←read_zero η 4 vec]
 apply read_agree
 intro j lo hi
 have b:16≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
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

private theorem cube (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0) (dy:S.U.natDegree=2048)
 (x:F[X]) (cx:Clean x) (dx:x.natDegree=6144):
 ∃ z:F,4224≤(x+C z*S.U^3).natDegree ∧ (x+C z*S.U^3).natDegree≤5888:=by
 obtain ⟨z,nz,dz⟩:=cutTop x (S.U^3) 6144 dx (by rw[natDegree_pow,dy]) (by decide)
 let y:=Lo*S.e^256
 have yl:y.natDegree=128:=by
  have dl:(Lo).natDegree=128:=udv η low6 7 ujt.1 ujt.2
  have ln:Lo≠0:=by intro h;rw[h,natDegree_zero] at dl;omega
  unfold y
  rw[natDegree_mul ln (pow_ne_zero _ f.en),natDegree_pow,ed,dl]
 have yt:y≠0:=by intro h;rw[h,natDegree_zero] at yl;omega
 have d:(S.U^2*y).natDegree=4224:=by
  rw[natDegree_mul (pow_ne_zero _ f.un) yt,natDegree_pow,dy,yl]
 have dc:(y^2*p^256).natDegree≤2304:=by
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
 have kill (i:ℕ) (hi:4224≤ i) (ni:¬256∣i):
   (x+C z*S.U^3).coeff i=z*(S.U^2*y).coeff i:=by
  rw[coeff_add,coeff_C_mul,cub,coeff_add,coeff_add,cx i (by omega) ni,
   coeff_eq_zero_of_natDegree_lt (show (y^2*p^256).natDegree< i by omega),
   pure_coeff _ 8 _ ni,add_zero,add_zero,zero_add]
 refine ⟨z,?_,?_⟩
 · by_contra! small
   have g:=kill 4224 le_rfl (by decide)
   rw[coeff_eq_zero_of_natDegree_lt small,←d] at g
   exact mul_ne_zero nz (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 f.un) yt)) g.symm
 · by_contra! high
   have g:=kill (x+C z*S.U^3).natDegree (by omega) (by omega)
   rw[coeff_eq_zero_of_natDegree_lt (show (S.U^2*y).natDegree<(x+C z*S.U^3).natDegree by omega),
     mul_zero] at g
   have nn:x+C z*S.U^3≠0:=by intro o;rw[o,natDegree_zero] at high;omega
   exact leadingCoeff_ne_zero.mpr nn g

private theorem priceAxis (u:Axis S 0 0 0 0 2048) (len:S.ℓ=256)
 {x:F[X]} (pk:Packed S 0 0 8 x) (dx:16≤x.natDegree)
 (sep:x.natDegree≤1920 ∨ 2176≤x.natDegree ∧ x.natDegree≤3968 ∨
   4224≤x.natDegree ∧ x.natDegree≤6016 ∨ 6272≤x.natDegree ∧ x.natDegree≤7936):
 Cut S 1112:=by
 have nz:x≠0:=by intro n;rw[n,natDegree_zero] at dx;omega
 have a:Axis S 0 0 8 0 x.natDegree:=
  ⟨(flat S).1.raise (by decide),x,nz,by rw[zero_add],pk⟩
 by_cases small:x.natDegree<128
 · apply grid u a (flat S) 1 1 0 15 2 _ (by decide) (by rw[len];decide)
   · rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
     dsimp only at eq
     have hj:j.val=0∨j.val=1:=by omega
     have hj':j'.val=0∨j'.val=1:=by omega
     rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
      simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
   · omega
   · decide
 apply grid u a (flat S) 133 1 0 127 252 _ (by decide) (by rw[len];decide)
 · rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
    simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 · omega
 · decide


/-- When the reduced denominator is constant and the lower polynomial has
degree 2048, use its first, second and fourth powers to move the second
axis away from the 2048-spaced degree progression. The exceptional 6144
step needs the third power, whose term of degree 4224 is nonzero. -/
theorem price (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0) (dy:S.U.natDegree=2048):
 Cut S 1112:=by
 obtain ⟨pj,cj,rj,pu,cu⟩:=basis η f ed dy
 have u:Axis S 0 0 0 0 2048:=⟨(flat S).1,S.U,f.un,dy,pu⟩
 have go (x:F[X]) (px:Packed S 0 0 8 x) (cx:Clean x) (rx:readVec η 4 vec x≠0)
   (k:ℕ) (hk:k≤2) (dx:x.natDegree=2^k*2048):
   ∃ y:F[X],Packed S 0 0 8 y ∧ Clean y ∧ readVec η 4 vec y≠0 ∧ y.natDegree<2^k*2048:=by
  obtain ⟨z,_,dz⟩:=cutTop x (S.U^(2^k)) _ dx (by rw[natDegree_pow,dy]) (by positivity)
  obtain ⟨c,r⟩:=cu k hk
  have pk:Packed S 0 0 0 (S.U^(2^k)):=by simpa using pu.pow (2^k)
  refine ⟨_,px.add ((pk.scale z).raise (by decide)),cx.addScaled c z,?_,dz⟩
  rw[read_add,read_scale,r,mul_zero,add_zero];exact rx
 obtain ⟨x,px,cx,rx,dx⟩:=go S.J pj cj rj 2 (by decide) (by rw[f.jd,ed];decide)
 have interval (y:F[X]) (c:Clean y) : y.natDegree≤128 ∨ 256∣y.natDegree:=by
  by_cases b:128<y.natDegree
  ·exact Or.inr (c.multiple b)
  exact Or.inl (by omega)
 have ix:=interval x cx
 by_cases big:x.natDegree=6144
 · obtain ⟨z,l,r⟩:=cube η f ed dy x cx big
   have v:Packed S 0 0 0 (S.U^3):=pu.pow 3
   exact priceAxis u f.len (px.add ((v.scale z).raise (by decide))) (by omega) (by omega)
 by_cases top:x.natDegree>4096
 · exact priceAxis u f.len px (by omega) (by omega)
 obtain ⟨y,py,cy,ry,dy'⟩:∃ y:F[X],Packed S 0 0 8 y ∧ Clean y ∧ readVec η 4 vec y≠0 ∧ y.natDegree<4096:=by
  by_cases d:x.natDegree=4096
  ·exact go x px cx rx 1 (by decide) d
  exact ⟨x,px,cx,rx,by omega⟩
 have iy:=interval y cy
 by_cases lo:y.natDegree=2048
 · obtain ⟨z,pz,cz,rz,dz⟩:=go y py cy ry 0 (by decide) lo
   have iz:=interval z cz
   exact priceAxis u f.len pz (lower η rz) (by omega)
 exact priceAxis u f.len py (lower η ry) (by omega)
end
end ProximityPrize.SubmissionBinaryLower.ucG.uAYm
end EarlierProof
end
