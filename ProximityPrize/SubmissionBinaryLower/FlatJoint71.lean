import ProximityPrize.SubmissionBinaryLower.Layer74
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "jK" =>(algebraMap K L)
local notation "emb" =>(algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem VZ7
  (flat71:∀ {S:Source K} {a:K[X]},Frame S 128 16384 (linear emb high5) (linear emb low5) a->
    S.e.natDegree=0->S.U.natDegree=2048->Cut S 1800\/S.J.derivative.natDegree=0)
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  ((2^j:ℕ):ℤ)=32->(U.natDegree:ℤ)=2048->(B.den.natDegree:ℤ)=0->
  Mass (A.secondG B) U sites<=1800\/(∑ x∈sites,uf0 j J x)<=0:=by
 intro U hj hy hz
 have hp:j=5:=Nat.pow_right_injective (by decide:2>(1:ℕ))
    (show (2:ℕ)^j=2^5 by norm_num;omega)
 subst j
 obtain ⟨S,a,f,ej,_,dy,sep,dz,bound⟩:=uAHP A B 5 J e Jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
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
  rw[<- Polynomial.map_mul,derivative_map]
 have nz:(J.map jK*e.map jK).derivative≠0:=by
  rw[diff];exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have hmass:=uAd5 (J.map jK) (e.map jK) J0 e0 nz sites
 rw[diff,natDegree_map_eq_of_injective hjK,dd,Nat.cast_zero] at hmass
 unfold uf0
 rw[<- Finset.mul_sum]
 exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hmass
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
section
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace uADG
variable {F:Type} [Field F] [CharP F 2] {S:Source F}
variable {a b c P D:ℕ} {p q h l:F[X]}
private theorem plain (pk:Packed S a b c p) (e:S.e.natDegree=0) (en:S.e≠0):
  Packed S 0 0 c p:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro hc;apply en;rw[<-hz,hc,map_zero]
 obtain ⟨W,dw,hw⟩:=pk
 refine ⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩
 intro R _ _ σ x y nil hJ hU he
 have v:=hw R σ x y nil hJ hU he
 rw[<-hz,eval₂_C] at v
 rw[pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow,mul_assoc,<-v,
  <-map_pow,<-mul_assoc,<-map_mul,inv_mul_cancel₀ (pow_ne_zero _ zn),map_one,one_mul]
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
 rw[f.ej,<-hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt lo,add_zero] at ne
 exact sp j (by omega) (left_ne_zero_of_mul ne)
private theorem ubit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  {i:ℕ} (pow:P=2^i) {j:ℕ} (lo:l.natDegree<j) (ne:S.U.coeff j≠0):P∣j:=by
 have lt:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,f.len,pow] at ne
 obtain ⟨k,hk,_⟩:=uiL _ _ _ ne
 exact ⟨k,by rw[pow,hk,Nat.mul_comm]⟩
private theorem mix_bound {n:ℕ} (u:p.natDegree<=n) (v:q.natDegree<=n) (z:F):
 (p+C z*q).natDegree<=n:=natDegree_add_le _ _ |>.trans (max_le u ((natDegree_C_mul_le _ _).trans v))
private theorem trim_bound {n:ℕ} (u:p.natDegree<=n) (v:q.natDegree<=n) (pos:0<n)
 {z:F} (eq:(p+C z*q).coeff n=0):(p+C z*q).natDegree<n:=by
 have h:=mix_bound u v z
 exact lt_of_le_of_ne h (fun e=>topHit e pos eq)
private def Latt (d:ℕ) (p:F[X]):= ∀ j,d<j->p.coeff j≠0->128∣j
private theorem Latt.mix {d:ℕ} (x:Latt d p) (y:Latt d q) (z:F):Latt d (p+C z*q):=by
 intro j lo nz
 by_cases a:p.coeff j=0
 ·rw[coeff_add,coeff_C_mul,a,zero_add] at nz
  exact y _ lo (right_ne_zero_of_mul nz)
 exact x _ lo a
private theorem Latt.force {d:ℕ} (x:Latt d p) (lo:d<p.natDegree):128∣p.natDegree:=
 x _ lo (topHit rfl (by omega))
private theorem Latt.prod {a b c d t:ℕ} (u:Latt a p) (v:Latt b q)
 (du:p.natDegree<=c) (dv:q.natDegree<=d) (x:a+d<=t) (y:b+c<=t):Latt t (p*q):=by
 intro j lj nz
 by_contra bad
 apply nz
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 rintro ⟨i,k⟩ hk
 have ij:i+k=j:=Finset.mem_antidiagonal.mp hk
 by_cases a0:p.coeff i=0
 ·simp[a0]
 by_cases b0:q.coeff k=0
 ·simp[b0]
 have ai:i<=p.natDegree:=le_of_not_gt fun h=>a0 (coeff_eq_zero_of_natDegree_lt h)
 have bk:k<=q.natDegree:=le_of_not_gt fun h=>b0 (coeff_eq_zero_of_natDegree_lt h)
 have aa:=u i (by omega) a0
 have bb:=v k (by omega) b0
 omega
private theorem edge {a c d b:ℕ} (u:Latt a p) (v:Latt b q)
 (dp:p.natDegree=c) (dq:q.natDegree<=d) (nz:q.coeff b≠0)
 (bc:¬128∣b) (bound:a+d<c+b):(p*q).coeff (c+b)≠0:=by
 have cc:=u c (by have:b<=q.natDegree:=le_of_not_gt fun h=>nz (coeff_eq_zero_of_natDegree_lt h);omega)
   (topHit dp (by have:b<=q.natDegree:=le_of_not_gt fun h=>nz (coeff_eq_zero_of_natDegree_lt h);omega))
 rw[coeff_mul,Finset.sum_eq_single (c,b)]
 ·exact mul_ne_zero (topHit dp (by have:b<=q.natDegree:=le_of_not_gt fun h=>nz (coeff_eq_zero_of_natDegree_lt h);omega)) nz
 ·rintro ⟨i,k⟩ hk ne
  have ij:i+k=c+b:=Finset.mem_antidiagonal.mp hk
  by_cases a0:p.coeff i=0
  ·simp[a0]
  by_cases b0:q.coeff k=0
  ·simp[b0]
  have ai:i<=p.natDegree:=le_of_not_gt fun h=>a0 (coeff_eq_zero_of_natDegree_lt h)
  have bk:k<=q.natDegree:=le_of_not_gt fun h=>b0 (coeff_eq_zero_of_natDegree_lt h)
  have ic:i≠c:=fun e=>ne (Prod.ext e (show k=b by omega))
  have aa:=u i (by omega) a0
  have bb:=v k (by omega) b0
  omega
 ·intro bad
  exact (bad (Finset.mem_antidiagonal.mpr rfl)).elim
private theorem qvi {q:F[X]} (pk:Packed S 0 0 16 q) (uy:Axis S 0 0 0 0 2048)
 (len:S.ℓ=128) (hi:q.natDegree<=16384) (mul:32∣q.natDegree) (miss:¬2048∣q.natDegree):
 Cut S 1800:=by
 apply grid (axis pk rfl (by omega)) uy (flat S) 1 96 0 31 128 _ (by decide) (by omega)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:i.val=0\/i.val=1:=by omega
  have b:i'.val=0\/i'.val=1:=by omega
  rcases a with a|a <;>rcases b with b|b <;>rw[a,b] at eq <;>
    simp only [zero_mul,one_mul,mul_zero] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private def Good (S:Source F) (R:F[X]):Prop:=
 Packed S 0 0 16 R/\Latt 64 R/\Universal S 1 R/\∃ c:F,R.derivative=S.J.derivative+C c
private structure Basis (S:Source F):Prop where
 du:S.U.natDegree=2048
 len:S.ℓ=128
 pk:Packed S 0 0 0 S.U
 lat:∀k:ℕ,Latt 64 (S.U^(2^k))
 dc:∃ c:F,S.U.derivative=C c
 u64:S.U.coeff 64≠0
 short:∀ k i:ℕ,32< i->i<64->(S.U^(2^k)).coeff i=0
 det:(S.U^2).coeff 32*S.U.coeff 64≠(S.U^2).coeff 64*S.U.coeff 32
private theorem basis (η:BF64→+* F)
 (f:Frame S 128 16384 (linear η high5) (linear η low5) p)
 (e:S.e.natDegree=0) (y:S.U.natDegree=2048):Good S S.J/\Basis S:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=16:=by omega
 obtain ⟨pj,_,pu,_⟩:=f.pack cc
 let u:=S.e.coeff 0
 have eu:S.e=C u:=eq_C_of_natDegree_eq_zero e
 have un:u≠0:=by intro z;exact f.en (by rw[eu,z,map_zero])
 have form (k:ℕ):S.U^(2^k)=C ((u^128)^(2^k))*linear η (shift k low5)+(p^(2^k))^(2^7):=by
  rw[<-ujc,f.eu,f.len,eu,<-map_pow (C:F→+* F[X]) u 128,mul_comm (linear η low5),
    add_pow_char_pow _ _ 2,mul_pow,<-map_pow (C:F→+* F[X]) (u^128),<-pow_mul p 128,<-pow_mul p (2^k),Nat.mul_comm 128]
  try rfl
 have co (k j:ℕ) (js:j<7):(S.U^(2^k)).coeff (2^j) =
     (u^128)^(2^k)*η (atIndex (shift k low5) j):=by
  rw[form k,coeff_add,coeff_C_mul,uek,pure_coeff _ 7 _ (by interval_cases j<;>decide),add_zero]
 have div (r i:ℕ) (hr:64< i) (eq:i=2^r):128∣i:=by
  have big:7<=r:=by by_contra! small;interval_cases r <;>norm_num at eq <;>omega
  rw[eq]
  exact pow_dvd_pow 2 big
 refine ⟨⟨plain pj e f.en,?_,?_,0,by simp⟩,⟨y,f.len,plain pu e f.en,?_,?_,?_,?_,?_⟩⟩
 ·intro i hi nz
  obtain ⟨r,eq⟩:=jbit f e (ueW η high5) (by omega) nz
  exact div r i hi eq
 ·intro R _ _ σ x y nil hJ _ _
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hJ
 ·intro k i hi nz
  by_contra bad
  rw[form k,coeff_add,coeff_C_mul,pure_coeff _ 7 i bad,add_zero] at nz
  obtain ⟨r,eq⟩:=usv η (shift k low5) i (right_ne_zero_of_mul nz)
  exact bad (div r i hi eq)
 ·refine ⟨u^128*η (atIndex low5 0),?_⟩
  have der (xs:List BF64):derivative (linear η xs)=C (η (atIndex xs 0)):=by
   cases xs with
   | nil=>simp [linear,ucw.leval,atIndex]
   | cons a as=>
    rw[uAA7,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
    rw[CharP.cast_eq_zero (R:=F[X]) 2];simp [atIndex]
  rw[f.eu,f.len,eu,<-map_pow (C:F→+* F[X]) u 128,mul_comm (linear η low5),derivative_add,derivative_C_mul,der,derivative_pow,map_mul]
  have z:(128:F)=0:=by
   rw[show (128:F)=2*64 by norm_num,CharTwo.two_eq_zero,zero_mul]
  norm_num;exact Or.inl (Or.inl z)
 ·have h:=co 0 6 (by decide)
  rw[pow_zero,pow_one,pow_one] at h
  change S.U.coeff 64 = u^128*η (atIndex low5 6) at h
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ un) ((map_ne_zero η).mpr unQ.2)
 ·intro k i lo hi
  rw[form k,coeff_add,coeff_C_mul,pure_coeff _ 7 i (by norm_num;omega),add_zero]
  have a:(linear η (shift k low5)).coeff i=0:=by
   by_contra ne
   obtain ⟨r,eq⟩:=usv η _ i ne
   by_cases s:r<6
   ·interval_cases r<;>norm_num at eq<;>omega
   have:=Nat.pow_le_pow_right (by decide:0<2) (show 6<=r by omega)
   omega
  rw[a,mul_zero]
 ·have h0:=co 0 5 (by decide)
  have h1:=co 0 6 (by decide)
  have h2:=co 1 5 (by decide)
  have h3:=co 1 6 (by decide)
  simp only [pow_zero,pow_one] at h0 h1 h2 h3
  change (S.U^2).coeff (2^5)*S.U.coeff (2^6)≠(S.U^2).coeff (2^6)*S.U.coeff (2^5)
  rw[h0,h1,h2,h3,mul_mul_mul_comm ((u^128)^2),mul_mul_mul_comm ((u^128)^2) (η (atIndex (shift 1 low5) 6)),
    <-map_mul,<-map_mul]
  apply mt (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 128 un)) (pow_ne_zero 128 un)))
  exact fun eq=>(show atIndex (shift 1 low5) 5 * atIndex (shift 0 low5) 6 ≠
    atIndex (shift 1 low5) 6 * atIndex (shift 0 low5) 5 by decide +kernel) (η.injective eq)
private theorem Basis.ux (b:Basis S):Axis S 0 0 0 0 2048:=axis b.pk b.du (by decide)
private theorem Basis.pp (b:Basis S) (n:ℕ):Packed S 0 0 0 (S.U^n):=by
 simpa using b.pk.pow n
private theorem Good.drop (g:Good S p) (b:Basis S) (k:ℕ) (z:F):
 Good S (p+C z*S.U^(2^k)):=by
 obtain ⟨pk,lat,ev,u,du⟩:=g
 refine ⟨pk.add (((b.pp _).scale z).raise (by decide)),lat.mix (b.lat k) z,?_,?_⟩
 ·intro R _ _ σ x y nil hJ hU he
  rw[map_add,ev R σ x y nil hJ hU he,map_mul,map_pow]
  rw[pow_one] at nil
  have hu:eval₂RingHom σ x S.U=0:=hU
  rw[nil,add_zero,hu,zero_pow (by positivity),mul_zero,add_zero]
 ·rw[derivative_add,derivative_C_mul,du]
  cases k with
  | zero =>
   obtain ⟨v,dv⟩:=b.dc
   exact ⟨u+z*v,by rw[pow_zero,pow_one,dv,map_add,map_mul,add_assoc]⟩
  | succ k =>
   refine ⟨u,?_⟩
   rw[pow_succ,pow_mul,derivative_pow,CharP.cast_eq_zero (R:=F) 2]
   simp
private theorem normal (b:Basis S) (no:¬Cut S 1800) (pos:S.J.derivative.natDegree≠0)
 (g:Good S p) (hi:p.natDegree<=16384):2048∣p.natDegree/\0<p.natDegree:=by
 by_cases small:p.natDegree<=1800
 ·exfalso
  by_cases zero:p=0
  ·obtain ⟨c,hc⟩:=g.2.2.2
   rw[zero,derivative_zero] at hc
   have eq:S.J.derivative=C (-c):=by rw[map_neg];exact eq_neg_of_add_eq_zero_left hc.symm
   exact pos (by rw[eq,natDegree_C])
  exact no ⟨1,by decide,p,zero,by omega,g.2.2.1⟩
 have a:=g.2.1.force (by omega)
 exact ⟨by by_contra ne;exact no (qvi g.1 b.ux b.len hi (by omega) ne),by omega⟩
private theorem peel (b:Basis S) (g:Good S p) (k:ℕ) (eq:p.natDegree=2^k*2048):
 ∃ R:F[X],Good S R/\R.natDegree<p.natDegree:=by
 have pos:0<p.natDegree:=by rw[eq];positivity
 have dd:(S.U^(2^k)).natDegree=p.natDegree:=by rw[natDegree_pow,b.du,eq]
 obtain ⟨z,hz⟩:=trim (topHit dd pos) p
 exact ⟨_,g.drop b k z,trim_bound le_rfl dd.le pos hz⟩
private theorem zZZ {Q R:F[X]} (b:Basis S) (g:Good S p)
 (pk:Packed S 0 0 0 Q) (pr:Packed S 0 0 0 R)
 {a c d j:ℕ} (lq:Latt a Q) (lr:Latt j R)
 (dq:Q.natDegree=c) (dr:R.natDegree<=d) (nz:R.coeff j≠0)
 (jc:¬128∣j) (jb:32∣j) (gap:a+d<c+j) (h:64<c+j)
 (z:F) (zn:z≠0)
 (hi:(p+C z*(Q*R)).natDegree<=16384)
 (avoid:∀i:ℕ,c+j<= i->i<=(p+C z*(Q*R)).natDegree->¬2048∣i):Cut S 1800:=by
 have dt:=lq.prod lr dq.le dr (t:=c+j) (by omega) (by omega)
 have lo:c+j<=(p+C z*(Q*R)).natDegree:=by
  have u:=edge lq lr dq dr nz jc gap
  have v:=lq.force (show a<Q.natDegree by have:j<=R.natDegree:=le_natDegree_of_ne_zero nz;omega)
  have w:p.coeff (c+j)=0:=by by_contra ne;have:=g.2.1 _ h ne;omega
  apply le_natDegree_of_ne_zero
  rw[coeff_add,coeff_C_mul,w,zero_add]
  exact mul_ne_zero zn u
 have packed:Packed S 0 0 0 (Q*R):=by simpa using pk.mul pr
 apply qvi (g.1.add ((packed.scale z).raise (by decide))) b.ux b.len hi _ (avoid _ lo le_rfl)
 rcases lo.eq_or_lt with eq|lt
 ·have u:=lq.force (show a<Q.natDegree by have:j<=R.natDegree:=le_natDegree_of_ne_zero nz;omega)
  omega
 have l:Latt (c+j) p:=fun i t=>g.2.1 i (by omega)
 have:=(l.mix dt z).force lt
 omega
private theorem qsc (b:Basis S) (g:Good S p) (k a:ℕ) (hk:2<=k) (hb:k<=6)
 (la:Latt a (S.U^k)) (small:a+2048<k*2048+64)
 (deg:p.natDegree=(k+1)*2048):Cut S 1800:=by
 have dd:(S.U^k*S.U).natDegree=p.natDegree:=by rw[<-pow_succ,natDegree_pow,b.du,deg]
 have pos:0<p.natDegree:=by omega
 obtain ⟨z,hz⟩:=trim (topHit dd pos) p
 have nz:z≠0:=by
  intro e
  rw[e,map_zero,zero_mul,add_zero] at hz
  exact topHit rfl pos hz
 have hi:=trim_bound (le_refl _) dd.le pos hz
 have lu:Latt 64 S.U:=by simpa using b.lat 0
 refine zZZ b g (b.pp k) b.pk la lu (c:=k*2048) (by rw[natDegree_pow,b.du]) b.du.le b.u64
   (by decide) (by decide) small (by omega) z nz (by omega) ?_
 intro i lo up
 omega
private theorem middle (b:Basis S) (g:Good S p) (deg:p.natDegree=12288):Cut S 1800:=by
 have u4:Latt 64 (S.U^4):=b.lat 2
 have u2:Latt 64 (S.U^2):=b.lat 1
 have u1:Latt 64 S.U:=by simpa using b.lat 0
 have d4:(S.U^4).natDegree=8192:=by rw[natDegree_pow,b.du]
 have d2:(S.U^2).natDegree=4096:=by rw[natDegree_pow,b.du]
 have d6:(S.U^6).natDegree=12288:=by rw[natDegree_pow,b.du]
 have d5:(S.U^5).natDegree=10240:=by rw[natDegree_pow,b.du]
 obtain ⟨z,hz⟩:=trim (topHit d6 (by decide)) p
 have zn:z≠0:=by intro e;rw[e,map_zero,zero_mul,add_zero] at hz;exact topHit deg (by decide) hz
 let w:=p+C z*S.U^6
 have wh:w.natDegree<12288:=trim_bound deg.le d6.le (by decide) hz
 by_cases high:10240<w.natDegree
 ·have lp:Latt 8256 p:=fun i t=>g.2.1 i (by omega)
  have t:Latt 8256 (S.U^6):=by
   rw[show (6:ℕ)=4+2 by decide,pow_add]
   exact u4.prod u2 d4.le d2.le (by decide) (by decide)
  have m:=(lp.mix t z).force (show 8256<w.natDegree by omega)
  change 128∣w.natDegree at m
  exact qvi (q:=w) (g.1.add (((b.pp _).scale z).raise (by decide))) b.ux b.len
    (by omega) (by omega) (by omega)
 obtain ⟨v,hv⟩:=trim (topHit d5 (by decide)) w
 have low:(w+C v*S.U^5).natDegree<10240:=trim_bound (le_of_not_gt high) d5.le (by decide) hv
 let r:=v/z
 let R:=S.U^2+C r*S.U
 have eq:p+C z*(S.U^4*R)=w+C v*S.U^5:=by
  have zt:z*r=v:=mul_div_cancel₀ v zn
  unfold R w
  rw[<-zt,map_mul];ring
 rw[<-eq] at low
 have dr:R.natDegree<=4096:=mix_bound d2.le (b.du.le.trans (by decide)) r
 have cp:Packed S 0 0 0 R:=(b.pp 2).add (b.pk.scale r)
 have l64:Latt 64 R:=u2.mix u1 r
 by_cases ne:R.coeff 64≠0
 ·refine zZZ b g (b.pp 4) cp u4 l64 d4 dr ne (by decide) (by decide) (by decide)
    (by decide) z zn (by omega) ?_
  intro i lo up
  omega
 have e64:R.coeff 64=0:=not_not.mp ne
 have e32:R.coeff 32≠0:=by
  intro e32
  unfold R at e64 e32
  rw[coeff_add,coeff_C_mul] at e64 e32
  apply b.det
  linear_combination S.U.coeff 64 * e32 - S.U.coeff 32 * e64
 have l32:Latt 32 R:=by
  intro i lo nz
  by_cases big:64< i
  ·exact l64 _ big nz
  have t:i<64:=by
   by_contra bad
   have ex:i=64:=by omega
   exact nz (ex.symm ▸ e64)
  have l:S.U.coeff i=0:=by simpa using b.short 0 i lo t
  have m:(S.U^2).coeff i=0:=b.short 1 i lo t
  exact (nz (by unfold R;rw[coeff_add,coeff_C_mul,m,l,mul_zero,add_zero])).elim
 refine zZZ b g (b.pp 4) cp u4 l32 d4 dr e32 (by decide) (by decide) (by decide)
    (by decide) z zn (by omega) ?_
 intro i lo up
 omega
theorem VTU (η:BF64→+* F)
 (f:Frame S 128 16384 (linear η high5) (linear η low5) p)
 (e:S.e.natDegree=0) (y:S.U.natDegree=2048):Cut S 1800\/S.J.derivative.natDegree=0:=by
 classical
 by_contra! bad
 obtain ⟨no,nz⟩:=bad
 obtain ⟨g,b⟩:=basis η f e y
 let pred (d:ℕ):Prop:=∃ R,Good S R/\R.natDegree=d
 have ex:∃ d,pred d:=⟨_,_,g,rfl⟩
 have le:Nat.find ex<=16384:=Nat.find_min' ex (show pred 16384 from ⟨S.J,g,by rw[f.jd,e]⟩)
 obtain ⟨R,r,dr⟩:=Nat.find_spec ex
 have hi:R.natDegree<=16384:=dr.le.trans le
 have stop (k:ℕ) (j:R.natDegree=2^k*2048):False:=by
  obtain ⟨q,gq,hq⟩:=peel b r k j
  exact Nat.find_min ex (hq.trans_eq dr) (show pred q.natDegree from ⟨q,gq,rfl⟩)
 obtain ⟨m,h⟩:=normal b no nz r hi
 have odd3:R.natDegree≠6144:=fun a=>no (qsc b r 2 64 (by decide) (by decide) (b.lat 1) (by decide) a)
 have odd5:R.natDegree≠10240:=fun a=>no (qsc b r 4 64 (by decide) (by decide) (b.lat 2) (by decide) a)
 have mid:R.natDegree≠12288:=fun a=>no (middle b r a)
 have l:Latt 8256 (S.U^6):=by
  rw[show (6:ℕ)=4+2 by decide,pow_add]
  exact (b.lat 2).prod (b.lat 1) (c:=8192) (d:=4096)
    (by rw[natDegree_pow,y]<;>decide) (by rw[natDegree_pow,y]<;>decide) (by decide) (by decide)
 have odd7:R.natDegree≠14336:=fun a=>no (qsc b r 6 8256 (by decide) (by decide) l (by decide) a)
 have h1:=stop 0
 have h2:=stop 1
 have h4:=stop 2
 have h8:=stop 3
 norm_num at h1 h2 h4 h8
 omega
end uADG
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
end
