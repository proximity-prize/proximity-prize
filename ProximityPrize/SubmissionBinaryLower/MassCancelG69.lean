import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.MassSeedG69
set_option Elab.async false
set_option linter.all false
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
private lemma mc_cop_eq {M a b:ℕ} (ha:0<a) (hc:Nat.Coprime a b) (hM:M<a)
    {i i' j j':ℕ} (hj:j≤M) (hj':j'≤M) (h:i*a+j*b=i'*a+j'*b):j=j':=by
  have step:∀ {x x' y y':ℕ},y≤y'→y≤M→y'≤M→x*a+y*b=x'*a+y'*b→y=y':=by
    intro x x' y y' hle hy hy' heq
    have hmul:(y'-y)*b=(x-x')*a:=by
      have hx:x'≤x:=by
        by_contra hlt;push Not at hlt
        have h1:x*a+y*b<x'*a+y'*b:=
          add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt ha) (Nat.mul_le_mul_right b hle)
        omega
      rw[Nat.sub_mul,Nat.sub_mul];omega
    have hd:a∣y'-y:=hc.dvd_of_dvd_mul_right ⟨x-x',by rw[hmul,mul_comm]⟩
    rcases Nat.eq_zero_or_pos (y'-y) with hz|hp
    ·omega
    ·exact absurd (Nat.le_of_dvd hp hd) (by omega)
  rcases le_total j j' with hle|hle
  ·exact step hle hj hj' h
  ·exact (step hle hj' hj h.symm).symm

private lemma mc_inj4 {m n k t t' d a b:ℕ}
    (hd:0<d) (ha:0<a) (hb:0<b) (ht:t=a*d) (ht':t'=b*d)
    (hk:k<d) (hc:Nat.Coprime a b) (hmn:n<a∨m<b):
    Function.Injective (fun z:Fin (m+1)×Fin (n+1)×Fin (0+1)×Fin (k+1)=>
      z.1.val*t+z.2.1.val*t'+z.2.2.1.val*0+z.2.2.2.val):=by
  rintro ⟨i,j,u,x⟩ ⟨i',j',u',x'⟩ eq
  dsimp only at eq
  rw[ht,ht',mul_zero,add_zero,mul_zero,add_zero,← mul_assoc,← mul_assoc,← add_mul,← mul_assoc,← mul_assoc,← add_mul] at eq
  have hx:x=x':=by
    apply Fin.ext
    have hm:=congrArg (· % d) eq
    rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
       Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ x.isLt) hk),
       Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ x'.isLt) hk)] at hm
    exact hm
  subst hx
  have hq:i.val*a+j.val*b=i'.val*a+j'.val*b:=
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel eq)
  have hu:u=u':=Fin.ext (by omega)
  subst hu
  rcases hmn with hna|hmb
  ·have hj:j=j':=Fin.ext (mc_cop_eq ha hc hna (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ j'.isLt) hq)
   subst hj
   have hi:i=i':=Fin.ext (Nat.eq_of_mul_eq_mul_right ha (Nat.add_right_cancel hq))
   subst hi;rfl
  ·have hi:i=i':=Fin.ext (mc_cop_eq hb hc.symm hmb (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ i'.isLt)
     (by rw[add_comm (j.val*b),add_comm (j'.val*b)];exact hq))
   subst hi
   have hj:j=j':=Fin.ext (Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel hq))
   subst hj;rfl

private theorem uAze (u:Axis S 0 512 0 (512*0) 4096) {n:ℕ} (v:Axis S 0 0 16 0 n)
 (len:S.ℓ=512) (lo:1024<n) (hi:n<4096) (dv:512∣n) (ne:n≠2048)
 :Cut S 1084:=by
 have which:n=1536∨n=2560∨n=3072∨n=3584:=by omega
 rcases which with rfl|rfl|rfl|rfl
 ·apply grid u v (flat S) 74 7 0 510 492 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=3) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·decide
  ·decide
 ·apply grid u v (flat S) 76 7 0 509 505 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=5) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·decide
  ·decide
 ·apply grid u v (flat S) 127 3 0 1020 489 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=1024) (a:=4) (b:=3) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·decide
  ·decide
 ·apply grid u v (flat S) 76 7 0 509 505 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=7) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·decide
  ·decide
private theorem uCMu (u:Axis S 0 0 16 0 4096) {n:ℕ} (v:Axis S 0 0 32 0 n)
 (len:S.ℓ=512) (lo:2840<n) (hi:n<8192) (dv:512∣n)
 (no:n≠4096):Cut S 2872:=by
 have which:n=3072∨n=3584∨n=4608∨n=5120∨n=5632∨n=6144∨n=6656∨n=7168∨n=7680:=by omega
 rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·apply grid u v (flat S) 1 1 0 511 3 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=1024) (a:=4) (b:=3) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·decide
  ·decide
 ·apply grid u v (flat S) 1 1 0 511 3 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=7) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·decide
  ·decide
 ·apply grid u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=9) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·decide
  ·decide
 ·apply grid u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=1024) (a:=4) (b:=5) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·decide
  ·decide
 ·apply grid u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=11) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·decide
  ·decide
 ·apply grid u v (flat S) 2 2 0 1023 8 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=2048) (a:=2) (b:=3) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inr (by decide))
  ·decide
  ·decide
 ·apply grid u v (flat S) 4 2 0 511 11 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=13) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·decide
  ·decide
 ·apply grid u v (flat S) 4 1 0 1023 9 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=1024) (a:=4) (b:=7) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·decide
  ·decide
 ·apply grid u v (flat S) 5 2 0 511 14 _ (by decide) (by rw[len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=15) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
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
  ·exact mc_inj4 (d:=512) (a:=8) (b:=5) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·omega
  ·decide
 by_cases d6:p.natDegree=6
 ·obtain ⟨u,v⟩:=f.axes e (T:=3072) (c:=6) (by omega) (by omega)
  apply grid u v (flat S) 6 3 0 1023 27 _ (by decide) (by rw[f.len];decide)
  ·exact mc_inj4 (d:=1024) (a:=4) (b:=3) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·omega
  ·decide
 by_cases d7:p.natDegree=7
 ·obtain ⟨u,v⟩:=f.axes e (T:=3584) (c:=7) (by omega) (by omega)
  apply grid u v (flat S) 3 4 0 511 19 _ (by decide) (by rw[f.len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=7) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·omega
  ·decide
 by_cases d9:p.natDegree=9
 ·obtain ⟨u,v⟩:=f.axes e (T:=4608) (c:=9) (by omega) (by omega)
  apply grid u v (flat S) 3 3 0 511 15 _ (by decide) (by rw[f.len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=9) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·omega
  ·decide
 by_cases d10:p.natDegree=10
 ·obtain ⟨u,v⟩:=f.axes e (T:=5120) (c:=10) (by omega) (by omega)
  apply grid u v (flat S) 3 3 0 1023 15 _ (by decide) (by rw[f.len];decide)
  ·exact mc_inj4 (d:=1024) (a:=4) (b:=5) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·omega
  ·decide
 by_cases d11:p.natDegree=11
 ·obtain ⟨u,v⟩:=f.axes e (T:=5632) (c:=11) (by omega) (by omega)
  apply grid u v (flat S) 3 2 0 511 11 _ (by decide) (by rw[f.len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=11) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·omega
  ·decide
 by_cases d12:p.natDegree=12
 ·obtain ⟨u,v⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
  apply grid u v (flat S) 2 4 0 2047 14 _ (by decide) (by rw[f.len];decide)
  ·exact mc_inj4 (d:=2048) (a:=2) (b:=3) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inr (by decide))
  ·omega
  ·decide
 by_cases d13:p.natDegree=13
 ·obtain ⟨u,v⟩:=f.axes e (T:=6656) (c:=13) (by omega) (by omega)
  apply grid u v (flat S) 3 2 0 511 11 _ (by decide) (by rw[f.len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=13) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·omega
  ·decide
 by_cases d14:p.natDegree=14
 ·obtain ⟨u,v⟩:=f.axes e (T:=7168) (c:=14) (by omega) (by omega)
  apply grid u v (flat S) 3 1 0 1023 7 _ (by decide) (by rw[f.len];decide)
  ·exact mc_inj4 (d:=1024) (a:=4) (b:=7) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
  ·omega
  ·decide
 by_cases d15:p.natDegree=15
 ·obtain ⟨u,v⟩:=f.axes e (T:=7680) (c:=15) (by omega) (by omega)
  apply grid u v (flat S) 3 1 0 511 7 _ (by decide) (by rw[f.len];decide)
  ·exact mc_inj4 (d:=512) (a:=8) (b:=15) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (.inl (by decide))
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
