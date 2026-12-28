import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
set_option Elab.async false
set_option linter.all false
section UnitGroupOfLocatorSpectrum6422
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial
section
abbrev elt (n:ℕ):BF64:=BF64.ofBitVec (BitVec.ofNat 64 n)
variable {R:Type*} [CommRing R] [CharP R 2]
def leval (ι:BF64 →+* R):List BF64->R->R
 | [],_ => 0
 | c::cs,x => ι c*x+leval ι cs (x^2)
def plus:List BF64->List BF64->List BF64
 | [],ys => ys
 | xs,[] => xs
 | x::xs,y::ys => (x+y)::plus xs ys
def scale (a:BF64) (xs:List BF64):List BF64:=xs.map (a*·)
def sq (xs:List BF64):List BF64:=0::xs.map (fun x => x*x)
def succ (xs:List BF64) (a:BF64):=plus (sq xs) (scale (leval (RingHom.id _) xs a) xs)
variable (ι:BF64 →+* R)
theorem lplus (a b:List BF64) (x:R) :
  leval ι (plus a b) x=leval ι a x+leval ι b x:=by
 induction a generalizing b x with
 | nil => simp[plus,leval]
 | cons u us ih =>
  cases b with
  | nil => simp[plus,leval]
  | cons v vs =>
   simp only[plus,leval,map_add,ih]
   ring
theorem lscale (a:BF64) (b:List BF64) (x:R) :
  leval ι (scale a b) x=ι a*leval ι b x:=by
 induction b generalizing x with
 | nil => simp[scale,leval]
 | cons u us ih =>
  change ι (a*u)*x+leval ι (scale a us) (x^2)=ι a*(ι u*x+leval ι us (x^2))
  rw[map_mul,ih]
  ring
theorem lmap (a:List BF64) (z:BF64) :
  ι (leval (RingHom.id _) a z)=leval ι a (ι z):=by
 induction a generalizing z with
 | nil => simp[leval]
 | cons u us ih => simp only[leval,RingHom.id_apply,map_add,map_mul,ih,map_pow]
theorem ldouble (a:List BF64) (x:R) :
  leval ι (a.map (fun c => c*c)) (x^2)=(leval ι a x)^2:=by
 induction a generalizing x with
 | nil => simp[leval]
 | cons u us ih =>
  rw[List.map_cons,leval,leval,map_mul,ih,add_pow_char _ _ 2,mul_pow,pow_two (ι u)]
theorem lsq (a:List BF64) (x:R) :
  leval ι (sq a) x=(leval ι a x)^2:=by
 rw[sq,leval,map_zero,zero_mul,zero_add,ldouble]
theorem ladd (a:List BF64) (x y:R) :
  leval ι a (x+y)=leval ι a x+leval ι a y:=by
 induction a generalizing x y with
 | nil => simp[leval]
 | cons u us ih =>
  simp only[leval,add_pow_char _ _ 2,ih]
  ring
theorem lsucc (a:List BF64) (u:BF64) (x:R) :
  leval ι (succ a u) x=leval ι a x*leval ι a (x+ι u):=by
 rw[succ,lplus,lsq,lscale,lmap,ladd]
 ring
def tower:ℕ ->List BF64
 | 0 => [1]
 | k+1 => succ (tower k) (elt (2^k))
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl
variable {E:Type*} [CommRing E] [CharP E 2] (φ:Fld →+* E)
local notation "emb" => (φ.comp (algebraMap BF64 Fld))
theorem tower_eq (k:ℕ) (hk:k<=21) (x:E) :
  leval emb (tower k) x=(YSm k hk).eval₂ φ x:=by
 induction k generalizing x with
 | zero =>
  have h0:YSm 0 hk=(Polynomial.X:Fld[X]):=by
   unfold YSm
   have h1:(∏ i:Fin (2 ^ 0),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
     lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩))) =
     (Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨0,by norm_num⟩):=by
    change (∏ i:Fin 1,((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
     lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩)))=_
    rw[Fin.prod_univ_one]
    rfl
   rw[h1]
   have bB:BinaryIRSProfile.domain ⟨0,by norm_num⟩=0:=by
    change CompPoly.Extension.Ext.ofBase (BF64.ofBitVec 0#64)=0
    have bD:BF64.ofBitVec 0#64=0:=BF64.toBitVec_injective rfl
    rw[bD]
    exact (CompPoly.Extension.Ext.ofBaseRingHom _).map_zero
   rw[bB,map_zero,sub_zero]
  rw[h0,eval₂_X]
  simp[tower,leval]
 | succ k ih =>
  have lt:2^k<2^21:=Nat.pow_lt_pow_right (by decide) (by omega)
  have h:emb (elt (2^k))=φ (BinaryIRSProfile.domain ⟨2^k,lt⟩):=rfl
  rw[tower,lsucc,h,ih (by omega),ih (by omega),YSv k hk]
  simp only[eval₂_mul,eval₂_comp,eval₂_add,eval₂_X,eval₂_C]
end
section
variable {R:Type*} [CommRing R] [CharP R 2]
def shift:ℕ ->List BF64->List BF64
 | 0,xs => xs
 | n+1,xs => sq (shift n xs)
def combine (n:ℕ) (u v:BF64) (xs ys:List BF64):List BF64:=
 plus (scale u xs) (scale v (shift n ys))
variable (ι:BF64 →+* R)
theorem lshift (n:ℕ) (xs:List BF64) (z:R) :
  leval ι (shift n xs) z=(leval ι xs z)^(2^n):=by
 induction n with
 | zero => simp[shift]
 | succ n ih => rw[shift,lsq,ih,pow_succ (2:ℕ) n,pow_mul]
theorem lappend (xs:List BF64) (k:ℕ) (z:R) :
  leval ι (xs ++ List.replicate k 0) z=leval ι xs z:=by
 induction xs generalizing z with
 | nil =>
  simp only[List.nil_append,leval]
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
   rw[List.replicate_succ,leval,map_zero,zero_mul,zero_add]
   exact ih _
 | cons u us ih => rw[List.cons_append,leval,ih,leval]
theorem lcombine {xs ys:List BF64} {z:R} (n k:ℕ) (u v:BF64) (zs:List BF64)
  (bound:combine n u v xs ys=zs ++ List.replicate k 0)
  (x:leval ι xs z=0) (y:leval ι ys z=0):leval ι zs z=0:=by
 have h:leval ι (combine n u v xs ys) z=0:=by
  rw[combine,lplus,lscale,lscale,lshift,x,y,zero_pow (by positivity)]
  ring
 rwa [bound,lappend] at h
noncomputable def linear {F:Type*} [CommRing F] (η:BF64 →+* F) (xs:List BF64):F[X]:=
 leval (C.comp η) xs Polynomial.X
theorem leval_map {S:Type*} [CommRing S] (φ:R →+* S) (xs:List BF64) (z:R) :
  φ (leval ι xs z)=leval (φ.comp ι) xs (φ z):=by
 induction xs generalizing z with
 | nil => simp[leval]
 | cons u us ih => simp only[leval,map_add,map_mul,map_pow,ih,RingHom.comp_apply]
theorem u0T {S:Type*} [CommRing S] (φ:R →+* S) (xs:List BF64) (z:S) :
  (linear ι xs).eval₂ φ z=leval (φ.comp ι) xs z:=by
 have eq:(eval₂RingHom φ z).comp (C.comp ι)=φ.comp ι:=by
  ext y
  simp
 unfold linear
 change (eval₂RingHom φ z) _=_
 rw[leval_map,eq]
 simp
end
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
section
theorem vanish (M:ι ->F[X][X]) (c r:ℕ) (dc:∀ i,(M i).natDegree<=c)
  (dim:(c+1)*r<Fintype.card ι) :
  ∃ w:ι ->F,w≠0/\∀ j k:ℕ,k< r →
   (((∑ i,C (C (w i))*M i:F[X][X]).coeff j).coeff k)=0:=by
 let T:(ι ->F) →ₗ[F] (Fin (c+1) × Fin r->F):=
  {toFun:=fun w u => ∑ i,w i*((M i).coeff u.1.val).coeff u.2.val
   map_add':=by intro w v;ext u;simp only[Pi.add_apply,add_mul,Finset.sum_add_distrib]
   map_smul':=by intro a w;ext u;simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_assoc,Finset.mul_sum] }
 have ne:∃ w:ι ->F,w≠0/\T w=0:=by
  by_contra h
  push Not at h
  have inj:Function.Injective T:=by
   rw[← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
   intro w hw
   by_contra hn
   exact h w hn hw
  have hi:=LinearMap.finrank_le_finrank_of_injective inj
  rw[Module.finrank_pi,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hi
  omega
 obtain ⟨w,hn,h⟩:=ne
 refine ⟨w,hn,?_⟩
 intro j k hk
 by_cases hj:j< c+1
 ·have eq:=congrFun h (⟨j,hj⟩,⟨k,hk⟩)
  simp only[finsetSum_coeff,coeff_C_mul]
  exact eq
 have top:(∑ i,C (C (w i))*M i:F[X][X]).natDegree<=c:=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (dc i)
 rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt top (show c<j by omega)),coeff_zero]
theorem visible (P:ι ->F[X]) (hn:∀ i,P i≠0)
  (distinct:Function.Injective (fun i => (P i).natDegree)) (w:ι ->F) (hw:w≠0) :
  (∑ i,C (w i)*P i:F[X])≠0:=by
 classical
 have some:(Finset.univ.filter (fun i => w i≠0)).Nonempty:=by
  by_contra h
  apply hw
  ext i
  by_contra ne
  exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
 obtain ⟨i,ii,imax⟩:=Finset.exists_max_image _ (fun j => (P j).natDegree) some
 have wi:=(Finset.mem_filter.mp ii).2
 intro eq
 have h:=congrArg (fun p:F[X] => p.coeff (P i).natDegree) eq
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at h
 ·rw[coeff_C_mul] at h
  exact mul_ne_zero wi (leadingCoeff_ne_zero.mpr (hn i)) h
 ·intro j _ nj
  rw[coeff_C_mul]
  by_cases wj:w j=0
  ·rw[wj,zero_mul]
  have b:=imax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)
  have lt:(P j).natDegree<(P i).natDegree:=lt_of_le_of_ne b (fun e => nj (distinct e))
  rw[coeff_eq_zero_of_natDegree_lt lt,mul_zero]
 ·simp
def see (σ:F →+* R) (x y:R):F[X][X] →+* R:=
 eval₂RingHom (eval₂RingHom σ y) x
theorem see_zero (σ:F →+* R) (x y:R) (r:ℕ) (z:y^r=0) (p:F[X][X])
  (h:∀ i j:ℕ,j< r->(p.coeff i).coeff j=0):see σ x y p=0:=by
 have zero (i:ℕ):(eval₂RingHom σ y) (p.coeff i)=0:=by
  obtain ⟨v,hv⟩:=X_pow_dvd_iff.mpr (h i)
  rw[hv,map_mul,map_pow]
  simp[z]
 unfold see
 change p.eval₂ (eval₂RingHom σ y) x=0
 rw[eval₂_eq_sum]
 exact Finset.sum_eq_zero (fun i _ => by dsimp only;rw[zero,zero_mul])
theorem see_scalar (σ:F →+* R) (x y:R) (c:F) :
 see σ x y (C (C c))=σ c:=by simp[see]
theorem see_eval (σ:F →+* R) (x y:R) (p:F[X]) :
 see σ x y (C p)=p.eval₂ σ y:=by simp[see]
theorem YMD (σ:F →+* R) (x y:R):see σ x y Polynomial.X=x:=by simp[see]
end
section
structure Source (F:Type) [Field F] where
 e:F[X]
 J:F[X]
 U:F[X]
 ℓ:ℕ
variable (S:Source F)
def Packed (a b c:ℕ) (p:F[X]):Prop:=
 ∃ W:F[X][X],W.natDegree<=c/\
 ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
  y^S.ℓ=0->S.J.eval₂ σ x=0->S.U.eval₂ σ x=0->IsUnit (S.e.eval₂ σ x) →
  (S.e.eval₂ σ x)^a*(eval₂RingHom σ (x+y)) p =
  (S.e.eval₂ σ x)^b*see σ x y W
variable {S} {a b c a' b' c':ℕ} {p q:F[X]}
theorem Packed.mul (h:Packed S a b c p) (g:Packed S a' b' c' q) :
  Packed S (a+a') (b+b') (c+c') (p*q):=by
 obtain ⟨W,dW,hW⟩:=h
 obtain ⟨V,dV,hV⟩:=g
 refine ⟨W*V,natDegree_mul_le.trans (Nat.add_le_add dW dV),?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_mul,map_mul,pow_add,pow_add,mul_mul_mul_comm,
  hW R σ x y nil hJ hU he,hV R σ x y nil hJ hU he]
 exact mul_mul_mul_comm _ _ _ _
theorem Packed.add (h:Packed S a b c p) (g:Packed S a b c q) :
  Packed S a b c (p+q):=by
 obtain ⟨W,dW,hW⟩:=h
 obtain ⟨V,dV,hV⟩:=g
 refine ⟨W+V,(natDegree_add_le _ _).trans (max_le dW dV),?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_add,map_add,mul_add,mul_add,hW R σ x y nil hJ hU he,hV R σ x y nil hJ hU he]
theorem Packed.const (S:Source F) (z:F):Packed S 0 0 0 (C z):=by
 refine ⟨C (C z),(natDegree_C _).le,?_⟩
 intro R _ _ σ x y nil hJ hU he
 simp[see_scalar]
theorem Packed.pow (h:Packed S a b c p) (n:ℕ) :
  Packed S (n*a) (n*b) (n*c) (p^n):=by
 obtain ⟨W,dW,hW⟩:=h
 refine ⟨W^n,by rw[natDegree_pow];exact Nat.mul_le_mul_left n dW,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_pow,map_pow,Nat.mul_comm n a,Nat.mul_comm n b,pow_mul,pow_mul,
  ← mul_pow,← mul_pow,hW R σ x y nil hJ hU he]
theorem Packed.scale (h:Packed S a b c p) (z:F) :
 Packed S a b c (C z*p):=by simpa using (Packed.const S z).mul h
theorem Packed.raise (h:Packed S a b c p) (d:c<=c') :
  Packed S a b c' p:=by
 obtain ⟨W,dW,hW⟩:=h
 exact ⟨W,dW.trans d,hW⟩
theorem Packed.X (S:Source F):Packed S 0 0 1 Polynomial.X:=by
 refine ⟨Polynomial.X+C Polynomial.X,(natDegree_add_le _ _).trans (max_le
  natDegree_X.le (by rw[natDegree_C];decide)),?_⟩
 intro R _ _ σ x y nil hJ hU he
 simp[YMD,see_eval]
theorem Packed.shift (h:Packed S a b c p) (m:ℕ) :
 Packed S a b (c+m) (p*Polynomial.X^m):=by simpa using h.mul ((Packed.X S).pow m)
end
section
variable (S:Source F)
def Universal (r:ℕ) (p:F[X]):Prop:=
 ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
  y^r=0->S.J.eval₂ σ x=0->S.U.eval₂ σ x=0->IsUnit (S.e.eval₂ σ x) →
  (eval₂RingHom σ (x+y)) p=0
theorem YKU (P:ι ->F[X]) (a b c r M:ℕ)
  (pack:∀ i,Packed S a b c (P i))
  (deg:∀ i,(P i).natDegree<=M)
  (ind:∀ (w:ι ->F),w≠0->(∑ i,C (w i)*P i:F[X])≠0)
  (bound:r<=S.ℓ) (count:(c+1)*r<Fintype.card ι) :
  ∃ p:F[X],p≠0/\p.natDegree<=M/\Universal S r p:=by
 classical
 unfold Packed at pack
 choose W hd hv using pack
 obtain ⟨w,hn,hw⟩:=vanish W c r hd count
 refine ⟨_,ind w hn,natDegree_sum_le_of_forall_le _ _
  (fun i _ => (natDegree_C_mul_le _ _).trans (deg i)),?_⟩
 intro R _ _ σ x y nil hJ hU he
 have zs:=see_zero σ x y r nil _ hw
 have nil':y^S.ℓ=0:=pow_eq_zero_of_le bound nil
 apply (he.pow a).mul_right_inj.mp
 rw[mul_zero,map_sum,Finset.mul_sum]
 trans (S.e.eval₂ σ x)^b*see σ x y (∑ i,C (C (w i))*W i)
 ·rw[map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[map_mul,map_mul,see_scalar,show (eval₂RingHom σ (x+y)) (C (w i))=σ (w i) by simp,mul_left_comm,
   mul_left_comm ((S.e.eval₂ σ x)^b),hv i R σ x y nil' hJ hU he]
 rw[zs,mul_zero]
theorem interpolate (P:ι ->F[X]) (a b c r M:ℕ)
  (pack:∀ i,Packed S a b c (P i))
  (nz:∀ i,P i≠0) (deg:∀ i,(P i).natDegree<=M)
  (inj:Function.Injective (fun i => (P i).natDegree))
  (bound:r<=S.ℓ) (count:(c+1)*r<Fintype.card ι) :
  ∃ p:F[X],p≠0/\p.natDegree<=M/\Universal S r p:=by
 exact YKU S P a b c r M pack deg (visible P nz inj) bound count
theorem Universal.mul [CharP F 2] (r:ℕ) (p:F[X])
  (univ:Universal S r p) {L:Type} [Field L] (φ:F →+* L)
  (x:L) (hx:(S.J.map φ).eval x=0) (hy:(S.U.map φ).eval x=0)
  (he:(S.e.map φ).eval x≠0):((Polynomial.X:L[X])-C x)^r∣(p.map φ):=by
 let I:=Ideal.span ({((Polynomial.X:L[X])-C x)^r}:Set L[X])
 let A:=L[X] ⧸ I
 let q:L[X] →+* A:=Ideal.Quotient.mk I
 change _∣_
 rw[← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
 change q (p.map φ)=0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 let:Nontrivial A:=ht
 let z:L →+* A:=q.comp C
 let σ:F →+* A:=z.comp φ
 have:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:(q ((Polynomial.X:L[X])-C x))^r=0:=by
  rw[← map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ex (p:F[X]):p.eval₂ σ (z x)=z ((p.map φ).eval x):=by
  have e:eval₂RingHom σ (z x)=z.comp ((evalRingHom x).comp (mapRingHom φ)):=by
   ext<;>simp[σ]
  exact DFunLike.congr_fun e p
 have e:eval₂RingHom σ (z x+q ((Polynomial.X:L[X])-C x))=q.comp (mapRingHom φ):=by
  ext<;>simp[σ,z]
 have h:=univ A σ (z x) (q ((Polynomial.X:L[X])-C x)) nil
  (by rw[ex,hx,map_zero]) (by rw[ex,hy,map_zero]) (by rw[ex];exact (isUnit_iff_ne_zero.mpr he).map z)
 rw[e] at h
 exact h
end
section
def here (p:F[X]):F[X][X]:=p.map C
def step (p:F[X]):F[X][X]:=(here p).comp (Polynomial.X+C Polynomial.X)
theorem here_deg (p:F[X]):(here p).natDegree<=p.natDegree:=natDegree_map_le
theorem step_deg (p:F[X]):(step p).natDegree<=p.natDegree:=by
 apply natDegree_comp_le.trans
 simpa using Nat.mul_le_mul (here_deg p) (show (Polynomial.X+C Polynomial.X:F[X][X]).natDegree<=1 from
  (natDegree_add_le _ _).trans (max_le natDegree_X.le (by rw[natDegree_C];decide)))
theorem see_here (σ:F →+* R) (x y:R) (p:F[X]) :
  see σ x y (here p)=p.eval₂ σ x:=by
 have eq:(see σ x y).comp (mapRingHom C)=eval₂RingHom σ x:=by
  ext<;>simp[see]
 exact DFunLike.congr_fun eq p
theorem see_step (σ:F →+* R) (x y:R) (p:F[X]) :
  see σ x y (step p)=p.eval₂ σ (x+y):=by
 have eq:(see σ x y).comp ((eval₂RingHom C (Polynomial.X+C Polynomial.X)).comp
   (mapRingHom C))=eval₂RingHom σ (x+y):=by
  ext<;>simp[see]
 exact DFunLike.congr_fun eq p
def YKW (f:F[X]):Prop:=
 ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
  f.eval₂ σ (x+y)=f.eval₂ σ x+f.eval₂ σ y
open ucw in
theorem add_linear [CharP F 2] (ι:BF64 →+* F) (xs:List BF64):YKW (linear ι xs):=by
 intro R _ _ σ x y
 rw[u0T,u0T,u0T,ladd]
variable (S:Source F)
theorem zyP (h p:F[X]) (add:YKW h) (eq:S.J=h*S.e+p) :
  Packed S 1 0 (S.e.natDegree+max S.e.natDegree p.natDegree) S.J:=by
 let W:=(here S.e*step S.e)*C h+here S.e*step p-here p*step S.e
 refine ⟨W,?_,?_⟩
 ·have a:=natDegree_mul_le.trans (Nat.add_le_add (here_deg S.e) (step_deg S.e))
  have b:((here S.e*step S.e)*C h).natDegree<=S.e.natDegree+S.e.natDegree:=by
   apply natDegree_mul_le.trans
   simpa using Nat.add_le_add a (natDegree_C h).le
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (b.trans (Nat.add_le_add_left (le_max_left _ _) _))
   (natDegree_mul_le.trans (Nat.add_le_add (here_deg S.e) ((step_deg p).trans (le_max_right _ _))))))
   (natDegree_mul_le.trans (by rw[Nat.add_comm];exact Nat.add_le_add (step_deg S.e) ((here_deg p).trans (le_max_right _ _)))))
 intro R _ _ σ x y nil hJ hU he
 rw[eq,eval₂_add,eval₂_mul] at hJ
 unfold W
 simp only[eq,pow_one,pow_zero,one_mul,map_sub,map_add,map_mul,see_here,see_step,see_eval]
 change S.e.eval₂ σ x*(h.eval₂ σ (x+y)*S.e.eval₂ σ (x+y)+p.eval₂ σ (x+y))=_
 rw[add R σ x y]
 linear_combination S.e.eval₂ σ (x+y)*hJ
theorem pack_e:Packed S 1 0 (S.e.natDegree+S.e.natDegree) S.e:=by
 refine ⟨here S.e*step S.e,natDegree_mul_le.trans (Nat.add_le_add (here_deg _) (step_deg _)),?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_mul,see_here,see_step,pow_one,pow_zero,one_mul]
 rfl
theorem step_pow [CharP R 2] (σ:F →+* R) (x y:R) (j:ℕ)
  (nil:y^(2^j)=0) (p:F[X]) :
  (p.eval₂ σ (x+y))^(2^j)=(p.eval₂ σ x)^(2^j):=by
 have eq:(frobenius R 2 ^ j).comp (eval₂RingHom σ (x+y)) =
   (frobenius R 2 ^ j).comp (eval₂RingHom σ x):=by
  ext<;>simp[iterate_frobenius,nil]
 simpa [iterate_frobenius] using DFunLike.congr_fun eq p
theorem zyQ (l p:F[X]) (j:ℕ) (pow:S.ℓ=2^j) (add:YKW l)
  (eq:S.U=l*S.e^S.ℓ+p^S.ℓ):Packed S 0 S.ℓ 0 S.U:=by
 refine ⟨C l,(natDegree_C _).le,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[pow] at nil
 rw[eq,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,pow] at hU
 rw[pow_zero,one_mul,see_eval,eq]
 change (l*S.e^S.ℓ+p^S.ℓ).eval₂ σ (x+y)=_
 rw[eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,pow,step_pow σ x y j nil,step_pow σ x y j nil,
  add R σ x y]
 linear_combination hU
theorem pack_ep (j:ℕ) (pow:S.ℓ=2^j):Packed S 0 S.ℓ 0 (S.e^S.ℓ):=by
 refine ⟨1,natDegree_one.le,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[pow] at nil
 rw[pow_zero,one_mul,map_one,mul_one]
 change (S.e^S.ℓ).eval₂ σ (x+y)=_
 rw[eval₂_pow,pow,step_pow σ x y j nil]
end
section
def Offers (S:Source F) (a b c d:ℕ):Prop:=
 ∃ p:F[X],p≠0/\p.natDegree=d/\Packed S a b c p
def Cut (S:Source F) (B:ℕ):Prop:=
 ∃ r:ℕ,0< r/\∃ p:F[X],p≠0/\p.natDegree<(B+1)*r/\Universal S r p
variable {S:Source F} {a b c d a' b' c' d':ℕ}
theorem Offers.mul (h:Offers S a b c d) (g:Offers S a' b' c' d') :
  Offers S (a+a') (b+b') (c+c') (d+d'):=by
 obtain ⟨p,hp,dp,cp⟩:=h
 obtain ⟨q,hq,dq,cq⟩:=g
 exact ⟨_,mul_ne_zero hp hq,by rw[natDegree_mul hp hq,dp,dq],cp.mul cq⟩
theorem Offers.pow (h:Offers S a b c d) (i:ℕ) :
  Offers S (i*a) (i*b) (i*c) (i*d):=by
 obtain ⟨p,hp,dp,cp⟩:=h
 exact ⟨_,pow_ne_zero i hp,by rw[natDegree_pow,dp],cp.pow i⟩
theorem Offers.mix (h:Offers S a b c d) (g:Offers S a b c (d+d'))
  (m i:ℕ) (le:i<=m) :
  Offers S (m*a) (m*b) (m*c) (m*d+i*d'):=by
 have t:=(h.pow (m-i)).mul (g.pow i)
 rw[Nat.mul_add i d d',← Nat.add_assoc,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,
  ← Nat.add_mul,Nat.sub_add_cancel le] at t
 exact t
theorem Offers.shift (h:Offers S a b c d) (i:ℕ) :
  Offers S a b (c+i) (d+i):=by
 obtain ⟨p,hp,dp,cp⟩:=h
 exact ⟨_,mul_ne_zero hp (pow_ne_zero i X_ne_zero),
  by rw[natDegree_mul hp (pow_ne_zero _ X_ne_zero),dp,natDegree_X_pow],cp.shift i⟩
theorem Offers.raise (h:Offers S a b c d) (le:c<=c') :
  Offers S a b c' d:=by
 obtain ⟨p,hp,dp,cp⟩:=h
 exact ⟨p,hp,dp,cp.raise le⟩
theorem schedule (T:ι -> ℕ) (h:∀ i,Offers S a b c (T i))
  (r B:ℕ) (pos:0< r) (low:r<=S.ℓ)
  (distinct:Function.Injective T) (high:∀ i,T i<(B+1)*r)
  (count:(c+1)*r<Fintype.card ι):Cut S B:=by
 unfold Offers at h
 choose P nz eq ok using h
 have inj:Function.Injective (fun i => (P i).natDegree):=by
  intro i j ij
  apply distinct
  exact (eq i).symm.trans (ij.trans (eq j))
 have top (i:ι):(P i).natDegree<=(B+1)*r-1:=by rw[eq];exact Nat.le_sub_one_of_lt (high i)
 obtain ⟨p,hp,dp,z⟩:=interpolate S P a b c r _ ok nz top inj low count
 have hh:0<(B+1)*r:=by positivity
 exact ⟨r,pos,p,hp,by omega,z⟩
def Axis (S:Source F) (a b c d t:ℕ):Prop:=
 Offers S a b c d/\Offers S a b c (d+t)
theorem Axis.mix {t:ℕ} (u:Axis S a b c d t) (m:ℕ) (i:Fin (m+1)) :
 Offers S (m*a) (m*b) (m*c) (m*d+i.val*t):=u.1.mix u.2 m i.val (by omega)
theorem flat (S:Source F):Axis S 0 0 0 0 0:=by
 have o:Offers S 0 0 0 0:=⟨1,one_ne_zero,natDegree_one,by simpa using Packed.const S 1⟩
 exact ⟨o,o⟩
theorem grid {t t' A B C D T:ℕ} (u:Axis S a b c d t) (v:Axis S a' b' c' d' t')
  (w:Axis S A B C D T) (m n l k r M:ℕ) (pos:0< r) (low:r<=S.ℓ)
  (distinct:Function.Injective (fun z:Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1) =>
   z.1.val*t+z.2.1.val*t'+z.2.2.1.val*T+z.2.2.2.val))
  (high:m*(d+t)+n*(d'+t')+l*(D+T)+k<(M+1)*r)
  (count:(m*c+n*c'+l*C+k+1)*r<(m+1)*(n+1)*(l+1)*(k+1)):Cut S M:=by
 let T0 (z:Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1)):=
  (m*d+z.1.val*t)+(n*d'+z.2.1.val*t')+(l*D+z.2.2.1.val*T)+z.2.2.2.val
 have supply (z):Offers S (m*a+n*a'+l*A) (m*b+n*b'+l*B) (m*c+n*c'+l*C+k) (T0 z):=
  (((u.mix m z.1).mul (v.mix n z.2.1)).mul (w.mix l z.2.2.1) |>.shift z.2.2.2.val).raise (by omega)
 apply schedule T0 supply r M pos low
 ·intro x y eq
  unfold T0 at eq
  apply distinct
  dsimp only
  omega
 ·intro z
  unfold T0
  rw[Nat.mul_add,Nat.mul_add,Nat.mul_add] at high
  have:=Nat.mul_le_mul_right t (show z.1.val<=m by omega)
  have:=Nat.mul_le_mul_right t' (show z.2.1.val<=n by omega)
  have:=Nat.mul_le_mul_right T (show z.2.2.1.val<=l by omega)
  omega
 ·simp only[Fintype.card_prod,Fintype.card_fin]
  simpa only [Nat.mul_assoc] using count
end
section
def pick (p q:F[X]) (i:Bool):F[X]:=if i then p else q
theorem pair_zero {p q:F[X]} (pn:p≠0) (cop:IsCoprime p q)
  (f:Bool->F[X]) (df:(f false).natDegree<p.natDegree)
  (zero:(∑ i,pick p q i*f i)=0):∀ i,f i=0:=by
 simp only[Fintype.sum_bool,pick,if_true,Bool.false_eq_true,if_false] at zero
 have dv:p∣f false:=cop.dvd_of_dvd_mul_left
  ⟨-f true,by linear_combination zero⟩
 have hz:f false=0:=by
  by_contra ne
  exact (not_le_of_gt df) (natDegree_le_of_dvd dv ne)
 rw[hz,mul_zero,add_zero] at zero
 rintro (_|_)
 ·exact hz
 ·exact (mul_eq_zero.mp zero).resolve_left pn
def square (p q u v:F[X]) (k:ℕ) (i:Bool × Bool × Fin (k+1)):F[X]:=
 pick p q i.1*pick u v i.2.1*Polynomial.X^i.2.2.val
def row {k:ℕ} (w:Fin (k+1)->F):F[X]:= ∑ i,C (w i)*Polynomial.X^i.val
theorem row_deg {k:ℕ} (w:Fin (k+1)->F):(row w).natDegree<=k:=by
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];omega)
theorem row_zero {k:ℕ} (w:Fin (k+1)->F) (z:row w=0) (i:Fin (k+1)):w i=0:=by
 by_contra h
 have ne:w≠0:=fun eq => h (congrFun eq i)
 apply visible (fun j:Fin (k+1) => (Polynomial.X:F[X])^j.val)
  (fun j => pow_ne_zero _ X_ne_zero) _ w ne z
 intro l m eq
 simpa only [natDegree_X_pow,Fin.val_inj] using eq
theorem zzc {p q u v:F[X]} (k:ℕ) (pn:p≠0) (un:u≠0)
  (pc:IsCoprime p q) (uc:IsCoprime u v) (dv:v.natDegree<=u.natDegree)
  (dk:k<u.natDegree) (du:u.natDegree+k<p.natDegree)
  (w:Bool × Bool × Fin (k+1)->F) (hn:w≠0) :
  (∑ i,C (w i)*square p q u v k i)≠0:=by
 let r (i j:Bool):=row (fun t => w (i,j,t))
 let f (i:Bool):= ∑ j,pick u v j*r i j
 have df:(f false).natDegree<=u.natDegree+k:=by
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact dv) (row_deg _)
 have eq:(∑ i,C (w i)*square p q u v k i)=∑ i,pick p q i*f i:=by
  rw[Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold square
  ring
 rw[eq]
 intro z
 have fz:=pair_zero pn pc f (df.trans_lt du) z
 apply hn
 funext ⟨i,j,t⟩
 have rz:=pair_zero un uc (r i) ((row_deg _).trans_lt dk) (fz i)
 exact row_zero _ (rz j) t
theorem square_cut (S:Source F) (c k M:ℕ)
  (pc:IsCoprime S.J S.e) (uc:IsCoprime S.U (S.e^S.ℓ))
  (pn:S.J≠0) (un:S.U≠0)
  (pj:Packed S 1 0 c S.J) (pe:Packed S 1 0 c S.e)
  (pu:Packed S 0 S.ℓ 0 S.U) (pv:Packed S 0 S.ℓ 0 (S.e^S.ℓ))
  (de:S.e.natDegree<=S.J.natDegree) (dv:(S.e^S.ℓ).natDegree<=S.U.natDegree)
  (dk:k<S.U.natDegree) (du:S.U.natDegree+k<S.J.natDegree)
  (low:3<=S.ℓ) (high:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
  (count:(c+k+1)*3<4*(k+1)):Cut S M:=by
 let P:=square S.J S.e S.U (S.e^S.ℓ) k
 have pk (z):Packed S 1 S.ℓ (c+k) (P z):=by
  have a:Packed S 1 0 c (pick S.J S.e z.1):=by unfold pick;split;exact pj;exact pe
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
   (show c+0+z.2.2.val<=c+k by omega)
 have top (z):(P z).natDegree<=S.J.natDegree+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact de)
    (by unfold pick;split;exact le_rfl;exact dv)
  ·rw[natDegree_X_pow];omega
 have count':(c+k+1)*3<Fintype.card (Bool × Bool × Fin (k+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
 obtain ⟨p,hp,dp,cut⟩:=YKU S P 1 S.ℓ (c+k) 3 _ pk top
  (zzc k pn un pc uc dv dk du) low count'
 exact ⟨3,by decide,p,hp,dp.trans_lt high,cut⟩
end
section
structure Frame (S:Source F) (P D:ℕ) (h l p:F[X]):Prop where
 len:S.ℓ=P
 pow:∃ j,P=2^j
 jn:S.J≠0
 en:S.e≠0
 un:S.U≠0
 red:IsCoprime S.J S.e
 redU:IsCoprime S.U (S.e^S.ℓ)
 high:YKW h
 low:YKW l
 ej:S.J=h*S.e+p
 eu:S.U=l*S.e^S.ℓ+p^S.ℓ
 jd:S.J.natDegree=S.e.natDegree+D
 top:S.U.natDegree=max (P*S.e.natDegree+P/2) (P*p.natDegree)
variable {S:Source F} {P D:ℕ} {h l p:F[X]}
theorem Frame.pack (f:Frame S P D h l p) {c:ℕ}
  (bound:S.e.natDegree+max S.e.natDegree p.natDegree<=c) :
  Packed S 1 0 c S.J/\Packed S 1 0 c S.e/\
  Packed S 0 S.ℓ 0 S.U/\Packed S 0 S.ℓ 0 (S.e^S.ℓ):=by
 obtain ⟨j,hj⟩:=f.pow
 exact ⟨(zyP S h p f.high f.ej).raise bound,(pack_e S).raise
  ((Nat.add_le_add_left (le_max_left S.e.natDegree p.natDegree) _).trans bound),
  zyQ S l p j (f.len.trans hj) f.low f.eu,pack_ep S j (f.len.trans hj)⟩
theorem Frame.axes (f:Frame S P D h l p) {d c T:ℕ}
  (ed:S.e.natDegree=d) (yd:S.U.natDegree=P*d+T)
  (bound:d+max d p.natDegree<=c) :
  Axis S 1 0 c d D/\Axis S 0 P 0 (P*d) T:=by
 obtain ⟨a,b,c0,e⟩:=f.pack (c:=c) (by rwa [ed])
 have le:=f.len
 rw[le] at c0 e
 exact ⟨⟨⟨S.e,f.en,ed,b⟩,⟨S.J,f.jn,by rw[f.jd,ed],a⟩⟩,
  ⟨⟨_,pow_ne_zero P f.en,by rw[natDegree_pow,ed],e⟩,⟨S.U,f.un,yd,c0⟩⟩⟩
theorem Frame.smallSquare (f:Frame S P D h l p) (c k M:ℕ)
  (bound:S.e.natDegree+max S.e.natDegree p.natDegree<=c)
  (dk:k<S.U.natDegree) (du:S.U.natDegree+k<S.J.natDegree)
  (low:3<=P) (high:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
  (count:(c+k+1)*3<4*(k+1)):Cut S M:=by
 obtain ⟨a,b,c0,e⟩:=f.pack bound
 exact square_cut S c k M f.red f.redU f.jn f.un a b c0 e
  (by rw[f.jd];omega) (by rw[natDegree_pow,f.len,f.top];omega) dk du
  (by rwa [f.len]) high count
theorem Frame.direct (f:Frame S P D h l p) (M:ℕ) (b:S.U.natDegree<=M) :
  Cut S M:=by
 refine ⟨1,by decide,S.U,f.un,by omega,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[pow_one] at nil
 rw[nil,add_zero]
 exact hU
theorem Frame.cap32 (f:Frame S 128 16384 h l p) (y:S.U.natDegree<=15104) :
  Cut S ((17408+S.U.natDegree)/3):=by
 by_cases sm:S.U.natDegree<=8704
 ·exact f.direct _ (by omega)
 have:=f.top
 have:=f.jd
 exact f.smallSquare 236 768 _ (by omega) (by omega) (by omega) (by decide)
  (by omega) (by decide)
theorem Frame.cap64 (f:Frame S 256 8192 h l p) (y:S.U.natDegree<=7808) :
  Cut S ((8448+S.U.natDegree)/3):=by
 by_cases sm:S.U.natDegree<=4224
 ·exact f.direct _ (by omega)
 have:=f.top
 have:=f.jd
 exact f.smallSquare 60 192 _ (by omega) (by omega) (by omega) (by decide)
  (by omega) (by decide)
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
section
variable [CharP F 2] (η:BF64 →+* F)
def YKN (xs:List BF64) (n:ℕ):BF64:=xs[n]?.getD 0
theorem YME (u:BF64) (xs:List BF64) :
  linear η (u::xs)=C (η u)*Polynomial.X+expand F 2 (linear η xs):=by
 have t:=u0T η C xs ((Polynomial.X:F[X])^2)
 exact congrArg (fun p => C (η u)*Polynomial.X+p) t.symm
theorem uek (xs:List BF64) (n:ℕ) :
  (linear η xs).coeff (2^n)=η (YKN xs n):=by
 induction xs generalizing n with
 | nil => simp[linear,leval,YKN]
 | cons u xs ih =>
  rw[YME,coeff_add,coeff_C_mul,coeff_X]
  cases n with
  | zero =>
   rw[pow_zero,coeff_expand (by decide:0<(2:ℕ)),ite_eq_right (by decide:¬ (2:ℕ)∣1)]
   simp[YKN]
  | succ n =>
   have ne:2^(n+1)≠(1:ℕ):=ne_of_gt (one_lt_pow₀ (by decide) (by omega))
   rw[ite_eq_right (by omega),mul_zero,zero_add,pow_succ,
    coeff_expand_mul (by decide:0<(2:ℕ)),ih]
   simp[YKN]
theorem ujC (xs:List BF64) (i:ℕ) (len:xs.length<=i+1) :
  (linear η xs).natDegree<=2^i:=by
 induction xs generalizing i with
 | nil => simp[linear,leval]
 | cons u xs ih =>
  rw[YME]
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X];exact Nat.one_le_pow _ _ (by decide))
  rw[natDegree_expand]
  cases i with
  | zero =>
   have:xs=[]:=List.eq_nil_of_length_eq_zero (by simp only[List.length_cons] at len;omega)
   simp[this,linear,leval]
  | succ i =>
   rw[pow_succ]
   exact Nat.mul_le_mul_right _ (ih _ (by simp only[List.length_cons] at len;omega))
theorem udv (xs:List BF64) (i:ℕ) (len:xs.length<=i+1)
  (nz:YKN xs i≠0):(linear η xs).natDegree=2^i:=by
 refine le_antisymm (ujC η xs i len) (le_natDegree_of_ne_zero ?_)
 rw[uek]
 exact (map_ne_zero η).mpr nz
theorem usv (xs:List BF64) (n:ℕ) (ne:(linear η xs).coeff n≠0) :
  ∃ j,n=2^j:=by
 induction xs generalizing n with
 | nil => simp[linear,leval] at ne
 | cons u xs ih =>
  by_cases h:n=1
  ·exact ⟨0,h⟩
  rw[YME,coeff_add,coeff_C_mul,coeff_X,ite_eq_right (by omega),
   mul_zero,zero_add,coeff_expand (by decide:0<(2:ℕ))] at ne
  split at ne
  ·obtain ⟨j,hj⟩:=ih _ ne
   exact ⟨j+1,by rw[pow_succ,←hj];omega⟩
  contradiction
end
section
def dot (i:ℕ) (w xs:List BF64):BF64:=
 match w with
 | [] => 0
 | a::w => a*YKN xs i+dot (i+1) w xs
variable (η:BF64 →+* F)
def YKS (i:ℕ) (w:List BF64) (p:F[X]):F:=
 match w with
 | [] => 0
 | a::w => η a*p.coeff (2^i)+YKS (i+1) w p
theorem read_zero (i:ℕ) (w:List BF64):YKS η i w 0=0:=by
 induction w generalizing i<;>simp_all [YKS]
theorem read_add (i:ℕ) (w:List BF64) (p q:F[X]) :
  YKS η i w (p+q)=YKS η i w p+YKS η i w q:=by
 induction w generalizing i with
 | nil => simp[YKS]
 | cons a w ih => rw[YKS,YKS,YKS,ih,coeff_add];ring
theorem read_scale (i:ℕ) (w:List BF64) (z:F) (p:F[X]) :
  YKS η i w (C z*p)=z*YKS η i w p:=by
 induction w generalizing i with
 | nil => simp[YKS]
 | cons a w ih => rw[YKS,YKS,ih,coeff_C_mul];ring
omit [Fintype ι] in
theorem read_sum (i:ℕ) (w:List BF64) (p:ι ->F[X]) (s:Finset ι) :
  YKS η i w (∑ j∈s,p j) = ∑ j∈s,YKS η i w (p j):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp[read_zero]
 | @insert a s ne ih => rw[Finset.sum_insert ne,Finset.sum_insert ne,read_add,ih]
theorem read_agree (i:ℕ) (w:List BF64) (p q:F[X])
  (same:∀ j,i<=j->j < i+w.length->p.coeff (2^j)=q.coeff (2^j)) :
  YKS η i w p=YKS η i w q:=by
 induction w generalizing i with
 | nil => rfl
 | cons a w ih =>
  rw[List.length_cons] at same
  rw[YKS,YKS,same i le_rfl (by omega),ih (i+1)
   (fun j lo hi => same j (by omega) (by omega))]
variable [CharP F 2]
theorem ui0 (i:ℕ) (w xs:List BF64) :
  YKS η i w (linear η xs)=η (dot i w xs):=by
 induction w generalizing i with
 | nil => simp[dot,YKS]
 | cons a w ih => rw[dot,YKS,map_add,map_mul,uek,ih]
theorem ujc (n:ℕ) (xs:List BF64) :
  (linear η xs)^(2^n)=linear η (shift n xs):=by
 unfold linear
 rw[lshift]
theorem recover [DecidableEq ι] (n:ℕ) (w rows:ι ->List BF64) (P:ι ->F[X])
  (correct:∀ i j,dot n (w i) (rows j)=if i=j then 1 else 0)
  (matchRows:∀ i j k,n<=k->k< n+(w i).length->(P j).coeff (2^k) =
   (linear η (rows j)).coeff (2^k))
  (v:ι ->F) (ne:v≠0):(∑ j,C (v j)*P j)≠0:=by
 classical
 intro eq
 apply ne
 funext i
 have t:=congrArg (YKS η n (w i)) eq
 rw[read_zero,read_sum,Finset.sum_eq_single i] at t
 ·rw[read_scale,read_agree η n (w i) _ _ (matchRows i i),ui0,correct,
   ite_eq_left rfl,map_one,mul_one] at t
  exact t
 ·intro j _ nj
  rw[read_scale,read_agree η n (w i) _ _ (matchRows i j),ui0,correct,
   ite_eq_right (Ne.symm nj),map_zero,mul_zero]
 simp
end
end
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
open ucw
section
def Sparse (p:F[X]):Prop:= ∀ n:ℕ,0< n->p.coeff n≠0-> ∃ j,n=2^j
variable [CharP F 2]
theorem ueW (η:BF64 →+* F) (xs:List BF64):Sparse (linear η xs):=
 fun i _ ne => usv η xs i ne
omit [CharP F 2] in
theorem u1C {p:F[X]} (d:p.natDegree<=2):Sparse p:=by
 intro i hi ne
 have:=le_natDegree_of_ne_zero ne
 by_cases z:i=1
 ·exact ⟨0,z⟩
 exact ⟨1,by omega⟩
omit [CharP F 2] in
theorem Sparse.add {p q:F[X]} (a:Sparse p) (b:Sparse q):Sparse (p+q):=by
 intro i hi ne
 rw[coeff_add] at ne
 by_cases hn:p.coeff i=0
 ·exact b i hi (by simpa [hn] using ne)
 exact a i hi hn
theorem uiL (p:F[X]) (j i:ℕ) (nz:(p^(2^j)).coeff i≠0) :
  ∃ r:ℕ,i=r*2^j/\p.coeff r≠0:=by
 by_contra hn
 apply nz
 have eq:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 rw[eq,sum_pow_char_pow,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro n mem
 have ne:n*2^j≠i:=fun u => hn ⟨n,u.symm,mem_support_iff.mp mem⟩
 rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne (Ne.symm ne)]
theorem Sparse.twist {p:F[X]} (a:Sparse p) (j:ℕ):Sparse (p^(2^j)):=by
 intro i hi ne
 obtain ⟨r,rfl,hr⟩:=uiL _ _ _ ne
 obtain ⟨s,hs⟩:=a r (Nat.pos_of_mul_pos_right hi) hr
 exact ⟨s+j,by rw[hs,pow_add]⟩
omit [CharP F 2] in
theorem sparse_sum (P:ι ->F[X]) (v:ι ->F) (sp:∀ i,Sparse (P i)) :
  Sparse (∑ i,C (v i)*P i):=by
 intro k hk ne
 rw[finsetSum_coeff] at ne
 obtain ⟨i,_,nz⟩:=Finset.exists_ne_zero_of_sum_ne_zero ne
 rw[coeff_C_mul] at nz
 exact sp i k hk (right_ne_zero_of_mul nz)
omit [CharP F 2] in
theorem sparse_cut (S:Source F) (P:ι ->F[X]) (k m:ℕ)
  (sp:∀ i,Sparse (P i))
  (top:∀ i,(P i).natDegree<=2^(k+m))
  (univ:∀ i,Universal S 1 (P i))
  (ind:∀ v:ι ->F,v≠0->(∑ i,C (v i)*P i)≠0)
  (dim:m<Fintype.card ι):Cut S (2^k):=by
 let T:(ι ->F) →ₗ[F] (Fin m->F):=
  {toFun:=fun w j => ∑ i,w i*(P i).coeff (2^(k+j.val+1))
   map_add':=by intro w v;ext u;simp only[Pi.add_apply,add_mul,Finset.sum_add_distrib]
   map_smul':=by intro a w;ext u;simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_assoc,Finset.mul_sum] }
 have ne:∃ w:ι ->F,w≠0/\T w=0:=by
  by_contra h
  push Not at h
  have inj:Function.Injective T:=by
   rw[← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
   intro w hw
   by_contra hn
   exact h w hn hw
  have hi:=LinearMap.finrank_le_finrank_of_injective inj
  rw[Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at hi
  omega
 obtain ⟨w,hn,h⟩:=ne
 let p:= ∑ i,C (w i)*P i
 have pn:p≠0:=ind _ hn
 have lo:p.natDegree<=2^k:=by
  have high:p.natDegree<=2^(k+m):=
   natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (top i)
  by_contra! lt
  have nc:p.coeff p.natDegree≠0:=leadingCoeff_ne_zero.mpr pn
  obtain ⟨j,hj⟩:=sparse_sum P w sp p.natDegree (lt_of_le_of_lt (Nat.zero_le _) lt) nc
  rw[hj] at lt high nc
  have j1:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp lt
  have j2:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp high
  apply nc
  rw[show j=k+(j-k-1)+1 by omega]
  unfold p
  simp only[finsetSum_coeff,coeff_C_mul]
  exact congrFun h ⟨j-k-1,by omega⟩
 refine ⟨1,by decide,p,pn,by omega,?_⟩
 intro R _ _ σ x y nil hJ hU he
 unfold p
 rw[map_sum]
 exact Finset.sum_eq_zero fun i _ => by rw[map_mul,univ i R σ x y nil hJ hU he,mul_zero]
end
section
variable {S:Source F} {P D:ℕ} {h l p:F[X]} [CharP F 2]
omit [CharP F 2] in
theorem normalize (f:Frame S P D h l p) (e0:S.e.natDegree=0) :
  ∃ q:F[X],q.natDegree<=p.natDegree/\
   (h+q).natDegree=S.J.natDegree/\(l+q^P).natDegree=S.U.natDegree/\
   Universal S 1 (h+q)/\Universal S 1 (l+q^P):=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[←hz,hc,map_zero]
 let q:=C z⁻¹*p
 have id:C z*q=p:=by
  unfold q
  rw[←mul_assoc,←map_mul,mul_inv_cancel₀ zn,map_one,one_mul]
 have aa:C z*(h+q)=S.J:=by rw[mul_add,id,hz,mul_comm,f.ej]
 have bb:C (z^P)*(l+q^P)=S.U:=by
  rw[map_pow,mul_add,←mul_pow,id,hz,mul_comm,f.eu,f.len]
 have zero {t:F} {a b:F[X]} (tn:t≠0) (eq:C t*a=b)
   (univ:Universal S 1 b):Universal S 1 a:=by
  intro R _ _ σ x y nil hJ hU he
  have z:=univ R σ x y nil hJ hU he
  rw[←eq,map_mul] at z
  apply ((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp
  rw[mul_zero]
  exact z
 refine ⟨q,natDegree_C_mul_le _ _,by rw[←aa,natDegree_C_mul zn],
  by rw[←bb,natDegree_C_mul (pow_ne_zero _ zn)],zero zn aa ?_,zero (pow_ne_zero _ zn) bb ?_⟩
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hJ
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hU
def orbit (a b:ℕ) (u v:F[X]):Fin (a+1) ⊕ Fin (b+1)->F[X]
 | .inl i => u^(2^i.val)
 | .inr j => v^(2^j.val)
def labels (a b:ℕ) (lo hi:List BF64):Fin (a+1) ⊕ Fin (b+1)->List BF64
 | .inl i => shift i.val lo
 | .inr j => shift j.val hi
theorem u1d (η:BF64 →+* F) (lo hi:List BF64)
  (a b k m s j:ℕ) (f:Frame S (2^j) D (linear η hi) (linear η lo) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=2)
  (small:2^b*p.natDegree<2^s)
  (bB:2^a*S.U.natDegree<=2^(k+m)) (bD:2^b*S.J.natDegree<=2^(k+m))
  (dim:m<(a+1)+(b+1))
  (w:Fin (a+1) ⊕ Fin (b+1)->List BF64)
  (len:∀ i,s+(w i).length<=j)
  (inv:∀ i t,dot s (w i) (labels a b lo hi t)=if i=t then 1 else 0) :
  Cut S (2^k):=by
 obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f e0
 let u:=linear η lo+q^(2^j)
 let v:=linear η hi+q
 apply sparse_cut S (orbit a b u v) k m
 ·rintro (i|i)
  ·exact ((ueW η lo).add ((u1C (dq.trans dp)).twist j)).twist _
  ·exact ((ueW η hi).add (u1C (dq.trans dp))).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=a by omega))).trans bB
  ·change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=b by omega))).trans bD
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·apply recover η s w _ _ inv
  rintro i (t|t) n low high
  ·have nj:n< j:=high.trans_le (len i)
   rw[orbit,labels,←ujc]
   unfold u
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   by_contra ne
   rw[←pow_mul,Nat.mul_comm,pow_mul] at ne
   obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
   have rp:r≠0:=by intro rz;rw[rz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^n).ne' hr
   have ll:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero rp)
   have:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) nj
   omega
  ·rw[orbit,labels,←ujc]
   unfold v
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   apply coeff_eq_zero_of_natDegree_lt
   rw[natDegree_pow]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show t.val<=b by omega)) dq) (small.trans_le (Nat.pow_le_pow_right (by decide) low))
 ·simpa only [Fintype.card_sum,Fintype.card_fin] using dim
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAnt
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl ucP
open scoped BigOperators
set_option maxHeartbeats 250000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private def word (i:ℕ):BF64:=BF64.ofBitVec (BitVec.ofNat 64 (2^i))
private theorem word_mod (i:ℕ) (small:i<64) :
  BF64.toQuot (word i)=AdjoinRoot.mk BF64.basePoly (X^i):=by
 have unit:=BinaryField.toPoly_one_shiftLeft (w:=64) i small
 rw[Nat.shiftLeft_eq,one_mul] at unit
 unfold BF64.toQuot BF64.toPolyBF64 word
 rw[BF64.toBitVec_ofBitVec]
 exact congrArg (AdjoinRoot.mk BF64.basePoly) unit
private theorem word_power (i:ℕ) (small:i<64):word 1 ^ i=word i:=by
 apply BF64.toQuot_injective
 rw[BF64.toQuot_npow,word_mod _ small,word_mod 1 (by decide),pow_one,map_pow]
private theorem bG (k:ℕ) (h:0<k) (lo:k<=21) :
  word 1 ^ (2^k)≠word 1:=by
 intro eq
 let ι:=AdjoinRoot.mk BF64.basePoly
 have gen:ι X ^ (2^k)=ι X:=by
  have b:=congrArg BF64.toQuot eq
  rw[BF64.toQuot_npow,word_mod 1 (by decide),pow_one] at b
  exact b
 have fixed (p:(ZMod 2)[X]):ι p ^ (2^k)=ι p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
   rw[map_add,add_pow_char_pow _ _ 2 k,hp,hq]
  | monomial n c =>
   have zeroOrOne:c=0\/c=1:=by
    have bound:=c.val_lt
    have hv:c.val=0\/c.val=1:=by omega
    have e:=ZMod.natCast_zmod_val c
    rcases hv with hc|hc
    ·left;simpa [hc] using e.symm
    ·right;simpa [hc] using e.symm
   rw[← C_mul_X_pow_eq_monomial,map_mul,map_pow,mul_pow,pow_right_comm (ι X),gen]
   rcases zeroOrOne with rfl|rfl<;>simp
 have allElements (a:BF64):a ^ (2^k)=a:=by
  apply BF64.toQuot_injective
  rw[BF64.toQuot_npow]
  exact fixed (BF64.toPolyBF64 a)
 let p:BF64[X]:=X^(2^k)-X
 have two:1<2^k:=one_lt_pow₀ (by decide) h.ne'
 have pn:p≠0:=X_pow_sub_X_ne_zero two
 have inside:(Finset.univ:Finset BF64) ⊆ p.roots.toFinset:=by
  intro a _
  apply Multiset.mem_toFinset.mpr
  rw[mem_roots pn]
  simp[IsRoot,p,allElements]
 have cnt:=(Finset.card_le_card inside).trans
  (p.roots.toFinset_card_le.trans (card_roots' p))
 rw[Finset.card_univ,BF64.card_bf64] at cnt
 have dp:p.natDegree=2^k:=natDegree_X_pow_sub_X two
 rw[dp] at cnt
 exact (Nat.not_lt_of_ge cnt) (Nat.pow_lt_pow_right (by decide) (by omega))
private noncomputable def alpha:K:=algebraMap BF64 K (word 1)
private theorem alpha_root (i:ℕ) (small:i<=20):Ndom.eval (alpha ^ i)=0:=by
 have h:2^i<2^21:=Nat.pow_lt_pow_right (by decide) (by omega)
 have ha:alpha ^ i=BinaryIRSProfile.domain ⟨2^i,h⟩:=by
  unfold alpha
  rw[← map_pow,word_power i (by omega)]
  rfl
 rw[ha]
 exact ujw _
private theorem alpha_top (i:ℕ) (h:i<21):alpha^(2^21)≠alpha^(2^i):=by
 intro eq
 have cancel (j:ℕ) (u v:K) (e:u^(2^j)=v^(2^j)):u=v:=by
  induction j with
  | zero => simpa using e
  | succ j ih =>
   rw[pow_succ,pow_mul,pow_mul] at e
   exact ih (frobenius_inj K 2 e)
 have r:(alpha ^ (2^(21-i))) ^ (2^i)=alpha ^ (2^i):=by
  rw[← pow_mul,← pow_add,Nat.sub_add_cancel h.le,eq]
 have u:=cancel i _ _ r
 unfold alpha at u
 rw[← map_pow] at u
 exact bG (21-i) (by omega) (by omega) ((algebraMap BF64 K).injective u)
private theorem bH (p:K[X]) (z:K) (n i:ℕ)
  (lin:YSi p) (degree:p.natDegree=2^n) (root:p.eval (z^i)=0) :
  ∑ j∈Finset.range (n+1),p.coeff (2^j)*(z ^ (2^j)) ^ i=0:=by
 classical
 have pm:StrictMono (fun j:ℕ => (2:ℕ)^j):=
  fun _ _ hh => Nat.pow_lt_pow_right (by decide) hh
 have incl:p.support ⊆ (Finset.range (n+1)).image (fun j:ℕ => (2:ℕ)^j):=by
  intro u hn
  have nz:=mem_support_iff.mp hn
  obtain ⟨j,rfl⟩:=lin u nz
  have jle:=le_natDegree_of_ne_zero nz
  rw[degree] at jle
  have hj:j<n+1:=Nat.lt_succ_of_le (pm.le_iff_le.mp jle)
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
 rw[eval_eq_sum] at root
 unfold Polynomial.sum at root
 rw[Finset.sum_subset incl,Finset.sum_image pm.injective.injOn] at root
 ·simpa only [pow_right_comm z i] using root
 ·intro n _ no
  simp only[notMem_support_iff.mp no,zero_mul]
private theorem bI (f:K[X]) (z:K) (lin:YSi f)
  (deg:f.natDegree=2^21) (bB:∀ i:ℕ,i<=20->f.eval (z^i)=0) (p:K[X]) (hp:p.natDegree<=20) :
  ∑ j∈Finset.range (21+1),f.coeff (2^j)*p.eval (z^(2^j))=0:=by
 simp only[eval_eq_sum_range,Finset.mul_sum]
 rw[Finset.sum_comm]
 apply Finset.sum_eq_zero
 intro i hi
 have small:i<=20:=by have:=Finset.mem_range.mp hi;omega
 have e:=congrArg (fun z => p.coeff i*z) (bH f z 21 i lin deg (bB i small))
 simp only[Finset.mul_sum,mul_zero] at e
 rw[← e]
 apply Finset.sum_congr rfl
 intro j _
 ring
private theorem spectrum (f:K[X]) (z:K) (lin:YSi f)
  (deg:f.natDegree=2^21) (bB:∀ i:ℕ,i<=20->f.eval (z^i)=0)
  (bD:∀ i:ℕ,i<21->z^(2^21)≠z^(2^i)) (j:ℕ) (hj:j<=21):f.coeff (2^j)≠0:=by
 classical
 have top:f.coeff (2^21)≠0:=by
  have n:f≠0:=by
   intro hn
   have:=deg
   rw[hn,natDegree_zero] at this
   omega
  rw[show (2:ℕ)^21=f.natDegree from deg.symm]
  exact leadingCoeff_ne_zero.mpr n
 by_cases eq:j=21
 ·exact eq ▸ top
 have mem:j∈Finset.range 21:=Finset.mem_range.mpr (by omega)
 intro missing
 let s:=(Finset.range 21).erase j
 let q (k:ℕ):K[X]:=X-C (z^(2^k))
 let p:= ∏ k∈s,q k
 have hp:p.natDegree<=20:=by
  refine (natDegree_prod_le s q).trans ?_
  simp only[q,natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,s,
   Finset.card_erase_of_mem mem,Finset.card_range]
  decide
 have wt:=bI f z lin deg bB p hp
 rw[Finset.sum_eq_single_of_mem 21 (by decide)] at wt
 ·apply (mul_ne_zero top _) wt
  unfold p
  rw[eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have kh:=Finset.mem_range.mp (Finset.mem_erase.mp hk).2
  simpa [q] using sub_ne_zero.mpr (bD k kh)
 ·intro k hk kt
  by_cases ej:k=j
  ·rw[ej,missing,zero_mul]
  have m:k∈s:=Finset.mem_erase.mpr ⟨ej,Finset.mem_range.mpr (by
   have:=Finset.mem_range.mp hk
   omega)⟩
  have val:p.eval (z^(2^k))=0:=by
   unfold p
   rw[eval_prod]
   exact Finset.prod_eq_zero m (by simp[q])
  rw[val,mul_zero]
def YMx (f:K[X]):Prop:= ∀ j:ℕ,j<=21->f.coeff (2^j)≠0
private theorem ao (f:K[X]) (lin:YSi f) (d:f.natDegree=2^21)
  (r:∀ i:ℕ,i<=20->f.eval (alpha^i)=0):YMx f:=
 spectrum f alpha lin d r alpha_top
theorem YMS:YMx Ndom:=
 ao Ndom (Eq.mp (congrArg YSi upX)
  (uzT 21 le_rfl).1) udu alpha_root
end ProximityPrize.SubmissionBinaryLower.uAnt
end
end UnitGroupOfLocatorSpectrum6422
section UnitGroupOfTerminalJetRank9144
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
open ucw
section
variable {P:ℕ} {E p q f g:F[X]}
structure Pattern (P:ℕ) (E p f:F[X]):Prop where
 sparse:Sparse f
 at_off: ∀ i,¬ P∣i->p.coeff (E.natDegree+i)=E.leadingCoeff*f.coeff i
theorem Pattern.add (a:Pattern P E p f) (b:Pattern P E q g):
  Pattern P E (p+q) (f+g):=by
 refine ⟨a.sparse.add b.sparse,?_⟩
 intro i hi
 rw[coeff_add,coeff_add,a.at_off i hi,b.at_off i hi,mul_add]
theorem Pattern.scale (a:Pattern P E p f) (z:F):
  Pattern P E (C z*p) (C z*f):=by
 constructor
 ·intro i hi hn
  rw[coeff_C_mul] at hn
  exact a.sparse i hi (right_ne_zero_of_mul hn)
 intro i hi
 rw[coeff_C_mul,coeff_C_mul,a.at_off i hi,mul_left_comm]
theorem Pattern.degree (a:Pattern P E p f) (i:ℕ) (di:p.natDegree=E.natDegree+i)
  (ip:0 < i) (np: ¬ P∣i): ∃ t,i=2^t:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at di;omega
 have hc:p.coeff p.natDegree≠0:=leadingCoeff_ne_zero.mpr pn
 rw[di,a.at_off i np] at hc
 exact a.sparse i ip (right_ne_zero_of_mul hc)
theorem Pattern.skip (a:Pattern P E p f) (u v:ℕ)
  (cap:p.natDegree<E.natDegree+v)
  (gap: ∀ i:ℕ,u < i->i<v-> ¬P∣i/\¬∃ j,i=2^j):
  p.natDegree<=E.natDegree+u:=by
 by_contra! h
 obtain ⟨np,nj⟩:=gap (p.natDegree-E.natDegree) (by omega) (by omega)
 exact nj (a.degree _ (by omega) (by omega) np)
theorem Pattern.cancel (a:Pattern P E p f) (b:Pattern P E q g)
  (u v:ℕ) (cap:p.natDegree<=E.natDegree+v) (dq:q.natDegree=E.natDegree+v)
  (pos:0< v) (gap: ∀ i:ℕ,u < i->i<v-> ¬P∣i/\¬∃ j,i=2^j):
  ∃ z,(p+C z*q).natDegree<=E.natDegree+u:=by
 let z:= -p.coeff (E.natDegree+v)/q.leadingCoeff
 refine ⟨z,(a.add (b.scale z)).skip u v ?_ gap⟩
 have le:(p+C z*q).natDegree<=E.natDegree+v:=
  (natDegree_add_le _ _).trans (max_le cap ((natDegree_C_mul_le _ _).trans dq.le))
 by_contra! h
 have eq:(p+C z*q).natDegree=E.natDegree+v:=by omega
 have n:p+C z*q≠0:=by intro hn;rw[hn,natDegree_zero] at eq;omega
 have nz:(p+C z*q).coeff (p+C z*q).natDegree≠0:=leadingCoeff_ne_zero.mpr n
 apply nz
 have qn:q≠0:=by intro z;rw[z,natDegree_zero] at dq;omega
 rw[eq,coeff_add,coeff_C_mul,show q.coeff (E.natDegree+v)=q.leadingCoeff by rw[←dq];rfl,
  div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr qn),add_neg_cancel]
variable [CharP F 2]
theorem pure_coeff (E:F[X]) (j i:ℕ) (ni: ¬ 2^j∣i):(E^(2^j)).coeff i=0:=by
 by_contra ne
 obtain ⟨r,h,_⟩:=uiL _ _ _ ne
 exact ni ⟨r,by rwa [Nat.mul_comm]⟩
theorem YMM (e f:F[X]) (j:ℕ) (sf:Sparse f):
  Pattern (2^j) (e^(2^j)) (e^(2^j)*f) f:=by
 let E:=e^(2^j)
 have pd:2^j∣E.natDegree:=by rw[show E.natDegree=2^j*e.natDegree from natDegree_pow _ _];exact dvd_mul_right _ _
 refine ⟨sf,?_⟩
 intro i ni
 change (E*f).coeff (E.natDegree+i)=E.leadingCoeff*f.coeff i
 rw[coeff_mul,Finset.sum_eq_single (E.natDegree,i)]
 ·rfl
 ·rintro ⟨u,v⟩ mem ne
  have eq:u+v=E.natDegree+i:=Finset.mem_antidiagonal.mp mem
  change E.coeff u*f.coeff v=0
  by_cases c:E.coeff u=0
  ·rw[c,zero_mul]
  by_cases d:f.coeff v=0
  ·rw[d,mul_zero]
  have vu:u<E.natDegree:=by
   have:=le_natDegree_of_ne_zero c
   by_contra! h
   apply ne
   exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  obtain ⟨r,hr,_⟩:=uiL _ _ _ c
  have ud:2^j∣u:=⟨r,by rwa [Nat.mul_comm]⟩
  have dv:2^j∣E.natDegree-u:=Nat.dvd_sub pd ud
  have ll:=Nat.le_of_dvd (show 0< E.natDegree-u by omega) dv
  obtain ⟨k,hk⟩:=sf v (by omega) d
  have le:j<=k:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp (by omega)
  have vd:2^j∣v:=by rw[hk];exact pow_dvd_pow _ le
  have m:=dvd_add ud vd
  rw[eq] at m
  exact False.elim (ni ((Nat.dvd_add_right pd).mp m))
 ·intro notMem
  exact False.elim (notMem (Finset.mem_antidiagonal.mpr rfl))
end
section
variable {S:Source F} {P D r:ℕ} {h l p:F[X]} [CharP F 2]
def denom (S:Source F) (r:ℕ):=(S.e^S.ℓ)^r
def jet (S:Source F) (r i:ℕ):=(S.e^S.ℓ)^(r-i)*S.U^i
omit [CharP F 2] in
theorem denom_deg (S:Source F) (r:ℕ):
  (denom S r).natDegree=r*(S.ℓ*S.e.natDegree):=by
 rw[denom,natDegree_pow,natDegree_pow]
omit [CharP F 2] in
theorem denom_ne (S:Source F) (r:ℕ) (en:S.e≠0):denom S r≠0:=
 pow_ne_zero _ (pow_ne_zero _ en)
omit [CharP F 2] in
theorem Frame.jet_deg (f:Frame S P D h l p) {T i r:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T) (le:i<=r):
  (jet S r i).natDegree=(denom S r).natDegree+i*T:=by
 rw[jet,natDegree_mul (pow_ne_zero _ (pow_ne_zero _ f.en)) (pow_ne_zero _ f.un),natDegree_pow,
  natDegree_pow,natDegree_pow,dt,denom_deg,f.len,Nat.mul_add,← Nat.add_assoc,← Nat.add_mul,
  Nat.sub_add_cancel le]
omit [CharP F 2] in
theorem Frame.jet_pack (f:Frame S P D h l p) {i r:ℕ} (le:i<=r):
  Packed S 0 (r*S.ℓ) 0 (jet S r i):=by
 obtain ⟨_,_,u,e⟩:=f.pack le_rfl
 have t:=(e.pow (r-i)).mul (u.pow i)
 rw[Nat.mul_zero,Nat.mul_zero,zero_add,←Nat.add_mul,Nat.sub_add_cancel le] at t
 exact t
omit [CharP F 2] in
theorem Frame.denom_pack (f:Frame S P D h l p) (r:ℕ):
  Packed S 0 (r*S.ℓ) 0 (denom S r):=by
 obtain ⟨_,_,_,e⟩:=f.pack le_rfl
 simpa [denom] using e.pow r
theorem Frame.pattern (f:Frame S P D h l p) {q:F[X]} (sq:Sparse q) (r:ℕ):
  Pattern P (denom S r) (denom S r*q) q:=by
 obtain ⟨j,hj⟩:=f.pow
 unfold denom
 rw[f.len,hj,←pow_mul,Nat.mul_comm,pow_mul]
 exact YMM _ _ _ sq
theorem Frame.jet_pattern (f:Frame S P D h l p) (sl:Sparse l) (i r:ℕ) (le:2^i<=r):
  Pattern P (denom S r) (jet S r (2^i)) (l^(2^i)):=by
 let V:=(S.e^(r-2^i))*p^(2^i)
 have eq:jet S r (2^i)=denom S r*l^(2^i)+V^S.ℓ:=by
  unfold jet denom V
  rw[f.eu,add_pow_char_pow _ _ 2,mul_pow,mul_add,mul_pow]
  congr 1
  ·rw[mul_left_comm _ (l^(2^i)),←pow_add,Nat.sub_add_cancel le,mul_comm]
  ·rw[←pow_mul S.e,←pow_mul p,←pow_mul S.e,←pow_mul p,Nat.mul_comm S.ℓ,
    Nat.mul_comm S.ℓ]
 rw[eq]
 have zero:Pattern P (denom S r) (V^S.ℓ) 0:=by
  refine ⟨fun i _ ne=> False.elim (ne (coeff_zero _)),?_⟩
  intro k nk
  rw[coeff_zero,mul_zero]
  obtain ⟨j,hj⟩:=f.pow
  rw[f.len,hj]
  apply pure_coeff
  rw[denom_deg,f.len,←hj]
  have div:P∣r*(P*S.e.natDegree):=dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact fun z=> nk ((Nat.dvd_add_right div).mp z)
 simpa only [add_zero] using (f.pattern (sl.twist i) r).add zero
def Offset (S:Source F) (P r:ℕ) (h:F[X]) (η:BF64 →+* F)
  (w:List BF64) (v:ℕ):Prop:=
 ∃ q g:F[X],Packed S 0 (r*S.ℓ) 0 q/\
  Pattern P (denom S r) (denom S r*h+q) g/\YKS η 6 w g=1/\
  (denom S r*h+q).natDegree<=(denom S r).natDegree+v
variable {η:BF64 →+* F} {w:List BF64}
theorem Frame.start (f:Frame S P D h l p) (sh:Sparse h)
  (hd:h.natDegree<=D) (id:YKS η 6 w h=1) (r:ℕ):Offset S P r h η w D:=by
 have z:Packed S 0 (r*S.ℓ) 0 (0:F[X]):=by simpa using (f.denom_pack r).scale 0
 refine ⟨0,h,z,by simpa using f.pattern sh r,id,?_⟩
 rw[add_zero]
 exact natDegree_mul_le.trans (Nat.add_le_add_left hd _)
theorem Frame.reduce (f:Frame S P D h l p) (sl:Sparse l) {T v:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T) (i:ℕ) (le:2^i<=r)
  (drop:YKS η 6 w (l^(2^i))=0)
  (u:ℕ) (off:Offset S P r h η w v) (eq:v=2^i*T) (pos:0< v)
  (gap: ∀ m:ℕ,u < m->m<v-> ¬P∣m/\¬∃ j,m=2^j):
  Offset S P r h η w u:=by
 obtain ⟨q,g,z,pt,rd,d⟩:=off
 obtain ⟨a,da⟩:=pt.cancel (f.jet_pattern sl i r le) u v d (by rw[eq,f.jet_deg dt le]) pos gap
 let Q:=jet S r (2^i)
 refine ⟨q+C a*Q,g+C a*(l^(2^i)),z.add ((f.jet_pack le).scale a),?_,?_,?_⟩
 ·rw[←add_assoc]
  exact pt.add ((f.jet_pattern sl i r le).scale a)
 ·rw[read_add,rd,read_scale,drop,mul_zero,add_zero]
 rw[←add_assoc]
 exact da
end
section
variable {S:Source F} {P D r:ℕ} {h l p:F[X]} {η:BF64 →+* F} {w:List BF64}
theorem Frame.finish (f:Frame S P D h l p) {d c v:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (len:2^(6+w.length)<=P) (off:Offset S P r h η w v):
  ∃ T:ℕ,64<=T/\T<=v/\Offset S P r h η w T/\Axis S 1 (r*P) c (d+r*(P*d)) T:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=off
 let E:=denom S r
 let H:=E*h+q
 have en:E≠0:=denom_ne S r f.en
 have de:E.natDegree=r*(P*d):=by unfold E;rw[denom_deg,f.len,ed]
 have low:E.natDegree+64<=H.natDegree:=by
  by_contra! sm
  have eq:YKS η 6 w g=YKS η 6 w 0:=by
   apply read_agree
   intro i lo hi
   have m:(2:ℕ)^i<P:=(Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hi).trans_le len
   have np: ¬P∣2^i:=fun u=> (not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
   have ll:64<=(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
   have top:H.coeff (E.natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   have c0:E.leadingCoeff*g.coeff (2^i)=0:=(pt.at_off _ np).symm.trans top
   rw[coeff_zero]
   exact (mul_eq_zero.mp c0).resolve_left (leadingCoeff_ne_zero.mpr en)
  rw[rd,read_zero] at eq
  exact one_ne_zero eq
 let T:=H.natDegree-E.natDegree
 have hd:H.natDegree=E.natDegree+T:=by unfold T;omega
 have tlo:64<=T:=by omega
 have thi:T<=v:=by change H.natDegree<=E.natDegree+v at dg;omega
 have hn:H≠0:=by intro z;rw[z,natDegree_zero] at low;omega
 obtain ⟨a,b,_,_⟩:=f.pack (c:=c) (by rwa [ed])
 have base:Packed S 1 (r*P) c (S.e*E):=by
  simpa only [add_zero,zero_add,f.len] using b.mul (f.denom_pack r)
 have both:Packed S 1 (r*P) c (S.J*E+S.e*q):=by
  simpa only [add_zero,zero_add,f.len] using (a.mul (f.denom_pack r)).add (b.mul z)
 have top:(S.J*E+S.e*q).natDegree=d+r*(P*d)+T:=by
  have id:S.J*E+S.e*q=S.e*H+p*E:=by unfold H;rw[f.ej];ring
  have dl:(S.e*H).natDegree=d+r*(P*d)+T:=by
   rw[natDegree_mul f.en hn,hd,ed,de,add_assoc]
  have lt:(p*E).natDegree<(S.e*H).natDegree:=
   natDegree_mul_le.trans_lt (by rw[dl,de];omega)
  rw[id,natDegree_add_eq_left_of_natDegree_lt lt,dl]
 have nz:S.J*E+S.e*q≠0:=by intro ht;rw[ht,natDegree_zero] at top;omega
 exact ⟨T,tlo,thi,⟨q,g,z,pt,rd,hd.le⟩,⟨_,mul_ne_zero f.en en,by rw[natDegree_mul f.en en,ed,de],base⟩,⟨_,nz,top,both⟩⟩
theorem Offset.skip {u v:ℕ} (a:Offset S P r h η w u) (k:ℕ) (lt:u<v)
  (gap: ∀ i:ℕ,k < i->i<v-> ¬P∣i/\¬∃ j,i=2^j):
  Offset S P r h η w k:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=a
 exact ⟨q,g,z,pt,rd,pt.skip k v (by omega) gap⟩
theorem power_gap (j n:ℕ) (lo:2^j< n) (hi:n<2^(j+1)): ¬∃ k,n=2^k:=by
 rintro ⟨k,rfl⟩
 have hj:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp lo
 have hk:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp hi
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
section
def row0:List BF64:=[1]
def row1:List BF64:=[1,1]
def row2:List BF64:=[elt 6,elt 7,1]
def row3:List BF64:=[elt 1904,elt 1548,elt 381,1]
def row4:List BF64:=[elt 30419859456,elt 27809084160,elt 6135330512,elt 18316753,1]
def row5:List BF64:=[elt 0x154747099dc3c307,elt 0x16f039d780c938f,elt 0x6aadc015798ce041,elt 0x7f9293fce19261d2,elt 78557346251526426,1]
def row6:List BF64:=[elt 0x702c3c1a8535c8ad,elt 0x74bb28af28a8e5fe,elt 0x39901841a1e53c6c,elt 0xea9b3c79ec9d3a89,elt 0xb0bd1577c51bc9d6,elt 0x672125fa25fee261,1]
def zyR:List BF64:=[elt 0x3e5e0eaae4d4010d,elt 0x9fe0a8e2a5dafa3c,elt 0x6dc096ee9e6f9091,elt 0x25686baf77101917,elt 0x2f79f22ded00e96b,elt 0x66d34f5faa9deca9,elt 0xa0bce67befec7774,1]
def zyS:List BF64:=[elt 0x9e63a0f1fb030687,elt 0x2f987caec214a3d,elt 0xf80a57c11edf63d0,elt 0x9ada6c928ee3b559,elt 0xc48cad594ca2eae2,elt 0x2d5a2c9553f19097,elt 0xe0df1905fb63ce26,elt 0xf74384a1632e2e61,1]
def zyT:List BF64:=[elt 0x9313fb572d6691c2,elt 0xfb431e0d54c61733,elt 0xf2fe1058c8296ebd,elt 0xae8e8dff323451f7,elt 0x92834ac7da599c40,elt 0xb0758ce3a99239c2,elt 0x95d7d10a40e30474,elt 0xfbc42a46d21d6b12,elt 0x78c545956288735e,1]
def zyE:List BF64:=[elt 0xc7d938bb553a0f06,elt 0xd5314eac93c45bc8,elt 0xdd7e994101ce6597,elt 0xde9a56f71620b81d,elt 0xd127a419cd9c6d2f,elt 0xafee453e1ce08aa1,elt 0x1aa3b0b10d736089,elt 0x761582e4b362b6eb,elt 0x461157e00a4f594,elt 0x7127fadbed94d3d,1]
def zyF:List BF64:=[elt 0x58636c8ad84a7e58,elt 0xa799f46eeaea0a26,elt 0x8b1cc0064dda9dc8,elt 0x7fa6362ce172b8f0,elt 0xf82889464de01c87,elt 0xbeda4f235c74a1da,elt 0x19c337e4a9a001c9,elt 0x894b22c3d0f8b3a0,elt 0x4a2758f888ffd0aa,elt 0xbedb04cc1534b6e6,elt 0x29c6e1b86b0f383f,1]
def zyG:List BF64:=[elt 0xc1b83a05a55b4f1a,elt 0xc89109c2bcfdad32,elt 0x1b307da9f53e4adf,elt 0x91a3886c0967605c,elt 0xb1b9c4706c905b8e,elt 0x1a16304b5c9d6b8f,elt 0xb3d27d5f9450d8ab,elt 0x61275bf083b18199,elt 0xee8d29d6dcf8095b,elt 0xa2e32dbffa2edd8e,elt 0x189b34013bdafbf3,elt 0xae1524fedf1f8ebf,1]
def zyH:List BF64:=[elt 0x1c2aa540561364b5,elt 0xd9bccffb90d44e4a,elt 0x4f036fa2315cd80f,elt 0x674d56ac00ee2ba1,elt 0x26c06c4070c69fa7,elt 0xeedf235dd074fd96,elt 0xfb30cdee17d541cf,elt 0x7efce4de5b811560,elt 0xe802fdebb0193874,elt 0x49dbc6487fc70a3c,elt 0xfc1899b34ee36e0c,elt 0x723465f3cd8b1a8,elt 0xfae9d1d7a6760222,1]
def zyI:List BF64:=[elt 0xcc76f2cb15a185d7,elt 0x86004c9bc8d1d811,elt 0x95cb7fc3ba4ec786,elt 0x7d031c46bcf4834,elt 0x3124d0bd8fff37b7,elt 0x6090370b12ce8d12,elt 0x9a4235d70abe782d,elt 0xa7f9dc1106c04fbd,elt 0xf1fddfad0309279b,elt 0x35b1270b23019410,elt 0x780f961c787b88d0,elt 0x4692245cca712855,elt 0x3702ef20c8f8f6df,elt 0x79b15be1c744ba91,1]
def zyJ:List BF64:=[elt 0x37404fe2de19bdca,elt 0x58f51619c0746de5,elt 0x342092e8e46ee93d,elt 0x72546ecc4f77cc53,elt 0x5930204f7fdbcc81,elt 0xdc197b36fee38554,elt 0x77030ea1d3b27775,elt 0x7a4d4932a58e6ed5,elt 0x9938f9d1c1e4f551,elt 0x84a6c113455b0983,elt 0x2deed78cdd1bb9af,elt 0x8694ed1fcdc85986,elt 0x4bf6aa3817a6f5c9,elt 0xcb71df64ce9735b7,elt 0x97c5ce380f2d79b0,1]
def zyK:List BF64:=[elt 0xe872f1bbd0d2b484,elt 0x62e3477166314d9f,elt 0x914d6939cfb824f0,elt 0x21b700b73618baf1,elt 0xbdb5636694d71a7e,elt 0xf1381a4047a4c974,elt 0x2f94efe55b9720bb,elt 0x332cc0c2b8cb4e3f,elt 0x94108248c3d28352,elt 0x1f8a34fed4a8ec89,elt 0x2588bb326f88b964,elt 0x3f8ca9aa9b1f7191,elt 5743121476547604,elt 0x3362683cc389d65a,elt 0xb83c7a7b6caa385e,elt 0x708a587a982067ab,1]
def zyL:List BF64:=[elt 0xd945cc5646822e4d,elt 0xc179f1656336524b,elt 0x456cf1223dde65f4,elt 0x11f56b10c6842f2a,elt 0xe81f5ebb6ee1a10b,elt 0x1b912e8bef59c0c1,elt 0xac48362e3952428b,elt 0xc6a97f8d39689ef8,elt 0x8ee90e3209478e7b,elt 0x2d27d924addd166c,elt 0xd4612b1d0fb0a0b2,elt 0x222a7690b08d1cc3,elt 0x7ed7f47049fef4a0,elt 0x59eb3d9cfd69148a,elt 0x62fb12eb5fa5246f,elt 0x7a24bf0657cdf9db,elt 0xbfac7008f8349298,1]
def zyM:List BF64:=[elt 0x52c10ec591d9bdec,elt 0xe3dce103169e5ee7,elt 0x20197919c66af117,elt 0xb84370ebbfb91853,elt 0xffd4c1e43d983c4d,elt 0x4355b3db0e9df456,elt 0x54edcc7a53474f34,elt 0x31a89366cda70bb4,elt 0xa12dea61ee86f2f6,elt 0x6fffbcdc2ac972f6,elt 0x922107d92713d0cd,elt 0x5e74f6d15664b093,elt 0x238e9114dc9bffad,elt 0x45ead02e49aa8980,elt 0x39cace609f8ed3ac,elt 0xc29955d75127ff84,elt 0x8585bc4b651eb62,elt 0x676bedeb0b80d7ec,1]
def zyN:List BF64:=[elt 0x7f849034fc8d3d42,elt 0xd4e36c489ad7cd09,elt 0x965d6576925c8f5b,elt 0xefc79f674385f661,elt 0xe564e900551b99e1,elt 0x869e632524fd2bb5,elt 0x4d3c3b8b3b3368ea,elt 0x8e0f1daf8ee54f2a,elt 0x35b4dc70320068aa,elt 0x12259a87f6933a0d,elt 0x138cc455a900ff7a,elt 0x4d2ae0cc5e0d625a,elt 0x213505745e2cbe20,elt 0x8f3eb7c14d4da0b3,elt 0x609a77f8fdb64dc2,elt 0x606d253a53486090,elt 0xb56140170998faf1,elt 0x7cc568fbb40e2ffe,elt 0x6c5b0099402435ad,1]
def zyO:List BF64:=[elt 0x8d59b98c689a0180,elt 0x7f223398b5fcb9b6,elt 0xe5a4af0ce89c9212,elt 0x17ab9f464063017,elt 0xc923fd6b81cae623,elt 0x38f06ab7b0c4c8fc,elt 0x811108114e6eb637,elt 0x962610726aa7f289,elt 0xb85185dbcc53f99c,elt 0x6eaeb94b1fa09430,elt 0xede0774566593182,elt 0xe1ee0813f462acf7,elt 0x1d7cc744df86ca1,elt 0x7bef5eeb1f4f121d,elt 0x21af63a996032faf,elt 0xfb7a5cc6a1c595fd,elt 0x3bec94fe7f529485,elt 0xb2889233cfaadedd,elt 0x792a7a91079846fd,elt 0x7a138139d7e248c1,1]
def YKR:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b,elt 92055202510182831,elt 0xcae13fee7303b66b,elt 0x78f2133006bd2ed8,elt 0xe2b6511b9f9100c5,elt 0x8b6bbf6fe1aa8b3e,elt 0xdcc642072daeec7c,elt 0x1738901e6edc6283,elt 0x7841208c6a88ed24,elt 0xceba108d363f63e,elt 0xac2945c98e28485c,1]
theorem zz5:succ row0 (elt (2^0))=row1:=by decide +kernel
theorem YMC:succ row1 (elt (2^1))=row2:=by decide +kernel
theorem YMw:succ row2 (elt (2^2))=row3:=by decide +kernel
theorem zz6:succ row3 (elt (2^3))=row4:=by decide +kernel
theorem zz7:succ row4 (elt (2^4))=row5:=by decide +kernel
theorem zz8:succ row5 (elt (2^5))=row6:=by decide +kernel
theorem step6:succ row6 (elt (2^6))=zyR:=by decide +kernel
theorem zz9:succ zyR (elt (2^7))=zyS:=by decide +kernel
theorem zza:succ zyS (elt (2^8))=zyT:=by decide +kernel
theorem zzb:succ zyT (elt (2^9))=zyE:=by decide +kernel
theorem zyU:succ zyE (elt (2^10))=zyF:=by decide +kernel
theorem zyV:succ zyF (elt (2^11))=zyG:=by decide +kernel
theorem zyW:succ zyG (elt (2^12))=zyH:=by decide +kernel
theorem zyX:succ zyH (elt (2^13))=zyI:=by decide +kernel
theorem zyY:succ zyI (elt (2^14))=zyJ:=by decide +kernel
theorem zyZ:succ zyJ (elt (2^15))=zyK:=by decide +kernel
theorem zz0:succ zyK (elt (2^16))=zyL:=by decide +kernel
theorem zz1:succ zyL (elt (2^17))=zyM:=by decide +kernel
theorem zz2:succ zyM (elt (2^18))=zyN:=by decide +kernel
theorem zz3:succ zyN (elt (2^19))=zyO:=by decide +kernel
theorem zz4:succ zyO (elt (2^20))=YKR:=by decide +kernel
theorem tower_row:tower 21=YKR:=by
 have zero:tower 0=row0:=rfl
 have p0:tower 1=row1:=by rw[tower,zero,zz5]
 have p1:tower 2=row2:=by rw[tower,p0,YMC]
 have p2:tower 3=row3:=by rw[tower,p1,YMw]
 have p3:tower 4=row4:=by rw[tower,p2,zz6]
 have p4:tower 5=row5:=by rw[tower,p3,zz7]
 have p5:tower 6=row6:=by rw[tower,p4,zz8]
 have p6:tower 7=zyR:=by rw[tower,p5,step6]
 have p7:tower 8=zyS:=by rw[tower,p6,zz9]
 have p8:tower 9=zyT:=by rw[tower,p7,zza]
 have p9:tower 10=zyE:=by rw[tower,p8,zzb]
 have p10:tower 11=zyF:=by rw[tower,p9,zyU]
 have p11:tower 12=zyG:=by rw[tower,p10,zyV]
 have p12:tower 13=zyH:=by rw[tower,p11,zyW]
 have p13:tower 14=zyI:=by rw[tower,p12,zyX]
 have p14:tower 15=zyJ:=by rw[tower,p13,zyY]
 have p15:tower 16=zyK:=by rw[tower,p14,zyZ]
 have p16:tower 17=zyL:=by rw[tower,p15,zz0]
 have p17:tower 18=zyM:=by rw[tower,p16,zz1]
 have p18:tower 19=zyN:=by rw[tower,p17,zz2]
 have p19:tower 20=zyO:=by rw[tower,p18,zz3]
 have p20:tower 21=YKR:=by rw[tower,p19,zz4]
 exact p20
end
section
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def low7:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f]
theorem uqC:low7.length<=8+1/\YKN low7 8 ≠ 0:=by decide +kernel
def high7:List BF64:=[elt 0x6b8b66eef6d71cca,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,1]
theorem YMJ:high7.length<=12+1/\YKN high7 12 ≠ 0:=by decide +kernel
private theorem bJ:YKR=plus low7 (shift 9 high7):=by decide +kernel
theorem YMt:Ndom=linear emb low7+(linear emb high7)^(2^9):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,bJ,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Lo" => (linear η low7)
local notation "Hi" => (linear η high7)
section
private def w7:List BF64:=[elt 0x340998b1cd2f49b4,elt 0x691a97499f4f8326,elt 0xb2a7395cf23ed6a1]
private theorem bK:YKS η 6 w7 Hi=1:=by
 rw[ui0,show dot 6 w7 high7=1 by decide +kernel,map_one]
private theorem aZ:YKS η 6 w7 (Lo^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 w7 (shift 0 low7)=0 by decide +kernel,map_zero]
private theorem bE:YKS η 6 w7 (Lo^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 w7 (shift 1 low7)=0 by decide +kernel,map_zero]
theorem zze (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):
  ∃ V:ℕ,64<=V/\(V<=1984\/2112<=V/\V<=3584)/\Axis S 1 (2*512) c (d+2*(512*d)) V:=by
 have hd:(Hi).natDegree<=4096:=ujC η high7 12 (by decide)
 have st:=f.start (ueW η high7) hd (bK η) 2
 have bB:=f.reduce (ueW η low7) dt 1 (by decide)
  (bE η) 3584 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
 by_cases sm:Offset S 512 2 Hi η w7 2048
 ·have bD:=f.reduce (ueW η low7) dt 0 (by decide)
    (aZ η) 1984 sm (by decide) (by decide) (by
     intro m lo hi
     exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
  obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) bD
  exact ⟨V,l,Or.inl u,a⟩
 obtain ⟨V,l,u,off,a⟩:=f.finish ed cc pd (by decide) bB
 refine ⟨V,l,Or.inr ⟨?_,u⟩,a⟩
 by_contra! hV
 exact sm (off.skip 2048 hV (by
  intro m lo hi
  exact ⟨by omega,power_gap 11 m lo (by omega)⟩))
theorem zzf (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+4096):
  ∃ V:ℕ,64<=V/\V<=4032/\Axis S 1 (1*512) c (d+1*(512*d)) V:=by
 have hd:(Hi).natDegree<=4096:=ujC η high7 12 (by decide)
 have st:=f.start (ueW η high7) hd (bK η) 1
 have bB:=f.reduce (ueW η low7) dt 0 (by decide)
  (aZ η) 4032 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) bB
 exact ⟨V,l,by omega,a⟩
end
section
private theorem bL (f:Frame S 512 4096 Hi Lo p)
  (lo:2<=S.e.natDegree) (hi:S.e.natDegree<=7)
  (dt:S.U.natDegree=512*S.e.natDegree+256):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=14:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 255 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem bM (f:Frame S 512 4096 Hi Lo p)
  (lo:2<=S.e.natDegree) (hi:S.e.natDegree<=7)
  (dt:S.U.natDegree=512*S.e.natDegree+512):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=15:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem bN (f:Frame S 512 4096 Hi Lo p)
  (lo:1<=S.e.natDegree) (hi:S.e.natDegree<=6)
  (dt:S.U.natDegree=512*S.e.natDegree+1024):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=14:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 2 3 0 1023 11 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem bO (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=5)
  (dt:S.U.natDegree=512*S.e.natDegree+1536):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=13:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem bP (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=1)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=6:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=zze η f rfl cc (by omega) dt
 apply grid u v w 1 1 1 63 6 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem bQ (f:Frame S 512 4096 Hi Lo p)
  (lo:2<=S.e.natDegree) (hi:S.e.natDegree<=4)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=12:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 8 1 0 2047 17 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem bV (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=3)
  (dt:S.U.natDegree=512*S.e.natDegree+2560):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=11:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem bW (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=2)
  (dt:S.U.natDegree=512*S.e.natDegree+3072):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=10:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 1023 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem bY (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=1)
  (dt:S.U.natDegree=512*S.e.natDegree+3584):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=9:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 2 0 511 5 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem bZ (f:Frame S 512 4096 Hi Lo p)
  (lo:0<=S.e.natDegree) (hi:S.e.natDegree<=0)
  (dt:S.U.natDegree=512*S.e.natDegree+4096):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=8:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=zzf η f rfl cc (by omega) dt
 apply grid u v w 1 0 1 63 3 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem YMF (f:Frame S 512 4096 Hi Lo p) (le:S.U.natDegree<=4096):
  Cut S (430+59*S.U.natDegree/100):=by
 by_cases sm:S.U.natDegree<=1024
 ·exact f.direct _ (by omega)
 have:=f.top
 have options:S.U.natDegree=512*S.e.natDegree+256\/
   S.U.natDegree=512*S.e.natDegree+512\/S.U.natDegree=512*S.e.natDegree+1024\/
   S.U.natDegree=512*S.e.natDegree+1536\/S.U.natDegree=512*S.e.natDegree+2048\/
   S.U.natDegree=512*S.e.natDegree+2560\/S.U.natDegree=512*S.e.natDegree+3072\/
   S.U.natDegree=512*S.e.natDegree+3584\/S.U.natDegree=512*S.e.natDegree+4096:=by omega
 rcases options with a|a|a|a|a|a|a|a|a
 ·exact bL η f (by omega) (by omega) a
 ·exact bM η f (by omega) (by omega) a
 ·exact bN η f (by omega) (by omega) a
 ·exact bO η f (by omega) (by omega) a
 ·by_cases s:S.e.natDegree<=1
  ·exact bP η f (by omega) s a
  exact bQ η f (by omega) (by omega) a
 ·exact bV η f (by omega) (by omega) a
 ·exact bW η f (by omega) (by omega) a
 ·exact bY η f (by omega) (by omega) a
 ·exact bZ η f (by omega) (by omega) a
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def low8:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d]
theorem u4D:low8.length<=9+1/\YKN low8 9 ≠ 0:=by decide +kernel
def high8:List BF64:=[elt 0x144b5c30139c72cf,elt 0xba892c8281fe1791,elt 0x20399388855af087,elt 0x6618a4df3a24ef8e,elt 0x6e083eb69e0f641,elt 0x68c5efa377dbfcc1,elt 0x61d1281e41402fc7,elt 0xf84155a21e844293,elt 0x640fbac5859b3f72,elt 0x57240316b1bb3494,elt 0xfaa6f0e06e0ae43d,1]
theorem YMK:high8.length<=11+1/\YKN high8 11 ≠ 0:=by decide +kernel
private theorem c9:YKR=plus low8 (shift 10 high8):=by decide +kernel
theorem YMA:Ndom=linear emb low8+(linear emb high8)^(2^10):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,c9,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def ap:List BF64:=[elt 0x6f5998134ea181ae,elt 0xd70e07544ddaa42e,elt 0x3746f373b58a8380,elt 0x5a046fe573b1194f,elt 0x6d3e58d8bce95592,elt 0x9eade8aadb178550,elt 0x486cda0dfb1c1d5a,elt 0x1c07428ec5101638,elt 0xf6ea26321eae24d2,elt 0xbf6bfe2002cc9064,elt 0x988beb5931d66d8c]
private theorem cg:combine 2 (elt 0x6e89581a8bef1f64) (elt 1) high8 low8=ap ++ List.replicate 1 0:=by decide +kernel
private def aq:List BF64:=[elt 0xa6d7f05cfd364948,elt 0x3440d7afce72566e,elt 0xd50f1697cac6b8e3,elt 0xd06ccff1d9782e04,elt 0x3be5b6f1e8326d94,elt 0x1d37bbd323a77742,elt 0xa40ebbda38f4f492,elt 0x799f249cecbd86aa,elt 0xb0fd6037a2c8ad68,elt 0xbef7aec4a5dbf5b5]
private theorem ch:combine 1 (elt 0x29e16aec2fa0da26) (elt 0x988beb5931d66d8c) ap low8=aq ++ List.replicate 1 0:=by decide +kernel
private def a7:List BF64:=[elt 0x394c13a42e9961ab,elt 0x69554817b2d205c3,elt 0x923d2ff80df24424,elt 0x28d2b28dc6dfd6e9,elt 0x9618a405b7f941b4,elt 0xfc288cb5d0c3d14c,elt 0xca8615d06a612a8,elt 0xb3c28d25ecbb27bc,elt 0x951d7f96c955f90e]
private theorem ci:combine 0 (elt 0x242a2b93ad08b51d) (elt 0xbef7aec4a5dbf5b5) aq low8=a7 ++ List.replicate 1 0:=by decide +kernel
private def av:List BF64:=[elt 0xee8a577c848e4490,elt 0x938d749785f3f7f2,elt 0x2d1340e7553efda3,elt 0x43d8fa264597d13d,elt 0xe85d3395a42064bd,elt 0xf50df2cd69caa6f9,elt 0xf4e701e6c77bbcff,elt 0xe203415227855c5a,elt 0x2e1151789ade3953]
private theorem cj:combine 1 (elt 0x8aea0d7b9540dad2) (elt 0x242a2b93ad08b51d) low8 a7=av ++ List.replicate 1 0:=by decide +kernel
private def a8:List BF64:=[elt 0xdd58981648ee9837,elt 0x29a3ad6fb16351bb,elt 0x9d9af9b51eed4b33,elt 0x15f60beb26530ad0,elt 0x5e3fc12c0121f640,elt 0x6aeee0fddf99dac8,elt 0xa73ea0448ace4c33,elt 0x9da40c7fc7002597]
private theorem cm:combine 0 (elt 0x951d7f96c955f90e) (elt 0x2e1151789ade3953) av a7=a8 ++ List.replicate 1 0:=by decide +kernel
private def aw:List BF64:=[elt 0x5ea3b36ee99bacfd,elt 0x8bc2534b994b89f0,elt 0x3c9feb535a0ae48e,elt 0x386d53d3d1614017,elt 0xfda066da2c89d3ef,elt 0x277eff403fb60a7a,elt 0xedafbbe0d4cbe8c2,elt 0x1a09176a2cc1d335]
private theorem cv:combine 1 (elt 0x8c78adb003608148) (elt 0x951d7f96c955f90e) a7 a8=aw ++ List.replicate 1 0:=by decide +kernel
private def a9:List BF64:=[elt 0xb22d7d80af7c5bb8,elt 0x976155633b1c9c83,elt 0x8fff1292f4b48a89,elt 0x245efc329b29dc7b,elt 0xfd0be5dc6d1510cd,elt 0x794919bcaa532290,elt 0x87d0f8f4aec3fe86]
private theorem cw:combine 0 (elt 0x9da40c7fc7002597) (elt 0x1a09176a2cc1d335) aw a8=a9 ++ List.replicate 1 0:=by decide +kernel
private def aA:List BF64:=[elt 0xac8a35f69b80b0ac,elt 0x7e49e652a17110d1,elt 0x72961122df8893ad,elt 0xb545106b32bdf62f,elt 0xc3aa382534ba8b7f,elt 0xcb14530ec6a38fe,elt 0x8631a00d8256afcf]
private theorem cx:combine 1 (elt 0x85943b02549346fe) (elt 0x9da40c7fc7002597) a8 a9=aA ++ List.replicate 1 0:=by decide +kernel
private def ab:List BF64:=[elt 0xbf89a9950efe62d4,elt 0x3ba26f89a9b32b25,elt 0x925a19ad398f323d,elt 0xae58f8b5d9300107,elt 0xda9d698300903db5,elt 0x77cb61ec62c25191]
private theorem cy:combine 0 (elt 0x87d0f8f4aec3fe86) (elt 0x8631a00d8256afcf) aA a9=ab ++ List.replicate 1 0:=by decide +kernel
private def aB:List BF64:=[elt 0x9769cf52452a200c,elt 0x4285ca10028e2be0,elt 0xb9545d685824fadf,elt 0x48bd8b740a09fbdb,elt 0x5fba40edf244786d,elt 0xcd360cab507dcaa2]
private theorem cB:combine 1 (elt 0xd2c426b2cd1d5a6a) (elt 0x87d0f8f4aec3fe86) a9 ab=aB ++ List.replicate 1 0:=by decide +kernel
private def aI:List BF64:=[elt 0x22b5706edf657bd2,elt 0x251bf8746de56974,elt 0x2c85ea4bf0e9b111,elt 0xb5a471073d31fcf1,elt 0xc9ebc1a8f7109631]
private theorem cF:combine 0 (elt 0x77cb61ec62c25191) (elt 0xcd360cab507dcaa2) aB ab=aI ++ List.replicate 1 0:=by decide +kernel
private def a_:List BF64:=[elt 0xb66bb60c788d93b5,elt 0xfd0b81eb65b1540c,elt 0xd940c75aa812c3ea,elt 0x68e26eb3835ad836,elt 0x3f473c7cad02c13e]
private theorem cH:combine 1 (elt 0x23c91bb03109af80) (elt 0x77cb61ec62c25191) ab aI=a_ ++ List.replicate 1 0:=by decide +kernel
private def aJ:List BF64:=[elt 0xc532a51a6361ff6,elt 0x270ae8392327afff,elt 0x78012d0e819c2c30,elt 0x7a56478d2b9a2b9a]
private theorem cN:combine 0 (elt 0xc9ebc1a8f7109631) (elt 0x3f473c7cad02c13e) a_ aI=aJ ++ List.replicate 1 0:=by decide +kernel
private def b7:List BF64:=[elt 0xf4cbb5f831e2b06d,elt 0x6441a5d5e59975b8,elt 0xb30e3033877ae0e,elt 0xdefd62706e2aacd]
private theorem cO:combine 1 (elt 0xc5e8eb99b5848634) (elt 0xc9ebc1a8f7109631) aI aJ=b7 ++ List.replicate 1 0:=by decide +kernel
private def aK:List BF64:=[elt 0x4e1424bb7beb3be2,elt 0x8466f4adbb079d32,elt 0xfa6105e77c0df929]
private theorem cP:combine 0 (elt 0x7a56478d2b9a2b9a) (elt 0xdefd62706e2aacd) b7 aJ=aK ++ List.replicate 1 0:=by decide +kernel
private def b9:List BF64:=[elt 0xaa5250c0a9921a95,elt 0xbc50cac01e1df89b,elt 0x628600a6237419c8]
private theorem cQ:combine 1 (elt 0x14fddc4a54ed19c7) (elt 0x7a56478d2b9a2b9a) aJ aK=b9 ++ List.replicate 1 0:=by decide +kernel
private def aW:List BF64:=[elt 0xe989dee86bfd57bb,elt 0xd201995ed25ef163]
private theorem cT:combine 0 (elt 0xfa6105e77c0df929) (elt 0x628600a6237419c8) b9 aK=aW ++ List.replicate 1 0:=by decide +kernel
private def ba:List BF64:=[elt 0xd3aa1d6c504b91b,elt 0xbd7b3f96bff73c3e]
private theorem cU:combine 1 (elt 0x3a68114988dbb858) (elt 0xfa6105e77c0df929) aK aW=ba ++ List.replicate 1 0:=by decide +kernel
private def bA:List BF64:=[elt 0x194b1302b7537d8c]
private theorem cW:combine 0 (elt 0xd201995ed25ef163) (elt 0xbd7b3f96bff73c3e) ba aW=bA ++ List.replicate 1 0:=by decide +kernel
theorem YMO {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (fD:leval ι low8 x=0) (fO:leval ι high8 x=0):x=0:=by
 have fM:=lcombine ι 2 1 (elt 0x6e89581a8bef1f64) (elt 1) ap cg fO fD
 have fL:=lcombine ι 1 1 (elt 0x29e16aec2fa0da26) (elt 0x988beb5931d66d8c) aq ch fM fD
 have fu:=lcombine ι 0 1 (elt 0x242a2b93ad08b51d) (elt 0xbef7aec4a5dbf5b5) a7 ci fL fD
 have fK:=lcombine ι 1 1 (elt 0x8aea0d7b9540dad2) (elt 0x242a2b93ad08b51d) av cj fD fu
 have fv:=lcombine ι 0 1 (elt 0x951d7f96c955f90e) (elt 0x2e1151789ade3953) a8 cm fK fu
 have fI:=lcombine ι 1 1 (elt 0x8c78adb003608148) (elt 0x951d7f96c955f90e) aw cv fu fv
 have fA:=lcombine ι 0 1 (elt 0x9da40c7fc7002597) (elt 0x1a09176a2cc1d335) a9 cw fI fv
 have fN:=lcombine ι 1 1 (elt 0x85943b02549346fe) (elt 0x9da40c7fc7002597) aA cx fv fA
 have ft:=lcombine ι 0 1 (elt 0x87d0f8f4aec3fe86) (elt 0x8631a00d8256afcf) ab cy fN fA
 have fJ:=lcombine ι 1 1 (elt 0xd2c426b2cd1d5a6a) (elt 0x87d0f8f4aec3fe86) aB cB fA ft
 have fs:=lcombine ι 0 1 (elt 0x77cb61ec62c25191) (elt 0xcd360cab507dcaa2) aI cF fJ ft
 have fH:=lcombine ι 1 1 (elt 0x23c91bb03109af80) (elt 0x77cb61ec62c25191) a_ cH ft fs
 have bD:=lcombine ι 0 1 (elt 0xc9ebc1a8f7109631) (elt 0x3f473c7cad02c13e) aJ cN fH fs
 have fG:=lcombine ι 1 1 (elt 0xc5e8eb99b5848634) (elt 0xc9ebc1a8f7109631) b7 cO fs bD
 have bB:=lcombine ι 0 1 (elt 0x7a56478d2b9a2b9a) (elt 0xdefd62706e2aacd) aK cP fG bD
 have fF:=lcombine ι 1 1 (elt 0x14fddc4a54ed19c7) (elt 0x7a56478d2b9a2b9a) b9 cQ bD bB
 have fC:=lcombine ι 0 1 (elt 0xfa6105e77c0df929) (elt 0x628600a6237419c8) aW cT fF bB
 have fE:=lcombine ι 1 1 (elt 0x3a68114988dbb858) (elt 0xfa6105e77c0df929) ba cU bB fC
 have fB:=lcombine ι 0 1 (elt 0xd201995ed25ef163) (elt 0xbd7b3f96bff73c3e) bA cW fE fC
 have nz:ι (elt 0x194b1302b7537d8c)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 0x194b1302b7537d8c)*x+0=0 at fB
 exact (mul_eq_zero.mp (by simpa using fB:ι (elt 0x194b1302b7537d8c)*x=0)).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Lo" => (linear η low8)
local notation "Hi" => (linear η high8)
private def w8:List BF64:=[elt 0x770f4fdaf13f1456,elt 0xc516015e772d64b6,elt 0x549360d363e517d,elt 0xd03f0b31c6217456]
private theorem cZ:YKS η 6 w8 Hi=1:=by
 rw[ui0,show dot 6 w8 high8=1 by decide +kernel,map_one]
private theorem be:YKS η 6 w8 (Lo^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 0 low8)=0 by decide +kernel,map_zero]
private theorem bf:YKS η 6 w8 (Lo^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 1 low8)=0 by decide +kernel,map_zero]
private theorem bF:YKS η 6 w8 (Lo^(2^2))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 2 low8)=0 by decide +kernel,map_zero]
theorem YMP (f:Frame S 1024 2048 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):
  ∃ V:ℕ,64<=V/\V<=448/\Axis S 1 (4*1024) c (d+4*(1024*d)) V:=by
 have hd:(Hi).natDegree<=2048:=ujC η high8 11 (by decide)
 have st:=f.start (ueW η high8) hd (cZ η) 4
 have bD:=f.reduce (ueW η low8) dt 2 (by decide)
  (bF η) 1024 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 have bB:=f.reduce (ueW η low8) dt 1 (by decide)
  (bf η) 512 bD (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
 have fs:=f.reduce (ueW η low8) dt 0 (by decide)
  (be η) 256 bB (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 8 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) fs
 exact ⟨V,l,by omega,a⟩
theorem zzg (f:Frame S 1024 2048 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):
  ∃ V:ℕ,64<=V/\V<=960/\Axis S 1 (2*1024) c (d+2*(1024*d)) V:=by
 have hd:(Hi).natDegree<=2048:=ujC η high8 11 (by decide)
 have st:=f.start (ueW η high8) hd (cZ η) 2
 have bB:=f.reduce (ueW η low8) dt 1 (by decide)
  (bf η) 1024 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 have bD:=f.reduce (ueW η low8) dt 0 (by decide)
  (be η) 512 bB (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) bD
 exact ⟨V,l,by omega,a⟩
end
section
local notation "Ix" => Fin 4 ⊕ Fin 3
private def aL:Ix->List BF64:=
 Sum.elim ![[elt 0x31cd5b44bd283dd8,elt 0x47bc74debdf7296e,elt 0xeb867ce9aafaced8,elt 0xa3a7d7db32d3d7eb,elt 0x9022a646750026e4,elt 0xd01ae813e2560c36,elt 0xf70813394dc3f480],[elt 0xbf10346f6fb126f3,elt 0xccf47d018cfb073b,elt 0x2827d5a59f179b81,elt 0x5798244ad044fac7,elt 0xd8d0ba52c9098d0d,elt 0xf96675fb651770c1,elt 0x9fe19711d500fb9a],[elt 0xce64297ff488769b,elt 0xe38f03d891682c6,elt 0x2b95e0c2b656167f,elt 0x8d005f1c77634a8f,elt 0x41b4a59a207deaa5,elt 0x4a499d521b335ae2,elt 0xd072c336687f3671],[elt 0xc55142296ced066a,elt 0xc305446a9d9b4532,elt 0x5e9d5a680c4a6862,elt 0xf856c1210785022d,elt 0x392c63a2a5163f7c,elt 0x891bee0ee9c8411f,elt 0xd9f11e2676423164]] ![[elt 0x64daaab3bad7b7eb,elt 0xb8067c4e9e643e94,elt 8710237627475597,elt 0x4cdd39c70d7b2469,elt 0x49a15a1b4a2652c8,elt 0xe555aa5aa72fb342,elt 0xf0f4d2fea49f61fe],[elt 0x598054085c5ce99f,elt 0x4e7f09a4c2f18132,elt 0x25ddea526069ac86,elt 0x59b0528a26947f0e,elt 0xe5ce7b939c89f496,elt 0xf5eb6c3387659fb,elt 0xf0cece29a35dcde1],[elt 0x4be447e5ee9ee8ca,elt 0x7c863846a0a56a60,elt 0xbf35f9133460a25e,elt 0x8c614a0bd7ac3e10,elt 0x6e80498e4967e05d,elt 0xf53fe9ac446e2b30,elt 0x8b3bd2ad4b310ee8]]
private def dj:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d]
private theorem aP:labels 3 2 low8 high8 (Sum.inl 0)=dj:=by
 decide +kernel
private def dA:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78,elt 0x29e16aec2fa0da26]
private theorem aQ:labels 3 2 low8 high8 (Sum.inl 1)=dA:=by
 decide +kernel
private def dB:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b,elt 0x6e89581a8bef1f64]
private theorem aR:labels 3 2 low8 high8 (Sum.inl 2)=dB:=by
 decide +kernel
private def dC:List BF64:=[0,0,0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa,elt 0xcfe5df9500d15a89,elt 0x5fdc687806160cd8,elt 0x9b5f928fac9509a7]
private theorem aS:labels 3 2 low8 high8 (Sum.inl 3)=dC:=by
 decide +kernel
private def dD:List BF64:=[elt 0x144b5c30139c72cf,elt 0xba892c8281fe1791,elt 0x20399388855af087,elt 0x6618a4df3a24ef8e,elt 0x6e083eb69e0f641,elt 0x68c5efa377dbfcc1,elt 0x61d1281e41402fc7,elt 0xf84155a21e844293,elt 0x640fbac5859b3f72,elt 0x57240316b1bb3494,elt 0xfaa6f0e06e0ae43d,1]
private theorem aT:labels 3 2 low8 high8 (Sum.inr 0)=dD:=by
 decide +kernel
private def dF:List BF64:=[0,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,1]
private theorem aU:labels 3 2 low8 high8 (Sum.inr 1)=dF:=by
 decide +kernel
private def dH:List BF64:=[0,0,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,1]
private theorem aV:labels 3 2 low8 high8 (Sum.inr 2)=dH:=by
 decide +kernel
private theorem dI: ∀ t:Ix,
  dot 3 (aL (Sum.inl 0)) (labels 3 2 low8 high8 t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[aP];decide +kernel
 ·erw[aQ];decide +kernel
 ·erw[aR];decide +kernel
 ·erw[aS];decide +kernel
 ·erw[aT];decide +kernel
 ·erw[aU];decide +kernel
 ·erw[aV];decide +kernel
private theorem dJ: ∀ t:Ix,
  dot 3 (aL (Sum.inl 1)) (labels 3 2 low8 high8 t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[aP];decide +kernel
 ·erw[aQ];decide +kernel
 ·erw[aR];decide +kernel
 ·erw[aS];decide +kernel
 ·erw[aT];decide +kernel
 ·erw[aU];decide +kernel
 ·erw[aV];decide +kernel
private theorem dK: ∀ t:Ix,
  dot 3 (aL (Sum.inl 2)) (labels 3 2 low8 high8 t)=if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[aP];decide +kernel
 ·erw[aQ];decide +kernel
 ·erw[aR];decide +kernel
 ·erw[aS];decide +kernel
 ·erw[aT];decide +kernel
 ·erw[aU];decide +kernel
 ·erw[aV];decide +kernel
private theorem dL: ∀ t:Ix,
  dot 3 (aL (Sum.inl 3)) (labels 3 2 low8 high8 t)=if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[aP];decide +kernel
 ·erw[aQ];decide +kernel
 ·erw[aR];decide +kernel
 ·erw[aS];decide +kernel
 ·erw[aT];decide +kernel
 ·erw[aU];decide +kernel
 ·erw[aV];decide +kernel
private theorem dM: ∀ t:Ix,
  dot 3 (aL (Sum.inr 0)) (labels 3 2 low8 high8 t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[aP];decide +kernel
 ·erw[aQ];decide +kernel
 ·erw[aR];decide +kernel
 ·erw[aS];decide +kernel
 ·erw[aT];decide +kernel
 ·erw[aU];decide +kernel
 ·erw[aV];decide +kernel
private theorem dN: ∀ t:Ix,
  dot 3 (aL (Sum.inr 1)) (labels 3 2 low8 high8 t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[aP];decide +kernel
 ·erw[aQ];decide +kernel
 ·erw[aR];decide +kernel
 ·erw[aS];decide +kernel
 ·erw[aT];decide +kernel
 ·erw[aU];decide +kernel
 ·erw[aV];decide +kernel
private theorem dP: ∀ t:Ix,
  dot 3 (aL (Sum.inr 2)) (labels 3 2 low8 high8 t)=if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[aP];decide +kernel
 ·erw[aQ];decide +kernel
 ·erw[aR];decide +kernel
 ·erw[aS];decide +kernel
 ·erw[aT];decide +kernel
 ·erw[aU];decide +kernel
 ·erw[aV];decide +kernel
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem YMN (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=1):Cut S 128:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η low8 high8 3 2 7 6 3 10 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) aL
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact dI
 ·exact dJ
 ·exact dK
 ·exact dL
 ·exact dM
 ·exact dN
 ·exact dP
end
section
local notation "Ix" => Fin 2 ⊕ Fin 2
private def uvg:Ix->List BF64:=
 Sum.elim ![[elt 0xf53134ce8b786b7b,elt 0x8ddc6b4387bdd58a,elt 0x7de09162e3e12c5,elt 0xab322c640ccb5ca1],[elt 0x6969c393336f31e0,elt 0x49a0c26b304387bb,elt 0xc8e8038a72a24561,elt 0xf017a7482e2d1eee]] ![[elt 0x7a7fd79bcf0aae01,elt 0xcba386b7fdadb7c6,elt 0x313217b80451be7,elt 0xf52b4c0b2ee4b5f2],[elt 0x37916fb92972c920,elt 0x6343213fa67728e,elt 0xd8d1c1baa443c7d7,elt 0xa3bc27e86ef01ad3]]
private def dQ:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d]
private theorem uxy:labels 1 1 low8 high8 (Sum.inl 0)=dQ:=by
 decide +kernel
private def dU:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78,elt 0x29e16aec2fa0da26]
private theorem uxz:labels 1 1 low8 high8 (Sum.inl 1)=dU:=by
 decide +kernel
private def dY:List BF64:=[elt 0x144b5c30139c72cf,elt 0xba892c8281fe1791,elt 0x20399388855af087,elt 0x6618a4df3a24ef8e,elt 0x6e083eb69e0f641,elt 0x68c5efa377dbfcc1,elt 0x61d1281e41402fc7,elt 0xf84155a21e844293,elt 0x640fbac5859b3f72,elt 0x57240316b1bb3494,elt 0xfaa6f0e06e0ae43d,1]
private theorem bu:labels 1 1 low8 high8 (Sum.inr 0)=dY:=by
 decide +kernel
private def dZ:List BF64:=[0,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,1]
private theorem bx:labels 1 1 low8 high8 (Sum.inr 1)=dZ:=by
 decide +kernel
private theorem e5: ∀ t:Ix,
  dot 3 (uvg (Sum.inl 0)) (labels 1 1 low8 high8 t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[bu];decide +kernel
 ·erw[bx];decide +kernel
private theorem e6: ∀ t:Ix,
  dot 3 (uvg (Sum.inl 1)) (labels 1 1 low8 high8 t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[bu];decide +kernel
 ·erw[bx];decide +kernel
private theorem e7: ∀ t:Ix,
  dot 3 (uvg (Sum.inr 0)) (labels 1 1 low8 high8 t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[bu];decide +kernel
 ·erw[bx];decide +kernel
private theorem e8: ∀ t:Ix,
  dot 3 (uvg (Sum.inr 1)) (labels 1 1 low8 high8 t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[bu];decide +kernel
 ·erw[bx];decide +kernel
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem rank82 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=2):Cut S 512:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η low8 high8 1 1 9 3 3 10 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) uvg
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact e5
 ·exact e6
 ·exact e7
 ·exact e8
end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Lo" => (linear η low8)
local notation "Hi" => (linear η high8)
private theorem e9 (f:Frame S 1024 2048 Hi Lo p)
  (lo:1<=S.e.natDegree) (hi:S.e.natDegree<=1)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):Cut S 480:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=2:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=YMP η f rfl cc (by omega) dt
 apply grid u v w 8 3 1 63 56 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem ee (f:Frame S 1024 2048 Hi Lo p)
  (lo:1<=S.e.natDegree) (hi:S.e.natDegree<=1)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):Cut S 880:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=3:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=zzg η f rfl cc (by omega) dt
 apply grid u v w 6 1 1 63 21 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem ef (f:Frame S 1024 2048 Hi Lo p)
  (lo:2<=S.e.natDegree) (hi:S.e.natDegree<=2)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):Cut S 1600:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem YMT (f:Frame S 1024 2048 Hi Lo p) (u:S.U.natDegree=1536):
  S.e.natDegree=1/\Cut S 480:=by
 have:=f.top
 exact ⟨by omega,e9 η f (by omega) (by omega) (by omega)⟩
theorem YMU (f:Frame S 1024 2048 Hi Lo p) (u:S.U.natDegree=2048):
  Cut S 880:=by
 have:=f.top
 by_cases ed:S.e.natDegree=0
 ·obtain ⟨r,hr,q,hq,dq,uq⟩:=rank82 η f ed (by omega)
  exact ⟨r,hr,q,hq,by omega,uq⟩
 exact ee η f (by omega) (by omega) (by omega)
theorem YMV (f:Frame S 1024 2048 Hi Lo p) (u:S.U.natDegree=2560):
  S.e.natDegree=2/\Cut S 1600:=by
 have:=f.top
 exact ⟨by omega,ef η f (by omega) (by omega) (by omega)⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def low9:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b]
theorem u4E:low9.length<=10+1/\YKN low9 10 ≠ 0:=by decide +kernel
def high9:List BF64:=[elt 0xa9d885094f9a8f54,elt 0x3d898147ceffb898,elt 0xce46d3a95372dfb6,elt 0xb8adbb00db82d99,elt 0xd854c95832b611d8,elt 0xc7deffd745a398b9,elt 0x5ffb17f6e9e72aae,elt 0xc15786d36742a8ea,elt 0xc0f4538ce2404be,elt 0x54bbd143c49c34ed,1]
theorem YMQ:high9.length<=10+1/\YKN high9 10 ≠ 0:=by decide +kernel
private theorem eg:YKR=plus low9 (shift 11 high9):=by decide +kernel
theorem YMz:Ndom=linear emb low9+(linear emb high9)^(2^11):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,eg,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def ai:List BF64:=[elt 0x29288b13d1647cd8,elt 0xcdcf25cc79dd84b7,elt 0xaef20537d6dc3fab,elt 0x25a375172ca61c17,elt 0x1d416c9fdce1fd7a,elt 0x169f1306f90beb3a,elt 0xcab6d508d3136cc6,elt 0xb83cf5991763141e,elt 0x86419d53e5f6dab5,elt 0x9986f79578b3f8a]
private theorem eh:combine 0 (elt 1) (elt 0x572a9b3e30ef6c7b) low9 high9=ai ++ List.replicate 1 0:=by decide +kernel
private def aC:List BF64:=[elt 0x6568301c55a94935,elt 0x629ce45a8fa2de6a,elt 0x5a66b159d54d0882,elt 0x63e28d88baa9e6a5,elt 0xbf524094184ce90,elt 0xdce1a186b206461f,elt 0x5fd61158f5755cf0,elt 0x9c5fbbb4e7b5d7d2,elt 0xbba720f43326608a,elt 0x30e1f5f957973dd]
private theorem ei:combine 1 (elt 0x17c89d84de53819f) (elt 1) high9 ai=aC ++ List.replicate 1 0:=by decide +kernel
private def aj:List BF64:=[elt 0x18c7c9a81ea87f97,elt 0xbdcbd8cad5564b58,elt 0x5f46ec88d172ea9e,elt 0x212a203a1498ecd1,elt 0x18535a9bf8d0991c,elt 0xded48f48bce9255c,elt 0xa0c6b1e47c0f9a55,elt 0x777e4bd1cee6b5d3,elt 0x6d818871e9c7a9f0]
private theorem el:combine 0 (elt 0x9986f79578b3f8a) (elt 0x30e1f5f957973dd) aC ai=aj ++ List.replicate 1 0:=by decide +kernel
private def aD:List BF64:=[elt 0xa9aeb05018bc077c,elt 0x1477c23abe104606,elt 0x500cf295cb966779,elt 0xac8f1de74adbb77f,elt 0xc573b7b8b2c4a6d9,elt 0x758c4482426e6b6e,elt 0x3c369468a6cf7a49,elt 0xa3004c94b4b3cd84,elt 0x10edc7677cb42150]
private theorem eo:combine 1 (elt 0x8f2c900882809200) (elt 0x9986f79578b3f8a) ai aj=aD ++ List.replicate 1 0:=by decide +kernel
private def ak:List BF64:=[elt 0x82b37e667cef3c5f,elt 0x58e0ff65932f5054,elt 0x7d582549198d863,elt 0xa505a3e697d52e6,elt 0x14c8ece981c8a6db,elt 0x83493883e086510d,elt 0xbb89cf40d141faa6,elt 0x1b363f6e566edc1f]
private theorem ep:combine 0 (elt 0x6d818871e9c7a9f0) (elt 0x10edc7677cb42150) aD aj=ak ++ List.replicate 1 0:=by decide +kernel
private def aF:List BF64:=[elt 0x680ba76549abf101,elt 0x9945d8b40521d031,elt 0xf4691582c3f412d6,elt 0xa7766f685f985d4e,elt 0x6a296cd9f38e8307,elt 0x68a191542a34bc24,elt 0x6f8428fce9acb96e,elt 0x56f34ead020e7de3]
private theorem es:combine 1 (elt 0xca362882156da49) (elt 0x6d818871e9c7a9f0) aj ak=aF ++ List.replicate 1 0:=by decide +kernel
private def al:List BF64:=[elt 0xcd76e4c3a1252de3,elt 0xfadcf0a2ff443525,elt 0x5637e925b290b4b7,elt 0xfc1883aacf9be104,elt 0xacffc9e6a23bc086,elt 0x5a0c693e40f50a09,elt 0x725b9b795b500f25]
private theorem ew:combine 0 (elt 0x1b363f6e566edc1f) (elt 0x56f34ead020e7de3) aF ak=al ++ List.replicate 1 0:=by decide +kernel
private def aG:List BF64:=[elt 0xe5d7d39afcf874dc,elt 0xf56129c38acdacd0,elt 0x14ef76277c7adb6e,elt 0xac2338b3a26da965,elt 0x405143cf3d0cdee4,elt 0x7e8ec6cb7ad23a5,elt 0x138e619193f594f6]
private theorem eA:combine 1 (elt 0xd628bcb1dde3c5d1) (elt 0x1b363f6e566edc1f) ak al=aG ++ List.replicate 1 0:=by decide +kernel
private def am:List BF64:=[elt 0x56bad011f4809932,elt 0x23bbfdd7eabebbeb,elt 0x2850d942b0e6b728,elt 0xab78c276e8993a31,elt 0x62cf99061cfadca2,elt 0xc9f32b587f21ae41]
private theorem eB:combine 0 (elt 0x725b9b795b500f25) (elt 0x138e619193f594f6) aG al=am ++ List.replicate 1 0:=by decide +kernel
private def aH:List BF64:=[elt 0xfffd033c7208d542,elt 0x5684c85dc8cb93fc,elt 0xc0cbd8605ec29683,elt 0xb27d666b79beb990,elt 0x4a5cc866b26d2f9c,elt 0xdbc7fb74ad7a03b6]
private theorem eC:combine 1 (elt 0x638903762ee2bd80) (elt 0x725b9b795b500f25) al am=aH ++ List.replicate 1 0:=by decide +kernel
private def aM:List BF64:=[elt 0xaa04f7ebc9df664e,elt 0xd616fdbc12ddca46,elt 0xf2975c5302ceb392,elt 0xc219707b455e81fa,elt 0xeaa00736fbf9dd29]
private theorem eD:combine 0 (elt 0xc9f32b587f21ae41) (elt 0xdbc7fb74ad7a03b6) aH am=aM ++ List.replicate 1 0:=by decide +kernel
private def bj:List BF64:=[elt 0x76738ab5fa5ebb00,elt 0xeb2c1699487b48ea,elt 0xa1caa2707bb1eb0c,elt 0xb16b057decd5ae11,elt 0xfa6ccabcccdb7a99]
private theorem eF:combine 1 (elt 0x4feff941509672dc) (elt 0xc9f32b587f21ae41) am aM=bj ++ List.replicate 1 0:=by decide +kernel
private def aN:List BF64:=[elt 0x3f85d4a208123c2d,elt 0x20867f39108a5e76,elt 0xe1851d237b78321a,elt 0xae2cdad3426d386]
private theorem eH:combine 0 (elt 0xeaa00736fbf9dd29) (elt 0xfa6ccabcccdb7a99) bj aM=aN ++ List.replicate 1 0:=by decide +kernel
private def bl:List BF64:=[elt 0x177ccba9038a5f9b,elt 0xaf5fa07c7f30cc6,elt 0x1bc07ac509d5ddbd,elt 0x2956cb27dfc8fdb2]
private theorem eJ:combine 1 (elt 0x3bb187f2668eb7f) (elt 0xeaa00736fbf9dd29) aM aN=bl ++ List.replicate 1 0:=by decide +kernel
private def aO:List BF64:=[elt 0xe7f5514763d28c71,elt 0xdf402fe61cd36b44,elt 0xfea13e6ef59afdd3]
private theorem eK:combine 0 (elt 0xae2cdad3426d386) (elt 0x2956cb27dfc8fdb2) bl aN=aO ++ List.replicate 1 0:=by decide +kernel
private def bm:List BF64:=[elt 0x6cb05d62088cb80d,elt 0x50e6b5fe4f74ae06,elt 0xa7189782b1537470]
private theorem eL:combine 1 (elt 0x550bed5f254c8a58) (elt 0xae2cdad3426d386) aN aO=bm ++ List.replicate 1 0:=by decide +kernel
private def aX:List BF64:=[elt 0x1025ef7dd9a6c6df,elt 0xb79473fb16cc4bf6]
private theorem eM:combine 0 (elt 0xfea13e6ef59afdd3) (elt 0xa7189782b1537470) bm aO=aX ++ List.replicate 1 0:=by decide +kernel
private def bo:List BF64:=[elt 0x23aac0d46837a0ac,elt 0xd96baec56851a426]
private theorem eN:combine 1 (elt 0xb7d58ae1d73554f9) (elt 0xfea13e6ef59afdd3) aO aX=bo ++ List.replicate 1 0:=by decide +kernel
private def bC:List BF64:=[elt 0x187c550ef68e4974]
private theorem eQ:combine 0 (elt 0xb79473fb16cc4bf6) (elt 0xd96baec56851a426) bo aX=bC ++ List.replicate 1 0:=by decide +kernel
theorem YMR {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (fO:leval ι low9 x=0) (fE:leval ι high9 x=0):x=0:=by
 have ft:=lcombine ι 0 1 (elt 1) (elt 0x572a9b3e30ef6c7b) ai eh fO fE
 have fL:=lcombine ι 1 1 (elt 0x17c89d84de53819f) (elt 1) aC ei fE ft
 have fu:=lcombine ι 0 1 (elt 0x9986f79578b3f8a) (elt 0x30e1f5f957973dd) aj el fL ft
 have fN:=lcombine ι 1 1 (elt 0x8f2c900882809200) (elt 0x9986f79578b3f8a) aD eo ft fu
 have fB:=lcombine ι 0 1 (elt 0x6d818871e9c7a9f0) (elt 0x10edc7677cb42150) ak ep fN fu
 have fK:=lcombine ι 1 1 (elt 0xca362882156da49) (elt 0x6d818871e9c7a9f0) aF es fu fB
 have fA:=lcombine ι 0 1 (elt 0x1b363f6e566edc1f) (elt 0x56f34ead020e7de3) al ew fK fB
 have fM:=lcombine ι 1 1 (elt 0xd628bcb1dde3c5d1) (elt 0x1b363f6e566edc1f) aG eA fB fA
 have fv:=lcombine ι 0 1 (elt 0x725b9b795b500f25) (elt 0x138e619193f594f6) am eB fM fA
 have fJ:=lcombine ι 1 1 (elt 0x638903762ee2bd80) (elt 0x725b9b795b500f25) aH eC fA fv
 have fs:=lcombine ι 0 1 (elt 0xc9f32b587f21ae41) (elt 0xdbc7fb74ad7a03b6) aM eD fJ fv
 have fG:=lcombine ι 1 1 (elt 0x4feff941509672dc) (elt 0xc9f32b587f21ae41) bj eF fv fs
 have bD:=lcombine ι 0 1 (elt 0xeaa00736fbf9dd29) (elt 0xfa6ccabcccdb7a99) aN eH fG fs
 have fI:=lcombine ι 1 1 (elt 0x3bb187f2668eb7f) (elt 0xeaa00736fbf9dd29) bl eJ fs bD
 have bB:=lcombine ι 0 1 (elt 0xae2cdad3426d386) (elt 0x2956cb27dfc8fdb2) aO eK fI bD
 have fH:=lcombine ι 1 1 (elt 0x550bed5f254c8a58) (elt 0xae2cdad3426d386) bm eL bD bB
 have fD:=lcombine ι 0 1 (elt 0xfea13e6ef59afdd3) (elt 0xa7189782b1537470) aX eM fH bB
 have fF:=lcombine ι 1 1 (elt 0xb7d58ae1d73554f9) (elt 0xfea13e6ef59afdd3) bo eN bB fD
 have fC:=lcombine ι 0 1 (elt 0xb79473fb16cc4bf6) (elt 0xd96baec56851a426) bC eQ fF fD
 have nz:ι (elt 0x187c550ef68e4974)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 0x187c550ef68e4974)*x+0=0 at fC
 exact (mul_eq_zero.mp (by simpa using fC:ι (elt 0x187c550ef68e4974)*x=0)).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
local notation "Ix" => Fin 2 ⊕ Fin 3
private def aY:Ix->List BF64:=
 Sum.elim ![[elt 0xcf61ac93ffb11a43,elt 0x864fdfba07b53b0c,elt 0xa8d3fe38901a0291,elt 0xbb9754bef530d212,elt 0x6964ed20e7136453],[elt 0x701e599621e2ceef,elt 0x8f01f4c20a922778,elt 0x416c81c59dcf59d2,elt 0x80cdd03ce0b3d9fe,elt 0xabed9ab1d114a2f0]] ![[elt 0xcf23934bf5519872,elt 0xf1b44e5c02e218ec,elt 0xe55aa32d30427d8c,elt 0x423e30fc473b4d9,elt 0x9aaab3fee7d1fc06],[elt 0xc37e7689ac1bd347,elt 0xe67b4498f680939a,elt 0xb9eb59112ff09a32,elt 0xdc449ed7fc2e7880,elt 0x116c22c3a23fb0a8],[elt 0xd2d5b3fe7187ee19,elt 0x150f443f40acc06b,elt 0x324fca2ac8531c83,elt 0x77d12f9ce06cb4a8,elt 0xfe25473f9ceb06b8]]
private def eR:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b]
private theorem bq:labels 1 2 low9 high9 (Sum.inl 0)=eR:=by
 decide +kernel
private def eT:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78,elt 0x29e16aec2fa0da26,elt 0xafc73effc9e76542]
private theorem bt:labels 1 2 low9 high9 (Sum.inl 1)=eT:=by
 decide +kernel
private def eU:List BF64:=[elt 0xa9d885094f9a8f54,elt 0x3d898147ceffb898,elt 0xce46d3a95372dfb6,elt 0xb8adbb00db82d99,elt 0xd854c95832b611d8,elt 0xc7deffd745a398b9,elt 0x5ffb17f6e9e72aae,elt 0xc15786d36742a8ea,elt 0xc0f4538ce2404be,elt 0x54bbd143c49c34ed,1]
private theorem uva:labels 1 2 low9 high9 (Sum.inr 0)=eU:=by
 decide +kernel
private def eV:List BF64:=[0,elt 0xba892c8281fe1791,elt 0x20399388855af087,elt 0x6618a4df3a24ef8e,elt 0x6e083eb69e0f641,elt 0x68c5efa377dbfcc1,elt 0x61d1281e41402fc7,elt 0xf84155a21e844293,elt 0x640fbac5859b3f72,elt 0x57240316b1bb3494,elt 0xfaa6f0e06e0ae43d,1]
private theorem uvb:labels 1 2 low9 high9 (Sum.inr 1)=eV:=by
 decide +kernel
private def eW:List BF64:=[0,0,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,1]
private theorem uvc:labels 1 2 low9 high9 (Sum.inr 2)=eW:=by
 decide +kernel
private theorem fb: ∀ t:Ix,
  dot 3 (aY (Sum.inl 0)) (labels 1 2 low9 high9 t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[bq];decide +kernel
 ·erw[bt];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem fh: ∀ t:Ix,
  dot 3 (aY (Sum.inl 1)) (labels 1 2 low9 high9 t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[bq];decide +kernel
 ·erw[bt];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem fi: ∀ t:Ix,
  dot 3 (aY (Sum.inr 0)) (labels 1 2 low9 high9 t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[bq];decide +kernel
 ·erw[bt];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem fk: ∀ t:Ix,
  dot 3 (aY (Sum.inr 1)) (labels 1 2 low9 high9 t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[bq];decide +kernel
 ·erw[bt];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem fo: ∀ t:Ix,
  dot 3 (aY (Sum.inr 2)) (labels 1 2 low9 high9 t)=if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[bq];decide +kernel
 ·erw[bt];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem rank91 (η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=1):Cut S 256:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η low9 high9 1 2 8 4 3 11 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) aY
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact fb
 ·exact fh
 ·exact fi
 ·exact fk
 ·exact fo
end ProximityPrize.SubmissionBinaryLower.ucG
end
end UnitGroupOfTerminalJetRank9144
