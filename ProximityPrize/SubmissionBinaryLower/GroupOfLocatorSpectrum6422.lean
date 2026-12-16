import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407

-- Source unit TerminalFieldAlgebra44.lean
section UnitOfTerminalFieldAlgebra44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial
abbrev elt (n : ℕ) : BF64 := BF64.ofBitVec (BitVec.ofNat 64 n)
variable {R : Type*} [CommRing R] [CharP R 2]
def leval (ι : BF64 →+* R) : List BF64 → R → R
  | [],_ => 0
  | c::cs,x => ι c*x+leval ι cs (x^2)

def plus : List BF64 → List BF64 → List BF64
  | [], ys => ys
  | xs, [] => xs
  | x::xs,y::ys => (x+y)::plus xs ys

def scale (a : BF64) (xs : List BF64) : List BF64 := xs.map (a*·)
def sq (xs : List BF64) : List BF64 := 0::xs.map (fun x => x*x)
def succ (xs : List BF64) (a : BF64) := plus (sq xs) (scale (leval (RingHom.id _) xs a) xs)

variable (ι : BF64 →+* R)

theorem lplus (a b : List BF64) (x : R) :
    leval ι (plus a b) x = leval ι a x+leval ι b x := by
  induction a generalizing b x with
  | nil => simp [plus,leval]
  | cons u us ih =>
    cases b with
    | nil => simp [plus,leval]
    | cons v vs =>
      simp only [plus,leval,map_add,ih]
      ring

theorem lscale (a : BF64) (b : List BF64) (x : R) :
    leval ι (scale a b) x = ι a*leval ι b x := by
  induction b generalizing x with
  | nil => simp [scale,leval]
  | cons u us ih =>
    change ι (a*u)*x+leval ι (scale a us) (x^2) = ι a * (ι u*x+leval ι us (x^2))
    rw [map_mul,ih]
    ring

theorem lmap (a : List BF64) (z : BF64) :
    ι (leval (RingHom.id _) a z) = leval ι a (ι z) := by
  induction a generalizing z with
  | nil => simp [leval]
  | cons u us ih => simp only [leval,RingHom.id_apply,map_add,map_mul,ih,map_pow]

theorem ldouble (a : List BF64) (x : R) :
    leval ι (a.map (fun c => c*c)) (x^2) = (leval ι a x)^2 := by
  induction a generalizing x with
  | nil => simp [leval]
  | cons u us ih =>
    rw [List.map_cons,leval,leval,map_mul,ih,add_pow_char _ _ 2,mul_pow,pow_two (ι u)]

theorem lsq (a : List BF64) (x : R) :
    leval ι (sq a) x = (leval ι a x)^2 := by
  rw [sq,leval,map_zero,zero_mul,zero_add,ldouble]

theorem ladd (a : List BF64) (x y : R) :
    leval ι a (x+y) = leval ι a x + leval ι a y := by
  induction a generalizing x y with
  | nil => simp [leval]
  | cons u us ih =>
    simp only [leval,add_pow_char _ _ 2,ih]
    ring

theorem lsucc (a : List BF64) (u : BF64) (x : R) :
    leval ι (succ a u) x = leval ι a x * leval ι a (x+ι u) := by
  rw [succ,lplus,lsq,lscale,lmap,ladd]
  ring

def tower : ℕ → List BF64
  | 0 => [1]
  | k+1 => succ (tower k) (elt (2^k))

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6401Params
variable {E : Type*} [CommRing E] [CharP E 2] (φ : Fld →+* E)
local notation "emb" => (φ.comp (algebraMap BF64 Fld))

theorem tower_eq (k : ℕ) (hk : k≤21) (x : E) :
    leval emb (tower k) x = (subDomPoly k hk).eval₂ φ x := by
  induction k generalizing x with
  | zero =>
    have h0 : subDomPoly 0 hk = (Polynomial.X : Fld[X]) := by
      unfold subDomPoly
      have h1 : (∏ i : Fin (2 ^ 0), ((Polynomial.X : Fld[X]) - C (BinaryIRSProfile.domain ⟨i.val,
          lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩))) =
          (Polynomial.X : Fld[X]) - C (BinaryIRSProfile.domain ⟨0, by norm_num⟩) := by
        change (∏ i : Fin 1, ((Polynomial.X : Fld[X]) - C (BinaryIRSProfile.domain ⟨i.val,
          lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩))) = _
        rw [Fin.prod_univ_one]
        rfl
      rw [h1]
      have hd0 : BinaryIRSProfile.domain ⟨0, by norm_num⟩ = 0 := by
        change CompPoly.Extension.Ext.ofBase (BF64.ofBitVec 0#64) = 0
        have hb0 : BF64.ofBitVec 0#64 = 0 := BF64.toBitVec_injective rfl
        rw [hb0]
        exact (CompPoly.Extension.Ext.ofBaseRingHom _).map_zero
      rw [hd0, map_zero, sub_zero]
    rw [h0,eval₂_X]
    simp [tower,leval]
  | succ k ih =>
    have lt : 2^k < 2^21 := Nat.pow_lt_pow_right (by decide) (by omega)
    have h : emb (elt (2^k)) = φ (BinaryIRSProfile.domain ⟨2^k,lt⟩) := rfl
    rw [tower,lsucc,h,ih (by omega),ih (by omega),subDomPoly_add_one k hk]
    simp only [eval₂_mul,eval₂_comp,eval₂_add,eval₂_X,eval₂_C]
end ProximityPrize.SubmissionBinaryLower.B6444Field
end UnitOfTerminalFieldAlgebra44

-- Source unit TerminalFieldGcd44.lean
section UnitOfTerminalFieldGcd44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial
variable {R : Type*} [CommRing R] [CharP R 2]
def shift : ℕ → List BF64 → List BF64
  | 0,xs => xs
  | n+1,xs => sq (shift n xs)
def combine (n : ℕ) (u v : BF64) (xs ys : List BF64) : List BF64 :=
  plus (scale u xs) (scale v (shift n ys))
variable (ι : BF64 →+* R)
theorem lshift (n : ℕ) (xs : List BF64) (z : R) :
    leval ι (shift n xs) z = (leval ι xs z)^(2^n) := by
  induction n with
  | zero => simp [shift]
  | succ n ih => rw [shift,lsq,ih,pow_succ (2:ℕ) n,pow_mul]

theorem lappend (xs : List BF64) (k : ℕ) (z : R) :
    leval ι (xs ++ List.replicate k 0) z = leval ι xs z := by
  induction xs generalizing z with
  | nil =>
    simp only [List.nil_append,leval]
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,leval,map_zero,zero_mul,zero_add]
      exact ih _
  | cons u us ih => rw [List.cons_append,leval,ih,leval]

theorem lcombine {xs ys : List BF64} {z : R} (n k : ℕ) (u v : BF64) (zs : List BF64)
    (bound : combine n u v xs ys = zs ++ List.replicate k 0)
    (x : leval ι xs z=0) (y : leval ι ys z=0) : leval ι zs z=0 := by
  have h : leval ι (combine n u v xs ys) z=0 := by
    rw [combine,lplus,lscale,lscale,lshift,x,y,zero_pow (by positivity)]
    ring
  rwa [bound,lappend] at h

noncomputable def linear {F : Type*} [CommRing F] (η : BF64 →+* F) (xs : List BF64) : F[X] :=
  leval (C.comp η) xs Polynomial.X

theorem leval_map {S : Type*} [CommRing S] (φ : R →+* S) (xs : List BF64) (z : R) :
    φ (leval ι xs z) = leval (φ.comp ι) xs (φ z) := by
  induction xs generalizing z with
  | nil => simp [leval]
  | cons u us ih => simp only [leval,map_add,map_mul,map_pow,ih,RingHom.comp_apply]

theorem linear_eval {S : Type*} [CommRing S] (φ : R →+* S) (xs : List BF64) (z : S) :
    (linear ι xs).eval₂ φ z = leval (φ.comp ι) xs z := by
  have eq : (eval₂RingHom φ z).comp (C.comp ι) = φ.comp ι := by
    ext y
    simp
  unfold linear
  change (eval₂RingHom φ z) _ = _
  rw [leval_map,eq]
  simp
end ProximityPrize.SubmissionBinaryLower.B6444Field
end UnitOfTerminalFieldGcd44

-- Source unit TerminalJetBase44.lean
section UnitOfTerminalJetBase44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι : Type} [Field F] [CommRing R] [Fintype ι]

theorem vanish (M : ι → F[X][X]) (c r : ℕ) (dc : ∀ i, (M i).natDegree ≤ c)
    (dim : (c+1)*r < Fintype.card ι) :
    ∃ w : ι → F, w≠0 ∧ ∀ j k : ℕ, k< r →
      (((∑ i, C (C (w i)) * M i : F[X][X]).coeff j).coeff k)=0 := by
  let T : (ι → F) →ₗ[F] (Fin (c+1) × Fin r → F) :=
    { toFun := fun w u => ∑ i, w i * ((M i).coeff u.1.val).coeff u.2.val
      map_add' := by intro w v;ext u;simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a w;ext u;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        mul_assoc,Finset.mul_sum] }
  have ne : ∃ w : ι → F, w≠0 ∧ T w=0 := by
    by_contra h
    push Not at h
    have inj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
      intro w hw
      by_contra hn
      exact h w hn hw
    have hi := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hi
    omega
  obtain ⟨w,hn,h⟩ := ne
  refine ⟨w,hn,?_⟩
  intro j k hk
  by_cases hj : j< c+1
  · have eq := congrFun h (⟨j,hj⟩,⟨k,hk⟩)
    simp only [finsetSum_coeff,coeff_C_mul]
    exact eq
  have top : (∑ i, C (C (w i)) * M i : F[X][X]).natDegree ≤ c :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (dc i)
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt top (show c < j by omega)), coeff_zero]

theorem visible (P : ι → F[X]) (hn : ∀ i, P i ≠ 0)
    (distinct : Function.Injective (fun i => (P i).natDegree)) (w : ι → F) (hw : w≠0) :
    (∑ i, C (w i) * P i : F[X]) ≠ 0 := by
  classical
  have some : (Finset.univ.filter (fun i => w i≠0)).Nonempty := by
    by_contra h
    apply hw
    ext i
    by_contra ne
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
  obtain ⟨i,ii,imax⟩ := Finset.exists_max_image _ (fun j => (P j).natDegree) some
  have wi := (Finset.mem_filter.mp ii).2
  intro eq
  have h := congrArg (fun p : F[X] => p.coeff (P i).natDegree) eq
  rw [finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at h
  · rw [coeff_C_mul] at h
    exact mul_ne_zero wi (leadingCoeff_ne_zero.mpr (hn i)) h
  · intro j _ nj
    rw [coeff_C_mul]
    by_cases wj : w j=0
    · rw [wj,zero_mul]
    have b := imax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)
    have lt : (P j).natDegree < (P i).natDegree := lt_of_le_of_ne b (fun e => nj (distinct e))
    rw [coeff_eq_zero_of_natDegree_lt lt,mul_zero]
  · simp

def see (σ : F →+* R) (x y : R) : F[X][X] →+* R :=
  eval₂RingHom (eval₂RingHom σ y) x

theorem see_zero (σ : F →+* R) (x y : R) (r : ℕ) (z : y^r=0) (p : F[X][X])
    (h : ∀ i j : ℕ, j< r → (p.coeff i).coeff j=0) : see σ x y p=0 := by
  have zero (i : ℕ) : (eval₂RingHom σ y) (p.coeff i)=0 := by
    obtain ⟨v,hv⟩ := X_pow_dvd_iff.mpr (h i)
    rw [hv,map_mul,map_pow]
    simp [z]
  unfold see
  change p.eval₂ (eval₂RingHom σ y) x = 0
  rw [eval₂_eq_sum]
  exact Finset.sum_eq_zero (fun i _ => by dsimp only; rw [zero,zero_mul])

theorem see_scalar (σ : F →+* R) (x y : R) (c : F) :
    see σ x y (C (C c))=σ c := by simp [see]

theorem see_eval (σ : F →+* R) (x y : R) (p : F[X]) :
    see σ x y (C p)=p.eval₂ σ y := by simp [see]

theorem see_X (σ : F →+* R) (x y : R) : see σ x y Polynomial.X=x := by simp [see]
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitOfTerminalJetBase44

-- Source unit TerminalJetPack44.lean
section UnitOfTerminalJetPack44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι : Type} [Field F] [CommRing R] [Fintype ι]


structure Source (F : Type) [Field F] where
  e : F[X]
  J : F[X]
  U : F[X]
  ℓ : ℕ

variable (S : Source F)

def Packed (a b c : ℕ) (p : F[X]) : Prop :=
  ∃ W : F[X][X], W.natDegree ≤ c ∧
  ∀ (R : Type) [CommRing R] [CharP R 2] (σ : F →+* R) (x y : R),
    y^S.ℓ=0 → S.J.eval₂ σ x=0 → S.U.eval₂ σ x=0 → IsUnit (S.e.eval₂ σ x) →
    (S.e.eval₂ σ x)^a * (eval₂RingHom σ (x+y)) p =
    (S.e.eval₂ σ x)^b * see σ x y W

variable {S} {a b c a' b' c' : ℕ} {p q : F[X]}

theorem Packed.mul (h : Packed S a b c p) (g : Packed S a' b' c' q) :
    Packed S (a+a') (b+b') (c+c') (p*q) := by
  obtain ⟨W,dW,hW⟩ := h
  obtain ⟨V,dV,hV⟩ := g
  refine ⟨W*V,natDegree_mul_le.trans (Nat.add_le_add dW dV),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_mul,map_mul,pow_add,pow_add,mul_mul_mul_comm,
    hW R σ x y nil hJ hU he,hV R σ x y nil hJ hU he]
  exact mul_mul_mul_comm _ _ _ _

theorem Packed.add (h : Packed S a b c p) (g : Packed S a b c q) :
    Packed S a b c (p+q) := by
  obtain ⟨W,dW,hW⟩ := h
  obtain ⟨V,dV,hV⟩ := g
  refine ⟨W+V,(natDegree_add_le _ _).trans (max_le dW dV),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_add,map_add,mul_add,mul_add,hW R σ x y nil hJ hU he,hV R σ x y nil hJ hU he]

theorem Packed.const (S : Source F) (z : F) : Packed S 0 0 0 (C z) := by
  refine ⟨C (C z),(natDegree_C _).le,?_⟩
  intro R _ _ σ x y nil hJ hU he
  simp [see_scalar]

theorem Packed.pow (h : Packed S a b c p) (n : ℕ) :
    Packed S (n*a) (n*b) (n*c) (p^n) := by
  obtain ⟨W,dW,hW⟩ := h
  refine ⟨W^n,by rw [natDegree_pow]; exact Nat.mul_le_mul_left n dW,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_pow,map_pow,Nat.mul_comm n a,Nat.mul_comm n b,pow_mul,pow_mul,
    ← mul_pow,← mul_pow,hW R σ x y nil hJ hU he]

theorem Packed.scale (h : Packed S a b c p) (z : F) :
    Packed S a b c (C z*p) := by simpa using (Packed.const S z).mul h

theorem Packed.raise (h : Packed S a b c p) (d : c ≤ c') :
    Packed S a b c' p := by
  obtain ⟨W,dW,hW⟩ := h
  exact ⟨W,dW.trans d,hW⟩

theorem Packed.X (S : Source F) : Packed S 0 0 1 Polynomial.X := by
  refine ⟨Polynomial.X+C Polynomial.X,(natDegree_add_le _ _).trans (max_le
    natDegree_X.le (by rw [natDegree_C];decide)),?_⟩
  intro R _ _ σ x y nil hJ hU he
  simp [see_X,see_eval]

theorem Packed.shift (h : Packed S a b c p) (m : ℕ) :
    Packed S a b (c+m) (p*Polynomial.X^m) := by simpa using h.mul ((Packed.X S).pow m)

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitOfTerminalJetPack44

-- Source unit TerminalJetFit44.lean
section UnitOfTerminalJetFit44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι : Type} [Field F] [CommRing R] [Fintype ι]



variable (S : Source F)

def Universal (r : ℕ) (p : F[X]) : Prop :=
  ∀ (R : Type) [CommRing R] [CharP R 2] (σ : F →+* R) (x y : R),
    y^r=0 → S.J.eval₂ σ x=0 → S.U.eval₂ σ x=0 → IsUnit (S.e.eval₂ σ x) →
    (eval₂RingHom σ (x+y)) p=0

theorem interpolateWith (P : ι → F[X]) (a b c r M : ℕ)
    (pack : ∀ i, Packed S a b c (P i))
    (deg : ∀ i, (P i).natDegree ≤ M)
    (ind : ∀ (w : ι → F), w≠0 → (∑ i, C (w i)*P i : F[X])≠0)
    (bound : r ≤ S.ℓ) (count : (c+1)*r < Fintype.card ι) :
    ∃ p : F[X], p≠0 ∧ p.natDegree ≤ M ∧ Universal S r p := by
  classical
  unfold Packed at pack
  choose W hd hv using pack
  obtain ⟨w,hn,hw⟩ := vanish W c r hd count
  refine ⟨_,ind w hn,natDegree_sum_le_of_forall_le _ _
    (fun i _ => (natDegree_C_mul_le _ _).trans (deg i)),?_⟩
  intro R _ _ σ x y nil hJ hU he
  have zs := see_zero σ x y r nil _ hw
  have nil' : y^S.ℓ=0 := pow_eq_zero_of_le bound nil
  apply (he.pow a).mul_right_inj.mp
  rw [mul_zero,map_sum,Finset.mul_sum]
  trans (S.e.eval₂ σ x)^b * see σ x y (∑ i, C (C (w i)) * W i)
  · rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_mul,see_scalar,show (eval₂RingHom σ (x+y)) (C (w i))=σ (w i) by simp,mul_left_comm,
      mul_left_comm ((S.e.eval₂ σ x)^b),hv i R σ x y nil' hJ hU he]
  rw [zs,mul_zero]

theorem interpolate (P : ι → F[X]) (a b c r M : ℕ)
    (pack : ∀ i, Packed S a b c (P i))
    (nz : ∀ i, P i ≠ 0) (deg : ∀ i, (P i).natDegree ≤ M)
    (inj : Function.Injective (fun i => (P i).natDegree))
    (bound : r ≤ S.ℓ) (count : (c+1)*r < Fintype.card ι) :
    ∃ p : F[X], p≠0 ∧ p.natDegree ≤ M ∧ Universal S r p := by
  exact interpolateWith S P a b c r M pack deg (visible P nz inj) bound count

theorem Universal.mul [CharP F 2] (r : ℕ) (p : F[X])
    (univ : Universal S r p) {L : Type} [Field L] (φ : F →+* L)
    (x : L) (hx : (S.J.map φ).eval x=0) (hy : (S.U.map φ).eval x=0)
    (he : (S.e.map φ).eval x≠0) : ((Polynomial.X : L[X])-C x)^r ∣ (p.map φ) := by
  let I := Ideal.span ({((Polynomial.X : L[X])-C x)^r} : Set L[X])
  let A := L[X] ⧸ I
  let q : L[X] →+* A := Ideal.Quotient.mk I
  change _ ∣ _
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  change q (p.map φ)=0
  rcases subsingleton_or_nontrivial A with hs|ht
  · exact Subsingleton.elim _ _
  let : Nontrivial A := ht
  let z : L →+* A := q.comp C
  let σ : F →+* A := z.comp φ
  have : CharP A 2 := charP_of_injective_ringHom σ.injective 2
  have nil : (q ((Polynomial.X : L[X])-C x))^r=0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ex (p : F[X]) : p.eval₂ σ (z x) = z ((p.map φ).eval x) := by
    have e : eval₂RingHom σ (z x) = z.comp ((evalRingHom x).comp (mapRingHom φ)) := by
      ext <;> simp [σ]
    exact DFunLike.congr_fun e p
  have e : eval₂RingHom σ (z x + q ((Polynomial.X : L[X])-C x)) = q.comp (mapRingHom φ) := by
    ext <;> simp [σ,z]
  have h := univ A σ (z x) (q ((Polynomial.X : L[X])-C x)) nil
    (by rw [ex,hx,map_zero]) (by rw [ex,hy,map_zero]) (by rw [ex];exact (isUnit_iff_ne_zero.mpr he).map z)
  rw [e] at h
  exact h

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitOfTerminalJetFit44

-- Source unit TerminalJetSource44.lean
section UnitOfTerminalJetSource44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι : Type} [Field F] [CommRing R] [Fintype ι]



def here (p : F[X]) : F[X][X] := p.map C
def step (p : F[X]) : F[X][X] := (here p).comp (Polynomial.X+C Polynomial.X)

theorem here_deg (p : F[X]) : (here p).natDegree ≤ p.natDegree := natDegree_map_le

theorem step_deg (p : F[X]) : (step p).natDegree ≤ p.natDegree := by
  apply natDegree_comp_le.trans
  simpa using Nat.mul_le_mul (here_deg p) (show (Polynomial.X+C Polynomial.X : F[X][X]).natDegree ≤ 1 from
    (natDegree_add_le _ _).trans (max_le natDegree_X.le (by rw [natDegree_C];decide)))

theorem see_here (σ : F →+* R) (x y : R) (p : F[X]) :
    see σ x y (here p)=p.eval₂ σ x := by
  have eq : (see σ x y).comp (mapRingHom C) = eval₂RingHom σ x := by
    ext <;> simp [see]
  exact DFunLike.congr_fun eq p

theorem see_step (σ : F →+* R) (x y : R) (p : F[X]) :
    see σ x y (step p)=p.eval₂ σ (x+y) := by
  have eq : (see σ x y).comp ((eval₂RingHom C (Polynomial.X+C Polynomial.X)).comp
      (mapRingHom C)) = eval₂RingHom σ (x+y) := by
    ext <;> simp [see]
  exact DFunLike.congr_fun eq p

def AddPoly (f : F[X]) : Prop :=
  ∀ (R : Type) [CommRing R] [CharP R 2] (σ : F →+* R) (x y : R),
    f.eval₂ σ (x+y) = f.eval₂ σ x + f.eval₂ σ y

open B6444Field in
theorem add_linear [CharP F 2] (ι : BF64 →+* F) (xs : List BF64) : AddPoly (linear ι xs) := by
  intro R _ _ σ x y
  rw [linear_eval,linear_eval,linear_eval,ladd]

variable (S : Source F)

theorem pack_J (h p : F[X]) (add : AddPoly h) (eq : S.J=h*S.e+p) :
    Packed S 1 0 (S.e.natDegree + max S.e.natDegree p.natDegree) S.J := by
  let W := (here S.e * step S.e) * C h + here S.e * step p - here p * step S.e
  refine ⟨W,?_,?_⟩
  · have a := natDegree_mul_le.trans (Nat.add_le_add (here_deg S.e) (step_deg S.e))
    have b : ((here S.e * step S.e) * C h).natDegree ≤ S.e.natDegree + S.e.natDegree := by
      apply natDegree_mul_le.trans
      simpa using Nat.add_le_add a (natDegree_C h).le
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (b.trans (Nat.add_le_add_left (le_max_left _ _) _))
      (natDegree_mul_le.trans (Nat.add_le_add (here_deg S.e) ((step_deg p).trans (le_max_right _ _))))))
      (natDegree_mul_le.trans (by rw [Nat.add_comm]; exact Nat.add_le_add (step_deg S.e) ((here_deg p).trans (le_max_right _ _)))))
  intro R _ _ σ x y nil hJ hU he
  rw [eq,eval₂_add,eval₂_mul] at hJ
  unfold W
  simp only [eq,pow_one,pow_zero,one_mul,map_sub,map_add,map_mul,see_here,see_step,see_eval]
  change S.e.eval₂ σ x * (h.eval₂ σ (x+y)*S.e.eval₂ σ (x+y) + p.eval₂ σ (x+y)) = _
  rw [add R σ x y]
  linear_combination S.e.eval₂ σ (x+y) * hJ

theorem pack_e : Packed S 1 0 (S.e.natDegree+S.e.natDegree) S.e := by
  refine ⟨here S.e * step S.e,natDegree_mul_le.trans (Nat.add_le_add (here_deg _) (step_deg _)),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_mul,see_here,see_step,pow_one,pow_zero,one_mul]
  rfl

theorem step_pow [CharP R 2] (σ : F →+* R) (x y : R) (j : ℕ)
    (nil : y^(2^j)=0) (p : F[X]) :
    (p.eval₂ σ (x+y))^(2^j)=(p.eval₂ σ x)^(2^j) := by
  have eq : (frobenius R 2 ^ j).comp (eval₂RingHom σ (x+y)) =
      (frobenius R 2 ^ j).comp (eval₂RingHom σ x) := by
    ext <;> simp [iterate_frobenius,nil]
  simpa [iterate_frobenius] using DFunLike.congr_fun eq p

theorem pack_U (l p : F[X]) (j : ℕ) (pow : S.ℓ=2^j) (add : AddPoly l)
    (eq : S.U=l*S.e^S.ℓ+p^S.ℓ) : Packed S 0 S.ℓ 0 S.U := by
  refine ⟨C l,(natDegree_C _).le,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [pow] at nil
  rw [eq,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,pow] at hU
  rw [pow_zero,one_mul,see_eval,eq]
  change (l*S.e^S.ℓ+p^S.ℓ).eval₂ σ (x+y)=_
  rw [eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,pow,step_pow σ x y j nil,step_pow σ x y j nil,
    add R σ x y]
  linear_combination hU

theorem pack_ep (j : ℕ) (pow : S.ℓ=2^j) : Packed S 0 S.ℓ 0 (S.e^S.ℓ) := by
  refine ⟨1,natDegree_one.le,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [pow] at nil
  rw [pow_zero,one_mul,map_one,mul_one]
  change (S.e^S.ℓ).eval₂ σ (x+y)=_
  rw [eval₂_pow,pow,step_pow σ x y j nil]

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitOfTerminalJetSource44

-- Source unit TerminalJetGrid44.lean
section UnitOfTerminalJetGrid44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι : Type} [Field F] [CommRing R] [Fintype ι]



def Offers (S : Source F) (a b c d : ℕ) : Prop :=
  ∃ p : F[X], p≠0 ∧ p.natDegree=d ∧ Packed S a b c p

def Cut (S : Source F) (B : ℕ) : Prop :=
  ∃ r : ℕ, 0< r ∧ ∃ p : F[X], p≠0 ∧ p.natDegree < (B+1)*r ∧ Universal S r p

variable {S : Source F} {a b c d a' b' c' d' : ℕ}

theorem Offers.mul (h : Offers S a b c d) (g : Offers S a' b' c' d') :
    Offers S (a+a') (b+b') (c+c') (d+d') := by
  obtain ⟨p,hp,dp,cp⟩ := h
  obtain ⟨q,hq,dq,cq⟩ := g
  exact ⟨_,mul_ne_zero hp hq,by rw [natDegree_mul hp hq,dp,dq],cp.mul cq⟩

theorem Offers.pow (h : Offers S a b c d) (i : ℕ) :
    Offers S (i*a) (i*b) (i*c) (i*d) := by
  obtain ⟨p,hp,dp,cp⟩ := h
  exact ⟨_,pow_ne_zero i hp,by rw [natDegree_pow,dp],cp.pow i⟩

theorem Offers.mix (h : Offers S a b c d) (g : Offers S a b c (d+d'))
    (m i : ℕ) (le : i≤ m) :
    Offers S (m*a) (m*b) (m*c) (m*d+i*d') := by
  have t := (h.pow (m-i)).mul (g.pow i)
  rw [Nat.mul_add i d d',← Nat.add_assoc,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,
    ← Nat.add_mul,Nat.sub_add_cancel le] at t
  exact t

theorem Offers.shift (h : Offers S a b c d) (i : ℕ) :
    Offers S a b (c+i) (d+i) := by
  obtain ⟨p,hp,dp,cp⟩ := h
  exact ⟨_,mul_ne_zero hp (pow_ne_zero i X_ne_zero),
    by rw [natDegree_mul hp (pow_ne_zero _ X_ne_zero),dp,natDegree_X_pow],cp.shift i⟩

theorem Offers.raise (h : Offers S a b c d) (le : c≤ c') :
    Offers S a b c' d := by
  obtain ⟨p,hp,dp,cp⟩ := h
  exact ⟨p,hp,dp,cp.raise le⟩

theorem schedule (T : ι → ℕ) (h : ∀ i, Offers S a b c (T i))
    (r B : ℕ) (pos : 0< r) (low : r ≤ S.ℓ)
    (distinct : Function.Injective T) (high : ∀ i, T i < (B+1)*r)
    (count : (c+1)*r < Fintype.card ι) : Cut S B := by
  unfold Offers at h
  choose P nz eq ok using h
  have inj : Function.Injective (fun i => (P i).natDegree) := by
    intro i j ij
    apply distinct
    exact (eq i).symm.trans (ij.trans (eq j))
  have top (i : ι) : (P i).natDegree ≤ (B+1)*r-1 := by rw [eq]; exact Nat.le_sub_one_of_lt (high i)
  obtain ⟨p,hp,dp,z⟩ := interpolate S P a b c r _ ok nz top inj low count
  exact ⟨r,pos,p,hp,by have : 0<(B+1)*r := by positivity
                       omega,z⟩

def Axis (S : Source F) (a b c d t : ℕ) : Prop :=
  Offers S a b c d ∧ Offers S a b c (d+t)

theorem Axis.mix {t : ℕ} (u : Axis S a b c d t) (m : ℕ) (i : Fin (m+1)) :
    Offers S (m*a) (m*b) (m*c) (m*d+i.val*t) := u.1.mix u.2 m i.val (by omega)

theorem flat (S : Source F) : Axis S 0 0 0 0 0 := by
  have o : Offers S 0 0 0 0 := ⟨1,one_ne_zero,natDegree_one,by simpa using Packed.const S 1⟩
  exact ⟨o,o⟩

theorem grid {t t' A B C D T : ℕ} (u : Axis S a b c d t) (v : Axis S a' b' c' d' t')
    (w : Axis S A B C D T) (m n l k r M : ℕ) (pos : 0< r) (low : r≤ S.ℓ)
    (distinct : Function.Injective (fun z : Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1) =>
      z.1.val*t + z.2.1.val*t' + z.2.2.1.val*T + z.2.2.2.val))
    (high : m*(d+t)+n*(d'+t')+l*(D+T)+k < (M+1)*r)
    (count : (m*c+n*c'+l*C+k+1)*r < (m+1)*(n+1)*(l+1)*(k+1)) : Cut S M := by
  let T0 (z : Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1)) :=
    (m*d+z.1.val*t) + (n*d'+z.2.1.val*t') + (l*D+z.2.2.1.val*T) + z.2.2.2.val
  have supply (z) : Offers S (m*a+n*a'+l*A) (m*b+n*b'+l*B) (m*c+n*c'+l*C+k) (T0 z) :=
    (((u.mix m z.1).mul (v.mix n z.2.1)).mul (w.mix l z.2.2.1) |>.shift z.2.2.2.val).raise (by omega)
  apply schedule T0 supply r M pos low
  · intro x y eq
    unfold T0 at eq
    apply distinct
    dsimp only
    omega
  · intro z
    unfold T0
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at high
    have := Nat.mul_le_mul_right t (show z.1.val ≤ m by omega)
    have := Nat.mul_le_mul_right t' (show z.2.1.val ≤ n by omega)
    have := Nat.mul_le_mul_right T (show z.2.2.1.val ≤ l by omega)
    omega
  · simp only [Fintype.card_prod,Fintype.card_fin]
    simpa only [Nat.mul_assoc] using count

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitOfTerminalJetGrid44

-- Source unit TerminalJetSquare44.lean
section UnitOfTerminalJetSquare44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι : Type} [Field F] [CommRing R] [Fintype ι]



def pick (p q : F[X]) (i : Bool) : F[X] := if i then p else q

theorem pair_zero {p q : F[X]} (pn : p≠0) (cop : IsCoprime p q)
    (f : Bool → F[X]) (df : (f false).natDegree < p.natDegree)
    (zero : (∑ i, pick p q i * f i) = 0) : ∀ i, f i = 0 := by
  simp only [Fintype.sum_bool,pick,if_true,Bool.false_eq_true,if_false] at zero
  have dv : p ∣ f false := cop.dvd_of_dvd_mul_left
    ⟨-f true,by linear_combination zero⟩
  have hz : f false = 0 := by
    by_contra ne
    exact (not_le_of_gt df) (natDegree_le_of_dvd dv ne)
  rw [hz,mul_zero,add_zero] at zero
  rintro (_|_)
  · exact hz
  · exact (mul_eq_zero.mp zero).resolve_left pn

def square (p q u v : F[X]) (k : ℕ) (i : Bool × Bool × Fin (k+1)) : F[X] :=
  pick p q i.1 * pick u v i.2.1 * Polynomial.X^i.2.2.val

def row {k : ℕ} (w : Fin (k+1) → F) : F[X] := ∑ i, C (w i) * Polynomial.X^i.val

theorem row_deg {k : ℕ} (w : Fin (k+1) → F) : (row w).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];omega)

theorem row_zero {k : ℕ} (w : Fin (k+1) → F) (z : row w=0) (i : Fin (k+1)) : w i=0 := by
  by_contra h
  have ne : w≠0 := fun eq => h (congrFun eq i)
  apply visible (fun j : Fin (k+1) => (Polynomial.X : F[X])^j.val)
    (fun j => pow_ne_zero _ X_ne_zero) _ w ne z
  intro l m eq
  simpa only [natDegree_X_pow,Fin.val_inj] using eq

theorem square_independent {p q u v : F[X]} (k : ℕ) (pn : p≠0) (un : u≠0)
    (pc : IsCoprime p q) (uc : IsCoprime u v) (dv : v.natDegree ≤ u.natDegree)
    (dk : k < u.natDegree) (du : u.natDegree+k < p.natDegree)
    (w : Bool × Bool × Fin (k+1) → F) (hn : w≠0) :
    (∑ i, C (w i)*square p q u v k i)≠0 := by
  let r (i j : Bool) := row (fun t => w (i,j,t))
  let f (i : Bool) := ∑ j, pick u v j * r i j
  have df : (f false).natDegree ≤ u.natDegree+k := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    exact Nat.add_le_add (by unfold pick; split; exact le_rfl;exact dv) (row_deg _)
  have eq : (∑ i, C (w i)*square p q u v k i)=∑ i, pick p q i * f i := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold r row
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    unfold square
    ring
  rw [eq]
  intro z
  have fz := pair_zero pn pc f (df.trans_lt du) z
  apply hn
  funext ⟨i,j,t⟩
  have rz := pair_zero un uc (r i) ((row_deg _).trans_lt dk) (fz i)
  exact row_zero _ (rz j) t

theorem square_cut (S : Source F) (c k M : ℕ)
    (pc : IsCoprime S.J S.e) (uc : IsCoprime S.U (S.e^S.ℓ))
    (pn : S.J≠0) (un : S.U≠0)
    (pj : Packed S 1 0 c S.J) (pe : Packed S 1 0 c S.e)
    (pu : Packed S 0 S.ℓ 0 S.U) (pv : Packed S 0 S.ℓ 0 (S.e^S.ℓ))
    (de : S.e.natDegree ≤ S.J.natDegree) (dv : (S.e^S.ℓ).natDegree ≤ S.U.natDegree)
    (dk : k < S.U.natDegree) (du : S.U.natDegree+k < S.J.natDegree)
    (low : 3≤ S.ℓ) (high : S.J.natDegree+S.U.natDegree+k < (M+1)*3)
    (count : (c+k+1)*3 < 4*(k+1)) : Cut S M := by
  let P := square S.J S.e S.U (S.e^S.ℓ) k
  have pk (z) : Packed S 1 S.ℓ (c+k) (P z) := by
    have a : Packed S 1 0 c (pick S.J S.e z.1) := by unfold pick;split;exact pj;exact pe
    have b : Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1) := by unfold pick;split;exact pu;exact pv
    simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
      (show c+0+z.2.2.val ≤ c+k by omega)
  have top (z) : (P z).natDegree ≤ S.J.natDegree+S.U.natDegree+k := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact de)
        (by unfold pick;split;exact le_rfl;exact dv)
    · rw [natDegree_X_pow];omega
  have count' : (c+k+1)*3 < Fintype.card (Bool × Bool × Fin (k+1)) := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨p,hp,dp,cut⟩ := interpolateWith S P 1 S.ℓ (c+k) 3 _ pk top
    (square_independent k pn un pc uc dv dk du) low count'
  exact ⟨3,by decide,p,hp,dp.trans_lt high,cut⟩

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitOfTerminalJetSquare44

-- Source unit TerminalJetFrame44.lean
section UnitOfTerminalJetFrame44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι : Type} [Field F] [CommRing R] [Fintype ι]



structure Frame (S : Source F) (P D : ℕ) (h l p : F[X]) : Prop where
  len : S.ℓ=P
  pow : ∃ j, P=2^j
  jn : S.J≠0
  en : S.e≠0
  un : S.U≠0
  red : IsCoprime S.J S.e
  redU : IsCoprime S.U (S.e^S.ℓ)
  high : AddPoly h
  low : AddPoly l
  ej : S.J=h*S.e+p
  eu : S.U=l*S.e^S.ℓ+p^S.ℓ
  jd : S.J.natDegree=S.e.natDegree+D
  top : S.U.natDegree=max (P*S.e.natDegree+P/2) (P*p.natDegree)

variable {S : Source F} {P D : ℕ} {h l p : F[X]}

theorem Frame.pack (f : Frame S P D h l p) {c : ℕ}
    (bound : S.e.natDegree+max S.e.natDegree p.natDegree ≤ c) :
    Packed S 1 0 c S.J ∧ Packed S 1 0 c S.e ∧
    Packed S 0 S.ℓ 0 S.U ∧ Packed S 0 S.ℓ 0 (S.e^S.ℓ) := by
  obtain ⟨j,hj⟩ := f.pow
  exact ⟨(pack_J S h p f.high f.ej).raise bound,(pack_e S).raise
    ((Nat.add_le_add_left (le_max_left S.e.natDegree p.natDegree) _).trans bound),
    pack_U S l p j (f.len.trans hj) f.low f.eu,pack_ep S j (f.len.trans hj)⟩

theorem Frame.axes (f : Frame S P D h l p) {d c T : ℕ}
    (ed : S.e.natDegree=d) (yd : S.U.natDegree=P*d+T)
    (bound : d+max d p.natDegree ≤ c) :
    Axis S 1 0 c d D ∧ Axis S 0 P 0 (P*d) T := by
  obtain ⟨a,b,c0,e⟩ := f.pack (c:=c) (by rwa [ed])
  have le := f.len
  rw [le] at c0 e
  exact ⟨⟨⟨S.e,f.en,ed,b⟩,⟨S.J,f.jn,by rw [f.jd,ed],a⟩⟩,
    ⟨⟨_,pow_ne_zero P f.en,by rw [natDegree_pow,ed],e⟩,⟨S.U,f.un,yd,c0⟩⟩⟩

theorem Frame.smallSquare (f : Frame S P D h l p) (c k M : ℕ)
    (bound : S.e.natDegree+max S.e.natDegree p.natDegree ≤ c)
    (dk : k < S.U.natDegree) (du : S.U.natDegree+k < S.J.natDegree)
    (low : 3≤ P) (high : S.J.natDegree+S.U.natDegree+k < (M+1)*3)
    (count : (c+k+1)*3 < 4*(k+1)) : Cut S M := by
  obtain ⟨a,b,c0,e⟩ := f.pack bound
  exact square_cut S c k M f.red f.redU f.jn f.un a b c0 e
    (by rw [f.jd];omega) (by rw [natDegree_pow,f.len,f.top];omega) dk du
    (by rwa [f.len]) high count

theorem Frame.direct (f : Frame S P D h l p) (M : ℕ) (b : S.U.natDegree ≤ M) :
    Cut S M := by
  refine ⟨1,by decide,S.U,f.un,by omega,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [pow_one] at nil
  rw [nil,add_zero]
  exact hU

theorem Frame.cap32 (f : Frame S 128 16384 h l p) (y : S.U.natDegree≤15104) :
    Cut S ((17408+S.U.natDegree)/3) := by
  by_cases sm : S.U.natDegree ≤ 8704
  · exact f.direct _ (by omega)
  have := f.top
  have := f.jd
  exact f.smallSquare 236 768 _ (by omega) (by omega) (by omega) (by decide)
    (by omega) (by decide)

theorem Frame.cap64 (f : Frame S 256 8192 h l p) (y : S.U.natDegree≤7808) :
    Cut S ((8448+S.U.natDegree)/3) := by
  by_cases sm : S.U.natDegree ≤ 4224
  · exact f.direct _ (by omega)
  have := f.top
  have := f.jd
  exact f.smallSquare 60 192 _ (by omega) (by omega) (by omega) (by decide)
    (by omega) (by decide)

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitOfTerminalJetFrame44

-- Source unit TerminalFieldCoeff44.lean
section UnitOfTerminalFieldCoeff44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι : Type} [Field F] [CommRing R] [Fintype ι]


variable [CharP F 2] (η : BF64 →+* F)

def atIndex (xs : List BF64) (n : ℕ) : BF64 := xs[n]?.getD 0

theorem linear_cons (u : BF64) (xs : List BF64) :
    linear η (u::xs) = C (η u)*Polynomial.X + expand F 2 (linear η xs) := by
  have t := linear_eval η C xs ((Polynomial.X:F[X])^2)
  exact congrArg (fun p => C (η u)*Polynomial.X+p) t.symm

theorem coeff_linear (xs : List BF64) (n : ℕ) :
    (linear η xs).coeff (2^n) = η (atIndex xs n) := by
  induction xs generalizing n with
  | nil => simp [linear,leval,atIndex]
  | cons u xs ih =>
    rw [linear_cons,coeff_add,coeff_C_mul,coeff_X]
    cases n with
    | zero =>
      rw [pow_zero,coeff_expand (by decide : 0<(2:ℕ)),ite_eq_right (by decide : ¬ (2:ℕ) ∣ 1)]
      simp [atIndex]
    | succ n =>
      have ne : 2^(n+1)≠(1:ℕ) := ne_of_gt (one_lt_pow₀ (by decide) (by omega))
      rw [ite_eq_right (by omega),mul_zero,zero_add,pow_succ,
        coeff_expand_mul (by decide : 0<(2:ℕ)),ih]
      simp [atIndex]

theorem linear_degree_le (xs : List BF64) (i : ℕ) (len : xs.length ≤ i+1) :
    (linear η xs).natDegree ≤ 2^i := by
  induction xs generalizing i with
  | nil => simp [linear,leval]
  | cons u xs ih =>
    rw [linear_cons]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X];exact Nat.one_le_pow _ _ (by decide))
    rw [natDegree_expand]
    cases i with
    | zero =>
      have : xs=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at len;omega)
      simp [this,linear,leval]
    | succ i =>
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (ih _ (by simp only [List.length_cons] at len;omega))

theorem linear_degree (xs : List BF64) (i : ℕ) (len : xs.length ≤ i+1)
    (nz : atIndex xs i ≠ 0) : (linear η xs).natDegree=2^i := by
  refine le_antisymm (linear_degree_le η xs i len) (le_natDegree_of_ne_zero ?_)
  rw [coeff_linear]
  exact (map_ne_zero η).mpr nz

theorem linear_shape (xs : List BF64) (n : ℕ) (ne : (linear η xs).coeff n ≠ 0) :
    ∃ j, n=2^j := by
  induction xs generalizing n with
  | nil => simp [linear,leval] at ne
  | cons u xs ih =>
    by_cases h : n=1
    · exact ⟨0,h⟩
    rw [linear_cons,coeff_add,coeff_C_mul,coeff_X,ite_eq_right (by omega),
      mul_zero,zero_add,coeff_expand (by decide : 0<(2:ℕ))] at ne
    split at ne
    · obtain ⟨j,hj⟩ := ih _ ne
      exact ⟨j+1,by rw [pow_succ,←hj];omega⟩
    contradiction

end
end ProximityPrize.SubmissionBinaryLower.B6444Field
end UnitOfTerminalFieldCoeff44

-- Source unit TerminalFieldRead44.lean
section UnitOfTerminalFieldRead44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι : Type} [Field F] [CommRing R] [Fintype ι]


def dot (i : ℕ) (w xs : List BF64) : BF64 :=
  match w with
  | [] => 0
  | a::w => a * atIndex xs i + dot (i+1) w xs

variable (η : BF64 →+* F)
def readVec (i : ℕ) (w : List BF64) (p : F[X]) : F :=
  match w with
  | [] => 0
  | a::w => η a * p.coeff (2^i) + readVec (i+1) w p

theorem read_zero (i : ℕ) (w : List BF64) : readVec η i w 0=0 := by
  induction w generalizing i <;> simp_all [readVec]

theorem read_add (i : ℕ) (w : List BF64) (p q : F[X]) :
    readVec η i w (p+q)=readVec η i w p + readVec η i w q := by
  induction w generalizing i with
  | nil => simp [readVec]
  | cons a w ih => rw [readVec,readVec,readVec,ih,coeff_add];ring

theorem read_sub (i : ℕ) (w : List BF64) (p q : F[X]) :
    readVec η i w (p-q)=readVec η i w p - readVec η i w q := by
  apply eq_sub_of_add_eq
  rw [← read_add,sub_add_cancel]

theorem read_scale (i : ℕ) (w : List BF64) (z : F) (p : F[X]) :
    readVec η i w (C z * p)=z * readVec η i w p := by
  induction w generalizing i with
  | nil => simp [readVec]
  | cons a w ih => rw [readVec,readVec,ih,coeff_C_mul];ring

omit [Fintype ι] in
theorem read_sum (i : ℕ) (w : List BF64) (p : ι → F[X]) (s : Finset ι) :
    readVec η i w (∑ j ∈ s, p j) = ∑ j ∈ s, readVec η i w (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [read_zero]
  | @insert a s ne ih => rw [Finset.sum_insert ne,Finset.sum_insert ne,read_add,ih]

theorem read_agree (i : ℕ) (w : List BF64) (p q : F[X])
    (same : ∀ j, i≤ j → j < i+w.length → p.coeff (2^j) = q.coeff (2^j)) :
    readVec η i w p = readVec η i w q := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons] at same
    rw [readVec,readVec,same i le_rfl (by omega),ih (i+1)
      (fun j lo hi => same j (by omega) (by omega))]

variable [CharP F 2]
theorem read_linear (i : ℕ) (w xs : List BF64) :
    readVec η i w (linear η xs) = η (dot i w xs) := by
  induction w generalizing i with
  | nil => simp [dot,readVec]
  | cons a w ih => rw [dot,readVec,map_add,map_mul,coeff_linear,ih]

theorem linear_shift (n : ℕ) (xs : List BF64) :
    (linear η xs)^(2^n) = linear η (shift n xs) := by
  unfold linear
  rw [lshift]

theorem recover [DecidableEq ι] (n : ℕ) (w rows : ι → List BF64) (P : ι → F[X])
    (correct : ∀ i j, dot n (w i) (rows j)=if i=j then 1 else 0)
    (matchRows : ∀ i j k, n≤ k → k< n+(w i).length → (P j).coeff (2^k) =
      (linear η (rows j)).coeff (2^k))
    (v : ι → F) (ne : v≠0) : (∑ j, C (v j) * P j) ≠ 0 := by
  classical
  intro eq
  apply ne
  funext i
  have t := congrArg (readVec η n (w i)) eq
  rw [read_zero,read_sum,Finset.sum_eq_single i] at t
  · rw [read_scale,read_agree η n (w i) _ _ (matchRows i i),read_linear,correct,
      ite_eq_left rfl,map_one,mul_one] at t
    exact t
  · intro j _ nj
    rw [read_scale,read_agree η n (w i) _ _ (matchRows i j),read_linear,correct,
      ite_eq_right (Ne.symm nj),map_zero,mul_zero]
  simp

end
end ProximityPrize.SubmissionBinaryLower.B6444Field
end UnitOfTerminalFieldRead44

-- Source unit TerminalJetSparse44.lean
section UnitOfTerminalJetSparse44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι : Type} [Field F] [CommRing R] [Fintype ι]



open B6444Field
def Sparse (p : F[X]) : Prop := ∀ n : ℕ, 0< n → p.coeff n≠0 → ∃ j, n=2^j

variable [CharP F 2]

theorem sparse_linear (η : BF64 →+* F) (xs : List BF64) : Sparse (linear η xs) :=
  fun i _ ne => linear_shape η xs i ne

omit [CharP F 2] in
theorem sparse_small {p : F[X]} (d : p.natDegree≤2) : Sparse p := by
  intro i hi ne
  have := le_natDegree_of_ne_zero ne
  by_cases z : i=1
  · exact ⟨0,z⟩
  exact ⟨1,by omega⟩

omit [CharP F 2] in
theorem Sparse.add {p q : F[X]} (a : Sparse p) (b : Sparse q) : Sparse (p+q) := by
  intro i hi ne
  rw [coeff_add] at ne
  by_cases hn : p.coeff i=0
  · exact b i hi (by simpa [hn] using ne)
  exact a i hi hn

theorem support_pow (p : F[X]) (j i : ℕ) (nz : (p^(2^j)).coeff i≠0) :
    ∃ r : ℕ, i=r*2^j ∧ p.coeff r≠0 := by
  by_contra hn
  apply nz
  have eq : p=∑ n ∈ p.support, monomial n (p.coeff n) := p.sum_monomial_eq.symm
  rw [eq,sum_pow_char_pow,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n mem
  have ne : n*2^j≠i := fun u => hn ⟨n,u.symm,mem_support_iff.mp mem⟩
  rw [monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne (Ne.symm ne)]

theorem Sparse.twist {p : F[X]} (a : Sparse p) (j : ℕ) : Sparse (p^(2^j)) := by
  intro i hi ne
  obtain ⟨r,rfl,hr⟩ := support_pow _ _ _ ne
  obtain ⟨s,hs⟩ := a r (Nat.pos_of_mul_pos_right hi) hr
  exact ⟨s+j,by rw [hs,pow_add]⟩

omit [CharP F 2] in
theorem sparse_sum (P : ι → F[X]) (v : ι → F) (sp : ∀ i,Sparse (P i)) :
    Sparse (∑ i, C (v i)*P i) := by
  intro k hk ne
  rw [finsetSum_coeff] at ne
  obtain ⟨i,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  rw [coeff_C_mul] at nz
  exact sp i k hk (right_ne_zero_of_mul nz)

omit [CharP F 2] in
theorem sparse_cut (S : Source F) (P : ι → F[X]) (k m : ℕ)
    (sp : ∀ i,Sparse (P i))
    (top : ∀ i, (P i).natDegree ≤ 2^(k+m))
    (univ : ∀ i, Universal S 1 (P i))
    (ind : ∀ v : ι → F, v≠0 → (∑ i, C (v i)*P i)≠0)
    (dim : m < Fintype.card ι) : Cut S (2^k) := by
  let T : (ι → F) →ₗ[F] (Fin m → F) :=
    { toFun := fun w j => ∑ i, w i * (P i).coeff (2^(k+j.val+1))
      map_add' := by intro w v;ext u;simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a w;ext u;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        mul_assoc,Finset.mul_sum] }
  have ne : ∃ w : ι → F, w≠0 ∧ T w=0 := by
    by_contra h
    push Not at h
    have inj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
      intro w hw
      by_contra hn
      exact h w hn hw
    have hi := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at hi
    omega
  obtain ⟨w,hn,h⟩ := ne
  let p := ∑ i,C (w i)*P i
  have pn : p≠0 := ind _ hn
  have lo : p.natDegree ≤ 2^k := by
    have high : p.natDegree ≤ 2^(k+m) :=
      natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (top i)
    by_contra! lt
    have nc : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr pn
    obtain ⟨j,hj⟩ := sparse_sum P w sp p.natDegree (lt_of_le_of_lt (Nat.zero_le _) lt) nc
    rw [hj] at lt high nc
    have j1 := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp lt
    have j2 := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp high
    apply nc
    rw [show j=k+(j-k-1)+1 by omega]
    unfold p
    simp only [finsetSum_coeff,coeff_C_mul]
    exact congrFun h ⟨j-k-1,by omega⟩
  refine ⟨1,by decide,p,pn,by omega,?_⟩
  intro R _ _ σ x y nil hJ hU he
  unfold p
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_mul,univ i R σ x y nil hJ hU he,mul_zero]

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitOfTerminalJetSparse44

-- Source unit TerminalJetRank44.lean
section UnitOfTerminalJetRank44
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι : Type} [Field F] [CommRing R] [Fintype ι]



open B6444Field

variable {S : Source F} {P D : ℕ} {h l p : F[X]} [CharP F 2]

omit [CharP F 2] in
theorem normalize (f : Frame S P D h l p) (e0 : S.e.natDegree=0) :
    ∃ q : F[X], q.natDegree≤ p.natDegree ∧
      (h+q).natDegree=S.J.natDegree ∧ (l+q^P).natDegree=S.U.natDegree ∧
      Universal S 1 (h+q) ∧ Universal S 1 (l+q^P) := by
  obtain ⟨z,hz⟩ := natDegree_eq_zero.mp e0
  have zn : z≠0 := by intro hc;apply f.en;rw [←hz,hc,map_zero]
  let q := C z⁻¹*p
  have id : C z*q=p := by
    unfold q
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ zn,map_one,one_mul]
  have aa : C z*(h+q)=S.J := by rw [mul_add,id,hz,mul_comm,f.ej]
  have bb : C (z^P)*(l+q^P)=S.U := by
    rw [map_pow,mul_add,←mul_pow,id,hz,mul_comm,f.eu,f.len]
  have zero {t : F} {a b : F[X]} (tn : t≠0) (eq : C t * a=b)
      (univ : Universal S 1 b) : Universal S 1 a := by
    intro R _ _ σ x y nil hJ hU he
    have z := univ R σ x y nil hJ hU he
    rw [←eq,map_mul] at z
    apply ((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp
    rw [mul_zero]
    exact z
  refine ⟨q,natDegree_C_mul_le _ _,by rw [←aa,natDegree_C_mul zn],
    by rw [←bb,natDegree_C_mul (pow_ne_zero _ zn)],zero zn aa ?_,zero (pow_ne_zero _ zn) bb ?_⟩
  · intro R _ _ σ x y nil hJ hU he
    rw [pow_one] at nil
    rw [nil,add_zero]
    exact hJ
  · intro R _ _ σ x y nil hJ hU he
    rw [pow_one] at nil
    rw [nil,add_zero]
    exact hU

def orbit (a b : ℕ) (u v : F[X]) : Fin (a+1) ⊕ Fin (b+1) → F[X]
  | .inl i => u^(2^i.val)
  | .inr j => v^(2^j.val)

def labels (a b : ℕ) (lo hi : List BF64) : Fin (a+1) ⊕ Fin (b+1) → List BF64
  | .inl i => shift i.val lo
  | .inr j => shift j.val hi

theorem affine_rank (η : BF64 →+* F) (lo hi : List BF64)
    (a b k m s j : ℕ) (f : Frame S (2^j) D (linear η hi) (linear η lo) p)
    (e0 : S.e.natDegree=0) (dp : p.natDegree≤2)
    (small : 2^b*p.natDegree < 2^s)
    (top1 : 2^a*S.U.natDegree ≤ 2^(k+m)) (top2 : 2^b*S.J.natDegree ≤ 2^(k+m))
    (dim : m < (a+1)+(b+1))
    (w : Fin (a+1) ⊕ Fin (b+1) → List BF64)
    (len : ∀ i,s+(w i).length ≤ j)
    (inv : ∀ i t,dot s (w i) (labels a b lo hi t) = if i=t then 1 else 0) :
    Cut S (2^k) := by
  obtain ⟨q,dq,dv,du,zv,zu⟩ := normalize f e0
  let u := linear η lo + q^(2^j)
  let v := linear η hi + q
  apply sparse_cut S (orbit a b u v) k m
  · rintro (i|i)
    · exact ((sparse_linear η lo).add ((sparse_small (dq.trans dp)).twist j)).twist _
    · exact ((sparse_linear η hi).add (sparse_small (dq.trans dp))).twist _
  · rintro (i|i)
    · change (u^(2^i.val)).natDegree ≤ _
      rw [natDegree_pow,show u.natDegree=S.U.natDegree from du]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
        (show i.val≤ a by omega))).trans top1
    · change (v^(2^i.val)).natDegree ≤ _
      rw [natDegree_pow,show v.natDegree=S.J.natDegree from dv]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
        (show i.val≤ b by omega))).trans top2
  · rintro (i|i) R _ _ σ x y nil hJ hU he
    · rw [orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
        zero_pow (by positivity)]
    · rw [orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
        zero_pow (by positivity)]
  · apply recover η s w _ _ inv
    rintro i (t|t) n low high
    · have nj : n< j := high.trans_le (len i)
      rw [orbit,labels,←linear_shift]
      unfold u
      rw [add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
      by_contra ne
      rw [←pow_mul,Nat.mul_comm,pow_mul] at ne
      obtain ⟨r,hr,_⟩ := support_pow _ _ _ ne
      have rp : r≠0 := by intro rz;rw [rz,zero_mul] at hr;exact (by positivity : 0<(2:ℕ)^n).ne' hr
      have ll := Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero rp)
      have := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) nj
      omega
    · rw [orbit,labels,←linear_shift]
      unfold v
      rw [add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_pow]
      exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
        (show t.val≤ b by omega)) dq) (small.trans_le (Nat.pow_le_pow_right (by decide) low))
  · simpa only [Fintype.card_sum,Fintype.card_fin] using dim

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitOfTerminalJetRank44

-- Source unit LocatorSpectrum6422.lean
section UnitOfLocatorSpectrum6422
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6422Locator
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6401Params B6407ExteriorNative
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private def word (i : ℕ) : BF64 := BF64.ofBitVec (BitVec.ofNat 64 (2^i))

private theorem word_mod (i : ℕ) (small : i < 64) :
    BF64.toQuot (word i) = AdjoinRoot.mk BF64.basePoly (X^i) := by
  have unit := BinaryField.toPoly_one_shiftLeft (w := 64) i small
  rw [Nat.shiftLeft_eq, one_mul] at unit
  unfold BF64.toQuot BF64.toPolyBF64 word
  rw [BF64.toBitVec_ofBitVec]
  exact congrArg (AdjoinRoot.mk BF64.basePoly) unit

private theorem word_power (i : ℕ) (small : i < 64) : word 1 ^ i = word i := by
  apply BF64.toQuot_injective
  rw [BF64.toQuot_npow, word_mod _ small, word_mod 1 (by decide), pow_one, map_pow]

private theorem base_not_fixed (k : ℕ) (h : 0 < k) (lo : k ≤ 21) :
    word 1 ^ (2^k) ≠ word 1 := by
  intro eq
  let ι := AdjoinRoot.mk BF64.basePoly
  have gen : ι X ^ (2^k) = ι X := by
    have b := congrArg BF64.toQuot eq
    rw [BF64.toQuot_npow, word_mod 1 (by decide), pow_one] at b
    exact b
  have fixed (p : (ZMod 2)[X]) : ι p ^ (2^k) = ι p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, add_pow_char_pow _ _ 2 k, hp, hq]
    | monomial n c =>
      have zeroOrOne : c = 0 ∨ c = 1 := by
        have bound := c.val_lt
        have hv : c.val = 0 ∨ c.val = 1 := by omega
        have e := ZMod.natCast_zmod_val c
        rcases hv with hc|hc
        · left; simpa [hc] using e.symm
        · right; simpa [hc] using e.symm
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow, pow_right_comm (ι X), gen]
      rcases zeroOrOne with rfl|rfl <;> simp
  have allElements (a : BF64) : a ^ (2^k) = a := by
    apply BF64.toQuot_injective
    rw [BF64.toQuot_npow]
    exact fixed (BF64.toPolyBF64 a)
  let p : BF64[X] := X^(2^k) - X
  have two : 1 < 2^k := one_lt_pow₀ (by decide) h.ne'
  have pn : p ≠ 0 := X_pow_sub_X_ne_zero two
  have inside : (Finset.univ : Finset BF64) ⊆ p.roots.toFinset := by
    intro a _
    apply Multiset.mem_toFinset.mpr
    rw [mem_roots pn]
    simp [IsRoot, p, allElements]
  have cnt := (Finset.card_le_card inside).trans
    (p.roots.toFinset_card_le.trans (card_roots' p))
  rw [Finset.card_univ, BF64.card_bf64] at cnt
  have dp : p.natDegree = 2^k := natDegree_X_pow_sub_X two
  rw [dp] at cnt
  exact (Nat.not_lt_of_ge cnt) (Nat.pow_lt_pow_right (by decide) (by omega))

private noncomputable def alpha : K := algebraMap BF64 K (word 1)

private theorem alpha_root (i : ℕ) (small : i ≤ 20) : Ndom.eval (alpha ^ i) = 0 := by
  have h : 2^i < 2^21 := Nat.pow_lt_pow_right (by decide) (by omega)
  have ha : alpha ^ i = BinaryIRSProfile.domain ⟨2^i,h⟩ := by
    unfold alpha
    rw [← map_pow, word_power i (by omega)]
    rfl
  rw [ha]
  exact locator_root _

private theorem alpha_top (i : ℕ) (h : i < 21) : alpha^(2^21) ≠ alpha^(2^i) := by
  intro eq
  have cancel (j : ℕ) (u v : K) (e : u^(2^j) = v^(2^j)) : u=v := by
    induction j with
    | zero => simpa using e
    | succ j ih =>
      rw [pow_succ, pow_mul, pow_mul] at e
      exact ih (frobenius_inj K 2 e)
  have r : (alpha ^ (2^(21-i))) ^ (2^i) = alpha ^ (2^i) := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h.le, eq]
  have u := cancel i _ _ r
  unfold alpha at u
  rw [← map_pow] at u
  exact base_not_fixed (21-i) (by omega) (by omega) ((algebraMap BF64 K).injective u)

private theorem linear_moments (p : K[X]) (z : K) (n i : ℕ)
    (lin : IsLinearized p) (degree : p.natDegree = 2^n) (root : p.eval (z^i) = 0) :
    ∑ j ∈ Finset.range (n+1), p.coeff (2^j) * (z ^ (2^j)) ^ i = 0 := by
  classical
  have pm : StrictMono (fun j : ℕ => (2:ℕ)^j) :=
    fun _ _ hh => Nat.pow_lt_pow_right (by decide) hh
  have incl : p.support ⊆ (Finset.range (n+1)).image (fun j : ℕ => (2:ℕ)^j) := by
    intro u hn
    have nz := mem_support_iff.mp hn
    obtain ⟨j, rfl⟩ := lin u nz
    have jle := le_natDegree_of_ne_zero nz
    rw [degree] at jle
    have hj : j < n+1 := Nat.lt_succ_of_le (pm.le_iff_le.mp jle)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  rw [eval_eq_sum] at root
  unfold Polynomial.sum at root
  rw [Finset.sum_subset incl, Finset.sum_image pm.injective.injOn] at root
  · simpa only [pow_right_comm z i] using root
  · intro n _ no
    simp only [notMem_support_iff.mp no, zero_mul]

private theorem locator_weighted (f : K[X]) (z : K) (lin : IsLinearized f)
    (deg : f.natDegree = 2^21) (hroot : ∀ i : ℕ, i ≤ 20 → f.eval (z^i) = 0) (p : K[X]) (hp : p.natDegree ≤ 20) :
    ∑ j ∈ Finset.range (21+1), f.coeff (2^j) * p.eval (z^(2^j)) = 0 := by
  simp only [eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have small : i ≤ 20 := by have := Finset.mem_range.mp hi; omega
  have e := congrArg (fun z => p.coeff i * z) (linear_moments f z 21 i lin deg (hroot i small))
  simp only [Finset.mul_sum, mul_zero] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem spectrum (f : K[X]) (z : K) (lin : IsLinearized f)
    (deg : f.natDegree = 2^21) (hroot : ∀ i : ℕ, i ≤ 20 → f.eval (z^i) = 0)
    (htop : ∀ i : ℕ, i < 21 → z^(2^21) ≠ z^(2^i)) (j : ℕ) (hj : j ≤ 21) : f.coeff (2^j) ≠ 0 := by
  classical
  have top : f.coeff (2^21) ≠ 0 := by
    have n : f ≠ 0 := by
      intro hn
      have := deg
      rw [hn, natDegree_zero] at this
      omega
    rw [show (2:ℕ)^21=f.natDegree from deg.symm]
    exact leadingCoeff_ne_zero.mpr n
  by_cases eq : j = 21
  · exact eq ▸ top
  have mem : j ∈ Finset.range 21 := Finset.mem_range.mpr (by omega)
  intro missing
  let s := (Finset.range 21).erase j
  let q (k : ℕ) : K[X] := X - C (z^(2^k))
  let p := ∏ k ∈ s, q k
  have hp : p.natDegree ≤ 20 := by
    refine (natDegree_prod_le s q).trans ?_
    simp only [q, natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, s,
      Finset.card_erase_of_mem mem, Finset.card_range]
    decide
  have wt := locator_weighted f z lin deg hroot p hp
  rw [Finset.sum_eq_single_of_mem 21 (by decide)] at wt
  · apply (mul_ne_zero top _) wt
    unfold p
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have kh := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    simpa [q] using sub_ne_zero.mpr (htop k kh)
  · intro k hk kt
    by_cases ej : k = j
    · rw [ej, missing, zero_mul]
    have m : k ∈ s := Finset.mem_erase.mpr ⟨ej, Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hk
      omega)⟩
    have val : p.eval (z^(2^k)) = 0 := by
      unfold p
      rw [eval_prod]
      exact Finset.prod_eq_zero m (by simp [q])
    rw [val, mul_zero]

def allCoeffs (f : K[X]) : Prop := ∀ j : ℕ, j ≤ 21 → f.coeff (2^j) ≠ 0
private theorem fullSpectrum (f : K[X]) (lin : IsLinearized f) (d : f.natDegree = 2^21)
    (r : ∀ i : ℕ, i ≤ 20 → f.eval (alpha^i) = 0) : allCoeffs f :=
  spectrum f alpha lin d r alpha_top
theorem locator_coeff_ne : allCoeffs Ndom :=
  fullSpectrum Ndom (Eq.mp (congrArg IsLinearized subDomPoly_21)
    (subDomPoly_linearized_and_coeff1 21 le_rfl).1) locator_degree alpha_root
end ProximityPrize.SubmissionBinaryLower.B6422Locator
end UnitOfLocatorSpectrum6422
