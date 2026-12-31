-- Ported from Harry0597 (65f503b22)
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial

def order (e m l v : ℕ) := e*l - min m l + 2*v

def rank (e M m : ℕ) := ∑ l ∈ Finset.range (M+m), ∑ v ∈ Finset.range (min m l + 1),
  (M-order e m l v)

abbrev Index (e M m A B : ℕ) :=
  Σ l : Fin (M+m), Σ v : Fin (min m l.val + 1),
    Fin (M-order e m l.val v.val) × Fin A × Fin B

theorem card_index (e M m A B : ℕ) :
    Fintype.card (Index e M m A B) = rank e M m * (A*B) := by
  simp only [Index,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  simp only [rank,Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range
    (fun l => ∑ v : Fin (min m l+1), (M-order e m l v.val)*(A*B)) (M+m)]
  apply Finset.sum_congr rfl
  intro l _
  exact Fin.sum_univ_eq_sum_range (fun i => (M-order e m l i)*(A*B)) (min m l+1)

variable {e M m A B : ℕ} {K : Type} [Field K]
abbrev Ring₄ (K : Type) [Field K] := MvPolynomial (Fin 4) K
abbrev Space (K : Type) [Field K] := Polynomial (Ring₄ K)

def cut (K : Type) [Field K] (M : ℕ) : Space K →ₗ[K] (Fin M → Ring₄ K) where
  toFun f j := f.coeff j
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

@[simp] theorem cut_apply (f : Space K) (j : Fin M) : cut K M f j = f.coeff j := rfl

def var (K : Type) [Field K] (i : Fin 4) : Ring₄ K := MvPolynomial.X i

def seed (K : Type) [Field K] (s t : ℕ) : Space K :=
  C (var K 2)^s*C (var K 3)^t

def y (K : Type) [Field K] (e : ℕ) : Space K := X^e*C (var K 0)
def z (K : Type) [Field K] (e : ℕ) : Space K :=
  X^(e-1)*(C (var K 0)+X*C (var K 1))
def diff (K : Type) [Field K] (e : ℕ) : Space K := X*z K e-y K e

def atom (K : Type) [Field K] (e i b c v s t : ℕ) : Space K :=
  X^i*y K e^b*z K e^c*diff K e^v*seed K s t

def depth (e i b c v : ℕ) := i+e*b+(e-1)*c+(e+1)*v

theorem diff_eq (K : Type) [Field K] (he : 0 < e) :
    diff K e = X^(e+1)*C (var K 1) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  simp only [diff,z,y,Nat.succ_sub_one,pow_succ]
  ring

def tail (K : Type) [Field K] (b c v s t : ℕ) : Space K :=
  C (var K 0)^b * (C (var K 0) + X*C (var K 1))^c * C (var K 1)^v * seed K s t

theorem atom_eq (K : Type) [Field K] (he : 0 < e) (i b c v s t : ℕ) :
    atom K e i b c v s t = X^depth e i b c v * tail K b c v s t := by
  rw [atom,y,z,diff_eq K he,tail,depth]
  simp only [mul_pow,← pow_mul,pow_add]
  ring

theorem atom_lt (K : Type) [Field K] (he : 0 < e) (i b c v s t : ℕ)
    {n : ℕ} (hn : n < depth e i b c v) :
    (atom K e i b c v s t).coeff n = 0 := by
  rw [atom_eq K he,coeff_X_pow_mul',if_neg (by omega)]

def tag (u v s t : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 u+Finsupp.single 1 v+Finsupp.single 2 s+Finsupp.single 3 t

theorem atom_top (K : Type) [Field K] (he : 0 < e) (i b c v s t : ℕ) :
    (atom K e i b c v s t).coeff (depth e i b c v) =
      MvPolynomial.monomial (tag (b+c) v s t) 1 := by
  rw [atom_eq K he,coeff_X_pow_mul',if_pos le_rfl,tsub_self]
  change constantCoeff (tail K b c v s t) = _
  have hC (x : Ring₄ K) : constantCoeff (C x)=x := coeff_C_zero
  have hX : constantCoeff (X : Space K)=0 := by change (X:Space K).coeff 0=0; simp
  simp only [tail,seed,map_mul,map_pow,map_add,hC,hX,zero_mul,
    add_zero,var]
  rw [←pow_add,←mul_assoc]
  simp only [tag,MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,one_mul]

theorem tag_eq {i j a b s t u v : ℕ} (h : tag i j s t=tag a b u v) :
    i=a ∧ j=b ∧ s=u ∧ t=v := by
  have h₀ := DFunLike.congr_fun h 0
  have h₁ := DFunLike.congr_fun h 1
  have h₂ := DFunLike.congr_fun h 2
  have h₃ := DFunLike.congr_fun h 3
  simp [tag,Finsupp.single_apply] at h₀ h₁ h₂ h₃
  exact ⟨h₀,h₁,h₂,h₃⟩

theorem depth_eq (he : 0 < e) (i b c v : ℕ) (hv : c+v = min m (b+c+v)) :
    depth e i b c v = i+order e m (b+c+v) v := by
  have h1 : c+v ≤ e*(b+c+v) := (show c+v ≤ b+c+v by omega).trans
    (Nat.le_mul_of_pos_left _ he)
  rw [depth,order,←hv]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  simp only [Nat.succ_sub_one]
  simp only [Nat.succ_mul,Nat.mul_add] at h1 ⊢
  omega

def slot (K : Type) [Field K] (r : Index e M m A B) : Space K :=
  let u := min m r.1.val
  atom K e r.2.2.1.val (r.1.val-u) (u-r.2.1.val) r.2.1.val r.2.2.2.1.val r.2.2.2.2.val

def level (r : Index e M m A B) := r.2.2.1.val + order e m r.1.val r.2.1.val

def mark (r : Index e M m A B) : Fin 4 →₀ ℕ :=
  tag (r.1.val-r.2.1.val) r.2.1.val r.2.2.2.1.val r.2.2.2.2.val
theorem level_lt (r : Index e M m A B) : level r < M := by
  unfold level
  have h := r.2.2.1.isLt
  omega

theorem slot_depth (he : 0 < e) (r : Index e M m A B) :
    depth e r.2.2.1.val (r.1.val-min m r.1.val) (min m r.1.val-r.2.1.val) r.2.1.val =
    level r := by
  unfold level
  have hv := r.2.1.isLt
  have hl : r.1.val-min m r.1.val+(min m r.1.val-r.2.1.val)+r.2.1.val=r.1.val := by omega
  rw [depth_eq (m:=m) he _ _ _ _ (by rw [hl];omega),hl]

theorem slot_lower (K : Type) [Field K] (he : 0 < e) (r : Index e M m A B)
    {n : ℕ} (hn : n < level r) : (slot K r).coeff n = 0 := by
  exact atom_lt K he _ _ _ _ _ _ (by rw [slot_depth he]; exact hn)

theorem slot_top (K : Type) [Field K] (he : 0 < e) (r : Index e M m A B) :
    (slot K r).coeff (level r) = MvPolynomial.monomial (mark r) 1 := by
  rw [←slot_depth he r]
  unfold slot mark
  dsimp only
  rw [atom_top K he]
  have hv := r.2.1.isLt
  rw [show r.1.val-min m r.1.val+(min m r.1.val-r.2.1.val)=r.1.val-r.2.1.val by omega]

theorem distinguish {r s : Index e M m A B} (h : mark r=mark s) (ht : level r=level s) :
    r=s := by
  rcases r with ⟨⟨l,hl⟩,⟨v,hv⟩,⟨i,hi⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rcases s with ⟨⟨k,hk⟩,⟨u,hu⟩,⟨j,hj⟩,⟨c,hc⟩,⟨d,hd⟩⟩
  obtain ⟨h1,h2,h3,h4⟩ := tag_eq h
  simp only [level] at ht
  dsimp only at h1 h2 h3 h4 hv hu
  have h5 : l=k := by omega
  subst k u c d
  have h6 : i=j := by omega
  subst j
  rfl

theorem independent (K : Type) [Field K] (he : 0 < e) (M m A B : ℕ) :
    LinearIndependent K (fun r : Index e M m A B => cut K M (slot K r)) := by
  by_contra hn
  obtain ⟨g,hg,q,hq⟩ := Fintype.not_linearIndependent_iff.mp hn
  let T := Finset.univ.filter (fun r => g r ≠ 0)
  have hx : q ∈ T := mem_filter.mpr ⟨mem_univ _,hq⟩
  obtain ⟨r,hr,hmin⟩ := exists_min_image T level ⟨_,hx⟩
  have hr' := (mem_filter.mp hr).2
  have hv := congrFun hg ⟨level r,level_lt r⟩
  simp only [Finset.sum_apply,Pi.smul_apply,cut_apply,Pi.zero_apply] at hv
  change ∑ i, g i • (slot K i).coeff (level r) = 0 at hv
  have hd := congrArg (fun p : Ring₄ K => p.coeff (mark r)) hv
  rw [MvPolynomial.coeff_sum,Finset.sum_eq_single r] at hd
  · rw [slot_top K he r,MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,if_pos rfl,
      smul_eq_mul,mul_one,MvPolynomial.coeff_zero] at hd
    exact hr' hd
  · intro s _ hs
    by_cases hy : g s=0
    · rw [hy,zero_smul,MvPolynomial.coeff_zero]; rfl
    rcases (hmin s (mem_filter.mpr ⟨mem_univ _,hy⟩)).eq_or_lt with heq|hlt
    · have hm : mark s ≠ mark r := fun eq => hs (distinguish eq heq.symm)
      rw [heq,slot_top K he s,MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,if_neg hm,
        smul_zero]
    rw [slot_lower K he s hlt,smul_zero,MvPolynomial.coeff_zero]; rfl
  exact fun h => (h (mem_univ r)).elim

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1350000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial
variable {e M m A B : ℕ} {K : Type} [Field K]

def imageSpace (K : Type) [Field K] (e M m A B : ℕ) :
    Submodule K (Fin M → Ring₄ K) :=
  Submodule.span K (Set.range (fun r : Index e M m A B => cut K M (slot K r)))

theorem image_rank (K : Type) [Field K] (he : 0 < e) (M m A B : ℕ) :
    Module.finrank K (imageSpace K e M m A B) = rank e M m * (A*B) :=
  (finrank_span_eq_card (independent K he M m A B)).trans (card_index ..)

theorem cut_zero {f : Space K} : cut K M f=0 ↔ X^M ∣ f := by
  rw [X_pow_dvd_iff]
  constructor
  · exact fun h i hi => congrFun h ⟨i,hi⟩
  intro h
  funext i
  exact h _ i.isLt

theorem atom_ready (K : Type) [Field K] (he : 0 < e)
    {i b c v s t : ℕ} (hv : c+v=min m (b+c+v)) (hs : s<A) (ht : t<B) :
    cut K M (atom K e i b c v s t) ∈ imageSpace K e M m A B := by
  by_cases h : i+order e m (b+c+v) v < M
  · have hl : b+c+v < M+m := by
      have h1 := Nat.le_mul_of_pos_left (b+c+v) he
      unfold order at h
      omega
    have hi : i < M-order e m (b+c+v) v := by omega
    let r : Index e M m A B :=
      ⟨⟨b+c+v,hl⟩,⟨v,by dsimp; omega⟩,⟨i,hi⟩,⟨s,hs⟩,⟨t,ht⟩⟩
    have hslot : slot K r = atom K e i b c v s t := by
      dsimp only [slot,r]
      rw [←hv,show b+c+v-(c+v)=b by omega,Nat.add_sub_cancel]
    exact Submodule.subset_span ⟨r,congrArg (cut K M) hslot⟩
  have hz : cut K M (atom K e i b c v s t) = 0 := by
    funext j
    apply atom_lt K he
    rw [depth_eq he _ _ _ _ hv]
    omega
  rw [hz]
  exact Submodule.zero_mem _

theorem atom_mem (K : Type) [Field K] (he : 0 < e)
    {i b c v s t : ℕ} (hm : c+v≤m) (hs : s<A) (ht : t<B) :
    cut K M (atom K e i b c v s t) ∈ imageSpace K e M m A B := by
  induction b generalizing i c v with
  | zero => exact atom_ready K he (by omega) hs ht
  | succ b ih =>
    by_cases h : c+v=m
    · exact atom_ready K he (by omega) hs ht
    have ha : atom K e i (b+1) c v s t =
        atom K e (i+1) b (c+1) v s t - atom K e i b c (v+1) s t := by
      simp only [atom,pow_succ,diff]
      ring
    rw [ha,map_sub]
    exact Submodule.sub_mem _ (ih (by omega)) (ih (by omega))


def localSpace (K : Type) [Field K] (e m A B : ℕ) : Submodule K (Space K) :=
  Submodule.span K {f | ∃ i b c s t : ℕ, c≤m ∧ s<A ∧ t<B ∧
    f=atom K e i b c 0 s t}

theorem atom_local (K : Type) [Field K] {i b c v s t : ℕ}
    (hm : c+v≤m) (hs : s<A) (ht : t<B) :
    atom K e i b c v s t ∈ localSpace K e m A B := by
  induction v generalizing i b c with
  | zero => exact Submodule.subset_span ⟨i,b,c,s,t,hm,hs,ht,rfl⟩
  | succ v ih =>
    have ha : atom K e i b c (v+1) s t =
        atom K e (i+1) b (c+1) v s t - atom K e i (b+1) c v s t := by
      simp only [atom,pow_succ,diff]
      ring
    rw [ha]
    exact Submodule.sub_mem _ (ih (by omega)) (ih (by omega))

theorem slot_local (K : Type) [Field K] (r : Index e M m A B) :
    slot K r ∈ localSpace K e m A B := by
  have hv := r.2.1.isLt
  exact atom_local K (by omega) r.2.2.2.1.isLt r.2.2.2.2.isLt

theorem local_map (K : Type) [Field K] (he : 0 < e) (M m A B : ℕ) :
    (localSpace K e m A B).map (cut K M) = imageSpace K e M m A B := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,b,c,s,t,hc,hs,ht,rfl⟩
    exact atom_mem K he (by simpa using hc) hs ht
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  exact ⟨slot K r,slot_local K r,rfl⟩

theorem local_mul {m' A' B' : ℕ} {f g : Space K}
    (hf : f ∈ localSpace K e m (A+1) (B+1)) (hg : g ∈ localSpace K e m' A' B') :
    f*g ∈ localSpace K e (m+m') (A+A') (B+B') := by
  unfold localSpace at hf hg
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem g hg =>
      obtain ⟨i,b,c,s,t,hc,hs,ht,rfl⟩ := hf
      obtain ⟨j,b',c',s',t',hc',hs',ht',rfl⟩ := hg
      rw [show atom K e i b c 0 s t * atom K e j b' c' 0 s' t' =
          atom K e (i+j) (b+b') (c+c') 0 (s+s') (t+t') by
        simp only [atom,seed,pow_add,pow_zero]
        ring]
      exact atom_local K (by omega) (by omega) (by omega)


end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial
variable {e M m A B a b s : ℕ} {K : Type} [Field K] {F : Space K}

def orderAt (F : Space K) (s : ℕ) : Prop := X^s ∣ F ∧ ¬ X^(s+1) ∣ F

theorem shift_cut (hF : orderAt F s) {f : Space K} (hf : cut K M (F*f) = 0) :
    cut K (M-s) f = 0 := by
  apply cut_zero.mpr
  rcases le_total M s with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact one_dvd _
  obtain ⟨⟨G,hG⟩,h'⟩ := hF
  have hG' : ¬ X ∣ G := by
    intro hv
    apply h'
    rw [hG,pow_succ]
    exact mul_dvd_mul_left _ hv
  have hp := cut_zero.mp hf
  rw [hG,mul_assoc] at hp
  apply prime_X.pow_dvd_of_dvd_mul_left (M-s) hG'
  rw [show (X:Space K)^M = X^s*X^(M-s) by
    rw [←pow_add,Nat.add_sub_of_le h]] at hp
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hp

theorem independent_mul (he : 0 < e) (hF : orderAt F s) (M m A B : ℕ) :
    LinearIndependent K (fun r : Index e (M-s) m A B => cut K M (F*slot K r)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  apply Fintype.linearIndependent_iff.mp (independent K he (M-s) m A B) g
  have hx : cut K M (F * ∑ i, g i • slot K i) = 0 := by
    simpa only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul] using hg
  simpa only [map_sum,map_smul] using shift_cut hF hx

def multiples (F : Space K) (e s M m A B : ℕ) : Submodule K (Fin M → Ring₄ K) :=
  Submodule.span K (Set.range (fun r : Index e (M-s) m A B => cut K M (F*slot K r)))

theorem multiples_rank (he : 0 < e) (hF : orderAt F s) (M m A B : ℕ) :
    Module.finrank K (multiples F e s M m A B) = rank e (M-s) m * (A*B) :=
  (finrank_span_eq_card (independent_mul he hF M m A B)).trans (card_index ..)

theorem multiples_le (he : 0 < e) (hf : F ∈ localSpace K e 1 (a+1) (b+1))
    (s M m A B : ℕ) :
    multiples F e s M m A B ≤ imageSpace K e M (1+m) (a+A) (b+B) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  rw [←local_map K he]
  exact ⟨_, local_mul hf (slot_local K r),rfl⟩

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial
variable {e M m A B a b s : ℕ} {K : Type} [Field K] {F : Space K}

instance image_finite (K : Type) [Field K] (e M m A B : ℕ) :
    Module.Finite K (imageSpace K e M m A B) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

def residual (F : Space K) (e s M m A B a b : ℕ) :
    Submodule K (imageSpace K e M (1+m) (a+A) (b+B)) :=
  (multiples F e s M m A B).comap (imageSpace K e M (1+m) (a+A) (b+B)).subtype

abbrev Target (F : Space K) (e s M m A B a b : ℕ) :=
  (imageSpace K e M (1+m) (a+A) (b+B)) ⧸ residual F e s M m A B a b

theorem target_rank (he : 0 < e) (hF : orderAt F s)
    (hf : F ∈ localSpace K e 1 (a+1) (b+1)) (M m A B : ℕ) :
    Module.finrank K (Target F e s M m A B a b) +
      rank e (M-s) m * (A*B) = rank e M (1+m) * ((a+A)*(b+B)) := by
  have h := (residual F e s M m A B a b).finrank_quotient_add_finrank
  have hd := (Submodule.comapSubtypeEquivOfLe (multiples_le he hf s M m A B)).finrank_eq
  rw [image_rank K he] at h
  rw [←h,← multiples_rank he hF M m A B,←hd]
  rfl

def toTarget {D : Type} [AddCommGroup D] [Module K D] (F : Space K)
    (e s M m A B a b : ℕ) (he : 0 < e) (g : D →ₗ[K] Space K)
    (hg : ∀ z, g z ∈ localSpace K e (1+m) (a+A) (b+B)) :
    D →ₗ[K] Target F e s M m A B a b :=
  (residual F e s M m A B a b).mkQ.comp (((cut K M).comp g).codRestrict _
    (fun z => by rw [←local_map K he];exact ⟨g z,hg z,rfl⟩))

theorem divisible_of_target {D : Type} [AddCommGroup D] [Module K D] (F : Space K)
    (e s M m A B a b : ℕ) (he : 0 < e) (g : D →ₗ[K] Space K)
    (hg : ∀ z, g z ∈ localSpace K e (1+m) (a+A) (b+B)) (z : D)
    (hz : toTarget F e s M m A B a b he g hg z = 0) :
    ∃ H : Space K, X^M ∣ g z - F*H := by
  have hv : cut K M (g z) ∈ multiples F e s M m A B := by
    rw [toTarget,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  suffices hv' : ∃ H : Space K, cut K M (g z) = cut K M (F*H) by
    obtain ⟨H,hH⟩ := hv'
    exact ⟨H,cut_zero.mp (by rw [map_sub,hH,sub_self])⟩
  unfold multiples at hv
  generalize cut K M (g z) = f at hv ⊢
  induction hv using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨r,rfl⟩ := hp
    exact ⟨_,rfl⟩
  | zero => exact ⟨0,by rw [mul_zero,map_zero]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,by rw [mul_add,map_add,hu,hv]⟩
  | smul c _ _ hx =>
    obtain ⟨u,hu⟩ := hx
    exact ⟨c • u,by rw [mul_smul_comm,map_smul,hu]⟩

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial
variable {e M m A B a b s c d n : ℕ} {K : Type} [Field K] {F G : Space K}

def Bounded (e m a b : ℕ) (F : Space K) : Prop := F ∈ localSpace K e m (a+1) (b+1)

theorem Bounded.mono (h : Bounded e m a b F) (hm : m≤n) (ha : a≤c) (hb : b≤d) :
    Bounded e n c d F := by
  apply Submodule.span_mono (R:=K) _ h
  rintro f ⟨i,p,q,s,t,hq,hs,ht,he⟩
  exact ⟨i,p,q,s,t,hq.trans hm,by omega,by omega,he⟩

theorem Bounded.mul (h : Bounded e m a b F) (h' : Bounded e n c d G) :
    Bounded e (m+n) (a+c) (b+d) (F*G) := by
  unfold Bounded at *
  simpa only [add_assoc] using local_mul h h'

theorem Bounded.add (h : Bounded e m a b F) (h' : Bounded e m a b G) :
    Bounded e m a b (F+G) := Submodule.add_mem _ h h'

theorem Bounded.smul (h : Bounded e m a b F) (x : K) :
    Bounded e m a b (x • F) := Submodule.smul_mem _ x h

theorem bounded_raw (K : Type) [Field K] (e i j z₀ s t : ℕ) :
    Bounded e z₀ s t (atom K e i j z₀ 0 s t) :=
  atom_local K le_rfl (Nat.lt_succ_self _) (Nat.lt_succ_self _)

theorem bounded_one (K : Type) [Field K] (e : ℕ) :
    Bounded e 0 0 0 (1 : Space K) := by
  simpa [atom,seed] using bounded_raw K e 0 0 0 0 0
theorem bounded_X (K : Type) [Field K] (e : ℕ) :
    Bounded e 0 0 0 (X : Space K) := by
  simpa [atom,seed] using bounded_raw K e 1 0 0 0 0
theorem bounded_y (K : Type) [Field K] (e : ℕ) :
    Bounded e 0 0 0 (y K e) := by
  simpa [atom,seed] using bounded_raw K e 0 1 0 0 0
theorem bounded_z (K : Type) [Field K] (e : ℕ) :
    Bounded e 1 0 0 (z K e) := by
  simpa [atom,seed] using bounded_raw K e 0 0 1 0 0

theorem bounded_seed (K : Type) [Field K] (e s t : ℕ) :
    Bounded e 0 s t (seed K s t) := by
  simpa [atom] using bounded_raw K e 0 0 0 s t

theorem Bounded.pow (h : Bounded e m a b F) (r : ℕ) :
    Bounded e (r*m) (r*a) (r*b) (F^r) := by
  induction r with
  | zero => simpa only [pow_zero,zero_mul] using bounded_one K e
  | succ r ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact ih.mul h

theorem bounded_scalar (x : K) (e : ℕ) : Bounded e 0 0 0 (algebraMap K (Space K) x) := by
  simpa only [Algebra.smul_def,mul_one] using (bounded_one K e).smul x


def series (U V : Polynomial K) (s t : K) : Space K →+* Polynomial K :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom C ![U,V,C s,C t]) X

@[simp] theorem series_X (U V : Polynomial K) (s t : K) :
    series U V s t X = X := by simp [series]

@[simp] theorem series_var (U V : Polynomial K) (s t : K) (i : Fin 4) :
    series U V s t (C (var K i)) = (![U,V,C s,C t] : Fin 4 → Polynomial K) i := by
  simp [series,var]

@[simp] theorem series_y (U V : Polynomial K) (s t : K) :
    series U V s t (y K e) = X^e*U := by
  simp [y]; exact mul_comm ..

@[simp] theorem series_z (U V : Polynomial K) (s t : K) :
    series U V s t (z K e) = X^(e-1)*(U+X*V) := by
  simp [z]; exact mul_comm ..

@[simp] theorem series_seed (U V : Polynomial K) (s t : K) :
    series U V s t (seed K a b) = C s^a*C t^b := by
  simp [seed]

theorem hit {D : Type} [AddCommGroup D] [Module K D] (F : Space K)
    (e s M m A B a b : ℕ) (he : 0 < e) (g : D →ₗ[K] Space K)
    (hg : ∀ z, g z ∈ localSpace K e (1+m) (a+A) (b+B)) (z : D)
    (hz : toTarget F e s M m A B a b he g hg z = 0)
    (U V : Polynomial K) (x y : K) (hF : series U V x y F = 0) :
    X^M ∣ series U V x y (g z) := by
  obtain ⟨H,h⟩ := divisible_of_target F e s M m A B a b he g hg z hz
  have ht := map_dvd (series U V x y) h
  simpa only [map_pow,series_X,map_sub,map_mul,hF,zero_mul,sub_zero] using ht

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial
variable {e M m A B a b s c d n H : ℕ} {K : Type} [Field K]

abbrev Exp := Fin 5 →₀ ℕ
abbrev Global (K : Type) [Field K] := MvPolynomial (Fin 5) K

structure Center (K : Type) [Field K] where
  x : Space K
  N : Space K
  D : Space K
  W : Space K

structure Center.Fits (p : Center K) (e a b : ℕ) : Prop where
  x : Bounded e 0 0 0 p.x
  N : Bounded e 0 a b p.N
  D : Bounded e 0 a b p.D
  W : Bounded e 0 (2*a) (2*b) p.W

def Center.first (p : Center K) (e : ℕ) := p.N + p.D * y K e
def Center.second (p : Center K) (e : ℕ) := p.W + (e : K) • (p.D^2*z K e)
def Center.column (p : Center K) (e H : ℕ) (i : Exp) : Space K :=
  p.x^i 0 * p.first e ^ i 1 * p.second e ^ i 2 * p.D ^ (H-(i 1+2*i 2)) * seed K (i 3) (i 4)

theorem Center.Fits.first {p : Center K} (h : p.Fits e a b) :
    Bounded e 0 a b (p.first e) := by
  exact h.N.add (by simpa using h.D.mul (bounded_y K e))

theorem Center.Fits.second {p : Center K} (h : p.Fits e a b) :
    Bounded e 1 (2*a) (2*b) (p.second e) := by
  apply (h.W.mono (Nat.zero_le 1) le_rfl le_rfl).add
  simpa using (((h.D.pow 2).mul (bounded_z K e)).smul (e:K))

theorem Center.Fits.column {p : Center K} (h : p.Fits e a b) {i : Exp}
    (hi : i 1+2*i 2≤H) :
    Bounded e (i 2) (H*a+i 3) (H*b+i 4) (p.column e H i) := by
  have hn := ((((h.x.pow (i 0)).mul (h.first.pow (i 1))).mul (h.second.pow (i 2))).mul
    (h.D.pow (H-(i 1+2*i 2)))).mul (bounded_seed K e (i 3) (i 4))
  have eq (k : ℕ) : i 1*k + i 2*(2*k) + (H-(i 1+2*i 2))*k = H*k := by
    have hv := congrArg (· * k) (Nat.add_sub_of_le hi)
    calc
      _ = (i 1+2*i 2+(H-(i 1+2*i 2)))*k := by ring
      _ = _ := hv
  simpa only [mul_zero,zero_add,mul_one,add_zero,eq,Center.column] using hn

def Center.pull (p : Center K) (e H : ℕ) : Global K →ₗ[K] Space K :=
  (Finsupp.linearCombination K (p.column e H)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem Center.pull_apply (p : Center K) (e H : ℕ) (F : Global K) :
    p.pull e H F = ∑ i ∈ F.support, F.coeff i • p.column e H i := rfl

def Within (H m A B : ℕ) (F : Global K) :=
  ∀ i ∈ F.support, i 1+2*i 2≤H ∧ i 2≤m ∧ i 3≤A ∧ i 4≤B

theorem Center.Fits.pull {p : Center K} (h : p.Fits e a b) {F : Global K}
    (hF : Within H m A B F) : Bounded e m (H*a+A) (H*b+B) (p.pull e H F) := by
  rw [Center.pull_apply]
  apply Submodule.sum_mem
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hF i hi
  exact ((h.column h₁).mono h₂ (Nat.add_le_add_left h₃ _) (Nat.add_le_add_left h₄ _)).smul _

theorem series_smul (U V : Polynomial K) (s t c : K) (G : Space K) :
    series U V s t (c • G) = C c * series U V s t G := by
  rw [Algebra.smul_def,map_mul]
  have h : algebraMap K (Space K) c = C (MvPolynomial.C c) := rfl
  rw [h]
  simp [series]

structure Center.At (p : Center K) (e : ℕ) (U V : Polynomial K) (s t : K)
    (x Y Z : Polynomial K) : Prop where
  time : series U V s t p.x = x
  first : series U V s t (p.first e) = series U V s t p.D * Y
  second : series U V s t (p.second e) = series U V s t p.D ^ 2 * Z
theorem Center.At.eval {p : Center K} {U V : Polynomial K} {s t : K} {x Y Z : Polynomial K}
    (h : p.At e U V s t x Y Z) {F : Global K}
    (hF : Within H m A B F) :
    series U V s t (p.pull e H F) =
      series U V s t p.D ^ H * MvPolynomial.eval₂ C ![x,Y,Z,C s,C t] F := by
  rw [Center.pull_apply,map_sum,MvPolynomial.eval₂_eq',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := (hF i hi).1
  have hm : (∏ j, (![x,Y,Z,C s,C t] : Fin 5 → Polynomial K) j ^ i j) =
      x^(i 0)*(Y^(i 1)*(Z^(i 2)*(C s^(i 3)*(C t^(i 4)*1)))) := by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl
  rw [series_smul,Center.column,hm]
  simp only [map_mul,map_pow,h.time,h.first,h.second,series_seed,mul_pow,←pow_mul]
  have hd : series U V s t p.D ^ H = series U V s t p.D ^ (i 1) *
      series U V s t p.D ^ (2*i 2) * series U V s t p.D ^ (H-(i 1+2*i 2)) := by
    rw [←pow_add,←pow_add,Nat.add_sub_of_le hle]
  conv_rhs => rw [hd]
  ring

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial
variable {e M m A B a b s c d n H : ℕ} {K : Type} [Field K] {R : Type} [CommRing R]

def emit (φ : Polynomial K →+* R) (U V : R) (s t : K) : Space K →+* R :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (φ.comp C) ![U,V,φ (C s),φ (C t)]) (φ X)

@[simp] theorem emit_X (φ : Polynomial K →+* R) (U V : R) (s t : K) :
    emit φ U V s t X = φ X := by simp [emit]
@[simp] theorem emit_var (φ : Polynomial K →+* R) (U V : R) (s t : K) (i : Fin 4) :
    emit φ U V s t (C (var K i)) = (![U,V,φ (C s),φ (C t)] : Fin 4 → R) i := by
  simp [emit,var]
@[simp] theorem emit_y (φ : Polynomial K →+* R) (U V : R) (s t : K) :
    emit φ U V s t (y K e) = φ X^e*U := by simp [y]; exact mul_comm ..
@[simp] theorem emit_z (φ : Polynomial K →+* R) (U V : R) (s t : K) :
    emit φ U V s t (z K e) = φ X^(e-1)*(U+φ X*V) := by simp [z]; rw [mul_comm V]
@[simp] theorem emit_seed (φ : Polynomial K →+* R) (U V : R) (s t : K) :
    emit φ U V s t (seed K a b) = φ (C s)^a*φ (C t)^b := by simp [seed]

theorem emit_smul (φ : Polynomial K →+* R) (U V : R) (s t c : K) (G : Space K) :
    emit φ U V s t (c • G) = φ (C c) * emit φ U V s t G := by
  rw [Algebra.smul_def,map_mul]
  have h : algebraMap K (Space K) c = C (MvPolynomial.C c) := rfl
  rw [h]
  simp [emit]

structure Center.Realized (p : Center K) (e : ℕ) (φ : Polynomial K →+* R) (U V : R) (s t : K)
    (x Y Z : Polynomial K) : Prop where
  time : emit φ U V s t p.x = φ x
  first : emit φ U V s t (p.first e) = emit φ U V s t p.D * φ Y
  second : emit φ U V s t (p.second e) = emit φ U V s t p.D ^ 2 * φ Z
theorem Center.Realized.eval {p : Center K} {φ : Polynomial K →+* R} {U V : R} {s t : K} {x Y Z : Polynomial K}
    (h : p.Realized e φ U V s t x Y Z) {F : Global K}
    (hF : Within H m A B F) :
    emit φ U V s t (p.pull e H F) =
      emit φ U V s t p.D ^ H * φ (MvPolynomial.eval₂ C ![x,Y,Z,C s,C t] F) := by
  rw [Center.pull_apply,map_sum,MvPolynomial.eval₂_eq',map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := (hF i hi).1
  have hm : (∏ j, (![x,Y,Z,C s,C t] : Fin 5 → Polynomial K) j ^ i j) =
      x^(i 0)*(Y^(i 1)*(Z^(i 2)*(C s^(i 3)*(C t^(i 4)*1)))) := by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl
  rw [emit_smul,Center.column,hm]
  simp only [map_mul,map_pow,map_one,h.time,h.first,h.second,emit_seed,mul_pow,←pow_mul]
  have hd : emit φ U V s t p.D ^ H = emit φ U V s t p.D ^ (i 1) *
      emit φ U V s t p.D ^ (2*i 2) * emit φ U V s t p.D ^ (H-(i 1+2*i 2)) := by
    rw [←pow_add,←pow_add,Nat.add_sub_of_le hle]
  conv_rhs => rw [hd]
  ring


theorem first_identity (D Y N t W u : R) (e : ℕ)
    (hu : D*u=1) (hy : D*Y-N=t^e*W) :
    N+D*(t^e*(W*u)) = D*Y := by
  calc
    _ = N+t^e*W*(D*u) := by ring
    _ = _ := by rw [hu,mul_one,←hy]; ring

theorem second_identity (D Z N t W G u c v : R) (he : 0<e)
    (hu : D*u=1) (hv : c*v=1)
    (hy : D^2*Z-N=c*D*t^(e-1)*W + t^e*G) :
    N+c*(D^2*(t^(e-1)*(W*u+t*(G*v*u^2)))) = D^2*Z := by
  calc
    _ = N+c*D*t^(e-1)*W*(D*u) + (t^(e-1)*t)*G*(c*v)*(D*u)^2 := by ring
    _ = _ := by
      rw [hu,hv,one_pow,mul_one,mul_one,mul_one,←pow_succ,Nat.sub_add_cancel he]
      linear_combination -hy

theorem derive_identity {D Y N W : Polynomial K} (hy : D*Y-N=X^e*W) :
    D^2*Y.derivative-(N.derivative*D-N*D.derivative) =
      (e : Polynomial K)*D*X^(e-1)*W + X^e*(D*W.derivative-D.derivative*W) := by
  have hy' := congrArg Polynomial.derivative hy
  rw [map_sub,derivative_mul,derivative_mul,derivative_X_pow,map_natCast] at hy'
  linear_combination D*hy' - D.derivative*hy

theorem realize {p : Center K} (φ : Polynomial K →+* R) {s t : K}
    {x Y N D : Polynomial K} (he : 0 < e) (hc : (e:K) ≠ 0)
    (hx : ∀ U V, emit φ U V s t p.x = φ x)
    (hN : ∀ U V, emit φ U V s t p.N = φ N)
    (hD : ∀ U V, emit φ U V s t p.D = φ D)
    (hW : ∀ U V, emit φ U V s t p.W = φ (N.derivative*D-N*D.derivative))
    {u : R} (hu : φ D*u=1) (hy : X^e ∣ D*Y-N) :
    ∃ U V, p.Realized e φ U V s t x Y Y.derivative := by
  obtain ⟨W,hw⟩ := hy
  let G := D*W.derivative-D.derivative*W
  let v := φ (C (e:K)⁻¹)
  have hv : (e:R)*v=1 := by
    simpa only [v,map_mul,map_one,map_natCast] using
      congrArg φ (congrArg (C : K →+* Polynomial K) (mul_inv_cancel₀ hc))
  refine ⟨φ W*u,φ G*v*u^2,hx _ _,?_,?_⟩
  · rw [Center.first,map_add,map_mul,hN,hD,emit_y]
    exact first_identity _ _ _ _ _ _ _ hu (by simpa only [map_sub,map_mul,map_pow] using congrArg φ hw)
  rw [Center.second,map_add,hW,emit_smul,map_natCast,map_natCast,map_mul,map_pow,hD,emit_z]
  apply second_identity _ _ _ _ _ _ _ _ _ he hu hv
  simpa only [G,map_sub,map_mul,map_pow,map_natCast,map_add] using congrArg φ (derive_identity hw)

abbrev residue (K : Type) [Field K] (M : ℕ) : Ideal (Polynomial K) :=
  Ideal.span {X^M}
abbrev reduce (K : Type) [Field K] (M : ℕ) := Ideal.Quotient.mk (residue K M)

theorem reduce_zero {f : Polynomial K} : reduce K M f = 0 ↔ X^M ∣ f := by
  rw [reduce,Ideal.Quotient.eq_zero_iff_mem,residue,Ideal.mem_span_singleton]

theorem inverse {D : Polynomial K} (hd : ¬X ∣ D) (M : ℕ) :
    ∃ u, reduce K M D * u = 1 := by
  obtain ⟨u,v,h⟩ := prime_X.irreducible.coprime_pow_of_not_dvd M hd
  have h0 : reduce K M (X^M) = 0 := reduce_zero.mpr dvd_rfl
  refine ⟨reduce K M u,?_⟩
  have eq := congrArg (reduce K M) h
  rw [map_add,map_mul,map_mul,h0,mul_zero,add_zero,map_one] at eq
  exact (mul_comm ..).trans eq

theorem local_divisor {p : Center K} {x Y N D : Polynomial K} {t u : K}
    (he : 0<e) (hc : (e:K) ≠ 0) (hd : ¬X ∣ D) (hy : X^e ∣ D*Y-N)
    (hx : ∀ U V, emit (reduce K M) U V t u p.x = reduce K M x)
    (hN : ∀ U V, emit (reduce K M) U V t u p.N = reduce K M N)
    (hD : ∀ U V, emit (reduce K M) U V t u p.D = reduce K M D)
    (hW : ∀ U V, emit (reduce K M) U V t u p.W = reduce K M (N.derivative*D-N*D.derivative))
    {F G : Global K} {m' A' B' H' : ℕ} (hF : Within H m A B F) (hG : Within H' m' A' B' G)
    (hon : MvPolynomial.eval₂ C ![x,Y,Y.derivative,C t,C u] F = 0)
    (hrel : ∃ W, X^M ∣ p.pull e H' G - p.pull e H F*W) :
    X^M ∣ MvPolynomial.eval₂ C ![x,Y,Y.derivative,C t,C u] G := by
  obtain ⟨v,hv⟩ := inverse hd M
  obtain ⟨U,V,h⟩ := realize (reduce K M) he hc hx hN hD hW hv hy
  obtain ⟨W,R₀,hR⟩ := hrel
  have h0 : reduce K M (X^M)=0 := reduce_zero.mpr dvd_rfl
  have hh := congrArg (emit (reduce K M) U V t u) hR
  rw [map_sub,map_mul,map_mul,map_pow,emit_X,←map_pow,h0,zero_mul,h.eval hF,h.eval hG,
      hon,map_zero,mul_zero,zero_mul,sub_zero] at hh
  apply reduce_zero.mp
  have hi := congrArg (· * v^H') hh
  rw [zero_mul,mul_right_comm,←mul_pow,hD,hv,one_pow,one_mul] at hi
  exact hi

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial

theorem evade {K D ι : Type} [Field K] [Fintype ι] [AddCommGroup D] [Module K D]
    [Module.Finite K D] {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]
    [∀ i, Module.Finite K (Z i)] (f : ∀ i, D →ₗ[K] Z i) (bad : Submodule K D)
    (h : Module.finrank K bad + ∑ i, Module.finrank K (Z i) < Module.finrank K D) :
    ∃ x : D, x ∉ bad ∧ ∀ i, f i x = 0 := by
  by_contra hn
  let g := LinearMap.pi f
  have hl : LinearMap.ker g ≤ bad := by
    intro x hx
    by_contra hb
    exact hn ⟨x,hb,fun i => congrFun (LinearMap.mem_ker.mp hx) i⟩
  have h₁ := Submodule.finrank_mono hl
  have h₂ := g.range.finrank_le
  have h₃ := g.finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at h₂
  omega

end Koala29.Contact
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial Module
open scoped Classical Pointwise
variable {k U m A B : ℕ} {K : Type} [Field K]

def capacity (k U m : ℕ) := ∑ i ∈ range (U/k+1), ((min m i+1)*(U+1-k*i))

def region (k U m A B : ℕ) := {p : Exp | p 0 + k * (p 1+p 2) ≤ U ∧
    p 2 ≤ m ∧ p 3 < A ∧ p 4 < B}

abbrev Grid (k U m A B : ℕ) :=
  Σ i : Fin (U/k+1), Fin (min m i.val + 1) × Fin (U+1-k*i.val) × Fin A × Fin B

private theorem grid_heq {i j m U k A B z x s t : ℕ} (h : i=j)
    {hzi : z < min m i + 1} {hzj : z < min m j + 1}
    {hxi : x < U+1-k*i} {hxj : x < U+1-k*j}
    {hs : s<A} {ht : t<B} :
    ((⟨z,hzi⟩,⟨x,hxi⟩,⟨s,hs⟩,⟨t,ht⟩) :
      Fin (min m i + 1) × Fin (U+1-k*i) × Fin A × Fin B) ≍
    ((⟨z,hzj⟩,⟨x,hxj⟩,⟨s,hs⟩,⟨t,ht⟩) :
      Fin (min m j + 1) × Fin (U+1-k*j) × Fin A × Fin B) := by
  subst j
  rfl

def regionEquiv (hk : 0 < k) (U m A B : ℕ) :
    region k U m A B ≃ Grid k U m A B where
  toFun p := by
    obtain ⟨h₀,h₂,h₃,h₄⟩ := p.property
    have hu : p.val 1+p.val 2 ≤ U/k := by
      rw [Nat.le_div_iff_mul_le hk,mul_comm]
      omega
    exact ⟨⟨p.val 1+p.val 2,by omega⟩,
      ⟨p.val 2,by dsimp;omega⟩,⟨p.val 0,by dsimp;omega⟩,⟨_,h₃⟩,⟨_,h₄⟩⟩
  invFun p := by
    let i := p.1.val
    let z := p.2.1.val
    let x := p.2.2.1.val
    let s := p.2.2.2.1.val
    let t := p.2.2.2.2.val
    refine ⟨Finsupp.equivFunOnFinite.symm ![x,i-z,z,s,t],?_⟩
    change x+k*((i-z)+z)≤U ∧ z≤m ∧ s<A ∧ t<B
    have hz : z < min m i+1 := p.2.1.isLt
    have hx : x < U+1-k*i := p.2.2.1.isLt
    rw [Nat.sub_add_cancel (by omega : z ≤ i)]
    exact ⟨by omega,by omega,p.2.2.2.1.isLt,p.2.2.2.2.isLt⟩
  left_inv p := by
    apply Subtype.ext
    ext i
    fin_cases i <;> first | rfl | exact Nat.add_sub_cancel _ _
  right_inv p := by
    rcases p with ⟨⟨i,hi⟩,⟨z,hz⟩,⟨x,hx⟩,⟨s,hs⟩,⟨t,ht⟩⟩
    dsimp only at hz hx
    have hi' : i-z+z=i := Nat.sub_add_cancel (by omega)
    simp [Finsupp.equivFunOnFinite,hi']
    exact grid_heq (m:=m) (k:=k) (U:=U) (A:=A) (B:=B) (z:=z) (x:=x) (s:=s) (t:=t) hi'

def room (K : Type) [Field K] (k U m A B : ℕ) : Submodule K (Global K) :=
  restrictSupport K (region k U m A B)

theorem room_rank (K : Type) [Field K] (hk : 0<k) (U m A B : ℕ) :
    finrank K (room K k U m A B) = capacity k U m * A * B := by
  let := Fintype.ofEquiv _ (regionEquiv hk U m A B).symm
  rw [room,finrank_eq_card_basis (basisRestrictSupport K _),Fintype.card_congr (regionEquiv hk U m A B)]
  simp only [Grid,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,capacity,Finset.sum_mul,mul_assoc]
  exact Fin.sum_univ_eq_sum_range (fun i => (min m i+1)*((U+1-k*i)*(A*B))) _

theorem room_finite (K : Type) [Field K] (hk : 0<k) (U m A B : ℕ) :
    Module.Finite K (room K k U m A B) := by
  let := Fintype.ofEquiv _ (regionEquiv hk U m A B).symm
  exact Module.Finite.of_basis (basisRestrictSupport K _)

theorem room_mem {f : Global K} (hf : f ∈ room K k U m A B)
    {i : Exp} (hi : i ∈ f.support) :
    i 0+k*(i 1+i 2)≤U ∧ i 2≤m ∧ i 3<A ∧ i 4<B :=
  (mem_restrictSupport_iff K).mp hf hi

theorem room_within {f : Global K} (hk : 0<k) (hf : f ∈ room K k U m A B) :
    Within (U/k+m) m (A-1) (B-1) f := by
  intro i hi
  obtain ⟨hw,hz,hs,ht⟩ := room_mem hf hi
  have hu : i 1+i 2 ≤ U/k := by
    rw [Nat.le_div_iff_mul_le hk,mul_comm]
    omega
  exact ⟨by omega,hz,by omega,by omega⟩

def load (k : ℕ) (i : Exp) := i 0 + k * i 1 + (k-1) * i 2
def altitude (k : ℕ) (f : Global K) := f.support.sup (load k)

theorem load_add (k : ℕ) (i j : Exp) : load k (i+j)=load k i+load k j := by
  simp only [load,Finsupp.add_apply]
  ring

theorem room_weight {f : Global K} (hf : f ∈ room K k U m A B) : altitude k f≤U := by
  refine Finset.sup_le ?_
  intro i hi
  have hx := (room_mem hf hi).1
  rw [mul_add] at hx
  have h := Nat.mul_le_mul_right (i 2) (show k-1≤k by omega)
  unfold load
  omega

-- Local copy from Sky008 for the independent test harness.
lemma sup_weight_mul_field {F σ : Type*} [Field F] (φ : (σ →₀ ℕ) → ℕ)
    (hφ : ∀ a b, φ (a + b) = φ a + φ b) {f g : MvPolynomial σ F} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).support.sup φ = f.support.sup φ + g.support.sup φ := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
    rw [hφ]
    exact Nat.add_le_add (Finset.le_sup (f := φ) ha) (Finset.le_sup (f := φ) hb)
  · let Mf := f.support.sup φ
    let Mg := g.support.sup φ
    let fTop : MvPolynomial σ F := ∑ a ∈ f.support.filter (fun a => φ a = Mf), MvPolynomial.monomial a (f.coeff a)
    let gTop : MvPolynomial σ F := ∑ b ∈ g.support.filter (fun b => φ b = Mg), MvPolynomial.monomial b (g.coeff b)
    have hfTop_c : ∀ a, fTop.coeff a = if φ a = Mf then f.coeff a else 0 := fun a => by
      dsimp only [fTop]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      by_cases h1 : φ a = Mf
      · rw [ite_eq_left h1]
        by_cases ha : a ∈ f.support
        · rw [ite_eq_left ⟨ha, h1⟩]
        · rw [ite_eq_right (fun h => ha h.1), MvPolynomial.notMem_support_iff.mp ha]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    have hgTop_c : ∀ b, gTop.coeff b = if φ b = Mg then g.coeff b else 0 := fun b => by
      dsimp only [gTop]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      by_cases h1 : φ b = Mg
      · rw [ite_eq_left h1]
        by_cases hb : b ∈ g.support
        · rw [ite_eq_left ⟨hb, h1⟩]
        · rw [ite_eq_right (fun h => hb h.1), MvPolynomial.notMem_support_iff.mp hb]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    have hfTop_ne : fTop ≠ 0 := by
      obtain ⟨a0, ha0, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hf) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff a0) h0
      rw [hfTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (by dsimp only [Mf]; rw [← Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hf)]; exact hmax.symm)] at hc
      exact MvPolynomial.mem_support_iff.mp ha0 hc
    have hgTop_ne : gTop ≠ 0 := by
      obtain ⟨b0, hb0, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hg) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff b0) h0
      rw [hgTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (by dsimp only [Mg]; rw [← Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hg)]; exact hmax.symm)] at hc
      exact MvPolynomial.mem_support_iff.mp hb0 hc
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hfTop_ne hgTop_ne)
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul fTop gTop hm)
    have hfa1 : φ a1 = Mf := by
      by_contra hne; have := MvPolynomial.mem_support_iff.mp ha1; rw [hfTop_c, ite_eq_right hne] at this; exact this rfl
    have hgb1 : φ b1 = Mg := by
      by_contra hne; have := MvPolynomial.mem_support_iff.mp hb1; rw [hgTop_c, ite_eq_right hne] at this; exact this rfl
    have hcoeff_eq : (f * g).coeff (a1 + b1) = (fTop * gTop).coeff (a1 + b1) := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [hfTop_c, hgTop_c]
      by_cases ha : xy.1 ∈ f.support
      · by_cases hb : xy.2 ∈ g.support
        · have hleA : φ xy.1 ≤ Mf := Finset.le_sup (f := φ) ha
          have hleB : φ xy.2 ≤ Mg := Finset.le_sup (f := φ) hb
          have hsum : φ xy.1 + φ xy.2 = Mf + Mg := by
            rw [← hφ, Finset.mem_antidiagonal.mp hxy, hφ, hfa1, hgb1]
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · rw [MvPolynomial.notMem_support_iff.mp hb]; split_ifs <;> simp
      · rw [MvPolynomial.notMem_support_iff.mp ha]; split_ifs <;> simp
    have hm_fg : a1 + b1 ∈ (f * g).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_eq]; exact MvPolynomial.mem_support_iff.mp hm
    calc Mf + Mg = φ (a1 + b1) := by rw [hφ, hfa1, hgb1]
      _ ≤ (f * g).support.sup φ := Finset.le_sup (f := φ) hm_fg

theorem factor_shape {F g : Global K} (hk : 0<k) (hF : F ≠ 0)
    (hz : degreeOf 2 F=1) (hprod : F*g ∈ room K k U m A B)
    :
    g ∈ room K k (U-altitude k F+m) (m-1) (A-degreeOf 3 F) (B-degreeOf 4 F) := by
  by_cases hg : g=0
  · rw [hg]; exact Submodule.zero_mem _
  have hdeg := room_weight hprod
  unfold altitude at hdeg
  rw [sup_weight_mul_field (load k) (load_add k) hF hg] at hdeg
  change altitude k F + altitude k g ≤ U at hdeg
  have hz' : degreeOf 2 (F*g)≤m := degreeOf_le_iff.mpr fun i hi => (room_mem hprod hi).2.1
  obtain ⟨w,hw⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hF hg)
  obtain ⟨_,_,hs,ht⟩ := room_mem hprod hw
  have h₃ : degreeOf 3 (F*g)≤A-1 := degreeOf_le_iff.mpr fun i hi =>
    Nat.le_sub_one_of_lt (room_mem hprod hi).2.2.1
  have h₄ : degreeOf 4 (F*g)≤B-1 := degreeOf_le_iff.mpr fun i hi =>
    Nat.le_sub_one_of_lt (room_mem hprod hi).2.2.2
  simp only [degreeOf_mul_eq hF hg,hz] at hz' h₃ h₄
  apply (mem_restrictSupport_iff K).mpr
  intro i hi
  have h₀ := (show load k i≤altitude k g from Finset.le_sup (f:=load k) hi)
  have hi₂ := monomial_le_degreeOf 2 hi
  have hi₃ := monomial_le_degreeOf 3 hi
  have hi₄ := monomial_le_degreeOf 4 hi
  have ha : k*(i 2)=(k-1)*(i 2)+i 2 := by
    conv_lhs => rw [show k=k-1+1 by omega]
    rw [add_mul,one_mul]
  change i 0+k*(i 1+i 2)≤_ ∧ i 2≤_ ∧ i 3<_ ∧ i 4<_
  rw [mul_add,ha]
  unfold load at h₀
  omega

def excluded (F : Global K) (k U m A B : ℕ) : Submodule K (room K k U m A B) :=
  ((Ideal.span {F}).restrictScalars K).comap (room K k U m A B).subtype

theorem excluded_iff {F : Global K} {f : room K k U m A B} :
    f ∈ excluded F k U m A B ↔ F ∣ f.val :=
  Ideal.mem_span_singleton

theorem excluded_rank (hk : 0 < k) (U m A B : ℕ) {F : Global K} (hz : degreeOf 2 F = 1) :
    finrank K (excluded F k U m A B) ≤
    capacity k (U-altitude k F+m) (m-1) * (A-degreeOf 3 F) * (B-degreeOf 4 F) := by
  let R := room K k (U-altitude k F+m) (m-1) (A-degreeOf 3 F) (B-degreeOf 4 F)
  let L : Global K →ₗ[K] Global K := LinearMap.mulLeft K F
  letI : Module.Finite K R := room_finite K hk _ _ _ _
  let T := (room K k U m A B).subtype.comp (excluded F k U m A B).subtype
  have hF : F ≠ 0 := ne_zero_of_degreeOf_ne_zero (i:=2) (by omega)
  have hmem : ∀ x, T x ∈ R.map L := by
    intro x
    obtain ⟨g,hg⟩ := excluded_iff.mp x.property
    have hfg : F*g ∈ room K k U m A B := hg ▸ x.val.property
    exact ⟨g,factor_shape hk hF hz hfg,hg.symm⟩
  have hinj : Function.Injective (T.codRestrict (R.map L) hmem) := by
    intro x y he
    have hv : T x = T y := congrArg (fun z : R.map L => z.val) he
    exact Subtype.ext (Subtype.ext hv)
  refine (LinearMap.finrank_le_finrank_of_injective hinj).trans ((Submodule.finrank_map_le L R).trans ?_)
  exact (room_rank K hk _ _ _ _).le

theorem global_interpolate (hk : 0 < k) {F : Global K} (hz : degreeOf 2 F = 1)
    {ι : Type} [Fintype ι] {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]
    [∀ i, Module.Finite K (Z i)] (f : ∀ i, room K k U m A B →ₗ[K] Z i)
    (h : capacity k (U-altitude k F+m) (m-1) * (A-degreeOf 3 F) * (B-degreeOf 4 F) +
      ∑ i, finrank K (Z i) < capacity k U m * A * B) :
    ∃ x : room K k U m A B, ¬F ∣ x.val ∧ ∀ i, f i x = 0 := by
  letI := room_finite K hk U m A B
  have hbound := excluded_rank hk U m A B hz
  rw [←room_rank K hk U m A B] at h
  obtain ⟨x,hb,hx⟩ := evade f (excluded F k U m A B)
    (lt_of_le_of_lt (Nat.add_le_add_right hbound _) h)
  exact ⟨x,mt excluded_iff.mpr hb,hx⟩

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Finset Polynomial
open scoped Classical Polynomial
variable {H k U m A B a b : ℕ} {K : Type} [Field K] {F : Global K}

structure Node (F : Global K) (H k U m A B a b : ℕ) where
  e : ℕ
  M : ℕ
  c : ℕ
  d : ℕ
  s : ℕ
  p : Center K
  he : 0 < e
  valid : p.Fits e c d
  horder : orderAt (p.pull e H F) s
  size₁ : H*c+a ≤ (U/k+m)*c+A
  size₂ : H*d+b ≤ (U/k+m)*d+B

namespace Node

variable (n : Node F H k U m A B a b)

def D₁ := H*n.c+a
def D₂ := H*n.d+b
def L₁ := (U/k+m)*n.c+A
def L₂ := (U/k+m)*n.d+B

abbrev Result := Target (n.p.pull n.e H F) n.e n.s n.M (m-1)
    (n.L₁-n.D₁) (n.L₂-n.D₂) n.D₁ n.D₂

def price := Module.finrank K n.Result

theorem price_eq (hF : Within H 1 a b F) (hm : 0 < m) :
    n.price + rank n.e (n.M-n.s) (m-1) * ((n.L₁-n.D₁)*(n.L₂-n.D₂))
      = rank n.e n.M m * (n.L₁*n.L₂) := by
  have h := target_rank n.he n.horder (n.valid.pull hF) n.M (m-1) (n.L₁-n.D₁) (n.L₂-n.D₂)
  have h₀ : 1+(m-1)=m := by omega
  have h₁ : H*n.c+a+(n.L₁-n.D₁)=n.L₁ := Nat.add_sub_of_le n.size₁
  have h₂ : H*n.d+b+(n.L₂-n.D₂)=n.L₂ := Nat.add_sub_of_le n.size₂
  conv_rhs at h => rw [h₀,h₁,h₂]
  exact h

def centerMap : room K k U m A B →ₗ[K] Space K :=
  (n.p.pull n.e (U/k+m)).comp (room K k U m A B).subtype

theorem centerBound (hk : 0<k) (hm : 0<m) (hA : 0<A) (hB : 0<B) (z : room K k U m A B) :
    n.centerMap z ∈ localSpace K n.e (1+(m-1)) (n.D₁+(n.L₁-n.D₁)) (n.D₂+(n.L₂-n.D₂)) := by
  have h := n.valid.pull (room_within hk z.property)
  unfold Bounded at h
  rw [add_assoc,Nat.sub_add_cancel hA,add_assoc ((U/k+m)*n.d),Nat.sub_add_cancel hB] at h
  rw [show 1+(m-1)=m by omega,Nat.add_sub_of_le (show n.D₁≤n.L₁ from n.size₁),
    Nat.add_sub_of_le (show n.D₂≤n.L₂ from n.size₂)]
  exact h

def test (hk : 0<k) (hm : 0<m) (hA : 0<A) (hB : 0<B) :
    room K k U m A B →ₗ[K] n.Result :=
  toTarget _ _ _ _ _ _ _ _ _ n.he n.centerMap (n.centerBound hk hm hA hB)

def success (G : Global K) :=
  ∃ W, X^n.M ∣ n.p.pull n.e (U/k+m) G - n.p.pull n.e H F*W

theorem success_of_test (hk : 0<k) (hm : 0<m) (hA : 0<A) (hB : 0<B)
    {z : room K k U m A B} (hz : n.test hk hm hA hB z = 0) : n.success z.val :=
  divisible_of_target _ _ _ _ _ _ _ _ _ n.he n.centerMap (n.centerBound hk hm hA hB) z hz

end Node

set_option maxHeartbeats 2400000 in
theorem interpolate {ι : Type} [Fintype ι] (n : ι → Node F H k U m A B a b)
    (hk : 0<k) (hm : 0<m) (hA : 0<A) (hB : 0<B) (hz : MvPolynomial.degreeOf 2 F = 1)
    (h : capacity k (U-altitude k F+m) (m-1) * (A-MvPolynomial.degreeOf 3 F) * (B-MvPolynomial.degreeOf 4 F) +
      ∑ i, (n i).price < capacity k U m * A * B) :
    ∃ G : Global K, G ∈ room K k U m A B ∧ ¬F ∣ G ∧ ∀ i, (n i).success G := by
  let Z := fun i => (n i).Result
  let add : ∀ i, AddCommGroup (Z i) := fun i => inferInstanceAs (AddCommGroup (n i).Result)
  let mod : ∀ i, Module K (Z i) := fun i => inferInstanceAs (Module K (n i).Result)
  let fin : ∀ i, Module.Finite K (Z i) := fun i => inferInstanceAs (Module.Finite K (n i).Result)
  let f : ∀ i, room K k U m A B →ₗ[K] Z i := fun i => (n i).test hk hm hA hB
  have hsum : (∑ i, Module.finrank K (Z i)) = ∑ i, (n i).price := by
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [←hsum] at h
  obtain ⟨x,hn,hx⟩ := @global_interpolate k U m A B K _ hk F hz ι _ Z add mod fin f h
  exact ⟨x.val,x.property,hn,fun i => (n i).success_of_test hk hm hA hB (hx i)⟩
end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Finset Polynomial
open scoped Classical Polynomial
variable {H k U m A B a b : ℕ} {K : Type} [Field K] {F : Global K}

def sample (g : Polynomial K) (s t : K) : Global K →+* Polynomial K :=
  MvPolynomial.eval₂Hom C ![X,g,g.derivative,C s,C t]

theorem taylor_sample (r : K) (g : Polynomial K) (s t : K) (F : Global K) :
    taylor r (sample g s t F) = MvPolynomial.eval₂ C
      ![X+C r,taylor r g,(taylor r g).derivative,C s,C t] F := by
  change ((taylorAlgHom r).toRingHom.comp (sample g s t)) F =
    (MvPolynomial.eval₂Hom C ![X+C r,taylor r g,(taylor r g).derivative,C s,C t]) F
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro v
    simpa [sample] using (taylor_C r v)
  intro i
  fin_cases i <;> simp [sample,taylor_derivative,taylorAlgHom]

theorem shift_dvd {f : Polynomial K} {M : ℕ} {r : K} :
    (X-C r)^M ∣ f ↔ X^M ∣ taylor r f := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [taylor_mul,taylor_pow,taylor_X_sub_C]
    exact dvd_mul_right ..
  rintro ⟨g,hg⟩
  refine ⟨taylor (-r) g, (taylor_injective r) ?_⟩
  rw [taylor_mul,taylor_pow,taylor_X_sub_C,taylor_taylor,add_neg_cancel,taylor_zero,hg]

theorem shift_unit {D : Polynomial K} {r : K} (hd : D.eval r ≠ 0) :
    ¬ X ∣ taylor r D := by
  rintro ⟨g,hg⟩
  apply hd
  simpa [taylor_eval] using congrArg (Polynomial.eval 0) hg

structure Values (p : Center K) (r s t : K) (N D : Polynomial K) (M : ℕ) : Prop where
  x : ∀ u v, emit (reduce K M) u v s t p.x = reduce K M (X+C r)
  n : ∀ u v, emit (reduce K M) u v s t p.N = reduce K M (taylor r N)
  d : ∀ u v, emit (reduce K M) u v s t p.D = reduce K M (taylor r D)
  w : ∀ u v, emit (reduce K M) u v s t p.W =
    reduce K M (taylor r (N.derivative*D-N*D.derivative))

theorem Node.contact {n : Node F H k U m A B a b} {r s t : K} {g D N : Polynomial K}
    (hc : (n.e : K) ≠ 0) (hval : Values n.p r s t N D n.M)
    (hd : D.eval r ≠ 0) (hy : (X-C r)^n.e ∣ D*g-N)
    (hF : Within H 1 a b F) (hon : sample g s t F = 0)
    {G : Global K} (hk : 0<k) (hG : G ∈ room K k U m A B) (hs : n.success G) :
    (X-C r)^n.M ∣ sample g s t G := by
  rw [shift_dvd,taylor_sample r g s t G]
  have h0 := congrArg (taylor r) hon
  rw [taylor_sample,map_zero] at h0
  rw [shift_dvd,map_sub,taylor_mul] at hy
  refine local_divisor n.he hc (shift_unit hd) hy hval.x hval.n hval.d ?_
      hF (room_within hk hG) h0 hs
  intro u v
  simpa only [map_sub,taylor_mul,taylor_derivative] using hval.w u v

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Finset Polynomial
open scoped Classical Polynomial
variable {H k U m A B a b : ℕ} {K : Type} [Field K] {F : Global K}

theorem sample_degree {g : Polynomial K} {s t : K} (hg : g.natDegree≤k)
    {G : Global K} (hG : G ∈ room K k U m A B) : (sample g s t G).natDegree ≤ U := by
  change (MvPolynomial.eval₂ C ![X,g,g.derivative,C s,C t] G).natDegree ≤ U
  rw [MvPolynomial.eval₂_eq']
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hm : (∏ j, (![X,g,g.derivative,C s,C t] : Fin 5 → Polynomial K) j ^ i j) =
      X^(i 0)*(g^(i 1)*(g.derivative^(i 2)*(C s^(i 3)*(C t^(i 4)*1)))) := by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl
  rw [hm]
  have hc (u : K) : (C u).natDegree ≤ 0 := (natDegree_C _).le
  have hd : g.derivative.natDegree ≤ k :=
    (natDegree_derivative_le g).trans ((Nat.sub_le _ _).trans hg)
  refine (natDegree_mul_le_of_le (hc _) (natDegree_mul_le_of_le (natDegree_X_pow _).le
    (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ hg)
    (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ hd)
    (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ (hc _))
    (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ (hc _)) natDegree_one.le)))))).trans ?_
  simpa only [zero_add,mul_zero,add_zero,add_mul,mul_comm k] using (room_mem hG hi).1

theorem force_zero {ι : Type} {p : Polynomial K} (z : Finset ι) {r : ι → K} (M : ι → ℕ)
    (hr : Set.InjOn r z) (hd : ∀ i ∈ z, (X-C (r i))^(M i) ∣ p)
    (hu : p.natDegree < ∑ i ∈ z, M i) : p=0 := by
  by_contra hn
  have hprod : (∏ i ∈ z, (X-C (r i))^(M i)) ∣ p := by
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hne => ?_) hd
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero_of_ne (fun eq => hne (hr hi hj eq))).isUnit).pow
  have hdeg := natDegree_le_of_dvd hprod hn
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (r i)).pow _)] at hdeg
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at hdeg
  exact hu.not_ge hdeg

def Node.hits (n : Node F H k U m A B a b) (r s t : K) (g : Polynomial K) :=
  (n.e:K) ≠ 0 ∧ ∃ N D : Polynomial K, Values n.p r s t N D n.M ∧
    D.eval r ≠ 0 ∧ (X-C r)^n.e ∣ D*g-N

theorem zero_of_hits {ι : Type} {g : Polynomial K} {s t : K}
    (n : ι → Node F H k U m A B a b) (z : Finset ι) (r : ι → K)
    (hr : Set.InjOn r z) (hits : ∀ i ∈ z, (n i).hits (r i) s t g)
    (hu : U < ∑ i ∈ z, (n i).M) (hk : 0<k) (hg : g.natDegree≤k)
    (hF : Within H 1 a b F) (hon : sample g s t F = 0)
    {G : Global K} (hG : G ∈ room K k U m A B) (hs : ∀ i, (n i).success G) :
    sample g s t G = 0 := by
  refine force_zero z (fun i => (n i).M) hr ?_ (lt_of_le_of_lt (sample_degree hg hG) hu)
  intro i hi
  obtain ⟨hc,N,D,hv,hd,hy⟩ := hits i hi
  exact Node.contact hc hv hd hy hF hon hk hG (hs i)

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {H k U m A B a b q : ℕ} {K : Type} [Field K] {F P Q G : Global K}

def column (P Q : Global K) (m : ℕ) (t : K) (i : Exp) : Global K :=
  C t * X 0 ^ i 0 * X 1 ^ i 1 * X 3 ^ i 3 * X 4 ^ i 4 * P ^ i 2 * Q ^ (m-i 2)

def clear (P Q G : Global K) (m : ℕ) :=
  ∑ i ∈ G.support, column P Q m (G.coeff i) i

theorem clear_apply {R : Type} [CommRing R] (φ : Global K →+* R)
    (hp : φ P = φ (X 2)*φ Q) (hz : degreeOf 2 G ≤ m) :
    φ (clear P Q G m) = φ G * φ Q^m := by
  unfold clear
  rw [congrArg φ G.as_sum]
  rw [_root_.map_sum,_root_.map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h := (monomial_le_degreeOf 2 hi).trans hz
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  have hv : (∏ j, (X j : Global K)^i j) =
      X 0^(i 0)*(X 1^(i 1)*(X 2^(i 2)*(X 3^(i 3)*(X 4^(i 4)*1)))) := by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl
  rw [hv]
  simp only [column,_root_.map_mul,_root_.map_pow,hp,mul_pow,_root_.map_one]
  have hq : φ Q^m = φ Q^i 2 * φ Q^(m-i 2) := by rw [←pow_add,Nat.add_sub_of_le h]
  conv_rhs => rw [hq]
  ring

theorem clear_ne (hF : Prime F) (hz : degreeOf 2 F = 1)
    (hEq : F = X 2*Q-P) (hq : degreeOf 2 Q = 0) (hnq : Q ≠ 0)
    (hG : degreeOf 2 G ≤ m) (hn : ¬F ∣ G) :
    clear P Q G m ≠ 0 := by
  let φ := Ideal.Quotient.mk (Ideal.span {F})
  have hdiv (T : Global K) : φ T = 0 ↔ F ∣ T := by
    unfold φ
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have hφ : φ P = φ (X 2)*φ Q := by
    have hx := (hdiv (X 2*Q-P)).mpr (by rw [←hEq])
    rw [_root_.map_sub,_root_.map_mul,sub_eq_zero] at hx
    exact hx.symm
  intro hzero
  have hprod := clear_apply φ hφ hG
  rw [hzero,_root_.map_zero,←_root_.map_pow,←_root_.map_mul] at hprod
  rcases hF.dvd_or_dvd ((hdiv _).mp hprod.symm) with hg|hq'
  · exact hn hg
  obtain ⟨w,hw⟩ := hF.dvd_of_dvd_pow hq'
  have h₀ := hw ▸ hnq
  have h₁ := degreeOf_mul_eq (n:=2) hF.ne_zero (right_ne_zero_of_mul (show F*w ≠ 0 from h₀))
  rw [←hw,hq,hz] at h₁
  omega

theorem clear_vanish (hEq : F = X 2*Q-P) (hG : degreeOf 2 G ≤ m)
    {g : Polynomial K} {s t : K}
    (hf : sample g s t F = 0) (hg : sample g s t G = 0) :
    sample g s t (clear P Q G m) = 0 := by
  rw [hEq,_root_.map_sub,_root_.map_mul,sub_eq_zero] at hf
  rw [clear_apply _ hf.symm hG,hg,zero_mul]

def unitAt (j i : Fin 5) : ℕ := if j=i then 1 else 0
def projected (j : Fin 5) (i : Exp) : ℕ :=
  i 0 * unitAt j 0 + i 1*unitAt j 1 + i 3*unitAt j 3 + i 4*unitAt j 4

theorem clear_degree {j : Fin 5} {D e r : ℕ}
    (hp : degreeOf j P ≤ e+r) (hq : degreeOf j Q ≤ e)
    (hG : degreeOf 2 G ≤ m)
    (hd : ∀ i ∈ G.support, projected j i + i 2*r ≤ D) :
    degreeOf j (clear P Q G m) ≤ D + m*e := by
  have mul {f g : Global K} {a b : ℕ} (hf : degreeOf j f ≤ a) (hg : degreeOf j g ≤ b) :
      degreeOf j (f*g) ≤ a+b := (degreeOf_mul_le ..).trans (Nat.add_le_add hf hg)
  have pow {f : Global K} {a : ℕ} (n : ℕ) (hf : degreeOf j f ≤ a) :
      degreeOf j (f^n) ≤ n*a := (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left n hf)
  have hv (i : Fin 5) : degreeOf j (X i : Global K) ≤ unitAt j i := by
    simp [degreeOf_X,unitAt]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro i hi
  have h := (monomial_le_degreeOf 2 hi).trans hG
  refine (mul (mul (mul (mul (mul (mul (degreeOf_C (G.coeff i) j).le (pow _ (hv 0)))
    (pow _ (hv 1))) (pow _ (hv 3))) (pow _ (hv 4))) (pow _ hp)) (pow _ hq)).trans ?_
  have hd' := hd i hi
  unfold projected at hd'
  have hx := congrArg (· * e) (Nat.add_sub_of_le h)
  rw [add_mul] at hx
  rw [mul_add]
  omega

theorem clear_bounds (hk : 0 < k) (hg : G ∈ room K k U m A B)
    (hP : Within (q+1) 0 a b P) (hQ : Within q 0 a b Q) :
    degreeOf 1 (clear P Q G m) ≤ U/k+m*q ∧ degreeOf 2 (clear P Q G m) = 0 ∧
    degreeOf 3 (clear P Q G m) ≤ A-1+m*a ∧ degreeOf 4 (clear P Q G m) ≤ B-1+m*b := by
  have hz : degreeOf 2 G ≤ m := degreeOf_le_iff.mpr (fun _ hi => (room_mem hg hi).2.1)
  have h₁ : degreeOf 1 P ≤ q+1 := degreeOf_le_iff.mpr (fun i hi =>
    (Nat.le_add_right ..).trans (hP i hi).1)
  have h₂ : degreeOf 1 Q ≤ q := degreeOf_le_iff.mpr (fun i hi =>
    (Nat.le_add_right ..).trans (hQ i hi).1)
  refine ⟨clear_degree h₁ h₂ hz ?_,?_,?_,?_⟩
  · intro i hi
    simp [projected,unitAt]
    rw [Nat.le_div_iff_mul_le hk,mul_comm]
    exact (Nat.le_add_left ..).trans (room_mem hg hi).1
  · have hp : degreeOf 2 P ≤ 0+0 := degreeOf_le_iff.mpr (fun i hi => (hP i hi).2.1)
    have hq : degreeOf 2 Q ≤ 0 := degreeOf_le_iff.mpr (fun i hi => (hQ i hi).2.1)
    have h := clear_degree (r:=0) (D:=0) hp hq hz (by intro i _; simp [projected,unitAt])
    simpa using h
  · have hp : degreeOf 3 P ≤ a+0 := degreeOf_le_iff.mpr (fun i hi => (hP i hi).2.2.1)
    have hq : degreeOf 3 Q ≤ a := degreeOf_le_iff.mpr (fun i hi => (hQ i hi).2.2.1)
    apply clear_degree (r:=0) hp hq hz
    intro i hi
    simpa [projected,unitAt] using (room_within hk hg i hi).2.2.1
  · have hp : degreeOf 4 P ≤ b+0 := degreeOf_le_iff.mpr (fun i hi => (hP i hi).2.2.2)
    have hq : degreeOf 4 Q ≤ b := degreeOf_le_iff.mpr (fun i hi => (hQ i hi).2.2.2)
    apply clear_degree (r:=0) hp hq hz
    intro i hi
    simpa [projected,unitAt] using (room_within hk hg i hi).2.2.2

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {p : ℕ} {K E : Type} [Field K] [Field E] {F : Global K}

def pairIndex (p : ℕ) (i : Exp) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (i 3+p*i 4) + Finsupp.single 1 (i 1)

@[simp] theorem pair_first (p : ℕ) (i : Exp) : pairIndex p i 0 = i 3+p*i 4 := by
  simp [pairIndex,Finsupp.single_apply]
@[simp] theorem pair_last (p : ℕ) (i : Exp) : pairIndex p i 1 = i 1 := by
  simp [pairIndex,Finsupp.single_apply]

def pairCurve (p : ℕ) (F : Global K) : MvPolynomial (Fin 2) (Polynomial K) :=
  ∑ i ∈ F.support, monomial (pairIndex p i) (Polynomial.monomial (i 0) (F.coeff i))

theorem pair_width (p : ℕ) (F : Global K) :
    degreeOf 0 (pairCurve p F) ≤ degreeOf 3 F + p*degreeOf 4 F := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro i hi
  have hne := mt (Polynomial.monomial_eq_zero_iff _ (i 0)).mp (mem_support_iff.mp hi)
  rw [degreeOf_monomial_eq _ _ hne,pair_first]
  exact Nat.add_le_add (monomial_le_degreeOf 3 hi) (Nat.mul_le_mul_left _ (monomial_le_degreeOf 4 hi))

theorem pair_depth (p : ℕ) (F : Global K) :
    degreeOf 1 (pairCurve p F) ≤ degreeOf 1 F := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro i hi
  have hne := mt (Polynomial.monomial_eq_zero_iff _ (i 0)).mp (mem_support_iff.mp hi)
  rw [degreeOf_monomial_eq _ _ hne,pair_last]
  exact monomial_le_degreeOf 1 hi

theorem index_inj (h2 : degreeOf 2 F = 0) (h3 : degreeOf 3 F < p)
    {m n : Exp} (hm : m ∈ F.support) (hn : n ∈ F.support)
    (he : pairIndex p m = pairIndex p n) (he₀' : m 0=n 0) : m=n := by
  have hm3 := lt_of_le_of_lt (monomial_le_degreeOf 3 (f:=F) hm) h3
  have hn3 := lt_of_le_of_lt (monomial_le_degreeOf 3 (f:=F) hn) h3
  have he₀ : m 3+p*m 4=n 3+p*n 4 := by
    simpa only [pair_first] using congrArg (fun x => x 0) he
  have he₁ : m 1=n 1 := by simpa only [pair_last] using congrArg (fun x => x 1) he
  have eq3 : m 3=n 3 := by
    have hmod := congrArg (fun x => x % p) he₀
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm3,Nat.mod_eq_of_lt hn3] using hmod
  have eq4 : m 4=n 4 := by
    rw [eq3,add_right_inj] at he₀
    exact Nat.eq_of_mul_eq_mul_left (by omega) he₀
  have hm₂ := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 hm).trans h2.le)
  have hn₂ := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 hn).trans h2.le)
  ext i
  fin_cases i <;> simp [he₀',he₁,eq3,eq4,hm₂,hn₂]

theorem pair_nonzero (hf : F ≠ 0) (h2 : degreeOf 2 F = 0)
    (h3 : degreeOf 3 F < p) : pairCurve p F ≠ 0 := by
  intro he
  obtain ⟨m,hm⟩ := support_nonempty.mpr hf
  apply mem_support_iff.mp hm
  have hh := congrArg (fun f : MvPolynomial (Fin 2) (Polynomial K) => f.coeff (pairIndex p m)) he
  dsimp only [pairCurve] at hh
  rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,coeff_sum] at hh
  have hv := congrArg (fun f : Polynomial K => f.coeff (m 0)) hh
  rw [Polynomial.coeff_zero,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem m hm,
    coeff_monomial,if_pos rfl,Polynomial.coeff_monomial,Finsupp.single_eq_same] at hv
  · exact hv
  intro n hn hne
  rw [coeff_monomial]
  split_ifs with hs
  · have h₀ : n 0 ≠ m 0 := fun h => hne (index_inj h2 h3 hn hm hs h)
    simp [Polynomial.coeff_monomial,Finsupp.single_apply,h₀,h₀.symm]
  exact Polynomial.coeff_zero _

theorem pair_eval {g : Polynomial K} {s : K} (h2 : degreeOf 2 F = 0) (p : ℕ) :
    eval ![Polynomial.C s,g] (pairCurve p F) = sample g s (s^p) F := by
  change _ = MvPolynomial.eval₂ Polynomial.C
    ![Polynomial.X,g,g.derivative,Polynomial.C s,Polynomial.C (s^p)] F
  rw [pairCurve,_root_.map_sum,eval₂_eq']
  refine sum_congr rfl ?_
  intro i hi
  have hz := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 hi).trans h2.le)
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  rw [show (∏ j, (![Polynomial.X,g,g.derivative,Polynomial.C s,Polynomial.C (s^p)]
      : Fin 5 → Polynomial K) j ^ i j) =
      Polynomial.X ^ i 0 * (g ^ i 1 * (g.derivative ^ i 2 *
        (Polynomial.C s ^ i 3 * (Polynomial.C (s^p) ^ i 4 * 1)))) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
  rw [show (∏ j, (![Polynomial.C s,g] : Fin 2 → Polynomial K) j ^ pairIndex p i j) =
      Polynomial.C s ^ pairIndex p i 0 * (g ^ pairIndex p i 1 * 1) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
  rw [pair_first,pair_last,hz,pow_add,pow_mul,_root_.map_pow,
    ←Polynomial.C_mul_X_pow_eq_monomial]
  ring

theorem pair_map (φ : Polynomial K →+* E) (hφ : Function.Injective φ)
    (hF : F ≠ 0) (h2 : degreeOf 2 F = 0) (h3 : degreeOf 3 F < p) :
    ∃ T : MvPolynomial (Fin 2) E, T ≠ 0 ∧ degreeOf 0 T ≤ degreeOf 3 F + p*degreeOf 4 F ∧
      degreeOf 1 T ≤ degreeOf 1 F ∧ ∀ (g : Polynomial K) (s : K),
      eval ![φ (Polynomial.C s),φ g] T = φ (sample g s (s^p) F) := by
  refine ⟨MvPolynomial.map φ (pairCurve p F),?_,?_,?_,?_⟩
  · intro h
    apply pair_nonzero hF h2 h3
    apply MvPolynomial.map_injective φ hφ
    rwa [_root_.map_zero]
  · rw [degreeOf_def,degrees_map_of_injective _ hφ,←degreeOf_def]
    exact pair_width p F
  · rw [degreeOf_def,degrees_map_of_injective _ hφ,←degreeOf_def]
    exact pair_depth p F
  intro g s
  rw [eval_map,←pair_eval h2,eval₂_comp]
  have hv : (![φ (Polynomial.C s),φ g] : Fin 2 → E) = φ ∘ ![Polynomial.C s,g] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {k U m A B a b q p : ℕ} {K E : Type} [Field K] [Field E] {F P Q : Global K}

theorem curve {ι τ : Type} [Fintype ι] (n : ι → Node F (q+2) k U m A B a b)
    (φ : Polynomial K →+* E) (hφ : Function.Injective φ)
    (hk : 0<k) (hm : 0<m) (hA : 0<A) (hB : 0<B)
    (hF : Prime F) (hz : degreeOf 2 F = 1) (hEq : F=X 2*Q-P)
    (hP : Within (q+1) 0 a b P) (hQ : Within q 0 a b Q) (hnq : Q ≠ 0)
    (hw : Within (q+2) 1 a b F)
    (ht : capacity k (U-altitude k F+m) (m-1) * (A-degreeOf 3 F) * (B-degreeOf 4 F) +
      ∑ i, (n i).price < capacity k U m * A * B)
    (hp : A-1+m*a < p)
    (Δ : Finset τ) (g : τ → Polynomial K) (s : τ → K) (r : ι → K)
    (hg : ∀ t ∈ Δ, (g t).natDegree≤k)
    (hon : ∀ t ∈ Δ, sample (g t) (s t) (s t ^ p) F = 0)
    (hits : ∀ t ∈ Δ, ∃ z : Finset ι, Set.InjOn r z ∧
      (∀ i ∈ z, (n i).hits (r i) (s t) (s t ^ p) (g t)) ∧ U < ∑ i ∈ z, (n i).M) :
    ∃ T : MvPolynomial (Fin 2) E, T ≠ 0 ∧
      degreeOf 0 T ≤ A-1+m*a+p*(B-1+m*b) ∧ degreeOf 1 T ≤ U/k+m*q ∧
      ∀ t ∈ Δ, eval ![φ (Polynomial.C (s t)),φ (g t)] T = 0 := by
  obtain ⟨G,hG,hd,hs⟩ := interpolate n hk hm hA hB hz ht
  have hQz : degreeOf 2 Q = 0 := Nat.eq_zero_of_le_zero <|
    degreeOf_le_iff.mpr (fun i hi => (hQ i hi).2.1)
  have hGz : degreeOf 2 G ≤ m := degreeOf_le_iff.mpr (fun _ hi => (room_mem hG hi).2.1)
  have hne := clear_ne hF hz hEq hQz hnq hGz hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := clear_bounds hk hG hP hQ
  obtain ⟨T,hT,hwid,hdep,hev⟩ := pair_map φ hφ hne h₂ (lt_of_le_of_lt h₃ hp)
  refine ⟨T,hT,hwid.trans (Nat.add_le_add h₃ (Nat.mul_le_mul_left p h₄)),hdep.trans h₁,?_⟩
  intro t ht
  obtain ⟨z,hr,hz,hu⟩ := hits t ht
  have h0 := zero_of_hits n z r hr hz hu hk (hg t ht) hw (hon t ht) hG hs
  rw [hev,clear_vanish hEq hGz (hon t ht) h0,_root_.map_zero]

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 950000
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {E : Type} [Field E] {ι : Type} {s : Finset ι} {y : ι → Fin 2 → E} {w : ℚ}

def radialCost (x : ℚ) := max (89/10) (4/(1-x)^2+(4001/1000)/(1-x))

theorem radialCost_le {x : ℚ} (hx : x ≤ 1/50) : radialCost x ≤ 9 := by
  refine max_le (by norm_num) ?_
  have h : (49:ℚ)/50 ≤ 1-x := by linarith
  have hh := pow_le_pow_left₀ (show (0:ℚ) ≤ 49/50 by norm_num) h 2
  calc
    _ ≤ 4/((49:ℚ)/50)^2+(4001/1000)/(49/50) := add_le_add
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hh)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h)
    _ ≤ _ := by norm_num

def Quote (s : Finset ι) (y : ι → Fin 2 → E) (w : ℚ) :=
  ∀ {f : MvPolynomial (Fin 2) E}, f ≠ 0 → w * degreeOf 1 f < 1 →
    (∀ z ∈ s, eval (y z) f = 0) →
    (s.card:ℚ) ≤ radialCost (w * degreeOf 1 f) * ((degreeOf 0 f:ℚ) * degreeOf 1 f) +
      (degreeOf 0 f + (degreeOf 1 f:ℚ))

theorem Quote.price {D H : ℕ} (h : Quote s y w) (hw : 0 ≤ w)
    (hmax : w * (↑D) ≤ 1/50)
    (hc : ∃ f : MvPolynomial (Fin 2) E, f ≠ 0 ∧ degreeOf 0 f ≤ H ∧
      degreeOf 1 f ≤ D ∧ ∀ z ∈ s, eval (y z) f = 0) :
    s.card ≤ (9*D+1)*H+D := by
  obtain ⟨f,hf,he,hd,hv⟩ := hc
  have hx := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hw).trans hmax
  have h₀ := h hf (hx.trans_lt (by norm_num)) hv
  have h₁ := mul_le_mul_of_nonneg_right (radialCost_le hx)
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) (degreeOf 0 f)) (Nat.cast_nonneg (degreeOf 1 f)))
  have h₂ : (s.card:ℚ) ≤ 9*((degreeOf 0 f:ℚ)*degreeOf 1 f) +
      (degreeOf 0 f+(degreeOf 1 f:ℚ)) := h₀.trans (add_le_add_left h₁ _)
  have h₃ : s.card ≤ 9*(degreeOf 0 f*degreeOf 1 f) + (degreeOf 0 f+degreeOf 1 f) := by
    exact_mod_cast h₂
  calc
    _ ≤ 9*(H*(D)) + (H+(D)) :=
      h₃.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul he hd)) (Nat.add_le_add he hd))
    _ = _ := by ring

end Koala29.Contact
end
