import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv

section PackContactTransfer
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 17000
noncomputable section
namespace Koala29.Contact
open Polynomial Module

private theorem det_ne_of_zero_kernel {S : Type*} [CommRing S] [IsDomain S]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module S V] [Module S W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι S V) (c : Basis ι S W) (L : V →ₗ[S] W)
    (hk : ∀ x, L x = 0 → x = 0) :
    (L.toMatrix b c).det ≠ 0 := by
  intro h
  obtain ⟨v,hv0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let x := b.equivFun.symm v
  have he : b.equivFun x = v := b.equivFun.apply_symm_apply v
  have hy : L x = 0 := by
    apply c.equivFun.injective
    rw [map_zero]
    change (c.repr (L x) : ι → S) = 0
    rw [← LinearMap.toMatrix_mulVec_repr b c]
    rw [← he] at hv
    exact hv
  exact hv0 (he.symm.trans ((congrArg b.equivFun (hk x hy)).trans (map_zero b.equivFun)))

theorem resultant_ne_of_relPrime {S : Type*} [CommRing S] [IsDomain S]
    [DecompositionMonoid S[X]] {f g : S[X]} {q : ℕ}
    (hf : f ≠ 0) (hr : IsRelPrime f g) (hg : g.natDegree ≤ q) :
    resultant f g f.natDegree q ≠ 0 := by
  unfold resultant
  rw [← toMatrix_sylvesterMap' f g le_rfl hg]
  apply det_ne_of_zero_kernel
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ h
  have he : f*y + g*x = 0 := congrArg Subtype.val h
  have hd : f ∣ g*x := by
    rw [eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hzero : x = 0 := eq_zero_of_dvd_of_degree_lt (hr.dvd_of_dvd_mul_left hd) (by
    rw [degree_eq_natDegree hf]
    exact mem_degreeLT.mp hx)
  rw [hzero,mul_zero,add_zero] at he
  exact Prod.ext (Subtype.ext hzero) (Subtype.ext ((mul_eq_zero.mp he).resolve_left hf))

theorem resultant_ne_of_isRelPrime {K : Type*} [Field K] {R P : K[X][X]} {q : ℕ}
    (hR : 0 < R.natDegree) (hP : P.natDegree ≤ q) (hp : IsRelPrime R P) :
    resultant R P R.natDegree q ≠ 0 :=
  resultant_ne_of_relPrime (ne_zero_of_natDegree_gt hR) hp hP

theorem resultant_ne_of_factor {K : Type*} [Field K] {R P Q : K[X][X]} {q : ℕ}
    (hR : 0 < R.natDegree) (hP : P.natDegree ≤ q) (hp : IsRelPrime P Q) (hd : R ∣ Q) :
    resultant R P R.natDegree q ≠ 0 :=
  resultant_ne_of_isRelPrime hR hP (hp.symm.of_dvd_left hd)
end Koala29.Contact
end

namespace Koala29.Contact
open Polynomial

theorem coprime_map {K E : Type*} [Field K] [Field E] {P Q : K[X][X]} {ρ : K[X] →+* E}
    (hρ : Function.Injective ρ) (hq : 0 < Q.natDegree) (hp : IsRelPrime Q P) :
    IsCoprime (Q.map ρ) (P.map ρ) := by
  have hq' : 0 < (Q.map ρ).natDegree := by
    rw [natDegree_map_eq_of_injective hρ]
    exact hq
  by_contra bad
  have hz := resultant_eq_zero_iff.mpr ⟨Or.inl (ne_zero_of_natDegree_gt hq'),bad⟩
  rw [natDegree_map_eq_of_injective hρ,natDegree_map_eq_of_injective hρ,
    resultant_map_map] at hz
  exact resultant_ne_of_isRelPrime hq le_rfl hp (hρ (hz.trans (map_zero ρ).symm))

theorem cancel_numerator {K E : Type*} [Field K] [Field E] {P Q : K[X][X]} {ρ : K[X] →+* E}
    {δ : E[X]} (hρ : Function.Injective ρ) (hq : 0 < Q.natDegree) (hp : IsRelPrime Q P)
    (hd : Q.map ρ ∣ δ * (P.map ρ)^2 * derivative (Q.map ρ)) :
    Q.map ρ ∣ δ * derivative (Q.map ρ) := by
  have hc : IsCoprime (Q.map ρ) ((P.map ρ)^2) := (coprime_map hρ hq hp).pow_right
  rw [mul_comm δ,mul_assoc] at hd
  exact hc.dvd_of_dvd_mul_left hd

end Koala29.Contact
end PackContactTransfer

section PackContactComplete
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
end PackContactComplete

section PackContactPrimitive
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {K E : Type} [Field K] [Field E]

theorem extract_prime {A D : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing D] [IsDomain D] (ψ : A →+* D) {F : D} (hF : Prime F)
    {f : A} (hn : ψ f ≠ 0) (hd : F ∣ ψ f) : ∃ G : A, Prime G ∧ G ∣ f ∧ F ∣ ψ G := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn (_root_.map_zero ψ)).elim
  | h₂ x hx => exact (hF.not_unit (isUnit_of_dvd_unit hd (hx.map ψ))).elim
  | h₃ _ p _ hp ih =>
    rw [_root_.map_mul] at hd hn
    rcases hF.dvd_or_dvd hd with h|h
    · exact ⟨p,hp,dvd_mul_right ..,h⟩
    obtain ⟨G,hG,h₁,h₂⟩ := ih (right_ne_zero_of_mul hn) h
    exact ⟨G,hG,dvd_mul_of_dvd_right h₁ _,h₂⟩

def transfer (φ : Polynomial K →+* E) : Global K →+* Global E :=
  eval₂Hom (C.comp (φ.comp Polynomial.C)) ![C (φ Polynomial.X),X 0,X 1,X 3,X 4]

theorem transfer_eval (φ : Polynomial K →+* E) (g : Polynomial K) (s t : K)
    (v : E) (F : Global K) :
    eval ![φ g,φ g.derivative,v,φ (Polynomial.C s),φ (Polynomial.C t)] (transfer φ F) =
    φ (sample g s t F) := by
  let x : Fin 5 → E := ![φ g,φ g.derivative,v,φ (Polynomial.C s),φ (Polynomial.C t)]
  have h : (eval x).comp (transfer φ) = φ.comp (sample g s t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [transfer,sample]
    intro i
    fin_cases i <;> simp [transfer,sample,x]
  exact DFunLike.congr_fun h F

theorem transfer_bound (φ : Polynomial K →+* E) (F : Global K) (j : Fin 5) :
    degreeOf j (transfer φ F) ≤
      degreeOf 1 F * unitAt j 0 + degreeOf 2 F * unitAt j 1 +
      degreeOf 3 F * unitAt j 3 + degreeOf 4 F * unitAt j 4 := by
  let x : Fin 5 → Global E := ![C (φ Polynomial.X),X 0,X 1,X 3,X 4]
  change degreeOf j (eval₂ (C.comp (φ.comp Polynomial.C)) x F) ≤ _
  rw [eval₂_eq']
  refine (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro i hi
  rw [show (∏ k, x k ^ i k) = C (φ Polynomial.X) ^ i 0 *
      (X 0 ^ i 1 * (X 1 ^ i 2 * (X 3 ^ i 3 * (X 4 ^ i 4 * 1)))) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
  have mul {f g : Global E} {a b : ℕ} (hf : degreeOf j f ≤ a) (hg : degreeOf j g ≤ b) :
      degreeOf j (f*g) ≤ a+b := (degreeOf_mul_le ..).trans (Nat.add_le_add hf hg)
  have hv (l r : Fin 5) : degreeOf j ((X r : Global E)^i l) ≤ degreeOf l F * unitAt j r := by
    exact (degreeOf_pow_le ..).trans
      (Nat.mul_le_mul (monomial_le_degreeOf l hi) (by simp [degreeOf_X,unitAt]))
  have hc : degreeOf j (C (φ Polynomial.X) ^ i 0 : Global E) ≤ 0 := by
    rw [←_root_.map_pow,degreeOf_C]
  rw [RingHom.comp_apply]
  refine (mul (degreeOf_C _ _).le (mul hc
    (mul (hv 1 0) (mul (hv 2 1) (mul (hv 3 3) (mul (hv 4 4) (degreeOf_one _).le)))))).trans ?_
  omega

theorem transfer_support (φ : Polynomial K →+* E) (F : Global K) {m : Exp}
    (hm : m ∈ (transfer φ F).support) :
    ∃ i ∈ F.support, m 0 ≤ i 1 ∧ m 1 ≤ i 2 ∧ m 3 ≤ i 3 ∧ m 4 ≤ i 4 := by
  let x : Fin 5 → Global E := ![C (φ Polynomial.X),X 0,X 1,X 3,X 4]
  change m ∈ (eval₂ (C.comp (φ.comp Polynomial.C)) x F).support at hm
  rw [eval₂_eq'] at hm
  obtain ⟨i,hi,hmi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rw [show (∏ k, x k ^ i k) = C (φ Polynomial.X) ^ i 0 *
      (X 0 ^ i 1 * (X 1 ^ i 2 * (X 3 ^ i 3 * (X 4 ^ i 4 * 1)))) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl] at hmi
  rw [RingHom.comp_apply] at hmi
  have hb (j : Fin 5) :
      m j ≤ i 1*unitAt j 0+i 2*unitAt j 1+i 3*unitAt j 3+i 4*unitAt j 4 := by
    have mul {f g : Global E} {a b : ℕ} (hf : degreeOf j f ≤ a) (hg : degreeOf j g ≤ b) :
        degreeOf j (f*g) ≤ a+b := (degreeOf_mul_le ..).trans (Nat.add_le_add hf hg)
    have hv (l r : Fin 5) : degreeOf j ((X r : Global E)^i l) ≤ i l * unitAt j r :=
      (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (by simp [degreeOf_X,unitAt]))
    have hc : degreeOf j (C (φ Polynomial.X) ^ i 0 : Global E) ≤ 0 := by
      rw [←_root_.map_pow,degreeOf_C]
    refine (monomial_le_degreeOf j hmi).trans ((mul (degreeOf_C _ _).le (mul hc
      (mul (hv 1 0) (mul (hv 2 1) (mul (hv 3 3) (mul (hv 4 4) (degreeOf_one _).le)))))).trans ?_)
    omega
  exact ⟨i,hi,by simpa [unitAt] using hb 0,by simpa [unitAt] using hb 1,
    by simpa [unitAt] using hb 3,by simpa [unitAt] using hb 4⟩

def polySlot : Polynomial K →+* Global K := Polynomial.eval₂RingHom C (X 0)

theorem polySlot_transfer (φ : Polynomial K →+* E) (f : Polynomial K) :
    transfer φ (polySlot f) = C (φ f) := by
  have h : (transfer φ).comp polySlot = C.comp φ := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [polySlot,transfer]
    simp [polySlot,transfer]
  exact DFunLike.congr_fun h f

theorem polySlot_degree (f : Polynomial K) {j : Fin 5} (hj : j ≠ 0) :
    degreeOf j (polySlot f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add _ _ ha hb =>
    rw [_root_.map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw [ha,hb];exact le_rfl))
  | monomial n c =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,_root_.map_mul,_root_.map_pow]
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_mul_le ..).trans ?_
    have hp := degreeOf_pow_le j (polySlot Polynomial.X : Global K) n
    simp [polySlot,degreeOf_X,hj] at hp ⊢
    exact hp

def inflated (d : Exp → Polynomial K) (s : Finset Exp) :=
  ∑ i ∈ s, polySlot (d i) * X 1 ^ i 0 * X 2 ^ i 1 * X 3 ^ i 3 * X 4 ^ i 4

theorem inflated_small {d : Exp → Polynomial K} {s : Finset Exp} {j : Exp}
    (hj : j ∈ (inflated d s).support) :
    ∃ i ∈ s, j 1 ≤ i 0 ∧ j 2 ≤ i 1 ∧ j 3 ≤ i 3 ∧ j 4 ≤ i 4 := by
  unfold inflated at hj
  obtain ⟨i,hi,hji⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hj)
  refine ⟨i,hi,?_⟩
  have hb (l : Fin 5) (hl : l ≠ 0) :
      j l ≤ i 0*unitAt l 1+i 1*unitAt l 2+i 3*unitAt l 3+i 4*unitAt l 4 := by
    have mul {f g : Global K} {a b : ℕ} (hf : degreeOf l f ≤ a) (hg : degreeOf l g ≤ b) :
        degreeOf l (f*g) ≤ a+b := (degreeOf_mul_le ..).trans (Nat.add_le_add hf hg)
    have hv (n : ℕ) (r : Fin 5) : degreeOf l ((X r : Global K)^n) ≤ n * unitAt l r :=
      (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (by simp [degreeOf_X,unitAt]))
    refine (monomial_le_degreeOf l hji).trans ((mul (mul (mul (mul
      (polySlot_degree (d i) hl).le (hv _ _)) (hv _ _)) (hv _ _)) (hv _ _)).trans ?_)
    omega
  exact ⟨by simpa [unitAt] using hb 1 (by decide),by simpa [unitAt] using hb 2 (by decide),
    by simpa [unitAt] using hb 3 (by decide),by simpa [unitAt] using hb 4 (by decide)⟩

theorem inflated_transfer (φ : Polynomial K →+* E) (d : Exp → Polynomial K)
    {F : Global E} (c : E) (hd : ∀ i ∈ F.support, φ (d i) = c * F.coeff i)
    (hw : degreeOf 2 F = 0) :
    transfer φ (inflated d F.support) = C c * F := by
  unfold inflated
  conv_rhs => rhs; rw [F.as_sum]
  rw [_root_.map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h₀ := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 hi).trans hw.le)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  rw [show (∏ k, (X k : Global E) ^ i k) = X 0 ^ i 0 *
      (X 1 ^ i 1 * (X 2 ^ i 2 * (X 3 ^ i 3 * (X 4 ^ i 4 * 1)))) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
  simp only [_root_.map_mul,_root_.map_pow,polySlot_transfer,h₀,hd i hi]
  simp [transfer]
  <;> ring

def jet (i : Exp) := i 1+i 2

theorem jets_add (i j : Exp) : jet (i+j) = jet i+jet j := by
  simp only [jet,Finsupp.add_apply]
  omega

theorem jets_dvd {f g : Global K} (hd : f ∣ g) (hg : g ≠ 0) :
    f.support.sup jet ≤ g.support.sup jet := by
  obtain ⟨u,rfl⟩ := hd
  rw [sup_weight_mul_field jet jets_add (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  omega

theorem deg_dvd {j : Fin 5} {f g : Global K} (hd : f ∣ g) (hg : g ≠ 0) :
    degreeOf j f ≤ degreeOf j g := by
  obtain ⟨u,rfl⟩ := hd
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  omega

theorem jet_floor (φ : Polynomial K →+* E) {F : Global E} {f : Global K}
    (hd : F ∣ transfer φ f) (hne : transfer φ f ≠ 0) :
    F.support.sup (fun i => i 0+i 1) ≤ f.support.sup jet := by
  let u (i : Exp) := i 0+i 1
  have ha : ∀ i j, u (i+j) = u i + u j := by
    intro i j
    simp only [u,Finsupp.add_apply]
    omega
  have hb : F.support.sup u ≤ (transfer φ f).support.sup u := by
    obtain ⟨g,hg⟩ := hd
    rw [hg] at hne ⊢
    rw [sup_weight_mul_field u ha (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]
    omega
  refine hb.trans (Finset.sup_le ?_)
  intro m hm
  obtain ⟨i,hi,h₀,h₁,_,_⟩ := transfer_support φ f hm
  exact (Nat.add_le_add h₀ h₁).trans (Finset.le_sup (f:=jet) hi)

theorem proportional {F G : Global E} {c : E} (hc : c ≠ 0) (hF : F ≠ 0)
    (hf : F ∣ G) (hg : G ∣ C c * F) : ∃ u : E, u ≠ 0 ∧ G = C u * F := by
  have hu : IsUnit (C c : Global E) := hc.isUnit.map _
  have hh := (IsUnit.dvd_mul_left hu).mp hg
  have hn := ne_zero_of_dvd_ne_zero hF hh
  have hd : G.totalDegree ≤ F.totalDegree := by
    obtain ⟨g,hg⟩ := hh
    rw [hg] at hF ⊢
    rw [totalDegree_mul_of_isDomain hn (right_ne_zero_of_mul hF)]
    omega
  obtain ⟨g,rfl⟩ := hf
  rw [totalDegree_mul_of_isDomain hF (right_ne_zero_of_mul hn)] at hd
  have he := totalDegree_eq_zero_iff_eq_C.mp (show g.totalDegree=0 by omega)
  refine ⟨g.coeff 0,?_,by rw [mul_comm]; exact congrArg (· * F) he⟩
  intro hz
  exact right_ne_zero_of_mul hn (he.trans (by rw [hz,map_zero]))

theorem primitive_of_cleared (φ : Polynomial K →+* E) (d : Exp → Polynomial K)
    {F : Global E} (c : E) (hc : c ≠ 0)
    (hd : ∀ i ∈ F.support, φ (d i) = c * F.coeff i)
    (hF : Prime F) (hw : degreeOf 2 F = 0) :
    ∃ f : Global K, Prime f ∧ F ∣ transfer φ f ∧ (∃ u : E, u ≠ 0 ∧ transfer φ f = C u * F) ∧
      degreeOf 2 f = degreeOf 1 F ∧ degreeOf 3 f = degreeOf 3 F ∧ degreeOf 4 f = degreeOf 4 F ∧
      f.support.sup jet = F.support.sup (fun i => i 0 + i 1) := by
  have ht := inflated_transfer φ d c hd hw
  have hn : transfer φ (inflated d F.support) ≠ 0 := by
    rw [ht]
    exact mul_ne_zero (by simpa using hc) hF.ne_zero
  obtain ⟨f,hf,h₁,h₂⟩ := extract_prime (transfer φ) hF hn
    (by rw [ht];exact dvd_mul_left ..)
  have hf₀ : transfer φ f ≠ 0 := ne_zero_of_dvd_ne_zero hn (map_dvd _ h₁)
  have hg : inflated d F.support ≠ 0 := fun h => hn (h ▸ _root_.map_zero _)
  have hlo (j : Fin 5) := (deg_dvd (j:=j) h₂ hf₀).trans (transfer_bound φ f j)
  have hprop := proportional hc hF.ne_zero h₂ (by rw [←ht]; exact map_dvd _ h₁)
  refine ⟨f,hf,h₂,hprop,le_antisymm ?_ (by simpa [unitAt] using hlo 1),
    le_antisymm ?_ (by simpa [unitAt] using hlo 3),
    le_antisymm ?_ (by simpa [unitAt] using hlo 4),le_antisymm ?_ (jet_floor φ h₂ hf₀)⟩
  · refine (deg_dvd h₁ hg).trans (degreeOf_le_iff.mpr ?_)
    intro j hj
    obtain ⟨i,hi,_,hi₂,_,_⟩ := inflated_small hj
    exact hi₂.trans (monomial_le_degreeOf 1 hi)
  · refine (deg_dvd h₁ hg).trans (degreeOf_le_iff.mpr ?_)
    intro j hj
    obtain ⟨i,hi,_,_,hi₃,_⟩ := inflated_small hj
    exact hi₃.trans (monomial_le_degreeOf 3 hi)
  · refine (deg_dvd h₁ hg).trans (degreeOf_le_iff.mpr ?_)
    intro j hj
    obtain ⟨i,hi,_,_,_,hi₄⟩ := inflated_small hj
    exact hi₄.trans (monomial_le_degreeOf 4 hi)
  refine (jets_dvd h₁ hg).trans (Finset.sup_le ?_)
  intro j hj
  obtain ⟨i,hi,hi₁,hi₂,_,_⟩ := inflated_small hj
  exact (Nat.add_le_add hi₁ hi₂).trans (Finset.le_sup (f:=fun i : Exp => i 0+i 1) hi)

theorem common_coeff {D : Type} [Field D] [Algebra (Polynomial K) D]
    [IsFractionRing (Polynomial K) D]
    (ρ : D →+* E) {F : Global E} {H : Global D} {u : E}
    (hu : u ≠ 0) (he : MvPolynomial.map ρ H = C u * F) :
    ∃ (d : Exp → Polynomial K) (c : E), c ≠ 0 ∧
      ∀ i ∈ F.support, (ρ.comp (algebraMap (Polynomial K) D)) (d i) = c * F.coeff i := by
  obtain ⟨v,hv⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial K))
    F.support (fun i => H.coeff i)
  choose! d hd using hv
  let ι := algebraMap (Polynomial K) D
  have hι : ι v.val ≠ 0 := by
    intro h₀
    exact nonZeroDivisors.ne_zero v.property
      ((IsFractionRing.injective (Polynomial K) D) (h₀.trans (_root_.map_zero _).symm))
  refine ⟨d,ρ (ι v.val)*u,mul_ne_zero ((map_ne_zero ρ).mpr hι) hu,?_⟩
  intro i hi
  have he' := congrArg (fun g : Global E => g.coeff i) he
  rw [coeff_map,coeff_C_mul] at he'
  have hd' : ι (d i) = ι v.val * H.coeff i := by
    simpa only [ι,Algebra.smul_def] using hd i hi
  rw [RingHom.comp_apply]
  change ρ (ι (d i)) = _
  rw [hd',_root_.map_mul,he',mul_assoc]

theorem primitive {D : Type} [Field D] [Algebra (Polynomial K) D]
    [IsFractionRing (Polynomial K) D]
    (ρ : D →+* E) {F : Global E} {H : Global D} {u : E}
    (hu : u ≠ 0) (he : MvPolynomial.map ρ H = C u * F)
    (hF : Prime F) (hw : degreeOf 2 F = 0) :
    ∃ f : Global K, Prime f ∧ F ∣ transfer (ρ.comp (algebraMap (Polynomial K) D)) f ∧
      (∃ c : E, c ≠ 0 ∧ transfer (ρ.comp (algebraMap (Polynomial K) D)) f = C c * F) ∧
      degreeOf 2 f = degreeOf 1 F ∧ degreeOf 3 f = degreeOf 3 F ∧ degreeOf 4 f = degreeOf 4 F ∧
      f.support.sup jet = F.support.sup (fun i => i 0 + i 1) := by
  obtain ⟨d,c,hc,hd⟩ := common_coeff (K:=K) ρ hu he
  exact primitive_of_cleared _ d c hc hd hF hw

end Koala29.Contact
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {K : Type} [Field K] {F : Global K} {a b q : ℕ}

def layer (r : ℕ) (F : Global K) : Global K :=
  ∑ i ∈ F.support.filter (fun i => i 2 = r), monomial (i-Finsupp.single 2 r) (F.coeff i)

theorem layer_support {r : ℕ} {i : Exp} (hi : i ∈ (layer r F).support) :
    ∃ j ∈ F.support, j 2 = r ∧ i = j - Finsupp.single 2 r := by
  unfold layer at hi
  obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hi)
  exact ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2,
    Finset.mem_singleton.mp (support_monomial_subset hij)⟩

theorem layer_shift (r : ℕ) (F : Global K) :
    X 2^r*layer r F = ∑ i ∈ F.support.filter (fun i => i 2=r), monomial i (F.coeff i) := by
  rw [layer,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have h : Finsupp.single 2 r ≤ i := by
    intro l
    by_cases hl : l=2
    · subst l
      simpa using (Finset.mem_filter.mp hi).2.ge
    simp [Finsupp.single_apply,hl,Ne.symm hl]
  rw [←monomial_single_add,add_tsub_cancel_of_le h]

theorem layer_eq (hz : degreeOf 2 F = 1) : F = X 2 * layer 1 F - (-layer 0 F) := by
  have h₀ := layer_shift 0 F
  have h₁ := layer_shift 1 F
  rw [pow_zero,one_mul] at h₀
  rw [pow_one] at h₁
  rw [h₀,h₁,sub_neg_eq_add]
  have h : F.support.filter (fun i => i 2=0) = F.support.filter (fun i => ¬ i 2=1) := by
    ext i
    simp only [mem_filter]
    by_cases hi : i ∈ F.support
    · have h : i 2 ≤ 1 := (monomial_le_degreeOf 2 hi).trans hz.le
      simp only [hi,true_and]
      omega
    simp [hi]
  rw [h,Finset.sum_filter_add_sum_filter_not]
  exact F.as_sum

theorem layer_within (h : F.support.sup jet ≤ q) (ha : degreeOf 3 F ≤ a)
    (hb : degreeOf 4 F ≤ b) (r : ℕ) :
    Within (q-r) 0 a b (layer r F) := by
  intro i hi
  obtain ⟨j,hj,he,rfl⟩ := layer_support hi
  have h₁ := (Finset.le_sup (f:=jet) hj).trans h
  unfold jet at h₁
  have h₃ := (monomial_le_degreeOf 3 hj).trans ha
  have h₄ := (monomial_le_degreeOf 4 hj).trans hb
  simp [Finsupp.tsub_apply,Finsupp.single_apply,he]
  <;> omega

theorem split_form (hz : degreeOf 2 F = 1) (h : F.support.sup jet ≤ q+1)
    (ha : degreeOf 3 F ≤ a) (hb : degreeOf 4 F ≤ b) :
    Within (q+2) 1 a b F ∧ F = X 2 * layer 1 F - (-layer 0 F) ∧
    Within (q+1) 0 a b (-layer 0 F) ∧ Within q 0 a b (layer 1 F) ∧ layer 1 F ≠ 0 := by
  have h₁ := layer_within h ha hb 1
  have h₀ := layer_within h ha hb 0
  refine ⟨?_,layer_eq hz,?_,h₁,?_⟩
  · intro i hi
    have hj := (Finset.le_sup (f:=jet) hi).trans h
    unfold jet at hj
    have hz' := (monomial_le_degreeOf 2 hi).trans hz.le
    exact ⟨by omega,hz',(monomial_le_degreeOf 3 hi).trans ha,(monomial_le_degreeOf 4 hi).trans hb⟩
  · intro i hi
    exact h₀ i (by simpa [mem_support_iff] using hi)
  intro he
  have he' := layer_eq hz
  rw [he,mul_zero,sub_neg_eq_add,zero_add] at he'
  have h₀' : degreeOf 2 (layer 0 F) ≤ 0 :=
    degreeOf_le_iff.mpr (fun i hi => (h₀ i hi).2.1)
  rw [←he',hz] at h₀'
  omega

theorem horizontal (hF : Prime F) (hz : degreeOf 2 F = 1) (β : K) :
    ¬ X 0-C β ∣ F := by
  rintro ⟨v,hv⟩
  have hne : X 0-C β ≠ (0 : Global K) :=
    left_ne_zero_of_mul (show (X 0-C β)*v ≠ 0 by rw [←hv]; exact hF.ne_zero)
  rcases hF.irreducible.isUnit_or_isUnit hv with hx|h
  · have h' := hx.map (eval (fun _ => β))
    simp at h'
  have hh : F ∣ X 0-C β := by
    obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp h
    exact ⟨w,by rw [hv,mul_assoc,hw,mul_one]⟩
  have h₁ := (deg_dvd (j:=2) hh hne).trans (degreeOf_sub_le ..)
  simp [hz,degreeOf_X] at h₁


theorem altitude_floor (hz : degreeOf 2 F = 1) (hq : F.support.sup jet = q)
    (k : ℕ) (hk : 0<k) : q*k-1 ≤ altitude k F := by
  have hn := ne_zero_of_degreeOf_ne_zero (i:=2) (p:=F) (by omega)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' (support_nonempty.mpr hn) jet
  rw [Finset.sup'_eq_sup,hq] at he
  have h₂ := (monomial_le_degreeOf 2 hi).trans hz.le
  have hc : k*i 2=(k-1)*i 2+i 2 := by
    conv_lhs => rw [show k=k-1+1 by omega]
    rw [add_mul,one_mul]
  rw [he,mul_comm]
  unfold jet
  rw [mul_add,hc]
  have hl := Finset.le_sup (f:=load k) hi
  change load k i ≤ altitude k F at hl
  unfold load at hl
  omega

end Koala29.Contact
end
end PackContactPrimitive

section PackContactRational
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical

section
variable {A D : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
  {F : A} {ψ : A →+* D} {a b : D}

def comes (ψ : A →+* D) (F : A) (a : D) : Prop :=
  ∃ u v : A, ¬F ∣ v ∧ IsUnit (ψ v) ∧ ψ u = ψ v * a

theorem comes.self (hF : Prime F) (ψ : A →+* D) (u : A) : comes ψ F (ψ u) :=
  ⟨u,1,hF.not_dvd_one,by simp,by simp⟩

theorem comes.add (hF : Prime F) (ha : comes ψ F a) (hb : comes ψ F b) :
    comes ψ F (a+b) := by
  obtain ⟨u,v,hv,hu,he⟩ := ha
  obtain ⟨u',v',hv',hu',he'⟩ := hb
  refine ⟨u*v'+u'*v,v*v',fun h => (hF.dvd_or_dvd h).elim hv hv',?_,?_⟩
  · rw [map_mul]; exact hu.mul hu'
  rw [map_add,map_mul,map_mul,map_mul,he,he']
  ring

theorem comes.mul (hF : Prime F) (ha : comes ψ F a) (hb : comes ψ F b) :
    comes ψ F (a*b) := by
  obtain ⟨u,v,hv,hu,he⟩ := ha
  obtain ⟨u',v',hv',hu',he'⟩ := hb
  refine ⟨u*u',v*v',fun h => (hF.dvd_or_dvd h).elim hv hv',?_,?_⟩
  · rw [map_mul]; exact hu.mul hu'
  rw [map_mul,map_mul,he,he']
  ring

theorem comes.poly {R : Type} [CommRing R]
    (hF : Prime F) (ρ : R[X] →+* D)
    (hc : ∀ r, comes ψ F (ρ (C r))) (hx : comes ψ F (ρ X)) (p : R[X]) :
    comes ψ F (ρ p) := by
  induction p using Polynomial.induction_on with
  | C c => exact hc c
  | add p q hp hq => rw [map_add];exact comes.add hF hp hq
  | monomial n c ih => rw [pow_succ,←mul_assoc,map_mul]; exact comes.mul hF ih hx

theorem comes.of_dvd {u v : A} (h : F ∣ u) (hv : IsUnit (ψ v)) (he : ψ u = ψ v * a) :
    ψ F ∣ a := by
  have h' : ψ F ∣ ψ v * a := he ▸ _root_.map_dvd ψ h
  exact (IsUnit.dvd_mul_left hv).mp h'

theorem map_mem (hF : Prime F) (hψ : Function.Injective ψ) (hall : ∀ d, comes ψ F d)
    {u : A} (h : ψ F ∣ ψ u) : F ∣ u := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨c,v,hv,_,hc⟩ := hall d
  have he : v*u=F*c := by
    apply hψ
    rw [map_mul,map_mul,hd,hc]
    ring
  exact (hF.dvd_or_dvd (show F ∣ v*u from ⟨_,he⟩)).resolve_left hv

theorem map_prime (hF : Prime F) (hψ : Function.Injective ψ) (hall : ∀ d, comes ψ F d) :
    Prime (ψ F) := by
  refine ⟨fun h => hF.ne_zero (hψ (h.trans (map_zero ψ).symm)),?_,?_⟩
  · intro h
    exact hF.not_dvd_one (map_mem hF hψ hall (by rw [map_one]; exact h.dvd))
  intro a b hab
  obtain ⟨u,v,_,hv,ha⟩ := hall a
  obtain ⟨u',v',_,hv',hb⟩ := hall b
  have h : ψ F ∣ ψ (u*u') := by
    rw [map_mul,ha,hb,mul_mul_mul_comm]
    exact dvd_mul_of_dvd_right hab _
  exact (hF.dvd_or_dvd (map_mem hF hψ hall h)).imp
    (fun hu => comes.of_dvd hu hv ha) (fun hu => comes.of_dvd hu hv' hb)

end

abbrev Seeds (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev Param (K : Type) [Field K] := FractionRing (Seeds K)
abbrev Tris (D : Type) [CommRing D] := D[X][X][X]
abbrev Bis (D : Type) [CommRing D] := D[X][X]

variable {K : Type} [Field K] {D : Type} [CommRing D]

def put (D : Type) [CommRing D] : D →+* Tris D :=
  C.comp (C.comp C)

def place (ι : Seeds K →+* D) : Global K →+* Tris D :=
  MvPolynomial.eval₂Hom ((put D).comp (ι.comp MvPolynomial.C))
    ![C (C X), C X, X, put D (ι (MvPolynomial.X 0)), put D (ι (MvPolynomial.X 1))]

def seedMap (K : Type) [Field K] : Seeds K →+* Global K :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 3,MvPolynomial.X 4]

def back (K : Type) [Field K] : Tris (Seeds K) →+* Global K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (seedMap K) (MvPolynomial.X 0))
      (MvPolynomial.X 1)) (MvPolynomial.X 2)

theorem place_seed (ι : Seeds K →+* D) (f : Seeds K) :
    place ι (seedMap K f) = put D (ι f) := by
  have hh : (place ι).comp (seedMap K) = (put D).comp ι := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [seedMap,place]
    intro i
    fin_cases i <;> simp [seedMap,place]
  exact DFunLike.congr_fun hh f

theorem back_place (K : Type) [Field K] :
    Function.LeftInverse (back K) (place (RingHom.id (Seeds K))) := by
  have hh : (back K).comp (place (RingHom.id (Seeds K))) = RingHom.id (Global K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [place,put,back,seedMap]
    intro i
    fin_cases i <;> simp [place,put,back,seedMap]
  exact fun f => DFunLike.congr_fun hh f

def extend (ι : Seeds K →+* D) : Tris (Seeds K) →+* Tris D :=
  mapRingHom (mapRingHom (mapRingHom ι))

theorem extend_place (ι : Seeds K →+* D) :
    place ι = (extend ι).comp (place (RingHom.id (Seeds K))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [place,put,extend]
  intro i
  fin_cases i <;> simp [place,put,extend]

theorem place_injective (ι : Seeds K →+* D) (hι : Function.Injective ι) :
    Function.Injective (place ι) := by
  rw [extend_place]
  have h₁ : Function.Injective (mapRingHom ι) := Polynomial.map_injective _ hι
  have h₂ : Function.Injective (mapRingHom (mapRingHom ι)) := Polynomial.map_injective _ h₁
  have h₃ : Function.Injective (extend ι) := Polynomial.map_injective _ h₂
  exact h₃.comp (back_place K).injective

abbrev ι (K : Type) [Field K] := algebraMap (Seeds K) (Param K)
abbrev rationalize (K : Type) [Field K] := place (ι K)

theorem convert_inj (K : Type) [Field K] : Function.Injective (rationalize K) :=
  place_injective _ (IsFractionRing.injective ..)

theorem all_fractions {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) (r : Param K) :
    comes (rationalize K) F (put (Param K) r) := by
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective (Seeds K) r
  have hn : ι K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hu : IsUnit (rationalize K (seedMap K y)) := by
    rw [rationalize,place_seed]
    exact hn.isUnit.map _
  refine ⟨seedMap K x,seedMap K y,?_,hu,?_⟩
  · intro hd
    have h := natDegree_le_of_dvd (_root_.map_dvd (rationalize K) hd) hu.ne_zero
    rw [hz] at h
    simp [rationalize,place_seed,put] at h
  have hx : ι K x = ι K y * r := by
    rw [←he,mul_div_cancel₀ _ hn]
  rw [rationalize,place_seed,place_seed,←map_mul,hx]

theorem all_three {A D : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    {ψ : A →+* Tris D} {F : A} (hF : Prime F)
    (h₀ : ∀ r : D, comes (D:=Tris D) ψ F (put D r))
    (hx : comes (D:=Tris D) ψ F (C (C (X:D[X])))) (hy : comes (D:=Tris D) ψ F (C (X:Bis D))) (hz : comes (D:=Tris D) ψ F (X:Tris D))
    (p : Tris D) : comes (D:=Tris D) ψ F p := by
  have h₁ (f : D[X]) : comes (D:=Tris D) ψ F (C (C f)) := by
    refine comes.poly (D:=Tris D) (R:=D) (ψ:=ψ) hF (C.comp C) ?_ hx f
    intro r
    exact h₀ r
  have h₂ (g : Bis D) : comes (D:=Tris D) ψ F (C g) := by
    exact comes.poly (D:=Tris D) (R:=D[X]) (ψ:=ψ) hF C h₁ hy g
  exact comes.poly (D:=Tris D) (R:=Bis D) (ψ:=ψ) hF (RingHom.id _) h₂ hz p

theorem all_polynomials {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) (p : Tris (Param K)) :
    comes (rationalize K) F p := by
  refine all_three (D:=Param K) (ψ:=rationalize K) hF (all_fractions hF hz) ?_ ?_ ?_ p
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 0)
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 1)
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 2)

theorem rational_prime {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) :
    Prime (rationalize K F) :=
  map_prime hF (convert_inj K) (all_polynomials hF hz)

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical

variable {K : Type} [Field K] {F : Global K}
def biseed (K : Type) [Field K] : K →+* Bis (Param K) :=
  (C.comp C).comp ((ι K).comp MvPolynomial.C)

def T (K : Type) [Field K] : Fin 5 → Bis (Param K) :=
  ![C X,X,0,C (C (ι K (MvPolynomial.X 0))),C (C (ι K (MvPolynomial.X 1)))]

def bi (K : Type) [Field K] : Global K →+* Bis (Param K) :=
  MvPolynomial.eval₂Hom (biseed K) (T K)

def erase (K : Type) [Field K] : Global K →+* Global K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if j=2 then MvPolynomial.C 0 else MvPolynomial.X j)

theorem erase_spec (F : Global K) :
    rationalize K (erase K F) = C (bi K F) := by
  have he : (rationalize K).comp (erase K) = C.comp (bi K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [rationalize,place,put,erase,biseed,bi]
    intro i
    fin_cases i <;> simp [rationalize,place,put,erase,T,bi]
  exact DFunLike.congr_fun he F

theorem erase_free (hz : MvPolynomial.degreeOf 2 F = 0) :
    erase K F = F := by
  refine MvPolynomial.hom_congr_vars (f₁:=erase K) (f₂:=RingHom.id (Global K)) ?_ ?_ (rfl : F=F)
  · ext a
    simp [erase]
  intro i hi _
  have h : i ≠ 2 := fun he => MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi (he.symm ▸ hz)
  simp [erase,h]

theorem convert_free (hz : MvPolynomial.degreeOf 2 F = 0) :
    rationalize K F = C (bi K F) := by
  rw [←erase_spec,erase_free hz]

theorem bi_ne (hz : MvPolynomial.degreeOf 2 F = 0) (hn : F ≠ 0) : bi K F ≠ 0 := by
  intro he
  apply hn
  apply convert_inj K
  rw [convert_free hz,he,map_zero,map_zero]

theorem layer_zero (F : Global K) (r : ℕ) :
    MvPolynomial.degreeOf 2 (layer r F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro i hi
  obtain ⟨j,hj,h₂,rfl⟩ := layer_support hi
  simp [Finsupp.tsub_apply,h₂]

theorem convert_layer (hz : MvPolynomial.degreeOf 2 F=1) :
    rationalize K F = C (bi K (layer 1 F))*X+C (bi K (layer 0 F)) := by
  have he := layer_eq hz
  rw [sub_neg_eq_add] at he
  have he' := congrArg (rationalize K) he
  rw [map_add,map_mul,convert_free (layer_zero ..),convert_free (layer_zero ..)] at he'
  have hx : rationalize K (MvPolynomial.X 2) = X := by simp [rationalize,place]
  rw [he',hx]
  exact congrArg (fun t : Tris (Param K) => t + C (bi K (layer 0 F)))
    (mul_comm (X:Tris (Param K)) (C (bi K (layer 1 F))))

theorem linear_relprime {D : Type} [CommRing D] [IsDomain D] (P Q : D) (hQ : Q ≠ 0)
    (hF : Prime (C Q*X+C P)) : IsRelPrime P Q := by
  intro r hp hq
  have hd : C r ∣ C Q*X+C P :=
    dvd_add (dvd_mul_of_dvd_left (map_dvd C hq) _) (map_dvd C hp)
  obtain ⟨t,ht⟩ := hd
  rcases hF.irreducible.isUnit_or_isUnit ht with hu|hu
  · simpa using hu.map (Polynomial.evalRingHom 0)
  have hdiv : C Q*X+C P ∣ C r := by
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hu
    exact ⟨u,by rw [ht,mul_assoc,hu,mul_one]⟩
  have hr : r ≠ 0 := ne_zero_of_dvd_ne_zero hQ hq
  have h := natDegree_le_of_dvd hdiv (C_ne_zero.mpr hr)
  rw [natDegree_linear hQ,natDegree_C] at h
  omega

theorem relation (hF : Prime F) (hz : MvPolynomial.degreeOf 2 F=1) :
    bi K (layer 1 F) ≠ 0 ∧ IsRelPrime (bi K (layer 0 F)) (bi K (layer 1 F)) := by
  have hQ : layer 1 F ≠ 0 := by
    intro h
    have he := layer_eq hz
    rw [h,mul_zero,sub_neg_eq_add,zero_add] at he
    have h₀ := layer_zero F 0
    rw [←he,hz] at h₀
    omega
  have h₁ := bi_ne (layer_zero ..) hQ
  refine ⟨h₁,linear_relprime _ _ h₁ ?_⟩
  rw [←convert_layer hz]
  exact rational_prime hF (by rw [convert_layer hz,natDegree_linear h₁])

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {F : Global K} {k q H r : ℕ}

def weighted {D : Type} [Field D] (P : Bis D) (k H : ℕ) :=
  ∀ j : ℕ, P.coeff j ≠ 0 → (P.coeff j).natDegree+j*k ≤ H

theorem weighted_sum {D I : Type} [Field D] (s : Finset I) (g : I → Bis D)
    (hg : ∀ i ∈ s, weighted (g i) k H) : weighted (∑ i ∈ s, g i) k H := by
  intro j hj
  rw [finsetSum_coeff] at hj ⊢
  obtain ⟨i,hi,hni⟩ := exists_ne_zero_of_sum_ne_zero hj
  have ha : j*k ≤ H := (Nat.le_add_left ..).trans (hg i hi j hni)
  rw [←Nat.le_sub_iff_add_le ha]
  apply natDegree_sum_le_of_forall_le
  intro l hl
  by_cases hn : (g l).coeff j = 0
  · rw [hn,natDegree_zero]; exact Nat.zero_le _
  exact (Nat.le_sub_iff_add_le ha).mpr (hg l hl j hn)

def tag (u : K) (i : Exp) : Param K :=
  ι K (MvPolynomial.C u) * ι K (MvPolynomial.X 0) ^ i 3 * ι K (MvPolynomial.X 1) ^ i 4

theorem bi_monomial (u : K) (i : Exp) (hi : i 2=0) :
    bi K (MvPolynomial.monomial i u) = C (C (tag u i)*X^(i 0))*X^(i 1) := by
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  rw [show (∏ k, (MvPolynomial.X k : Global K)^i k) =
      MvPolynomial.X 0^(i 0)*(MvPolynomial.X 1^(i 1)*(MvPolynomial.X 2^(i 2)*
       (MvPolynomial.X 3^(i 3)*(MvPolynomial.X 4^(i 4)*1)))) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
  simp only [bi,biseed,T,tag,hi,pow_zero,_root_.map_mul,_root_.map_pow,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.comp_apply]
  simp
  <;> ring

theorem bi_weight (h2 : MvPolynomial.degreeOf 2 F = 0)
    (h : ∀ i ∈ F.support, i 0+i 1*k ≤ H) : weighted (bi K F) k H := by
  conv => arg 1; rw [congrArg (bi K) F.as_sum,_root_.map_sum]
  apply weighted_sum
  intro i hi
  rw [bi_monomial _ _ (Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans h2.le))]
  intro j hj
  rw [coeff_C_mul_X_pow] at hj ⊢
  split_ifs at hj ⊢ with he
  · subst j
    exact (Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
      ((Nat.add_le_add_right (natDegree_X_pow _).le _).trans (h i hi))
  exact (hj rfl).elim

theorem bi_depth (h2 : MvPolynomial.degreeOf 2 F = 0)
    (h : ∀ i ∈ F.support, i 1 ≤ q) : (bi K F).natDegree ≤ q := by
  rw [congrArg (bi K) F.as_sum,_root_.map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [bi_monomial _ _ (Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans h2.le))]
  exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow _).le.trans (h i hi))

theorem layer_degrees (F : Global K) (r k : ℕ) :
    (bi K (layer r F)).natDegree ≤ F.support.sup jet - r ∧
    weighted (bi K (layer r F)) k (altitude k F-(k-1)*r) := by
  constructor
  · apply bi_depth (layer_zero ..)
    intro i hi
    obtain ⟨j,hj,he,rfl⟩ := layer_support hi
    have hv := Finset.le_sup (f:=jet) hj
    change j 1+j 2 ≤ F.support.sup jet at hv
    simp [Finsupp.tsub_apply,Finsupp.single_apply]
    <;> omega
  apply bi_weight (layer_zero ..)
  intro i hi
  obtain ⟨j,hj,he,rfl⟩ := layer_support hi
  have hv := Finset.le_sup (f:=load k) hj
  change load k j ≤ altitude k F at hv
  unfold load at hv
  rw [he,mul_comm k (j 1)] at hv
  simp [Finsupp.tsub_apply,Finsupp.single_apply]
  <;> omega


theorem quintic_layers {x : ℕ} (hk : 0 < k) (hq : F.support.sup jet = 5)
    (hx : altitude k F = 5*k-1+x) :
    (bi K (layer 0 F)).natDegree ≤ 5 ∧ weighted (bi K (layer 0 F)) k (5*k+x) ∧
    (bi K (layer 1 F)).natDegree ≤ 4 ∧ weighted (bi K (layer 1 F)) k (4*k+x) := by
  obtain ⟨h₀,w₀⟩ := layer_degrees F 0 k
  obtain ⟨h₁,w₁⟩ := layer_degrees F 1 k
  rw [hq] at h₀ h₁
  refine ⟨h₀,?_,h₁,?_⟩
  · intro j hj
    exact (w₀ j hj).trans (by omega)
  intro j hj
  exact (w₁ j hj).trans (by omega)

theorem sextic_layers {x : ℕ} (hk : 0 < k) (hq : F.support.sup jet = 6)
    (hx : altitude k F = 6*k-1+x) :
    (bi K (layer 0 F)).natDegree ≤ 6 ∧ weighted (bi K (layer 0 F)) k (6*k+x) ∧
    (bi K (layer 1 F)).natDegree ≤ 5 ∧ weighted (bi K (layer 1 F)) k (5*k+x) := by
  obtain ⟨h₀,w₀⟩ := layer_degrees F 0 k
  obtain ⟨h₁,w₁⟩ := layer_degrees F 1 k
  rw [hq] at h₀ h₁
  refine ⟨h₀,?_,h₁,?_⟩
  · intro j hj
    exact (w₀ j hj).trans (by omega)
  intro j hj
  exact (w₁ j hj).trans (by omega)

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {F : Global K} {k q H r s : ℕ}

def includeK (K : Type) [Field K] := (ι K).comp MvPolynomial.C

def project (v : Bis (Param K)) : Space K →+* Bis (Param K) :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (biseed K) ![X,v,T K 3,T K 4]) (C X)

@[simp] theorem project_X (v : Bis (Param K)) : project v Polynomial.X = C X := by
  simp [project]

@[simp] theorem project_C (v : Bis (Param K)) (a : K) :
    project v (C (MvPolynomial.C a)) = biseed K a := by simp [project]

@[simp] theorem project_var (v : Bis (Param K)) (i : Fin 4) :
    project v (C (var K i)) = (![X,v,T K 3,T K 4] : Fin 4 → Bis (Param K)) i := by
  simp [project,var]

theorem project_smul (v : Bis (Param K)) (a : K) (G : Space K) :
    project v (a • G) = biseed K a * project v G := by
  rw [Algebra.smul_def,_root_.map_mul]
  have ha : algebraMap K (Space K) a = C (MvPolynomial.C a) := rfl
  rw [ha,project_C]

def ordinaryCenter (α b : K) : Center K :=
  ⟨X + C (MvPolynomial.C α), C (MvPolynomial.C b),1,0⟩

def fiberValues (α b : K) (v : Bis (Param K)) : Fin 5 → Bis (Param K) :=
  ![C X+biseed K α,biseed K b+C X*X,X+C X*v,T K 3,T K 4]

def fiber (α b : K) (v : Bis (Param K)) : Global K →+* Bis (Param K) :=
  MvPolynomial.eval₂Hom (biseed K) (fiberValues α b v)

theorem project_pull (α b : K) (v : Bis (Param K)) (H : ℕ) (F : Global K) :
    project v ((ordinaryCenter α b).pull 1 H F) = fiber α b v F := by
  change _ = MvPolynomial.eval₂ (biseed K) (fiberValues α b v) F
  rw [Center.pull_apply,_root_.map_sum,MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro i hi
  rw [project_smul,Center.column]
  simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty]
  simp [Center.first,Center.second,ordinaryCenter,seed,y,z,fiberValues]
  <;> ring_nf <;> simp

def shift (α b : K) : Bis (Param K) →+* Bis (Param K) :=
  (taylorAlgHom (C (includeK K b))).toRingHom.comp
    (Polynomial.mapRingHom (taylorAlgHom (includeK K α)).toRingHom)

def dilate (α b : K) : Bis (Param K) →+* Bis (Param K) :=
  (compRingHom (C X*X)).comp (shift α b)

theorem dilate_apply (α b : K) (P : Bis (Param K)) :
    dilate α b P = (shift α b P).comp (C X*X) := rfl

theorem fiber_free (α b : K) (v : Bis (Param K)) (hz : MvPolynomial.degreeOf 2 F = 0) :
    fiber α b v F = dilate α b (bi K F) := by
  refine MvPolynomial.hom_congr_vars (f₁:=fiber α b v)
    (f₂:=(dilate α b).comp (bi K)) ?_ ?_ (rfl : F=F)
  · apply RingHom.ext
    intro c
    simp [fiber,bi,biseed,dilate_apply,shift]
  intro i hi _
  have h : i ≠ 2 := fun he => MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi (he.symm ▸ hz)
  fin_cases i <;> simp [fiber,bi,h,fiberValues,T,dilate_apply,shift,biseed,includeK,add_comm] at *

theorem local_divides {α b : K} (hz : MvPolynomial.degreeOf 2 F = 1)
    (hd : X^s ∣ (ordinaryCenter α b).pull 1 H F) (v : Bis (Param K)) :
    (C X)^s ∣ dilate α b (bi K (layer 0 F)) + (X+C X*v)*dilate α b (bi K (layer 1 F)) := by
  have hh := _root_.map_dvd (project v) hd
  rw [_root_.map_pow,project_X,project_pull] at hh
  have he := layer_eq hz
  rw [sub_neg_eq_add] at he
  have he' := congrArg (fiber α b v) he
  rw [_root_.map_add,_root_.map_mul,fiber_free α b v (layer_zero ..),fiber_free α b v (layer_zero ..)] at he'
  have hx : fiber α b v (MvPolynomial.X 2) = X+C X*v := by simp [fiber,fiberValues]
  rw [hx,add_comm] at he'
  rw [he'] at hh
  exact hh

theorem ordinary_rows {α b : K} (hz : MvPolynomial.degreeOf 2 F = 1)
    (hd : X^s ∣ (ordinaryCenter α b).pull 1 H F) :
    (C X)^s ∣ (shift α b (bi K (layer 0 F))).comp (C X*X) +
      X*(shift α b (bi K (layer 1 F))).comp (C X*X) ∧
    (C X)^s ∣ C X * (shift α b (bi K (layer 1 F))).comp (C X*X) := by
  have h₀ := local_divides hz hd 0
  have h₁ := local_divides hz hd 1
  rw [mul_zero,add_zero] at h₀
  rw [mul_one,add_mul,←add_assoc] at h₁
  have h := dvd_sub h₁ h₀
  rw [add_sub_cancel_left] at h
  exact ⟨h₀,h⟩

theorem pole_divides {β : K} (hz : MvPolynomial.degreeOf 2 F=1)
    (hd : MvPolynomial.X 0 - MvPolynomial.C β ∣ F - erase K F) :
    C (X - C (includeK K β)) ∣ bi K (layer 1 F) := by
  have hx : rationalize K (MvPolynomial.X 0 - MvPolynomial.C β) =
      C (C (X - C (includeK K β))) := by
    rw [_root_.map_sub]
    simp [rationalize,place,put,includeK]
  have hh := _root_.map_dvd (rationalize K) hd
  rw [hx,_root_.map_sub (rationalize K),convert_layer hz,erase_spec,C_dvd_iff_dvd_coeff] at hh
  simpa [coeff_sub,coeff_add,coeff_C_mul_X,coeff_C] using hh 1

end Koala29.Contact.Rational
end
end PackContactRational

section PackContactEmbed
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Classical Polynomial
variable {K E : Type} [Field K] [Field E]

def mapSeed (φ : K[X] →+* E) : Seeds K →+* Param E :=
  (ι E).comp (MvPolynomial.map (φ.comp Polynomial.C))

theorem mapSeed_inj (φ : K[X] →+* E) : Function.Injective (mapSeed φ) :=
  (IsFractionRing.injective (Seeds E) (Param E)).comp
    (MvPolynomial.map_injective _ (φ.comp Polynomial.C).injective)

def scalarExtend (φ : K[X] →+* E) : Param K →+* Param E :=
  IsFractionRing.lift (mapSeed_inj φ)

theorem scalarExtend_seed (φ : K[X] →+* E) (s : Seeds K) :
    scalarExtend φ (ι K s) = mapSeed φ s := IsFractionRing.lift_algebraMap _ _

def coeffEmbed (φ : K[X] →+* E) : (Param K)[X] →+* Param E :=
  Polynomial.eval₂RingHom (scalarExtend φ) (ι E (MvPolynomial.C (φ X)))

def exchange (K : Type) [Field K] :
    (Seeds K)[X] →+* MvPolynomial (Fin 2) K[X] :=
  Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)

def unexchange (K : Type) [Field K] :
    MvPolynomial (Fin 2) K[X] →+* (Seeds K)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i))

theorem exchange_inj (K : Type) [Field K] : Function.Injective (exchange K) := by
  have h : (unexchange K).comp (exchange K) = RingHom.id ((Seeds K)[X]) := by
    apply Polynomial.ringHom_ext
    · have hc : (unexchange K).comp (MvPolynomial.map Polynomial.C) =
          Polynomial.C (R:=Seeds K) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [unexchange]
        intro i
        simp [unexchange]
      intro a
      rw [RingHom.comp_apply,RingHom.id_apply]
      rw [exchange,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      exact DFunLike.congr_fun hc a
    simp [unexchange,exchange]
  have hi : Function.LeftInverse (unexchange K) (exchange K) := fun p => DFunLike.congr_fun h p
  exact hi.injective

theorem coeffEmbed_exchange (φ : K[X] →+* E) :
    (coeffEmbed φ).comp (Polynomial.mapRingHom (ι K)) =
      ((ι E).comp (MvPolynomial.map φ)).comp (exchange K) := by
  apply Polynomial.ringHom_ext
  · intro s
    simp [coeffEmbed,exchange,scalarExtend_seed,mapSeed,MvPolynomial.map_map]
  simp [coeffEmbed,exchange]

theorem over_seed (f : (Param K)[X]) :
    ∃ (g : (Seeds K)[X]) (v : Seeds K), ι K v ≠ 0 ∧
      g.map (ι K) = C (ι K v)*f := by
  obtain ⟨v,hv⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Seeds K)) f.support f.coeff
  choose! d hd using hv
  let g := ∑ i ∈ f.support, Polynomial.monomial i (d i)
  have hn : ι K v.val ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors v.property
  refine ⟨g,v.val,hn,?_⟩
  have he (i : ℕ) (hi : i ∈ f.support) : ι K (d i) = ι K v.val * f.coeff i := by
    simpa only [ι,Algebra.smul_def] using hd i hi
  ext n
  unfold g
  rw [coeff_map,coeff_C_mul,finsetSum_coeff]
  by_cases h : n ∈ f.support
  · rw [Finset.sum_eq_single_of_mem n h,coeff_monomial,Finsupp.single_eq_same,he n h]
    intro i _ hn'
    simp [coeff_monomial,hn',Ne.symm hn']
  rw [notMem_support_iff.mp h,mul_zero,Finset.sum_eq_zero,map_zero]
  intro i hi
  have hne : i ≠ n := fun h' => h (h' ▸ hi)
  simp [coeff_monomial,hne,Ne.symm hne]

theorem coeffEmbed_inj (φ : K[X] →+* E) (hφ : Function.Injective φ) :
    Function.Injective (coeffEmbed φ) := by
  have hi : Function.Injective ((coeffEmbed φ).comp (Polynomial.mapRingHom (ι K))) := by
    rw [coeffEmbed_exchange]
    exact ((IsFractionRing.injective (Seeds E) (Param E)).comp
      (MvPolynomial.map_injective _ hφ)).comp (exchange_inj K)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨g,v,hv,hg⟩ := over_seed f
  have h₀ : g=0 := by
    apply hi
    rw [RingHom.comp_apply,Polynomial.coe_mapRingHom,hg,_root_.map_mul,hf,mul_zero,map_zero]
  rw [h₀,Polynomial.map_zero] at hg
  exact (mul_eq_zero.mp hg.symm).resolve_left (C_ne_zero.mpr hv)

@[simp] theorem bi_X (i : Fin 5) : bi E (MvPolynomial.X i) = T E i :=
  MvPolynomial.eval₂Hom_X' .. 
@[simp] theorem bi_C (a : E) : bi E (MvPolynomial.C a) = C (C (ι E (MvPolynomial.C a))) :=
  MvPolynomial.eval₂Hom_C ..

theorem commute_bi (φ : K[X] →+* E) :
    (bi E).comp (transfer φ) =
      (mapRingHom (mapRingHom (coeffEmbed φ))).comp (rationalize K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [transfer,place,rationalize,put,coeffEmbed,scalarExtend_seed,mapSeed]
  intro i
  fin_cases i <;> simp [transfer,place,rationalize,put,T,coeffEmbed,scalarExtend_seed,mapSeed]

theorem bi_transfer (φ : K[X] →+* E) {f : Global K} (hz : MvPolynomial.degreeOf 2 f = 1) :
    bi E (transfer φ f) = C ((bi K (layer 1 f)).map (coeffEmbed φ))*X +
      C ((bi K (layer 0 f)).map (coeffEmbed φ)) := by
  have h := DFunLike.congr_fun (commute_bi φ) f
  rw [RingHom.comp_apply,RingHom.comp_apply,convert_layer hz] at h
  simpa only [coe_mapRingHom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X] using h

end Koala29.Contact.Rational
end
end PackContactEmbed

section PackContactFactor
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical
variable {K : Type} [Field K]

def base (K : Type) [Field K] : MvPolynomial (Fin 3) K →+* (Polynomial (Param K)) :=
  (Polynomial.mapRingHom (ι K)).comp (MvPolynomial.finSuccEquiv K 2).toRingEquiv.toRingHom

theorem base_apply (A : MvPolynomial (Fin 3) K) :
    base K A = (MvPolynomial.finSuccEquiv K 2 A).map (ι K) := rfl

theorem base_injective (K : Type) [Field K] : Function.Injective (base K) := by
  intro A B h
  exact (MvPolynomial.finSuccEquiv K 2).injective
    (Polynomial.map_injective (ι K) (IsFractionRing.injective ..) h)

theorem base_degree (A : MvPolynomial (Fin 3) K) :
    (base K A).natDegree = MvPolynomial.degreeOf 0 A := by
  rw [base_apply,natDegree_map_eq_of_injective (IsFractionRing.injective ..),
    MvPolynomial.natDegree_finSuccEquiv]

@[simp] theorem base_C (x : K) :
    base K (MvPolynomial.C x) = C (ι K (MvPolynomial.C x)) := by
  rw [base_apply,MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.map_C]

@[simp] theorem base_X_zero : base K (MvPolynomial.X 0) = Polynomial.X := by
  rw [base_apply,MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_X]

@[simp] theorem base_X_succ (j : Fin 2) :
    base K (MvPolynomial.X j.succ) = C (ι K (MvPolynomial.X j)) := by
  rw [base_apply,MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C]

theorem base_derivative (A : MvPolynomial (Fin 3) K) :
    derivative (base K A) = base K (MvPolynomial.pderiv 0 A) := by
  induction A using MvPolynomial.induction_on with
  | C c => rw [base_C,derivative_C,MvPolynomial.pderiv_C,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul_X a i ha =>
    rw [map_mul,derivative_mul,ha,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    cases i using Fin.cases with
    | zero => rw [base_X_zero,derivative_X,MvPolynomial.pderiv_X_self,map_one]
    | succ j =>
      rw [base_X_succ,derivative_C,MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j),map_zero]

end Koala29.Contact.Rational
end
end

section
set_option maxHeartbeats 1500000
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open MvPolynomial
variable {K : Type} [Field K]
local notation "VV" => MvPolynomial (Fin 3) K

/-- Clearing the reduced representation retains the derivative factor. -/
theorem cleared_derivative (L T U W g den num : VV)
    (hden : g*den = 2*L)
    (hnum : g*num =
      T*L*U + T*L*pderiv 0 T - W*L^2 - T^2*pderiv 0 L) :
    L ∣ den*(-T)^2*pderiv 0 L := by
  refine ⟨den*(T*U+T*pderiv 0 T-W*L)-2*num,?_⟩
  linear_combination den * hnum - num * hden

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical
variable {K E : Type} [Field K] [Field E] {P Q : (Polynomial (Polynomial K))} {ρ : (Polynomial K) →+* E} {δ : (Polynomial E)}

def SmallFactors (Q : (Polynomial (Polynomial K))) : Prop :=
  (∀ R, Prime R → R ∣ Q → R.natDegree ≤ 1) ∨
  ∃ (u : (Polynomial K)) (R : (Polynomial (Polynomial K))) (e : ℕ), Q = C u * R^e ∧ Prime R ∧
    R.natDegree = 2 ∧ (e=1 ∨ e=2)

private theorem small_derivative {A : (Polynomial E)}
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 4 → (n : E) ≠ 0)
    (ha : 0 < A.natDegree) (hb : A.natDegree ≤ 4) : derivative A ≠ 0 := by
  intro h
  have h₀ := congrArg (fun p : (Polynomial E) => p.coeff (A.natDegree-1)) h
  change (derivative A).coeff _ = (0 : (Polynomial E)).coeff _ at h₀
  rw [coeff_derivative,coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ha] at h₀
  have hh : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt ha)
  exact (mul_ne_zero hh (hchar _ ha hb)) h₀

private theorem partial_derivative {A B : (Polynomial E)} (hc : IsCoprime A B)
    (hd : A*B ∣ δ * derivative (A*B)) : A ∣ δ * derivative A := by
  have hd' := (dvd_mul_right A B).trans hd
  rw [derivative_mul,mul_add,←mul_assoc] at hd'
  have hu : A ∣ δ * (A * derivative B) := dvd_mul_of_dvd_right (dvd_mul_right ..) _
  exact hc.dvd_of_dvd_mul_right ((dvd_add_left hu).mp hd')

/-- A nonlinear prime either occurs twice and uses the whole width, or is
coprime to the quotient and accounts for the whole reduced denominator. -/
theorem small_factors (hρ : Function.Injective ρ)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 4 → (n : E) ≠ 0)
    (hq : Q ≠ 0) (hq₄ : Q.natDegree ≤ 4)
    (hd : δ ≠ 0) (hd₂ : δ.natDegree ≤ 2)
    (hdiv : Q.map ρ ∣ δ * derivative (Q.map ρ)) :
    SmallFactors Q := by
  unfold SmallFactors
  by_cases h : ∀ R, Prime R → R ∣ Q → R.natDegree ≤ 1
  · exact .inl h
  right
  push Not at h
  obtain ⟨R,hr,hRQ,h₂⟩ := h
  obtain ⟨A,rfl⟩ := hRQ
  have ha := right_ne_zero_of_mul hq
  rw [natDegree_mul hr.ne_zero ha] at hq₄
  by_cases hrA : R ∣ A
  · obtain ⟨B,rfl⟩ := hrA
    rw [natDegree_mul hr.ne_zero (right_ne_zero_of_mul ha)] at hq₄
    refine ⟨B.coeff 0,R,2,?_,hr,by omega,Or.inr rfl⟩
    rw [←eq_C_of_natDegree_eq_zero (show B.natDegree = 0 by omega)]
    ring
  have hr₀ : 0 < R.natDegree := by omega
  have hs := coprime_map hρ hr₀ (hr.irreducible.isRelPrime_iff_not_dvd.mpr hrA)
  have hnr : (R.map ρ).natDegree = R.natDegree := natDegree_map_eq_of_injective hρ R
  have hna : (A.map ρ).natDegree = A.natDegree := natDegree_map_eq_of_injective hρ A
  have hrr : IsCoprime (R.map ρ) (derivative (R.map ρ)) := by
    rw [derivative_map]
    refine coprime_map hρ hr₀ (hr.irreducible.isRelPrime_iff_not_dvd.mpr ?_)
    intro hrd
    have hne : derivative R ≠ 0 := by
      intro he
      have hh := small_derivative (A:=R.map ρ) hchar (by omega) (by omega)
      exact hh (by rw [derivative_map,he,Polynomial.map_zero])
    exact (natDegree_derivative_lt hr₀.ne').not_ge (natDegree_le_of_dvd hrd hne)
  rw [Polynomial.map_mul] at hdiv
  have hdr := hrr.dvd_of_dvd_mul_right (partial_derivative hs hdiv)
  have hle := natDegree_le_of_dvd hdr hd
  have hdeg : R.natDegree = 2 := by omega
  refine ⟨A.coeff 0,R,1,?_,hr,hdeg,Or.inl rfl⟩
  have ha₀ : A.natDegree = 0 := by
    by_contra hpos
    have hne := small_derivative (A:=A.map ρ) hchar (by omega) (by omega)
    rw [mul_comm (R.map ρ) (A.map ρ)] at hdiv
    have haa := partial_derivative hs.symm hdiv
    obtain ⟨B,hB⟩ := hdr
    rw [hB,mul_assoc] at haa
    rw [hB] at hd hd₂
    have hn := right_ne_zero_of_mul hd
    rw [natDegree_mul (left_ne_zero_of_mul hd) hn] at hd₂
    have ht := natDegree_le_of_dvd (hs.symm.dvd_of_dvd_mul_left haa) (mul_ne_zero hn hne)
    rw [natDegree_mul hn hne] at ht
    have := natDegree_derivative_lt (p:=A.map ρ) (by omega)
    omega
  rw [pow_one,←eq_C_of_natDegree_eq_zero ha₀,mul_comm]

end Koala29.Contact.Rational
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical
variable {K E : Type} [Field K] [Field E]
local notation "V₃" => MvPolynomial (Fin 3) E

theorem bi_base (v : V₃) :
    bi E (MvPolynomial.rename (![0,3,4] : Fin 3 → Fin 5) v) = C (base E v) := by
  let b : Fin 3 → Fin 5 := ![0,3,4]
  have h : (bi E).comp (MvPolynomial.rename b).toRingHom = C.comp (base E) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change bi E (MvPolynomial.rename b (MvPolynomial.C c)) = C (base E (MvPolynomial.C c))
      rw [MvPolynomial.rename_C,bi_C,base_C]
    intro i
    change bi E (MvPolynomial.rename b (MvPolynomial.X i)) = C (base E (MvPolynomial.X i))
    rw [MvPolynomial.rename_X,bi_X]
    cases i using Fin.cases with
    | zero => rw [base_X_zero]; rfl
    | succ j => rw [base_X_succ]; fin_cases j <;> rfl
  exact DFunLike.congr_fun h v

theorem bi_base_linear {Q P : (Polynomial (Param E))} {w : E} {L J : V₃}
    (h : bi E (MvPolynomial.C w *
        (MvPolynomial.rename (![0,3,4] : Fin 3 → Fin 5) L * MvPolynomial.X 1 +
          MvPolynomial.rename (![0,3,4] : Fin 3 → Fin 5) J)) = C Q * Polynomial.X + C P) :
    Q = C (ι E (MvPolynomial.C w)) * base E L ∧
    P = C (ι E (MvPolynomial.C w)) * base E J := by
  rw [_root_.map_mul,bi_C,_root_.map_add,_root_.map_mul,bi_base,bi_base,bi_X] at h
  change C (C (ι E (MvPolynomial.C w))) * (C (base E L) * Polynomial.X + C (base E J)) =
    C Q * Polynomial.X + C P at h
  constructor
  · have hc := congrArg (fun f : (Polynomial (Polynomial (Param E))) => f.coeff 1) h.symm
    simpa [coeff_C_mul,coeff_add,coeff_C_mul_X,coeff_C] using hc
  have hc := congrArg (fun f : (Polynomial (Polynomial (Param E))) => f.coeff 0) h.symm
  simpa [coeff_C_mul,coeff_add,coeff_C_mul_X,coeff_C] using hc

theorem descend {P Q : (Polynomial (Polynomial K))} {ρ : (Polynomial K) →+* Param E} {w : Param E} {L J den : V₃}
    (hρ : Function.Injective ρ) (hw : w ≠ 0)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 4 → (n : E) ≠ 0)
    (hQ : Q.map ρ = C w * base E L) (hP : P.map ρ = C w * base E J)
    (hne : Q ≠ 0) (hc : IsRelPrime P Q)
    (hL : L ≠ 0) (hd : den ≠ 0)
    (hdiv : L ∣ den*J^2*MvPolynomial.pderiv 0 L)
    (h₄ : MvPolynomial.degreeOf 0 L ≤ 4) (h₂ : MvPolynomial.degreeOf 0 den ≤ 2) :
    SmallFactors Q := by
  have h₀ : base E L ≠ 0 := (map_ne_zero_iff _ (base_injective E)).mpr hL
  have hδ : base E den ≠ 0 := (map_ne_zero_iff _ (base_injective E)).mpr hd
  have hq₄ : Q.natDegree ≤ 4 := by
    rw [←natDegree_map_eq_of_injective hρ,hQ,natDegree_mul (C_ne_zero.mpr hw) h₀,
      natDegree_C,zero_add,base_degree]
    exact h₄
  have hc' (n : ℕ) (hn : 0 < n) (hn' : n ≤ 4) : (n : Param E) ≠ 0 := by
    have hi := (ι E).comp (MvPolynomial.C (σ:=Fin 2))
    simpa only [map_natCast] using (map_ne_zero_iff hi hi.injective).mpr (hchar n hn hn')
  by_cases pos : 0 < Q.natDegree
  case neg =>
    exact Or.inl fun R _ h => (natDegree_le_of_dvd h hne).trans (by omega)
  refine small_factors hρ hc' hne hq₄ hδ (by rw [base_degree]; exact h₂) ?_
  apply cancel_numerator hρ pos hc.symm
  have h := map_dvd (base E) hdiv
  rw [_root_.map_mul,_root_.map_mul,_root_.map_pow,←base_derivative] at h
  rw [hQ,hP,derivative_mul,derivative_C,zero_mul,zero_add]
  obtain ⟨a,ha⟩ := h
  refine ⟨(C w)^2*a,?_⟩
  linear_combination (C w)^3 * ha

end Koala29.Contact.Rational
end
end

section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open MvPolynomial
open scoped Polynomial Classical
variable {k E : Type} [Field k] [Field E]
local notation "V₃" => MvPolynomial (Fin 3) E

theorem classify_linear {P Q : (Polynomial (Polynomial (Param k)))} {ρ : (Polynomial (Param k)) →+* Param E}
    {A H F : Global E} {u w : E} {L J den : V₃}
    (hρ : Function.Injective ρ)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 4 → (n : E) ≠ 0)
    (hw : w ≠ 0) (hu : u ≠ 0)
    (htr : A = MvPolynomial.C w * F) (he : H = MvPolynomial.C u * F)
    (hlin : H = rename (![0,3,4] : Fin 3 → Fin 5) L * MvPolynomial.X 1 +
      rename (![0,3,4] : Fin 3 → Fin 5) (-J))
    (hb : bi E A = Polynomial.C (Q.map ρ) * Polynomial.X + Polynomial.C (P.map ρ))
    (hrel : Q ≠ 0 ∧ IsRelPrime P Q)
    (hL : L ≠ 0) (hd : den ≠ 0)
    (hdv : L ∣ den*J^2*pderiv 0 L)
    (hd₄ : degreeOf 0 L ≤ 4)
    (hsmall : degreeOf 0 den ≤ 2) :
    SmallFactors Q := by
  have htr' : A = MvPolynomial.C (w/u) * H := by
    rw [htr,he,←mul_assoc,←map_mul,div_mul_cancel₀ w hu]
  rw [htr',hlin] at hb
  obtain ⟨hQ,hP⟩ := bi_base_linear (L:=L) (J:=-J) hb
  have hn : ι E (MvPolynomial.C (w/u)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
      ((map_ne_zero_iff _ (MvPolynomial.C_injective ..)).mpr (div_ne_zero hw hu))
  exact descend hρ hn hchar hQ hP hrel.1 hrel.2 hL hd (by rw [neg_sq]; exact hdv) hd₄ hsmall

end Koala29.Contact.Rational
end
end
end PackContactFactor
