-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart002
import Mathlib.Algebra.Group.ForwardDiff

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
theorem thick_pow (x : σ → k) (n : ℕ) : thick x 1 ^ n ≤ thick x n := by
  induction n with
  | zero => intro f _; exact in_thick.mpr fun _ h => by omega
  | succ n ih =>
    rw [pow_succ,Ideal.mul_le]
    exact fun _ ha _ hb => thick_mul (ih ha) hb
theorem thick_apart (I : Ideal R) {x y : σ → k} (hne : x ≠ y) (n : ℕ) :
    IsCoprime (I ⊔ thick x n) (I ⊔ thick y n) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  let g : R := (X j - C (x j)) * C (y j - x j)⁻¹
  have hx : g ∈ thick x 1 := thick_one.mpr (by simp [g])
  have hy : 1 - g ∈ thick y 1 :=
    thick_one.mpr (by simp [g,mul_inv_cancel₀ (sub_ne_zero.mpr hj.symm)])
  have hh : IsCoprime (thick x 1) (thick y 1) := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply (Ideal.eq_top_iff_one _).mpr
    simpa using Submodule.add_mem_sup hx hy
  have hp : IsCoprime (thick x 1 ^ n) (thick y 1 ^ n) := hh.pow
  rw [Ideal.isCoprime_iff_sup_eq,eq_top_iff,← Ideal.isCoprime_iff_sup_eq.mp hp]
  exact sup_le_sup ((thick_pow x n).trans le_sup_right) ((thick_pow y n).trans le_sup_right)
theorem localSize_off (I : Ideal R) (x : σ → k) (N : ℕ) (h : x ∉ zeroLocus k I) :
    localSize I x N = 0 := by
  have ho : I ⊔ thick x (N+1) = ⊤ := by
    by_contra hne
    obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal _ hne
    have ht : thick x 1 ≤ P := fun g hg => hP.isPrime.mem_of_pow_mem (N+1)
      (hIP (Ideal.mem_sup_right (thick_pow x (N+1) (Ideal.pow_mem_pow hg (N+1)))))
    apply h
    intro g hg
    by_contra hh
    let r := aeval x g
    have hv : 1 - g * C r⁻¹ ∈ P :=
      ht (thick_one.mpr (by
        rw [map_sub,map_one,map_mul,aeval_C]
        change 1 - (aeval x g) * (aeval x g)⁻¹ = 0
        rw [mul_inv_cancel₀ hh,sub_self]))
    have hu : g * C r⁻¹ ∈ P := Ideal.mul_mem_right _ _ (hIP (Ideal.mem_sup_left hg))
    have : (1 : R) ∈ P := by simpa using P.add_mem hv hu
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  rw [localSize,ho]
  exact Module.finrank_zero_of_subsingleton
theorem volume_sites (I : Ideal R) (T : Finset (σ → k)) (N : ℕ) :
    volume I (sites T I) N = volume I T N := by
  refine sum_subset (filter_subset _ _) fun x hx hn => localSize_off I x N ?_
  exact fun he => hn (mem_filter.mpr ⟨hx,he⟩)
variable [Finite σ]
theorem volume_finite (I : Ideal R) [Module.Finite k (R ⧸ I)] (T : Finset (σ → k)) (N : ℕ) :
    volume I T N ≤ Module.finrank k (R ⧸ I) := by
  let J : T → Ideal R := fun x => I ⊔ thick x.1 (N+1)
  have hp : Pairwise (Function.onFun IsCoprime J) := fun _ _ he =>
    thick_apart I (fun hx => he (Subtype.ext hx)) (N+1)
  have hi (x : T) : I ≤ J x := le_sup_left
  let F : (R ⧸ I) →ₗ[k] ((x : T) → R ⧸ J x) :=
    LinearMap.pi fun x => (Ideal.Quotient.factorₐ k (hi x)).toLinearMap
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.quotientInfToPiQuotient_surj hp y
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨Ideal.Quotient.mk I g,rfl⟩
  let _ : ∀ x : T, Module.Finite k (R ⧸ J x) := fun x => thick_finite I x.1 N
  have h := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi_fintype] at h
  rw [volume,←sum_coe_sort]
  exact h
theorem volume_dim_zero (I : Ideal R) (hi : dim I = 0) (T : Finset (σ → k)) (N : ℕ) :
    (volume I T N : ℚ) ≤ (affineHilbertPolynomial I).coeff 0 := by
  let _ := natDegree_affineHilbertPolynomial_eq_zero_iff.mp hi
  rw [affineHilbertPolynomial_eq_C_finrank,Polynomial.coeff_C_zero]
  exact_mod_cast volume_finite I T N
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset
open scoped Classical
variable {ι E : Type*} [Field E] [Finite ι]
theorem diff_int (h : ℚ → ℚ) (n : ℕ) (hi : ∀ i : ℕ, n ≤ i → ∃ a : ℤ, h i = ↑a)
    (d i : ℕ) (hn : n ≤ i) : ∃ a : ℤ, ((fwdDiff 1)^[d] h) i = ↑a := by
  induction d generalizing i with
  | zero => exact hi i hn
  | succ d ih =>
    obtain ⟨a,ha⟩ := ih (i+1) (by omega)
    obtain ⟨b,hb⟩ := ih i hn
    refine ⟨a-b,?_⟩
    rw [Function.iterate_succ_apply',fwdDiff,←Nat.cast_add_one,ha,hb,Int.cast_sub]
theorem degree_one {P : Ideal (RingN ι E)} (hp : P ≠ ⊤) : 1 ≤ affineDegree P := by
  let H := affineHilbertPolynomial P
  obtain ⟨n,hn⟩ := exists_eval_affineHilbertPolynomial P
  have hi (i : ℕ) (h : n ≤ i) : ∃ a : ℤ, Polynomial.eval (i:ℚ) H = ↑a :=
    ⟨(affineHilbertFunction P i:ℤ),by rw [show H = affineHilbertPolynomial P from rfl,hn _ h,Int.cast_natCast]⟩
  obtain ⟨a,ha⟩ := diff_int (fun x => Polynomial.eval x H) n hi H.natDegree n le_rfl
  rw [H.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul,mul_comm] at ha
  change affineDegree P = (a:ℚ) at ha
  have hq := affineDegree_pos hp
  rw [ha] at hq ⊢
  have ht : 0 < a := by exact_mod_cast hq
  exact_mod_cast (show (1:ℤ) ≤ a by omega)
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset
open scoped Classical
variable {ι E : Type*} [Field E] [Finite ι]
variable {b : ℕ} {T : Finset (ι → E)}
theorem scaled_cluster {c : ℕ} (hc : 0 < c) (hb : 0 < b) (ht : c * b ^ Nat.card ι < T.card) :
    ∃ (U : Finset (ι → E)) (P : Ideal (RingN ι E)), U ⊆ T ∧ c < U.card ∧ Cluster b U P := by
  classical
  let dense (P : Ideal (RingN ι E)) := P.IsPrime ∧
    affineDegree P * (c:ℚ) * (b : ℚ)^dim P < ((sites T P).card : ℚ)
  have zero : dense ⊥ := by
    refine ⟨inferInstance,?_⟩
    have hsites : sites T ⊥ = T := filter_true_of_mem (fun x _ => by simp)
    rw [affineDegree_bot,one_mul,dim,natDegree_affineHilbertPolynomial_bot,hsites]
    exact_mod_cast ht
  let D := fun d => ∃ (P : Ideal (RingN ι E)), dense P ∧ dim P = d
  have hd : ∃ d, D d := ⟨_,_,zero,rfl⟩
  obtain ⟨P,⟨hp,hm⟩,hmin⟩ := Nat.find_spec hd
  let _ : P.IsPrime := hp
  have hlow : 0 < dim P := by
    by_contra! hz
    have hh := Nat.eq_zero_of_le_zero hz
    obtain ⟨hf,hc'⟩ := finite_zeroLocus_and_ncard_le_affineDegree (K := E) P hh
    have he : (sites T P : Set (ι → E)) ⊆ zeroLocus E P :=
      fun x hx => (mem_filter.mp hx).2
    have hle := Set.ncard_le_ncard he hf
    rw [Set.ncard_coe_finset] at hle
    rw [hh,pow_zero,mul_one] at hm
    have hz' : 1 ≤ (c:ℚ) := by exact_mod_cast hc
    exact not_lt_of_ge (((show ((sites T P).card : ℚ) ≤ _ by exact_mod_cast hle).trans hc').trans
      (le_mul_of_one_le_right (affineDegree_nonneg _) hz')) hm
  have hu : dim P ≤ Nat.card ι := by
    rw [hmin,← natDegree_affineHilbertPolynomial_bot (k := E) (σ := ι)]
    exact Nat.find_min' hd ⟨_,zero,rfl⟩
  let U := sites T P
  have sub : U ⊆ T := filter_subset _ _
  have hon : ∀ x ∈ U, x ∈ zeroLocus E P := fun x hx => (mem_filter.mp hx).2
  have hdg := degree_one hp.ne_top
  have hbc : 1 ≤ (b:ℚ) := by exact_mod_cast hb
  have hcc : 1 ≤ (c:ℚ) := by exact_mod_cast hc
  have hu' : (c:ℚ) < U.card :=
    lt_of_le_of_lt ((le_mul_of_one_le_left (Nat.cast_nonneg c) hdg).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hbc))) hm
  refine ⟨U,P,sub,by exact_mod_cast hu',hp,hlow,hu,hon,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (affineDegree_nonneg _) hcc)
      (by positivity)) hm,?_⟩
  intro g hg
  have hcut : ((vanish U g).card : ℚ) ≤ g.totalDegree * affineDegree P * ((c:ℚ) * (b : ℚ)^(dim P-1)) := by
    have he : (↑(vanish U g) : Set (ι → E)) = (U : Set _) ∩ {x | aeval x g = 0} := by
      ext x
      exact Finset.mem_filter
    rw [←Set.ncard_coe_finset,he]
    refine ncard_inter_cut_le_of_retained_le 1 hg le_rfl U
      (fun x hx => ⟨hon x hx,by simp⟩) (by positivity) ?_
    intro Q hQ
    have hQp := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
    have hdim : dim Q + 1 = dim P := principalCut_natDegree_affineHilbertPolynomial_add_one hg hQp
    have hsmall : ¬ D (dim Q) := Nat.find_min hd (by omega)
    have hQ0 : ((sites T Q).card : ℚ) ≤ affineDegree Q * (c:ℚ) * (b : ℚ)^(dim Q) :=
      le_of_not_gt fun hx => hsmall ⟨Q,⟨hQp.isPrime,hx⟩,rfl⟩
    have hsub : (U : Set (ι → E)) ∩ zeroLocus E Q ⊆ (sites T Q : Set (ι → E)) :=
      fun x hx => mem_filter.mpr ⟨sub hx.1,hx.2⟩
    have hn := Set.ncard_le_ncard hsub (sites T Q).finite_toSet
    rw [Set.ncard_coe_finset] at hn
    rw [show dim P - 1 = dim Q by omega]
    rw [←mul_assoc]
    exact le_trans (by exact_mod_cast hn) hQ0
  have hr : (↑(vanish U g).card : ℚ) * b ≤ (U.card : ℚ) * g.totalDegree := by
    calc
      _ ≤ (g.totalDegree * affineDegree P * ((c:ℚ) * (b : ℚ)^(dim P-1))) * b :=
        mul_le_mul_of_nonneg_right hcut (by positivity)
      _ = affineDegree P * (c:ℚ) * (b : ℚ)^dim P * g.totalDegree := by
        rw [mul_assoc,mul_assoc (c:ℚ),← pow_succ,Nat.sub_add_cancel hlow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm.le (by positivity)
  exact_mod_cast hr
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset
open scoped Classical
variable {ι E : Type*} [Field E] [Finite ι]
theorem in_vanish {g : RingN ι E} {x : ι → E} {T : Finset (ι → E)} (hx : x ∈ T)
    (hg : aeval x g = 0) : x ∈ vanish T g := mem_filter.mpr ⟨hx,hg⟩
theorem focus_aux {L : Type} [Field L] [DecidableEq L]
    (v : L → Fin 6 → L) (hinj : Function.Injective v) {s : Finset L} (hs : (128400 * 70^6 : ℕ) < s.card) :
    ∃ t ⊆ s, 128400 < t.card ∧ ∀ P : MvPolynomial (Fin 6) L, P.totalDegree ≤ 7 →
      t.card < 10 * (t.filter fun z => eval (v z) P = 0).card →
      ∀ z ∈ t, eval (v z) P = 0 := by
  have ht : 128400 * 70 ^ Nat.card (Fin 6) < (s.image v).card := by
    rw [card_image_of_injective _ hinj,Nat.card_eq_fintype_card,Fintype.card_fin]
    exact hs
  obtain ⟨T,P,ht',hc,h⟩ := scaled_cluster (c:=128400) (b:=70) (T:=s.image v) (by decide) (by decide) ht
  let t := s.filter fun z => v z ∈ T
  have he : t.image v = T := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hz).2
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (ht' hx)
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hx⟩,rfl⟩
  have hsize : t.card = T.card := by rw [←he,card_image_of_injective _ hinj]
  refine ⟨t,filter_subset _ _,by omega,?_⟩
  intro G hg hh z hz
  have hx : v z ∈ T := (mem_filter.mp hz).2
  rw [←aeval_eq_eval]
  apply (mem_zeroLocus_iff.mp (h.on _ hx)) G
  by_contra hn
  have hsub : (t.filter fun z => eval (v z) G = 0).image v ⊆ vanish T G := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    apply in_vanish (mem_filter.mp (mem_filter.mp hz).1).2
    rw [aeval_eq_eval]
    exact (mem_filter.mp hz).2
  have hle := card_le_card hsub
  rw [card_image_of_injective _ hinj] at hle
  have hf := (h.cuts G hn).trans (Nat.mul_le_mul_left _ hg)
  omega
end Koala73.Geometry
end
end
