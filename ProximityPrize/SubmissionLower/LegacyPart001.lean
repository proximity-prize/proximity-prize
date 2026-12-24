-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ArkLib.ToMathlib.RingTheory.Nullstellensatz.AgreementIncidence
import Mathlib.RingTheory.MvPolynomial.Ideal

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset
open scoped Classical
variable {σ E : Type*} [Field E] [Finite σ]
abbrev RingN (σ E : Type*) [Field E] := MvPolynomial σ E
abbrev dim (P : Ideal (RingN σ E)) := (affineHilbertPolynomial P).natDegree
def sites (T : Finset (σ → E)) (P : Ideal (RingN σ E)) :=
  T.filter fun x => x ∈ zeroLocus E P
def vanish (T : Finset (σ → E)) (g : RingN σ E) :=
  T.filter fun x => aeval x g = 0
structure Cluster (b : ℕ) (T : Finset (σ → E)) (P : Ideal (RingN σ E)) : Prop where
  prime : P.IsPrime
  positive : 0 < dim P
  dim_upper : dim P ≤ Nat.card σ
  on : ∀ x ∈ T, x ∈ zeroLocus E P
  many : affineDegree P * (b : ℚ)^dim P < (T.card : ℚ)
  cuts : ∀ g, g ∉ P → (vanish T g).card * b ≤ T.card * g.totalDegree
variable {b : ℕ} {T : Finset (σ → E)} {P : Ideal (RingN σ E)}
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Koala73.Geometry
open Polynomial Filter
open scoped Classical
def Cap (V : ℕ → ℕ) (d : ℕ) (c : ℚ) : Prop :=
  ∃ Q : ℚ[X], Q.natDegree ≤ d ∧ Q.coeff d ≤ c ∧
    ∀ᶠ n : ℕ in atTop, (V n : ℚ) ≤ Q.eval (n : ℚ)
variable {V F G : ℕ → ℕ} {c e b : ℚ} {d t : ℕ}
theorem Cap.plus (hv : ∀ n, V n ≤ F n + G n)
    (hf : Cap F d c) (hg : Cap G d e) (hb : c + e ≤ b) : Cap V d b := by
  obtain ⟨P,hp,cp,ep⟩ := hf
  obtain ⟨Q,hq,cq,eq⟩ := hg
  refine ⟨P+Q,natDegree_add_le_of_degree_le hp hq,?_,?_⟩
  · rw [coeff_add]
    exact (add_le_add cp cq).trans hb
  filter_upwards [ep,eq] with n hn hm
  rw [eval_add]
  exact (show (V n : ℚ) ≤ F n + G n by exact_mod_cast hv n).trans (add_le_add hn hm)
theorem cap_raise (h : Cap V d c) (hd : d < t) (hb : 0 ≤ b) : Cap V t b := by
  obtain ⟨P,hp,_,he⟩ := h
  exact ⟨P,hp.trans hd.le,(coeff_eq_zero_of_natDegree_lt (hp.trans_lt hd)).trans_le hb,he⟩
theorem cap_lower {P Q : ℚ[X]} (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hc : P.coeff d < Q.coeff d) :
    ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) < Q.eval (n : ℚ) := by
  have he : 0 < (Q-P).coeff d := by rw [coeff_sub]; exact sub_pos.mpr hc
  have hd : (Q-P).natDegree = d := le_antisymm
    ((natDegree_sub_le Q P).trans (max_le hq hp)) (le_natDegree_of_ne_zero he.ne')
  have h : ∀ᶠ n : ℕ in atTop, 0 < (Q-P).eval (n : ℚ) := by
    rcases Nat.eq_zero_or_pos d with rfl|hn
    · filter_upwards with n
      exact (congrArg (eval (n : ℚ)) (eq_C_of_natDegree_eq_zero hd)).symm ▸
        (show 0 < (C ((Q-P).coeff 0)).eval (n : ℚ) by rwa [eval_C])
    have hl : 0 ≤ (Q-P).leadingCoeff := by rw [leadingCoeff,hd]; exact he.le
    have hg := tendsto_atTop_of_leadingCoeff_nonneg
      (natDegree_pos_iff_degree_pos.mp (hn.trans_eq hd.symm)) hl
    exact (hg.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  simpa only [eval_sub,sub_pos] using h
theorem Cap.strict (hv : Cap V d c) (he : c < e) :
    ∀ᶠ n : ℕ in atTop, (V n : ℚ) < e * (n : ℚ)^d := by
  obtain ⟨P,hp,hc,hv⟩ := hv
  have hd : (monomial d e).natDegree ≤ d := by rw [natDegree_monomial]; split <;> omega
  have hf : P.coeff d < (monomial d e).coeff d := by simpa [coeff_monomial] using hc.trans_lt he
  filter_upwards [hv,cap_lower hp hd hf] with n h₁ h₂
  rw [eval_monomial] at h₂
  exact h₁.trans_lt h₂
theorem Cap.accumulate (hv : ∀ n, V (n+t) ≤ F (n+t) + V n)
    (hf : Cap F (d-1) c) (ht : 0 < t) (hd : 0 < d) (hb : 0 < b)
    (he : c < t * (d : ℚ) * b) : Cap V d b := by
  obtain ⟨Q,hq,hc,hf⟩ := hf
  let P := monomial d b
  have hp : P.natDegree = d := by simp [P,natDegree_monomial,hb.ne']
  let S := backwardDifference (t : ℚ) P
  have hs : S.natDegree ≤ d-1 := (natDegree_backwardDifference_le _ _).trans_eq (by rw [hp])
  have hc' : Q.coeff (d-1) < S.coeff (d-1) := by
    have ha := coeff_backwardDifference_natDegree_sub_one (t : ℚ) P
    rw [hp,show P.leadingCoeff = b from leadingCoeff_monomial _ _] at ha
    exact (hc.trans_lt he).trans_eq ha.symm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.and (cap_lower hq hs hc'))
  let diff := fun n : ℕ => (V n : ℚ) - P.eval (n : ℚ)
  obtain ⟨M,hM⟩ := ((Set.finite_Iic (N+t)).image diff).bddAbove
  have hbd (n : ℕ) : diff n ≤ M := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases le_or_gt n (N+t) with hn|hn
      · exact hM (Set.mem_image_of_mem _ (Set.mem_Iic.mpr hn))
      have hvt : (V n : ℚ) ≤ F n + (V (n-t) : ℚ) := by
        have a := hv (n-t)
        rw [Nat.sub_add_cancel (by omega : t ≤ n)] at a
        exact_mod_cast a
      obtain ⟨h₁,h₂⟩ := hN n (by omega)
      have hh := ih (n-t) (by omega)
      unfold S at h₂
      rw [eval_backwardDifference,←Nat.cast_sub (by omega : t ≤ n)] at h₂
      unfold diff at hh ⊢
      linarith only [hvt,h₁,h₂,hh]
  refine ⟨P+C M,natDegree_add_le_of_degree_le hp.le (by simp),?_,?_⟩
  · rw [coeff_add,coeff_C_of_ne_zero hd.ne',add_zero]
    simp [P,coeff_monomial]
  filter_upwards with n
  rw [eval_add,eval_C,add_comm]
  exact sub_le_iff_le_add.mp (hbd n)
end Koala73.Geometry
end
end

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
def around (x : σ → k) : R →ₐ[k] R := aeval fun i => C (x i) + X i
@[simp] theorem around_around (x : σ → k) (f : R) : around x (around (-x) f) = f := by
  have he : (around x).comp (around (-x)) = AlgHom.id k R := by
    ext i
    simp [around]
  exact DFunLike.congr_fun he f
def thick (x : σ → k) (s : ℕ) : Ideal R :=
  (idealOfVars σ k ^ s).comap (around x)
theorem in_thick {x : σ → k} {s : ℕ} {f : R} :
    f ∈ thick x s ↔ ∀ a, Finsupp.degree a < s → (around x f).coeff a = 0 :=
  (mem_pow_idealOfVars_iff' s _)
theorem thick_mul {x : σ → k} {s t : ℕ} {f g : R} (hf : f ∈ thick x s)
    (hg : g ∈ thick x t) : f * g ∈ thick x (s+t) := by
  change around x (f * g) ∈ idealOfVars σ k ^ (s+t)
  rw [map_mul,pow_add]
  exact Ideal.mul_mem_mul hf hg
theorem thick_one {x : σ → k} {f : R} : f ∈ thick x 1 ↔ aeval x f = 0 := by
  have he : (aeval (0 : σ → k)).comp (around x) = aeval x := by ext i; simp [around]
  have hc : (around x f).coeff 0 = aeval x f := by
    rw [← constantCoeff_eq,←eval_zero,←aeval_eq_eval]
    exact DFunLike.congr_fun he f
  rw [in_thick, ← hc]
  refine ⟨fun h => h 0 (by simp),fun h a ha => ?_⟩
  rwa [(Finsupp.degree_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha))]
theorem thick_anti (x : σ → k) {a b : ℕ} (h : a ≤ b) : thick x b ≤ thick x a :=
  fun _ hf => in_thick.mpr fun i hi => in_thick.mp hf i (hi.trans_le h)
theorem low_part (f : R) (N : ℕ) :
    ∃ g : R, g.totalDegree ≤ N ∧ f - g ∈ idealOfVars σ k ^ (N+1) := by
  let S := f.support.filter fun i => Finsupp.degree i ≤ N
  let g := ∑ i ∈ S, monomial i (f.coeff i)
  refine ⟨g,totalDegree_finsetSum_le fun i hi =>
    (totalDegree_monomial_le _ _).trans (mem_filter.mp hi).2,?_⟩
  have he : f = ∑ i ∈ f.support, monomial i (f.coeff i) := as_sum f
  have hs : S ⊆ f.support := filter_subset _ _
  rw [←sum_sdiff hs] at he
  have hfg : f - g = ∑ i ∈ f.support \ S, monomial i (f.coeff i) := sub_eq_of_eq_add he
  rw [hfg]
  apply Ideal.sum_mem
  intro i hi
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
  exact (monomial_mem_pow_idealOfVars_iff _ i (mem_support_iff.mp hm)).mpr
    (Nat.lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hm,h⟩))
theorem thick_equiv (x : σ → k) (N : ℕ) :
    Nonempty (quotientDegreeLE (⊥ : Ideal R) N ≃ₗ[k] (R ⧸ thick x (N+1))) := by
  let q := (Ideal.Quotient.mkₐ k (thick x (N+1))).comp (around (-x))
  let p := Ideal.Quotient.liftₐ (⊥ : Ideal R) q (by simp)
  let F := p.toLinearMap.domRestrict (quotientDegreeLE ⊥ N)
  have apply (g : R) (hg : g.totalDegree ≤ N) :
      F ⟨Ideal.Quotient.mk ⊥ g,mk_mem_quotientDegreeLE hg⟩ =
        Ideal.Quotient.mk _ (around (-x) g) := rfl
  refine ⟨LinearEquiv.ofBijective F ⟨?_,?_⟩⟩
  · refine (injective_iff_map_eq_zero F).mpr ?_
    rintro ⟨a,ha⟩ he
    obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp ha
    rw [apply g hg,Ideal.Quotient.eq_zero_iff_mem,in_thick] at he
    have hz : g = 0 := by
      by_contra hn
      obtain ⟨i,hi⟩ := support_nonempty.mpr hn
      have ht := he i (Nat.lt_succ_of_le ((le_totalDegree hi).trans hg))
      rw [around_around] at ht
      exact mem_support_iff.mp hi ht
    apply Subtype.ext
    change Ideal.Quotient.mk ⊥ g = 0
    rw [hz,map_zero]
  · intro a
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g,hg,he⟩ := low_part (around x f) N
    refine ⟨⟨Ideal.Quotient.mk ⊥ g,mk_mem_quotientDegreeLE hg⟩,?_⟩
    rw [apply g hg]
    symm
    rw [Ideal.Quotient.eq]
    change around x (f - around (-x) g) ∈ idealOfVars σ k ^ (N+1)
    rwa [map_sub,around_around]
variable [Finite σ]
instance thick_finite (I : Ideal R) (x : σ → k) (N : ℕ) :
    Module.Finite k (R ⧸ (I ⊔ thick x (N+1))) := by
  let F := (thick_equiv x N).some
  let _ := Module.Finite.of_surjective F.toLinearMap F.surjective
  have h : thick x (N+1) ≤ I ⊔ thick x (N+1) := le_sup_right
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ k h).toLinearMap
    (Ideal.Quotient.factor_surjective h)
def localSize (I : Ideal R) (x : σ → k) (N : ℕ) :=
  Module.finrank k (R ⧸ (I ⊔ thick x (N+1)))
def volume (I : Ideal R) (T : Finset (σ → k)) (N : ℕ) :=
  ∑ x ∈ T, localSize I x N
omit [Finite σ] in
theorem volume_bot (T : Finset (σ → k)) (N : ℕ) : volume ⊥ T N =
    T.card * affineHilbertFunction (⊥ : Ideal R) N := by
  refine sum_const_nat fun x _ => ?_
  rw [localSize,bot_sup_eq]
  exact (thick_equiv x N).some.finrank_eq.symm
end Koala73.Geometry
end
end
