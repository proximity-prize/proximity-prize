-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky020
import ProximityPrize.SubmissionLower.TwiceSky022
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasReverse71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Finite σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
theorem reverse_step (hf : NZ I f) (h : I ⊔ Ideal.span {f} ≤ J) :
    ∃ c : ℕ, ∀ m ≥ c, localSize J 0 m + localSize I 0 (m-c) ≤ localSize I 0 m := by
  obtain ⟨c,hc⟩ := hf.artin M
  refine ⟨c,fun m hm => ?_⟩
  let U := I ⊔ thick 0 (m+1)
  let V := J ⊔ thick 0 (m+1)
  let W := I ⊔ thick 0 (m-c+1)
  have huv : U ≤ V := sup_le_sup_right (le_sup_left.trans h) _
  let F := (Ideal.Quotient.factorₐ k huv).toLinearMap
  have hs : Function.Surjective F := Ideal.Quotient.factor_surjective huv
  let L := (Ideal.Quotient.mkₐ k U).toLinearMap.comp (LinearMap.mulLeft k f)
  have hi : LinearMap.range L ≤ LinearMap.ker F := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk V (f*x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_left (J.mul_mem_right _ (h (Ideal.mem_sup_right
        (Ideal.mem_span_singleton_self _)))))
  have hk : LinearMap.ker L ≤ W.restrictScalars k := by
    intro x hx
    change Ideal.Quotient.mk U (f*x) = 0 at hx
    unfold U at hx
    rw [Ideal.Quotient.eq_zero_iff_mem,thick_at_zero] at hx
    change x ∈ I ⊔ thick 0 (m-c+1)
    rw [thick_at_zero,show m-c+1 = m+1-c by omega]
    exact hc _ (by omega) x hx
  let G := (Ideal.Quotient.mkₐ k W).toLinearMap
  have hG : Function.Surjective G := Ideal.Quotient.mk_surjective
  have hg : LinearMap.ker L ≤ LinearMap.ker G := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hk hx)
  have ht : finrank k (R ⧸ W) ≤ finrank k (LinearMap.range L) := by
    rw [← L.quotKerEquivRange.finrank_eq]
    let B := (LinearMap.ker L).liftQ G hg
    have hb : Function.Surjective B := by
      intro x
      obtain ⟨a,rfl⟩ := hG x
      exact ⟨Submodule.Quotient.mk a,rfl⟩
    letI : Module.Finite k (R ⧸ LinearMap.ker L) := Module.Finite.equiv L.quotKerEquivRange.symm
    exact LinearMap.finrank_le_finrank_of_surjective (f:=B) hb
  have he := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at he
  exact (Nat.add_le_add_left (ht.trans (Submodule.finrank_mono hi)) _).trans_eq he
theorem local_nz (h : I ≤ thick 0 1) : tangent I ≠ ⊤ := by
  intro he
  have h₀ : (1:R) ∈ tangent I := by rw [he];exact Submodule.mem_top
  have h₁ : homogeneousComponent 0 (1:R) ∈ I ⊔ M ^ (0+1) := h₀ _
  rw [← thick_at_zero,sup_eq_right.mpr h,thick_one] at h₁
  simpa using h₁
theorem dim_reverse (hf : NZ I f) (h : I ⊔ Ideal.span {f} ≤ J) (hm : J ≤ thick 0 1) :
    dim (tangent J) < dim (tangent I) := by
  obtain ⟨c,hc⟩ := reverse_step hf h
  let P := affineHilbertPolynomial (tangent I)
  let Q := affineHilbertPolynomial (tangent J)
  have he : ∀ᶠ n : ℕ in atTop, Q.eval (n:ℚ) ≤
      (Polynomial.backwardDifference (c:ℚ) P).eval (n:ℚ) := by
    obtain ⟨d,hd⟩ := eventually_atTop.mp (germ_eventual I)
    filter_upwards [germ_eventual J,eventually_ge_atTop (d+c)] with n hn hh
    unfold P Q
    rw [hn,Polynomial.eval_backwardDifference,← Nat.cast_sub (by omega : c ≤ n),
      hd _ (by omega),hd _ (by omega),le_sub_iff_add_le]
    exact_mod_cast hc n (by omega)
  have ht := Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg (tangent J)) he
  have hd : Q ≠ 0 := fun hh => by
    have hpos := leadingCoeff_affineHilbertPolynomial_pos (local_nz hm)
    change 0 < Q.leadingCoeff at hpos
    simp [hh] at hpos
  have hbd : Polynomial.backwardDifference (c:ℚ) P ≠ 0 := by
    intro h₀
    have hu := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
      (le_refl Q.natDegree) (by rw [h₀];simp) he
    rw [h₀,Polynomial.coeff_zero] at hu
    exact (leadingCoeff_affineHilbertPolynomial_pos (local_nz hm)).not_ge hu
  have hp : 0 < P.natDegree := by
    by_contra! hh
    have he' := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hh)
    rw [he',Polynomial.backwardDifference_C] at hbd
    contradiction
  exact lt_of_le_of_lt ht.1 ((Polynomial.natDegree_backwardDifference_le _ _).trans_lt
    (Nat.sub_lt hp (by decide)))
theorem point_ideal (σ k : Type) [Field k] :
    thick (0 : σ → k) 1 = RingHom.ker ((aeval (0 : σ → k) : MvPolynomial σ k →ₐ[k] k)) := by
  ext f;rw [thick_one,RingHom.mem_ker]
open Algebra in
theorem point_dimension (σ k : Type) [Field k] [Finite σ] :
    dim (thick (0 : σ → k) 1) = 0 := by
  rw [point_ideal]
  let φ := (aeval (0 : σ → k) : MvPolynomial σ k →ₐ[k] k)
  let J := RingHom.ker φ
  let g := Ideal.Quotient.liftₐ J φ (fun _ h => h)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have he := trdeg_le_of_injective g hg
  rw [quotient_dimension (RingHom.ker_isPrime φ),show trdeg k k = 0 from trdeg_eq_zero] at he
  exact_mod_cast Nat.eq_zero_of_le_zero (show dim J ≤ 0 by exact_mod_cast he)
theorem tangent_dim_lower (hp : I.IsPrime) (hm : I ≤ thick 0 1) :
    dim I ≤ dim (tangent I) := by
  induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
  | h I ih =>
    rcases hm.eq_or_lt with he|hl
    · rw [he,point_dimension];exact Nat.zero_le _
    obtain ⟨f,hf,ha⟩ := SetLike.exists_of_lt hl
    have h₁ : I ⊔ Ideal.span {f} ≤ thick 0 1 :=
      sup_le hl.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf))
    have ht : (thick (0 : σ → k) 1).IsPrime := by rw [point_ideal];exact RingHom.ker_isPrime _
    obtain ⟨P,hP,hQ⟩ := Ideal.exists_minimalPrimes_le h₁
    have hi : I < P := lt_of_le_not_ge (le_sup_left.trans hP.le)
      (fun h => ha (h (hP.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
    have he : dim P + 1 = dim I := principalCut_natDegree_affineHilbertPolynomial_add_one ha hP
    have hn : NZ I f := fun _ h => (hp.mem_or_mem h).resolve_left ha
    have hh := dim_reverse hn hP.le hQ
    have hz := ih P hi hP.isPrime hQ
    omega
end Atlas71.Multi
end
end

/- AtlasGeoDim71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {σ τ K L ι : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {I : Ideal (MvPolynomial σ K)} {b : Basis ι K L}
variable {x : σ → K} {s : Finset ι} {a : ι → MvPolynomial σ K}
variable [Finite σ] [IsAlgClosed K]
variable {δ : MvPolynomial σ K →ₐ[K] L}
open Algebra
theorem lift_into (L : Type) [Field L] [Algebra K L] (v : τ → A) (g : MvPolynomial τ K) :
    aeval (fun i => original L (v i)) (original L g) = original L (aeval v g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [original]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => rw [map_mul,map_mul,hf,map_mul,map_mul];simp [original]
theorem over_inject (L : Type) [Field L] [Algebra K L] (hp : I.IsPrime)
    (v : τ → A) (h : Function.Injective ((Ideal.Quotient.mkₐ K I).comp (aeval v))) :
    Function.Injective ((Ideal.Quotient.mkₐ L (overIdeal L I)).comp
      (aeval (fun i => original L (v i)))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro g hg
  obtain ⟨s,x,rfl⟩ := expand (Module.Free.chooseBasis K L) g
  rw [AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem] at hg
  simp only [map_sum,map_mul,aeval_C,algebraMap_eq,lift_into] at hg
  have hh := (in_over (a:=fun i => aeval v (x i)) hp).mp hg
  apply sum_eq_zero
  intro i hi
  have he : x i = 0 := (map_eq_zero_iff _ h).mp (Ideal.Quotient.eq_zero_iff_mem.mpr (hh i hi))
  rw [he,map_zero,mul_zero]
theorem over_dim (L : Type) [Field L] [Algebra K L] (hp : I.IsPrime) :
    dim I ≤ dim (overIdeal L I) := by
  obtain ⟨d,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg K (A ⧸ I)
  have hd : dim I = d := by
    simpa [dim,Nat.card_fin] using
      natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
  choose v hv using fun i : Fin d => Ideal.Quotient.mk_surjective (g («X» i))
  have he : (Ideal.Quotient.mkₐ K I).comp (aeval v) = g := by
    ext i;rw [AlgHom.comp_apply,aeval_X];exact hv i
  have ht := trdeg_le_of_injective _ (over_inject L hp v (he.symm ▸ hg))
  rw [quotient_dimension (over_prime L hp)] at ht
  rw [hd]
  simpa [Cardinal.mk_fin] using ht
omit [IsAlgClosed K] in
theorem shift_dim (v : σ → K) (I : Ideal A) :
    dim (I.map (around v)) = dim I := by
  have h₁ : (I.map (around v)).comap (around v) = I :=
    I.comap_map_of_bijective _ ⟨around_injective v,fun f => ⟨_,around_around v f⟩⟩
  have he := natDegree_affineHilbertPolynomial_comap_of_surjective (around v)
    (fun f => ⟨_,around_around v f⟩) (I.map (around v))
  rw [h₁] at he
  exact he.symm
theorem displacement_ideal (I : Ideal A) (δ : A →ₐ[K] L) :
    I.map (displacement δ) = (overIdeal L I).map (around (atImage δ)) := by
  change _ = (I.map (original L)).map (around (atImage δ)).toRingHom
  rw [Ideal.map_map];rfl
theorem displacement_dim (hp : I.IsPrime) (h : I ≤ RingHom.ker δ) :
    dim I ≤ dim (tangent (I.map (displacement δ))) := by
  have hi : Function.Bijective (around (atImage δ)) :=
    ⟨around_injective _,fun f => ⟨_,around_around _ f⟩⟩
  have ht : (I.map (displacement δ)).IsPrime := by
    rw [displacement_ideal]
    letI := over_prime L hp
    exact Ideal.map_isPrime_of_equiv (AlgEquiv.ofBijective _ hi)
  have hh : I.map (displacement δ) ≤ thick 0 1 := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    rw [Ideal.mem_comap,thick_at_zero,mem_pow_idealOfVars_iff']
    intro d hd
    have he : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    rw [he,displacement_zero]
    exact h hf
  apply le_trans _ (tangent_dim_lower ht hh)
  rw [displacement_ideal,shift_dim]
  exact over_dim L hp
end Atlas71.Multi
end
end

/- AtlasBranched71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Finite σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
variable {τ : Type} [Finite τ]
local notation "S" => MvPolynomial τ k
variable {w : σ → ℕ}
open Algebra
theorem ascend_branch (φ : R →ₐ[k] S) (hf : Function.Injective φ)
    (hx : ∀ i, ∃ n : ℕ, 0 < n ∧ ∃ a ∈ thick (0 : σ → k) 1, φ a = MvPolynomial.X i ^ n)
    (hp : I.IsPrime) (hm : I ≤ thick 0 1) :
    ∃ J : Ideal S, J.IsPrime ∧ J.comap φ = I ∧ J ≤ thick 0 1 := by
  letI : Algebra R S := φ.toRingHom.toAlgebra
  have hi : Algebra.IsIntegral R S := by
    constructor
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      have he : algebraMap R S (C c) = C c := φ.commutes c
      rw [← he];exact isIntegral_algebraMap
    | add f g hf hg => exact hf.add hg
    | mul_X f i h =>
      obtain ⟨n,hn,a,_,ha⟩ := hx i
      apply h.mul
      apply IsIntegral.of_pow hn
      rw [← ha];exact isIntegral_algebraMap
  have h0 : (⊥ : Ideal S).under R ≤ I := by
    intro f h
    have he : φ f = 0 := h
    rw [(map_eq_zero_iff φ hf).mp he]
    exact I.zero_mem
  obtain ⟨J,_,hj,hj'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal S) h0
  have hO : (thick (0 : σ → k) 1).IsPrime := by
    rw [point_ideal];exact RingHom.ker_isPrime _
  obtain ⟨Q,hQ,hq,hu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (thick (0 : σ → k) 1) J (hj'.le.trans hm)
  have he : thick (0 : τ → k) 1 ≤ Q := by
    rw [thick_at_zero,pow_one,idealOfVars]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨n,hn,a,ha,hx⟩ := hx i
    apply hq.mem_of_pow_mem (n:=n)
    rw [← hx]
    exact show a ∈ Q.under R from hu.ge ha
  have hh : (thick (0 : τ → k) 1).IsPrime := by
    rw [point_ideal];exact RingHom.ker_isPrime _
  have ht := prime_eq_of_dim hh hq.ne_top he (by rw [point_dimension];exact Nat.zero_le _)
  exact ⟨J,hj,hj',hQ.trans ht.ge⟩
theorem tangent_mono (h : I ≤ J) : tangent I ≤ tangent J :=
  fun _ hf n => sup_le_sup_right h _ (hf n)
theorem dim_pullback (φ : R →ₐ[k] S) {J : Ideal (MvPolynomial τ k)} (hj : J.IsPrime) :
    dim (J.comap φ) ≤ dim J := by
  have ht := trdeg_le_of_injective (Ideal.quotientMapₐ J φ le_rfl) Ideal.quotientMap_injective
  rw [quotient_dimension (hj.comap φ),quotient_dimension hj] at ht
  exact_mod_cast ht
theorem spread_dimension [Fintype σ] (hw : ∀ i, 0 < w i) (hp : I.IsPrime)
    (hm : I ≤ thick 0 1) :
    dim I ≤ dim (tangent (I.map (spread w k))) := by
  have hi : Function.Injective (spread w k) := by
    intro f g h
    ext d
    rw [← spread_read hw f d,h,spread_read hw]
  have hx : ∀ i, ∃ n : ℕ, 0 < n ∧ ∃ a ∈ thick (0 : σ → k) 1, spread w k a = MvPolynomial.X i ^ n :=
    fun i => ⟨w i,hw i,MvPolynomial.X i,by rw [thick_one,aeval_X];rfl,aeval_X _ _⟩
  obtain ⟨J,hj,he,hq⟩ := ascend_branch _ hi hx hp hm
  have h := dim_pullback (spread w k) hj
  rw [he] at h
  exact h.trans ((tangent_dim_lower hj hq).trans
    (dim_anti (tangent_mono (Ideal.map_le_iff_le_comap.mpr he.ge))))
end Atlas71.Multi
end
end

/- AtlasWeighted71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {σ τ K L ι : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {I : Ideal (MvPolynomial σ K)} {b : Basis ι K L}
variable {x : σ → K} {s : Finset ι} {a : ι → MvPolynomial σ K}
variable [Fintype σ] [IsAlgClosed K]
variable {δ : MvPolynomial σ K →ₐ[K] L}
open Algebra
variable {w : σ → ℕ} {s' : Finset σ}
theorem shift_prime (hp : I.IsPrime) (δ : A →ₐ[K] L) :
    (I.map (displacement δ)).IsPrime := by
  have hi : Function.Bijective (around (atImage δ)) :=
    ⟨around_injective _,fun f => ⟨_,around_around _ f⟩⟩
  rw [displacement_ideal]
  letI := over_prime L hp
  exact Ideal.map_isPrime_of_equiv (AlgEquiv.ofBijective _ hi)
theorem shift_mem (h : I ≤ RingHom.ker δ) :
    I.map (displacement δ) ≤ thick 0 1 := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  rw [Ideal.mem_comap,thick_at_zero,mem_pow_idealOfVars_iff']
  intro d hd
  have he : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
  rw [he,displacement_zero]
  exact h hf
theorem weighted_image (δ : A →ₐ[K] L) (w : σ → ℕ) (I : Ideal A) :
    I.map (branch δ w) = (I.map (displacement δ)).map (spread w L) := by
  change _ = (I.map (displacement δ)).map (spread w L).toRingHom
  rw [Ideal.map_map];rfl
theorem weighted_dim (hw : ∀ i, 0 < w i) (hp : I.IsPrime) (h : I ≤ RingHom.ker δ) :
    dim I ≤ dim (tangent (I.map (branch δ w))) := by
  rw [weighted_image]
  apply le_trans _ (spread_dimension hw (shift_prime hp δ) (shift_mem h))
  rw [displacement_ideal,shift_dim]
  exact over_dim L hp
theorem Solves.rank (hw : ∀ i, 0 < w i) (h : Solves δ w s') :
    dim (RingHom.ker δ) ≤ s'.card :=
  (weighted_dim hw (RingHom.ker_isPrime δ) le_rfl).trans (local_cmp _ (h.limit hw)).1
theorem Solves.prune (hw : ∀ i, 0 < w i) (h : Solves δ w s') {i : σ}
    {f : MvPolynomial σ K} (hf : f ∈ RingHom.ker δ) (hi : pderiv i f ∉ RingHom.ker δ)
    (ht : ∀ j ∉ s', pderiv j f ∈ RingHom.ker δ) :
    Solves δ w (s'.erase i) := by
  intro Q hq hm hz
  apply h Q hq hm
  intro j hj
  by_cases he : j = i
  · subst j
    refine solve_scale (show δ (pderiv i f) ≠ 0 from hi)
      (sum_component (mem_univ i) (slope_in hw hf hq hm) ?_)
    intro k _ hk
    by_cases hv : k ∈ s'
    · exact Q.mul_mem_left _ (hz k (mem_erase.mpr ⟨hk,hv⟩))
    · have he : δ (pderiv k f) = 0 := ht k hv
      simp [he]
  exact hz _ (mem_erase.mpr ⟨he,hj⟩)
theorem Solves.rigid (hw : ∀ i, 0 < w i) (h : Solves δ w s')
    (hd : s'.card = dim (RingHom.ker δ)) {f : MvPolynomial σ K}
    (hf : f ∈ RingHom.ker δ) (ht : ∀ j ∉ s', pderiv j f ∈ RingHom.ker δ) :
    ∀ i, pderiv i f ∈ RingHom.ker δ := by
  intro i
  by_cases hi : i ∈ s'
  · by_contra hn
    have hu := (h.prune hw hf hn ht).rank hw
    rw [← hd] at hu
    exact (card_lt_card (erase_ssubset hi)).not_ge hu
  exact ht i hi
end Atlas71.Multi
end
end

/- AtlasStable71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable  {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable {i j : σ}
def Stable (I : Ideal A) (j : σ) (f : A) (n : ℕ) :=
  ∀ a ≤ n, ((pderiv j)^[a]) f ∈ I
omit [Fintype σ] in
theorem Stable.zero (I : Ideal A) (j : σ) (n : ℕ) : Stable I j 0 n := by
  intro a _
  have he : ((pderiv j)^[a]) (0:A) = 0 := by
    induction a with
    | zero => rfl
    | succ a ih => rw [Function.iterate_succ_apply',ih (by omega),map_zero]
  rw [he];exact I.zero_mem
omit [Fintype σ] in
theorem Stable.mem (h : Stable I j f n) : f ∈ I :=
  h 0 (Nat.zero_le _)
omit [Fintype σ] in
theorem Stable.step (h : Stable I j f (n+1)) : Stable I j (pderiv j f) n :=
  fun a ha => (Function.iterate_succ_apply (pderiv j) a f) ▸ h (a+1) (by omega)
omit [Fintype σ] in
theorem Stable.trunc (h : Stable I j f (n+1)) : Stable I j f n :=
  fun a ha => h a (by omega)
omit [Fintype σ] in
theorem Stable.cons (hf : f ∈ I) (h : Stable I j (pderiv j f) n) : Stable I j f (n+1) := by
  intro a ha
  cases a with
  | zero => exact hf
  | succ a => rw [Function.iterate_succ_apply];exact h a (by omega)
theorem rigid_step [IsAlgClosed K] (hp : I.IsPrime)
    (hs : letI := hp; Solves (geomPoint I) N.w u)
    (hd : u.card = dim I) (hw : ∀ k ∉ u, N.w k ≤ c)
    (hf : f ≠ 0) (ht : c*n < van N I f) : Stable I j f n := by
  let := hp
  induction n generalizing f with
  | zero =>
    intro a ha
    rw [show a = 0 by omega]
    exact (van_pos N hp hf).mp (by omega)
  | succ n ih =>
    have hv : Stable I j f n := ih hf (by rw [Nat.mul_succ] at ht;omega)
    have ht' (k : σ) (hk : k ∉ u) : Stable I j (pderiv k f) n := by
      by_cases he : pderiv k f = 0
      · rw [he]; exact Stable.zero _ _ _
      have hl := van_partial N hp hf he
      have hx := hw k hk
      rw [Nat.mul_succ] at ht
      exact ih he (by omega)
    intro a ha
    by_cases hl : a ≤ n
    · exact hv _ hl
    have hx (k : σ) (hk : k ∉ u) : pderiv k ((pderiv j)^[n] f) ∈ RingHom.ker (geomPoint I) := by
      rw [ker_geomPoint,((commute_pderiv k j).iterate_right n) f]
      exact ht' k hk _ le_rfl
    rw [show a = n+1 by omega,Function.iterate_succ_apply',← ker_geomPoint I]
    exact hs.rigid N.bound (by rw [ker_geomPoint];exact hd)
      (by rw [ker_geomPoint];exact hv n le_rfl) hx j
omit [Fintype σ] in
theorem Stable.sub (hf : Stable I j f n) (hg : Stable I j g n) :
    Stable I j (f-g) n := by
  induction n generalizing f g with
  | zero =>
    intro a ha
    rw [show a = 0 by omega]
    exact I.sub_mem hf.mem hg.mem
  | succ n ih =>
    apply Stable.cons (I.sub_mem hf.mem hg.mem)
    rw [map_sub]; exact ih hf.step hg.step
omit [Fintype σ] in
theorem Stable.mul (hf : Stable I j f n) (g : A) : Stable I j (g*f) n := by
  induction n generalizing f g with
  | zero =>
    intro a ha
    rw [show a = 0 by omega]
    exact I.mul_mem_left g hf.mem
  | succ n ih =>
    apply Stable.cons (I.mul_mem_left g hf.mem)
    rw [pderiv_mul]
    have ht : Stable I j (-(pderiv j g * f)) n := by
      simpa using ih hf.trunc (-(pderiv j g))
    have hx := (ih hf.step g).sub ht
    simpa [add_comm,mul_comm] using hx
end Atlas71.Multi
end
end

/- AtlasPolar71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable {N : Net K σ}
variable  {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable {i j : σ}
theorem smaller_var (hd : degreeOf j f ≤ n + 1) : degreeOf j (pderiv j f) ≤ n := by
  apply degreeOf_le_iff.mpr
  intro a ha
  have hu := degreeOf_le_iff.mp hd _ (support_partial ha)
  rw [Finsupp.add_apply,Finsupp.single_eq_same] at hu
  exact Nat.le_of_succ_le_succ hu
theorem x_partial (j : σ) (f : A) (a : σ →₀ ℕ) :
    («X» j * pderiv j f).coeff a = f.coeff a * (a j : K) := by
  rw [coeff_X_mul']
  split
  next h =>
    have hp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
    rw [coeff_pderiv,tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hp),← Nat.cast_add_one]
    rw [Finsupp.tsub_apply,Finsupp.single_eq_same,Nat.sub_add_cancel hp]
  next h =>
    rw [not_iff_not.mpr Finsupp.mem_support_iff,not_ne_iff] at h
    simp [h]
theorem trim_var (hd : degreeOf j f ≤ n + 1) :
    degreeOf j (C ((n+1:ℕ):K) * f - «X» j * pderiv j f) ≤ n := by
  apply degreeOf_le_iff.mpr
  intro a ha
  by_contra! h
  rw [mem_support_iff,coeff_sub,coeff_C_mul,x_partial] at ha
  have hx : f.coeff a ≠ 0 := by intro h₁; simp [h₁] at ha
  have he := le_antisymm (degreeOf_le_iff.mp hd a (mem_support_iff.mpr hx)) h
  exact ha (by rw [he,mul_comm,sub_self])
def Polar (I : Ideal A) (j : σ) (z : A) :=
  ∀ f ∈ I, degreeOf j f = 0 → z ∣ f
variable {z : MvPolynomial σ K}
theorem Polar.extract [CharP K p] (hz : Polar I j z) (hd : degreeOf j f ≤ n)
    (hn : n < p) (hs : Stable I j f n) : z ∣ f := by
  induction n generalizing f with
  | zero => exact hz f hs.mem (Nat.eq_zero_of_le_zero hd)
  | succ n ih =>
    have ha := ih (smaller_var hd) (by omega) hs.step
    have hb := ih (trim_var hd) (by omega) ((hs.trunc.mul _).sub (hs.step.mul _))
    have hc : z ∣ C ((n+1:ℕ):K) * f := by
      simpa using dvd_add hb (dvd_mul_of_dvd_right ha («X» j))
    have h₀ : ((n+1:ℕ):K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K p]
      exact fun h => hn.not_ge (Nat.le_of_dvd (Nat.succ_pos _) h)
    have hu := dvd_mul_of_dvd_right hc (C ((n+1:ℕ):K)⁻¹)
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ h₀,map_one,one_mul] at hu
theorem var_dvd (j : σ) (h : f ∣ g) (h₀ : g ≠ 0) : degreeOf j f ≤ degreeOf j g := by
  obtain ⟨k,rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)]
  exact Nat.le_add_right _ _
theorem deriv_degree (j i : σ) (f : A) : degreeOf j (pderiv i f) ≤ degreeOf j f := by
  apply degreeOf_le_iff.mpr
  intro a ha
  have hh := degreeOf_le_iff.mp (le_refl (degreeOf j f)) _ (support_partial ha)
  exact (Nat.le_add_right _ ((Finsupp.single i (1:ℕ)) j)).trans (by rw [Finsupp.add_apply] at hh;exact hh)
theorem Polar.bound [Fintype σ] [CharP K p] [IsAlgClosed K] (hp : I.IsPrime)
    (hs : letI := hp; Solves (geomPoint I) N.w u)
    (hd : u.card = dim I) (hw : ∀ k ∉ u, N.w k ≤ c) (hf : Prime f) (ha : pderiv i f ≠ 0)
    (hz : Polar I j z) (hz' : degreeOf j z = 0) (hu : ¬ IsUnit z)
    (hv : degreeOf j f < p) : van N I f ≤ c * max (degreeOf j f) 1 := by
  by_contra! ht
  have ht' : c * degreeOf j f < van N I f :=
    (Nat.mul_le_mul_left _ (le_max_left _ _)).trans_lt ht
  have h₁ := hz.extract le_rfl hv (rigid_step hp hs hd hw hf.ne_zero ht')
  have h₂ := ((hf.irreducible.dvd_iff.mp h₁).resolve_left hu).dvd
  have h₀ : z ≠ 0 := ne_zero_of_dvd_ne_zero hf.ne_zero h₁
  have he := var_dvd j h₂ h₀
  rw [hz'] at he
  have h₃ : pderiv i f ∈ I := rigid_step (j:=i) hp hs hd hw hf.ne_zero
    ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans_lt ht) 1 le_rfl
  have h₄ := hz _ h₃ (Nat.eq_zero_of_le_zero ((deriv_degree j i f).trans he))
  exact (partial_smaller ha).not_ge (totalDegree_le_of_dvd_of_isDomain (h₂.trans h₄) ha)
end Atlas71.Multi
end
end

/- AtlasPrimeView71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {K ι σ : Type} [Field K] [Fintype ι]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
variable {f : MvPolynomial σ K} {g : MvPolynomial ι K} {v : ι → σ}
theorem prime_incident (hp : J.IsPrime) (hf : f ≠ 0) (h : f ∈ J) :
    ∃ p ∈ J, Prime p ∧ p ∣ f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ a ha => exact False.elim (hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h ha))
  | h₃ a p ha hp' ih =>
    rcases hp.mem_or_mem h with h|h
    · exact ⟨p,h,hp',dvd_mul_right _ _⟩
    obtain ⟨x,hx,hx',hd⟩ := ih ha h
    exact ⟨x,hx,hx',dvd_mul_of_dvd_right hd p⟩
theorem pull_factor (hv : Function.Injective v) (h : f ∣ rename v g) (hg : g ≠ 0) :
    ∃ p : R, rename v p = f := by
  apply exists_rename_eq_of_vars_subset_range f v hv
  intro i hi
  have hh : degreeOf i (rename v g) ≠ 0 := by
    have h₁ := var_dvd i h ((map_ne_zero_iff _ (rename_injective v hv)).mpr hg)
    exact (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)).trans_le h₁ |>.ne'
  obtain ⟨j,_,he⟩ := mem_vars_rename v g (mem_vars_iff_degreeOf_ne_zero.mpr hh)
  exact ⟨j,he⟩
theorem pull_span [Nonempty ι] (hv : Function.Injective v) (g : R) :
    (Ideal.span {rename v g}).comap (rename v : R →ₐ[K] S) = Ideal.span {g} := by
  let φ : S →ₐ[K] R := rename (Function.invFun v)
  have h (x : R) : φ (rename v x) = x := by
    rw [show φ = rename (Function.invFun v) from rfl,rename_rename,
      (Function.leftInverse_invFun hv).comp_eq_id,rename_id_apply]
  ext x
  rw [Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  exact ⟨fun hh => by simpa only [h] using map_dvd φ hh,map_dvd _⟩
theorem prime_view [Infinite K] [Nonempty ι] (hp : J.IsPrime) (hv : Function.Injective v)
    (hd : dim (J.comap (rename v : R →ₐ[K] S)) + 1 = Fintype.card ι) :
    ∃ g : R, Prime (rename v g) ∧ J.comap (rename v : R →ₐ[K] S) = Ideal.span {g} := by
  let I := J.comap (rename v : R →ₐ[K] S)
  have hh : I ≠ ⊥ := by
    intro h
    change dim I+1 = _ at hd
    rw [h,dim_zero_ideal] at hd;omega
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  obtain ⟨f,hf,hp',h⟩ := prime_incident hp ((map_ne_zero_iff _ (rename_injective v hv)).mpr hx') hx
  obtain ⟨g,rfl⟩ := pull_factor hv h hx'
  have pg := (Ideal.isPrime_span_singleton_of_prime hp').comap (rename v : R →ₐ[K] S)
  rw [pull_span hv] at pg
  have h₀ : g ≠ 0 := fun h => hp'.ne_zero (by simp [h])
  have h₁ : dim (Ideal.span {g}) ≤ dim I := by
    have ht := (NZ.bot h₀).cut_dim (n:=dim I) (by rw [dim_zero_ideal];exact hd.ge)
    rwa [bot_sup_eq] at ht
  exact ⟨g,hp',(prime_eq_of_dim pg (hp.comap _).ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)) h₁).symm⟩
end Atlas71.Multi
end
end

/- AtlasPlaneRead71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
local notation "P4" => MvPolynomial (Fin 4) Ω
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable {f : MvPolynomial (Fin 4) Ω}
theorem planeVar_inj : Function.Injective planeVar := Fin.succAbove_right_injective
theorem plane_pre (hf : degreeOf 2 F = 0) : ∃ f, π f = F := by
  apply exists_rename_eq_of_vars_subset_range _ _ planeVar_inj
  intro i hi
  exact Fin.exists_succAbove_eq (by rintro rfl;exact (mem_vars_iff_degreeOf_ne_zero.mp hi) hf)
theorem plane_free (f : P4) : degreeOf 2 (π f) = 0 := by
  by_contra h
  obtain ⟨i,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  exact Fin.succAbove_ne _ _ he
theorem plane_x (f : P4) : planeX (π f) = tops f 0 := by
  rw [planeX,wt,support_rename_of_injective planeVar_inj,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro a ha
  have hh : Finsupp.mapDomain planeVar a 2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mp (plane_free f).le
    rw [support_rename_of_injective planeVar_inj]
    exact Finset.mem_image_of_mem _ ha
  change Finsupp.mapDomain planeVar a (planeVar 0) + Finsupp.mapDomain planeVar a (planeVar 1) +
    Finsupp.mapDomain planeVar a 2 = _
  rw [Finsupp.mapDomain_apply_of_injective planeVar_inj,Finsupp.mapDomain_apply_of_injective
    planeVar_inj,hh,add_zero]
  simp [trapWeight]
theorem top_var (i : Fin 4) (hi : i ≠ 0) (f : P4) :
    tops f i = degreeOf (planeVar i) (π f) := by
  rw [degreeOf_rename_of_injective planeVar_inj]
  apply le_antisymm
  · refine Finset.sup_le (fun a ha => ?_)
    simpa [trapWeight,hi] using degreeOf_le_iff.mp (le_refl (degreeOf i f)) a ha
  · apply degreeOf_le_iff.mpr
    intro a ha
    exact (show a i = trapWeight i a from by simp [trapWeight,hi]).le.trans
      (Finset.le_sup (f:=trapWeight i) ha)
theorem plane_test (he : planeIdeal P = Ideal.span {f}) (Q : R) (hq : degreeOf 2 Q = 0) :
    Q ∈ P ↔ π f ∣ Q := by
  obtain ⟨g,rfl⟩ := plane_pre hq
  change g ∈ planeIdeal P ↔ _
  rw [he,← pull_span planeVar_inj f,Ideal.mem_comap,Ideal.mem_span_singleton]
theorem trap_carry (i : Fin 4) (hi : i ≠ 1) :
    carry π (trapDirs Ω i) = varied Ω (MvPolynomial.X (planeVar i) : R) := by
  have he : trapezoid (unitAt i) = cubeSet (unitAt i) := by
    ext a
    simp only [trapezoid,cubeSet,Set.mem_setOf_eq]
    have hz : unitAt i 1 = 0 := by simp [unitAt,Ne.symm hi]
    constructor
    · rintro ⟨hu,hv,hs,ht⟩ k
      rw [hz] at hu
      have h0 : a 0 ≤ unitAt i 0 := by omega
      fin_cases k <;> first | exact h0 | exact hv | exact hs | exact ht
    · intro h
      exact ⟨add_le_add (h 0) (h 1),h 1,h 2,h 3⟩
  have hh : trapDirs Ω i = cubeDirs Ω i := by rw [trapDirs,trap,he];rfl
  rw [hh,cube_unit,carry,Submodule.map_span,varied]
  simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,rename_X]
theorem seed_wt (i : Fin 2) (F : R) : wt (seedF slots i) F = degreeOf (seedSlot slots i) F := by
  apply le_antisymm
  · exact Finset.sup_le (fun a ha => degreeOf_le_iff.mp le_rfl a ha)
  · exact degreeOf_le_iff.mpr (fun a ha => Finset.le_sup (f:=seedF slots i) ha)
theorem plane_uv_mem {d : ℕ} (F : R) :
    F ∈ frame d 1 ↔ planeX F ≤ d ∧ degreeOf 1 F ≤ 1 ∧ degreeOf 2 F = 0 ∧
      degreeOf 3 F ≤ 0 ∧ degreeOf 4 F ≤ 0 := by
  rw [frame,box_mem]
  have ht : wt (idxF slots) F ≤ 1 ↔ degreeOf 1 F ≤ 1 ∧ degreeOf 2 F = 0 := by
    constructor
    · intro hh
      have hu (a : Fin 5 →₀ ℕ) (ha : a ∈ F.support) : a 1 + 2*a 2 ≤ 1 :=
        (Finset.le_sup (f:=idxF slots) ha).trans hh
      exact ⟨degreeOf_le_iff.mpr (fun a ha => by have := hu a ha;omega),
        Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun a ha => by have := hu a ha;omega))⟩
    · rintro ⟨ha,hb⟩
      apply Finset.sup_le
      intro a hx
      change a 1 + 2*a 2 ≤ 1
      have hh := degreeOf_le_iff.mp ha a hx
      have hg := degreeOf_le_iff.mp hb.le a hx
      omega
  simp only [ht,seed_wt,Fin.forall_fin_two,and_assoc]
  rfl
theorem trap_uv : carry π (trapDirs Ω 1) = frame 1 1 := by
  have hh (f : P4) : f ∈ trapDirs Ω 1 ↔ π f ∈ frame 1 1 := by
    rw [trapDirs,trap_mem,plane_uv_mem,plane_x,top_var 1 (by decide),top_var 2 (by decide),
      top_var 3 (by decide),plane_free]
    simp only [unitAt,↓reduceIte,zero_add,ne_eq,Fin.reduceEq,true_and]
    rfl
  ext F
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (hh f).mp hf
  · intro hf
    obtain ⟨f,rfl⟩ := plane_pre ((plane_uv_mem F).mp hf).2.2.1
    exact ⟨f,(hh f).mpr hf,rfl⟩
end Iris71.Geo
end
end

/- AtlasPlane71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
local notation "P4" => MvPolynomial (Fin 4) Ω
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable {f : MvPolynomial (Fin 4) Ω}
theorem plane_law (hp : P.IsPrime) (hd : dim P = 3) (hq : dim (planeIdeal P) = 3) :
    ∃ F d, PlaneLaw P F d := by
  obtain ⟨f,hf,he⟩ := prime_view hp planeVar_inj (show dim (planeIdeal P)+1 =
    Fintype.card (Fin 4) by rw [hq,Fintype.card_fin])
  have h₀ : f ≠ 0 := fun h => hf.ne_zero (by simp [h])
  obtain ⟨d,hd',hu⟩ := projection_degree hp π (hd.trans hq.symm)
  have hr (l : List (Fin 4)) (hl : l.length = 3) (j : Fin 4)
      (hs : ∀ k, steps l (trapCost (tops f)) k = 2*tops f j) :
      mixed P (l.map (carry π ∘ trapDirs Ω)) = (d:ℚ)*tops f j := by
    have hg : ProperList (l.map (trapDirs Ω)) := by
      intro A hA
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
      exact (trap_valid Ω).1 i
    have ht := hu _ hg (by rw [List.length_map,hl];exact hq.le)
    rw [List.map_map,he,trap_symbol _ h₀ hl _ hs] at ht
    exact ht
  have ht0 : (carry π ∘ trapDirs Ω) 0 = varied Ω (MvPolynomial.X 0 : R) := trap_carry 0 (by decide)
  have ht1 : (carry π ∘ trapDirs Ω) 1 = frame 1 1 := trap_uv
  have ht2 : (carry π ∘ trapDirs Ω) 2 = S := (trap_carry 2 (by decide)).trans S_varied.symm
  have ht3 : (carry π ∘ trapDirs Ω) 3 = T := (trap_carry 3 (by decide)).trans T_varied.symm
  refine ⟨π f,d,hf.irreducible,plane_free f,plane_test he,hd',?_,?_,?_,?_⟩
  · have h := hr [0,2,3] rfl 1 (trap_step1 _)
    simp only [List.map_cons,List.map_nil,ht0,ht2,ht3,top_var 1 (by decide)] at h
    exact h
  · have h := hr [1,2,3] rfl 0 (trap_step0 _)
    simp only [List.map_cons,List.map_nil,ht1,ht2,ht3,← plane_x] at h
    exact h
  · have h := hr [1,1,2] rfl 3 (trap_step3 _)
    simp only [List.map_cons,List.map_nil,ht1,ht2,top_var 3 (by decide)] at h
    exact h
  · have h := hr [1,1,3] rfl 2 (trap_step2 _)
    simp only [List.map_cons,List.map_nil,ht1,ht3,top_var 2 (by decide)] at h
    exact h
theorem PlaneLaw.polar (q : PlaneLaw P F d) : Polar P 2 F :=
  fun Q hQ hd => (q.test Q hd).mp hQ
end Iris71.Geo
end
end

/- AtlasWidth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
local notation "P4" => MvPolynomial (Fin 4) Ω
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable {f : MvPolynomial (Fin 4) Ω}
theorem trap_width2 (e d : G (Fin 4)) : steps [0,1,3] (trapCost e) d = 2*e 2 := by
  simp [steps,step,trapCost,trapSize,unitAt]
  ring
theorem trap_width3 (e d : G (Fin 4)) : steps [0,1,2] (trapCost e) d = 2*e 3 := by
  simp [steps,step,trapCost,trapSize,unitAt]
  ring
def axisU := varied Ω (MvPolynomial.X 0 : R)
theorem plane_widths (hp : P.IsPrime) (hd : dim P = 3) (hq : dim (planeIdeal P) = 3) :
    mixed P [axisU,frame 1 1,S] = mixed P [frame 1 1,frame 1 1,S] ∧
    mixed P [axisU,frame 1 1,T] = mixed P [frame 1 1,frame 1 1,T] := by
  obtain ⟨f,hf,he⟩ := prime_view hp planeVar_inj (show dim (planeIdeal P)+1 =
    Fintype.card (Fin 4) by rw [hq,Fintype.card_fin])
  have h₀ : f ≠ 0 := fun h => hf.ne_zero (by simp [h])
  obtain ⟨d,hd',hu⟩ := projection_degree hp π (hd.trans hq.symm)
  have hr (l : List (Fin 4)) (hl : l.length = 3) (j : Fin 4)
      (hs : ∀ k, steps l (trapCost (tops f)) k = 2*tops f j) :
      mixed P (l.map (carry π ∘ trapDirs Ω)) = (d:ℚ)*tops f j := by
    have hg : ProperList (l.map (trapDirs Ω)) := by
      intro A hA
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
      exact (trap_valid Ω).1 i
    have ht := hu _ hg (by rw [List.length_map,hl];exact hq.le)
    rw [List.map_map,he,trap_symbol _ h₀ hl _ hs] at ht
    exact ht
  have ht0 : (carry π ∘ trapDirs Ω) 0 = varied Ω (MvPolynomial.X 0 : R) := trap_carry 0 (by decide)
  have ht1 : (carry π ∘ trapDirs Ω) 1 = frame 1 1 := trap_uv
  have ht2 : (carry π ∘ trapDirs Ω) 2 = S := (trap_carry 2 (by decide)).trans S_varied.symm
  have ht3 : (carry π ∘ trapDirs Ω) 3 = T := (trap_carry 3 (by decide)).trans T_varied.symm
  constructor
  · have ha := hr [0,1,2] rfl 3 (trap_width3 _)
    have hb := hr [1,1,2] rfl 3 (trap_step3 _)
    have hx := ha.trans hb.symm
    simp only [List.map_cons,List.map_nil,ht0,ht1,ht2] at hx
    exact hx
  · have ha := hr [0,1,3] rfl 2 (trap_width2 _)
    have hb := hr [1,1,3] rfl 2 (trap_step2 _)
    have hx := ha.trans hb.symm
    simp only [List.map_cons,List.map_nil,ht0,ht1,ht3] at hx
    exact hx
theorem axisU_good : Good axisU := varied_good _
theorem axisU_in : axisU ≤ frame 1 0 := by
  apply Submodule.span_le.mpr
  rintro x (rfl|hx)
  · exact (frame_good 1 0).1
  · obtain rfl : x = MvPolynomial.X 0 := hx
    simpa using frame_mem (a:=1) (b:=0) (c:=0) (d:=1) (w:=0) (by decide) (by decide)
theorem axisU_cap (m : ℕ) : axisU^m ≤ frame 1 0^m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (mul_le_mul_left ih axisU).trans (mul_le_mul_right axisU_in _)
set_option backward.isDefEq.respectTransparency true in
theorem axis_slab_gen (r s : ℕ) (hr : r+s ≤ 88024) (hs : s ≤ 28896) :
    axisU^r * frame 1 1^s ≤ «Y» := by
  apply Submodule.mul_le.mpr
  intro f hf g hg
  have h₀ : f ∈ frame 1 0^r := axisU_cap r hf
  have h₁ := box_pow slots (m:=r) (D:=1) (w:=0) (A:=![0,0]) h₀
  have h₂ := box_pow slots (m:=s) (D:=1) (w:=1) (A:=![0,0]) hg
  have h₃ := box_mul slots h₁ h₂
  exact box_incl slots (D':=88024) (w':=28896) (A':=![0,0]) (by simpa using hr)
    (by simpa using hs) (by intro i;fin_cases i <;> simp) h₃
theorem axis_mix_gen (r s : ℕ) (hr : r+s ≤ 88024) (hs : s ≤ 28896)
    {l : List System} (hl : ProperList l) (hd : dim P ≤ l.length+1) :
    r * mixed P (axisU::l) + s * mixed P (frame 1 1::l) ≤ mixed P («Y»::l) := by
  have hh := mixed_mono hl hd ((axisU_good.pow r).mul ((frame_good 1 1).pow s))
    (frame_good 88024 28896) (axis_slab_gen r s hr hs)
  rw [mixed_mul hl hd (axisU_good.pow r) ((frame_good 1 1).pow s),mixed_pow hl hd axisU_good,
    mixed_pow hl hd (frame_good 1 1)] at hh
  exact hh
theorem axis_mix {l : List System} (hl : ProperList l) (hd : dim P ≤ l.length+1) :
    59128 * mixed P (axisU::l) + 28896 * mixed P (frame 1 1::l) ≤ mixed P («Y»::l) := by
  simpa only [Nat.cast_ofNat] using axis_mix_gen 59128 28896 (by decide) (by decide) hl hd
end Iris71.Geo
end
end

/- AtlasPlaneBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
open Iris71.Dual (θ)
variable {D D' D₀ : System}
theorem three_swap (hd : dim P = 3) (hD : Good D) (hD' : Good D') (hZ : Good D₀) :
    mixed P [D,D',D₀] = mixed P [D',D,D₀] := by
  have h : ProperList [D,D',D₀] := by
    simp only [ProperList,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl) <;> assumption
  exact mixed_perm h (by simp [hd]) (List.Perm.swap _ _ _)
theorem axis_bilinear (hd : dim P = 3) (hZ : Good D₀)
    (hw : mixed P [axisU,frame 1 1,D₀] = mixed P [frame 1 1,frame 1 1,D₀]) :
    (2*θ-θ^2)*mixed P [frame 1 1,frame 1 1,D₀] ≤
      mixed P [«Y»,«Y»,D₀] / 88024^2 := by
  have hD : Good «Y» := frame_good 88024 28896
  have hU := axisU_good
  have hV := frame_good 1 1
  have ht : ProperList [D₀] := by simp [ProperList,hZ]
  have hl {W : System} (h : Good W) := axis_mix (ht.cons h) (P:=P) (by simp [hd])
  have hu := hl hU
  have hv := hl hV
  have hy := hl hD
  rw [three_swap hd hV hU hZ,hw] at hu
  rw [hw] at hv
  rw [three_swap hd hU hD hZ,three_swap hd hV hD hZ] at hy
  have hh := mixed_nonneg ((ht.cons hU).cons hU) (I:=P) (by simp [hd])
  unfold θ
  linarith only [hu,hv,hy,hh]
theorem PlaneLaw.lowerG (q : PlaneLaw P F d) (hd : dim P = 3) :
    (d:ℚ)*(θ*planeX F + (1-θ)*planeY F) ≤ degreeG P := by
  have ht : ProperList [S,T] := by
    have hs : Good S := box_good ..
    have ht : Good T := box_good ..
    simp [ProperList,hs,ht]
  have hl := axis_mix ht (P:=P) (by simp [hd])
  rw [axisU,q.value,q.total] at hl
  unfold θ degreeG
  linarith only [hl]
theorem PlaneLaw.lowerI (q : PlaneLaw P F d) (hp : P.IsPrime) (hd : dim P = 3)
    (hq : dim (planeIdeal P) = 3) :
    (2*θ-θ^2)*((d:ℚ)*planeB F) ≤ degreeI P := by
  rw [← q.first]
  exact axis_bilinear hd (show Good S from box_good ..) (plane_widths hp hd hq).1
theorem PlaneLaw.lowerJ (q : PlaneLaw P F d) (hp : P.IsPrime) (hd : dim P = 3)
    (hq : dim (planeIdeal P) = 3) :
    (2*θ-θ^2)*((d:ℚ)*planeA F) ≤ degreeJ P := by
  rw [← q.second]
  exact axis_bilinear hd (show Good T from box_good ..) (plane_widths hp hd hq).2
end Iris71.Geo
end
end

/- IrisPlaneBivar -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Plane
open Polynomial
open scoped Polynomial.Bivariate
variable {k : Type} [Field k]
abbrev Triple (k : Type) [Field k] := MvPolynomial (Fin 3) k
def insertUV (k : Type) [Field k] : k[X][Y] →ₐ[k] Triple k :=
  aevalAeval (MvPolynomial.X 0) (MvPolynomial.X 1)
def takeUV (k : Type) [Field k] : Triple k →ₐ[k] k[X][Y] :=
  MvPolynomial.aeval ![Polynomial.C (Polynomial.X : Polynomial k),(Polynomial.X : Polynomial (Polynomial k)),0]
theorem take_insert (P : k[X][Y]) : takeUV k (insertUV k P) = P := by
  have h : (takeUV k).comp (insertUV k) = AlgHom.id k _ := by
    apply (aevalAevalEquiv k k[X][Y]).symm.injective
    simp only [aevalAevalEquiv_symm_apply,AlgHom.comp_apply,AlgHom.id_apply,insertUV,
      aevalAeval_X,aevalAeval_Y,takeUV,MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun h P
theorem insert_take {F : Triple k} (hw : MvPolynomial.degreeOf 2 F = 0) :
    insertUV k (takeUV k F) = F := by
  let g := (insertUV k).comp (takeUV k)
  let i := AlgHom.id k (Triple k)
  apply MvPolynomial.hom_congr_vars (f₁:=g.toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (g.commutes c).trans (i.commutes c).symm
  intro j hj _
  change insertUV k (takeUV k (MvPolynomial.X j)) = MvPolynomial.X j
  rw [takeUV,MvPolynomial.aeval_X]
  fin_cases j
  · exact aevalAeval_X (R:=k) _ _
  · exact aevalAeval_Y (R:=k) _ _
  exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
theorem take_prime {F : Triple k} (hw : MvPolynomial.degreeOf 2 F = 0)
    (hp : Prime F) : Prime (takeUV k F) := by
  constructor
  · intro hh
    exact hp.ne_zero ((insert_take hw).symm.trans (by rw [hh,map_zero]))
  constructor
  · intro hh
    exact hp.not_isUnit ((insert_take hw) ▸ hh.map (insertUV k))
  intro a b hab
  have ht := map_dvd (insertUV k) hab
  rw [map_mul,insert_take hw] at ht
  rcases hp.dvd_or_dvd ht with h|h
  · left
    have he := map_dvd (takeUV k) h
    rwa [take_insert] at he
  right
  have he := map_dvd (takeUV k) h
  rwa [take_insert] at he
def spot (i j : ℕ) : Fin 3 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
theorem spot_eq {i j m n : ℕ} : spot i j = spot m n ↔ i = m ∧ j = n := by
  constructor
  · intro he
    have h₀ := DFunLike.congr_fun he 0
    have h₁ := DFunLike.congr_fun he 1
    simp [spot] at h₀ h₁
    exact ⟨h₀,h₁⟩
  rintro ⟨rfl,rfl⟩;rfl
theorem insert_coeff (P : k[X][Y]) (i j : ℕ) :
    (insertUV k P).coeff (spot i j) = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,MvPolynomial.coeff_add,coeff_add,coeff_add,hp,hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,MvPolynomial.coeff_add,coeff_add,coeff_add,hp,hq]
    | monomial m a =>
      have h : insertUV k (monomial n (monomial m a)) = MvPolynomial.monomial (spot m n) a := by
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,insertUV,aevalAeval_C,aevalAeval_Y,
          ← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
        rw [MvPolynomial.algebraMap_eq,MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul_monomial,
          MvPolynomial.monomial_mul_monomial,mul_one,mul_one]
        rfl
      simp only [h,MvPolynomial.coeff_monomial,spot_eq,coeff_monomial]
      by_cases hn : n = j
      · subst n
        simp [coeff_monomial,Finsupp.single_apply,eq_comm]
      simp [hn,Ne.symm hn]
end Iris71.Plane
end
end

/- IrisPlaneBidegree -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Plane
open Polynomial _root_.Twice.Atlas71 Atlas71.Multi
open scoped Polynomial.Bivariate
variable {k : Type} [Field k] {F : Triple k}
theorem uv_coeff (hw : MvPolynomial.degreeOf 2 F = 0) (i j : ℕ) :
    F.coeff (spot i j) = ((takeUV k F).coeff j).coeff i := by
  simpa only [insert_take hw] using insert_coeff (takeUV k F) i j
theorem uv_support (hw : MvPolynomial.degreeOf 2 F = 0)
    {a : Fin 3 →₀ ℕ} (ha : a ∈ F.support) : a = spot (a 0) (a 1) := by
  have he : a 2 = 0 := Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le a ha)
  ext i;fin_cases i <;> simp [spot,he]
theorem uv_vert (hw : MvPolynomial.degreeOf 2 F = 0) :
    (takeUV k F).natDegree = MvPolynomial.degreeOf 1 F := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i
    rw [coeff_zero,← uv_coeff hw]
    by_contra hn
    have hh := (MvPolynomial.degreeOf_le_iff (n:=1)).mp le_rfl _
      (MvPolynomial.mem_support_iff.mpr hn)
    simp [spot] at hh
    exact (not_le.mpr hj) hh
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro a ha
  by_contra! hn
  have he := MvPolynomial.mem_support_iff.mp ha
  rw [uv_support hw ha,uv_coeff hw,coeff_eq_zero_of_natDegree_lt hn,coeff_zero] at he
  exact he rfl
theorem uv_total (hw : MvPolynomial.degreeOf 2 F = 0) :
    total (takeUV k F) = wt (fun m => m 0 + m 1 + m 2) F := by
  apply le_antisymm
  · apply total_le_iff.mpr
    intro i j hij
    rw [← uv_coeff hw]
    by_contra hn
    have hh := Finset.le_sup (f:=fun m : Fin 3 →₀ ℕ => m 0 + m 1 + m 2)
      (MvPolynomial.mem_support_iff.mpr hn)
    apply not_le.mpr hij
    simpa [spot,wt] using hh
  apply Finset.sup_le
  intro a ha
  have h₂ := Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le a ha)
  rw [h₂,add_zero]
  by_contra! hn
  have he := MvPolynomial.mem_support_iff.mp ha
  rw [uv_support hw ha,uv_coeff hw,total_le_iff.mp le_rfl _ _ hn] at he
  exact he rfl
end Iris71.Plane
end
end

/- IrisGeoCartesian -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Iris71.Dual
open Koala73.Geometry (dim)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C : Ideal R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {h d w : ℕ} {η τ D : ℚ}
structure Reading (C : Ideal R) (D : ℚ) : Prop where
  basis : ∀ (E : Type) [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
    [IsScalarTower Ω (Generic 2) E] [Module.Finite (Generic 2) E]
    (f : R →ₐ[Ω] E), Fibre2 C f → ∃ d w : ℕ, 1 ≤ d ∧ (d:ℚ) ≤ D ∧
      88024*(w:ℚ) ≤ 28896*D ∧ span (Generic 2) (f '' (frame d w : Set R)) = ⊤
theorem Reading.payment_at (q : Reading C D) {δ : ℚ} (hδ : δ = 101/100 ∨ (δ = 1 ∧ D ≤ 600)) (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥)
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hu : δ*D ≤ 3252) :
    (surfaceSheet C hd.le Γ.card).Span P (δ*D) := by
  apply via_surface hp hd hi
  intro E _ _ _ _ _ f hf
  obtain ⟨d,w,h₁,hD,hw,hz⟩ := q.basis E f hf
  have hδ₀ : 0 ≤ δ := by rcases hδ with rfl|⟨rfl,_⟩ <;> norm_num
  have h₀ := (Nat.cast_nonneg d).trans hD
  apply sheet_span hd.le hL (by positivity) hu
  exact hf.samples hδ hp hd hi hz h₁ hD hw hH hn hg pk ht hΓ
theorem Reading.payment (q : Reading C D) (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥)
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hu : 101/100*D ≤ 3252) :
    (surfaceSheet C hd.le Γ.card).Span P (val 101000000*D) := by
  rw [show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]]
  exact q.payment_at (Or.inl rfl) hp hd hi hH hn hg pk ht hΓ hL hu
def cartDegree (η τ : ℚ) := (η+2)/(τ-val 250000)
theorem cartesian_size (hη : η ≤ E₁) (hτ : val 900000 < τ) :
    101/100*cartDegree η τ ≤ 3252 := by
  have hp : 0 < τ-val 250000 := by
    norm_num [val,Certificate.rat,unit] at hτ ⊢
    linarith only [hτ]
  rw [cartDegree,← mul_div_assoc]
  apply (div_le_iff₀ hp).mpr
  norm_num [val,Certificate.rat,unit,E₁] at hτ hη ⊢
  linarith only [hτ,hη]
theorem Surface.cartesian (s : Surface C) (q : Reading C (cartDegree η τ))
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hη : η ≤ E₁) (hτ : val 900000 < τ) :
    (surfaceSheet C s.size.le Γ.card).Cartesian P η τ :=
  by
    refine ⟨q.payment s.prime s.size s.seeds hH hn hg pk ht hΓ hL (cartesian_size hη hτ),?_⟩
    intro he
    have h₀ := q.payment_at (δ:=1) (Or.inr ⟨rfl,he⟩) s.prime s.size s.seeds hH hn hg pk ht hΓ hL
      (by change 1*cartDegree η τ ≤ 3252; linarith only [show cartDegree η τ ≤ 600 from he])
    simpa [cartDegree] using h₀
end Iris71.Geo
end
end

/- IrisPlaneProjection -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (aeval)
variable {C J : Ideal R} {keep : Bool}
def mask (keep : Bool) : R →ₐ[Ω] R :=
  aeval ![MvPolynomial.X 0,if keep then MvPolynomial.X 1 else 0,0,MvPolynomial.X 3,MvPolynomial.X 4]
def projected (keep : Bool) (J : Ideal R) := J.comap (mask keep)
theorem mask_seed (k : Bool) (i : Fin 2) : mask k (seedPoly slots Ω i) = seedPoly slots Ω i := by
  rw [mask,seedPoly,MvPolynomial.aeval_X]
  fin_cases i <;> rfl
theorem mask_S (k : Bool) : mask k (MvPolynomial.X 3) = MvPolynomial.X 3 := mask_seed k 0
theorem mask_T (k : Bool) : mask k (MvPolynomial.X 4) = MvPolynomial.X 4 := mask_seed k 1
theorem projected_seed (hi : seedIdeal C = ⊥) (k : Bool) :
    seedIdeal (projected k C) = ⊥ := by
  have he : (mask k).comp Cut.st = Cut.st := by
    ext i : 1
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,mask_seed]
  rw [seedIdeal,projected]
  change (C.comap (mask k)).comap (MvPolynomial.rename (fun i => slots (.inr i))) = ⊥
  rw [← seed_eq]
  change C.comap ((mask k).comp Cut.st) = ⊥
  rw [he]
  exact independent_slots hi
open Algebra in
theorem comap_dimension (hp : J.IsPrime) (π : R →ₐ[Ω] R) : dim (J.comap π) ≤ dim J := by
  let q := Ideal.Quotient.mkₐ Ω J
  let e := q.comp π
  let g := Ideal.Quotient.liftₐ (J.comap π) e (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change π x ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem.mp hy
  have ht := trdeg_le_of_injective g hi
  rw [quotient_dimension (hp.comap π),quotient_dimension hp] at ht
  exact_mod_cast ht
theorem projected_dimension (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) (k : Bool) :
    dim (projected k C) = 2 := by
  have hh : dim (projected k C) ≤ 2 := (comap_dimension hp (mask k)).trans hd.le
  have hm := generic_dimension slots (show (projected k C).IsPrime from hp.comap _)
    (independent_slots (projected_seed hi k))
  rw [Fintype.card_fin] at hm
  omega
theorem projected_varies (hs : Nonconstant J 3) (k : Bool) : Nonconstant (projected k J) 3 := by
  intro a ha
  rw [projected,Ideal.mem_comap,map_sub,mask_S] at ha
  rw [show MvPolynomial.C a = algebraMap Ω R a from rfl,AlgHom.commutes] at ha
  exact hs a ha
theorem projected_line (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3) (k : Bool) :
    dim (projected k J) = 1 := by
  have hh : dim (projected k J) ≤ 1 := (comap_dimension hp (mask k)).trans hd.le
  have h := (show (projected k J).IsPrime from hp.comap _)
  have hm := generic_dimension slotsS h (independent_slotsS h (projected_varies hs k))
  rw [Fintype.card_fin] at hm
  omega
theorem projected_graph (he : pEquation ∈ J) (k : Bool) : pEquation ∈ projected k J := by
  rw [projected,Ideal.mem_comap,pEquation,map_sub,map_pow,mask_S,mask_T]
  exact he
end Iris71.Geo
end
end

/- IrisPlaneCarry -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
variable {C : Ideal R} {k : Bool} {d w : ℕ}
theorem mask_monomial (k : Bool) (m : Fin 5 →₀ ℕ) (hm : m ∈ box slots d w ![0,0]) :
    mask k (MvPolynomial.monomial m 1) = 0 ∨
      ∃ a b : ℕ, a+b ≤ d ∧ b ≤ (if k then w else 0) ∧
      mask k (MvPolynomial.monomial m 1) = MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
  have he : MvPolynomial.monomial m (1:Ω) =
      (MvPolynomial.X 0:R)^(m 0) * MvPolynomial.X 1^(m 1) * MvPolynomial.X 2^(m 2) := by
    rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial,one_mul,one_mul]
    exact congrArg (fun m => MvPolynomial.monomial m (1:Ω)) (junior m hm)
  have hd : m 0 + m 1 + m 2 ≤ d := hm.1
  have hw : m 1 + 2*m 2 ≤ w := hm.2.1
  rw [he,mask,map_mul,map_mul,map_pow,map_pow,map_pow,
    MvPolynomial.aeval_X,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  by_cases hc : m 2 = 0
  · cases k
    · by_cases hb : m 1 = 0
      · exact .inr ⟨m 0,0,by omega,by simp,by simp [hc,hb]⟩
      exact .inl (by simp [hb])
    exact .inr ⟨m 0,m 1,by omega,by simp;omega,by simp [hc]⟩
  exact .inl (by simp [hc])
theorem mask_frame (k : Bool) (d w : ℕ) :
    carry (mask k) (frame d w) ≤ frame d w := by
  rw [carry,frame,boxSpace,MvPolynomial.restrictSupport_eq_span,Submodule.map_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
  rw [← MvPolynomial.restrictSupport_eq_span,AlgHom.toLinearMap_apply]
  rcases mask_monomial k m hm with hh|⟨a,b,hd,hw,he⟩
  · rw [hh];exact zero_mem _
  rw [he]
  have hi : b+2*0 ≤ w := by split at hw <;> omega
  simpa only [pow_zero,mul_one] using! frame_mem hd (c:=0) hi
theorem mask_carry_S (k : Bool) : carry (mask k) S = S := by
  rw [S_varied,carry,varied,Submodule.map_span]
  simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,mask_S]
theorem mask_carry_T (k : Bool) : carry (mask k) T = T := by
  rw [T_varied,carry,varied,Submodule.map_span]
  simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,mask_T]
theorem projected_mixed (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) (k : Bool)
    {A B : System} (ha : Good A) (hb : Good B)
    (hle : carry (mask k) A ≤ A) (he : carry (mask k) B = B) :
    mixed (projected k C) [A,B] ≤ mixed C [A,B] := by
  have hd' := projected_dimension hp hd hi k
  have hl : ProperList [B] := by simpa [ProperList] using hb
  obtain ⟨e,he',hu⟩ := projection_degree hp (mask k) (hd.trans hd'.symm)
  have hh := hu [A,B] (hl.cons ha) hd'.le
  rw [List.map_cons,List.map_cons,List.map_nil,he] at hh
  have hn := mixed_nonneg (I:=projected k C) (hl.cons ha) hd'.le
  have hv : (1:ℚ) ≤ e := by exact_mod_cast he'
  apply (le_mul_of_one_le_left hn hv).trans
  rw [projected,← hh]
  exact mixed_mono hl hd.le (carry_good _ ha) ha hle
theorem projected_N (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) (k : Bool) :
    surfaceN (projected k C) ≤ surfaceN C :=
  projected_mixed hp hd hi k S_good T_good (mask_carry_S k).le (mask_carry_T k)
theorem projected_J (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) (k : Bool) :
    surfaceJ (projected k C) ≤ surfaceJ C :=
  div_le_div_of_nonneg_right (projected_mixed hp hd hi k jet_good T_good
    (mask_frame k 88024 28896) (mask_carry_T k)) (by norm_num)
theorem projected_H (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) (k : Bool) :
    surfaceH (projected k C) ≤ surfaceH C :=
  div_le_div_of_nonneg_right (projected_mixed hp hd hi k jet_good S_good
    (mask_frame k 88024 28896) (mask_carry_S k)) (by norm_num)
end Iris71.Geo
end
end
end Twice
