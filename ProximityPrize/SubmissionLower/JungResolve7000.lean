import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Nakayama
import ProximityPrize.SubmissionLower.HirzebruchJung7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.SurfaceCover7000
import ProximityPrize.SubmissionLower.SurfaceSing7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Jung Resolution of Isolated Cyclic Quotient Singularities (`JungResolve7000.lean`)

This module resolves every isolated formal cyclic quotient singularity on a normal projective
surface `X : ProjModel C K` via homogeneous section blowups (`SurfaceBlowup7000.blowupSections`),
constructing a smooth projective surface `S : SmoothProjSurface C K` dominating `normCover Y`
(and hence `P¹ × P¹`) for any finite tame separable cover `K / K0Field C`.

## Main Results
* `adicCompletion_localization_atMaximal_equiv`: for any commutative ring `B` and maximal ideal
  `N`, the `N`-adic completion of `B` is isomorphic to the `m`-adic completion of `B_N`.
* `resolve_single_cyclic_quotient`: given `X : ProjModel C K` and an isolated formal cyclic
  quotient singularity `Q₀ : X.ClosedPt` (`Q₀^ ≃+* CyclicQuotientRing C n q`), constructs a
  section blowup `X' = blowupSections X h hh` that is an isomorphism away from `Q₀` and smooth
  (`IsSmoothLocal2D`) at every closed point `Q'` lying over `Q₀`.
* `exists_smooth_resolution_of_tame_cover`: combines
  `SurfaceSing7000.exists_snc_base_with_cyclic_quotient_cover` with strong induction on the finite
  singular locus to produce `S : SmoothProjSurface C K` dominating `normCover Y` and `P1xP1 C`.
-/

open IsLocalRing
open scoped TensorProduct

namespace JungResolve7000

open LocalSurface2D7000 HirzebruchJung7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCover7000
  SurfaceSing7000

section GeneralAdicHelpers

/-- For any commutative ring `B`, maximal ideal `N`, and `k : ℕ`, the canonical map
`B ⧸ N^k →+* (Localization.AtPrime N) ⧸ (maximalIdeal (Localization.AtPrime N))^k` is bijective. -/
lemma quotient_localization_atMaximal_bijective
    {B : Type*} [CommRing B] (N : Ideal B) [N.IsMaximal] (k : ℕ) :
    Function.Bijective
      (Ideal.quotientMap (I := N ^ k) ((maximalIdeal (Localization.AtPrime N)) ^ k)
        (algebraMap B (Localization.AtPrime N)) (by
          rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
          exact Ideal.le_comap_map)) := by
  let B_N := Localization.AtPrime N
  have hmap_pow : (N ^ k).map (algebraMap B B_N) = (maximalIdeal B_N) ^ k := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
  have hle_comap : N ^ k ≤ ((maximalIdeal B_N) ^ k).comap (algebraMap B B_N) := by
    rw [← hmap_pow]; exact Ideal.le_comap_map
  have hs_unit_mod : ∀ s : N.primeCompl, IsUnit (Ideal.Quotient.mk (N ^ k) s.1) := by
    intro s
    have hcop : Ideal.span ({s.1} : Set B) ⊔ N ^ k = ⊤ := by
      by_contra hne
      obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal _ hne
      have hN_le : N ≤ M := fun x hx =>
        hM_max.isPrime.mem_of_pow_mem k (le_sup_right.trans hle (Ideal.pow_mem_pow hx k))
      have hNM : N = M := (inferInstance : N.IsMaximal).eq_of_le hM_max.ne_top hN_le
      have hsM : s.1 ∈ M := le_sup_left.trans hle (Ideal.subset_span rfl)
      rw [← hNM] at hsM
      exact s.2 hsM
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Submodule.mem_sup.mp (hcop.symm ▸ Submodule.mem_top : (1 : B) ∈ _)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (N ^ k) c, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (N ^ k)), Ideal.Quotient.eq]
    have hdiff : s.1 * c - 1 = -b := by linear_combination -hc + hab
    rw [hdiff]
    exact (N ^ k).neg_mem hb
  let lift_q : B_N →+* (B ⧸ N ^ k) :=
    IsLocalization.lift (M := N.primeCompl) (g := Ideal.Quotient.mk (N ^ k)) hs_unit_mod
  have hlift_eq : ∀ b : B, lift_q (algebraMap B B_N b) = Ideal.Quotient.mk (N ^ k) b :=
    fun b => IsLocalization.lift_eq hs_unit_mod b
  have hker : (maximalIdeal B_N) ^ k ≤ RingHom.ker lift_q := by
    rw [← hmap_pow, Ideal.map_le_iff_le_comap]
    intro b hb
    change lift_q (algebraMap B B_N b) = 0
    rw [hlift_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hb
  let inv_q : (B_N ⧸ (maximalIdeal B_N) ^ k) →+* (B ⧸ N ^ k) :=
    Ideal.Quotient.lift ((maximalIdeal B_N) ^ k) lift_q hker
  have hleft : Function.LeftInverse inv_q
      (Ideal.quotientMap (I := N ^ k) ((maximalIdeal B_N) ^ k) (algebraMap B B_N) hle_comap) := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change lift_q (algebraMap B B_N b) = Ideal.Quotient.mk (N ^ k) b
    exact hlift_eq b
  have hright : Function.RightInverse inv_q
      (Ideal.quotientMap (I := N ^ k) ((maximalIdeal B_N) ^ k) (algebraMap B B_N) hle_comap) := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨b, s⟩, hzs⟩ := IsLocalization.surj N.primeCompl z
    have hs_u : IsUnit (Ideal.Quotient.mk ((maximalIdeal B_N) ^ k) (algebraMap B B_N s.1)) :=
      (IsLocalization.map_units B_N s).map (Ideal.Quotient.mk ((maximalIdeal B_N) ^ k))
    apply hs_u.mul_right_cancel
    have h1 : Ideal.quotientMap (I := N ^ k) ((maximalIdeal B_N) ^ k) (algebraMap B B_N) hle_comap
          (inv_q (Ideal.Quotient.mk _ z)) *
        Ideal.quotientMap (I := N ^ k) ((maximalIdeal B_N) ^ k) (algebraMap B B_N) hle_comap
          (Ideal.Quotient.mk (N ^ k) s.1) =
        Ideal.quotientMap (I := N ^ k) ((maximalIdeal B_N) ^ k) (algebraMap B B_N) hle_comap
          (inv_q (Ideal.Quotient.mk _ (z * algebraMap B B_N s.1))) := by
      rw [← map_mul]
      congr 1
      change lift_q z * Ideal.Quotient.mk (N ^ k) s.1 = lift_q (z * algebraMap B B_N s.1)
      rw [map_mul, hlift_eq]
    change _ * Ideal.quotientMap (I := N ^ k) ((maximalIdeal B_N) ^ k) (algebraMap B B_N) hle_comap
      (Ideal.Quotient.mk (N ^ k) s.1) = _
    rw [h1, hzs]
    change Ideal.quotientMap (I := N ^ k) _ _ _ (lift_q (algebraMap B B_N b)) =
      Ideal.Quotient.mk _ z * Ideal.Quotient.mk _ (algebraMap B B_N s.1)
    rw [hlift_eq, ← map_mul, hzs]
    rfl
  exact ⟨hleft.injective, hright.surjective⟩

/-- For any commutative ring `B` and maximal ideal `N`, the `N`-adic completion of `B` is
isomorphic to the `m`-adic completion of `Localization.AtPrime N`. -/
noncomputable def adicCompletion_localization_atMaximal_equiv
    {B : Type*} [CommRing B] (N : Ideal B) [N.IsMaximal] :
    AdicCompletion N B ≃+*
      AdicCompletion (maximalIdeal (Localization.AtPrime N)) (Localization.AtPrime N) :=
  adicCompletion_ringEquiv_of_quot N (maximalIdeal (Localization.AtPrime N))
    (algebraMap B (Localization.AtPrime N))
    (by rw [Localization.AtPrime.map_eq_maximalIdeal])
    (fun k => quotient_localization_atMaximal_bijective N k)

/-- If `A` is faithfully flat over `R` and surjects onto `A ⧸ (mA)^k` from `R` for every `k`,
and `μ : A ⊗[R] B ≃+* V` satisfies `μ (a ⊗ₜ b) = φA a * ι b`, then for any ideal `N` of `B`
containing `m.map (R → B)` and every `k : ℕ`, `B ⧸ N^k →+* V ⧸ (N.map ι)^k` is bijective! -/
lemma quotient_pow_bijective_of_tensor_equiv
    {R A B V : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing V]
    [Algebra R A] [Module.FaithfullyFlat R A] [Algebra R B]
    (ι : B →+* V) (φA : A →+* V)
    (hcompat : ∀ r : R, φA (algebraMap R A r) = ι (algebraMap R B r))
    (μ : A ⊗[R] B ≃+* V)
    (hμ : ∀ (a : A) (b : B), μ (a ⊗ₜ[R] b) = φA a * ι b)
    (m : Ideal R) (N : Ideal B) (hmN : m.map (algebraMap R B) ≤ N)
    (hsurj_A : ∀ (k : ℕ) (a : A), ∃ r : R, a - algebraMap R A r ∈ (m.map (algebraMap R A)) ^ k)
    (k : ℕ) :
    Function.Bijective
      (Ideal.quotientMap (I := N ^ k) ((N.map ι) ^ k) ι (by
        rw [← Ideal.map_pow]; exact Ideal.le_comap_map)) := by
  have hmap_pow : (N ^ k).map ι = (N.map ι) ^ k := Ideal.map_pow ι N k
  have hle_comap : N ^ k ≤ ((N.map ι) ^ k).comap ι := by rw [← hmap_pow]; exact Ideal.le_comap_map
  constructor
  · intro x₁ x₂ hxeq
    obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    have hdiff_mem : ι (b₁ - b₂) ∈ (N ^ k).map ι := by
      rw [hmap_pow, map_sub, ← Ideal.Quotient.eq]
      exact hxeq
    suffices h0 : Ideal.Quotient.mk (N ^ k) (b₁ - b₂) = 0 by
      rw [Ideal.Quotient.eq]; exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [← Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := R) (M := B ⧸ N ^ k) (A := A)]
    let q_B : B →ₗ[R] (B ⧸ N ^ k) :=
      { toFun := Ideal.Quotient.mk (N ^ k)
        map_add' := map_add _
        map_smul' := fun r b => by
          rw [RingHom.id_apply, Algebra.smul_def, map_mul, Algebra.smul_def]; rfl }
    let lmap : A ⊗[R] B →ₗ[R] A ⊗[R] (B ⧸ N ^ k) := LinearMap.lTensor A q_B
    let β : V →+ A ⊗[R] (B ⧸ N ^ k) := lmap.toAddMonoidHom.comp μ.symm.toAddEquiv.toAddMonoidHom
    have hβ_apply : ∀ (a : A) (b : B), β (φA a * ι b) = a ⊗ₜ[R] Ideal.Quotient.mk (N ^ k) b := fun a b => by
      change lmap (μ.symm (φA a * ι b)) = _
      rw [← hμ a b, RingEquiv.symm_apply_apply]
      rfl
    have hβ_ι : ∀ b : B, β (ι b) = (1 : A) ⊗ₜ[R] Ideal.Quotient.mk (N ^ k) b := fun b => by
      have h1 := hβ_apply 1 b
      rw [map_one, one_mul] at h1
      exact h1
    have hβ_mul_ι : ∀ (v : V) (b : B), b ∈ N ^ k → β (v * ι b) = 0 := by
      intro v b hb
      have hv : ∃ t : A ⊗[R] B, μ t = v := ⟨μ.symm v, μ.apply_symm_apply v⟩
      obtain ⟨t, rfl⟩ := hv
      refine TensorProduct.inductionOn t ?_ ?_
      · intro a b'
        rw [hμ, mul_assoc, ← map_mul, hβ_apply, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr hb, mul_zero, TensorProduct.tmul_zero]
      · intro t₁ t₂ ih₁ ih₂
        rw [map_add, add_mul, map_add, ih₁, ih₂, add_zero]
    have hβ_zero_mul : ∀ w ∈ (N ^ k).map ι, ∀ v : V, β (v * w) = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ (fun _ => by rw [mul_zero, map_zero])
        (fun x y _ _ hx hy v => by rw [mul_add, map_add, hx v, hy v, add_zero])
        (fun c x _ hx v => by
          change β (v * (c * x)) = 0
          rw [← mul_assoc]; exact hx (v * c)) hw
      rintro _ ⟨b, hb, rfl⟩ v
      exact hβ_mul_ι v b hb
    rw [← hβ_ι (b₁ - b₂), ← one_mul (ι (b₁ - b₂))]
    exact hβ_zero_mul _ hdiff_mem 1
  · intro y
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hφA_m : ((m.map (algebraMap R A)) ^ k).map φA ≤ (N.map ι) ^ k := by
      rw [← Ideal.map_pow, Ideal.map_map]
      have hcomp : φA.comp (algebraMap R A) = ι.comp (algebraMap R B) := RingHom.ext hcompat
      rw [hcomp, ← Ideal.map_map, Ideal.map_pow, Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_mono hmN) k
    have hmem_range : ∀ t : A ⊗[R] B, ∃ x : B ⧸ N ^ k,
        Ideal.quotientMap (I := N ^ k) ((N.map ι) ^ k) ι hle_comap x =
          Ideal.Quotient.mk ((N.map ι) ^ k) (μ t) := by
      intro t
      refine TensorProduct.inductionOn t ?_ ?_
      · intro a b
        obtain ⟨r, hr⟩ := hsurj_A k a
        refine ⟨Ideal.Quotient.mk (N ^ k) (algebraMap R B r * b), ?_⟩
        rw [hμ]
        change Ideal.Quotient.mk ((N.map ι) ^ k) (ι (algebraMap R B r * b)) =
          Ideal.Quotient.mk ((N.map ι) ^ k) (φA a * ι b)
        rw [Ideal.Quotient.eq, map_mul, ← hcompat r]
        have hdiff : φA (algebraMap R A r) * ι b - φA a * ι b =
            -(φA (a - algebraMap R A r) * ι b) := by rw [map_sub]; ring
        rw [hdiff]
        exact ((N.map ι) ^ k).neg_mem
          (Ideal.mul_mem_right (ι b) _ (hφA_m (Ideal.mem_map_of_mem φA hr)))
      · intro t₁ t₂ ih₁ ih₂
        obtain ⟨x₁, hx₁⟩ := ih₁
        obtain ⟨x₂, hx₂⟩ := ih₂
        exact ⟨x₁ + x₂, by rw [map_add, map_add, map_add, hx₁, hx₂]⟩
    obtain ⟨x, hx⟩ := hmem_range (μ.symm v)
    rw [μ.apply_symm_apply] at hx
    exact ⟨x, hx⟩

/-- **Flat Base Change for Affine Blowup Charts**:
Given a domain `R` with fraction field `K`, a flat `R`-algebra `A` which is a domain with an
injective ring hom `jA : A →+* F_ps` into a field `F_ps`, an `R`-algebra `B` embedding into `K`
inside `R[r₀⁻¹]` (`r₀ ≠ 0`), and a ring `V` with `jV : V →+* F_ps` injective and compatible
maps `φA : A →+* V`, `ι : B →+* V` whose images generate `V` as a subring:
the multiplication map `A ⊗[R] B →+* V` is a ring isomorphism! -/
lemma tensor_equiv_blowup_chart
    {R A B V K F_ps : Type*}
    [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A] [Module.Flat R A]
    [CommRing B] [Algebra R B] [CommRing V]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field F_ps]
    (jA : A →+* F_ps) (hjA_inj : Function.Injective jA)
    (hRA_inj : Function.Injective (algebraMap R A))
    (iB : B →+* K) (hiB_inj : Function.Injective iB)
    (hiB_R : ∀ r : R, iB (algebraMap R B r) = algebraMap R K r)
    (r₀ : R) (hr₀ : r₀ ≠ 0)
    (hB_clear : ∀ b : B, ∃ (k : ℕ) (r : R), iB b * (algebraMap R K r₀) ^ k = algebraMap R K r)
    (jV : V →+* F_ps) (_hjV_inj : Function.Injective jV)
    (φA : A →+* V) (ι : B →+* V)
    (hφA : ∀ a : A, jV (φA a) = jA a)
    (hcompat : ∀ r : R, φA (algebraMap R A r) = ι (algebraMap R B r))
    (hι_jV : ∀ (b : B) (k : ℕ) (r : R), iB b * (algebraMap R K r₀) ^ k = algebraMap R K r →
      jV (ι b) * (jA (algebraMap R A r₀)) ^ k = jA (algebraMap R A r))
    (hgen : ∀ v : V, v ∈ Subring.closure (Set.range φA ∪ Set.range ι)) :
    ∃ μ : A ⊗[R] B ≃+* V, ∀ (a : A) (b : B), μ (a ⊗ₜ[R] b) = φA a * ι b := by
  classical
  let : Algebra R V := (φA.comp (algebraMap R A)).toAlgebra
  let φA_alg : A →ₐ[R] V := { toRingHom := φA, commutes' := fun _ => rfl }
  let ι_alg : B →ₐ[R] V := { toRingHom := ι, commutes' := fun r => (hcompat r).symm }
  let μ_alg : A ⊗[R] B →ₐ[R] V := Algebra.TensorProduct.lift φA_alg ι_alg (fun _ _ => mul_comm _ _)
  have hμ_tmul : ∀ (a : A) (b : B), μ_alg (a ⊗ₜ[R] b) = φA a * ι b := fun a b =>
    Algebra.TensorProduct.lift_tmul φA_alg ι_alg (fun _ _ => mul_comm _ _) a b
  have hsurj : Function.Surjective μ_alg := fun v => by
    refine Subring.closure_induction ?_ ⟨0, map_zero _⟩ ⟨1, map_one _⟩
      (fun _ _ _ _ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => ⟨t₁ + t₂, by rw [map_add, h₁, h₂]⟩)
      (fun _ _ ⟨t, ht⟩ => ⟨-t, by rw [map_neg, ht]⟩)
      (fun _ _ _ _ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => ⟨t₁ * t₂, by rw [map_mul, h₁, h₂]⟩) (hgen v)
    rintro w (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨a ⊗ₜ[R] 1, by rw [hμ_tmul, map_one, mul_one]⟩
    · exact ⟨1 ⊗ₜ[R] b, by rw [hμ_tmul, map_one, one_mul]⟩
  -- Step 1: Embed `B` into `R_r := Localization.Away r₀` as an injective `R`-linear map.
  let R_r := Localization.Away r₀
  have hRr_K_u : ∀ s : Submonoid.powers r₀, IsUnit (algebraMap R K s.1) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow]
    exact (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₀)).pow k
  let eRr_K : R_r →+* K := IsLocalization.lift (M := Submonoid.powers r₀) hRr_K_u
  have heRr_K_R : ∀ r : R, eRr_K (algebraMap R R_r r) = algebraMap R K r :=
    fun r => IsLocalization.lift_eq hRr_K_u r
  have heRr_K_inj : Function.Injective eRr_K := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨r, s⟩, hxr⟩ := IsLocalization.surj (Submonoid.powers r₀) x
    have h1 := congr_arg eRr_K hxr
    rw [map_mul, hx, zero_mul, heRr_K_R] at h1
    have hr0 : r = 0 := (IsFractionRing.injective R K) (h1.symm.trans (map_zero _).symm)
    rw [hr0, map_zero] at hxr
    exact (IsLocalization.map_units (M := Submonoid.powers r₀) R_r s).mul_left_eq_zero.mp hxr
  choose bk br hbk_eq using hB_clear
  have hfB_well : ∀ (b : B) (k : ℕ) (r : R), iB b * (algebraMap R K r₀) ^ k = algebraMap R K r →
      IsLocalization.mk' (M := Submonoid.powers r₀) R_r r ⟨r₀ ^ k, k, rfl⟩ =
      IsLocalization.mk' (M := Submonoid.powers r₀) R_r (br b) ⟨r₀ ^ bk b, bk b, rfl⟩ := by
    intro b k r hkr
    apply heRr_K_inj
    have hspec1 : eRr_K (IsLocalization.mk' (M := Submonoid.powers r₀) R_r r ⟨r₀ ^ k, k, rfl⟩) * (algebraMap R K r₀) ^ k =
        algebraMap R K r := by
      have h := congr_arg eRr_K (IsLocalization.mk'_spec (M := Submonoid.powers r₀) R_r r ⟨r₀ ^ k, k, rfl⟩)
      rw [map_mul, heRr_K_R, heRr_K_R, map_pow] at h
      exact h
    have hspec2 : eRr_K (IsLocalization.mk' (M := Submonoid.powers r₀) R_r (br b) ⟨r₀ ^ bk b, bk b, rfl⟩) * (algebraMap R K r₀) ^ bk b =
        algebraMap R K (br b) := by
      have h := congr_arg eRr_K (IsLocalization.mk'_spec (M := Submonoid.powers r₀) R_r (br b) ⟨r₀ ^ bk b, bk b, rfl⟩)
      rw [map_mul, heRr_K_R, heRr_K_R, map_pow] at h
      exact h
    have hr0K : algebraMap R K r₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₀
    have he1 : eRr_K (IsLocalization.mk' (M := Submonoid.powers r₀) R_r r ⟨r₀ ^ k, k, rfl⟩) = iB b :=
      mul_right_cancel₀ (pow_ne_zero k hr0K) (hspec1.trans hkr.symm)
    have he2 : eRr_K (IsLocalization.mk' (M := Submonoid.powers r₀) R_r (br b) ⟨r₀ ^ bk b, bk b, rfl⟩) = iB b :=
      mul_right_cancel₀ (pow_ne_zero (bk b) hr0K) (hspec2.trans (hbk_eq b).symm)
    exact he1.trans he2.symm
  let fB : B →ₗ[R] R_r :=
    { toFun := fun b => IsLocalization.mk' (M := Submonoid.powers r₀) R_r (br b) ⟨r₀ ^ bk b, bk b, rfl⟩
      map_add' := fun b₁ b₂ => by
        have hsum : iB (b₁ + b₂) * (algebraMap R K r₀) ^ (bk b₁ + bk b₂) =
            algebraMap R K (br b₁ * r₀ ^ bk b₂ + br b₂ * r₀ ^ bk b₁) := by
          rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, pow_add, add_mul]
          rw [← hbk_eq b₁, ← hbk_eq b₂]; ring
        rw [← hfB_well (b₁ + b₂) (bk b₁ + bk b₂) (br b₁ * r₀ ^ bk b₂ + br b₂ * r₀ ^ bk b₁) hsum]
        rw [← IsLocalization.mk'_add]
        congr 1
        apply Subtype.ext; change r₀ ^ (bk b₁ + bk b₂) = r₀ ^ bk b₁ * r₀ ^ bk b₂; rw [pow_add]
      map_smul' := fun r b => by
        dsimp only [RingHom.id_apply]
        have hsm : iB (r • b) * (algebraMap R K r₀) ^ (bk b) = algebraMap R K (r * br b) := by
          rw [Algebra.smul_def, map_mul, hiB_R, mul_assoc, hbk_eq b, map_mul]
        rw [← hfB_well (r • b) (bk b) (r * br b) hsm, Algebra.smul_def,
          ← IsLocalization.mk'_one (M := Submonoid.powers r₀) R_r r, ← IsLocalization.mk'_mul]
        congr 1
        apply Subtype.ext; simp }
  have hfB_spec : ∀ b : B, eRr_K (fB b) = iB b := fun b => by
    have h := congr_arg eRr_K (IsLocalization.mk'_spec (M := Submonoid.powers r₀) R_r (br b) ⟨r₀ ^ bk b, bk b, rfl⟩)
    rw [map_mul, heRr_K_R, heRr_K_R, map_pow] at h
    exact mul_right_cancel₀ (pow_ne_zero (bk b) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₀))
      (h.trans (hbk_eq b).symm)
  have hfB_inj : Function.Injective fB := fun b₁ b₂ h =>
    hiB_inj (by rw [← hfB_spec b₁, ← hfB_spec b₂, h])
  have hlT_inj : Function.Injective (LinearMap.lTensor A fB) :=
    Module.Flat.lTensor_preserves_injective_linearMap fB hfB_inj
  have hr0_F : jA (algebraMap R A r₀) ≠ 0 :=
    (map_ne_zero_iff jA hjA_inj).mpr ((map_ne_zero_iff _ hRA_inj).mpr hr₀)
  have hRr_F_u : ∀ s : Submonoid.powers r₀, IsUnit (jA (algebraMap R A s.1)) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, map_pow]
    exact (IsUnit.mk0 _ hr0_F).pow k
  let eRr_F : R_r →+* F_ps := IsLocalization.lift (M := Submonoid.powers r₀) (g := jA.comp (algebraMap R A)) hRr_F_u
  have heRr_F_R : ∀ r : R, eRr_F (algebraMap R R_r r) = jA (algebraMap R A r) :=
    fun r => IsLocalization.lift_eq hRr_F_u r
  let : Algebra R F_ps := (jA.comp (algebraMap R A)).toAlgebra
  let jA_alg : A →ₐ[R] F_ps := { toRingHom := jA, commutes' := fun _ => rfl }
  let eRr_alg : R_r →ₐ[R] F_ps := { toRingHom := eRr_F, commutes' := heRr_F_R }
  let g_F : A ⊗[R] R_r →ₐ[R] F_ps := Algebra.TensorProduct.lift jA_alg eRr_alg (fun _ _ => mul_comm _ _)
  have hg_F_tmul : ∀ (a : A) (x : R_r), g_F (a ⊗ₜ[R] x) = jA a * eRr_F x := fun a x =>
    Algebra.TensorProduct.lift_tmul jA_alg eRr_alg (fun _ _ => mul_comm _ _) a x
  have hrep_Rr : ∀ t : A ⊗[R] R_r, ∃ (a : A) (k : ℕ),
      t = a ⊗ₜ[R] IsLocalization.mk' (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ k, k, rfl⟩ := by
    intro t
    refine TensorProduct.inductionOn t ?_ ?_
    · intro a x
      obtain ⟨⟨r, s⟩, hxr⟩ := IsLocalization.surj (Submonoid.powers r₀) x
      obtain ⟨k, hk⟩ := s.2
      refine ⟨a * algebraMap R A r, k, ?_⟩
      have hx_eq : x = r • IsLocalization.mk' (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ k, k, rfl⟩ := by
        rw [Algebra.smul_def]
        apply (IsLocalization.map_units (M := Submonoid.powers r₀) R_r ⟨r₀ ^ k, k, rfl⟩).mul_right_cancel
        rw [mul_assoc, IsLocalization.mk'_spec (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ k, k, rfl⟩, map_one, mul_one]
        have hk' : (⟨r₀ ^ k, k, rfl⟩ : Submonoid.powers r₀) = s := Subtype.ext hk
        rw [hk', hxr]
      rw [hx_eq, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      rw [Algebra.smul_def, mul_comm]
    · intro t₁ t₂ ih₁ ih₂
      obtain ⟨a₁, k₁, rfl⟩ := ih₁
      obtain ⟨a₂, k₂, rfl⟩ := ih₂
      refine ⟨a₁ * algebraMap R A (r₀ ^ k₂) + a₂ * algebraMap R A (r₀ ^ k₁), k₁ + k₂, ?_⟩
      have hmk1 : IsLocalization.mk' (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ k₁, k₁, rfl⟩ =
          (r₀ ^ k₂) • IsLocalization.mk' (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ (k₁ + k₂), k₁ + k₂, rfl⟩ := by
        rw [Algebra.smul_def]
        apply (IsLocalization.map_units (M := Submonoid.powers r₀) R_r ⟨r₀ ^ (k₁ + k₂), k₁ + k₂, rfl⟩).mul_right_cancel
        rw [mul_assoc, IsLocalization.mk'_spec (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ (k₁ + k₂), k₁ + k₂, rfl⟩, map_one, mul_one]
        have hpow : algebraMap R R_r (r₀ ^ (k₁ + k₂)) =
            algebraMap R R_r (r₀ ^ k₁) * algebraMap R R_r (r₀ ^ k₂) := by rw [pow_add, map_mul]
        rw [hpow, ← mul_assoc, IsLocalization.mk'_spec (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ k₁, k₁, rfl⟩, map_one, one_mul]
      have hmk2 : IsLocalization.mk' (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ k₂, k₂, rfl⟩ =
          (r₀ ^ k₁) • IsLocalization.mk' (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ (k₁ + k₂), k₁ + k₂, rfl⟩ := by
        rw [Algebra.smul_def]
        apply (IsLocalization.map_units (M := Submonoid.powers r₀) R_r ⟨r₀ ^ (k₁ + k₂), k₁ + k₂, rfl⟩).mul_right_cancel
        rw [mul_assoc, IsLocalization.mk'_spec (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ (k₁ + k₂), k₁ + k₂, rfl⟩, map_one, mul_one]
        have hpow : algebraMap R R_r (r₀ ^ (k₁ + k₂)) =
            algebraMap R R_r (r₀ ^ k₂) * algebraMap R R_r (r₀ ^ k₁) := by rw [pow_add, map_mul, mul_comm]
        rw [hpow, ← mul_assoc, IsLocalization.mk'_spec (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ k₂, k₂, rfl⟩, map_one, one_mul]
      rw [hmk1, hmk2, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      congr 1
      rw [Algebra.smul_def, Algebra.smul_def, mul_comm (algebraMap R A _), mul_comm (algebraMap R A _)]
  have hg_F_inj : Function.Injective g_F := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨a, k, rfl⟩ := hrep_Rr t
    rw [hg_F_tmul] at ht
    have hmk_ne0 : eRr_F (IsLocalization.mk' (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ k, k, rfl⟩) ≠ 0 := by
      intro h0
      have h := congr_arg eRr_F (IsLocalization.mk'_spec (M := Submonoid.powers r₀) R_r 1 ⟨r₀ ^ k, k, rfl⟩)
      rw [map_mul, h0, zero_mul, heRr_F_R, map_one, map_one] at h
      exact zero_ne_one h
    have ha0 : jA a = 0 := (mul_eq_zero.mp ht).resolve_right hmk_ne0
    have ha : a = 0 := hjA_inj (ha0.trans (map_zero jA).symm)
    rw [ha, TensorProduct.zero_tmul]
  have hcomp_eq : ∀ t : A ⊗[R] B, jV (μ_alg t) = g_F (LinearMap.lTensor A fB t) := by
    intro t
    refine TensorProduct.inductionOn t ?_ ?_
    · intro a b
      rw [hμ_tmul, map_mul, hφA]
      change jA a * jV (ι b) = g_F (a ⊗ₜ[R] fB b)
      rw [hg_F_tmul]
      congr 1
      apply mul_right_cancel₀ (pow_ne_zero (bk b) hr0_F)
      have h1 := hι_jV b (bk b) (br b) (hbk_eq b)
      have h2 := congr_arg eRr_F (IsLocalization.mk'_spec (M := Submonoid.powers r₀) R_r (br b) ⟨r₀ ^ bk b, bk b, rfl⟩)
      rw [map_mul, heRr_F_R, heRr_F_R, map_pow, map_pow] at h2
      exact h1.trans h2.symm
    · intro t₁ t₂ ih₁ ih₂
      rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  have hμ_inj : Function.Injective μ_alg := fun t₁ t₂ h =>
    hlT_inj (hg_F_inj (by rw [← hcomp_eq t₁, ← hcomp_eq t₂, h]))
  exact ⟨RingEquiv.ofBijective μ_alg.toRingHom ⟨hμ_inj, hsurj⟩, hμ_tmul⟩

end GeneralAdicHelpers

section CompletedChartSmoothness

/-- The canonical monomial generator of `hjIdeal C F hn` at index `i`. -/
noncomputable def hjGen (C : Type*) [Field C] {n q : ℕ} (F : HJFan n q) (hn : 0 < n)
    (i : Fin (F.r + 1) × Fin 3) : CyclicQuotientRing C n q :=
  ⟨mono2 C (hjBlowupExps F i).1.toNat (hjBlowupExps F i).2.toNat, by
    apply mono2_mem_cyclicQuotientRing
    obtain ⟨h1, h2⟩ := hjBlowupExps_nonneg F hn i
    obtain ⟨t, ht⟩ := hjBlowupExps_mem F i
    have hz : (n : ℤ) ∣ ((hjBlowupExps F i).1.toNat : ℤ) + (q : ℤ) * ((hjBlowupExps F i).2.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]; exact ⟨t, ht⟩
    exact Int.ofNat_dvd.mp (by exact_mod_cast hz)⟩

/-- The perturbed blowup chart `V_idx = A[f_hat i / f_hat idx]` inside
`FractionRing (PowerSeries (PowerSeries C))`. -/
noncomputable def hjPerturbedChart (C : Type*) [Field C] {n q : ℕ} (F : HJFan n q)
    (f_hat : Fin (F.r + 1) × Fin 3 → CyclicQuotientRing C n q)
    (idx : Fin (F.r + 1) × Fin 3) :
    Subalgebra C (FractionRing (PowerSeries (PowerSeries C))) :=
  Algebra.adjoin C
    ((algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) ''
        (CyclicQuotientRing C n q : Set _)) ∪
      Set.range (fun i : Fin (F.r + 1) × Fin 3 =>
        algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) (f_hat i).1 *
          (algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) (f_hat idx).1)⁻¹))

/-- Helper: for any `C`-subalgebra `R ≤ F_ps` and nonzero `s ∈ R`, every element of `R[s⁻¹]`
clears denominators by a power of `s`. -/
private lemma clear_away_subalgebra {C F_ps : Type*} [Field C] [Field F_ps] [Algebra C F_ps]
    (R : Subalgebra C F_ps) (s : F_ps) (hs : s ∈ R) (hs0 : s ≠ 0)
    {z : F_ps} (hz : z ∈ Algebra.adjoin C ((R : Set F_ps) ∪ {s⁻¹})) :
    ∃ (r : R) (k : ℕ), z * s ^ k = r.1 := by
  refine Algebra.adjoin_induction ?_ (fun c => ⟨algebraMap C R c, 0, by simp⟩)
    (fun x y _ _ ⟨r₁, k₁, h₁⟩ ⟨r₂, k₂, h₂⟩ =>
      ⟨r₁ * ⟨s, hs⟩ ^ k₂ + r₂ * ⟨s, hs⟩ ^ k₁, k₁ + k₂, by
        change (x + y) * s ^ (k₁ + k₂) = r₁.1 * s ^ k₂ + r₂.1 * s ^ k₁
        rw [pow_add, add_mul, ← mul_assoc, h₁, mul_comm (s ^ k₁), ← mul_assoc, h₂]⟩)
    (fun x y _ _ ⟨r₁, k₁, h₁⟩ ⟨r₂, k₂, h₂⟩ =>
      ⟨r₁ * r₂, k₁ + k₂, by
        change x * y * s ^ (k₁ + k₂) = r₁.1 * r₂.1
        rw [pow_add, ← h₁, ← h₂]; ring⟩) hz
  rintro w (hw | rfl)
  · exact ⟨⟨w, hw⟩, 0, by simp⟩
  · exact ⟨1, 1, by simp [inv_mul_cancel₀ hs0]⟩

/-- Common localization `W = U_idx[u⁻¹] = V_idx[v⁻¹]` connecting `hjBlowupChart C F idx` and
`hjPerturbedChart C F f_hat idx` with `v ≡ 1 (mod mA · V_idx)`. -/
private lemma hjPerturbedChart_common_away
    {C : Type*} [Field C] {n q : ℕ} (F : HJFan n q) (hn : 0 < n)
    (idx : Fin (F.r + 1) × Fin 3)
    (f_hat : Fin (F.r + 1) × Fin 3 → CyclicQuotientRing C n q)
    (hf_ne0 : ∀ i, f_hat i ≠ 0)
    (hf_cong : ∀ i, f_hat i - hjGen C F hn i ∈
      (maximalIdeal (CyclicQuotientRing C n q)) ^ (2 * n ^ 2 * F.r + 1)) :
    let U_idx := hjBlowupChart C F idx
    let V_idx := hjPerturbedChart C F f_hat idx
    let F_ps := FractionRing (PowerSeries (PowerSeries C))
    let jA : CyclicQuotientRing C n q →+* F_ps :=
      (algebraMap (PowerSeries (PowerSeries C)) F_ps).comp (CyclicQuotientRing C n q).val.toRingHom
    let φA_V : CyclicQuotientRing C n q →+* V_idx :=
      jA.codRestrict V_idx.toSubring fun a => Algebra.subset_adjoin (Or.inl ⟨a.1, a.2, rfl⟩)
    ∃ (W : Subalgebra C F_ps) (hU : U_idx ≤ W) (hV : V_idx ≤ W) (u : U_idx) (v : V_idx),
      IsUnit ((Subalgebra.inclusion hU) u) ∧
      IsUnit ((Subalgebra.inclusion hV) v) ∧
      (∀ z : W, ∃ (r : U_idx) (k : ℕ), z * ((Subalgebra.inclusion hU) u) ^ k = (Subalgebra.inclusion hU) r) ∧
      (∀ z : W, ∃ (r : V_idx) (k : ℕ), z * ((Subalgebra.inclusion hV) v) ^ k = (Subalgebra.inclusion hV) r) ∧
      v - 1 ∈ (maximalIdeal (CyclicQuotientRing C n q)).map φA_V := by
  classical
  let A := CyclicQuotientRing C n q
  let F_ps := FractionRing (PowerSeries (PowerSeries C))
  let jA : A →+* F_ps := (algebraMap (PowerSeries (PowerSeries C)) F_ps).comp A.val.toRingHom
  have hjA_inj : Function.Injective jA := fun a₁ a₂ h =>
    Subtype.ext (IsFractionRing.injective (PowerSeries (PowerSeries C)) F_ps h)
  have : IsNoetherianRing A := CyclicQuotientRing.isNoetherianRing C n q hn
  let g_hat : Fin (F.r + 1) × Fin 3 → A := hjGen C F hn
  have hg_zmono : ∀ i, zmono2 C (hjBlowupExps F i) = jA (g_hat i) := fun i => by
    obtain ⟨h1, h2⟩ := hjBlowupExps_nonneg F hn i
    have hpair : hjBlowupExps F i = (((hjBlowupExps F i).1.toNat : ℤ), ((hjBlowupExps F i).2.toNat : ℤ)) :=
      Prod.ext (Int.toNat_of_nonneg h1).symm (Int.toNat_of_nonneg h2).symm
    rw [hpair, zmono2_natCast]; rfl
  have hg_ne0 : ∀ i, jA (g_hat i) ≠ 0 := fun i =>
    (map_ne_zero_iff jA hjA_inj).mpr fun h0 => mono2_ne_zero C _ _ (congr_arg Subtype.val h0)
  have hf_F_ne0 : ∀ i, jA (f_hat i) ≠ 0 := fun i => (map_ne_zero_iff jA hjA_inj).mpr (hf_ne0 i)
  let J : Ideal A := hjIdeal C F hn
  let I_hat : Ideal A := Ideal.span (Set.range f_hat)
  have hN_le : (maximalIdeal A) ^ (2 * n ^ 2 * F.r) ≤ J := pow_maximalIdeal_le_hjIdeal C F hn
  have hN1_le : (maximalIdeal A) ^ (2 * n ^ 2 * F.r + 1) ≤ maximalIdeal A * J := by
    rw [pow_succ']; exact Ideal.mul_mono le_rfl hN_le
  have hI_eq_J : I_hat = J := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h1 : f_hat i = g_hat i + (f_hat i - g_hat i) := by ring
      rw [h1]
      exact J.add_mem (Ideal.subset_span ⟨i, rfl⟩) (Ideal.mul_le_right (hN1_le (hf_cong i)))
    · refine Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal A)
        (IsNoetherian.noetherian J) (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
      dsimp only [J, hjIdeal]; rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h1 : g_hat i = f_hat i + (-(f_hat i - g_hat i)) := by ring
      change g_hat i ∈ I_hat ⊔ maximalIdeal A • J
      rw [h1]
      exact Submodule.add_mem_sup (Ideal.subset_span ⟨i, rfl⟩)
        (Submodule.neg_mem _ (hN1_le (hf_cong i)))
  let U_idx : Subalgebra C F_ps := hjBlowupChart C F idx
  let V_idx : Subalgebra C F_ps := hjPerturbedChart C F f_hat idx
  let φA_V : A →+* V_idx :=
    jA.codRestrict V_idx.toSubring fun a => Algebra.subset_adjoin (Or.inl ⟨a.1, a.2, rfl⟩)
  have hJ_div_U : ∀ a ∈ J, jA a * (jA (g_hat idx))⁻¹ ∈ U_idx := by
    intro a ha
    refine Submodule.span_induction ?_ (by rw [map_zero, zero_mul]; exact U_idx.zero_mem)
      (fun x y _ _ hx hy => by rw [map_add, add_mul]; exact U_idx.add_mem hx hy)
      (fun c x _ hx => by
        change jA (c * x) * (jA (g_hat idx))⁻¹ ∈ U_idx
        rw [map_mul, mul_assoc]
        exact U_idx.mul_mem (Algebra.subset_adjoin (Or.inl ⟨c.1, c.2, rfl⟩)) hx) ha
    rintro _ ⟨i, rfl⟩
    change jA (g_hat i) * (jA (g_hat idx))⁻¹ ∈ U_idx
    rw [← hg_zmono i, ← hg_zmono idx]
    exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hI_div_V : ∀ a ∈ I_hat, jA a * (jA (f_hat idx))⁻¹ ∈ V_idx := by
    intro a ha
    refine Submodule.span_induction ?_ (by rw [map_zero, zero_mul]; exact V_idx.zero_mem)
      (fun x y _ _ hx hy => by rw [map_add, add_mul]; exact V_idx.add_mem hx hy)
      (fun c x _ hx => by
        change jA (c * x) * (jA (f_hat idx))⁻¹ ∈ V_idx
        rw [map_mul, mul_assoc]
        exact V_idx.mul_mem (Algebra.subset_adjoin (Or.inl ⟨c.1, c.2, rfl⟩)) hx) ha
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  let u_val : F_ps := jA (f_hat idx) * (jA (g_hat idx))⁻¹
  let v_val : F_ps := jA (g_hat idx) * (jA (f_hat idx))⁻¹
  have hu_mem : u_val ∈ U_idx := hJ_div_U (f_hat idx) (hI_eq_J ▸ Ideal.subset_span ⟨idx, rfl⟩)
  have hv_mem : v_val ∈ V_idx := hI_div_V (g_hat idx) (hI_eq_J.symm ▸ Ideal.subset_span ⟨idx, rfl⟩)
  have huv_one : u_val * v_val = 1 := by
    dsimp only [u_val, v_val]; field_simp [hg_ne0 idx, hf_F_ne0 idx]
  have hu_inv : u_val⁻¹ = v_val := inv_eq_of_mul_eq_one_right huv_one
  have hv_inv : v_val⁻¹ = u_val := inv_eq_of_mul_eq_one_left huv_one
  have hv_sub_one : (⟨v_val, hv_mem⟩ : V_idx) - 1 ∈ (maximalIdeal A).map φA_V := by
    have hdiff : g_hat idx - f_hat idx ∈ maximalIdeal A * I_hat := by
      rw [hI_eq_J]
      have h1 : g_hat idx - f_hat idx = -(f_hat idx - g_hat idx) := by ring
      rw [h1]
      exact Submodule.neg_mem _ (hN1_le (hf_cong idx))
    have hval_eq : v_val - 1 = jA (g_hat idx - f_hat idx) * (jA (f_hat idx))⁻¹ := by
      dsimp only [v_val]; rw [map_sub]; field_simp [hf_F_ne0 idx]
    suffices hgen : ∀ z ∈ maximalIdeal A * I_hat,
        ∃ hz : jA z * (jA (f_hat idx))⁻¹ ∈ V_idx, (⟨jA z * (jA (f_hat idx))⁻¹, hz⟩ : V_idx) ∈ (maximalIdeal A).map φA_V by
      obtain ⟨hz, hmem⟩ := hgen (g_hat idx - f_hat idx) hdiff
      have hsub_eq : (⟨v_val, hv_mem⟩ : V_idx) - 1 = ⟨jA (g_hat idx - f_hat idx) * (jA (f_hat idx))⁻¹, hz⟩ :=
        Subtype.ext hval_eq
      rw [hsub_eq]; exact hmem
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro c hc a ha
      have hdiv : jA a * (jA (f_hat idx))⁻¹ ∈ V_idx := hI_div_V a ha
      refine ⟨by rw [map_mul, mul_assoc]; exact V_idx.mul_mem (φA_V c).2 hdiv, ?_⟩
      have heq : (⟨jA (c * a) * (jA (f_hat idx))⁻¹, by rw [map_mul, mul_assoc]; exact V_idx.mul_mem (φA_V c).2 hdiv⟩ : V_idx) =
          φA_V c * ⟨jA a * (jA (f_hat idx))⁻¹, hdiv⟩ := Subtype.ext (by change jA (c * a) * _ = jA c * _; rw [map_mul, mul_assoc])
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φA_V hc)
    · intro x y ⟨hx, hxm⟩ ⟨hy, hym⟩
      refine ⟨by rw [map_add, add_mul]; exact V_idx.add_mem hx hy, ?_⟩
      have heq : (⟨jA (x + y) * (jA (f_hat idx))⁻¹, by rw [map_add, add_mul]; exact V_idx.add_mem hx hy⟩ : V_idx) =
          ⟨jA x * (jA (f_hat idx))⁻¹, hx⟩ + ⟨jA y * (jA (f_hat idx))⁻¹, hy⟩ :=
        Subtype.ext (by change jA (x + y) * _ = jA x * _ + jA y * _; rw [map_add, add_mul])
      rw [heq]; exact Ideal.add_mem _ hxm hym
  let W : Subalgebra C F_ps := Algebra.adjoin C ((U_idx : Set F_ps) ∪ {u_val⁻¹})
  have hW_eq_V : W = Algebra.adjoin C ((V_idx : Set F_ps) ∪ {v_val⁻¹}) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro x (hxU | rfl)
      · have hU_le : U_idx ≤ Algebra.adjoin C ((V_idx : Set F_ps) ∪ {v_val⁻¹}) := by
          dsimp only [U_idx, hjBlowupChart]
          rw [Algebra.adjoin_le_iff]
          rintro y (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
          · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
          · dsimp only
            rw [hg_zmono i, hg_zmono idx]
            have heq : jA (g_hat i) * (jA (g_hat idx))⁻¹ =
                (jA (g_hat i) * (jA (f_hat idx))⁻¹) * v_val⁻¹ := by
              rw [hv_inv]; dsimp only [u_val]; field_simp [hg_ne0 idx, hf_F_ne0 idx]
            rw [heq]
            exact Subalgebra.mul_mem _
              (Algebra.subset_adjoin (Or.inl (hI_div_V (g_hat i) (hI_eq_J.symm ▸ Ideal.subset_span ⟨i, rfl⟩))))
              (Algebra.subset_adjoin (Or.inr rfl))
        exact hU_le hxU
      · rw [hu_inv]
        exact Algebra.subset_adjoin (Or.inl hv_mem)
    · rw [Algebra.adjoin_le_iff]
      rintro x (hxV | rfl)
      · have hV_le : V_idx ≤ W := by
          dsimp only [V_idx, hjPerturbedChart]
          rw [Algebra.adjoin_le_iff]
          rintro y (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
          · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
          · dsimp only
            change jA (f_hat i) * (jA (f_hat idx))⁻¹ ∈ W
            have heq : jA (f_hat i) * (jA (f_hat idx))⁻¹ =
                (jA (f_hat i) * (jA (g_hat idx))⁻¹) * u_val⁻¹ := by
              rw [hu_inv]; dsimp only [v_val]; field_simp [hg_ne0 idx, hf_F_ne0 idx]
            rw [heq]
            exact Subalgebra.mul_mem _
              (Algebra.subset_adjoin (Or.inl (hJ_div_U (f_hat i) (hI_eq_J ▸ Ideal.subset_span ⟨i, rfl⟩))))
              (Algebra.subset_adjoin (Or.inr rfl))
        exact hV_le hxV
      · rw [hv_inv]
        exact Algebra.subset_adjoin (Or.inl hu_mem)
  have hU_le_W : U_idx ≤ W := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hV_le_W : V_idx ≤ W := fun _ hx => hW_eq_V ▸ Algebra.subset_adjoin (Or.inl hx)
  have hu0 : u_val ≠ 0 := mul_ne_zero (hf_F_ne0 idx) (inv_ne_zero (hg_ne0 idx))
  have hv0 : v_val ≠ 0 := mul_ne_zero (hg_ne0 idx) (inv_ne_zero (hf_F_ne0 idx))
  refine ⟨W, hU_le_W, hV_le_W, ⟨u_val, hu_mem⟩, ⟨v_val, hv_mem⟩, ?_, ?_, ?_, ?_, hv_sub_one⟩
  · exact isUnit_iff_exists_inv.mpr ⟨⟨u_val⁻¹, Algebra.subset_adjoin (Or.inr rfl)⟩,
      Subtype.ext (mul_inv_cancel₀ hu0)⟩
  · have hv_inv_W : v_val⁻¹ ∈ W := by rw [hW_eq_V]; exact Algebra.subset_adjoin (Or.inr rfl)
    exact isUnit_iff_exists_inv.mpr ⟨⟨v_val⁻¹, hv_inv_W⟩, Subtype.ext (mul_inv_cancel₀ hv0)⟩
  · intro z
    obtain ⟨r, k, hrk⟩ := clear_away_subalgebra U_idx u_val hu_mem hu0 z.2
    exact ⟨r, k, Subtype.ext hrk⟩
  · intro z
    have hzV : z.1 ∈ Algebra.adjoin C ((V_idx : Set F_ps) ∪ {v_val⁻¹}) := by
      rw [← hW_eq_V]; exact z.2
    obtain ⟨r, k, hrk⟩ := clear_away_subalgebra V_idx v_val hv_mem hv0 hzV
    exact ⟨r, k, Subtype.ext hrk⟩

/-- Opaque commutative-algebra helper: if `ιU : U →ₐ[C] W` and `ιV : V →ₐ[C] W` sit in a common
`C`-algebra `W` which is the localization of `V` away from `v_el`, and `M'` is a maximal ideal of
`V` with `v_el ∉ M'` and `C ↠ V ⧸ M'`, then `M'_W := M'.map ιV` is prime, contracts back to `M'`,
and contracts to a MAXIMAL ideal of `U`! -/
private lemma isMaximal_comap_of_away_pair
    {C U V W : Type*} [Field C] [CommRing U] [CommRing V] [CommRing W]
    [Algebra C U] [Algebra C V] [Algebra C W]
    (ιU : U →ₐ[C] W) (ιV : V →ₐ[C] W)
    (hιV_inj : Function.Injective ιV)
    (v_el : V) (hv_unit : IsUnit (ιV v_el))
    (hsurj_V : ∀ z : W, ∃ (r : V) (k : ℕ), z * (ιV v_el) ^ k = ιV r)
    (M' : Ideal V) [M'.IsMaximal] (hv_not : v_el ∉ M')
    (hsurj_C : Function.Surjective (algebraMap C (V ⧸ M'))) :
    (M'.map ιV.toRingHom).IsPrime ∧
    (M'.map ιV.toRingHom).comap ιV.toRingHom = M' ∧
    ((M'.map ιV.toRingHom).comap ιU.toRingHom).IsMaximal := by
  let : Algebra V W := ιV.toRingHom.toAlgebra
  have hloc_V_W : IsLocalization (Submonoid.powers v_el) W := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (ιV (v_el ^ k))
      rw [map_pow]; exact hv_unit.pow k
    · intro z
      obtain ⟨r, k, hrk⟩ := hsurj_V z
      exact ⟨⟨r, ⟨_, k, rfl⟩⟩, by change z * ιV (v_el ^ k) = ιV r; rw [map_pow]; exact hrk⟩
    · intro x y h; exact ⟨1, by simp [hιV_inj h]⟩
  have hdisj : Disjoint (Submonoid.powers v_el : Set V) (M' : Set V) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hkM'
    exact hv_not ((inferInstance : M'.IsMaximal).isPrime.mem_of_pow_mem k hkM')
  let M'_W : Ideal W := M'.map ιV.toRingHom
  have hM'W_pr : M'_W.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers v_el) W M' (inferInstance : M'.IsMaximal).isPrime hdisj
  have hM'W_comap : M'_W.comap ιV.toRingHom = M' :=
    ((inferInstance : M'.IsMaximal).eq_of_le (hM'W_pr.comap ιV.toRingHom).ne_top Ideal.le_comap_map).symm
  let M : Ideal U := M'_W.comap ιU.toRingHom
  let φVW : (V ⧸ M') →+* (W ⧸ M'_W) := Ideal.quotientMap (I := M') M'_W ιV.toRingHom hM'W_comap.ge
  have hVW_surj : Function.Surjective φVW := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, k, hrk⟩ := hsurj_V z
    have hvk_not : v_el ^ k ∉ M' := fun h =>
      hv_not ((inferInstance : M'.IsMaximal).isPrime.mem_of_pow_mem k h)
    let : Field (V ⧸ M') := Ideal.Quotient.field M'
    have hq_ne0 : Ideal.Quotient.mk M' (v_el ^ k) ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp hvk_not
    obtain ⟨q_inv, hq_inv⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk M' (v_el ^ k))⁻¹
    refine ⟨Ideal.Quotient.mk M' (r * q_inv), ?_⟩
    have hvk_uW : IsUnit (Ideal.Quotient.mk M'_W (ιV v_el ^ k)) :=
      (hv_unit.pow k).map (Ideal.Quotient.mk M'_W)
    apply hvk_uW.mul_right_cancel
    change Ideal.Quotient.mk M'_W (ιV (r * q_inv)) * Ideal.Quotient.mk M'_W (ιV v_el ^ k) =
      Ideal.Quotient.mk M'_W z * Ideal.Quotient.mk M'_W (ιV v_el ^ k)
    rw [← (Ideal.Quotient.mk M'_W).map_mul, ← (Ideal.Quotient.mk M'_W).map_mul, hrk,
      map_mul ιV, mul_assoc, ← map_pow ιV, ← map_mul ιV]
    have hq1 : q_inv * v_el ^ k - 1 ∈ M' := by
      rw [← Ideal.Quotient.eq, (Ideal.Quotient.mk M').map_mul, hq_inv, inv_mul_cancel₀ hq_ne0]; rfl
    have hq1W : Ideal.Quotient.mk M'_W (ιV (q_inv * v_el ^ k)) = 1 := by
      rw [← (Ideal.Quotient.mk M'_W).map_one, Ideal.Quotient.eq, ← map_one ιV, ← map_sub]
      exact Ideal.mem_map_of_mem ιV.toRingHom hq1
    rw [(Ideal.Quotient.mk M'_W).map_mul, hq1W, mul_one]
  have hVW_inj : Function.Injective φVW := fun x₁ x₂ h => by
    obtain ⟨v₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨v₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    rw [Ideal.Quotient.eq, ← hM'W_comap]
    have h1 : Ideal.Quotient.mk M'_W (ιV v₁) = Ideal.Quotient.mk M'_W (ιV v₂) := h
    rw [Ideal.Quotient.eq, ← map_sub] at h1
    exact h1
  let φUW : (U ⧸ M) →+* (W ⧸ M'_W) := Ideal.quotientMap (I := M) M'_W ιU.toRingHom le_rfl
  have hφUW_inj : Function.Injective φUW := fun x₁ x₂ h => by
    obtain ⟨u₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨u₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    rw [Ideal.Quotient.eq]
    have h1 : Ideal.Quotient.mk M'_W (ιU u₁) = Ideal.Quotient.mk M'_W (ιU u₂) := h
    rw [Ideal.Quotient.eq, ← map_sub] at h1
    exact h1
  have hφUW_surj : Function.Surjective φUW := fun y => by
    obtain ⟨x, rfl⟩ := hVW_surj y
    obtain ⟨c, rfl⟩ := hsurj_C x
    refine ⟨algebraMap C (U ⧸ M) c, ?_⟩
    change Ideal.Quotient.mk M'_W (ιU (algebraMap C U c)) = Ideal.Quotient.mk M'_W (ιV (algebraMap C V c))
    rw [ιU.commutes, ιV.commutes]
  let : Field (V ⧸ M') := Ideal.Quotient.field M'
  let eVW : (V ⧸ M') ≃+* (W ⧸ M'_W) := RingEquiv.ofBijective φVW ⟨hVW_inj, hVW_surj⟩
  let eUW : (U ⧸ M) ≃+* (W ⧸ M'_W) := RingEquiv.ofBijective φUW ⟨hφUW_inj, hφUW_surj⟩
  have hM_max : M.IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient M).mpr
      ((eUW.trans eVW.symm).toMulEquiv.isField (Field.toIsField (V ⧸ M')))
  exact ⟨hM'W_pr, hM'W_comap, hM_max⟩

/-- **Perturbed Hirzebruch-Jung Blowup Chart Smoothness**:
If `f_hat : Fin (F.r + 1) × Fin 3 → CyclicQuotientRing C n q` agrees with `hjGen C F hn`
modulo `(maximalIdeal A)^(2 n^2 r + 1)` and is everywhere nonzero, then `hjPerturbedChart C F f_hat idx`
is 2D smooth (`IsSmoothLocal2D`) at every maximal ideal `M'` lying over `maximalIdeal A` with
residue field `C`! -/
theorem hjBlowupChart_smooth_of_perturbed_gens
    {C : Type*} [Field C] {n q : ℕ} (F : HJFan n q) (hn : 0 < n)
    (idx : Fin (F.r + 1) × Fin 3)
    (f_hat : Fin (F.r + 1) × Fin 3 → CyclicQuotientRing C n q)
    (hf_ne0 : ∀ i, f_hat i ≠ 0)
    (hf_cong : ∀ i, f_hat i - hjGen C F hn i ∈
      (maximalIdeal (CyclicQuotientRing C n q)) ^ (2 * n ^ 2 * F.r + 1))
    (M' : Ideal (hjPerturbedChart C F f_hat idx)) [M'.IsMaximal]
    (hover_V : ∀ a : CyclicQuotientRing C n q, a ∈ maximalIdeal (CyclicQuotientRing C n q) →
      (⟨algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) a.1,
        Algebra.subset_adjoin (Or.inl ⟨a.1, a.2, rfl⟩)⟩ : hjPerturbedChart C F f_hat idx) ∈ M')
    (hsurj_C : Function.Surjective (algebraMap C (hjPerturbedChart C F f_hat idx ⧸ M'))) :
    IsSmoothLocal2D (Localization.AtPrime M') := by
  classical
  let A := CyclicQuotientRing C n q
  let F_ps := FractionRing (PowerSeries (PowerSeries C))
  let U_idx := hjBlowupChart C F idx
  let V_idx := hjPerturbedChart C F f_hat idx
  let jA : A →+* F_ps := (algebraMap (PowerSeries (PowerSeries C)) F_ps).comp A.val.toRingHom
  let φA_V : A →+* V_idx := jA.codRestrict V_idx.toSubring fun a => Algebra.subset_adjoin (Or.inl ⟨a.1, a.2, rfl⟩)
  obtain ⟨W, hU_le_W, hV_le_W, u_el, v_el, hu_unit_W, hv_unit_W, hsurj_U, hsurj_V, hv_sub_one⟩ :=
    hjPerturbedChart_common_away F hn idx f_hat hf_ne0 hf_cong
  let ιU_alg : U_idx →ₐ[C] W := Subalgebra.inclusion hU_le_W
  let ιV_alg : V_idx →ₐ[C] W := Subalgebra.inclusion hV_le_W
  let ιU : U_idx →+* W := ιU_alg.toRingHom
  let ιV : V_idx →+* W := ιV_alg.toRingHom
  have hιU_inj : Function.Injective ιU := fun _ _ h => Subtype.ext (congr_arg (fun w : W => w.1) h)
  have hιV_inj : Function.Injective ιV := fun _ _ h => Subtype.ext (congr_arg (fun w : W => w.1) h)
  have hv_not_M' : v_el ∉ M' := by
    intro hvM'
    have hsub_M' : v_el - 1 ∈ M' :=
      (Ideal.map_le_iff_le_comap.mpr hover_V) hv_sub_one
    have h1_M' : (1 : V_idx) ∈ M' := by
      have h := M'.sub_mem hvM' hsub_M'
      rwa [sub_sub_cancel] at h
    exact (inferInstance : M'.IsMaximal).ne_top (Ideal.eq_top_of_isUnit_mem M' h1_M' isUnit_one)
  obtain ⟨hM'W_pr, hM'W_comap, hM_max⟩ :=
    isMaximal_comap_of_away_pair ιU_alg ιV_alg hιV_inj v_el hv_unit_W hsurj_V M' hv_not_M' hsurj_C
  let M'_W : Ideal W := M'.map ιV
  let M : Ideal U_idx := M'_W.comap ιU
  have : M'_W.IsPrime := hM'W_pr
  have : M.IsMaximal := hM_max
  have hover_U : ∀ f : A, f ∈ maximalIdeal A →
      (⟨algebraMap (PowerSeries (PowerSeries C)) F_ps f.1,
        Algebra.subset_adjoin (Or.inl ⟨f.1, f.2, rfl⟩)⟩ : U_idx) ∈ M := fun f hf => by
    change ιU ⟨jA f, Algebra.subset_adjoin (Or.inl ⟨f.1, f.2, rfl⟩)⟩ ∈ M'_W
    have heq : ιU ⟨jA f, Algebra.subset_adjoin (Or.inl ⟨f.1, f.2, rfl⟩)⟩ = ιV (φA_V f) := Subtype.ext rfl
    rw [heq]
    exact Ideal.mem_map_of_mem ιV (hover_V f hf)
  have : IsSmoothLocal2D (Localization.AtPrime M) :=
    blowupChart_isSmoothLocal2D_over_maximalIdeal C F hn idx M hover_U
  let e_comap : Localization.AtPrime (M'_W.comap ιV) ≃+* Localization.AtPrime M' := by
    have hcongr : ∀ {P Q : Ideal V_idx} [P.IsPrime] [Q.IsPrime], P = Q →
        Localization.AtPrime P ≃+* Localization.AtPrime Q := by
      intro P Q _ _ h; subst h; exact RingEquiv.refl _
    exact hcongr hM'W_comap
  let e1 : Localization.AtPrime M' ≃+* Localization.AtPrime M'_W :=
    e_comap.symm.trans (ringEquiv_localization_of_away ιV hιV_inj v_el hv_unit_W hsurj_V M'_W)
  let e2 : Localization.AtPrime M ≃+* Localization.AtPrime M'_W :=
    ringEquiv_localization_of_away ιU hιU_inj u_el hu_unit_W hsurj_U M'_W
  let e : Localization.AtPrime M ≃+* Localization.AtPrime M' := e2.trans e1.symm
  exact IsSmoothLocal2D.of_ringEquiv (R := Localization.AtPrime M)
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_mul' := map_mul e
      map_add' := map_add e }

end CompletedChartSmoothness

section SingleCyclicQuotientResolution

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

omit [IsAlgClosed C] in
private lemma inv_mem_of_isUnit_subalg {O : Subalgebra C K} {x : O} (hx : IsUnit x) :
    x.1⁻¹ ∈ O := by
  obtain ⟨u, hu⟩ := hx
  have h1 : x.1 * (u⁻¹ : Oˣ).1.1 = 1 :=
    congr_arg Subtype.val (show x * (u⁻¹ : Oˣ).1 = 1 by rw [← hu]; exact Units.mul_inv u)
  have hx0 : x.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have heq : x.1⁻¹ = (u⁻¹ : Oˣ).1.1 := by
    apply mul_left_cancel₀ hx0
    rw [mul_inv_cancel₀ hx0, h1]
  exact heq ▸ (u⁻¹ : Oˣ).1.2

/-- Transport `Module.FaithfullyFlat R Rhat` across a ring equivalence `e : Rhat ≃+* A` to
`A` equipped with the algebra structure `e.toRingHom.comp (algebraMap R Rhat)`. -/
private lemma faithfullyFlat_of_ringEquiv
    {R Rhat A : Type*} [CommRing R] [CommRing Rhat] [CommRing A]
    [Algebra R Rhat] [Module.FaithfullyFlat R Rhat]
    (e : Rhat ≃+* A) :
    letI : Algebra R A := (e.toRingHom.comp (algebraMap R Rhat)).toAlgebra
    Module.FaithfullyFlat R A := by
  let : Algebra R A := (e.toRingHom.comp (algebraMap R Rhat)).toAlgebra
  let eLin : Rhat ≃ₗ[R] A :=
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := e.map_add
      map_smul' := fun r x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, e.map_mul]; rfl }
  exact Module.FaithfullyFlat.of_linearEquiv (R := R) (M := Rhat) eLin.symm

/-- For a Noetherian local ring `R` and a ring equiv `e : AdicCompletion (maximalIdeal R) R ≃+* A`:
1. `(maximalIdeal R).map φ = maximalIdeal A` where `φ = e ∘ algebraMap R Rhat`.
2. For every `k : ℕ` and `a : A`, there exists `r : R` with `a - φ r ∈ (maximalIdeal A) ^ k`. -/
private lemma completion_ringEquiv_props
    {R A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing A] [IsLocalRing A]
    (e : AdicCompletion (maximalIdeal R) R ≃+* A) :
    let φ : R →+* A := e.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))
    (maximalIdeal R).map φ = maximalIdeal A ∧
    ∀ (k : ℕ) (a : A), ∃ r : R, a - φ r ∈ (maximalIdeal A) ^ k := by
  let Rhat := AdicCompletion (maximalIdeal R) R
  let φ : R →+* A := e.toRingHom.comp (algebraMap R Rhat)
  have he_max : (maximalIdeal Rhat).map e.toRingHom = maximalIdeal A := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact ((IsLocalRing.mem_maximalIdeal _).mp hx) (by
        have h1 := hu.map e.symm.toRingHom
        change IsUnit (e.symm (e x)) at h1
        rwa [e.symm_apply_apply] at h1)
    · intro y hy
      have hx : e.symm y ∈ maximalIdeal Rhat := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact ((IsLocalRing.mem_maximalIdeal _).mp hy) (by
          have h1 := hu.map e.toRingHom
          change IsUnit (e (e.symm y)) at h1
          rwa [e.apply_symm_apply] at h1)
      have hmem : e (e.symm y) ∈ (maximalIdeal Rhat).map e.toRingHom :=
        Ideal.mem_map_of_mem e.toRingHom hx
      rwa [e.apply_symm_apply] at hmem
  have hmap_max : (maximalIdeal R).map φ = maximalIdeal A := by
    dsimp only [φ]
    rw [← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map (R := R), he_max]
  refine ⟨hmap_max, fun k a => ?_⟩
  let x : Rhat := e.symm a
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) k x)
  refine ⟨r, ?_⟩
  have heval_eq : AdicCompletion.eval (maximalIdeal R) R k (x - algebraMap R Rhat r) = 0 := by
    have h1 : AdicCompletion.evalₐ (maximalIdeal R) k (x - algebraMap R Rhat r) = 0 := by
      rw [map_sub, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, Algebra.algebraMap_self,
        RingHom.id_apply, hr, sub_self]
    have h2 := AdicCompletion.factor_evalₐ_eq_eval (maximalIdeal R) (n := k) (x - algebraMap R Rhat r) (by simp)
    rw [h1, map_zero] at h2
    exact h2.symm
  have hker : x - algebraMap R Rhat r ∈ ((maximalIdeal R) ^ k).map (algebraMap R Rhat) := by
    have hsmul : x - algebraMap R Rhat r ∈ ((maximalIdeal R) ^ k • (⊤ : Submodule R Rhat)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal R).fg_of_isNoetherianRing]
      exact heval_eq
    rw [Ideal.smul_top_eq_map] at hsmul
    exact hsmul
  have hmemA : e (x - algebraMap R Rhat r) ∈ (maximalIdeal A) ^ k := by
    rw [← hmap_max, ← Ideal.map_pow]
    dsimp only [φ]
    rw [← Ideal.map_map]
    exact Ideal.mem_map_of_mem e.toRingHom hker
  rwa [e.map_sub, e.apply_symm_apply] at hmemA

omit [IsAlgClosed C] in
/-- Adjoining a finite family of elements of `K` to a `C`-subalgebra `R` yields a finite-type
`R`-algebra (hence Noetherian when `R` is Noetherian). -/
private lemma finiteType_adjoin_finset {ι : Type*} [Fintype ι] (R : Subalgebra C K) (g : ι → K) :
    let B : Subalgebra C K := Algebra.adjoin C ((R : Set K) ∪ Set.range g)
    letI : Algebra R B := (Subalgebra.inclusion (fun _ hx => Algebra.subset_adjoin (Or.inl hx))).toRingHom.toAlgebra
    Algebra.FiniteType R B := by
  classical
  let B : Subalgebra C K := Algebra.adjoin C ((R : Set K) ∪ Set.range g)
  have hR_le_B : R ≤ B := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let : Algebra R B := (Subalgebra.inclusion hR_le_B).toRingHom.toAlgebra
  refine ⟨Finset.univ.image (fun i : ι => (⟨g i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩ : B)), ?_⟩
  rw [eq_top_iff]
  intro b _
  have hmem : b.1 ∈ (Algebra.adjoin R (Finset.univ.image g : Set K)) := by
    refine Algebra.adjoin_induction ?_ (fun c => Subalgebra.algebraMap_mem _ (algebraMap C R c))
      (fun _ _ _ _ hx hy => Subalgebra.add_mem _ hx hy)
      (fun _ _ _ _ hx hy => Subalgebra.mul_mem _ hx hy) b.2
    rintro w (hw | ⟨i, rfl⟩)
    · exact Subalgebra.algebraMap_mem _ (⟨w, hw⟩ : R)
    · exact Algebra.subset_adjoin (by simp)
  have hsub_in : ∀ x ∈ Algebra.adjoin R (Finset.univ.image g : Set K), x ∈ B := fun x hx => by
    refine Algebra.adjoin_induction ?_ (fun r => hR_le_B r.2)
      (fun _ _ _ _ h1 h2 => B.add_mem h1 h2) (fun _ _ _ _ h1 h2 => B.mul_mem h1 h2) hx
    rintro _ hw; simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hw
    obtain ⟨i, rfl⟩ := hw; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hlift : ∀ x (hx : x ∈ Algebra.adjoin R (Finset.univ.image g : Set K)),
      (⟨x, hsub_in x hx⟩ : B) ∈ Algebra.adjoin R
        ((Finset.univ.image (fun i : ι => (⟨g i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩ : B)) : Set B)) := by
    intro x hx
    refine Algebra.adjoin_induction ?_ (fun r => Subalgebra.algebraMap_mem _ r)
      (fun _ _ _ _ ihu ihv => Subalgebra.add_mem _ ihu ihv)
      (fun _ _ _ _ ihu ihv => Subalgebra.mul_mem _ ihu ihv) hx
    rintro w hw
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hw
    obtain ⟨i, rfl⟩ := hw
    exact Algebra.subset_adjoin (by simp)
  exact hlift b.1 hmem

/-- Opaque helper: if `ι : B →+* V` induces bijections `B / N^k ≃ V / M'^k` for all `k`,
`B` is a Noetherian domain, `C` surjects onto `V / M'`, and `Localization.AtPrime M'` is
2D smooth, then `Localization.AtPrime N` is 2D smooth. -/
private lemma isSmoothLocal2D_of_adicQuot_bijective
    {C B V : Type*} [Field C] [CommRing B] [CommRing V] [Algebra C B] [Algebra C V]
    [IsNoetherianRing B] [IsDomain B]
    (N : Ideal B) [N.IsMaximal] (M' : Ideal V) [M'.IsMaximal]
    (ι : B →+* V) (hNM' : N.map ι = M')
    (hbij_k : ∀ k : ℕ, Function.Bijective
      (Ideal.quotientMap (I := N ^ k) (M' ^ k) ι (by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hNM'])))
    (hC_V_surj : Function.Surjective (algebraMap C (V ⧸ M')))
    (hVM'_sm : IsSmoothLocal2D (Localization.AtPrime M')) :
    IsSmoothLocal2D (Localization.AtPrime N) := by
  classical
  have : IsSmoothLocal2D (Localization.AtPrime M') := hVM'_sm
  have hC_res_surj : Function.Surjective (algebraMap C (ResidueField (Localization.AtPrime M'))) := by
    have hbij1 := quotient_localization_atMaximal_bijective M' 1
    let e1 : (V ⧸ M' ^ 1) ≃+*
        (Localization.AtPrime M' ⧸ maximalIdeal (Localization.AtPrime M') ^ 1) :=
      RingEquiv.ofBijective _ hbij1
    let eRes : (V ⧸ M') ≃+* ResidueField (Localization.AtPrime M') :=
      (Ideal.quotEquivOfEq (pow_one M').symm).trans
        (e1.trans (Ideal.quotEquivOfEq (pow_one (maximalIdeal (Localization.AtPrime M')))))
    intro z
    obtain ⟨y, rfl⟩ := eRes.surjective z
    obtain ⟨c, rfl⟩ := hC_V_surj y
    refine ⟨c, ?_⟩
    change Ideal.Quotient.mk (maximalIdeal (Localization.AtPrime M'))
        (algebraMap C (Localization.AtPrime M') c) =
      Ideal.Quotient.mk (maximalIdeal (Localization.AtPrime M'))
        (algebraMap V (Localization.AtPrime M') (algebraMap C V c))
    rw [IsScalarTower.algebraMap_apply C V (Localization.AtPrime M') c]
  have : IsSmoothLocal2D
      (AdicCompletion (maximalIdeal (Localization.AtPrime M')) (Localization.AtPrime M')) :=
    isSmoothLocal2D_adicCompletion hC_res_surj
  let e_BN_B : AdicCompletion N B ≃+*
      AdicCompletion (maximalIdeal (Localization.AtPrime N)) (Localization.AtPrime N) :=
    adicCompletion_localization_atMaximal_equiv N
  let e_B_V : AdicCompletion N B ≃+* AdicCompletion M' V :=
    adicCompletion_ringEquiv_of_quot N M' ι hNM'.le hbij_k
  let e_V_VM : AdicCompletion M' V ≃+*
      AdicCompletion (maximalIdeal (Localization.AtPrime M')) (Localization.AtPrime M') :=
    adicCompletion_localization_atMaximal_equiv M'
  let e_BN_VM : AdicCompletion (maximalIdeal (Localization.AtPrime N)) (Localization.AtPrime N) ≃+*
      AdicCompletion (maximalIdeal (Localization.AtPrime M')) (Localization.AtPrime M') :=
    e_BN_B.symm.trans (e_B_V.trans e_V_VM)
  have hBN_hat_sm : IsSmoothLocal2D
      (AdicCompletion (maximalIdeal (Localization.AtPrime N)) (Localization.AtPrime N)) :=
    IsSmoothLocal2D.of_ringEquiv e_BN_VM.symm
  have : IsNoetherianRing (Localization.AtPrime N) :=
    IsLocalization.isNoetherianRing N.primeCompl _ inferInstance
  have : IsDomain (Localization.AtPrime N) :=
    IsLocalization.isDomain_localization N.primeCompl_le_nonZeroDivisors
  exact isSmoothLocal2D_of_adicCompletion hBN_hat_sm

omit [IsAlgClosed C] in
/-- Part 1a of the blowup-chart smoothness bridge: constructs the chart comparison homomorphism
`ι : B_idx →+* hjPerturbedChart C F f_hat idx` and the base-change isomorphism
`μ : A ⊗[Q₀] B_idx ≃+* V_idx`. -/
private lemma blowup_chart_tensor_equiv
    {X : ProjModel C K} (Q₀ : X.ClosedPt)
    {n q : ℕ} (F : HJFan n q)
    (eQ₀ : AdicCompletion (maximalIdeal Q₀.1) Q₀.1 ≃+* CyclicQuotientRing C n q)
    (f : Fin (F.r + 1) × Fin 3 → Q₀.1)
    (hf_ne0 : ∀ i, f i ≠ 0)
    (idx : Fin (F.r + 1) × Fin 3) :
    let B_idx : Subalgebra C K :=
      Algebra.adjoin C ((Q₀.1 : Set K) ∪ Set.range (fun i => (f i).1 * (f idx).1⁻¹))
    let φ : Q₀.1 →+* CyclicQuotientRing C n q :=
      eQ₀.toRingHom.comp (algebraMap Q₀.1 (AdicCompletion (maximalIdeal Q₀.1) Q₀.1))
    let f_hat : Fin (F.r + 1) × Fin 3 → CyclicQuotientRing C n q := fun i => φ (f i)
    let V_idx : Subalgebra C (FractionRing (PowerSeries (PowerSeries C))) :=
      hjPerturbedChart C F f_hat idx
    letI : Algebra Q₀.1 (CyclicQuotientRing C n q) := φ.toAlgebra
    letI : Algebra Q₀.1 B_idx :=
      (Subalgebra.inclusion (fun _ hx => Algebra.subset_adjoin (Or.inl hx))).toRingHom.toAlgebra
    (∀ i, f_hat i ≠ 0) ∧
    ∃ (ι : B_idx →+* V_idx) (μ : CyclicQuotientRing C n q ⊗[Q₀.1] B_idx ≃+* V_idx),
      (∀ r : Q₀.1,
        (⟨algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) (φ r).1,
          Algebra.subset_adjoin (Or.inl ⟨(φ r).1, (φ r).2, rfl⟩)⟩ : V_idx) =
          ι (algebraMap Q₀.1 B_idx r)) ∧
      (∀ (a : CyclicQuotientRing C n q) (b : B_idx),
        μ (a ⊗ₜ[Q₀.1] b) =
          ⟨algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) a.1,
            Algebra.subset_adjoin (Or.inl ⟨a.1, a.2, rfl⟩)⟩ * ι b) := by
  classical
  let A := CyclicQuotientRing C n q
  let F_ps := FractionRing (PowerSeries (PowerSeries C))
  let R := Q₀.1
  have : IsLocalRing R := inferInstance
  have : IsNoetherianRing R := inferInstance
  have : IsFractionRing R K := inferInstance
  let φ : R →+* A := eQ₀.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))
  have : Module.Flat R (AdicCompletion (maximalIdeal R) R) := AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
  have : Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let : Algebra R A := φ.toAlgebra
  have : Module.FaithfullyFlat R A := faithfullyFlat_of_ringEquiv eQ₀
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hmem : r ∈ ((⊥ : Ideal R).map (algebraMap R A)).comap (algebraMap R A) := by
      rw [Ideal.mem_comap]
      change φ r ∈ _
      rw [hr]; exact zero_mem _
    rwa [Ideal.comap_map_eq_self_of_faithfullyFlat (⊥ : Ideal R), Ideal.mem_bot] at hmem
  let jA : A →+* F_ps := (algebraMap (PowerSeries (PowerSeries C)) F_ps).comp A.val.toRingHom
  have hjA_inj : Function.Injective jA := fun a₁ a₂ h =>
    Subtype.ext (IsFractionRing.injective (PowerSeries (PowerSeries C)) F_ps h)
  let B_idx : Subalgebra C K :=
    Algebra.adjoin C ((Q₀.1 : Set K) ∪ Set.range (fun i => (f i).1 * (f idx).1⁻¹))
  let f_hat : Fin (F.r + 1) × Fin 3 → A := fun i => φ (f i)
  have hf_hat_ne0 : ∀ i, f_hat i ≠ 0 := fun i => (map_ne_zero_iff φ hφ_inj).mpr (hf_ne0 i)
  let V_idx : Subalgebra C F_ps := hjPerturbedChart C F f_hat idx
  have hR_le_B : R ≤ B_idx := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let : Algebra R B_idx := (Subalgebra.inclusion hR_le_B).toRingHom.toAlgebra
  have hB_clear : ∀ b : B_idx, ∃ (k : ℕ) (r : R), b.1 * (f idx).1 ^ k = r.1 := fun b => by
    refine Algebra.adjoin_induction ?_ (fun c => ⟨0, algebraMap C R c, by simp⟩)
      (fun x y _ _ ⟨k₁, r₁, h₁⟩ ⟨k₂, r₂, h₂⟩ =>
        ⟨k₁ + k₂, r₁ * f idx ^ k₂ + r₂ * f idx ^ k₁, by
          change (x + y) * (f idx).1 ^ (k₁ + k₂) = r₁.1 * (f idx).1 ^ k₂ + r₂.1 * (f idx).1 ^ k₁
          rw [pow_add, add_mul, ← mul_assoc, h₁, mul_comm ((f idx).1 ^ k₁), ← mul_assoc, h₂]⟩)
      (fun x y _ _ ⟨k₁, r₁, h₁⟩ ⟨k₂, r₂, h₂⟩ =>
        ⟨k₁ + k₂, r₁ * r₂, by
          change x * y * (f idx).1 ^ (k₁ + k₂) = r₁.1 * r₂.1
          rw [pow_add, ← h₁, ← h₂]; ring⟩) b.2
    rintro w (hw | ⟨i, rfl⟩)
    · exact ⟨0, ⟨w, hw⟩, by simp⟩
    · exact ⟨1, f i, by
        have hne : (f idx).1 ≠ 0 := fun h0 => hf_ne0 idx (Subtype.ext h0)
        rw [pow_one, mul_assoc, inv_mul_cancel₀ hne, mul_one]⟩
  have hK_units : ∀ s : nonZeroDivisors R, IsUnit (jA (φ s.1)) := fun s =>
    IsUnit.mk0 _ ((map_ne_zero_iff jA hjA_inj).mpr ((map_ne_zero_iff φ hφ_inj).mpr (nonZeroDivisors.ne_zero s.2)))
  let ψ : K →+* F_ps := IsLocalization.lift (M := nonZeroDivisors R) (g := jA.comp φ) hK_units
  have hψ_R : ∀ r : R, ψ r.1 = jA (φ r) := fun r => IsLocalization.lift_eq hK_units r
  have hψ_B_mem : ∀ b : B_idx, ψ b.1 ∈ V_idx := fun b => by
    refine Algebra.adjoin_induction ?_ ?_ (fun x y _ _ hx hy => by rw [map_add]; exact V_idx.add_mem hx hy)
      (fun x y _ _ hx hy => by rw [map_mul]; exact V_idx.mul_mem hx hy) b.2
    · rintro w (hw | ⟨i, rfl⟩)
      · rw [show ψ w = jA (φ ⟨w, hw⟩) from hψ_R ⟨w, hw⟩]
        exact Algebra.subset_adjoin (Or.inl ⟨(φ ⟨w, hw⟩).1, (φ ⟨w, hw⟩).2, rfl⟩)
      · rw [map_mul, map_inv₀, hψ_R (f i), hψ_R (f idx)]
        exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    · intro c
      have hcR : (algebraMap C K c) = (algebraMap C R c).1 := rfl
      rw [hcR, hψ_R]
      exact Algebra.subset_adjoin (Or.inl ⟨(φ (algebraMap C R c)).1, (φ (algebraMap C R c)).2, rfl⟩)
  let ι : B_idx →+* V_idx := (ψ.comp B_idx.val.toRingHom).codRestrict V_idx.toSubring (fun b => hψ_B_mem b)
  let φA_V : A →+* V_idx := jA.codRestrict V_idx.toSubring fun a => Algebra.subset_adjoin (Or.inl ⟨a.1, a.2, rfl⟩)
  have hcompat : ∀ r : R, φA_V (φ r) = ι (algebraMap R B_idx r) := fun r => Subtype.ext (hψ_R r).symm
  have hgen_V : ∀ v : V_idx, v ∈ Subring.closure (Set.range φA_V ∪ Set.range ι) := fun v => by
    suffices ∀ z ∈ V_idx, ∀ hz : z ∈ V_idx, (⟨z, hz⟩ : V_idx) ∈ Subring.closure (Set.range φA_V ∪ Set.range ι) from
      this v.1 v.2 v.2
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_
      (fun x y hx hy ihx ihy _ => Subring.add_mem _ (ihx hx) (ihy hy))
      (fun x y hx hy ihx ihy _ => Subring.mul_mem _ (ihx hx) (ihy hy)) hz
    · rintro w (⟨a, ha, rfl⟩ | ⟨i, rfl⟩) _
      · exact Subring.subset_closure (Or.inl ⟨⟨a, ha⟩, Subtype.ext rfl⟩)
      · let bi : B_idx := ⟨(f i).1 * (f idx).1⁻¹, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
        refine Subring.subset_closure (Or.inr ⟨bi, Subtype.ext ?_⟩)
        change ψ ((f i).1 * (f idx).1⁻¹) = _
        rw [map_mul, map_inv₀, hψ_R (f i), hψ_R (f idx)]; rfl
    · intro c _
      exact Subring.subset_closure (Or.inl ⟨algebraMap C A c, Subtype.ext rfl⟩)
  obtain ⟨μ, hμ⟩ := tensor_equiv_blowup_chart (R := R) (A := A) (B := B_idx) (V := V_idx)
    jA hjA_inj hφ_inj B_idx.val.toRingHom (fun _ _ h => Subtype.ext h) (fun _ => rfl)
    (f idx) (hf_ne0 idx) hB_clear V_idx.val.toRingHom (fun _ _ h => Subtype.ext h)
    φA_V ι (fun _ => rfl) hcompat
    (fun b k r hkr => by
      change ψ b.1 * (jA (φ (f idx))) ^ k = jA (φ r)
      rw [← hψ_R (f idx), ← hψ_R r, ← map_pow, ← map_mul]
      exact congr_arg ψ hkr)
    hgen_V
  exact ⟨hf_hat_ne0, ι, μ, hcompat, hμ⟩

/-- Opaque helper for Part 1b: deduces maximality of `N.map ι`, `N^k`-quotient bijectivity,
lying-over `mA`, and `C`-surjectivity onto `V ⧸ N.map ι` with opaque ring variables so `whnf`
never unfolds `Subalgebra` or `FractionRing`. -/
private lemma quot_surj_of_tensor_equiv
    {C R A B V : Type*} [Field C] [CommRing R] [CommRing A] [CommRing B] [CommRing V]
    [Algebra C R] [Algebra C A] [Algebra C B] [Algebra C V]
    [Algebra R A] [Algebra R B] [Module.FaithfullyFlat R A] [IsScalarTower C R B]
    (φA_V : A →+* V) (ι : B →+* V)
    (hcompat : ∀ r : R, φA_V (algebraMap R A r) = ι (algebraMap R B r))
    (μ : A ⊗[R] B ≃+* V) (hμ : ∀ a b, μ (a ⊗ₜ[R] b) = φA_V a * ι b)
    (mR : Ideal R) (mA : Ideal A) (N : Ideal B) [N.IsMaximal]
    (hmN : mR.map (algebraMap R B) ≤ N)
    (hmap_max : mR.map (algebraMap R A) = mA)
    (hsurj_A : ∀ (k : ℕ) (a : A), ∃ r : R, a - algebraMap R A r ∈ mA ^ k)
    (hC_A_res : ∀ a : A, ∃ c : C, a - algebraMap C A c ∈ mA)
    (hφA_C : ∀ c : C, φA_V (algebraMap C A c) = algebraMap C V c)
    (hC_B_res : ∀ b : B, ∃ c : C, b - algebraMap C B c ∈ N) :
    (N.map ι).IsMaximal ∧
    (∀ k : ℕ, Function.Bijective
      (Ideal.quotientMap (I := N ^ k) ((N.map ι) ^ k) ι (by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]))) ∧
    (∀ a : A, a ∈ mA → φA_V a ∈ N.map ι) ∧
    Function.Surjective (algebraMap C (V ⧸ N.map ι)) := by
  classical
  have hbij_k : ∀ k : ℕ, Function.Bijective
      (Ideal.quotientMap (I := N ^ k) ((N.map ι) ^ k) ι (by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow])) :=
    fun k => quotient_pow_bijective_of_tensor_equiv ι φA_V hcompat μ hμ mR N hmN
      (fun m a => by rw [hmap_max]; exact hsurj_A m a) k
  let M' : Ideal V := N.map ι
  let e1 : (B ⧸ N) ≃+* (V ⧸ M') :=
    (Ideal.quotEquivOfEq (pow_one N).symm).trans
      ((RingEquiv.ofBijective _ (hbij_k 1)).trans (Ideal.quotEquivOfEq (pow_one M')))
  let : Field (B ⧸ N) := Ideal.Quotient.field N
  have hM'_max : M'.IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient M').mpr
      (e1.symm.toMulEquiv.isField (Field.toIsField (B ⧸ N)))
  have hover_V : ∀ a : A, a ∈ mA → φA_V a ∈ M' := fun a ha => by
    have h1 : mA.map φA_V ≤ M' := by
      rw [← hmap_max, Ideal.map_map]
      have hcomp : φA_V.comp (algebraMap R A) = ι.comp (algebraMap R B) := RingHom.ext hcompat
      rw [hcomp, ← Ideal.map_map]
      exact Ideal.map_mono hmN
    exact h1 (Ideal.mem_map_of_mem φA_V ha)
  have hC_V_surj : Function.Surjective (algebraMap C (V ⧸ M')) := by
    intro y
    obtain ⟨x, rfl⟩ := e1.surjective y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c₀, hb_mod⟩ := hC_B_res b
    have hEq_b : Ideal.Quotient.mk N b = Ideal.Quotient.mk N (algebraMap R B (algebraMap C R c₀)) := by
      rw [← IsScalarTower.algebraMap_apply C R B c₀]
      exact Ideal.Quotient.eq.mpr hb_mod
    obtain ⟨c₁, ha⟩ := hC_A_res (algebraMap R A (algebraMap C R c₀))
    refine ⟨c₁, ?_⟩
    rw [hEq_b]
    have he1_mk : e1 (Ideal.Quotient.mk N (algebraMap R B (algebraMap C R c₀))) =
        Ideal.Quotient.mk M' (ι (algebraMap R B (algebraMap C R c₀))) := rfl
    rw [he1_mk, IsScalarTower.algebraMap_apply C V (V ⧸ M'), Ideal.Quotient.algebraMap_eq,
      ← hφA_C c₁, ← hcompat, Ideal.Quotient.eq, ← φA_V.map_sub]
    exact M'.neg_mem_iff.mp (by rw [← φA_V.map_neg, neg_sub]; exact hover_V _ ha)
  exact ⟨hM'_max, hbij_k, hover_V, hC_V_surj⟩

/-- Part 1b of the blowup-chart smoothness bridge: given `ι` and `μ` from `blowup_chart_tensor_equiv`,
establishes bijectivity on all `N^k`-quotients, maximality of `N` and `M' = N.map ι`, and
`C`-surjectivity onto `V_idx ⧸ M'`. -/
private lemma blowup_chart_perturbed_bridge
    {X : ProjModel C K} (Q₀ : X.ClosedPt)
    {n q : ℕ} (F : HJFan n q)
    (eQ₀ : AdicCompletion (maximalIdeal Q₀.1) Q₀.1 ≃+* CyclicQuotientRing C n q)
    (f : Fin (F.r + 1) × Fin 3 → Q₀.1)
    (hf_ne0 : ∀ i, f i ≠ 0)
    (idx : Fin (F.r + 1) × Fin 3)
    {X' : ProjModel C K} (Q' : X'.ClosedPt)
    (hle : Q₀.1 ≤ Q'.1)
    (hB_le : Algebra.adjoin C ((Q₀.1 : Set K) ∪
      Set.range (fun i => (f i).1 * (f idx).1⁻¹)) ≤ Q'.1) :
    let B_idx : Subalgebra C K :=
      Algebra.adjoin C ((Q₀.1 : Set K) ∪ Set.range (fun i => (f i).1 * (f idx).1⁻¹))
    let f_hat : Fin (F.r + 1) × Fin 3 → CyclicQuotientRing C n q :=
      fun i => eQ₀ (algebraMap Q₀.1 (AdicCompletion (maximalIdeal Q₀.1) Q₀.1) (f i))
    let V_idx : Subalgebra C (FractionRing (PowerSeries (PowerSeries C))) :=
      hjPerturbedChart C F f_hat idx
    let N : Ideal B_idx := (maximalIdeal Q'.1).comap (Subalgebra.inclusion hB_le).toRingHom
    (∀ i, f_hat i ≠ 0) ∧
    ∃ (ι : B_idx →+* V_idx),
      N.IsMaximal ∧ (N.map ι).IsMaximal ∧
      (∀ k : ℕ, Function.Bijective
        (Ideal.quotientMap (I := N ^ k) ((N.map ι) ^ k) ι (by
          rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]))) ∧
      (∀ a : CyclicQuotientRing C n q, a ∈ maximalIdeal (CyclicQuotientRing C n q) →
        (⟨algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) a.1,
          Algebra.subset_adjoin (Or.inl ⟨a.1, a.2, rfl⟩)⟩ : V_idx) ∈ N.map ι) ∧
      Function.Surjective (algebraMap C (V_idx ⧸ N.map ι)) := by
  classical
  let A := CyclicQuotientRing C n q
  let F_ps := FractionRing (PowerSeries (PowerSeries C))
  let R := Q₀.1
  have : IsLocalRing R := inferInstance
  have : IsNoetherianRing R := inferInstance
  let φ : R →+* A := eQ₀.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))
  have hcomp_props := completion_ringEquiv_props eQ₀
  have hmap_max : (maximalIdeal R).map φ = maximalIdeal A := hcomp_props.1
  have hsurj_A : ∀ (k : ℕ) (a : A), ∃ r : R, a - φ r ∈ (maximalIdeal A) ^ k := hcomp_props.2
  have : Module.Flat R (AdicCompletion (maximalIdeal R) R) := AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
  have : Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let : Algebra R A := φ.toAlgebra
  have : Module.FaithfullyFlat R A := faithfullyFlat_of_ringEquiv eQ₀
  let B_idx : Subalgebra C K :=
    Algebra.adjoin C ((Q₀.1 : Set K) ∪ Set.range (fun i => (f i).1 * (f idx).1⁻¹))
  let f_hat : Fin (F.r + 1) × Fin 3 → A := fun i => φ (f i)
  let V_idx : Subalgebra C F_ps := hjPerturbedChart C F f_hat idx
  have hR_le_B : R ≤ B_idx := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let : Algebra R B_idx := (Subalgebra.inclusion hR_le_B).toRingHom.toAlgebra
  have : IsScalarTower C R B_idx := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hf_hat_ne0, ι, μ, hcompat, hμ⟩ := blowup_chart_tensor_equiv Q₀ F eQ₀ f hf_ne0 idx
  let jA : A →+* F_ps := (algebraMap (PowerSeries (PowerSeries C)) F_ps).comp A.val.toRingHom
  let φA_V : A →+* V_idx := jA.codRestrict V_idx.toSubring fun a => Algebra.subset_adjoin (Or.inl ⟨a.1, a.2, rfl⟩)
  let N : Ideal B_idx := (maximalIdeal Q'.1).comap (Subalgebra.inclusion hB_le).toRingHom
  have hN_max : N.IsMaximal := by
    let evB : B_idx →ₐ[C] C := Q'.ev.comp (Subalgebra.inclusion hB_le)
    have hker : RingHom.ker evB.toRingHom = N := by
      ext b; exact ProjModel.ClosedPt.ev_eq_zero_iff Q' ⟨b.1, hB_le b.2⟩
    have hsurj : Function.Surjective evB := fun c => ⟨algebraMap C B_idx c, evB.commutes c⟩
    let eQ : (B_idx ⧸ N) ≃+* C :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient N).mpr
      (eQ.toMulEquiv.isField (Field.toIsField C))
  have : N.IsMaximal := hN_max
  have hmN : (maximalIdeal R).map (algebraMap R B_idx) ≤ N := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    exact (ProjModel.ClosedPt.isDominatedBy_of_closedPt Q₀ Q' hle).2 r hr
  have hC_A_res : ∀ a : A, ∃ c : C, a - algebraMap C A c ∈ maximalIdeal A := fun a => by
    refine ⟨PowerSeries.coeff 0 (PowerSeries.coeff 0 a.1), ?_⟩
    rw [CyclicQuotientRing.mem_maximalIdeal_iff]
    have hc_val : (algebraMap C A (PowerSeries.coeff 0 (PowerSeries.coeff 0 a.1))).1 =
        PowerSeries.C (PowerSeries.C (PowerSeries.coeff 0 (PowerSeries.coeff 0 a.1))) := by
      simp [PowerSeries.algebraMap_apply, PowerSeries.C_eq_algebraMap]
    rw [Subalgebra.coe_sub, hc_val]; simp
  have hφA_C : ∀ c : C, φA_V (algebraMap C A c) = algebraMap C V_idx c := fun c => by
    apply Subtype.ext
    change algebraMap (PowerSeries (PowerSeries C)) F_ps (algebraMap C (PowerSeries (PowerSeries C)) c) =
      algebraMap C F_ps c
    exact (IsScalarTower.algebraMap_apply C (PowerSeries (PowerSeries C)) F_ps c).symm
  have hC_B_res : ∀ b : B_idx, ∃ c : C, b - algebraMap C B_idx c ∈ N := fun b =>
    ⟨Q'.ev ⟨b.1, hB_le b.2⟩, ProjModel.ClosedPt.sub_ev_mem_maximalIdeal Q' ⟨b.1, hB_le b.2⟩⟩
  obtain ⟨hM'_max, hbij_k, hover_V, hC_V_surj⟩ :=
    quot_surj_of_tensor_equiv φA_V ι hcompat μ hμ (maximalIdeal R) (maximalIdeal A) N
      hmN hmap_max hsurj_A hC_A_res hφA_C hC_B_res
  exact ⟨hf_hat_ne0, ι, hN_max, hM'_max, hbij_k, hover_V, hC_V_surj⟩

/-- **Local Smoothness Bridge for Blowup Chart `B_idx` Over `Q₀`**:
Given a closed point `Q₀` of `X` with `eQ₀ : AdicCompletion (maximalIdeal Q₀.1) Q₀.1 ≃+* A`
(`A = CyclicQuotientRing C n q`), perturbed generators `f : ιHJ → Q₀.1` matching `hjGen C F hn`
modulo `mA^(2 n^2 r + 1)`, and a closed point `Q'` of a dominating model whose ring equals
`locSubalgebra B_idx N` (with `N` maximal over `maximalIdeal Q₀.1`), `Q'.1` is `IsSmoothLocal2D`! -/
private lemma isSmoothLocal2D_of_blowup_chart_over_cyclic
    {X : ProjModel C K} (Q₀ : X.ClosedPt)
    {n q : ℕ} (F : HJFan n q) (hn : 0 < n)
    (eQ₀ : AdicCompletion (maximalIdeal Q₀.1) Q₀.1 ≃+* CyclicQuotientRing C n q)
    (f : Fin (F.r + 1) × Fin 3 → Q₀.1)
    (hf_ne0 : ∀ i, f i ≠ 0)
    (hf_cong : ∀ i,
      eQ₀ (algebraMap Q₀.1 (AdicCompletion (maximalIdeal Q₀.1) Q₀.1) (f i)) - hjGen C F hn i ∈
        (maximalIdeal (CyclicQuotientRing C n q)) ^ (2 * n ^ 2 * F.r + 1))
    (idx : Fin (F.r + 1) × Fin 3)
    {X' : ProjModel C K} (Q' : X'.ClosedPt)
    (hle : Q₀.1 ≤ Q'.1)
    (hB_le : Algebra.adjoin C ((Q₀.1 : Set K) ∪
      Set.range (fun i => (f i).1 * (f idx).1⁻¹)) ≤ Q'.1)
    (hQ'_eq : Q'.1 = @locSubalgebra C K _ _ _
      (Algebra.adjoin C ((Q₀.1 : Set K) ∪ Set.range (fun i => (f i).1 * (f idx).1⁻¹)))
      ((maximalIdeal Q'.1).comap (Subalgebra.inclusion hB_le).toRingHom)
      ((Ideal.IsPrime.comap _))) :
    IsSmoothLocal2D Q'.1 := by
  classical
  let R := Q₀.1
  let B_idx : Subalgebra C K :=
    Algebra.adjoin C ((Q₀.1 : Set K) ∪ Set.range (fun i => (f i).1 * (f idx).1⁻¹))
  let f_hat : Fin (F.r + 1) × Fin 3 → CyclicQuotientRing C n q :=
    fun i => eQ₀ (algebraMap Q₀.1 (AdicCompletion (maximalIdeal Q₀.1) Q₀.1) (f i))
  let V_idx : Subalgebra C (FractionRing (PowerSeries (PowerSeries C))) :=
    hjPerturbedChart C F f_hat idx
  let N : Ideal B_idx := (maximalIdeal Q'.1).comap (Subalgebra.inclusion hB_le).toRingHom
  obtain ⟨hf_hat_ne0, ι, hN_max, hM'_max, hbij_k, hover_V, hC_V_surj⟩ :=
    blowup_chart_perturbed_bridge Q₀ F eQ₀ f hf_ne0 idx Q' hle hB_le
  let M' : Ideal V_idx := N.map ι
  have : N.IsMaximal := hN_max
  have : M'.IsMaximal := hM'_max
  have hVM'_sm : IsSmoothLocal2D (Localization.AtPrime M') :=
    hjBlowupChart_smooth_of_perturbed_gens F hn idx f_hat hf_hat_ne0 hf_cong M' hover_V hC_V_surj
  have hR_le_B : R ≤ B_idx := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let : Algebra R B_idx := (Subalgebra.inclusion hR_le_B).toRingHom.toAlgebra
  have : Algebra.FiniteType R B_idx :=
    finiteType_adjoin_finset R (fun i => (f i).1 * (f idx).1⁻¹)
  have : IsNoetherianRing B_idx := Algebra.FiniteType.isNoetherianRing R B_idx
  have : IsSmoothLocal2D (Localization.AtPrime N) :=
    isSmoothLocal2D_of_adicQuot_bijective N M' ι rfl hbij_k hC_V_surj hVM'_sm
  let eLoc : Localization.AtPrime N ≃+* locSubalgebra B_idx N := locSubalgebraEquiv B_idx N
  have : IsSmoothLocal2D (locSubalgebra B_idx N) :=
    IsSmoothLocal2D.of_ringEquiv (R := Localization.AtPrime N)
      { toFun := eLoc
        invFun := eLoc.symm
        left_inv := eLoc.left_inv
        right_inv := eLoc.right_inv
        map_mul' := map_mul eLoc
        map_add' := map_add eLoc }
  let eEq_ring : locSubalgebra B_idx N ≃+* Q'.1 :=
    RingEquiv.ofBijective
      ({ toFun := fun x => ⟨x.1, (SetLike.ext_iff.mp hQ'_eq x.1).mpr x.2⟩
         map_one' := rfl
         map_mul' := fun _ _ => rfl
         map_zero' := rfl
         map_add' := fun _ _ => rfl } : locSubalgebra B_idx N →+* Q'.1)
      ⟨fun _ _ h => Subtype.ext (congr_arg (fun w : Q'.1 => w.1) h),
       fun y => ⟨⟨y.1, (SetLike.ext_iff.mp hQ'_eq y.1).mp y.2⟩, Subtype.ext rfl⟩⟩
  exact IsSmoothLocal2D.of_ringEquiv eEq_ring

/-- **Resolving a Single Isolated Formal Cyclic Quotient Singularity**:
Given `X : ProjModel C K` and `Q₀ : X.ClosedPt` with formal completion isomorphic to
`CyclicQuotientRing C n q` (`2 ≤ n`, `1 ≤ q < n`, `Nat.Coprime n q`), there exists a dominating
projective model `X' : ProjModel C K` (`hdom : Dominates X' X`) that is smooth (`IsSmoothLocal2D`)
at every closed point lying over `Q₀` and an isomorphism (`Q'.1 = Q₁.1`) away from `Q₀`! -/
theorem resolve_single_cyclic_quotient
    (X : ProjModel C K) (Q₀ : X.ClosedPt)
    {n q : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hcop : Nat.Coprime n q)
    (eQ₀ : AdicCompletion (maximalIdeal Q₀.1) Q₀.1 ≃+* CyclicQuotientRing C n q) :
    ∃ (X' : ProjModel C K) (hdom : Dominates X' X),
      (∀ Q' : X'.ClosedPt, mapClosedPt hdom Q' = Q₀ → IsSmoothLocal2D Q'.1) ∧
      (∀ Q' : X'.ClosedPt, mapClosedPt hdom Q' ≠ Q₀ → Q'.1 = (mapClosedPt hdom Q').1) := by
  classical
  have hn0 : 0 < n := by omega
  let F := HJFan.ofCoprime n q hn hq1 hqn hcop
  let A := CyclicQuotientRing C n q
  let R := Q₀.1
  have : IsLocalRing R := inferInstance
  have : IsNoetherianRing R := inferInstance
  have : IsNoetherianRing A := CyclicQuotientRing.isNoetherianRing C n q hn0
  let φ : R →+* A := eQ₀.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))
  have hcomp_props := completion_ringEquiv_props eQ₀
  have hmap_max : (maximalIdeal R).map φ = maximalIdeal A := hcomp_props.1
  have hsurj_A : ∀ (k : ℕ) (a : A), ∃ r : R, a - φ r ∈ (maximalIdeal A) ^ k := hcomp_props.2
  have : Module.Flat R (AdicCompletion (maximalIdeal R) R) := AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
  have : Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let : Algebra R A := φ.toAlgebra
  have : Module.FaithfullyFlat R A := faithfullyFlat_of_ringEquiv eQ₀
  let N₀ : ℕ := 2 * n ^ 2 * F.r
  let g_hat : Fin (F.r + 1) × Fin 3 → A := hjGen C F hn0
  have hkrull : ∀ i, ∃ k : ℕ, g_hat i ∉ (maximalIdeal A) ^ k := fun i => by
    by_contra hall
    push Not at hall
    have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) Ideal.IsPrime.ne_top'
    have hmem : g_hat i ∈ (⊥ : Ideal A) := hbot ▸ Ideal.mem_iInf.mpr hall
    exact mono2_ne_zero C _ _ (congr_arg Subtype.val (Ideal.mem_bot.mp hmem))
  choose k_nonmem hk_nonmem using hkrull
  let N₁ : ℕ := max (N₀ + 1) (Finset.univ.sup k_nonmem)
  have hN₁_ge : N₀ + 1 ≤ N₁ := le_max_left _ _
  have hf_ex : ∀ i, ∃ r : R, g_hat i - φ r ∈ (maximalIdeal A) ^ N₁ := fun i => hsurj_A N₁ (g_hat i)
  choose f hf_sub using hf_ex
  have hf_cong : ∀ i, φ (f i) - g_hat i ∈ (maximalIdeal A) ^ (N₀ + 1) := fun i => by
    have h1 : φ (f i) - g_hat i = -(g_hat i - φ (f i)) := by ring
    rw [h1]
    exact Submodule.neg_mem _ (Ideal.pow_le_pow_right hN₁_ge (hf_sub i))
  have hf_ne0 : ∀ i, f i ≠ 0 := fun i h0 => by
    have h1 := hf_sub i
    rw [h0, map_zero, sub_zero] at h1
    exact hk_nonmem i (Ideal.pow_le_pow_right ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) h1)
  let I₀ : Ideal R := Ideal.span (Set.range f)
  have hI₀_map : I₀.map φ = hjIdeal C F hn0 := by
    have hN_le : (maximalIdeal A) ^ N₀ ≤ hjIdeal C F hn0 := pow_maximalIdeal_le_hjIdeal C F hn0
    have hN1_le : (maximalIdeal A) ^ (N₀ + 1) ≤ maximalIdeal A * hjIdeal C F hn0 := by
      rw [pow_succ']; exact Ideal.mul_mono le_rfl hN_le
    apply le_antisymm
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have h1 : φ (f i) = g_hat i + (φ (f i) - g_hat i) := by ring
      rw [h1]
      exact (hjIdeal C F hn0).add_mem (Ideal.subset_span ⟨i, rfl⟩) (Ideal.mul_le_right (hN1_le (hf_cong i)))
    · refine Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal A)
        (IsNoetherian.noetherian _) (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
      dsimp only [hjIdeal]; rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h1 : g_hat i = φ (f i) + (-(φ (f i) - g_hat i)) := by ring
      change g_hat i ∈ I₀.map φ ⊔ maximalIdeal A • hjIdeal C F hn0
      rw [h1]
      exact Submodule.add_mem_sup (Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨i, rfl⟩))
        (Submodule.neg_mem _ (hN1_le (hf_cong i)))
  have hmN₀_le_I₀ : (maximalIdeal R) ^ N₀ ≤ I₀ := by
    have hmap_le : ((maximalIdeal R) ^ N₀).map φ ≤ I₀.map φ := by
      rw [Ideal.map_pow, hmap_max, hI₀_map]
      exact pow_maximalIdeal_le_hjIdeal C F hn0
    intro r hr
    have hmem : r ∈ (I₀.map (algebraMap R A)).comap (algebraMap R A) := hmap_le (Ideal.mem_map_of_mem φ hr)
    rwa [Ideal.comap_map_eq_self_of_faithfullyFlat I₀] at hmem
  -- Pick affine chart `a₀` containing `Q₀` and clear denominators of `f i` into `A₀ := X.affineChart a₀`:
  obtain ⟨a₀, m₀, hm₀, hQ₀_eq⟩ := Q₀.2
  have : m₀.IsPrime := hm₀.isPrime
  let A₀ := X.affineChart a₀
  have : IsLocalRing (locSubalgebra A₀ m₀) := locSubalgebra_isLocalRing A₀ m₀
  have hA₀_le : A₀ ≤ Q₀.1 := hQ₀_eq.symm ▸ le_locSubalgebra A₀ m₀
  have hf_frac : ∀ i, ∃ (a s : A₀), s ∉ m₀ ∧ (f i).1 = a.1 / s.1 := fun i => by
    have hmem : (f i).1 ∈ locSubalgebra A₀ m₀ := hQ₀_eq ▸ (f i).2
    exact hmem
  choose fa fs hfs_not hfs_eq using hf_frac
  let s₀ : A₀ := ∏ i : Fin (F.r + 1) × Fin 3, fs i
  have hs₀_not : s₀ ∉ m₀ := by
    have hprod : ∀ t : Finset (Fin (F.r + 1) × Fin 3), (∏ i ∈ t, fs i) ∉ m₀ := fun t => by
      induction t using Finset.induction_on with
      | empty => rw [Finset.prod_empty]; exact hm₀.isPrime.one_notMem
      | insert i t hit ih => rw [Finset.prod_insert hit]; exact hm₀.isPrime.mul_notMem (hfs_not i) ih
    exact hprod Finset.univ
  have hs₀_ne0 : s₀.1 ≠ 0 := fun h0 => hs₀_not (by have : s₀ = 0 := Subtype.ext h0; rw [this]; exact m₀.zero_mem)
  have hs₀_unit_Q₀ : IsUnit (⟨s₀.1, hA₀_le s₀.2⟩ : Q₀.1) := by
    have hnot : (⟨s₀.1, hA₀_le s₀.2⟩ : Q₀.1) ∉ maximalIdeal Q₀.1 := by
      intro hmem
      have h1 : (⟨s₀.1, le_locSubalgebra A₀ m₀ s₀.2⟩ : locSubalgebra A₀ m₀) ∈ maximalIdeal (locSubalgebra A₀ m₀) := by
        have hEq : ∀ (R₁ R₂ : Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hR : R₁ = R₂) (w : K)
            (hw : w ∈ R₁), (⟨w, hw⟩ : R₁) ∈ maximalIdeal R₁ → (⟨w, hR ▸ hw⟩ : R₂) ∈ maximalIdeal R₂ := by
          intro R₁ R₂ _ _ hR w hw h; subst hR; exact h
        exact hEq Q₀.1 (locSubalgebra A₀ m₀) hQ₀_eq s₀.1 (hA₀_le s₀.2) hmem
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
      exact hs₀_not ((mem_prime_iff_not_isUnit_locSubalgebra A₀ m₀ s₀).mpr h1)
    exact notMem_maximalIdeal.mp hnot
  let p_sec : Fin (F.r + 1) × Fin 3 → A₀ := fun i =>
    fa i * ∏ j ∈ Finset.univ.erase i, fs j
  have hp_eq : ∀ i, (p_sec i).1 = s₀.1 * (f i).1 := fun i => by
    have hsi0 : (fs i).1 ≠ 0 := fun h0 => hfs_not i (by have : fs i = 0 := Subtype.ext h0; rw [this]; exact m₀.zero_mem)
    have hprod : s₀.1 = (fs i).1 * (∏ j ∈ Finset.univ.erase i, fs j).1 :=
      congr_arg Subtype.val (Finset.mul_prod_erase Finset.univ fs (Finset.mem_univ i)).symm
    change (fa i).1 * (∏ j ∈ Finset.univ.erase i, fs j).1 = s₀.1 * (f i).1
    rw [hprod, hfs_eq i]; field_simp [hsi0]
  have hp_ne0 : ∀ i, (p_sec i).1 ≠ 0 := fun i => by
    rw [hp_eq i]
    exact mul_ne_zero hs₀_ne0 (fun h0 => hf_ne0 i (Subtype.ext h0))
  -- Define shifted coordinates `u_k = X.coords k / X.coords a₀ - c_k ∈ A₀` vanishing at `Q₀`:
  let c_coord : Fin (X.numCoords + 1) → C := fun k =>
    Q₀.ev ⟨X.coords k / X.coords a₀, hA₀_le (X.ratio_mem_affineChart k a₀)⟩
  let u_coord : Fin (X.numCoords + 1) → A₀ := fun k =>
    ⟨X.coords k / X.coords a₀, X.ratio_mem_affineChart k a₀⟩ - algebraMap C A₀ (c_coord k)
  have hu_mem_max : ∀ k, (⟨(u_coord k).1, hA₀_le (u_coord k).2⟩ : Q₀.1) ∈ maximalIdeal Q₀.1 := fun k =>
    ProjModel.ClosedPt.sub_ev_mem_maximalIdeal Q₀ ⟨X.coords k / X.coords a₀, hA₀_le (X.ratio_mem_affineChart k a₀)⟩
  -- Find common pole-clearing exponent `d_max` for all `p_sec i` on all charts `X.affineChart a₁`:
  have hclear_charts : ∀ (i : Fin (F.r + 1) × Fin 3) (a₁ : Fin (X.numCoords + 1)),
      ∃ d : ℕ, (X.coords a₀ / X.coords a₁) ^ d * (p_sec i).1 ∈ X.affineChart a₁ := fun i a₁ =>
    X.exists_pow_ratio_mul_mem_affineChart a₀ a₁ (p_sec i).2
  choose d_chart hd_chart using hclear_charts
  let d_max : ℕ := Finset.univ.sup fun (p : (Fin (F.r + 1) × Fin 3) × Fin (X.numCoords + 1)) => d_chart p.1 p.2
  let L : ℕ := max (N₀ + 1) d_max
  have hL_ge_N1 : N₀ + 1 ≤ L := le_max_left _ _
  have hL_clear : ∀ (i : Fin (F.r + 1) × Fin 3) (a₁ : Fin (X.numCoords + 1)),
      (X.coords a₀ / X.coords a₁) ^ L * (p_sec i).1 ∈ X.affineChart a₁ := fun i a₁ => by
    have hd_le : d_chart i a₁ ≤ L :=
      (Finset.le_sup (f := fun p : (Fin (F.r + 1) × Fin 3) × Fin (X.numCoords + 1) => d_chart p.1 p.2)
        (Finset.mem_univ (i, a₁))).trans (le_max_right _ _)
    have hsplit : (X.coords a₀ / X.coords a₁) ^ L * (p_sec i).1 =
        (X.coords a₀ / X.coords a₁) ^ (L - d_chart i a₁) * ((X.coords a₀ / X.coords a₁) ^ d_chart i a₁ * (p_sec i).1) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hd_le]
    rw [hsplit]
    exact (X.affineChart a₁).mul_mem ((X.affineChart a₁).pow_mem (X.ratio_mem_affineChart a₀ a₁) _) (hd_chart i a₁)
  -- Index the nonzero sections `h : Fin (M + 1) → K`:
  -- Left part: `p_sec i` (`3 * (F.r + 1)` sections); Right part: `(u_coord k).1 ^ L` for `(u_coord k).1 ≠ 0`!
  let ιHJ := Fin (F.r + 1) × Fin 3
  let ιU := { k : Fin (X.numCoords + 1) // (u_coord k).1 ≠ 0 }
  let ιSum := ιHJ ⊕ ιU
  have hcard_pos : 0 < Fintype.card ιSum := Fintype.card_pos_iff.mpr ⟨Sum.inl (⟨0, Nat.succ_pos _⟩, 0)⟩
  let M : ℕ := Fintype.card ιSum - 1
  let eIdx : ιSum ≃ Fin (M + 1) :=
    (Fintype.equivFin ιSum).trans (finCongr (Nat.sub_add_cancel hcard_pos).symm)
  let h_raw : ιSum → K
    | Sum.inl i => (p_sec i).1
    | Sum.inr k => (u_coord k.1).1 ^ L
  have hh_raw : ∀ x : ιSum, h_raw x ≠ 0 := by
    rintro (i | ⟨k, hk⟩)
    · exact hp_ne0 i
    · exact pow_ne_zero L hk
  let h : Fin (M + 1) → K := fun b => h_raw (eIdx.symm b)
  have hh : ∀ b, h b ≠ 0 := fun b => hh_raw (eIdx.symm b)
  let X' : ProjModel C K := blowupSections X h hh
  have hdom : Dominates X' X := blowupSections_dominates X h hh
  -- Show `(u_coord k) ^ L ∈ maximalIdeal Q₀.1 * I₀` inside `Q₀.1`:
  have huL_mem_mI : ∀ k : Fin (X.numCoords + 1),
      (⟨(u_coord k).1 ^ L, Q₀.1.pow_mem (hA₀_le (u_coord k).2) L⟩ : Q₀.1) ∈ maximalIdeal Q₀.1 * I₀ := fun k => by
    have h1 : (⟨(u_coord k).1 ^ L, Q₀.1.pow_mem (hA₀_le (u_coord k).2) L⟩ : Q₀.1) =
        (⟨(u_coord k).1, hA₀_le (u_coord k).2⟩ : Q₀.1) ^ L := Subtype.ext rfl
    rw [h1]
    have hpow : (maximalIdeal Q₀.1) ^ L ≤ maximalIdeal Q₀.1 * I₀ :=
      (Ideal.pow_le_pow_right hL_ge_N1).trans (by rw [pow_succ']; exact Ideal.mul_mono le_rfl hmN₀_le_I₀)
    exact hpow (Ideal.pow_mem_pow (hu_mem_max k) L)
  refine ⟨X', hdom, ?_, ?_⟩
  · -- Part 1: Every `Q' : X'.ClosedPt` with `mapClosedPt hdom Q' = Q₀` is `IsSmoothLocal2D Q'.1`!
    intro Q' hQ'Q₀
    have hQ₀_le_Q' : Q₀.1 ≤ Q'.1 := hQ'Q₀ ▸ mapClosedPt_le hdom Q'
    obtain ⟨k_chart, m', hm', hQ'_chart⟩ := Q'.2
    let ab := (blowupSectionsEquiv X h hh).symm k_chart
    have hk_eq : k_chart = blowupSectionsEquiv X h hh ab := (Equiv.apply_symm_apply _ k_chart).symm
    have hchart_le_Q' : X'.affineChart (blowupSectionsEquiv X h hh ab) ≤ Q'.1 :=
      hk_eq ▸ (hQ'_chart.symm ▸ le_locSubalgebra _ m')
    -- First show `X.affineChart ab.1 ≤ Q₀.1`:
    have hXa_le_Q₀ : X.affineChart ab.1 ≤ Q₀.1 := by
      have hXa_le_Q' : X.affineChart ab.1 ≤ Q'.1 :=
        (blowupSections_affineChart_le X h hh ab.1 ab.2).trans hchart_le_Q'
      let m_a : Ideal (X.affineChart ab.1) := (maximalIdeal Q'.1).comap (Subalgebra.inclusion hXa_le_Q').toRingHom
      have hm_a_max : m_a.IsMaximal := by
        let evA : X.affineChart ab.1 →ₐ[C] C := Q'.ev.comp (Subalgebra.inclusion hXa_le_Q')
        have hker : RingHom.ker evA.toRingHom = m_a := by
          ext a; exact ProjModel.ClosedPt.ev_eq_zero_iff Q' ⟨a.1, hXa_le_Q' a.2⟩
        have hsurj : Function.Surjective evA := fun c => ⟨algebraMap C _ c, evA.commutes c⟩
        let eQ : (X.affineChart ab.1 ⧸ m_a) ≃+* C :=
          (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
        exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient m_a).mpr
          (eQ.toMulEquiv.isField (Field.toIsField C))
      let Q_a : X.ClosedPt := ⟨@locSubalgebra C K _ _ _ (X.affineChart ab.1) m_a hm_a_max.isPrime, ab.1, m_a, hm_a_max, rfl⟩
      have hQa_le_Q' : Q_a.1 ≤ Q'.1 := by
        rintro x ⟨a, s, hs, rfl⟩
        have hs_u : IsUnit (⟨s.1, hXa_le_Q' s.2⟩ : Q'.1) := notMem_maximalIdeal.mp hs
        obtain ⟨u, hu⟩ := hs_u
        have hsinv : s.1⁻¹ ∈ Q'.1 := by
          have h1 : s.1 * (u⁻¹ : Q'.1ˣ).1.1 = 1 :=
            congr_arg Subtype.val (show (⟨s.1, hXa_le_Q' s.2⟩ : Q'.1) * (u⁻¹ : Q'.1ˣ).1 = 1 by rw [← hu]; exact Units.mul_inv u)
          have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
          have heq : s.1⁻¹ = (u⁻¹ : Q'.1ˣ).1.1 := mul_left_cancel₀ hs0 (by rw [mul_inv_cancel₀ hs0, h1])
          exact heq ▸ (u⁻¹ : Q'.1ˣ).1.2
        rw [div_eq_mul_inv]; exact Q'.1.mul_mem (hXa_le_Q' a.2) hsinv
      have hQa_eq : Q_a = Q₀ := mapClosedPt_unique (h₁ := hQa_le_Q') (h₂ := hQ₀_le_Q')
      rw [← hQa_eq]
      exact le_locSubalgebra (X.affineChart ab.1) m_a
    -- Second, show `eIdx.symm ab.2` CANNOT be `Sum.inr k` (because `u_k^L ∈ m_{Q₀} * I₀`!):
    cases hsec : eIdx.symm ab.2 with
    | inr k =>
      exfalso
      have hratio_Q' : ∀ i : ιHJ, (f i).1 / (u_coord k.1).1 ^ L ∈ Q'.1 := fun i => by
        have h1 : h (eIdx (Sum.inl i)) / h ab.2 ∈ Q'.1 :=
          hchart_le_Q' (blowupSections_ratio_mem_affineChart X h hh ab.1 (eIdx (Sum.inl i)) ab.2)
        have h2 : h (eIdx (Sum.inl i)) / h ab.2 = s₀.1 * ((f i).1 / (u_coord k.1).1 ^ L) := by
          dsimp only [h]
          rw [Equiv.symm_apply_apply, hsec]
          dsimp only [h_raw]
          rw [hp_eq i, mul_div_assoc]
        rw [h2] at h1
        have hs₀_inv : s₀.1⁻¹ ∈ Q₀.1 := inv_mem_of_isUnit_subalg hs₀_unit_Q₀
        have hmul : s₀.1⁻¹ * (s₀.1 * ((f i).1 / (u_coord k.1).1 ^ L)) = (f i).1 / (u_coord k.1).1 ^ L := by
          field_simp [hs₀_ne0]
        rw [← hmul]
        exact Q'.1.mul_mem (hQ₀_le_Q' hs₀_inv) h1
      have hI_div_Q' : ∀ z ∈ I₀, z.1 / (u_coord k.1).1 ^ L ∈ Q'.1 := fun z hz => by
        refine Submodule.span_induction ?_ (by simp [Q'.1.zero_mem])
          (fun x y _ _ hx hy => by change (x.1 + y.1) / _ ∈ Q'.1; rw [add_div]; exact Q'.1.add_mem hx hy)
          (fun c x _ hx => by change (c.1 * x.1) / _ ∈ Q'.1; rw [mul_div_assoc]; exact Q'.1.mul_mem (hQ₀_le_Q' c.2) hx) hz
        rintro _ ⟨i, rfl⟩; exact hratio_Q' i
      have hmI_div_max : ∀ z ∈ maximalIdeal Q₀.1 * I₀,
          ∃ hz : z.1 / (u_coord k.1).1 ^ L ∈ Q'.1, (⟨z.1 / (u_coord k.1).1 ^ L, hz⟩ : Q'.1) ∈ maximalIdeal Q'.1 := by
        intro z hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro c hc a ha
          have ha_mem := hI_div_Q' a ha
          have hc_max : (⟨c.1, hQ₀_le_Q' c.2⟩ : Q'.1) ∈ maximalIdeal Q'.1 :=
            (ProjModel.ClosedPt.isDominatedBy_of_closedPt Q₀ Q' hQ₀_le_Q').2 c hc
          refine ⟨by change (c.1 * a.1) / _ ∈ Q'.1; rw [mul_div_assoc]; exact Q'.1.mul_mem (hQ₀_le_Q' c.2) ha_mem, ?_⟩
          have heq : (⟨(c * a).1 / (u_coord k.1).1 ^ L, by change (c.1 * a.1) / _ ∈ Q'.1; rw [mul_div_assoc]; exact Q'.1.mul_mem (hQ₀_le_Q' c.2) ha_mem⟩ : Q'.1) =
              ⟨c.1, hQ₀_le_Q' c.2⟩ * ⟨a.1 / (u_coord k.1).1 ^ L, ha_mem⟩ :=
            Subtype.ext (by change (c.1 * a.1) / _ = c.1 * _; rw [mul_div_assoc])
          rw [heq]; exact Ideal.mul_mem_right _ _ hc_max
        · intro x y ⟨hx, hxm⟩ ⟨hy, hym⟩
          refine ⟨by change (x.1 + y.1) / _ ∈ Q'.1; rw [add_div]; exact Q'.1.add_mem hx hy, ?_⟩
          have heq : (⟨(x + y).1 / (u_coord k.1).1 ^ L, by change (x.1 + y.1) / _ ∈ Q'.1; rw [add_div]; exact Q'.1.add_mem hx hy⟩ : Q'.1) =
              ⟨x.1 / (u_coord k.1).1 ^ L, hx⟩ + ⟨y.1 / (u_coord k.1).1 ^ L, hy⟩ :=
            Subtype.ext (by change (x.1 + y.1) / _ = x.1 / _ + y.1 / _; rw [add_div])
          rw [heq]; exact Ideal.add_mem _ hxm hym
      obtain ⟨h1_mem, h1_max⟩ := hmI_div_max _ (huL_mem_mI k.1)
      have h1_eq : (⟨((u_coord k.1).1 ^ L) / ((u_coord k.1).1 ^ L), h1_mem⟩ : Q'.1) = 1 :=
        Subtype.ext (div_self (pow_ne_zero L k.2))
      rw [h1_eq] at h1_max
      exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)
    | inl idx =>
      -- `ab.2` corresponds to Hirzebruch-Jung section `idx`!
      let B_idx : Subalgebra C K :=
        Algebra.adjoin C ((Q₀.1 : Set K) ∪ Set.range (fun i => (f i).1 * (f idx).1⁻¹))
      have hB_le_Q' : B_idx ≤ Q'.1 := by
        rw [Algebra.adjoin_le_iff]
        rintro w (hw | ⟨i, rfl⟩)
        · exact hQ₀_le_Q' hw
        · have h1 : h (eIdx (Sum.inl i)) / h ab.2 ∈ Q'.1 :=
            hchart_le_Q' (blowupSections_ratio_mem_affineChart X h hh ab.1 (eIdx (Sum.inl i)) ab.2)
          have h2 : h (eIdx (Sum.inl i)) / h ab.2 = (f i).1 * (f idx).1⁻¹ := by
            dsimp only [h]
            rw [Equiv.symm_apply_apply, hsec]
            dsimp only [h_raw]
            rw [hp_eq i, hp_eq idx]
            have hne : (f idx).1 ≠ 0 := fun h0 => hf_ne0 idx (Subtype.ext h0)
            field_simp [hs₀_ne0, hne]
          dsimp only; rw [← h2]; exact h1
      -- Also `X'.affineChart k_chart ≤ B_idx`, so `Q'.1 = locSubalgebra B_idx N`!
      have hchart_le_B : X'.affineChart k_chart ≤ B_idx := by
        rw [hk_eq]
        dsimp only [X', ProjModel.affineChart]
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨k', rfl⟩
        let ab' := (blowupSectionsEquiv X h hh).symm k'
        have hk' : k' = blowupSectionsEquiv X h hh ab' := (Equiv.apply_symm_apply _ k').symm
        dsimp only
        rw [hk', blowupSections_coords, blowupSections_coords]
        have heq : (X.coords ab'.1 * h ab'.2) / (X.coords ab.1 * h ab.2) =
            (X.coords ab'.1 / X.coords ab.1) * (h ab'.2 / h ab.2) := by
          field_simp [X.coords_ne_zero ab.1, hh ab.2]
        rw [heq]
        apply B_idx.mul_mem
        · exact Algebra.subset_adjoin (Or.inl (hXa_le_Q₀ (X.ratio_mem_affineChart ab'.1 ab.1)))
        · cases hsec' : eIdx.symm ab'.2 with
          | inl i' =>
            have hr : h ab'.2 / h ab.2 = (f i').1 * (f idx).1⁻¹ := by
              dsimp only [h]; rw [hsec', hsec]; dsimp only [h_raw]
              rw [hp_eq i', hp_eq idx]
              have hne : (f idx).1 ≠ 0 := fun h0 => hf_ne0 idx (Subtype.ext h0)
              field_simp [hs₀_ne0, hne]
            rw [hr]; exact Algebra.subset_adjoin (Or.inr ⟨i', rfl⟩)
          | inr k_u =>
            have hr : h ab'.2 / h ab.2 = s₀.1⁻¹ * ((u_coord k_u.1).1 ^ L * (f idx).1⁻¹) := by
              dsimp only [h]; rw [hsec', hsec]; dsimp only [h_raw]
              rw [hp_eq idx]
              have hne : (f idx).1 ≠ 0 := fun h0 => hf_ne0 idx (Subtype.ext h0)
              field_simp [hs₀_ne0, hne]
            rw [hr]
            have hs₀_inv : s₀.1⁻¹ ∈ Q₀.1 := inv_mem_of_isUnit_subalg hs₀_unit_Q₀
            apply B_idx.mul_mem (Algebra.subset_adjoin (Or.inl hs₀_inv))
            have hI_mem : (⟨(u_coord k_u.1).1 ^ L, Q₀.1.pow_mem (hA₀_le (u_coord k_u.1).2) L⟩ : Q₀.1) ∈ I₀ :=
              Ideal.mul_le_right (huL_mem_mI k_u.1)
            suffices hI_div : ∀ z ∈ I₀, z.1 * (f idx).1⁻¹ ∈ B_idx from hI_div _ hI_mem
            intro z hz
            refine Submodule.span_induction ?_ (by rw [ZeroMemClass.coe_zero, zero_mul]; exact B_idx.zero_mem)
              (fun x y _ _ hx hy => by change (x.1 + y.1) * _ ∈ B_idx; rw [add_mul]; exact B_idx.add_mem hx hy)
              (fun c x _ hx => by change (c.1 * x.1) * _ ∈ B_idx; rw [mul_assoc]; exact B_idx.mul_mem (Algebra.subset_adjoin (Or.inl c.2)) hx)
              hz
            rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
      have hQ'_eq_B : Q'.1 = @locSubalgebra C K _ _ _ B_idx
          ((maximalIdeal Q'.1).comap (Subalgebra.inclusion hB_le_Q').toRingHom)
          (Ideal.IsPrime.comap _) := by
        apply le_antisymm
        · intro x hx
          have hx' : x ∈ locSubalgebra (X'.affineChart k_chart) m' := hQ'_chart ▸ hx
          obtain ⟨a, s, hs, rfl⟩ := hx'
          refine ⟨⟨a.1, hchart_le_B a.2⟩, ⟨s.1, hchart_le_B s.2⟩, ?_, rfl⟩
          intro hs_max
          apply hs
          rw [mem_prime_iff_not_isUnit_locSubalgebra (X'.affineChart k_chart) m' s]
          intro hu
          obtain ⟨u, hu'⟩ := hu
          have hs_uQ' : IsUnit (⟨s.1, hB_le_Q' (hchart_le_B s.2)⟩ : Q'.1) :=
            isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : _).1.1, hQ'_chart.symm ▸ (u⁻¹ : _).1.2⟩, Subtype.ext (by
              change s.1 * (u⁻¹ : _).1.1 = 1
              exact congr_arg Subtype.val (show (⟨s.1, le_locSubalgebra _ m' s.2⟩ : locSubalgebra (X'.affineChart k_chart) m') * (u⁻¹ : _).1 = 1 by
                rw [← hu']; exact Units.mul_inv u))⟩
          exact (IsLocalRing.mem_maximalIdeal _).mp hs_max hs_uQ'
        · rintro x ⟨a, s, hs, rfl⟩
          have hs_u : IsUnit (⟨s.1, hB_le_Q' s.2⟩ : Q'.1) := notMem_maximalIdeal.mp hs
          have hsinv : s.1⁻¹ ∈ Q'.1 := inv_mem_of_isUnit_subalg hs_u
          rw [div_eq_mul_inv]; exact Q'.1.mul_mem (hB_le_Q' a.2) hsinv
      exact isSmoothLocal2D_of_blowup_chart_over_cyclic Q₀ F hn0 eQ₀ f hf_ne0 hf_cong idx
        Q' hQ₀_le_Q' hB_le_Q' hQ'_eq_B
  · -- Part 2: Every `Q' : X'.ClosedPt` with `Q₁ := mapClosedPt hdom Q' ≠ Q₀` satisfies `Q'.1 = Q₁.1`!
    intro Q' hne
    let Q₁ := mapClosedPt hdom Q'
    have hQ₁_le_Q' : Q₁.1 ≤ Q'.1 := mapClosedPt_le hdom Q'
    -- Find a section `b₀` such that `h b / h b₀ ∈ Q₁.1` for all `b`, then apply `blowupSections_iso_at`!
    suffices ∃ b₀ : Fin (M + 1), ∀ b : Fin (M + 1), h b / h b₀ ∈ Q₁.1 by
      obtain ⟨b₀, hb₀⟩ := this
      exact (blowupSections_iso_at X h hh Q₁ b₀ hb₀).1 Q' hQ₁_le_Q'
    by_cases hA₀_Q₁ : A₀ ≤ Q₁.1
    · -- Case 2a: `Q₁` lies on chart `a₀`. Since `Q₁ ≠ Q₀`, some `u_coord k` is a unit in `Q₁.1`!
      have hex_k : ∃ k : Fin (X.numCoords + 1), (⟨(u_coord k).1, hA₀_Q₁ (u_coord k).2⟩ : Q₁.1) ∉ maximalIdeal Q₁.1 := by
        by_contra hall
        push Not at hall
        have hm₁_eq : (maximalIdeal Q₁.1).comap (Subalgebra.inclusion hA₀_Q₁).toRingHom = m₀ := by
          let m₁ : Ideal A₀ := (maximalIdeal Q₁.1).comap (Subalgebra.inclusion hA₀_Q₁).toRingHom
          have hm₁_max : m₁.IsMaximal := by
            let ev₁ : A₀ →ₐ[C] C := Q₁.ev.comp (Subalgebra.inclusion hA₀_Q₁)
            have hker : RingHom.ker ev₁.toRingHom = m₁ := by
              ext a; exact ProjModel.ClosedPt.ev_eq_zero_iff Q₁ ⟨a.1, hA₀_Q₁ a.2⟩
            have hsurj : Function.Surjective ev₁ := fun c => ⟨algebraMap C A₀ c, ev₁.commutes c⟩
            let eQ : (A₀ ⧸ m₁) ≃+* C :=
              (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
            exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient m₁).mpr
              (eQ.toMulEquiv.isField (Field.toIsField C))
          -- Show `m₀ ≤ m₁` since `u_coord k` generate `m₀` (in fact `ev₁ = ev₀` on `A₀`)!
          have hev_eq : ∀ a : A₀, Q₁.ev ⟨a.1, hA₀_Q₁ a.2⟩ = Q₀.ev ⟨a.1, hA₀_le a.2⟩ := fun a => by
            refine Algebra.adjoin_induction ?_ (fun c => by
                change Q₁.ev (algebraMap C Q₁.1 c) = Q₀.ev (algebraMap C Q₀.1 c)
                rw [Q₁.ev.commutes, Q₀.ev.commutes])
              (fun x y hx hy ihx ihy => by
                change Q₁.ev (⟨x, hA₀_Q₁ hx⟩ + ⟨y, hA₀_Q₁ hy⟩) = Q₀.ev (⟨x, hA₀_le hx⟩ + ⟨y, hA₀_le hy⟩)
                rw [map_add, map_add, ihx, ihy])
              (fun x y hx hy ihx ihy => by
                change Q₁.ev (⟨x, hA₀_Q₁ hx⟩ * ⟨y, hA₀_Q₁ hy⟩) = Q₀.ev (⟨x, hA₀_le hx⟩ * ⟨y, hA₀_le hy⟩)
                rw [map_mul, map_mul, ihx, ihy]) a.2
            rintro _ ⟨k, rfl⟩
            have h0 := (ProjModel.ClosedPt.ev_eq_zero_iff Q₁ ⟨(u_coord k).1, hA₀_Q₁ (u_coord k).2⟩).mpr (hall k)
            have hsub : (⟨(u_coord k).1, hA₀_Q₁ (u_coord k).2⟩ : Q₁.1) =
                ⟨X.coords k / X.coords a₀, hA₀_Q₁ (X.ratio_mem_affineChart k a₀)⟩ - algebraMap C Q₁.1 (c_coord k) :=
              Subtype.ext rfl
            rw [hsub, map_sub, Q₁.ev.commutes, sub_eq_zero] at h0
            exact h0
          have hm₀_le_m₁ : m₀ ≤ m₁ := fun a ha => by
            have ha0 : Q₀.ev ⟨a.1, hA₀_le a.2⟩ = 0 := by
              rw [ProjModel.ClosedPt.ev_eq_zero_iff Q₀]
              have h1 : (⟨a.1, le_locSubalgebra A₀ m₀ a.2⟩ : locSubalgebra A₀ m₀) ∈ maximalIdeal (locSubalgebra A₀ m₀) := by
                rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
                exact (mem_prime_iff_not_isUnit_locSubalgebra A₀ m₀ a).mp ha
              have hEq : ∀ (R₁ R₂ : Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hR : R₁ = R₂) (w : K)
                  (hw : w ∈ R₁), (⟨w, hw⟩ : R₁) ∈ maximalIdeal R₁ → (⟨w, hR ▸ hw⟩ : R₂) ∈ maximalIdeal R₂ := by
                intro R₁ R₂ _ _ hR w hw h; subst hR; exact h
              exact hEq (locSubalgebra A₀ m₀) Q₀.1 hQ₀_eq.symm a.1 (le_locSubalgebra A₀ m₀ a.2) h1
            exact (ProjModel.ClosedPt.ev_eq_zero_iff Q₁ ⟨a.1, hA₀_Q₁ a.2⟩).mp ((hev_eq a).trans ha0)
          exact (hm₀.eq_of_le hm₁_max.ne_top hm₀_le_m₁).symm
        have hQ₁_eq_Q₀ : Q₁ = Q₀ := by
          have h1 := (ProjModel.ClosedPt.eq_locSubalgebra_of_le Q₁ a₀ hA₀_Q₁).2
          apply Subtype.ext
          rw [h1, hQ₀_eq]
          exact locSubalgebra_congr hm₁_eq
        exact hne hQ₁_eq_Q₀
      obtain ⟨k, hk_not⟩ := hex_k
      have hk_ne0 : (u_coord k).1 ≠ 0 := fun h0 => hk_not (by
        have : (⟨(u_coord k).1, hA₀_Q₁ (u_coord k).2⟩ : Q₁.1) = 0 := Subtype.ext h0
        rw [this]; exact (maximalIdeal Q₁.1).zero_mem)
      have hu_unit : IsUnit (⟨(u_coord k).1, hA₀_Q₁ (u_coord k).2⟩ : Q₁.1) := notMem_maximalIdeal.mp hk_not
      have huL_inv : ((u_coord k).1 ^ L)⁻¹ ∈ Q₁.1 :=
        inv_mem_of_isUnit_subalg (x := (⟨(u_coord k).1, hA₀_Q₁ (u_coord k).2⟩ : Q₁.1) ^ L) (hu_unit.pow L)
      refine ⟨eIdx (Sum.inr ⟨k, hk_ne0⟩), fun b => ?_⟩
      have hb_Q₁ : h b ∈ Q₁.1 := by
        dsimp only [h]
        cases eIdx.symm b with
        | inl i => exact hA₀_Q₁ (p_sec i).2
        | inr j => exact Q₁.1.pow_mem (hA₀_Q₁ (u_coord j.1).2) L
      have hb₀_eq : h (eIdx (Sum.inr ⟨k, hk_ne0⟩)) = (u_coord k).1 ^ L := by
        dsimp only [h]; rw [Equiv.symm_apply_apply]
      rw [hb₀_eq, div_eq_mul_inv]
      exact Q₁.1.mul_mem hb_Q₁ huL_inv
    · -- Case 2b: `Q₁` does NOT lie on chart `a₀`. Pick chart `a₁` containing `Q₁`:
      obtain ⟨a₁, m₁, hm₁, hQ₁_eq⟩ := Q₁.2
      have hA₁_Q₁ : X.affineChart a₁ ≤ Q₁.1 := hQ₁_eq.symm ▸ le_locSubalgebra _ m₁
      have hratio_max : (⟨X.coords a₀ / X.coords a₁, hA₁_Q₁ (X.ratio_mem_affineChart a₀ a₁)⟩ : Q₁.1) ∈
          maximalIdeal Q₁.1 := by
        by_contra hnot
        have hu := notMem_maximalIdeal.mp hnot
        have hinv : X.coords a₁ / X.coords a₀ ∈ Q₁.1 := by
          have h1 : (X.coords a₀ / X.coords a₁)⁻¹ ∈ Q₁.1 := inv_mem_of_isUnit_subalg hu
          rwa [inv_div] at h1
        apply hA₀_Q₁
        dsimp only [A₀, ProjModel.affineChart]
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        have heq : X.coords i / X.coords a₀ = (X.coords i / X.coords a₁) * (X.coords a₁ / X.coords a₀) := by
          field_simp [X.coords_ne_zero a₀, X.coords_ne_zero a₁]
        dsimp only; rw [heq]; exact Q₁.1.mul_mem (hA₁_Q₁ (X.ratio_mem_affineChart i a₁)) hinv
      have hua₁_ne0 : (u_coord a₁).1 ≠ 0 := by
        intro h0
        have heq : X.coords a₁ / X.coords a₀ = algebraMap C K (c_coord a₁) := sub_eq_zero.mp h0
        have hc0 : algebraMap C K (c_coord a₁) ≠ 0 := heq ▸ div_ne_zero (X.coords_ne_zero a₁) (X.coords_ne_zero a₀)
        have hinv : X.coords a₀ / X.coords a₁ = (algebraMap C K (c_coord a₁))⁻¹ := by
          have h1 : (X.coords a₀ / X.coords a₁) * (X.coords a₁ / X.coords a₀) = 1 := by
            field_simp [X.coords_ne_zero a₀, X.coords_ne_zero a₁]
          rw [heq] at h1
          exact mul_right_cancel₀ hc0 (h1.trans (inv_mul_cancel₀ hc0).symm)
        have hunit : IsUnit (⟨X.coords a₀ / X.coords a₁, hA₁_Q₁ (X.ratio_mem_affineChart a₀ a₁)⟩ : Q₁.1) := by
          refine isUnit_iff_exists_inv.mpr ⟨algebraMap C Q₁.1 (c_coord a₁), Subtype.ext ?_⟩
          change (X.coords a₀ / X.coords a₁) * algebraMap C K (c_coord a₁) = 1
          rw [hinv, inv_mul_cancel₀ hc0]
        exact (IsLocalRing.mem_maximalIdeal _).mp hratio_max hunit
      -- `w_den := 1 - c_{a₁} * (X_{a₀} / X_{a₁})` is a UNIT in `Q₁.1`!
      let w_den : Q₁.1 := 1 - algebraMap C Q₁.1 (c_coord a₁) *
        ⟨X.coords a₀ / X.coords a₁, hA₁_Q₁ (X.ratio_mem_affineChart a₀ a₁)⟩
      have hw_unit : IsUnit w_den := by
        apply notMem_maximalIdeal.mp
        intro hw_max
        have hprod_max : algebraMap C Q₁.1 (c_coord a₁) *
            ⟨X.coords a₀ / X.coords a₁, hA₁_Q₁ (X.ratio_mem_affineChart a₀ a₁)⟩ ∈ maximalIdeal Q₁.1 :=
          Ideal.mul_mem_left _ _ hratio_max
        have h1_max : (1 : Q₁.1) ∈ maximalIdeal Q₁.1 := by
          have h := (maximalIdeal Q₁.1).add_mem hw_max hprod_max
          simp [w_den] at h
        exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)
      have hw_eq : (X.coords a₀ / X.coords a₁) * (u_coord a₁).1 = w_den.1 := by
        change (X.coords a₀ / X.coords a₁) * (X.coords a₁ / X.coords a₀ - algebraMap C K (c_coord a₁)) =
          1 - algebraMap C K (c_coord a₁) * (X.coords a₀ / X.coords a₁)
        field_simp [X.coords_ne_zero a₀, X.coords_ne_zero a₁]
      have hwL_inv : (w_den.1 ^ L)⁻¹ ∈ Q₁.1 :=
        inv_mem_of_isUnit_subalg (x := w_den ^ L) (hw_unit.pow L)
      refine ⟨eIdx (Sum.inr ⟨a₁, hua₁_ne0⟩), fun b => ?_⟩
      have hb₀_eq : h (eIdx (Sum.inr ⟨a₁, hua₁_ne0⟩)) = (u_coord a₁).1 ^ L := by
        dsimp only [h]; rw [Equiv.symm_apply_apply]
      rw [hb₀_eq]
      have hscale : h b / (u_coord a₁).1 ^ L = ((X.coords a₀ / X.coords a₁) ^ L * h b) * (w_den.1 ^ L)⁻¹ := by
        rw [← hw_eq, mul_pow]
        have hr0 : X.coords a₀ / X.coords a₁ ≠ 0 := div_ne_zero (X.coords_ne_zero a₀) (X.coords_ne_zero a₁)
        field_simp [pow_ne_zero L hr0, pow_ne_zero L hua₁_ne0]
      rw [hscale]
      refine Q₁.1.mul_mem ?_ hwL_inv
      dsimp only [h]
      cases eIdx.symm b with
      | inl i => exact hA₁_Q₁ (hL_clear i a₁)
      | inr j =>
        dsimp only [h_raw]
        rw [← mul_pow]
        have hmul_j : (X.coords a₀ / X.coords a₁) * (u_coord j.1).1 =
            X.coords j.1 / X.coords a₁ - algebraMap C K (c_coord j.1) * (X.coords a₀ / X.coords a₁) := by
          change (X.coords a₀ / X.coords a₁) * (X.coords j.1 / X.coords a₀ - algebraMap C K (c_coord j.1)) = _
          field_simp [X.coords_ne_zero a₀, X.coords_ne_zero a₁]
        rw [hmul_j]
        exact Q₁.1.pow_mem (Q₁.1.sub_mem (hA₁_Q₁ (X.ratio_mem_affineChart j.1 a₁))
          (Q₁.1.mul_mem (Q₁.1.algebraMap_mem _) (hA₁_Q₁ (X.ratio_mem_affineChart a₀ a₁)))) L

end SingleCyclicQuotientResolution

section FullTameResolution

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- **Strong Induction Resolution of Finitely Many Cyclic Quotient Singularities**:
Any projective surface model `X : ProjModel C K` whose singular locus is finite and consists
exclusively of formal cyclic quotient singularities (`CyclicQuotientRing C n q`) admits a smooth
projective surface resolution `S : SmoothProjSurface C K` dominating `X`! -/
theorem resolve_finite_cyclic_quotients
    (X : ProjModel C K)
    (hclass : ∀ Q : X.ClosedPt, IsSmoothLocal2D Q.1 ∨
      ∃ n q : ℕ, 2 ≤ n ∧ 1 ≤ q ∧ q < n ∧ Nat.Coprime n q ∧
        Nonempty (AdicCompletion (maximalIdeal Q.1) Q.1 ≃+* CyclicQuotientRing C n q))
    (hfin : Set.Finite { Q : X.ClosedPt | ¬ IsSmoothLocal2D Q.1 }) :
    ∃ (S : SmoothProjSurface C K), Dominates S.toProjModel X := by
  classical
  suffices hstrong : ∀ (m : ℕ) (X : ProjModel C K)
      (hclass : ∀ Q : X.ClosedPt, IsSmoothLocal2D Q.1 ∨
        ∃ n q : ℕ, 2 ≤ n ∧ 1 ≤ q ∧ q < n ∧ Nat.Coprime n q ∧
          Nonempty (AdicCompletion (maximalIdeal Q.1) Q.1 ≃+* CyclicQuotientRing C n q))
      (hfin : Set.Finite { Q : X.ClosedPt | ¬ IsSmoothLocal2D Q.1 }),
      hfin.toFinset.card ≤ m → ∃ (S : SmoothProjSurface C K), Dominates S.toProjModel X from
    hstrong hfin.toFinset.card X hclass hfin le_rfl
  intro m
  induction m with
  | zero =>
    intro X _ hfin hcard
    have hempty : hfin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hsm : ∀ Q : X.ClosedPt, IsSmoothLocal2D Q.1 := fun Q => by
      by_contra hnsm
      have hmem : Q ∈ hfin.toFinset := hfin.mem_toFinset.mpr hnsm
      rw [hempty] at hmem
      exact Finset.notMem_empty Q hmem
    exact ⟨⟨X, hsm⟩, Dominates.refl X⟩
  | succ m ih =>
    intro X hclass hfin hcard
    by_cases h0 : hfin.toFinset.card = 0
    · exact ih X hclass hfin (by omega)
    · obtain ⟨Q₀, hQ₀_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hQ₀_nsm : ¬ IsSmoothLocal2D Q₀.1 := hfin.mem_toFinset.mp hQ₀_mem
      obtain ⟨n, q, hn, hq1, hqn, hcop, ⟨eQ₀⟩⟩ := (hclass Q₀).resolve_left hQ₀_nsm
      obtain ⟨X', hdom, hsm_over, hiso_away⟩ :=
        resolve_single_cyclic_quotient X Q₀ hn hq1 hqn hcop eQ₀
      -- Classify every `Q' : X'.ClosedPt`:
      have hclass' : ∀ Q' : X'.ClosedPt, IsSmoothLocal2D Q'.1 ∨
          ∃ n' q' : ℕ, 2 ≤ n' ∧ 1 ≤ q' ∧ q' < n' ∧ Nat.Coprime n' q' ∧
            Nonempty (AdicCompletion (maximalIdeal Q'.1) Q'.1 ≃+* CyclicQuotientRing C n' q') := by
        intro Q'
        by_cases hQ : mapClosedPt hdom Q' = Q₀
        · exact Or.inl (hsm_over Q' hQ)
        · have heq : Q'.1 = (mapClosedPt hdom Q').1 := hiso_away Q' hQ
          let eRing : Q'.1 ≃+* (mapClosedPt hdom Q').1 :=
            RingEquiv.ofBijective
              ({ toFun := fun x => ⟨x.1, heq ▸ x.2⟩
                 map_one' := rfl, map_mul' := fun _ _ => rfl,
                 map_zero' := rfl, map_add' := fun _ _ => rfl } : Q'.1 →+* (mapClosedPt hdom Q').1)
              ⟨fun _ _ h => Subtype.ext (congr_arg (fun w : (mapClosedPt hdom Q').1 => w.1) h),
               fun y => ⟨⟨y.1, heq.symm ▸ y.2⟩, Subtype.ext rfl⟩⟩
          rcases hclass (mapClosedPt hdom Q') with hsm | ⟨n', q', hn', hq1', hqn', hcop', ⟨e'⟩⟩
          · exact Or.inl (IsSmoothLocal2D.of_ringEquiv eRing.symm)
          · refine Or.inr ⟨n', q', hn', hq1', hqn', hcop', ⟨?_⟩⟩
            have hmax : (maximalIdeal Q'.1).map eRing.toRingHom = maximalIdeal (mapClosedPt hdom Q').1 := by
              apply le_antisymm
              · rw [Ideal.map_le_iff_le_comap]; intro x hx
                rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
                intro hu; exact ((IsLocalRing.mem_maximalIdeal _).mp hx) (by
                  have h1 := hu.map eRing.symm.toRingHom; simpa using h1)
              · intro y hy
                have hx : eRing.symm y ∈ maximalIdeal Q'.1 := by
                  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
                  intro hu; exact ((IsLocalRing.mem_maximalIdeal _).mp hy) (by
                    have h1 := hu.map eRing.toRingHom; simpa using h1)
                simpa using Ideal.mem_map_of_mem eRing.toRingHom hx
            have hbij_e : ∀ k : ℕ, Function.Bijective
                (Ideal.quotientMap (I := (maximalIdeal Q'.1) ^ k) ((maximalIdeal (mapClosedPt hdom Q').1) ^ k) eRing.toRingHom (by
                  rw [← hmax, ← Ideal.map_pow]; exact Ideal.le_comap_map)) := fun k => by
              constructor
              · intro x₁ x₂ hxeq
                obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
                obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
                rw [Ideal.Quotient.eq]
                have h1 : eRing (a₁ - a₂) ∈ ((maximalIdeal Q'.1) ^ k).map eRing.toRingHom := by
                  rw [Ideal.map_pow, hmax, eRing.map_sub, ← Ideal.Quotient.eq]; exact hxeq
                have h2 : a₁ - a₂ ∈ (((maximalIdeal Q'.1) ^ k).map eRing.toRingHom).comap eRing.toRingHom := h1
                have hker_e : Ideal.comap eRing.toRingHom ⊥ = ⊥ :=
                  Ideal.ext fun x => ⟨fun hx => eRing.injective (hx.trans eRing.map_zero.symm),
                    fun hx => by rw [Ideal.mem_bot.mp hx]; exact eRing.map_zero⟩
                rwa [Ideal.comap_map_of_surjective eRing.toRingHom eRing.surjective,
                  hker_e, sup_bot_eq] at h2
              · intro y
                obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
                exact ⟨Ideal.Quotient.mk _ (eRing.symm b), by
                  change Ideal.Quotient.mk _ (eRing (eRing.symm b)) = _; rw [eRing.apply_symm_apply]⟩
            exact (adicCompletion_ringEquiv_of_quot (maximalIdeal Q'.1) (maximalIdeal (mapClosedPt hdom Q').1)
              eRing.toRingHom hmax.le hbij_e).trans e'
      -- Map `{ Q' | ¬ IsSmoothLocal2D Q'.1 }` injectively into `hfin.toFinset.erase Q₀`:
      let S'_bad : Set X'.ClosedPt := { Q' : X'.ClosedPt | ¬ IsSmoothLocal2D Q'.1 }
      have hmap_in : Set.MapsTo (mapClosedPt hdom) S'_bad (hfin.toFinset.erase Q₀ : Set X.ClosedPt) := by
        intro Q' hQ'_nsm
        have hne_Q₀ : mapClosedPt hdom Q' ≠ Q₀ := fun h => hQ'_nsm (hsm_over Q' h)
        have heq : Q'.1 = (mapClosedPt hdom Q').1 := hiso_away Q' hne_Q₀
        have hQ₁_nsm : ¬ IsSmoothLocal2D (mapClosedPt hdom Q').1 := fun hsm => hQ'_nsm (by
          have : IsSmoothLocal2D (mapClosedPt hdom Q').1 := hsm
          let eRing : (mapClosedPt hdom Q').1 ≃+* Q'.1 :=
            RingEquiv.ofBijective
              ({ toFun := fun x => ⟨x.1, heq.symm ▸ x.2⟩
                 map_one' := rfl, map_mul' := fun _ _ => rfl,
                 map_zero' := rfl, map_add' := fun _ _ => rfl } : (mapClosedPt hdom Q').1 →+* Q'.1)
              ⟨fun _ _ h => Subtype.ext (congr_arg (fun w : Q'.1 => w.1) h),
               fun y => ⟨⟨y.1, heq ▸ y.2⟩, Subtype.ext rfl⟩⟩
          exact IsSmoothLocal2D.of_ringEquiv eRing)
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_Q₀, hfin.mem_toFinset.mpr hQ₁_nsm⟩)
      have hmap_inj : Set.InjOn (mapClosedPt hdom) S'_bad := by
        intro Q'₁ h₁ Q'₂ h₂ heq_img
        have hne₁ : mapClosedPt hdom Q'₁ ≠ Q₀ := fun h => h₁ (hsm_over Q'₁ h)
        have hne₂ : mapClosedPt hdom Q'₂ ≠ Q₀ := fun h => h₂ (hsm_over Q'₂ h)
        apply Subtype.ext
        rw [hiso_away Q'₁ hne₁, hiso_away Q'₂ hne₂, heq_img]
      have hfin' : S'_bad.Finite :=
        Set.Finite.of_finite_image ((hfin.toFinset.erase Q₀).finite_toSet.subset (Set.image_subset_iff.mpr hmap_in)) hmap_inj
      have hcard' : hfin'.toFinset.card ≤ m := by
        have hle : hfin'.toFinset.card ≤ (hfin.toFinset.erase Q₀).card := by
          refine Finset.card_le_card_of_injOn (mapClosedPt hdom)
            (fun Q' hQ' => hmap_in (hfin'.mem_toFinset.mp hQ'))
            (fun Q'₁ h₁ Q'₂ h₂ h => hmap_inj (hfin'.mem_toFinset.mp h₁) (hfin'.mem_toFinset.mp h₂) h)
        have herase : (hfin.toFinset.erase Q₀).card = hfin.toFinset.card - 1 :=
          Finset.card_erase_of_mem hQ₀_mem
        omega
      obtain ⟨S, hdomS⟩ := ih X' hclass' hfin' hcard'
      exact ⟨S, hdomS.trans hdom⟩

/-- **Existence of a Smooth Projective Surface Resolution for Any Finite Tame Separable Cover**:
For any algebraically closed field `C` and finite separable extension `K / K0Field C` satisfying
`ringChar C = 0 ∨ [K : K0Field C] < ringChar C`, there exists a smooth projective base surface
`Y` dominating `P¹ × P¹` and a smooth projective surface `S : SmoothProjSurface C K` dominating
`normCover (K := K) Y`! -/
theorem exists_smooth_resolution_of_tame_cover
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C) :
    ∃ (Y : SmoothProjSurface C (K0Field C))
      (_hdomY : Dominates Y.toProjModel (P1xP1 C).toProjModel)
      (S : SmoothProjSurface C K),
      Dominates S.toProjModel (normCover (K := K) Y) := by
  obtain ⟨Y, hdomY, hclass, hfin⟩ := exists_snc_base_with_cyclic_quotient_cover (C := C) (K := K) htame
  obtain ⟨S, hdomS⟩ := resolve_finite_cyclic_quotients (normCover (K := K) Y) hclass hfin
  exact ⟨Y, hdomY, S, hdomS⟩

end FullTameResolution

end JungResolve7000
