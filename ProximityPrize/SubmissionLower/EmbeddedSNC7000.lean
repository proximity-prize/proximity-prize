import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Quotient.Basic
import ProximityPrize.SubmissionLower.SmoothAdjunction7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Embedded 1D Strict Normal Crossings (SNC) Resolution & General Adjunction (`EmbeddedSNC7000`)

This module proves, in **arbitrary characteristic** over an algebraically closed field `C`,
for any smooth projective surface `S` over `K`:

1. **Local delta invariant & strict drop under point blowup** (`deltaLocal`, `totalDelta`,
   `totalDelta_blowup_lt`): at every closed point `P` of a prime divisor `C₀`,
   `δ_P(C₀) = dim_C(Ã_P / A_P) < ∞`, `Sing(C₀)` is finite, and blowing up any singular point
   `P` (`mult_P(C₀) ≥ 2`) strictly decreases `totalDelta`.
2. **Embedded smoothness & general adjunction lower bound** (`exists_smooth_curve_resolution`,
   `general_adjunction_ge_neg_two`): every prime divisor `C₀` on `S` (smooth or singular) satisfies
   `-2 ≤ (K_S + C₀) · C₀`, and any finite set of prime divisors `Γ` becomes pairwise smooth after
   finitely many point blowups.
3. **Full embedded SNC resolution** (`IsSNCDivisor`, `exists_snc_resolution`, `snc_local_params`):
   for any smooth projective surface `S` and finite set `Γ : Finset S.toProjModel.PrimeDiv`,
   there exists a dominating smooth projective surface `Y` obtained by iterated point blowups
   carrying a finite set `Γ_Y` containing all strict transforms of `Γ` and all divisors contracted
   by `Y → S`, such that every `C ∈ Γ_Y` is smooth, `localInter Y P C₁ C₂ ≤ 1` for all
   `C₁ ≠ C₂ ∈ Γ_Y`, and at most `2` curves of `Γ_Y` pass through every closed point `P`.
-/

namespace EmbeddedSNC7000

open scoped Polynomial
open IsLocalRing
open LocalSurface2D7000
open SurfaceAtlas7000
open SurfaceBlowup7000
open PointBlowup7000
open SurfaceInter7000
open SurfaceCanonical7000
open SmoothAdjunction7000

/-! ## Section 1: Abstract Subalgebra Gap & CRT Localization Inequality -/

section AbstractDelta

variable {C L : Type*} [Field C] [Field L] [Algebra C L]

/-- The integral closure of a `C`-subalgebra `A` of `L`, viewed as a `C`-subalgebra of `L`. -/
abbrev integralClosureC (A : Subalgebra C L) : Subalgebra C L :=
  (integralClosure A L).restrictScalars C

/-- The `C`-vector space quotient `B ⧸ A` for subalgebras `A ≤ B` of `L`. -/
abbrev subalgQuot (A B : Subalgebra C L) (h : A ≤ B) : Type _ :=
  B ⧸ LinearMap.range (Subalgebra.inclusion h).toLinearMap

/-- Strictly enlarging `A` inside `B` (`A ≤ A' ≤ B`, `∃ t ∈ A', t ∉ A`) strictly decreases
`Module.finrank C (subalgQuot · B)` when `subalgQuot A B` is finite-dimensional over `C`. -/
lemma finrank_subalgQuot_lt_of_strict_between {A A' B : Subalgebra C L}
    (hAA' : A ≤ A') (hA'B : A' ≤ B)
    (hfin : FiniteDimensional C (subalgQuot A B (hAA'.trans hA'B)))
    (hne : ∃ t : L, t ∈ A' ∧ t ∉ A) :
    FiniteDimensional C (subalgQuot A' B hA'B) ∧
      Module.finrank C (subalgQuot A' B hA'B) <
        Module.finrank C (subalgQuot A B (hAA'.trans hA'B)) := by
  let S_A : Submodule C B := LinearMap.range (Subalgebra.inclusion (hAA'.trans hA'B)).toLinearMap
  let S_A' : Submodule C B := LinearMap.range (Subalgebra.inclusion hA'B).toLinearMap
  have hle_S : S_A ≤ S_A' := by
    rintro x ⟨a, rfl⟩
    exact ⟨⟨a.1, hAA' a.2⟩, rfl⟩
  let π : (B ⧸ S_A) →ₗ[C] (B ⧸ S_A') := Submodule.factor hle_S
  have hπ_surj : Function.Surjective π := Submodule.factor_surjective hle_S
  have hfin' : FiniteDimensional C (B ⧸ S_A') := Module.Finite.of_surjective π hπ_surj
  refine ⟨hfin', ?_⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker π
  have hrange : Module.finrank C (LinearMap.range π) = Module.finrank C (B ⧸ S_A') := by
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top]
  obtain ⟨t, htA', htA⟩ := hne
  let q_t : B ⧸ S_A := Submodule.Quotient.mk ⟨t, hA'B htA'⟩
  have hqt_ker : q_t ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := S_A') ⟨t, hA'B htA'⟩ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨⟨t, htA'⟩, rfl⟩
  have hqt_ne0 : q_t ≠ 0 := by
    intro h0
    have hmem : (⟨t, hA'B htA'⟩ : B) ∈ S_A := (Submodule.Quotient.mk_eq_zero S_A).mp h0
    obtain ⟨a, ha⟩ := hmem
    have ha1 : a.1 = t := congr_arg Subtype.val ha
    exact htA (ha1 ▸ a.2)
  have hker_pos : 0 < Module.finrank C (LinearMap.ker π) := by
    have hnt : Nontrivial (LinearMap.ker π) := ⟨⟨⟨q_t, hqt_ker⟩, 0, fun h => hqt_ne0 (congr_arg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  change Module.finrank C (B ⧸ S_A') < Module.finrank C (B ⧸ S_A)
  omega

/-- Linear equivalence of `subalgQuot A B₁` and `subalgQuot A B₂` when `B₁ = B₂`. -/
private noncomputable def subalgQuotEquivOfEq {A B₁ B₂ : Subalgebra C L}
    (h₁ : A ≤ B₁) (h₂ : A ≤ B₂) (hEq : B₁ = B₂) :
    subalgQuot A B₁ h₁ ≃ₗ[C] subalgQuot A B₂ h₂ := by
  subst hEq; exact LinearEquiv.refl C _

/-- If `P ⋖ ⊤` in `Submodule R N`, then `N ⧸ P` is a simple `R`-module. -/
private lemma isSimpleModule_quot_of_covBy_top {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {P : Submodule R N} (h : CovBy P ⊤) : IsSimpleModule R (N ⧸ P) := by
  have hP_ne_top : P ≠ ⊤ := h.ne
  have hnt_ex : ∃ x : N, x ∉ P := by
    by_contra hall; push Not at hall
    exact hP_ne_top (eq_top_iff.mpr fun x _ => hall x)
  obtain ⟨x, hx⟩ := hnt_ex
  have hbot_ne_top : (⊥ : Submodule R (N ⧸ P)) ≠ ⊤ := fun hEq =>
    hx ((Submodule.Quotient.mk_eq_zero P).mp
      ((Submodule.mem_bot R).mp (hEq ▸ Submodule.mem_top (x := Submodule.Quotient.mk (p := P) x))))
  exact
    { exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top⟩
      eq_bot_or_eq_top := fun Q => by
        let Q' : Submodule R N := Q.comap P.mkQ
        have hPQ' : P ≤ Q' := fun y hy => by
          change Submodule.Quotient.mk (p := P) y ∈ Q
          rw [(Submodule.Quotient.mk_eq_zero P).mpr hy]; exact Q.zero_mem
        rcases h.eq_or_eq hPQ' le_top with hEq | hEq
        · left
          rw [eq_bot_iff]
          intro q hq
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective P q
          have hy : y ∈ P := hEq ▸ hq
          exact (Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero P).mpr hy)
        · right
          rw [eq_top_iff]
          intro q _
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective P q
          exact (show y ∈ Q' from hEq.symm ▸ Submodule.mem_top) }

/-- If `R ⧸ I` is a simple `R`-module, then `I` is a maximal ideal of `R`. -/
private lemma ideal_isMaximal_of_isSimpleModule_quot {R : Type*} [CommRing R] {I : Ideal R}
    (h : IsSimpleModule R (R ⧸ I)) : I.IsMaximal := by
  have hne : (⊥ : Submodule R (R ⧸ I)) ≠ ⊤ := bot_ne_top
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 => hne (eq_top_iff.mpr fun q _ => ?_), fun J x hIJ hxI hxJ => ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hr : r ∈ I := by rw [← mul_one r]; exact I.mul_mem_left r h1
    exact (Submodule.mem_bot R).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  · let Q : Submodule R (R ⧸ I) := Submodule.map I.mkQ J
    rcases h.eq_bot_or_eq_top Q with hbot | htop
    · exfalso
      have h0 : I.mkQ x = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_map_of_mem hxJ)
      exact hxI ((Submodule.Quotient.mk_eq_zero I).mp h0)
    · have hmem : I.mkQ 1 ∈ Q := htop ▸ Submodule.mem_top
      obtain ⟨j, hjJ, hjeq⟩ := Submodule.mem_map.mp hmem
      have hsub : 1 - j ∈ I := (Submodule.Quotient.mk_eq_zero I).mp (by
        change I.mkQ (1 - j) = 0; rw [map_sub, hjeq, sub_self])
      have hEq : (1 : R) = (1 - j) + j := by ring
      rw [hEq]; exact J.add_mem (hIJ hsub) hjJ

/-- Every finite-length module over a local `C`-algebra `R` whose residue field is `C`
is finite-dimensional over `C`. -/
lemma finiteDimensional_of_length_ne_top {R M : Type*} [CommRing R] [IsLocalRing R]
    [Algebra C R] [AddCommGroup M] [Module R M] [Module C M] [IsScalarTower C R M]
    (hsurj : Function.Surjective (algebraMap C (IsLocalRing.ResidueField R)))
    (hlen : Module.length R M ≠ ⊤) :
    FiniteDimensional C M := by
  suffices ∀ (n : ℕ) (N : Type _) [AddCommGroup N] [Module R N] [Module C N] [IsScalarTower C R N],
      Module.length R N = n → FiniteDimensional C N by
    exact this (Module.length R M).toNat M (ENat.natCast_toNat hlen).symm
  intro n
  induction n with
  | zero =>
    intro N _ _ _ _ hn
    have hsub : Subsingleton N := Module.length_eq_zero_iff.mp (by simpa using hn)
    exact Module.Finite.of_surjective (0 : C →ₗ[C] N) fun x => ⟨0, Subsingleton.elim _ x⟩
  | succ k ih =>
    intro N _ _ _ _ hn
    have hfin_len : IsFiniteLength R N := Module.length_ne_top_iff.mp (by rw [hn]; exact ENat.natCast_ne_top _)
    obtain ⟨s, hs₁, hs₂⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfin_len
    have hs_len : s.length = k + 1 := ENat.natCast_inj.mp ((Module.length_compositionSeries s hs₁ hs₂).trans hn)
    let P : Submodule R N := s ⟨k, by omega⟩
    have hP_cov : CovBy P ⊤ := by
      have hstep : CovBy (s ⟨k, by omega⟩) (s ⟨k + 1, by omega⟩) := s.step ⟨k, by omega⟩
      have hlast : s ⟨k + 1, by omega⟩ = ⊤ := by
        have hidx : (⟨k + 1, by omega⟩ : Fin (s.length + 1)) = Fin.last s.length := Fin.ext (by simp [hs_len])
        rw [hidx]; exact hs₂
      exact hlast ▸ hstep
    -- `N ⧸ P` is simple, hence 1D over `C`!
    have hsimple : IsSimpleModule R (N ⧸ P) := isSimpleModule_quot_of_covBy_top hP_cov
    have hlen_Q : Module.length R (N ⧸ P) = 1 := Module.length_eq_one_iff.mpr hsimple
    have hlen_add := Module.length_eq_add_of_exact P.subtype P.mkQ P.injective_subtype
      P.mkQ_surjective (LinearMap.exact_subtype_mkQ P)
    have hlen_P : Module.length R P = k := by
      rw [hn, hlen_Q] at hlen_add
      have hP_ne : Module.length R P ≠ ⊤ := fun htop => by
        rw [htop, top_add] at hlen_add
        exact ENat.natCast_ne_top (k + 1) hlen_add
      have hcoe := ENat.natCast_toNat hP_ne
      have hnat_eq : (↑(k + 1) : ENat) = ↑((Module.length R P).toNat + 1) := by
        rw [Nat.cast_add (Module.length R P).toNat 1, Nat.cast_one, hcoe]; exact hlen_add
      have hk_eq : (Module.length R P).toNat = k := by
        have := ENat.natCast_inj.mp hnat_eq; omega
      rw [← hcoe, hk_eq]
    have : FiniteDimensional C P := ih P hlen_P
    -- Show `N ⧸ P` is 1-dimensional over `C`:
    have hx₀_ex : ∃ x₀ : N ⧸ P, x₀ ≠ 0 := by
      have hP_ne : P ≠ ⊤ := hP_cov.ne
      by_contra hall; push Not at hall
      exact hP_ne (eq_top_iff.mpr fun x _ => (Submodule.Quotient.mk_eq_zero P).mp (hall (Submodule.Quotient.mk x)))
    obtain ⟨x₀, hx₀⟩ := hx₀_ex
    have hspan_top : Submodule.span R ({x₀} : Set (N ⧸ P)) = ⊤ :=
      (hsimple.eq_bot_or_eq_top _).resolve_left fun hbot =>
        hx₀ ((Submodule.mem_bot R).mp (hbot ▸ Submodule.subset_span rfl))
    have hm_kill : ∀ r ∈ maximalIdeal R, ∀ y : N ⧸ P, r • y = 0 := by
      intro r hr
      let f_r : (N ⧸ P) →ₗ[R] (N ⧸ P) := LinearMap.lsmul R (N ⧸ P) r
      have hne_top : LinearMap.range f_r ≠ ⊤ := by
        intro htop
        obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp htop x₀
        have hz_span : z ∈ Submodule.span R ({x₀} : Set (N ⧸ P)) := hspan_top ▸ Submodule.mem_top
        rw [Submodule.mem_span_singleton] at hz_span
        obtain ⟨a, rfl⟩ := hz_span
        have hra_eq : (r * a) • x₀ = x₀ := by rw [mul_smul]; exact hz
        have hsub0 : (1 - r * a) • x₀ = 0 := by rw [sub_smul, one_smul, hra_eq, sub_self]
        have hu : IsUnit (1 - r * a) := by
          by_contra hnu
          have h1m : (1 : R) ∈ maximalIdeal R := by
            have hEq : (1 : R) = (1 - r * a) + r * a := by ring
            rw [hEq]
            exact (maximalIdeal R).add_mem ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
              ((maximalIdeal R).mul_mem_right a hr)
          exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
        obtain ⟨u, hu_eq⟩ := hu
        have h0 : x₀ = 0 := by
          calc x₀ = (u⁻¹ : Rˣ) • (u • x₀) := (inv_smul_smul u x₀).symm
            _ = (u⁻¹ : Rˣ) • ((1 - r * a) • x₀) := by rw [← hu_eq]; rfl
            _ = 0 := by rw [hsub0, smul_zero]
        exact hx₀ h0
      have hbot : LinearMap.range f_r = ⊥ := (hsimple.eq_bot_or_eq_top _).resolve_right hne_top
      intro y
      exact (Submodule.mem_bot R).mp (hbot ▸ LinearMap.mem_range_self f_r y)
    have hsurj_C : Function.Surjective (LinearMap.toSpanSingleton C (N ⧸ P) x₀) := by
      intro y
      have hy : y ∈ Submodule.span R ({x₀} : Set (N ⧸ P)) := hspan_top ▸ Submodule.mem_top
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      obtain ⟨c, hc⟩ := hsurj (IsLocalRing.residue R r)
      refine ⟨c, ?_⟩
      have hdiff : r - algebraMap C R c ∈ maximalIdeal R := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change IsLocalRing.residue R (r - algebraMap C R c) = 0
        rw [map_sub, show IsLocalRing.residue R (algebraMap C R c) = algebraMap C (IsLocalRing.ResidueField R) c from rfl,
          hc, sub_self]
      have h0 := hm_kill (r - algebraMap C R c) hdiff x₀
      rw [sub_smul, sub_eq_zero, algebraMap_smul] at h0
      exact h0.symm
    have : FiniteDimensional C (N ⧸ P) :=
      Module.Finite.of_surjective (LinearMap.toSpanSingleton C (N ⧸ P) x₀) hsurj_C
    -- Assemble `FiniteDimensional C N` from `P` and `N ⧸ P`!
    let P_C : Submodule C N := P.restrictScalars C
    have : FiniteDimensional C P_C := ‹FiniteDimensional C P›
    let fQ : (N ⧸ P_C) →ₗ[C] (N ⧸ P) :=
      Submodule.liftQ P_C ((P.mkQ).restrictScalars C)
        (fun _ hx => LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero P).mpr hx))
    have hfQ_inj : Function.Injective fQ := fun q₁ q₂ hEq => by
      obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective P_C q₁
      obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective P_C q₂
      exact (Submodule.Quotient.eq P_C).mpr ((Submodule.Quotient.eq P).mp hEq)
    have : FiniteDimensional C (N ⧸ P_C) := Module.Finite.of_injective fQ hfQ_inj
    exact Module.Finite.of_submodule_quotient P_C

/-- Clearing denominators of a monic polynomial over `locSubalgebra A n`:
if `z ∈ L` is integral over `locSubalgebra A n`, then there exists `s ∈ A`, `s ∉ n`
such that `s * z ∈ integralClosure A L`. -/
lemma exists_notMem_mul_mem_integralClosure {A : Subalgebra C L} {n : Ideal A} [n.IsPrime]
    {z : L} (hz : IsIntegral (locSubalgebra A n) z) :
    ∃ s : A, s ∉ n ∧ s.1 * z ∈ integralClosure A L := by
  classical
  obtain ⟨p, hp_mon, hp_eval⟩ := hz
  let d := p.natDegree
  have hcoeff : ∀ i : Fin d, ∃ a s : A, s ∉ n ∧ (p.coeff i.1).1 = a.1 / s.1 := fun i => (p.coeff i.1).2
  let a_fn : Fin d → A := fun i => (hcoeff i).choose
  let s_fn : Fin d → A := fun i => (hcoeff i).choose_spec.choose
  have hs_not : ∀ i : Fin d, s_fn i ∉ n := fun i => (hcoeff i).choose_spec.choose_spec.1
  have hcoeff_eq : ∀ i : Fin d, (p.coeff i.1).1 = (a_fn i).1 / (s_fn i).1 :=
    fun i => (hcoeff i).choose_spec.choose_spec.2
  let s : A := ∏ i : Fin d, s_fn i
  have hs_not_n : s ∉ n := by
    intro hmem
    have hprod_mem : ∀ (T : Finset (Fin d)), (∏ i ∈ T, s_fn i) ∉ n := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro h1
        exact ‹n.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem n (by simpa using h1) isUnit_one)
      | insert a T ha ih =>
        rw [Finset.prod_insert ha]
        intro hmul
        rcases ‹n.IsPrime›.mem_or_mem hmul with h1 | h2
        · exact hs_not a h1
        · exact ih h2
    exact hprod_mem Finset.univ hmem
  refine ⟨s, hs_not_n, ?_⟩
  -- Construct monic polynomial `q ∈ A[X]` with `aeval (s.1 * z) q = 0`:
  let c_fn : Fin d → A := fun i =>
    s ^ (d - 1 - i.1) * (∏ j ∈ Finset.univ.erase i, s_fn j) * a_fn i
  have hc_val : ∀ i : Fin d, (c_fn i).1 = s.1 ^ (d - i.1) * (p.coeff i.1).1 := fun i => by
    have hsi_ne0 : (s_fn i).1 ≠ 0 := fun h0 => hs_not i (by have : s_fn i = 0 := Subtype.ext h0; rw [this]; exact n.zero_mem)
    have hs_split : s.1 = (∏ j ∈ Finset.univ.erase i, (s_fn j).1) * (s_fn i).1 := by
      have h1 : s = (∏ j ∈ Finset.univ.erase i, s_fn j) * s_fn i :=
        (Finset.prod_erase_mul Finset.univ s_fn (Finset.mem_univ i)).symm
      rw [h1, Subalgebra.coe_mul, show (∏ j ∈ Finset.univ.erase i, s_fn j).1 =
        ∏ j ∈ Finset.univ.erase i, (s_fn j).1 from map_prod A.val _ _]
    have hexp : d - i.1 = (d - 1 - i.1) + 1 := by omega
    rw [hexp, pow_succ, hcoeff_eq i]
    dsimp only [c_fn]
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow,
      show (∏ j ∈ Finset.univ.erase i, s_fn j).1 = ∏ j ∈ Finset.univ.erase i, (s_fn j).1 from map_prod A.val _ _,
      hs_split]
    field_simp [hsi_ne0]
  let q : Polynomial A := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c_fn i) * Polynomial.X ^ i.1
  have hq_mon : q.Monic := by
    have hdeg_sum : (∑ i : Fin d, Polynomial.C (c_fn i) * Polynomial.X ^ i.1).degree < (Polynomial.X ^ d : Polynomial A).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (a := (d : WithBot ℕ)) (WithBot.bot_lt_coe d)]
      intro i _
      exact (Polynomial.degree_C_mul_X_pow_le i.1 (c_fn i)).trans_lt (WithBot.coe_lt_coe.mpr i.2)
    exact (Polynomial.monic_X_pow d).add_of_left hdeg_sum
  refine ⟨q, hq_mon, ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
    show Polynomial.eval₂ (algebraMap A L) (s.1 * z) (∑ i : Fin d, Polynomial.C (c_fn i) * Polynomial.X ^ i.1) =
      ∑ i : Fin d, Polynomial.eval₂ (algebraMap A L) (s.1 * z) (Polynomial.C (c_fn i) * Polynomial.X ^ i.1) from
      map_sum (Polynomial.eval₂RingHom (algebraMap A L) (s.1 * z)) _ _]
  have hp0 : (Polynomial.aeval z p) = 0 := hp_eval
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp_mon.coeff_natDegree, one_smul] at hp0
  have hmul0 : s.1 ^ d * (∑ i ∈ Finset.range d, (p.coeff i).1 * z ^ i + z ^ d) = 0 := by
    have hp0' : ∑ i ∈ Finset.range d, (p.coeff i).1 * z ^ i + z ^ d = 0 := by
      simp only [Algebra.smul_def] at hp0
      exact hp0
    rw [hp0', mul_zero]
  have hsum_eq : ∑ i : Fin d, Polynomial.eval₂ (algebraMap A L) (s.1 * z) (Polynomial.C (c_fn i) * Polynomial.X ^ i.1) =
      s.1 ^ d * ∑ i ∈ Finset.range d, (p.coeff i).1 * z ^ i := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => s.1 ^ d * ((p.coeff i).1 * z ^ i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    change (c_fn i).1 * (s.1 * z) ^ i.1 = s.1 ^ d * ((p.coeff i.1).1 * z ^ i.1)
    rw [hc_val i, mul_pow]
    have hpow : s.1 ^ (d - i.1) * s.1 ^ i.1 = s.1 ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt i.2)]
    calc s.1 ^ (d - i.1) * (p.coeff i.1).1 * (s.1 ^ i.1 * z ^ i.1)
        = (s.1 ^ (d - i.1) * s.1 ^ i.1) * ((p.coeff i.1).1 * z ^ i.1) := by ring
      _ = s.1 ^ d * ((p.coeff i.1).1 * z ^ i.1) := by rw [hpow]
  rw [hsum_eq, mul_pow]
  linear_combination hmul0

/-- Standalone Nakayama stabilization for any ideal `J` of a finite-dimensional `C`-algebra `R`. -/
private lemma exists_sub_one_mem_and_mul_pow_eq_zero_of_finDim
    {R : Type*} [CommRing R] [Algebra C R] [FiniteDimensional C R] (J : Ideal R) :
    ∃ r : R, r - 1 ∈ J ∧ ∀ x ∈ J ^ (Module.finrank C R), r * x = 0 := by
  classical
  let N := Module.finrank C R
  have hpow_antitone : ∀ k : ℕ, J ^ (k + 1) ≤ J ^ k := fun k => Ideal.pow_le_pow_right (Nat.le_succ k)
  have hstab : ∃ k ≤ N, J ^ (k + 1) = J ^ k := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ N, Module.finrank C ((J ^ (k + 1)).restrictScalars C : Submodule C R) <
        Module.finrank C ((J ^ k).restrictScalars C : Submodule C R) := fun k hk =>
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hpow_antitone k) (fun hEq => hno k hk (by
        ext r; exact iff_of_eq (congr_arg (fun S : Submodule C R => r ∈ S) hEq))))
    have hdesc : ∀ k ≤ N + 1, Module.finrank C ((J ^ k).restrictScalars C : Submodule C R) + k ≤ N := by
      intro k
      induction k with
      | zero => intro _; simpa [N] using Submodule.finrank_le ((J ^ 0).restrictScalars C : Submodule C R)
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hstrict k (by omega)
        omega
    have hcontra := hdesc (N + 1) le_rfl
    omega
  obtain ⟨k, hkN, hJk⟩ := hstab
  have hJN_eq : J ^ (N + 1) = J ^ N := by
    have hstep : ∀ d : ℕ, J ^ (k + d) = J ^ k := by
      intro d
      induction d with
      | zero => simp
      | succ d ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, hJk]
    have h1 : J ^ N = J ^ k := by rw [← Nat.add_sub_cancel' hkN, hstep]
    have h2 : J ^ (N + 1) = J ^ k := by
      rw [show N + 1 = k + (N - k + 1) by omega, hstep]
    exact h2.trans h1.symm
  have hJN_fg : (J ^ N : Submodule R R).FG := by
    let b := Module.finBasis C ((J ^ N).restrictScalars C : Submodule C R)
    refine ⟨Finset.univ.image (fun i => (b i).1), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact (b i).2
    · intro y hy
      have hrepr := (b.sum_repr ⟨y, hy⟩).symm
      have hval : y = ∑ i, b.repr ⟨y, hy⟩ i • (b i).1 := by
        have h1 := congr_arg (((J ^ N).restrictScalars C : Submodule C R).subtype) hrepr
        simpa only [map_sum, Submodule.coe_subtype, Submodule.coe_smul_of_tower] using h1
      rw [hval]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hJN_le : (J ^ N : Submodule R R) ≤ J • (J ^ N : Submodule R R) := by
    rw [smul_eq_mul, mul_comm, ← pow_succ, hJN_eq]
  obtain ⟨r, hr1, hr_kill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J (J ^ N) hJN_fg hJN_le
  exact ⟨r, hr1, fun x hx => hr_kill x hx⟩

/-- **Finite-Dimensional Annihilator Stabilization & Nakayama**:
For any subalgebras `A' ≤ Ã` of `L` with `FiniteDimensional C (subalgQuot A' Ã)`, let
`I_M = { r : A' | ∀ x ∈ Ã, r.1 * x.1 ∈ A' }` and `N = finrank C (A' ⧸ I_M)`.
Then for EVERY maximal ideal `n` of `A'` and EVERY `b ∈ n ^ N`, there exists `t ∈ A'`, `t ∉ n`,
such that `t * b ∈ I_M` (hence `b.1 * x.1 ∈ locSubalgebra A' n` for every `x ∈ Ã`)! -/
lemma pow_maximalIdeal_mul_mem_locSubalgebra {A' Ã : Subalgebra C L} (hle : A' ≤ Ã)
    (hfin : FiniteDimensional C (subalgQuot A' Ã hle)) :
    ∃ N : ℕ, ∀ (n : Ideal A') [n.IsMaximal] (b : A'), b ∈ n ^ N →
      ∀ x : Ã, b.1 * x.1 ∈ locSubalgebra A' n := by
  let M := subalgQuot A' Ã hle
  let S_A' : Submodule C Ã := LinearMap.range (Subalgebra.inclusion hle).toLinearMap
  -- Action of `A'` on `M = Ã ⧸ S_A'` by multiplication in `L`:
  let mulL : A' →ₐ[C] Module.End C M :=
    { toFun := fun r =>
        Submodule.liftQ S_A'
          { toFun := fun x => Submodule.Quotient.mk (⟨r.1 * x.1, Ã.mul_mem (hle r.2) x.2⟩ : Ã)
            map_add' := fun x y => by
              change Submodule.Quotient.mk (p := S_A') (⟨r.1 * (x.1 + y.1), _⟩ : Ã) =
                Submodule.Quotient.mk (p := S_A') (⟨r.1 * x.1, _⟩ : Ã) +
                Submodule.Quotient.mk (p := S_A') (⟨r.1 * y.1, _⟩ : Ã)
              rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
              change r.1 * (x.1 + y.1) = r.1 * x.1 + r.1 * y.1; ring
            map_smul' := fun c x => by
              change Submodule.Quotient.mk (p := S_A') (⟨r.1 * (c • x.1), _⟩ : Ã) =
                c • Submodule.Quotient.mk (p := S_A') (⟨r.1 * x.1, _⟩ : Ã)
              rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
              change r.1 * (c • x.1) = c • (r.1 * x.1); rw [mul_smul_comm] }
          (fun x hx => by
            obtain ⟨a, rfl⟩ := hx
            change Submodule.Quotient.mk (p := S_A') (⟨r.1 * a.1, _⟩ : Ã) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨r * a, rfl⟩)
      map_one' := by
        ext x
        change Submodule.Quotient.mk (p := S_A') (⟨1 * x.1, _⟩ : Ã) = Submodule.Quotient.mk x
        congr 1; apply Subtype.ext; exact one_mul x.1
      map_mul' := fun r₁ r₂ => by
        ext x
        change Submodule.Quotient.mk (p := S_A') (⟨(r₁.1 * r₂.1) * x.1, _⟩ : Ã) =
          Submodule.Quotient.mk (p := S_A') (⟨r₁.1 * (r₂.1 * x.1), _⟩ : Ã)
        congr 1; apply Subtype.ext; exact mul_assoc _ _ _
      map_zero' := by
        ext x
        change Submodule.Quotient.mk (p := S_A') (⟨0 * x.1, _⟩ : Ã) = 0
        rw [Submodule.Quotient.mk_eq_zero]; exact ⟨0, Subtype.ext (by simp)⟩
      map_add' := fun r₁ r₂ => by
        ext x
        change Submodule.Quotient.mk (p := S_A') (⟨(r₁.1 + r₂.1) * x.1, _⟩ : Ã) =
          Submodule.Quotient.mk (p := S_A') (⟨r₁.1 * x.1, _⟩ : Ã) +
          Submodule.Quotient.mk (p := S_A') (⟨r₂.1 * x.1, _⟩ : Ã)
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; exact add_mul _ _ _
      commutes' := fun c => by
        ext x
        change Submodule.Quotient.mk (p := S_A') (⟨(algebraMap C L c) * x.1, _⟩ : Ã) = c • Submodule.Quotient.mk x
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
        exact (Algebra.smul_def c x.1).symm }
  let I_M : Ideal A' := RingHom.ker mulL.toRingHom
  have hIM_mem : ∀ r : A', r ∈ I_M ↔ ∀ x : Ã, r.1 * x.1 ∈ A' := fun r => by
    constructor
    · intro hr x
      have h0 : mulL r (Submodule.Quotient.mk x) = 0 := by
        have hker0 : mulL r = 0 := RingHom.mem_ker.mp hr
        rw [hker0]; rfl
      have hmem : (⟨r.1 * x.1, Ã.mul_mem (hle r.2) x.2⟩ : Ã) ∈ S_A' :=
        (Submodule.Quotient.mk_eq_zero S_A').mp h0
      obtain ⟨a, ha⟩ := hmem
      have ha1 : a.1 = r.1 * x.1 := congr_arg Subtype.val ha
      exact ha1 ▸ a.2
    · intro h
      rw [RingHom.mem_ker]
      ext x
      change Submodule.Quotient.mk (p := S_A') (⟨r.1 * x.1, _⟩ : Ã) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨r.1 * x.1, h x⟩, rfl⟩
  let R := A' ⧸ I_M
  let ιR : R →ₗ[C] Module.End C M :=
    (Ideal.Quotient.liftₐ I_M mulL (fun _ h => RingHom.mem_ker.mp h)).toLinearMap
  have hιR_inj : Function.Injective ιR := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr hq)
  have : FiniteDimensional C (Module.End C M) := inferInstance
  have : FiniteDimensional C R := Module.Finite.of_injective ιR hιR_inj
  let N := Module.finrank C R
  refine ⟨N, fun n hn b hb x => ?_⟩
  by_cases hIn : I_M ≤ n
  · let qmk := Ideal.Quotient.mk I_M
    let J : Ideal R := n.map qmk
    obtain ⟨r, hr1, hr_kill⟩ := exists_sub_one_mem_and_mul_pow_eq_zero_of_finDim (C := C) J
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
    have ht_not : t ∉ n := by
      have hsub1 : t - 1 ∈ n := by
        have hker_le : RingHom.ker qmk ≤ n := by
          change RingHom.ker (Ideal.Quotient.mk I_M) ≤ n
          rw [Ideal.mk_ker]; exact hIn
        have hcomap : J.comap qmk = n := by
          rw [Ideal.comap_map_of_surjective qmk Ideal.Quotient.mk_surjective,
            sup_eq_left.mpr (by rwa [← RingHom.ker_eq_comap_bot])]
        rw [← hcomap, Ideal.mem_comap, map_sub, map_one]; exact hr1
      intro htn
      have h1n : (1 : A') ∈ n := by
        have hEq : (1 : A') = t - (t - 1) := by ring
        rw [hEq]; exact n.sub_mem htn hsub1
      exact hn.ne_top (Ideal.eq_top_of_isUnit_mem n h1n isUnit_one)
    have htb_IM : t * b ∈ I_M := by
      have hb_J : qmk b ∈ J ^ N := by
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem qmk hb
      have h0 : qmk t * qmk b = 0 := hr_kill (qmk b) hb_J
      rw [← map_mul] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hmemA' : (t * b).1 * x.1 ∈ A' := (hIM_mem (t * b)).mp htb_IM x
    have ht0 : t.1 ≠ 0 := fun h0 => ht_not (by have : t = 0 := Subtype.ext h0; rw [this]; exact n.zero_mem)
    exact ⟨⟨(t * b).1 * x.1, hmemA'⟩, t, ht_not, by
      change b.1 * x.1 = (t.1 * b.1 * x.1) / t.1
      field_simp [ht0]⟩
  · -- `I_M ⊄ n`: pick `t ∈ I_M \ n`; then `t * b ∈ I_M` directly!
    obtain ⟨t, htIM, ht_not⟩ := IsConcreteLE.not_le_iff_exists.mp hIn
    have htb_IM : t * b ∈ I_M := I_M.mul_mem_right b htIM
    have hmemA' : (t * b).1 * x.1 ∈ A' := (hIM_mem (t * b)).mp htb_IM x
    have ht0 : t.1 ≠ 0 := fun h0 => ht_not (by have : t = 0 := Subtype.ext h0; rw [this]; exact n.zero_mem)
    exact ⟨⟨(t * b).1 * x.1, hmemA'⟩, t, ht_not, by
      change b.1 * x.1 = (t.1 * b.1 * x.1) / t.1
      field_simp [ht0]⟩

/-- **CRT Localization Dimension Bound**:
Given subalgebras `A' ≤ Ã` of `L` with `Ã = integralClosureC A'` and `FiniteDimensional C (subalgQuot A' Ã)`,
for any finite set `S : Finset (Ideal A')` of maximal ideals of `A'`, letting `O_n = locSubalgebra A' n`
and `Ã_n = integralClosureC O_n`, we have:
`∑ n ∈ S, finrank C (subalgQuot O_n Ã_n) ≤ finrank C (subalgQuot A' Ã)`! -/
lemma sum_finrank_loc_subalgQuot_le {A' : Subalgebra C L}
    (hle_int : A' ≤ integralClosureC A')
    (hfin : FiniteDimensional C (subalgQuot A' (integralClosureC A') hle_int))
    (S : Finset (Ideal A')) (hS_max : ∀ n ∈ S, n.IsMaximal) :
    let hle_loc : ∀ n (hn : n ∈ S),
        @locSubalgebra C L _ _ _ A' n (hS_max n hn).isPrime ≤
          integralClosureC (@locSubalgebra C L _ _ _ A' n (hS_max n hn).isPrime) :=
      fun n hn x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : @locSubalgebra C L _ _ _ A' n (hS_max n hn).isPrime))
    ∑ n ∈ S.attach,
      Module.finrank C (subalgQuot (@locSubalgebra C L _ _ _ A' n.1 (hS_max n.1 n.2).isPrime)
        (integralClosureC (@locSubalgebra C L _ _ _ A' n.1 (hS_max n.1 n.2).isPrime))
        (hle_loc n.1 n.2)) ≤
      Module.finrank C (subalgQuot A' (integralClosureC A') hle_int) := by
  classical
  dsimp only
  let Ã : Subalgebra C L := integralClosureC A'
  obtain ⟨N, hN⟩ := pow_maximalIdeal_mul_mem_locSubalgebra hle_int hfin
  -- For each `n ∈ S`, define the natural `C`-linear map `ψ_n : subalgQuot A' Ã →ₗ[C] subalgQuot O_n Ã_n`:
  let O_of : ∀ n : {n // n ∈ S}, Subalgebra C L :=
    fun n => @locSubalgebra C L _ _ _ A' n.1 (hS_max n.1 n.2).isPrime
  let Ã_of : ∀ n : {n // n ∈ S}, Subalgebra C L := fun n => integralClosureC (O_of n)
  have hA'_le_O : ∀ n : {n // n ∈ S}, A' ≤ O_of n :=
    fun n => @le_locSubalgebra C L _ _ _ A' n.1 (hS_max n.1 n.2).isPrime
  have hO_le_Ã : ∀ n : {n // n ∈ S}, O_of n ≤ Ã_of n :=
    fun n x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : O_of n))
  have hÃ_le_Ã : ∀ n : {n // n ∈ S}, Ã ≤ Ã_of n := fun n x hx => by
    obtain ⟨p, hp_mon, hp_eval⟩ := hx
    let ι : A' →+* O_of n := (Subalgebra.inclusion (hA'_le_O n)).toRingHom
    refine ⟨p.map ι, hp_mon.map ι, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp_eval
  let S_A' : Submodule C Ã := LinearMap.range (Subalgebra.inclusion hle_int).toLinearMap
  let ψ : ∀ n : {n // n ∈ S}, subalgQuot A' Ã hle_int →ₗ[C] subalgQuot (O_of n) (Ã_of n) (hO_le_Ã n) :=
    fun n =>
      Submodule.liftQ S_A'
        ((Submodule.mkQ _).comp (Subalgebra.inclusion (hÃ_le_Ã n)).toLinearMap)
        (fun x hx => by
          obtain ⟨a, rfl⟩ := hx
          change Submodule.Quotient.mk (p := LinearMap.range (Subalgebra.inclusion (hO_le_Ã n)).toLinearMap)
            ⟨a.1, hÃ_le_Ã n (hle_int a.2)⟩ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨⟨a.1, hA'_le_O n a.2⟩, rfl⟩)
  -- Each `ψ n` is surjective:
  have hψ_surj : ∀ n : {n // n ∈ S}, Function.Surjective (ψ n) := fun n y => by
    have : n.1.IsMaximal := hS_max n.1 n.2
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨s, hs_not, hsz⟩ := @exists_notMem_mul_mem_integralClosure C L _ _ _ A' n.1
      (hS_max n.1 n.2).isPrime z.1 z.2
    have hcop_pow : IsCoprime (Ideal.span ({s} : Set A')) (n.1 ^ N) := by
      refine IsCoprime.pow_right ?_
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra htop
      have hEq : n.1 = Ideal.span ({s} : Set A') ⊔ n.1 :=
        (hS_max n.1 n.2).eq_of_le htop le_sup_right
      exact hs_not (hEq ▸ (le_sup_left : Ideal.span ({s} : Set A') ≤ _) (Ideal.subset_span rfl))
    rw [Ideal.isCoprime_iff_exists] at hcop_pow
    obtain ⟨u, hu, b, hb, hub⟩ := hcop_pow
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    let x_Ã : Ã := ⟨s.1 * z.1, hsz⟩
    refine ⟨Submodule.Quotient.mk ⟨a.1 * x_Ã.1, Ã.mul_mem (hle_int a.2) x_Ã.2⟩, ?_⟩
    change Submodule.Quotient.mk (p := LinearMap.range (Subalgebra.inclusion (hO_le_Ã n)).toLinearMap)
      ⟨a.1 * x_Ã.1, _⟩ = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    have hbx_O : b.1 * x_Ã.1 ∈ O_of n := @hN n.1 (hS_max n.1 n.2) b hb x_Ã
    have hs_inv_O : s.1⁻¹ ∈ O_of n := ⟨1, s, hs_not, by simp [one_div]⟩
    have hdiff_O : a.1 * x_Ã.1 - z.1 ∈ O_of n := by
      have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by have : s = 0 := Subtype.ext h0; rw [this]; exact n.1.zero_mem)
      have hub_val : s.1 * a.1 + b.1 = 1 := congr_arg Subtype.val hub
      have hEq : a.1 * x_Ã.1 - z.1 = - ((b.1 * x_Ã.1) * s.1⁻¹) := by
        change a.1 * (s.1 * z.1) - z.1 = - ((b.1 * (s.1 * z.1)) * s.1⁻¹)
        have h1 : (s.1 * a.1 - 1) * z.1 = - (b.1 * z.1) := by linear_combination z.1 * hub_val
        calc a.1 * (s.1 * z.1) - z.1 = (s.1 * a.1 - 1) * z.1 := by ring
          _ = - (b.1 * z.1) := h1
          _ = - ((b.1 * (s.1 * z.1)) * s.1⁻¹) := by field_simp [hs0]
      rw [hEq]
      exact (O_of n).neg_mem ((O_of n).mul_mem hbx_O hs_inv_O)
    exact ⟨⟨a.1 * x_Ã.1 - z.1, hdiff_O⟩, Subtype.ext rfl⟩
  -- For each `n ∈ S`, build CRT idempotent `e_n ∈ A'` with `1 - e_n ∈ n^N` and `e_n ∈ n'^N` (`n' ≠ n`):
  have hcrt : ∀ n : {n // n ∈ S}, ∃ e : A', 1 - e ∈ n.1 ^ N ∧
      ∀ n' : {n // n ∈ S}, n' ≠ n → e ∈ n'.1 ^ N := fun n => by
    have hcop_prod : IsCoprime (n.1 ^ N) (∏ n' ∈ S.attach.erase n, n'.1 ^ N) := by
      refine IsCoprime.prod_right fun n' hn' => ?_
      have hne : n' ≠ n := (Finset.mem_erase.mp hn').1
      have hne_val : n.1 ≠ n'.1 := fun h => hne (Subtype.ext h.symm)
      refine IsCoprime.pow_left (IsCoprime.pow_right ?_)
      rw [Ideal.isCoprime_iff_sup_eq]
      exact (hS_max n.1 n.2).coprime_of_ne (hS_max n'.1 n'.2) hne_val
    rw [Ideal.isCoprime_iff_exists] at hcop_prod
    obtain ⟨u, hu, e, he, hue⟩ := hcop_prod
    refine ⟨e, ?_, fun n' hne => ?_⟩
    · have h1e : 1 - e = u := by linear_combination -hue
      rw [h1e]; exact hu
    · have hmem : n' ∈ S.attach.erase n := Finset.mem_erase.mpr ⟨hne, Finset.mem_attach _ _⟩
      exact (Finset.inf_le hmem : (S.attach.erase n).inf (fun n' => n'.1 ^ N) ≤ n'.1 ^ N) (Ideal.prod_le_inf he)
  -- Product map `Ψ : subalgQuot A' Ã →ₗ[C] ∀ n : {n // n ∈ S}, subalgQuot (O_of n) (Ã_of n)` is surjective:
  let Ψ : subalgQuot A' Ã hle_int →ₗ[C] ∀ n : {n // n ∈ S}, subalgQuot (O_of n) (Ã_of n) (hO_le_Ã n) :=
    LinearMap.pi ψ
  have hΨ_surj : Function.Surjective Ψ := by
    intro y
    let lift_x : ∀ n : {n // n ∈ S}, Ã := fun n =>
      (Submodule.mkQ_surjective S_A' (hψ_surj n (y n)).choose).choose
    have hlift_spec : ∀ n : {n // n ∈ S}, ψ n (Submodule.Quotient.mk (lift_x n)) = y n := fun n => by
      have h1 := (Submodule.mkQ_surjective S_A' (hψ_surj n (y n)).choose).choose_spec
      change ψ n (S_A'.mkQ (lift_x n)) = y n
      rw [h1]
      exact (hψ_surj n (y n)).choose_spec
    let e_fn : ∀ n : {n // n ∈ S}, A' := fun n => (hcrt n).choose
    have he1 : ∀ n : {n // n ∈ S}, 1 - e_fn n ∈ n.1 ^ N := fun n => (hcrt n).choose_spec.1
    have he0 : ∀ n n' : {n // n ∈ S}, n' ≠ n → e_fn n ∈ n'.1 ^ N := fun n => (hcrt n).choose_spec.2
    let x_tot : Ã := ∑ n : {n // n ∈ S}, ⟨(e_fn n).1 * (lift_x n).1, Ã.mul_mem (hle_int (e_fn n).2) (lift_x n).2⟩
    refine ⟨Submodule.Quotient.mk x_tot, ?_⟩
    funext n₀
    change ψ n₀ (Submodule.Quotient.mk x_tot) = y n₀
    have hx_sum : Submodule.Quotient.mk (p := S_A') x_tot =
        ∑ n : {n // n ∈ S}, Submodule.Quotient.mk ⟨(e_fn n).1 * (lift_x n).1, Ã.mul_mem (hle_int (e_fn n).2) (lift_x n).2⟩ :=
      map_sum (Submodule.mkQ S_A') _ _
    rw [hx_sum, map_sum, Finset.sum_eq_single n₀]
    · rw [← hlift_spec n₀]
      change Submodule.Quotient.mk (p := LinearMap.range (Subalgebra.inclusion (hO_le_Ã n₀)).toLinearMap)
        ⟨(e_fn n₀).1 * (lift_x n₀).1, _⟩ = Submodule.Quotient.mk ⟨(lift_x n₀).1, _⟩
      rw [Submodule.Quotient.eq]
      have hdiff_O : (e_fn n₀).1 * (lift_x n₀).1 - (lift_x n₀).1 ∈ O_of n₀ := by
        have h1 : (e_fn n₀).1 * (lift_x n₀).1 - (lift_x n₀).1 = - ((1 - e_fn n₀).1 * (lift_x n₀).1) := by
          change (e_fn n₀).1 * (lift_x n₀).1 - (lift_x n₀).1 = - ((1 - (e_fn n₀).1) * (lift_x n₀).1); ring
        rw [h1]
        exact (O_of n₀).neg_mem (@hN n₀.1 (hS_max n₀.1 n₀.2) (1 - e_fn n₀) (he1 n₀) (lift_x n₀))
      exact ⟨⟨(e_fn n₀).1 * (lift_x n₀).1 - (lift_x n₀).1, hdiff_O⟩, Subtype.ext rfl⟩
    · intro n _ hne
      change Submodule.Quotient.mk (p := LinearMap.range (Subalgebra.inclusion (hO_le_Ã n₀)).toLinearMap)
        ⟨(e_fn n).1 * (lift_x n).1, _⟩ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨(e_fn n).1 * (lift_x n).1, @hN n₀.1 (hS_max n₀.1 n₀.2) (e_fn n) (he0 n n₀ hne.symm) (lift_x n)⟩,
        Subtype.ext rfl⟩
    · intro hnot; exact absurd (Finset.mem_univ n₀) hnot
  have : ∀ n : {n // n ∈ S}, FiniteDimensional C (subalgQuot (O_of n) (Ã_of n) (hO_le_Ã n)) :=
    fun n => Module.Finite.of_surjective (ψ n) (hψ_surj n)
  have hle_pi : Module.finrank C (∀ n : {n // n ∈ S}, subalgQuot (O_of n) (Ã_of n) (hO_le_Ã n)) ≤
      Module.finrank C (subalgQuot A' Ã hle_int) := by
    have h1 := LinearMap.finrank_range_le Ψ
    rwa [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top] at h1
  rw [Module.finrank_pi_fintype] at hle_pi
  exact (by simpa only [Finset.univ_eq_attach] using hle_pi)

/-- Any `C`-algebra isomorphism `eL : L₁ ≃ₐ[C] L₂` mapping `A₁` onto `A₂` induces equal
`finrank C (subalgQuot Aᵢ (integralClosureC Aᵢ))`. -/
private lemma finrank_subalgQuot_integralClosure_eq_of_algEquiv {L₁ L₂ : Type*}
    [Field L₁] [Field L₂] [Algebra C L₁] [Algebra C L₂]
    (eL : L₁ ≃ₐ[C] L₂) (A₁ : Subalgebra C L₁) (A₂ : Subalgebra C L₂)
    (hmap_A : A₁.map eL.toAlgHom = A₂)
    (h₁ : A₁ ≤ integralClosureC A₁) (h₂ : A₂ ≤ integralClosureC A₂) :
    Module.finrank C (subalgQuot A₁ (integralClosureC A₁) h₁) =
      Module.finrank C (subalgQuot A₂ (integralClosureC A₂) h₂) := by
  have hmap_Ã : (integralClosureC A₁).map eL.toAlgHom = integralClosureC A₂ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨p, hp_mon, hp_eval⟩ := hz
      let eA : A₁ →+* A₂ :=
        { toFun := fun a => ⟨eL a.1, hmap_A ▸ ⟨a.1, a.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one eL)
          map_mul' := fun _ _ => Subtype.ext (map_mul eL _ _)
          map_zero' := Subtype.ext (map_zero eL)
          map_add' := fun _ _ => Subtype.ext (map_add eL _ _) }
      refine ⟨p.map eA, hp_mon.map eA, ?_⟩
      rw [Polynomial.eval₂_map]
      have h1 := congr_arg eL.toRingHom hp_eval
      rw [map_zero, Polynomial.hom_eval₂] at h1
      exact h1
    · intro hy
      refine ⟨eL.symm y, ?_, eL.apply_symm_apply y⟩
      obtain ⟨p, hp_mon, hp_eval⟩ := hy
      let eA' : A₂ →+* A₁ :=
        { toFun := fun a => ⟨eL.symm a.1, by
            have : a.1 ∈ A₁.map eL.toAlgHom := hmap_A.symm ▸ a.2
            obtain ⟨b, hb, hba⟩ := this
            change eL b = a.1 at hba
            rw [← hba, eL.symm_apply_apply]; exact hb⟩
          map_one' := Subtype.ext (map_one eL.symm)
          map_mul' := fun _ _ => Subtype.ext (map_mul eL.symm _ _)
          map_zero' := Subtype.ext (map_zero eL.symm)
          map_add' := fun _ _ => Subtype.ext (map_add eL.symm _ _) }
      refine ⟨p.map eA', hp_mon.map eA', ?_⟩
      rw [Polynomial.eval₂_map]
      have h1 := congr_arg eL.symm.toRingHom hp_eval
      rw [map_zero, Polynomial.hom_eval₂] at h1
      exact h1
  let eÃ : integralClosureC A₁ ≃ₗ[C] integralClosureC A₂ :=
    { toFun := fun x => ⟨eL x.1, hmap_Ã ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨eL.symm y.1, by
        have : y.1 ∈ (integralClosureC A₁).map eL.toAlgHom := hmap_Ã.symm ▸ y.2
        obtain ⟨x, hx, hxy⟩ := this
        change eL x = y.1 at hxy
        rw [← hxy, eL.symm_apply_apply]; exact hx⟩
      left_inv := fun x => Subtype.ext (eL.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eL.apply_symm_apply y.1)
      map_add' := fun _ _ => Subtype.ext (map_add eL _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul eL _ _) }
  let eQ : subalgQuot A₁ (integralClosureC A₁) h₁ ≃ₗ[C] subalgQuot A₂ (integralClosureC A₂) h₂ :=
    Submodule.Quotient.equiv _ _ eÃ (by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨⟨eL a.1, hmap_A ▸ ⟨a.1, a.2, rfl⟩⟩, Subtype.ext rfl⟩
      · rintro ⟨b, hb⟩
        have hmem : b.1 ∈ A₁.map eL.toAlgHom := hmap_A.symm ▸ b.2
        obtain ⟨a, ha, hab⟩ := hmem
        change eL a = b.1 at hab
        refine ⟨⟨a, h₁ ha⟩, ⟨⟨a, ha⟩, rfl⟩,
          Subtype.ext (by change eL a = y.1; rw [hab, ← congr_arg Subtype.val hb]; rfl)⟩)
  exact LinearEquiv.finrank_eq eQ

/-- Extract a nonzero conductor element from a finite integral closure `integralClosure R L`. -/
private lemma exists_conductor_of_finite_integralClosure (R : Subalgebra C L)
    [IsFractionRing R L] [Module.Finite R (integralClosure R (FractionRing R))] :
    Module.Finite R (integralClosure R L) ∧
      ∃ d : R, d ≠ 0 ∧ ∀ z : integralClosure R L, d.1 * z.1 ∈ R := by
  classical
  let eF : FractionRing R ≃ₐ[R] L := IsLocalization.algEquiv (nonZeroDivisors R) (FractionRing R) L
  let eInt : integralClosure R (FractionRing R) ≃ₗ[R] integralClosure R L :=
    { toFun := fun x => ⟨eF x.1, by
        obtain ⟨q, hq_mon, hq_eval⟩ := x.2
        refine ⟨q, hq_mon, ?_⟩
        have h1 := congr_arg eF.toRingHom hq_eval
        rw [map_zero, Polynomial.hom_eval₂] at h1
        have hcomp : eF.toRingHom.comp (algebraMap R (FractionRing R)) = algebraMap R L := by
          ext r; exact eF.commutes r
        rwa [hcomp] at h1⟩
      invFun := fun y => ⟨eF.symm y.1, by
        obtain ⟨q, hq_mon, hq_eval⟩ := y.2
        refine ⟨q, hq_mon, ?_⟩
        have h1 := congr_arg eF.symm.toRingHom hq_eval
        rw [map_zero, Polynomial.hom_eval₂] at h1
        have hcomp : eF.symm.toRingHom.comp (algebraMap R L) = algebraMap R (FractionRing R) := by
          ext r; exact eF.symm.commutes r
        rwa [hcomp] at h1⟩
      left_inv := fun x => Subtype.ext (eF.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eF.apply_symm_apply y.1)
      map_add' := fun _ _ => Subtype.ext (map_add eF _ _)
      map_smul' := fun r x => Subtype.ext (by
        change eF (r • x.1) = r • eF x.1
        exact map_smul eF r x.1) }
  have hfin_L : Module.Finite R (integralClosure R L) := Module.Finite.equiv eInt
  refine ⟨hfin_L, ?_⟩
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := integralClosure R L)
  have hdenom : ∀ g : integralClosure R L, ∃ (a s : R), s ≠ 0 ∧ g.1 * s.1 = a.1 := fun g => by
    obtain ⟨⟨a, s⟩, hgs⟩ := IsLocalization.surj (nonZeroDivisors R) g.1
    exact ⟨a, s.1, nonZeroDivisors.ne_zero s.2, hgs⟩
  let s_fn : integralClosure R L → R := fun g => (hdenom g).choose_spec.choose
  have hs_ne0 : ∀ g, s_fn g ≠ 0 := fun g => (hdenom g).choose_spec.choose_spec.1
  have hs_mul : ∀ g, (s_fn g).1 * g.1 ∈ R := fun g => by
    have h1 := (hdenom g).choose_spec.choose_spec.2
    rw [mul_comm, h1]
    exact (hdenom g).choose.2
  let d : R := ∏ g ∈ G, s_fn g
  have hd_ne0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hs_ne0 g
  refine ⟨d, hd_ne0, fun z => ?_⟩
  have hz_mem : z ∈ Submodule.span R (G : Set (integralClosure R L)) := hG.symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ ihx ihy => by
    change d.1 * (x.1 + y.1) ∈ R; rw [mul_add]; exact R.add_mem ihx ihy)
    (fun r x _ ihx => by
      change d.1 * (r.1 * x.1) ∈ R
      rw [show d.1 * (r.1 * x.1) = r.1 * (d.1 * x.1) by ring]
      exact R.mul_mem r.2 ihx) hz_mem
  intro g hg
  have hd_split : d = (∏ g' ∈ G.erase g, s_fn g') * s_fn g := (Finset.prod_erase_mul G s_fn hg).symm
  rw [hd_split, Subalgebra.coe_mul, mul_assoc]
  exact R.mul_mem (∏ g' ∈ G.erase g, s_fn g').2 (hs_mul g)

end AbstractDelta

/-! ## Section 2: Local Delta Invariant on a Smooth Projective Surface & Strict Blowup Drop -/

section CurveDelta

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- A non-trivial `R`-linear combination of regular parameters `u, v` cannot lie in `m^2`. -/
private lemma linear_combo_notMem_sq {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R))
    {a b : R} (hab : a ∉ maximalIdeal R ∨ b ∉ maximalIdeal R) :
    a * u + b * v ∉ maximalIdeal R ^ 2 := by
  intro hmem
  have hsum : (∑ k : Fin 2, (if k.1 = 0 then a else b) * u ^ (1 - k.1) * v ^ k.1) ∈ maximalIdeal R ^ 2 := by
    convert hmem using 1; simp [Fin.sum_univ_two]
  have hcoeff := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 (fun k => if k.1 = 0 then a else b) hsum
  rcases hab with ha | hb
  · exact ha (by simpa using hcoeff ⟨0, by omega⟩)
  · exact hb (by simpa using hcoeff ⟨1, by omega⟩)

/-- Every regular parameter `u` (when `maximalIdeal R = Ideal.span {u, v}`) is nonzero with `multAt R u = 1`. -/
private lemma param_left_multAt_one {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R)) :
    u ≠ 0 ∧ multAt R u = 1 := by
  have h1_not_m : (1 : R) ∉ maximalIdeal R := fun h1 =>
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hu_not2 : u ∉ maximalIdeal R ^ 2 := by
    have h := linear_combo_notMem_sq hmax (a := 1) (b := 0) (Or.inl h1_not_m)
    simpa using h
  have hu0 : u ≠ 0 := fun h0 => hu_not2 (h0 ▸ zero_mem _)
  have h1 : 1 ≤ multAt R u := (multAt_pos_iff_mem_maximalIdeal hu0).mpr
    (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
  have h2 : multAt R u ≤ 1 := by
    by_contra hgt
    exact hu_not2 ((Ideal.pow_le_pow_right (by omega : 2 ≤ multAt R u)) (mem_pow_multAt hu0))
  exact ⟨hu0, by omega⟩

/-- The canonical `C`-algebra isomorphism `ResidueField A ≃ₐ[C] ResidueField B` for equal local
subalgebras `A = B` of `K`. -/
private noncomputable def residueFieldEquivOfEq {A B : Subalgebra C K} [IsLocalRing A] [IsLocalRing B]
    (h : A = B) : IsLocalRing.ResidueField A ≃ₐ[C] IsLocalRing.ResidueField B := by
  subst h; exact AlgEquiv.refl

/-- The local ring `O_{C₀, P} ⊆ ResidueField C₀.1` of a prime divisor `C₀` at a closed point `P`
lying on `C₀`, defined as the image of `P.1` under `IsLocalRing.residue C₀.1`. -/
noncomputable def curveLocalRing (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀) :
    Subalgebra C (IsLocalRing.ResidueField C₀.1) :=
  ((Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hP)).range

/-- The normalization `Ã_P = integralClosureC O_{C₀, P}`. -/
noncomputable def curveNormRing (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀) :
    Subalgebra C (IsLocalRing.ResidueField C₀.1) :=
  integralClosureC (curveLocalRing S C₀ P hP)

omit [IsAlgClosed C] in
lemma curveLocalRing_le_curveNormRing (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀) :
    curveLocalRing S C₀ P hP ≤ curveNormRing S C₀ P hP :=
  fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : curveLocalRing S C₀ P hP))

/-- The **local delta invariant** `δ_P(C₀) = dim_C(Ã_P ⧸ O_{C₀, P})` at a closed point `P` on `C₀`. -/
noncomputable def deltaLocal (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀) : ℕ :=
  Module.finrank C (subalgQuot (curveLocalRing S C₀ P hP) (curveNormRing S C₀ P hP)
    (curveLocalRing_le_curveNormRing S C₀ P hP))

omit [IsAlgClosed C] in
/-- Standalone bridge matching `deltaLocal S' C_st Q` to `finrank (subalgQuot O_Q (integralClosureC O_Q))`. -/
private lemma deltaLocal_eq_finrank_of_range_eq
    (S' : SmoothProjSurface C K) (C_st : S'.toProjModel.PrimeDiv) (Q : S'.toProjModel.ClosedPt)
    (hQC : Q.onDiv C_st) {D₀ : Subalgebra C K} [IsLocalRing D₀]
    (hEq : C_st.1 = D₀) (hQD₀ : Q.1 ≤ D₀)
    (O_Q : Subalgebra C (IsLocalRing.ResidueField D₀))
    (hO_Q : ((Ideal.Quotient.mkₐ C (maximalIdeal D₀)).comp (Subalgebra.inclusion hQD₀)).range = O_Q) :
    deltaLocal S' C_st Q hQC =
      Module.finrank C (subalgQuot O_Q (integralClosureC O_Q)
        (fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : O_Q)))) := by
  subst hEq
  have hA_eq : curveLocalRing S' C_st Q hQC = O_Q := hO_Q
  exact finrank_subalgQuot_integralClosure_eq_of_algEquiv AlgEquiv.refl
    (curveLocalRing S' C_st Q hQC) O_Q (by simpa [Subalgebra.map_id] using hA_eq)
    (curveLocalRing_le_curveNormRing S' C_st Q hQC)
    (fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : O_Q)))

omit [IsAlgClosed C] in
/-- Localization of the image of `O_Q = locSubalgebra B m_Q` inside `ResidueField D₀` equals
`locSubalgebra A' n` for a maximal ideal `n` of `A'`. -/
private lemma range_residue_eq_locSubalgebra_of_locSubalgebra
    {D₀ B O_Q : Subalgebra C K} [IsLocalRing D₀] [IsLocalRing O_Q]
    (hB_D₀ : B ≤ D₀) (hB_Q : B ≤ O_Q) (hQ_D₀ : O_Q ≤ D₀)
    (ev_Q : O_Q →ₐ[C] C)
    (hev_ker : ∀ x : O_Q, ev_Q x = 0 ↔ x ∈ maximalIdeal O_Q)
    (hQ_loc : O_Q = @locSubalgebra C K _ _ _ B
      ((maximalIdeal O_Q).comap (Subalgebra.inclusion hB_Q).toRingHom) (Ideal.IsPrime.comap _)) :
    let L := IsLocalRing.ResidueField D₀
    let fB : B →ₐ[C] L := (Ideal.Quotient.mkₐ C (maximalIdeal D₀)).comp (Subalgebra.inclusion hB_D₀)
    let A' : Subalgebra C L := fB.range
    ∃ (n : Ideal A') (hn : n.IsMaximal),
      ((Ideal.Quotient.mkₐ C (maximalIdeal D₀)).comp (Subalgebra.inclusion hQ_D₀)).range =
        @locSubalgebra C L _ _ _ A' n hn.isPrime ∧
      (∀ b : B, (⟨fB b, ⟨b, rfl⟩⟩ : A') ∈ n ↔ (⟨b.1, hB_Q b.2⟩ : O_Q) ∈ maximalIdeal O_Q) := by
  dsimp only
  let L := IsLocalRing.ResidueField D₀
  let fB : B →ₐ[C] L := (Ideal.Quotient.mkₐ C (maximalIdeal D₀)).comp (Subalgebra.inclusion hB_D₀)
  let A' : Subalgebra C L := fB.range
  set mQ := (maximalIdeal O_Q).comap (Subalgebra.inclusion hB_Q).toRingHom
  have hker_le : RingHom.ker fB.toRingHom ≤ mQ := fun b hb => by
    have hbm : (⟨b.1, hB_D₀ b.2⟩ : D₀) ∈ maximalIdeal D₀ := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hb)
    by_contra hnot
    have hbu : IsUnit (⟨b.1, hB_Q b.2⟩ : O_Q) := by
      by_contra hnu; exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    exact (IsLocalRing.mem_maximalIdeal _).mp hbm (hbu.map (Subalgebra.inclusion hQ_D₀).toRingHom)
  let ev_B : B →ₐ[C] C := ev_Q.comp (Subalgebra.inclusion hB_Q)
  have hker_evB : RingHom.ker ev_B.toRingHom = mQ := by
    ext b; exact hev_ker ⟨b.1, hB_Q b.2⟩
  let e_qB : (B ⧸ RingHom.ker fB.toRingHom) ≃ₐ[C] A' :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ _ fB.rangeRestrict (fun a ha => Subtype.ext (RingHom.mem_ker.mp ha)))
      ⟨fun x y hxy => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact Ideal.Quotient.eq.mpr (RingHom.mem_ker.mpr (by
          rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val hxy)),
       fun ⟨y, a, ha⟩ => ⟨Ideal.Quotient.mk _ a, Subtype.ext ha⟩⟩
  let ev_A' : A' →ₐ[C] C :=
    (Ideal.Quotient.liftₐ (RingHom.ker fB.toRingHom) ev_B
      (fun a ha => RingHom.mem_ker.mp (hker_evB.symm ▸ hker_le ha))).comp e_qB.symm.toAlgHom
  have hev_A'_eq : ∀ b : B, ev_A' ⟨fB b, ⟨b, rfl⟩⟩ = ev_Q ⟨b.1, hB_Q b.2⟩ := fun b => by
    have h1 : e_qB.symm ⟨fB b, ⟨b, rfl⟩⟩ = Ideal.Quotient.mk _ b :=
      e_qB.injective (by rw [e_qB.apply_symm_apply]; exact Subtype.ext rfl)
    dsimp only [ev_A']
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h1]; rfl
  let n : Ideal A' := RingHom.ker ev_A'.toRingHom
  have hn_max : n.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev_A'.toRingHom (fun c => ⟨algebraMap C A' c, ev_A'.commutes c⟩)
  have hiff : ∀ b : B, (⟨fB b, ⟨b, rfl⟩⟩ : A') ∈ n ↔ (⟨b.1, hB_Q b.2⟩ : O_Q) ∈ maximalIdeal O_Q := fun b => by
    change ev_A' ⟨fB b, ⟨b, rfl⟩⟩ = 0 ↔ _
    rw [hev_A'_eq b, hev_ker]
  refine ⟨n, hn_max, ?_, hiff⟩
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    have hx_loc : x.1 ∈ @locSubalgebra C K _ _ _ B mQ (Ideal.IsPrime.comap _) := hQ_loc ▸ x.2
    obtain ⟨a, s, hs, hxe⟩ := hx_loc
    have hs_not_n : (⟨fB s, ⟨s, rfl⟩⟩ : A') ∉ n := fun h => hs ((hiff s).mp h)
    refine ⟨⟨fB a, ⟨a, rfl⟩⟩, ⟨fB s, ⟨s, rfl⟩⟩, hs_not_n, ?_⟩
    have hs_res_ne0 : fB s ≠ 0 := fun h0 => hs (hker_le (RingHom.mem_ker.mpr h0))
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact mQ.zero_mem)
    change IsLocalRing.residue D₀ ⟨x.1, hQ_D₀ x.2⟩ = fB a / fB s
    rw [eq_div_iff hs_res_ne0]
    change IsLocalRing.residue D₀ ⟨x.1, hQ_D₀ x.2⟩ * IsLocalRing.residue D₀ ⟨s.1, hB_D₀ s.2⟩ =
      IsLocalRing.residue D₀ ⟨a.1, hB_D₀ a.2⟩
    rw [← map_mul]; congr 1; apply Subtype.ext
    change x.1 * s.1 = a.1; rw [hxe, div_mul_cancel₀ _ hs0]
  · rintro ⟨⟨_, a, rfl⟩, ⟨_, s, rfl⟩, hs_not_n, rfl⟩
    have hs_not_m : s ∉ mQ := fun h => hs_not_n ((hiff s).mpr h)
    have hmemQ : a.1 / s.1 ∈ O_Q := hQ_loc.symm ▸ ⟨a, s, hs_not_m, rfl⟩
    refine ⟨⟨a.1 / s.1, hmemQ⟩, ?_⟩
    have hs_res_ne0 : fB s ≠ 0 := fun h0 => hs_not_m (hker_le (RingHom.mem_ker.mpr h0))
    have hs0 : s.1 ≠ 0 := fun h0 => hs_not_m (by have : s = 0 := Subtype.ext h0; rw [this]; exact mQ.zero_mem)
    change IsLocalRing.residue D₀ ⟨a.1 / s.1, hQ_D₀ hmemQ⟩ = fB a / fB s
    rw [eq_div_iff hs_res_ne0]
    change IsLocalRing.residue D₀ ⟨a.1 / s.1, hQ_D₀ hmemQ⟩ * IsLocalRing.residue D₀ ⟨s.1, hB_D₀ s.2⟩ =
      IsLocalRing.residue D₀ ⟨a.1, hB_D₀ a.2⟩
    rw [← map_mul]; congr 1; apply Subtype.ext
    change (a.1 / s.1) * s.1 = a.1; exact div_mul_cancel₀ _ hs0

omit [IsAlgClosed C] in

/-- `deltaLocal` depends only on the underlying subalgebras `P.1` and `C₀.1`. -/
lemma deltaLocal_congr_subalg {S₁ S₂ : SmoothProjSurface C K}
    {C₁ : S₁.toProjModel.PrimeDiv} {C₂ : S₂.toProjModel.PrimeDiv}
    {P₁ : S₁.toProjModel.ClosedPt} {P₂ : S₂.toProjModel.ClosedPt}
    (hP₁ : P₁.onDiv C₁) (hP₂ : P₂.onDiv C₂)
    (hC : C₁.1 = C₂.1) (hP : P₁.1 = P₂.1) :
    deltaLocal S₁ C₁ P₁ hP₁ = deltaLocal S₂ C₂ P₂ hP₂ := by
  have hP₁C₂ : P₁.1 ≤ C₂.1 := hC ▸ hP₁
  have hrange : ((Ideal.Quotient.mkₐ C (maximalIdeal C₂.1)).comp (Subalgebra.inclusion hP₁C₂)).range =
      curveLocalRing S₂ C₂ P₂ hP₂ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨⟨x.1, hP ▸ x.2⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨⟨x.1, hP.symm ▸ x.2⟩, rfl⟩
  exact (deltaLocal_eq_finrank_of_range_eq S₁ C₁ P₁ hP₁ hC hP₁C₂ (curveLocalRing S₂ C₂ P₂ hP₂) hrange).trans
    (deltaLocal_eq_finrank_of_range_eq S₂ C₂ P₂ hP₂ rfl hP₂ (curveLocalRing S₂ C₂ P₂ hP₂) rfl).symm

/-- Chart affine coordinate ring `R_j ⊆ ResidueField C₀.1` of `C₀` on any affine chart `j`
with `S.affineChart j ≤ C₀.1`. -/
private noncomputable def curveChartRing (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (j : Fin (S.numCoords + 1)) (hj : S.affineChart j ≤ C₀.1) :
    Subalgebra C (IsLocalRing.ResidueField C₀.1) :=
  ((Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hj)).range

/-- On any chart `j` meeting `C₀`, `integralClosure (curveChartRing S C₀ j hj) L` is a finite
`curveChartRing`-module, hence admits a nonzero conductor `d ∈ curveChartRing`! -/
private lemma curveChartRing_exists_conductor (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (j : Fin (S.numCoords + 1)) (hj : S.affineChart j ≤ C₀.1) :
    let R_j := curveChartRing S C₀ j hj
    let L := IsLocalRing.ResidueField C₀.1
    Module.Finite R_j (integralClosure R_j L) ∧
      ∃ d : R_j, d ≠ 0 ∧ ∀ z : integralClosure R_j L, d.1 * z.1 ∈ R_j := by
  dsimp only
  let L := IsLocalRing.ResidueField C₀.1
  let R_j := curveChartRing S C₀ j hj
  obtain ⟨hp, _, hp_nmax, hC₀_loc⟩ := C₀.eq_locSubalgebra_of_le j hj
  set p := (maximalIdeal C₀.1).comap (Subalgebra.inclusion hj).toRingHom
  have : p.IsPrime := hp
  let f_alg : S.affineChart j →ₐ[C] L :=
    (Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hj)
  have hker : RingHom.ker f_alg.toRingHom = p := by ext a; exact Ideal.Quotient.eq_zero_iff_mem
  let e_quot : (S.affineChart j ⧸ p) ≃ₐ[C] R_j :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ p f_alg.rangeRestrict (fun a ha => Subtype.ext (RingHom.mem_ker.mp (hker.symm ▸ ha))))
      ⟨fun x y hxy => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hsub : f_alg (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val hxy
        exact Ideal.Quotient.eq.mpr (hker ▸ RingHom.mem_ker.mp hsub),
       fun ⟨y, a, ha⟩ => ⟨Ideal.Quotient.mk p a, Subtype.ext ha⟩⟩
  have : Algebra.FiniteType C (S.affineChart j) := S.affineChart_finiteType j
  have : Algebra.FiniteType C (S.affineChart j ⧸ p) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C p) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType C R_j := Algebra.FiniteType.of_surjective e_quot.toAlgHom e_quot.surjective
  have hR_not_field : ∃ m : Ideal R_j, m.IsPrime ∧ m ≠ ⊥ := by
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
    have hlt : p < m := lt_of_le_of_ne hpm (fun h => hp_nmax (h ▸ hm))
    have hker_q : RingHom.ker (Ideal.Quotient.mk p) ≤ m := by simpa [Ideal.mk_ker] using hpm
    let mq : Ideal (S.affineChart j ⧸ p) := m.map (Ideal.Quotient.mk p)
    have hmq_prime : mq.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker_q
    have hmq_ne0 : mq ≠ ⊥ := by
      intro hbot
      obtain ⟨x, hxm, hxp⟩ := IsConcreteLE.exists_of_lt hlt
      have h0 : Ideal.Quotient.mk p x = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ hxm)
      exact hxp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    refine ⟨mq.map e_quot.toRingHom, Ideal.map_isPrime_of_equiv e_quot.toRingEquiv, ?_⟩
    intro hbot; apply hmq_ne0
    rw [eq_bot_iff]; intro x hx
    have h0 : e_quot x = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem e_quot.toRingHom hx)
    exact Ideal.mem_bot.mpr (e_quot.injective (h0.trans (map_zero e_quot).symm))
  have hR_dim1 : ∀ q : Ideal R_j, q.IsPrime → q ≠ ⊥ → q.IsMaximal := fun q hq hq0 => by
    let q' := q.comap e_quot.toRingHom
    have hq'_prime : q'.IsPrime := Ideal.IsPrime.comap _
    have hq'_ne0 : q' ≠ ⊥ := by
      intro hbot; apply hq0
      rw [eq_bot_iff]; intro y hy
      have h0 : e_quot.symm y = 0 := Ideal.mem_bot.mp (hbot ▸ (by
        change e_quot (e_quot.symm y) ∈ q; rw [e_quot.apply_symm_apply]; exact hy))
      exact Ideal.mem_bot.mpr (by rw [← e_quot.apply_symm_apply y, h0, map_zero])
    have hq'_max : q'.IsMaximal := SmoothProjSurface.PrimeDiv.quotient_dim1 S C₀ j hj q' hq'_prime hq'_ne0
    have hEq : q = q'.map e_quot.toRingHom := by
      ext y; constructor
      · intro hy; rw [← e_quot.apply_symm_apply y]; exact Ideal.mem_map_of_mem _ (by
          change e_quot (e_quot.symm y) ∈ q; rw [e_quot.apply_symm_apply]; exact hy)
      · intro hy
        rw [Ideal.mem_map_iff_of_surjective e_quot.toRingHom e_quot.surjective] at hy
        obtain ⟨x, hx, rfl⟩ := hy; exact hx
    rw [hEq]
    exact Ideal.map_isMaximal_of_equiv e_quot.toRingEquiv
  have : IsFractionRing R_j L := by
    refine ⟨⟨fun s => isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)),
      fun z => ?_, fun h => ⟨1, by simp [Subtype.ext h]⟩⟩⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hx_loc : x.1 ∈ locSubalgebra (S.affineChart j) p := hC₀_loc ▸ x.2
    obtain ⟨a, s, hs, hxe⟩ := hx_loc
    have hs_ne : f_alg s ≠ 0 := fun h0 => hs (hker ▸ RingHom.mem_ker.mpr h0)
    refine ⟨(⟨f_alg a, ⟨a, rfl⟩⟩, ⟨⟨f_alg s, ⟨s, rfl⟩⟩, mem_nonZeroDivisors_of_ne_zero (fun h0 => hs_ne (congr_arg Subtype.val h0))⟩), ?_⟩
    change IsLocalRing.residue C₀.1 x * IsLocalRing.residue C₀.1 ⟨s.1, hj s.2⟩ =
      IsLocalRing.residue C₀.1 ⟨a.1, hj a.2⟩
    rw [← map_mul]; congr 1; apply Subtype.ext
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact p.zero_mem)
    change x.1 * s.1 = a.1; rw [hxe, div_mul_cancel₀ _ hs0]
  have : Module.Finite R_j (integralClosure R_j (FractionRing R_j)) :=
    SurfaceAtlas7000.finite_integralClosure_1D (C := C) (R := R_j) hR_not_field hR_dim1
  exact exists_conductor_of_finite_integralClosure R_j

/-- On any chart `j` with `S.affineChart j ≤ P.1`, `curveLocalRing S C₀ P hP` is the localization
of `curveChartRing S C₀ j (hj.trans hP)` at the maximal ideal `m_P ∩ curveChartRing`! -/
private lemma curveLocalRing_eq_locSubalgebra (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀)
    (j : Fin (S.numCoords + 1)) (hj : S.affineChart j ≤ P.1) :
    let R_j := curveChartRing S C₀ j (hj.trans hP)
    let f_alg : S.affineChart j →ₐ[C] IsLocalRing.ResidueField C₀.1 :=
      (Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion (hj.trans hP))
    ∃ (n : Ideal R_j) (hn : n.IsMaximal),
      curveLocalRing S C₀ P hP = @locSubalgebra C (IsLocalRing.ResidueField C₀.1) _ _ _ R_j n hn.isPrime ∧
      ∀ a : S.affineChart j,
        (⟨f_alg a, ⟨a, rfl⟩⟩ : R_j) ∈ n ↔ (⟨a.1, hj a.2⟩ : P.1) ∈ maximalIdeal P.1 := by
  dsimp only
  let L := IsLocalRing.ResidueField C₀.1
  let R_j := curveChartRing S C₀ j (hj.trans hP)
  let f_alg : S.affineChart j →ₐ[C] L :=
    (Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion (hj.trans hP))
  obtain ⟨hm, hP_loc⟩ := P.eq_locSubalgebra_of_le j hj
  set m := (maximalIdeal P.1).comap (Subalgebra.inclusion hj).toRingHom
  have : m.IsMaximal := hm
  -- `ev_R : R_j →ₐ[C] C` agrees with `P.ev` on `S.affineChart j` because `p_j ≤ m`!
  have hp_le_m : RingHom.ker f_alg.toRingHom ≤ m := by
    intro a ha
    have ha_mC : (⟨a.1, (hj.trans hP) a.2⟩ : C₀.1) ∈ maximalIdeal C₀.1 :=
      Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp ha)
    by_contra hna
    have hau : IsUnit (⟨a.1, hj a.2⟩ : P.1) := by
      by_contra hnu; exact hna ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    exact (IsLocalRing.mem_maximalIdeal _).mp ha_mC (hau.map (Subalgebra.inclusion hP).toRingHom)
  let ev_A : S.affineChart j →ₐ[C] C := P.ev.comp (Subalgebra.inclusion hj)
  have hker_evA : RingHom.ker ev_A.toRingHom = m := by
    ext a; exact ProjModel.ClosedPt.ev_eq_zero_iff P ⟨a.1, hj a.2⟩
  let e_quot : (S.affineChart j ⧸ RingHom.ker f_alg.toRingHom) ≃ₐ[C] R_j :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ _ f_alg.rangeRestrict (fun a ha => Subtype.ext (RingHom.mem_ker.mp ha)))
      ⟨fun x y hxy => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact Ideal.Quotient.eq.mpr (RingHom.mem_ker.mpr (by
          rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val hxy)),
       fun ⟨y, a, ha⟩ => ⟨Ideal.Quotient.mk _ a, Subtype.ext ha⟩⟩
  let ev_lift : (S.affineChart j ⧸ RingHom.ker f_alg.toRingHom) →ₐ[C] C :=
    Ideal.Quotient.liftₐ (RingHom.ker f_alg.toRingHom) ev_A
      (fun a ha => RingHom.mem_ker.mp (hker_evA.symm ▸ hp_le_m ha))
  let ev_R : R_j →ₐ[C] C := ev_lift.comp e_quot.symm.toAlgHom
  have hev_R_eq : ∀ a : S.affineChart j, ev_R ⟨f_alg a, ⟨a, rfl⟩⟩ = P.ev ⟨a.1, hj a.2⟩ := fun a => by
    have h1 : e_quot.symm ⟨f_alg a, ⟨a, rfl⟩⟩ = Ideal.Quotient.mk _ a :=
      e_quot.injective (by rw [e_quot.apply_symm_apply]; exact Subtype.ext rfl)
    change ev_lift (e_quot.symm ⟨f_alg a, ⟨a, rfl⟩⟩) = P.ev ⟨a.1, hj a.2⟩
    rw [h1]; rfl
  let n : Ideal R_j := RingHom.ker ev_R.toRingHom
  have hn_surj : Function.Surjective ev_R.toRingHom := fun c =>
    ⟨algebraMap C R_j c, ev_R.commutes c⟩
  have hn_max : n.IsMaximal := RingHom.ker_isMaximal_of_surjective ev_R.toRingHom hn_surj
  have hiff : ∀ a : S.affineChart j,
      (⟨f_alg a, ⟨a, rfl⟩⟩ : R_j) ∈ n ↔ (⟨a.1, hj a.2⟩ : P.1) ∈ maximalIdeal P.1 := fun a => by
    change ev_R ⟨f_alg a, ⟨a, rfl⟩⟩ = 0 ↔ _
    rw [hev_R_eq a, ProjModel.ClosedPt.ev_eq_zero_iff]
  refine ⟨n, hn_max, ?_, hiff⟩
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    have hx_loc : x.1 ∈ locSubalgebra (S.affineChart j) m := hP_loc ▸ x.2
    obtain ⟨a, s, hs, hxe⟩ := hx_loc
    have hs_not_n : (⟨f_alg s, ⟨s, rfl⟩⟩ : R_j) ∉ n := fun h => hs ((hiff s).mp h)
    refine ⟨⟨f_alg a, ⟨a, rfl⟩⟩, ⟨f_alg s, ⟨s, rfl⟩⟩, hs_not_n, ?_⟩
    have hs_res_ne0 : f_alg s ≠ 0 := fun h0 => hs (hp_le_m (RingHom.mem_ker.mpr h0))
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact m.zero_mem)
    change IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩ = f_alg a / f_alg s
    rw [eq_div_iff hs_res_ne0]
    change IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩ * IsLocalRing.residue C₀.1 ⟨s.1, (hj.trans hP) s.2⟩ =
      IsLocalRing.residue C₀.1 ⟨a.1, (hj.trans hP) a.2⟩
    rw [← map_mul]; congr 1; apply Subtype.ext
    change x.1 * s.1 = a.1; rw [hxe, div_mul_cancel₀ _ hs0]
  · rintro ⟨⟨_, a, rfl⟩, ⟨_, s, rfl⟩, hs_not_n, rfl⟩
    have hs_not_m : s ∉ m := fun h => hs_not_n ((hiff s).mpr h)
    have hmemP : a.1 / s.1 ∈ P.1 := hP_loc.symm ▸ ⟨a, s, hs_not_m, rfl⟩
    refine ⟨⟨a.1 / s.1, hmemP⟩, ?_⟩
    have hs_res_ne0 : f_alg s ≠ 0 := fun h0 => hs_not_m (hp_le_m (RingHom.mem_ker.mpr h0))
    have hs0 : s.1 ≠ 0 := fun h0 => hs_not_m (by have : s = 0 := Subtype.ext h0; rw [this]; exact m.zero_mem)
    change IsLocalRing.residue C₀.1 ⟨a.1 / s.1, hP hmemP⟩ = f_alg a / f_alg s
    rw [eq_div_iff hs_res_ne0]
    change IsLocalRing.residue C₀.1 ⟨a.1 / s.1, hP hmemP⟩ * IsLocalRing.residue C₀.1 ⟨s.1, (hj.trans hP) s.2⟩ =
      IsLocalRing.residue C₀.1 ⟨a.1, (hj.trans hP) a.2⟩
    rw [← map_mul]; congr 1; apply Subtype.ext
    change (a.1 / s.1) * s.1 = a.1; exact div_mul_cancel₀ _ hs0

/-- Helper for `finiteDimensional_curveNorm_quot`: if `d_P` conducts `g` into `curveLocalRing`,
then every `r ∈ Ideal.span {localEq S P C₀, d_P}` conducts `g` into `curveLocalRing`. -/
private lemma residue_mul_mem_of_mem_span_localEq (S : SmoothProjSurface C K)
    (C₀ : S.toProjModel.PrimeDiv) (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀)
    (d_P : P.1) (g : IsLocalRing.ResidueField C₀.1)
    (hdg : IsLocalRing.residue C₀.1 ⟨d_P.1, hP d_P.2⟩ * g ∈ curveLocalRing S C₀ P hP)
    (r : P.1) (hr : r ∈ Ideal.span ({localEq S P C₀, d_P} : Set P.1)) :
    IsLocalRing.residue C₀.1 ⟨r.1, hP r.2⟩ * g ∈ curveLocalRing S C₀ P hP := by
  rw [Ideal.mem_span_pair] at hr
  obtain ⟨c₁, c₂, hcr⟩ := hr
  have hu_mem : localEq S P C₀ ∈ (maximalIdeal C₀.1).comap (Subalgebra.inclusion hP).toRingHom :=
    (localEq_span_of_onDiv S P C₀ hP).symm ▸ Ideal.subset_span rfl
  have hu0 : IsLocalRing.residue C₀.1 ⟨(localEq S P C₀).1, hP (localEq S P C₀).2⟩ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hu_mem
  have hr_eq : (⟨r.1, hP r.2⟩ : C₀.1) =
      ⟨c₁.1, hP c₁.2⟩ * ⟨(localEq S P C₀).1, hP (localEq S P C₀).2⟩ +
      ⟨c₂.1, hP c₂.2⟩ * ⟨d_P.1, hP d_P.2⟩ :=
    Subtype.ext (congr_arg (fun w : P.1 => w.1) hcr.symm)
  have hr_res : IsLocalRing.residue C₀.1 ⟨r.1, hP r.2⟩ =
      IsLocalRing.residue C₀.1 ⟨c₂.1, hP c₂.2⟩ * IsLocalRing.residue C₀.1 ⟨d_P.1, hP d_P.2⟩ := by
    rw [hr_eq, (IsLocalRing.residue C₀.1).map_add, (IsLocalRing.residue C₀.1).map_mul,
      (IsLocalRing.residue C₀.1).map_mul, hu0, mul_zero, zero_add]
  rw [hr_res, mul_assoc]
  exact (curveLocalRing S C₀ P hP).mul_mem ⟨c₂, rfl⟩ hdg

/-- Standalone `C`-linear multiplication map `P.1 →ₗ[C] subalgQuot A_P Ã_P` by a generator `g : Ã_P`. -/
private noncomputable def curveNormMulMap (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀)
    {A_P Ã_P : Subalgebra C (IsLocalRing.ResidueField C₀.1)}
    (hle : A_P ≤ Ã_P) (hA : A_P = curveLocalRing S C₀ P hP) (g : Ã_P) :
    P.1 →ₗ[C] subalgQuot A_P Ã_P hle :=
  let f : P.1 →ₗ[C] Ã_P :=
    { toFun := fun r => ⟨IsLocalRing.residue C₀.1 ⟨r.1, hP r.2⟩ * g.1,
        Ã_P.mul_mem (hle (hA.symm ▸ ⟨r, rfl⟩)) g.2⟩
      map_add' := fun r₁ r₂ => Subtype.ext (by
        change IsLocalRing.residue C₀.1 (⟨r₁.1, hP r₁.2⟩ + ⟨r₂.1, hP r₂.2⟩) * g.1 =
          IsLocalRing.residue C₀.1 ⟨r₁.1, hP r₁.2⟩ * g.1 + IsLocalRing.residue C₀.1 ⟨r₂.1, hP r₂.2⟩ * g.1
        rw [(IsLocalRing.residue C₀.1).map_add, add_mul])
      map_smul' := fun c r => Subtype.ext (by
        have hcr : (⟨(c • r).1, hP (c • r).2⟩ : C₀.1) = algebraMap C C₀.1 c * ⟨r.1, hP r.2⟩ :=
          Subtype.ext (by simp [Algebra.smul_def])
        change IsLocalRing.residue C₀.1 ⟨(c • r).1, hP (c • r).2⟩ * g.1 =
          c • (IsLocalRing.residue C₀.1 ⟨r.1, hP r.2⟩ * g.1)
        rw [hcr, (IsLocalRing.residue C₀.1).map_mul]
        change algebraMap C (IsLocalRing.ResidueField C₀.1) c * IsLocalRing.residue C₀.1 ⟨r.1, hP r.2⟩ * g.1 =
          c • (IsLocalRing.residue C₀.1 ⟨r.1, hP r.2⟩ * g.1)
        rw [← Algebra.smul_def, smul_mul_assoc]) }
  (Submodule.mkQ _).comp f

/-- If `d_P ∈ P.1` has nonzero image in `ResidueField C₀.1`, then `P.1 ⧸ (localEq S P C₀, d_P)`
is finite-dimensional over `C`. -/
private lemma finiteDimensional_quot_localEq_pair (S : SmoothProjSurface C K)
    (C₀ : S.toProjModel.PrimeDiv) (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀)
    (d_P : P.1) (hd_ne0 : IsLocalRing.residue C₀.1 ⟨d_P.1, hP d_P.2⟩ ≠ 0) :
    FiniteDimensional C (P.1 ⧸ Ideal.span ({localEq S P C₀, d_P} : Set P.1)) := by
  have hcop : ∀ (q : Ideal P.1) [q.IsPrime], q.height = 1 → ¬ (localEq S P C₀ ∈ q ∧ d_P ∈ q) := by
    intro q hq hht ⟨hu_q, hd_q⟩
    let p_C₀ := (maximalIdeal C₀.1).comap (Subalgebra.inclusion hP).toRingHom
    have hp_C₀_eq : p_C₀ = Ideal.span ({localEq S P C₀} : Set P.1) := localEq_span_of_onDiv S P C₀ hP
    have hp_C₀_prime : p_C₀.IsPrime := (primeDiv_comap_height_one S P C₀ hP).1
    have hp_C₀_ne : p_C₀ ≠ ⊥ := (primeDiv_comap_height_one S P C₀ hP).2.1
    have hle_q : p_C₀ ≤ q := hp_C₀_eq ▸ (Ideal.span_singleton_le_iff_mem q).mpr hu_q
    have hq_ne_max : q ≠ maximalIdeal P.1 := ((IsSmoothLocal2D.height_eq_one_iff (R := P.1) q).mp hht).2
    have hq_lt_max : q < maximalIdeal P.1 := lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hq.ne_top) hq_ne_max
    have hq_C₀ : q = Ideal.span ({localEq S P C₀} : Set P.1) :=
      (IsSmoothLocal2D.eq_of_prime_lt_prime (R := P.1) hp_C₀_ne hq_lt_max hle_q).symm.trans hp_C₀_eq
    have hd_span : d_P ∈ Ideal.span ({localEq S P C₀} : Set P.1) := hq_C₀ ▸ hd_q
    rw [← localEq_span_of_onDiv S P C₀ hP] at hd_span
    exact hd_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr hd_span)
  have hlen_ne_top : Module.length P.1 (P.1 ⧸ Ideal.span ({localEq S P C₀, d_P} : Set P.1)) ≠ ⊤ :=
    LocalSurface2D7000.length_quotient_span_pair_ne_top (localEq_ne_zero S P C₀) hcop
  have hsurj_P : Function.Surjective (algebraMap C (IsLocalRing.ResidueField P.1)) := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨P.ev x, ?_⟩
    apply Ideal.Quotient.eq.mpr
    have hsub := ProjModel.ClosedPt.sub_ev_mem_maximalIdeal P x
    have hneg : algebraMap C P.1 (P.ev x) - x = - (x - algebraMap C P.1 (P.ev x)) := by ring
    rw [hneg]; exact neg_mem hsub
  exact finiteDimensional_of_length_ne_top hsurj_P hlen_ne_top

/-- Opaque finite-dimensionality surjection: if `Ã_P` is spanned over `A_P = curveLocalRing` by
finitely many `g : ι → Ã_P` conducted into `A_P` by `d_P ∈ P.1` (nonzero mod `C₀`), then
`subalgQuot A_P Ã_P hle` is finite-dimensional over `C`. -/
private lemma finiteDimensional_subalgQuot_of_span_and_conductor
    (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀)
    {A_P Ã_P : Subalgebra C (IsLocalRing.ResidueField C₀.1)}
    (hle : A_P ≤ Ã_P) (hA : A_P = curveLocalRing S C₀ P hP)
    {ι : Type*} [Fintype ι] (g : ι → Ã_P)
    (hspan : ∀ z : Ã_P, ∃ c : ι → A_P, z.1 = ∑ i, (c i).1 * (g i).1)
    (d_P : P.1) (hd_ne0 : IsLocalRing.residue C₀.1 ⟨d_P.1, hP d_P.2⟩ ≠ 0)
    (hcond : ∀ i, IsLocalRing.residue C₀.1 ⟨d_P.1, hP d_P.2⟩ * (g i).1 ∈ A_P) :
    FiniteDimensional C (subalgQuot A_P Ã_P hle) := by
  have : FiniteDimensional C (P.1 ⧸ Ideal.span ({localEq S P C₀, d_P} : Set P.1)) :=
    finiteDimensional_quot_localEq_pair S C₀ P hP d_P hd_ne0
  let J_P : Ideal P.1 := Ideal.span ({localEq S P C₀, d_P} : Set P.1)
  let Q_P := P.1 ⧸ J_P
  let S_AP : Submodule C Ã_P := LinearMap.range (Subalgebra.inclusion hle).toLinearMap
  have hJ_kill : ∀ (i : ι) (r : P.1), r ∈ J_P →
      IsLocalRing.residue C₀.1 ⟨r.1, hP r.2⟩ * (g i).1 ∈ A_P := fun i r hr =>
    hA.symm ▸ residue_mul_mem_of_mem_span_localEq S C₀ P hP d_P (g i).1 (hA ▸ hcond i) r hr
  let mul_g : ι → P.1 →ₗ[C] subalgQuot A_P Ã_P hle := fun i => curveNormMulMap S C₀ P hP hle hA (g i)
  let comp_g : ι → Q_P →ₗ[C] subalgQuot A_P Ã_P hle := fun i =>
    Submodule.liftQ (J_P.restrictScalars C) (mul_g i) (fun r hr =>
      LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero S_AP).mpr ⟨⟨_, hJ_kill i r hr⟩, Subtype.ext rfl⟩))
  let Φ : (ι → Q_P) →ₗ[C] subalgQuot A_P Ã_P hle :=
    { toFun := fun v => ∑ i, comp_g i (v i)
      map_add' := fun v₁ v₂ => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  have hΦ_surj : Function.Surjective Φ := by
    intro q
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective S_AP q
    obtain ⟨c, hc⟩ := hspan z
    have hlift : ∀ i : ι, ∃ r : P.1, IsLocalRing.residue C₀.1 ⟨r.1, hP r.2⟩ = (c i).1 :=
      fun i => hA ▸ (c i).2
    choose lift_r hlift_r using hlift
    refine ⟨fun i => Ideal.Quotient.mk J_P (lift_r i), ?_⟩
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ i : ι, comp_g i (Ideal.Quotient.mk J_P (lift_r i)) =
        S_AP.mkQ (⟨(c i).1 * (g i).1, Ã_P.mul_mem (hle (c i).2) (g i).2⟩ : Ã_P) :=
      fun i => by
        change S_AP.mkQ _ = S_AP.mkQ _
        congr 1; apply Subtype.ext
        change IsLocalRing.residue C₀.1 ⟨(lift_r i).1, hP (lift_r i).2⟩ * (g i).1 = (c i).1 * (g i).1
        rw [hlift_r i]
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← map_sum S_AP.mkQ]
    congr 1; apply Subtype.ext
    rw [show (∑ i : ι, (⟨(c i).1 * (g i).1, _⟩ : Ã_P)).1 = ∑ i : ι, (c i).1 * (g i).1 from
      map_sum Ã_P.val _ _, hc]
  exact Module.Finite.of_surjective Φ hΦ_surj

/-- `subalgQuot (curveLocalRing S C₀ P hP) (curveNormRing S C₀ P hP)` is ALWAYS finite-dimensional
over `C`! -/
lemma finiteDimensional_curveNorm_quot (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀) :
    FiniteDimensional C (subalgQuot (curveLocalRing S C₀ P hP) (curveNormRing S C₀ P hP)
      (curveLocalRing_le_curveNormRing S C₀ P hP)) := by
  classical
  let L := IsLocalRing.ResidueField C₀.1
  let A_P := curveLocalRing S C₀ P hP
  let Ã_P := curveNormRing S C₀ P hP
  obtain ⟨j, m_raw, hm_raw, hP_raw⟩ := P.2
  have hj : S.affineChart j ≤ P.1 :=
    hP_raw.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) m_raw hm_raw.isPrime
  let R_j := curveChartRing S C₀ j (hj.trans hP)
  obtain ⟨hfin_Rj, d_R, hd_ne0, hd_cond⟩ := curveChartRing_exists_conductor S C₀ j (hj.trans hP)
  obtain ⟨n, hn_max, hAP_eq, _⟩ := curveLocalRing_eq_locSubalgebra S C₀ P hP j hj
  have hRj_le_AP : R_j ≤ A_P := by
    rw [show A_P = @locSubalgebra C L _ _ _ R_j n hn_max.isPrime from hAP_eq]
    exact @le_locSubalgebra C L _ _ _ R_j n hn_max.isPrime
  -- `Ã_P` is finitely generated over `A_P` (by the finite generators `G` of `integralClosure R_j L` over `R_j`):
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R_j) (M := integralClosure R_j L)
  have hG_le : ∀ g : integralClosure R_j L, g.1 ∈ Ã_P := fun g => by
    obtain ⟨p, hp_mon, hp_eval⟩ := g.2
    let ι : R_j →+* A_P := (Subalgebra.inclusion hRj_le_AP).toRingHom
    exact ⟨p.map ι, hp_mon.map ι, by rw [Polynomial.eval₂_map]; exact hp_eval⟩
  -- For every `z ∈ Ã_P`, `d_R.1 * z.1 ∈ A_P` AND `z` lies in the `A_P`-span of `G`!
  have hÃ_span : ∀ z : Ã_P, ∃ c : G → A_P, z.1 = ∑ g ∈ G.attach, (c g).1 * g.1.1 := fun z => by
    have hz_loc : IsIntegral (@locSubalgebra C L _ _ _ R_j n hn_max.isPrime) z.1 := hAP_eq ▸ z.2
    obtain ⟨s, hs_not, hsz⟩ := @exists_notMem_mul_mem_integralClosure C L _ _ _ R_j n hn_max.isPrime z.1 hz_loc
    have hmem : (⟨s.1 * z.1, hsz⟩ : integralClosure R_j L) ∈ Submodule.span R_j (G : Set (integralClosure R_j L)) :=
      hG.symm ▸ Submodule.mem_top
    have hsz_span : ∃ f : G → R_j, (⟨s.1 * z.1, hsz⟩ : integralClosure R_j L).1 =
        ∑ g ∈ G.attach, (f g).1 * g.1.1 := by
      refine Submodule.span_induction (p := fun w _ => ∃ f : G → R_j, w.1 = ∑ g ∈ G.attach, (f g).1 * g.1.1)
        ?_ ?_ ?_ ?_ hmem
      · intro g hg
        refine ⟨fun g' => if g'.1 = g then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single ⟨g, hg⟩]
        · simp
        · intro g' _ hne; have hne1 : g'.1 ≠ g := fun h => hne (Subtype.ext h); simp [hne1]
        · intro h; exact absurd (Finset.mem_attach G ⟨g, hg⟩) h
      · exact ⟨fun _ => 0, by simp⟩
      · rintro x y _ _ ⟨fx, hfx⟩ ⟨fy, hfy⟩
        refine ⟨fun g => fx g + fy g, ?_⟩
        change x.1 + y.1 = _
        rw [hfx, hfy, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => by change _ = ((fx g).1 + (fy g).1) * g.1.1; ring
      · rintro r x _ ⟨fx, hfx⟩
        refine ⟨fun g => r * fx g, ?_⟩
        change r.1 * x.1 = _
        rw [hfx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by change _ = (r.1 * (fx g).1) * g.1.1; ring
    obtain ⟨f, hval⟩ := hsz_span
    have hs_inv_AP : s.1⁻¹ ∈ A_P := by
      rw [show A_P = @locSubalgebra C L _ _ _ R_j n hn_max.isPrime from hAP_eq]
      exact ⟨1, s, hs_not, by simp [one_div]⟩
    have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by have : s = 0 := Subtype.ext h0; rw [this]; exact n.zero_mem)
    refine ⟨fun g => ⟨(f g).1 * s.1⁻¹, A_P.mul_mem (hRj_le_AP (f g).2) hs_inv_AP⟩, ?_⟩
    dsimp only at hval
    calc z.1 = (s.1 * z.1) * s.1⁻¹ := by field_simp [hs0]
      _ = (∑ g ∈ G.attach, (f g).1 * g.1.1) * s.1⁻¹ := by rw [hval]
      _ = ∑ g ∈ G.attach, (f g).1 * s.1⁻¹ * g.1.1 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => by ring
  have hd_cond_AP : ∀ z : Ã_P, d_R.1 * z.1 ∈ A_P := fun z => by
    obtain ⟨c, hc⟩ := hÃ_span z
    rw [hc, Finset.mul_sum]
    refine A_P.sum_mem fun g _ => ?_
    rw [show d_R.1 * ((c g).1 * g.1.1) = (c g).1 * (d_R.1 * g.1.1) by ring]
    exact A_P.mul_mem (c g).2 (hRj_le_AP (hd_cond g.1))
  -- Lift `d_R` to `d_P ∈ P.1` and apply `finiteDimensional_subalgQuot_of_span_and_conductor`!
  obtain ⟨d_chart, hd_chart⟩ := d_R.2
  let d_P : P.1 := ⟨d_chart.1, hj d_chart.2⟩
  have hdP_res : IsLocalRing.residue C₀.1 ⟨d_P.1, hP d_P.2⟩ = d_R.1 := hd_chart
  exact finiteDimensional_subalgQuot_of_span_and_conductor S C₀ P hP
    (curveLocalRing_le_curveNormRing S C₀ P hP) rfl
    (fun g : G => (⟨g.1.1, hG_le g.1⟩ : Ã_P))
    (fun z => by
      obtain ⟨c, hc⟩ := hÃ_span z
      exact ⟨c, hc.trans (by rw [Finset.sum_coe_sort_eq_attach])⟩)
    d_P (by rw [hdP_res]; exact fun h0 => hd_ne0 (Subtype.ext h0))
    (fun g => by rw [hdP_res]; exact hRj_le_AP (hd_cond g.1))

/-- Smooth points have `deltaLocal = 0`. -/
lemma deltaLocal_eq_zero_of_multAt_one (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀)
    (hm1 : multAt P.1 (localEq S P C₀) = 1) :
    deltaLocal S C₀ P hP = 0 := by
  let L := IsLocalRing.ResidueField C₀.1
  let A_P := curveLocalRing S C₀ P hP
  let Ã_P := curveNormRing S C₀ P hP
  obtain ⟨v_p, hmax⟩ := exists_regular_params_of_multAt_one hm1
  -- `P.1 ⧸ (u) ≃ₐ[C] A_P`, and `P.1 ⧸ (u)` is a DVR (`IsDiscreteValuationRing`), hence integrally closed in `L`!
  let I_P : Ideal P.1 := Ideal.span ({localEq S P C₀} : Set P.1)
  let f_alg : P.1 →ₐ[C] L := (Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hP)
  have hker : RingHom.ker f_alg.toRingHom = I_P := by
    ext x
    change Ideal.Quotient.mk (maximalIdeal C₀.1) ⟨x.1, hP x.2⟩ = 0 ↔ x ∈ Ideal.span ({localEq S P C₀} : Set P.1)
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change x ∈ (maximalIdeal C₀.1).comap (Subalgebra.inclusion hP).toRingHom ↔ _
    rw [localEq_span_of_onDiv S P C₀ hP]
  have hdom_Q : IsDomain (P.1 ⧸ I_P) := by
    have : I_P.IsPrime := by
      change (Ideal.span ({localEq S P C₀} : Set P.1)).IsPrime
      rw [← localEq_span_of_onDiv S P C₀ hP]
      exact (primeDiv_comap_height_one S P C₀ hP).1
    exact Ideal.Quotient.isDomain I_P
  let eA : (P.1 ⧸ I_P) ≃ₐ[C] A_P :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ I_P f_alg.rangeRestrict (fun a ha => Subtype.ext (RingHom.mem_ker.mp (hker.symm ▸ ha))))
      ⟨fun x y hxy => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact Ideal.Quotient.eq.mpr (hker ▸ RingHom.mem_ker.mpr (by
          rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val hxy)),
       fun ⟨y, a, ha⟩ => ⟨Ideal.Quotient.mk I_P a, Subtype.ext ha⟩⟩
  have hdvr_Q : IsDiscreteValuationRing (P.1 ⧸ I_P) :=
    (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax).2.2.2.2
  have : IsDiscreteValuationRing A_P := IsSmoothLocal2D.dvr_of_ringEquiv eA.toRingEquiv
  have : IsFractionRing A_P L := by
    refine ⟨⟨fun s => isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)),
      fun z => ?_, fun h => ⟨1, by simp [Subtype.ext h]⟩⟩⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨j, m, hm, hP_loc⟩ := P.2
    have hj : S.affineChart j ≤ P.1 := hP_loc.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) m hm.isPrime
    obtain ⟨_, _, _, hC₀_loc⟩ := C₀.eq_locSubalgebra_of_le j (hj.trans hP)
    set p_j := (maximalIdeal C₀.1).comap (Subalgebra.inclusion (hj.trans hP)).toRingHom
    have hx_loc : x.1 ∈ locSubalgebra (S.affineChart j) p_j := hC₀_loc ▸ x.2
    obtain ⟨a, s, hs, hxe⟩ := hx_loc
    have hs_ne0 : IsLocalRing.residue C₀.1 ⟨s.1, (hj.trans hP) s.2⟩ ≠ 0 :=
      fun h0 => hs (show (⟨s.1, (hj.trans hP) s.2⟩ : C₀.1) ∈ maximalIdeal C₀.1 from Ideal.Quotient.eq_zero_iff_mem.mp h0)
    refine ⟨(⟨IsLocalRing.residue C₀.1 ⟨a.1, (hj.trans hP) a.2⟩, ⟨⟨a.1, hj a.2⟩, rfl⟩⟩,
      ⟨⟨IsLocalRing.residue C₀.1 ⟨s.1, (hj.trans hP) s.2⟩, ⟨⟨s.1, hj s.2⟩, rfl⟩⟩,
        mem_nonZeroDivisors_of_ne_zero (fun h0 => hs_ne0 (congr_arg Subtype.val h0))⟩), ?_⟩
    change IsLocalRing.residue C₀.1 x * IsLocalRing.residue C₀.1 ⟨s.1, (hj.trans hP) s.2⟩ =
      IsLocalRing.residue C₀.1 ⟨a.1, (hj.trans hP) a.2⟩
    rw [← map_mul]; congr 1; apply Subtype.ext
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact p_j.zero_mem)
    change x.1 * s.1 = a.1; rw [hxe, div_mul_cancel₀ _ hs0]
  have hÃ_eq : Ã_P = A_P := by
    apply le_antisymm _ (curveLocalRing_le_curveNormRing S C₀ P hP)
    intro z hz
    obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A_P) (K := L)).mp hz
    have ha1 : a.1 = z := ha
    exact ha1 ▸ a.2
  have : Subsingleton (subalgQuot A_P Ã_P (curveLocalRing_le_curveNormRing S C₀ P hP)) := by
    rw [Submodule.Quotient.subsingleton_iff]
    rw [eq_top_iff]; intro x _
    exact ⟨⟨x.1, hÃ_eq ▸ x.2⟩, Subtype.ext rfl⟩
  exact Module.finrank_zero_of_subsingleton

/-- **Finiteness of the Singular Locus**: Only finitely many closed points `P` on `C₀` have
`deltaLocal S C₀ P hP ≠ 0`! -/
theorem finite_singular_pts (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv) :
    Set.Finite { P : S.toProjModel.ClosedPt | ∃ hP : P.onDiv C₀, deltaLocal S C₀ P hP ≠ 0 } := by
  classical
  -- For each chart `j` with `S.affineChart j ≤ C₀.1`, pick a lift `f_j ∈ S.affineChart j` of the
  -- nonzero conductor `d_j` of `R_j`; any `P` in chart `j` with `deltaLocal > 0` must lie on `div(f_j) ∩ C₀`!
  let charts : Finset (Fin (S.numCoords + 1)) := Finset.univ.filter fun j => S.affineChart j ≤ C₀.1
  have hchart_fin : ∀ j : Fin (S.numCoords + 1), S.affineChart j ≤ C₀.1 →
      Set.Finite { P : S.toProjModel.ClosedPt |
        S.affineChart j ≤ P.1 ∧ ∃ hP : P.onDiv C₀, deltaLocal S C₀ P hP ≠ 0 } := fun j hj => by
    obtain ⟨_, d_R, hd_ne0, hd_cond⟩ := curveChartRing_exists_conductor S C₀ j hj
    obtain ⟨f_j, hfj⟩ := d_R.2
    have hfj_ne0 : f_j.1 ≠ 0 := fun h0 => hd_ne0 (Subtype.ext (by
      have h1 : f_j = 0 := Subtype.ext h0
      rw [← hfj, h1, map_zero]; rfl))
    have hfj_ord_C₀ : S.ordVal C₀ f_j.1 = 0 := by
      refine (dvrOrd_eq_zero_iff_unit C₀.1 hfj_ne0).mpr ⟨hj f_j.2, ?_⟩
      by_contra hnu
      exact hd_ne0 (Subtype.ext (hfj.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
        ((IsLocalRing.mem_maximalIdeal _).mpr hnu))))
    let S_bad : Set S.toProjModel.ClosedPt :=
      ⋃ D ∈ (S.principalDiv f_j.1).support, { P : S.toProjModel.ClosedPt | P.onDiv D ∧ P.onDiv C₀ }
    have hS_bad_fin : S_bad.Finite :=
      (S.principalDiv f_j.1).support.finite_toSet.biUnion fun D hD => by
        have hDC₀ : D ≠ C₀ := fun hEq => by
          have h0 : S.principalDiv f_j.1 D ≠ 0 := Finsupp.mem_support_iff.mp hD
          rw [S.principalDiv_apply hfj_ne0, hEq, hfj_ord_C₀] at h0; exact h0 rfl
        exact finite_common_closedPt S hDC₀
    refine hS_bad_fin.subset ?_
    rintro P ⟨hjP, hP, hdelta_ne0⟩
    -- Show `f_j ∈ maximalIdeal P.1` (otherwise `d_R` is a unit in `A_P`, forcing `Ã_P = A_P` and `deltaLocal = 0`!):
    have hfj_mP : (⟨f_j.1, hjP f_j.2⟩ : P.1) ∈ maximalIdeal P.1 := by
      by_contra hnot
      obtain ⟨n, hn_max, hAP_eq, hiff⟩ := curveLocalRing_eq_locSubalgebra S C₀ P hP j hjP
      have hd_not_n : d_R ∉ n := by
        intro hdn
        have h1 : d_R = ⟨(Ideal.Quotient.mkₐ C (maximalIdeal C₀.1) ⟨f_j.1, hj f_j.2⟩), ⟨f_j, rfl⟩⟩ :=
          Subtype.ext hfj.symm
        rw [h1] at hdn
        exact hnot ((hiff f_j).mp hdn)
      have hÃ_eq : curveNormRing S C₀ P hP = curveLocalRing S C₀ P hP := by
        apply le_antisymm _ (curveLocalRing_le_curveNormRing S C₀ P hP)
        intro z hz
        have hz_loc : IsIntegral (@locSubalgebra C (IsLocalRing.ResidueField C₀.1) _ _ _
            (curveChartRing S C₀ j hj) n hn_max.isPrime) z := hAP_eq ▸ hz
        obtain ⟨s, hs_not, hsz⟩ := @exists_notMem_mul_mem_integralClosure C
          (IsLocalRing.ResidueField C₀.1) _ _ _ (curveChartRing S C₀ j hj) n hn_max.isPrime z hz_loc
        have hdsz : d_R.1 * (s.1 * z) ∈ curveChartRing S C₀ j hj := hd_cond ⟨s.1 * z, hsz⟩
        have hds_not_n : d_R * s ∉ n := fun h =>
          (hn_max.isPrime.mem_or_mem h).elim hd_not_n hs_not
        have hd0 : d_R.1 ≠ 0 := fun h0 => hd_ne0 (Subtype.ext h0)
        have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by have : s = 0 := Subtype.ext h0; rw [this]; exact n.zero_mem)
        exact hAP_eq.symm ▸ ⟨⟨d_R.1 * (s.1 * z), hdsz⟩, d_R * s, hds_not_n, by
          change z = (d_R.1 * (s.1 * z)) / (d_R.1 * s.1); field_simp [hd0, hs0]⟩
      have : Subsingleton (subalgQuot (curveLocalRing S C₀ P hP) (curveNormRing S C₀ P hP)
          (curveLocalRing_le_curveNormRing S C₀ P hP)) := by
        rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
        intro x _; exact ⟨⟨x.1, hÃ_eq ▸ x.2⟩, Subtype.ext rfl⟩
      exact hdelta_ne0 Module.finrank_zero_of_subsingleton
    -- Since `f_j ∈ maximalIdeal P.1` and `f_j ≠ 0`, `f_j` vanishes along some prime divisor `D` through `P`!
    have hnu : ¬ IsUnit (⟨f_j.1, hjP f_j.2⟩ : P.1) := (IsLocalRing.mem_maximalIdeal _).mp hfj_mP
    have hne0_P : (⟨f_j.1, hjP f_j.2⟩ : P.1) ≠ 0 := fun h0 => hfj_ne0 (congr_arg Subtype.val h0)
    obtain ⟨D, hPD, hordD⟩ : ∃ D : S.toProjModel.PrimeDiv, P.onDiv D ∧ 0 < S.ordVal D f_j.1 := by
      -- Since `P.1` is a 2D UFD and `f_j` is a nonzero nonunit, `f_j` has an irreducible factor `g`,
      -- whose principal ideal `(g)` is height-1 prime, giving a prime divisor `D` through `P`!
      have : UniqueFactorizationMonoid P.1 := IsSmoothLocal2D.ufd_of_smoothLocal2D
      obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne0_P
      have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
      let q : Ideal P.1 := Ideal.span ({g} : Set P.1)
      have hq_prime : q.IsPrime := (Ideal.span_singleton_prime hg_prime.ne_zero).mpr hg_prime
      have hq_ne0 : q ≠ ⊥ := fun hbot => hg_prime.ne_zero (Ideal.span_singleton_eq_bot.mp hbot)
      have hq_ne_max : q ≠ maximalIdeal P.1 := by
        intro hEq
        obtain ⟨u, v, _, hmax_uv, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
        have hu_mem : u ∈ Ideal.span ({g} : Set P.1) :=
          show u ∈ q from hEq.symm ▸ (hmax_uv.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
        have hv_mem : v ∈ Ideal.span ({g} : Set P.1) :=
          show v ∈ q from hEq.symm ▸ (hmax_uv.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hu_mem
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hv_mem
        have hg_m : g ∈ maximalIdeal P.1 := hEq ▸ Ideal.subset_span rfl
        have hdeg1 : g ∈ Ideal.span ({u, v} : Set P.1) := hmax_uv ▸ hg_m
        rw [Ideal.mem_span_pair] at hdeg1
        obtain ⟨c₁, c₂, hc⟩ := hdeg1
        have hcombo : (c₁ * a + c₂ * b - 1) * g = 0 := by
          have : c₁ * (g * a) + c₂ * (g * b) = g := by rw [← ha, ← hb]; exact hc
          linear_combination this
        have hunit_ab : c₁ * a + c₂ * b = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hcombo).resolve_right hg_prime.ne_zero)
        have ha_or_hb : IsUnit a ∨ IsUnit b := by
          by_contra hneither; push Not at hneither
          have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
            rw [← hunit_ab]
            exact (maximalIdeal P.1).add_mem ((maximalIdeal P.1).mul_mem_left c₁ ((IsLocalRing.mem_maximalIdeal _).mpr hneither.1))
              ((maximalIdeal P.1).mul_mem_left c₂ ((IsLocalRing.mem_maximalIdeal _).mpr hneither.2))
          exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
        have h1_not_m : (1 : P.1) ∉ maximalIdeal P.1 := fun h1 =>
          (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        rcases ha_or_hb with ⟨ua, hua⟩ | ⟨ub, hub⟩
        · have hv_u : (b * (ua⁻¹ : P.1ˣ).1) * u + (-1) * v = 0 := by
            have hgu : g = u * (ua⁻¹ : P.1ˣ).1 := by rw [ha, ← hua, mul_assoc, Units.mul_inv, mul_one]
            rw [hb, hgu]; ring
          exact linear_combo_notMem_sq hmax_uv (Or.inr fun h => h1_not_m (by simpa using neg_mem h))
            (hv_u ▸ zero_mem _)
        · have hu_v : 1 * u + (-(a * (ub⁻¹ : P.1ˣ).1)) * v = 0 := by
            have hgv : g = v * (ub⁻¹ : P.1ˣ).1 := by rw [hb, ← hub, mul_assoc, Units.mul_inv, mul_one]
            rw [ha, hgv]; ring
          exact linear_combo_notMem_sq hmax_uv (Or.inl h1_not_m) (hu_v ▸ zero_mem _)
      obtain ⟨D, hPD, hD_loc⟩ := @primeDiv_of_height_one_prime_at_closedPt C K _ _ _ _ S P q hq_prime hq_ne0 hq_ne_max
      have hfj_q : (⟨f_j.1, hjP f_j.2⟩ : P.1) ∈ q := Ideal.mem_span_singleton.mpr hg_dvd
      have hfj_mD : (⟨f_j.1, hPD (hjP f_j.2)⟩ : D.1) ∈ maximalIdeal D.1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨uD, huD⟩ := hu
        have hinv_D : f_j.1⁻¹ ∈ D.1 := by
          have h1 : f_j.1 * (uD⁻¹ : D.1ˣ).1.1 = 1 :=
            congr_arg (fun w : D.1 => w.1) (show (⟨f_j.1, hPD (hjP f_j.2)⟩ : D.1) * (uD⁻¹ : D.1ˣ).1 = 1 by
              rw [← huD]; exact Units.mul_inv uD)
          have h2 : f_j.1⁻¹ = (uD⁻¹ : D.1ˣ).1.1 := by
            apply mul_left_cancel₀ hfj_ne0; rw [mul_inv_cancel₀ hfj_ne0, h1]
          exact h2 ▸ (uD⁻¹ : D.1ˣ).1.2
        have hinv_loc : f_j.1⁻¹ ∈ @locSubalgebra C K _ _ _ P.1 q hq_prime := hD_loc ▸ hinv_D
        obtain ⟨a, s, hs, heq⟩ := hinv_loc
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
        have hmul : s = ⟨f_j.1, hjP f_j.2⟩ * a := Subtype.ext (by
          change s.1 = f_j.1 * a.1
          have h1 : f_j.1 * f_j.1⁻¹ = 1 := mul_inv_cancel₀ hfj_ne0
          rw [heq] at h1
          have h2 := congr_arg (· * s.1) h1
          rw [mul_assoc, div_mul_cancel₀ _ hs0, one_mul] at h2
          exact h2.symm)
        exact hs (hmul ▸ q.mul_mem_right a hfj_q)
      exact ⟨D, hPD, (dvrOrd_pos_iff D.1 hfj_ne0).mpr ⟨hPD (hjP f_j.2), hfj_mD⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨D, ?_, hPD, hP⟩
    rw [Finsupp.mem_support_iff, S.principalDiv_apply hfj_ne0]
    omega
  have hunion : { P : S.toProjModel.ClosedPt | ∃ hP : P.onDiv C₀, deltaLocal S C₀ P hP ≠ 0 } ⊆
      ⋃ j ∈ charts, { P : S.toProjModel.ClosedPt | S.affineChart j ≤ P.1 ∧ ∃ hP : P.onDiv C₀, deltaLocal S C₀ P hP ≠ 0 } := by
    rintro P ⟨hP, hdelta⟩
    obtain ⟨j, m, hm, hP_loc⟩ := P.2
    have hjP : S.affineChart j ≤ P.1 := hP_loc.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) m hm.isPrime
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjP.trans hP⟩, hjP, hP, hdelta⟩
  exact (charts.finite_toSet.biUnion fun j hj => hchart_fin j (Finset.mem_filter.mp hj).2).subset hunion

/-- **Total delta invariant** `δ(S, C₀) = ∑_{P ∈ Sing(C₀)} δ_P(C₀) ∈ ℕ`. -/
noncomputable def totalDelta (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv) : ℕ := by
  classical
  exact ∑ P ∈ (finite_singular_pts S C₀).toFinset,
    if hP : P.onDiv C₀ then deltaLocal S C₀ P hP else 0

/-- `totalDelta S C₀ = ∑ P ∈ T, deltaLocal S C₀ P` for any finset `T` containing all singular points. -/
lemma totalDelta_eq_sum_of_subset (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (T : Finset S.toProjModel.ClosedPt)
    (hT : ∀ P : S.toProjModel.ClosedPt, (hP : P.onDiv C₀) → deltaLocal S C₀ P hP ≠ 0 → P ∈ T) :
    letI := Classical.decPred fun P : S.toProjModel.ClosedPt => P.onDiv C₀
    totalDelta S C₀ = ∑ P ∈ T, if hP : P.onDiv C₀ then deltaLocal S C₀ P hP else 0 := by
  classical
  unfold totalDelta
  have hsub : (finite_singular_pts S C₀).toFinset ⊆ T := fun P hP => by
    obtain ⟨hPon, hd⟩ := (finite_singular_pts S C₀).mem_toFinset.mp hP
    exact hT P hPon hd
  refine Finset.sum_subset hsub fun P _ hnot => ?_
  split_ifs with hPon
  · by_contra hne0
    exact hnot ((finite_singular_pts S C₀).mem_toFinset.mpr ⟨hPon, hne0⟩)
  · rfl

/-- An algebraically closed field `C` is infinite, so any nonzero polynomial over `C` has a non-root. -/
private lemma exists_eval_ne_zero_of_isAlgClosed {G : Polynomial C} (hG : G ≠ 0) :
    ∃ α : C, G.eval α ≠ 0 := by
  classical
  let R : Finset C := G.roots.toFinset
  by_cases hR0 : R.card = 0
  · refine ⟨0, fun h => ?_⟩
    have hmem : (0 : C) ∈ R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG).mpr h)
    have := Finset.card_pos.mpr ⟨0, hmem⟩
    omega
  · let Q : Polynomial C := 1 + ∏ c ∈ R, (Polynomial.X - Polynomial.C c)
    have hQ_deg : Q.degree ≠ 0 := by
      have hprod_mon : (∏ c ∈ R, (Polynomial.X - Polynomial.C c)).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C c
      have hprod_deg : (∏ c ∈ R, (Polynomial.X - Polynomial.C c)).natDegree = R.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C c]
        simp
      have h1_lt : (1 : Polynomial C).degree < (∏ c ∈ R, (Polynomial.X - Polynomial.C c)).degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hprod_mon.ne_zero, hprod_deg]
        exact WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hR0)
      have hdeg_Q : Q.degree = (R.card : WithBot ℕ) := by
        dsimp only [Q]
        rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt h1_lt,
          Polynomial.degree_eq_natDegree hprod_mon.ne_zero, hprod_deg]
      rw [hdeg_Q]
      exact fun h => hR0 (WithBot.coe_inj.mp h)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Q hQ_deg
    refine ⟨α, fun hGα => ?_⟩
    have hαR : α ∈ R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG).mpr hGα)
    have hQα : Q.eval α = 1 := by
      dsimp only [Q]
      rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod,
        Finset.prod_eq_zero hαR (by simp), add_zero]
    exact one_ne_zero (hQα.symm.trans hα)

/-- **Transverse Regular Parameters at a Singular Point**:
If `u ∈ P.1` has multiplicity `m = multAt P.1 u ≥ 1`, there exist regular parameters `(x', y)`
of `P.1` (`maximalIdeal P.1 = Ideal.span {x', y}`), a UNIT `a₀ ∈ P.1ˣ`, and coefficients
`g : Fin m → P.1` such that
`u = a₀ * y ^ m + ∑ j : Fin m, g j * x' ^ (j.1 + 1) * y ^ (m - 1 - j.1)`. -/
private lemma exists_transverse_regular_params (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u : P.1} (hu : u ≠ 0) (hm : 1 ≤ multAt P.1 u) :
    let m := multAt P.1 u
    ∃ (x' y : P.1) (a₀ : P.1) (g : Fin m → P.1),
      maximalIdeal P.1 = Ideal.span ({x', y} : Set P.1) ∧
      IsUnit a₀ ∧
      u = a₀ * y ^ m + ∑ j : Fin m, g j * x' ^ (j.1 + 1) * y ^ (m - 1 - j.1) := by
  dsimp only
  set m := multAt P.1 u
  obtain ⟨x, y, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have hmax_yx : maximalIdeal P.1 = Ideal.span ({y, x} : Set P.1) := by rw [hmax, Set.pair_comm]
  have hu_mem : u ∈ Ideal.span ({y, x} : Set P.1) ^ m := hmax_yx ▸ mem_pow_multAt hu
  obtain ⟨f, hf_eq⟩ := (mem_pow_span_pair_iff_exists_homog y x m u).mp hu_mem
  have hex_i : ∃ i₀ : Fin (m + 1), P.ev (f i₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfm : ∀ i : Fin (m + 1), f i ∈ maximalIdeal P.1 := fun i =>
      (ProjModel.ClosedPt.ev_eq_zero_iff P (f i)).mp (hall i)
    have hu_m1 : u ∈ maximalIdeal P.1 ^ (m + 1) := by
      rw [hf_eq]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [pow_succ']
      have hterm : y ^ (m - i.1) * x ^ i.1 ∈ maximalIdeal P.1 ^ m := by
        rw [hmax_yx]
        exact (mem_pow_span_pair_iff_exists_homog y x m _).mpr
          ⟨fun j => if j = i then 1 else 0, by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [hji]
            · intro h; exact absurd (Finset.mem_univ i) h⟩
      rw [mul_assoc]
      exact Ideal.mul_mem_mul (hfm i) hterm
    exact notMem_pow_multAt_succ hu hu_m1
  obtain ⟨i₀, hi₀⟩ := hex_i
  -- Form `G(T) = ∑ i, P.ev (f i) * T ^ i ≠ 0` and pick `α : C` with `G.eval α ≠ 0`:
  let G : Polynomial C := ∑ i : Fin (m + 1), Polynomial.C (P.ev (f i)) * Polynomial.X ^ i.1
  have hG_ne0 : G ≠ 0 := fun h0 => hi₀ (by
    have hc := congr_arg (Polynomial.lcoeff C i₀.1) h0
    rw [map_zero, map_sum] at hc
    rw [Finset.sum_eq_single i₀] at hc
    · simpa [Polynomial.coeff_C_mul_X_pow] using hc
    · intro j _ hji
      change (Polynomial.C (P.ev (f j)) * Polynomial.X ^ j.1).coeff i₀.1 = 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hji (Fin.ext h.symm))]
    · intro h; exact absurd (Finset.mem_univ i₀) h)
  obtain ⟨α, hα⟩ := exists_eval_ne_zero_of_isAlgClosed hG_ne0
  let x' : P.1 := x - algebraMap C P.1 α * y
  have hmax' : maximalIdeal P.1 = Ideal.span ({x', y} : Set P.1) := by
    rw [hmax]
    apply le_antisymm
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
      have hx_eq : x = x' + algebraMap C P.1 α * y := by dsimp only [x']; ring
      rw [hx_eq]
      exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))),
        Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
  let a₀ : P.1 := ∑ i : Fin (m + 1), f i * (algebraMap C P.1 α) ^ i.1
  have ha₀_unit : IsUnit a₀ := by
    by_contra hnu
    have h0 : P.ev a₀ = 0 := (ProjModel.ClosedPt.ev_eq_zero_iff P a₀).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hev_eq : P.ev a₀ = G.eval α := by
      have hGeval : G.eval α = Polynomial.evalRingHom α G := rfl
      rw [hGeval]
      dsimp only [a₀, G]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change P.ev (f i * (algebraMap C P.1 α) ^ i.1) = (Polynomial.C (P.ev (f i)) * Polynomial.X ^ i.1).eval α
      rw [map_mul, map_pow, P.ev.commutes,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rfl
    exact hα (hev_eq.symm.trans h0)
  -- For every `i : ℕ`, `x ^ i - (α • y) ^ i = x' * r_i` with `r_i ∈ (x', y) ^ (i - 1)`:
  have hx_pow_split : ∀ k : ℕ, ∃ r : P.1, r ∈ Ideal.span ({x', y} : Set P.1) ^ (k - 1) ∧
      x ^ k = (algebraMap C P.1 α * y) ^ k + x' * r := by
    intro k
    induction k with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ k ih =>
      obtain ⟨r, hr, hxk⟩ := ih
      have hx_eq : x = algebraMap C P.1 α * y + x' := by dsimp only [x']; ring
      refine ⟨(algebraMap C P.1 α * y) ^ k + x * r, ?_, ?_⟩
      · have h1 : (algebraMap C P.1 α * y) ^ k ∈ Ideal.span ({x', y} : Set P.1) ^ k := by
          rw [mul_pow]
          exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) k)
        have h2 : x * r ∈ Ideal.span ({x', y} : Set P.1) ^ k := by
          cases k with
          | zero => simp
          | succ k' =>
            rw [pow_succ']
            have hx_m : x ∈ Ideal.span ({x', y} : Set P.1) := hmax' ▸ (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
            exact Ideal.mul_mem_mul hx_m hr
        exact Ideal.add_mem _ h1 h2
      · rw [pow_succ', hxk, hx_eq]; ring
  -- Summing over `i : Fin (m + 1)`, `u - a₀ * y ^ m = x' * w` with `w ∈ (y, x') ^ (m - 1)`!
  have hw_ex : ∃ w : P.1, w ∈ Ideal.span ({y, x'} : Set P.1) ^ (m - 1) ∧ u = a₀ * y ^ m + x' * w := by
    let r_fn : Fin (m + 1) → P.1 := fun i => (hx_pow_split i.1).choose
    have hr_mem : ∀ i : Fin (m + 1), r_fn i ∈ Ideal.span ({y, x'} : Set P.1) ^ (i.1 - 1) :=
      fun i => by rw [Set.pair_comm]; exact (hx_pow_split i.1).choose_spec.1
    have hr_eq : ∀ i : Fin (m + 1), x ^ i.1 = (algebraMap C P.1 α * y) ^ i.1 + x' * r_fn i :=
      fun i => (hx_pow_split i.1).choose_spec.2
    refine ⟨∑ i : Fin (m + 1), f i * r_fn i * y ^ (m - i.1), ?_, ?_⟩
    · refine Ideal.sum_mem _ fun i _ => ?_
      by_cases hi0 : i.1 = 0
      · have hr0 : r_fn i = 0 := by
          have h1 := hr_eq i; rw [hi0, pow_zero, pow_zero] at h1
          have hx'_ne0 : x' ≠ 0 := (param_left_multAt_one hmax').1
          have h2 : x' * r_fn i = 0 := by linear_combination -h1
          exact (mul_eq_zero.mp h2).resolve_left hx'_ne0
        rw [hr0, mul_zero, zero_mul]; exact zero_mem _
      · have hexp : (i.1 - 1) + (m - i.1) = m - 1 := by omega
        rw [mul_assoc, ← hexp, pow_add]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (hr_mem i)
          (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) (m - i.1)))
    · rw [hf_eq]
      dsimp only [a₀]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hr_eq i, mul_pow]
      have hpowy : y ^ i.1 * y ^ (m - i.1) = y ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)]
      calc f i * y ^ (m - i.1) * ((algebraMap C P.1 α) ^ i.1 * y ^ i.1 + x' * r_fn i)
          = f i * (algebraMap C P.1 α) ^ i.1 * (y ^ i.1 * y ^ (m - i.1)) +
              x' * (f i * r_fn i * y ^ (m - i.1)) := by ring
        _ = f i * (algebraMap C P.1 α) ^ i.1 * y ^ m + x' * (f i * r_fn i * y ^ (m - i.1)) := by
            rw [hpowy]
  obtain ⟨w, hw_mem, hw_eq⟩ := hw_ex
  obtain ⟨g_raw, hg_eq⟩ := (mem_pow_span_pair_iff_exists_homog y x' (m - 1) w).mp hw_mem
  let eFin : Fin m ≃ Fin (m - 1 + 1) := finCongr (by omega)
  refine ⟨x', y, a₀, fun j => g_raw (eFin j), hmax', ha₀_unit, ?_⟩
  rw [hw_eq, hg_eq, Finset.mul_sum]
  congr 1
  refine Finset.sum_equiv eFin.symm (fun _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) fun i _ => ?_
  have hi_val : (eFin.symm i).1 = i.1 := rfl
  simp only [Equiv.apply_symm_apply, hi_val, pow_succ]
  ring

/-- **Strict Local Delta Drop Under Blowing Up a Singular Point**:
If `P` lies on `C₀` with `2 ≤ multAt P.1 (localEq S P C₀)`, let `S' = blowupPoint S P`,
`C_st = strictTransform S' S (blowupPoint_dominates S P) C₀`, and `E = excDiv S P`.
Then the sum of `deltaLocal S' C_st Q` over all `Q ∈ C_st ∩ E` is STRICTLY LESS than `deltaLocal S C₀ P`! -/
theorem deltaLocal_blowup_sum_lt (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀)
    (hm2 : 2 ≤ multAt P.1 (localEq S P C₀)) :
    let S' := blowupPoint S P
    let C_st := strictTransform S' S (blowupPoint_dominates S P) C₀
    let overP := (finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).toFinset
    ∑ Q ∈ overP.attach,
      deltaLocal S' C_st Q.1 ((finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).mem_toFinset.mp Q.2).1 <
      deltaLocal S C₀ P hP := by
  classical
  dsimp only
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let C_st := strictTransform S' S hdom C₀
  let E := excDiv S P
  let L := IsLocalRing.ResidueField C₀.1
  let u : P.1 := localEq S P C₀
  set m := multAt P.1 u
  have hu_ne0 : u ≠ 0 := localEq_ne_zero S P C₀
  have hu_val_ne0 : u.1 ≠ 0 := localEq_val_ne_zero S P C₀
  have hu_ord : S.ordVal C₀ u.1 = 1 := ordVal_localEq_self S P C₀ hP
  obtain ⟨x', y, a₀, g, hmax', ha₀_unit, hu_eq⟩ :=
    exists_transverse_regular_params S P hu_ne0 (by omega)
  have h1_not_m : (1 : P.1) ∉ maximalIdeal P.1 := fun h1 =>
    (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hx'_ne0 : x' ≠ 0 := (param_left_multAt_one hmax').1
  have hx'1_ne0 : x'.1 ≠ 0 := fun h => hx'_ne0 (Subtype.ext h)
  have hy_ne0 : y ≠ 0 := (param_left_multAt_one (by rw [hmax', Set.pair_comm])).1
  have hy1_ne0 : y.1 ≠ 0 := fun h => hy_ne0 (Subtype.ext h)
  -- `x'` does NOT vanish along `C₀` (else `x' ∈ (u) ⊆ m_P^m ⊆ m_P^2`, contradicting `hmax'`!):
  have hx'_not_mC : (⟨x'.1, hP x'.2⟩ : C₀.1) ∉ maximalIdeal C₀.1 := by
    intro hx_mC
    have hx_span : x' ∈ Ideal.span ({u} : Set P.1) := (localEq_span_of_onDiv S P C₀ hP).symm ▸ hx_mC
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx_span
    have hx_m2 : x' ∈ maximalIdeal P.1 ^ 2 := by
      have hu_m2 : u ∈ maximalIdeal P.1 ^ 2 :=
        (Ideal.pow_le_pow_right hm2) (mem_pow_multAt hu_ne0)
      rw [hr]; exact Ideal.mul_mem_right r _ hu_m2
    exact linear_combo_notMem_sq hmax' (a := 1) (b := 0) (Or.inl h1_not_m) (by simpa using hx_m2)
  have hx'_unit_C₀ : IsUnit (⟨x'.1, hP x'.2⟩ : C₀.1) := by
    by_contra hnu; exact hx'_not_mC ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hx'_ord_C₀ : S.ordVal C₀ x'.1 = 0 :=
    (dvrOrd_eq_zero_iff_unit C₀.1 hx'1_ne0).mpr ⟨hP x'.2, hx'_unit_C₀⟩
  have hB_le_C₀ : blowupChartSubalg P x' y ≤ C₀.1 := by
    unfold blowupChartSubalg
    rw [Algebra.adjoin_le_iff]
    rintro z (hzP | rfl)
    · exact hP hzP
    · have hinv : x'.1⁻¹ ∈ C₀.1 := ((dvrOrd_eq_zero_iff_unit C₀.1 (inv_ne_zero hx'1_ne0)).mp
        (by change S.ordVal C₀ x'.1⁻¹ = 0; rw [ordVal_inv S C₀ hx'1_ne0, hx'_ord_C₀, neg_zero])).1
      rw [div_eq_mul_inv]; exact C₀.1.mul_mem (hP y.2) hinv
  let B := blowupChartSubalg P x' y
  let t : K := y.1 / x'.1
  have ht_B : t ∈ B := div_mem_blowupChartSubalg P x' y
  have ht_C₀ : t ∈ C₀.1 := hB_le_C₀ ht_B
  let t_bar : L := IsLocalRing.residue C₀.1 ⟨t, ht_C₀⟩
  let A_P := curveLocalRing S C₀ P hP
  let Ã_P := curveNormRing S C₀ P hP
  let A' : Subalgebra C L :=
    ((Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hB_le_C₀)).range
  have hAP_le_A' : A_P ≤ A' := by
    rintro _ ⟨r, rfl⟩
    exact ⟨⟨r.1, le_blowupChartSubalg P x' y r.2⟩, rfl⟩
  -- 1. Show `t_bar ∈ Ã_P` (monic degree-`m` integral equation over `A_P`) AND `A' ≤ Ã_P`!
  have ht_bar_int : t_bar ∈ Ã_P := by
    obtain ⟨ua₀, hua₀⟩ := ha₀_unit
    let c_AP : Fin m → A_P := fun j =>
      ⟨IsLocalRing.residue C₀.1 ⟨((ua₀⁻¹ : P.1ˣ).1 * g j).1, hP ((ua₀⁻¹ : P.1ˣ).1 * g j).2⟩,
        ⟨(ua₀⁻¹ : P.1ˣ).1 * g j, rfl⟩⟩
    let q : Polynomial A_P :=
      Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c_AP j) * Polynomial.X ^ (m - 1 - j.1)
    have hq_mon : q.Monic := by
      have hdeg_sum : (∑ j : Fin m, Polynomial.C (c_AP j) * Polynomial.X ^ (m - 1 - j.1)).degree <
          (Polynomial.X ^ m : Polynomial A_P).degree := by
        rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (a := (m : WithBot ℕ)) (WithBot.bot_lt_coe m)]
        intro j _
        exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
          (by exact_mod_cast (show m - 1 - j.1 < m by have := j.2; omega))
      exact (Polynomial.monic_X_pow m).add_of_left hdeg_sum
    refine ⟨q, hq_mon, ?_⟩
    -- Compute `u / (a₀ * x'^m) = t^m + ∑ (a₀⁻¹ * g j) * t^(m - 1 - j)` in `C₀.1`!
    have hinv_xm : (x'.1 ^ m)⁻¹ ∈ C₀.1 := ((dvrOrd_eq_zero_iff_unit C₀.1 (inv_ne_zero (pow_ne_zero m hx'1_ne0))).mp
      (by change S.ordVal C₀ (x'.1 ^ m)⁻¹ = 0
          rw [ordVal_inv S C₀ (pow_ne_zero m hx'1_ne0), ordVal_pow S C₀ hx'1_ne0 m, hx'_ord_C₀]; simp)).1
    have hdiv_eq : (⟨(ua₀⁻¹ : P.1ˣ).1.1 * (u.1 / x'.1 ^ m), by
        rw [div_eq_mul_inv]
        exact C₀.1.mul_mem (hP (ua₀⁻¹ : P.1ˣ).1.2) (C₀.1.mul_mem (hP u.2) hinv_xm)⟩ : C₀.1) =
        ⟨t, ht_C₀⟩ ^ m + ∑ j : Fin m, ⟨((ua₀⁻¹ : P.1ˣ).1 * g j).1, hP ((ua₀⁻¹ : P.1ˣ).1 * g j).2⟩ *
          ⟨t, ht_C₀⟩ ^ (m - 1 - j.1) := by
      apply Subtype.ext
      rw [Subalgebra.coe_add, Subalgebra.coe_pow,
        show (∑ j : Fin m, (⟨((ua₀⁻¹ : P.1ˣ).1 * g j).1, hP ((ua₀⁻¹ : P.1ˣ).1 * g j).2⟩ : C₀.1) *
          ⟨t, ht_C₀⟩ ^ (m - 1 - j.1)).1 =
          ∑ j : Fin m, ((ua₀⁻¹ : P.1ˣ).1.1 * (g j).1) * t ^ (m - 1 - j.1) from
          map_sum C₀.1.val _ _]
      have hu1 : u.1 = a₀.1 * y.1 ^ m + ∑ j : Fin m, (g j).1 * x'.1 ^ (j.1 + 1) * y.1 ^ (m - 1 - j.1) := by
        have h := congr_arg P.1.val hu_eq
        simpa only [map_add, map_mul, map_pow, map_sum, Subalgebra.coe_val] using h
      have ha₀_inv : (ua₀⁻¹ : P.1ˣ).1.1 * a₀.1 = 1 :=
        congr_arg Subtype.val (show (ua₀⁻¹ : P.1ˣ).1 * a₀ = 1 by rw [← hua₀]; exact Units.inv_mul ua₀)
      change (ua₀⁻¹ : P.1ˣ).1.1 * (u.1 / x'.1 ^ m) =
        (y.1 / x'.1) ^ m + ∑ j : Fin m, ((ua₀⁻¹ : P.1ˣ).1.1 * (g j).1) * (y.1 / x'.1) ^ (m - 1 - j.1)
      rw [hu1, add_div, mul_add, div_eq_mul_inv (∑ j : Fin m, _), Finset.sum_mul, Finset.mul_sum]
      congr 1
      · rw [div_pow, mul_div_assoc', ← mul_assoc, ha₀_inv, one_mul]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.1 < m := j.2
        have hpow_x : x'.1 ^ m = x'.1 ^ (j.1 + 1) * x'.1 ^ (m - 1 - j.1) := by
          rw [← pow_add, show (j.1 + 1) + (m - 1 - j.1) = m by omega]
        rw [div_pow, ← div_eq_mul_inv, hpow_x]
        have hxj : x'.1 ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ hx'1_ne0
        have hxmj : x'.1 ^ (m - 1 - j.1) ≠ 0 := pow_ne_zero _ hx'1_ne0
        field_simp [hxj, hxmj]
    have hlhs_0 : IsLocalRing.residue C₀.1 ⟨(ua₀⁻¹ : P.1ˣ).1.1 * (u.1 / x'.1 ^ m), by
        rw [div_eq_mul_inv]
        exact C₀.1.mul_mem (hP (ua₀⁻¹ : P.1ˣ).1.2) (C₀.1.mul_mem (hP u.2) hinv_xm)⟩ = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hu_mC : (⟨u.1, hP u.2⟩ : C₀.1) ∈ maximalIdeal C₀.1 :=
        ((dvrOrd_pos_iff C₀.1 hu_val_ne0).mp (by change 0 < S.ordVal C₀ u.1; rw [hu_ord]; omega)).2
      have hprod : (⟨(ua₀⁻¹ : P.1ˣ).1.1 * (u.1 / x'.1 ^ m), by
            rw [div_eq_mul_inv]
            exact C₀.1.mul_mem (hP (ua₀⁻¹ : P.1ˣ).1.2) (C₀.1.mul_mem (hP u.2) hinv_xm)⟩ : C₀.1) =
          ⟨(ua₀⁻¹ : P.1ˣ).1.1 * (x'.1 ^ m)⁻¹, C₀.1.mul_mem (hP (ua₀⁻¹ : P.1ˣ).1.2) hinv_xm⟩ * ⟨u.1, hP u.2⟩ := by
        apply Subtype.ext
        change (ua₀⁻¹ : P.1ˣ).1.1 * (u.1 / x'.1 ^ m) = ((ua₀⁻¹ : P.1ˣ).1.1 * (x'.1 ^ m)⁻¹) * u.1
        rw [div_eq_mul_inv]; ring
      rw [hprod]
      exact (maximalIdeal C₀.1).mul_mem_left _ hu_mC
    have heval_eq := congr_arg (IsLocalRing.residue C₀.1) hdiv_eq
    rw [hlhs_0, map_add, map_pow, map_sum] at heval_eq
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      show Polynomial.eval₂ (algebraMap A_P L) t_bar (∑ j : Fin m, Polynomial.C (c_AP j) * Polynomial.X ^ (m - 1 - j.1)) =
        ∑ j : Fin m, Polynomial.eval₂ (algebraMap A_P L) t_bar (Polynomial.C (c_AP j) * Polynomial.X ^ (m - 1 - j.1)) from
        map_sum (Polynomial.eval₂RingHom (algebraMap A_P L) t_bar) _ _]
    have hsum_terms : ∑ j : Fin m, Polynomial.eval₂ (algebraMap A_P L) t_bar
          (Polynomial.C (c_AP j) * Polynomial.X ^ (m - 1 - j.1)) =
        ∑ j : Fin m, IsLocalRing.residue C₀.1 (⟨((ua₀⁻¹ : P.1ˣ).1 * g j).1, hP ((ua₀⁻¹ : P.1ˣ).1 * g j).2⟩ *
          ⟨t, ht_C₀⟩ ^ (m - 1 - j.1)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow]; rfl
    rw [hsum_terms]
    exact heval_eq.symm
  have hA'_le_ÃP : A' ≤ Ã_P := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P x' y b
    have hsum_C₀ : (⟨(blowupChartPolyHom P x' y F).1, hB_le_C₀ (blowupChartPolyHom P x' y F).2⟩ : C₀.1) =
        ∑ i ∈ Finset.range (F.natDegree + 1), ⟨(F.coeff i).1, hP (F.coeff i).2⟩ * ⟨t, ht_C₀⟩ ^ i := by
      apply Subtype.ext
      change B.val (Polynomial.eval₂ (Subalgebra.inclusion (le_blowupChartSubalg P x' y)).toRingHom ⟨t, ht_B⟩ F) =
        C₀.1.val (∑ i ∈ Finset.range (F.natDegree + 1), ⟨(F.coeff i).1, hP (F.coeff i).2⟩ * ⟨t, ht_C₀⟩ ^ i)
      rw [Polynomial.eval₂_eq_sum_range, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Subalgebra.coe_val, Subalgebra.coe_mul, Subalgebra.coe_pow]; rfl
    change IsLocalRing.residue C₀.1 ⟨(blowupChartPolyHom P x' y F).1, hB_le_C₀ (blowupChartPolyHom P x' y F).2⟩ ∈ Ã_P
    rw [hsum_C₀, map_sum]
    refine Ã_P.sum_mem fun i _ => ?_
    rw [map_mul, map_pow]
    exact Ã_P.mul_mem (curveLocalRing_le_curveNormRing S C₀ P hP ⟨F.coeff i, rfl⟩)
      (Ã_P.pow_mem ht_bar_int i)
  -- 2. Show `t_bar ∉ A_P` (else `y - r * x' ∈ (u) ⊆ m_P^2`, contradicting `hmax'`!):
  have ht_bar_not_AP : t_bar ∉ A_P := by
    rintro ⟨r, hr⟩
    have hdiff_mC : (⟨t, ht_C₀⟩ : C₀.1) - ⟨r.1, hP r.2⟩ ∈ maximalIdeal C₀.1 :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr hr.symm)
    have hmul_mC : (⟨y.1 - r.1 * x'.1, hP (y - r * x').2⟩ : C₀.1) ∈ maximalIdeal C₀.1 := by
      have hEq : (⟨y.1 - r.1 * x'.1, hP (y - r * x').2⟩ : C₀.1) =
          ⟨x'.1, hP x'.2⟩ * (⟨t, ht_C₀⟩ - ⟨r.1, hP r.2⟩) := by
        apply Subtype.ext; change y.1 - r.1 * x'.1 = x'.1 * (y.1 / x'.1 - r.1)
        field_simp [hx'1_ne0]
      rw [hEq]; exact (maximalIdeal C₀.1).mul_mem_left _ hdiff_mC
    have hy_rx_span : y - r * x' ∈ Ideal.span ({u} : Set P.1) :=
      (localEq_span_of_onDiv S P C₀ hP).symm ▸ hmul_mC
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hy_rx_span
    have hy_rx_m2 : y - r * x' ∈ maximalIdeal P.1 ^ 2 := by
      have hu_m2 : u ∈ maximalIdeal P.1 ^ 2 :=
        (Ideal.pow_le_pow_right hm2) (mem_pow_multAt hu_ne0)
      rw [hs]; exact Ideal.mul_mem_right s _ hu_m2
    have hrx_m2 : (r - algebraMap C P.1 (P.ev r)) * x' ∈ maximalIdeal P.1 ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul (ProjModel.ClosedPt.sub_ev_mem_maximalIdeal P r)
        (hmax'.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
    have hlin_m2 : (- algebraMap C P.1 (P.ev r)) * x' + 1 * y ∈ maximalIdeal P.1 ^ 2 := by
      have hEq : (- algebraMap C P.1 (P.ev r)) * x' + 1 * y =
          (y - r * x') + (r - algebraMap C P.1 (P.ev r)) * x' := by ring
      rw [hEq]; exact Ideal.add_mem _ hy_rx_m2 hrx_m2
    exact linear_combo_notMem_sq hmax' (a := - algebraMap C P.1 (P.ev r)) (b := 1) (Or.inr h1_not_m) hlin_m2
  have hfin_AP : FiniteDimensional C (subalgQuot A_P Ã_P (curveLocalRing_le_curveNormRing S C₀ P hP)) :=
    finiteDimensional_curveNorm_quot S C₀ P hP
  have hstrict_A' : FiniteDimensional C (subalgQuot A' Ã_P hA'_le_ÃP) ∧
      Module.finrank C (subalgQuot A' Ã_P hA'_le_ÃP) < deltaLocal S C₀ P hP :=
    finrank_subalgQuot_lt_of_strict_between hAP_le_A' hA'_le_ÃP hfin_AP ⟨t_bar, ⟨⟨t, ht_B⟩, rfl⟩, ht_bar_not_AP⟩
  -- 3. `Ã_P = integralClosureC A'` (since `A_P ≤ A' ≤ Ã_P`!).
  have hÃP_eq_intA' : Ã_P = integralClosureC A' := by
    apply le_antisymm
    · intro z hz
      obtain ⟨p, hp_mon, hp_eval⟩ := hz
      let ι : A_P →+* A' := (Subalgebra.inclusion hAP_le_A').toRingHom
      exact ⟨p.map ι, hp_mon.map ι, by rw [Polynomial.eval₂_map]; exact hp_eval⟩
    · intro z hz
      let : Algebra A_P A' := (Subalgebra.inclusion hAP_le_A').toRingHom.toAlgebra
      let : IsScalarTower A_P A' L := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hA'_int : Algebra.IsIntegral A_P A' := ⟨fun a => by
        obtain ⟨p, hp_mon, hp_eval⟩ := hA'_le_ÃP a.2
        refine ⟨p, hp_mon, ?_⟩
        apply Subtype.ext
        have h1 : A'.val.toRingHom (Polynomial.eval₂ (algebraMap A_P A') a p) =
            Polynomial.eval₂ (algebraMap A_P L) a.1 p := by
          rw [Polynomial.hom_eval₂]; rfl
        exact h1.trans hp_eval⟩
      exact isIntegral_trans (R := A_P) (A := A') z hz
  -- 4. Every `Q ∈ overP` (`Q.onDiv C_st ∧ Q.onDiv E`) satisfies `B ≤ Q.1` and `Q.1 = locSubalgebra B m_Q`!
  let overP := (finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).toFinset
  have hQ_chart : ∀ Q ∈ overP,
      ∃ (hleB : B ≤ Q.1),
        Q.1 = @locSubalgebra C K _ _ _ B ((maximalIdeal Q.1).comap (Subalgebra.inclusion hleB).toRingHom)
          (Ideal.IsPrime.comap _) := fun Q hQ => by
    have ⟨hQC_st, hQE⟩ := (finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).mem_toFinset.mp hQ
    have hmapP : mapClosedPt hdom Q = P := mapClosedPt_eq_of_onDiv_excDiv S P Q hQE
    have hP_le_Q : P.1 ≤ Q.1 := by
      have h := mapClosedPt_le hdom Q; rwa [congr_arg Subtype.val hmapP] at h
    have hdomPQ : ProjModel.IsDominatedBy P.1 Q.1 := ProjModel.ClosedPt.isDominatedBy_of_closedPt P Q hP_le_Q
    obtain ⟨k, m', hm', hQ_eq⟩ := Q.2
    have hk_le : (blowupPointModel S P).affineChart k ≤ Q.1 :=
      hQ_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
    obtain ⟨_, hQ_loc⟩ := Q.eq_locSubalgebra_of_le k hk_le
    rcases blowupPointModel_over_P_eq_chart_loc S P hmax' Q.1 hdomPQ k hk_le hQ_loc with
      ⟨hleB, _, hEq⟩ | ⟨hleB', hy_in, hEq'⟩
    · exact ⟨hleB, hEq⟩
    · -- Second chart `(y, x'/y)`: show `x'/y ∉ maximalIdeal Q.1` (otherwise `u / y^m` is a unit in `Q.1`,
      -- forcing `1 = m * ord_{C_st}(y)`, impossible since `m ≥ 2`!)
      let B' := blowupChartSubalg P y x'
      let s' : K := x'.1 / y.1
      have hs'_Q : s' ∈ Q.1 := hleB' (div_mem_blowupChartSubalg P y x')
      have hs'_not_mQ : (⟨s', hs'_Q⟩ : Q.1) ∉ maximalIdeal Q.1 := by
        intro hs'_mQ
        -- Expand `u / y^m = a₀ + s' * (∑ g j * s'^j)` in `Q.1`!
        have hu_ym_Q : u.1 / y.1 ^ m ∈ Q.1 := by
          have hEq_ym : u.1 / y.1 ^ m = a₀.1 + s' * ∑ j : Fin m, (g j).1 * s' ^ j.1 := by
            have hu1 : u.1 = a₀.1 * y.1 ^ m + ∑ j : Fin m, (g j).1 * x'.1 ^ (j.1 + 1) * y.1 ^ (m - 1 - j.1) := by
              have h := congr_arg P.1.val hu_eq
              simpa only [map_add, map_mul, map_pow, map_sum, Subalgebra.coe_val] using h
            rw [hu1, add_div, mul_div_cancel_right₀ _ (pow_ne_zero m hy1_ne0),
              div_eq_mul_inv (∑ j : Fin m, _), Finset.sum_mul, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj : j.1 < m := j.2
            have hpow_y : y.1 ^ m = y.1 ^ (j.1 + 1) * y.1 ^ (m - 1 - j.1) := by
              rw [← pow_add, show (j.1 + 1) + (m - 1 - j.1) = m by omega]
            dsimp only [s']; rw [div_pow, pow_succ', ← div_eq_mul_inv, hpow_y]
            have hy1 : y.1 ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ hy1_ne0
            have hy2 : y.1 ^ (m - 1 - j.1) ≠ 0 := pow_ne_zero _ hy1_ne0
            field_simp [hy1, hy2]; rw [pow_succ']; ring
          rw [hEq_ym]
          exact Q.1.add_mem (hP_le_Q a₀.2)
            (Q.1.mul_mem hs'_Q (Q.1.sum_mem fun j _ => Q.1.mul_mem (hP_le_Q (g j).2) (Q.1.pow_mem hs'_Q j.1)))
        have hu_ym_unit : IsUnit (⟨u.1 / y.1 ^ m, hu_ym_Q⟩ : Q.1) := by
          by_contra hnu
          have hEq_Q : (⟨u.1 / y.1 ^ m, hu_ym_Q⟩ : Q.1) =
              ⟨a₀.1, hP_le_Q a₀.2⟩ + ⟨s', hs'_Q⟩ * ∑ j : Fin m, ⟨(g j).1, hP_le_Q (g j).2⟩ * ⟨s', hs'_Q⟩ ^ j.1 := by
            apply Subtype.ext
            have hu1 : u.1 = a₀.1 * y.1 ^ m + ∑ j : Fin m, (g j).1 * x'.1 ^ (j.1 + 1) * y.1 ^ (m - 1 - j.1) := by
              have h := congr_arg P.1.val hu_eq
              simpa only [map_add, map_mul, map_pow, map_sum, Subalgebra.coe_val] using h
            change u.1 / y.1 ^ m = a₀.1 + s' * Q.1.val (∑ j : Fin m, (⟨(g j).1, hP_le_Q (g j).2⟩ : Q.1) * ⟨s', hs'_Q⟩ ^ j.1)
            rw [map_sum, hu1, add_div, mul_div_cancel_right₀ _ (pow_ne_zero m hy1_ne0),
              div_eq_mul_inv (∑ j : Fin m, _), Finset.sum_mul, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            have hj : j.1 < m := j.2
            have hpow_y : y.1 ^ m = y.1 ^ (j.1 + 1) * y.1 ^ (m - 1 - j.1) := by
              rw [← pow_add, show (j.1 + 1) + (m - 1 - j.1) = m by omega]
            dsimp only [s']; change _ = (x'.1 / y.1) * ((g j).1 * (x'.1 / y.1) ^ j.1)
            rw [div_pow, pow_succ', ← div_eq_mul_inv, hpow_y]
            have hy1 : y.1 ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ hy1_ne0
            have hy2 : y.1 ^ (m - 1 - j.1) ≠ 0 := pow_ne_zero _ hy1_ne0
            field_simp [hy1, hy2]; rw [pow_succ']; ring
          have ha₀_mQ : (⟨a₀.1, hP_le_Q a₀.2⟩ : Q.1) ∈ maximalIdeal Q.1 := by
            have h1 : (⟨a₀.1, hP_le_Q a₀.2⟩ : Q.1) =
                ⟨u.1 / y.1 ^ m, hu_ym_Q⟩ - ⟨s', hs'_Q⟩ * ∑ j : Fin m, ⟨(g j).1, hP_le_Q (g j).2⟩ * ⟨s', hs'_Q⟩ ^ j.1 := by
              rw [hEq_Q]; ring
            rw [h1]
            exact (maximalIdeal Q.1).sub_mem ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
              ((maximalIdeal Q.1).mul_mem_right _ hs'_mQ)
          exact (IsLocalRing.mem_maximalIdeal _).mp ha₀_mQ (ha₀_unit.map (Subalgebra.inclusion hP_le_Q).toRingHom)
        have hord_ym : S'.ordVal C_st (u.1 / y.1 ^ m) = 0 :=
          (dvrOrd_eq_zero_iff_unit C_st.1 (div_ne_zero hu_val_ne0 (pow_ne_zero m hy1_ne0))).mpr
            ⟨hQC_st hu_ym_Q, hu_ym_unit.map (Subalgebra.inclusion hQC_st).toRingHom⟩
        have hord_u_C_st : S'.ordVal C_st u.1 = 1 := by
          rw [ordVal_congr_subalg (strictTransform_val S' S hdom C₀), hu_ord]
        rw [ordVal_div S' C_st hu_val_ne0 (pow_ne_zero m hy1_ne0), hord_u_C_st,
          ordVal_pow S' C_st hy1_ne0 m] at hord_ym
        have hnn : 0 ≤ S'.ordVal C_st y.1 := (dvrOrd_nonneg_iff C_st.1 hy1_ne0).mpr (hQC_st (hP_le_Q y.2))
        have hprod1 : (m : ℤ) * S'.ordVal C_st y.1 = 1 := by omega
        have hge2 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm2
        have hy_ge1 : 1 ≤ S'.ordVal C_st y.1 := by
          by_contra h0
          have hy0 : S'.ordVal C_st y.1 = 0 := by omega
          rw [hy0, mul_zero] at hprod1; omega
        nlinarith
      -- Since `s' = x'/y` is a unit in `Q.1`, `t = y/x' = s'⁻¹ ∈ Q.1`, so `B ≤ Q.1` AND `Q.1 = locSubalgebra B m_Q`!
      have ht_Q : t ∈ Q.1 := by
        have hs'_unit : IsUnit (⟨s', hs'_Q⟩ : Q.1) := by
          by_contra hnu; exact hs'_not_mQ ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨us, hus⟩ := hs'_unit
        have h1 : s' * (us⁻¹ : Q.1ˣ).1.1 = 1 :=
          congr_arg (fun z : Q.1 => z.1) (show (⟨s', hs'_Q⟩ : Q.1) * (us⁻¹ : Q.1ˣ).1 = 1 by rw [← hus]; exact Units.mul_inv us)
        have ht_eq : t = (us⁻¹ : Q.1ˣ).1.1 := by
          have hs0 : s' ≠ 0 := div_ne_zero hx'1_ne0 hy1_ne0
          apply mul_left_cancel₀ hs0
          rw [h1]; dsimp only [s', t]; field_simp [hx'1_ne0, hy1_ne0]
        exact ht_eq ▸ (us⁻¹ : Q.1ˣ).1.2
      have hleB : B ≤ Q.1 := by
        unfold B blowupChartSubalg
        rw [Algebra.adjoin_le_iff]
        rintro z (hzP | rfl)
        · exact hP_le_Q hzP
        · exact ht_Q
      refine ⟨hleB, ?_⟩
      -- Show `Q.1 = locSubalgebra B q` (since `Q.1 = locSubalgebra B' q'` and `B'[t] = B[s']` with `t, s' ∈ Q.1ˣ`!):
      let q := (maximalIdeal Q.1).comap (Subalgebra.inclusion hleB).toRingHom
      apply le_antisymm
      · intro z hzQ
        have hz_loc : z ∈ @locSubalgebra C K _ _ _ B'
            ((maximalIdeal Q.1).comap (Subalgebra.inclusion hleB').toRingHom) (Ideal.IsPrime.comap _) := hEq' ▸ hzQ
        obtain ⟨a', b', hb', hze⟩ := hz_loc
        obtain ⟨Fa, hFa⟩ := blowupChartPolyHom_surjective P y x' a'
        obtain ⟨Fb, hFb⟩ := blowupChartPolyHom_surjective P y x' b'
        let Ndeg := max Fa.natDegree Fb.natDegree
        -- Multiply numerator and denominator by `t ^ Ndeg`: `t ^ k * B'_poly(s') ∈ B` for `k ≥ deg`!
        have hpow_mem : ∀ (F : Polynomial P.1) (k : ℕ), F.natDegree ≤ k →
            t ^ k * (blowupChartPolyHom P y x' F).1 ∈ B := fun F k hk => by
          change t ^ k * B'.val (Polynomial.eval₂ (Subalgebra.inclusion (le_blowupChartSubalg P y x')).toRingHom
            ⟨s', div_mem_blowupChartSubalg P y x'⟩ F) ∈ B
          rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum]
          refine B.sum_mem fun i hi => ?_
          have hik : i ≤ k := Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hk
          change t ^ k * ((F.coeff i).1 * s' ^ i) ∈ B
          have hts : t ^ k * ((F.coeff i).1 * s' ^ i) = (F.coeff i).1 * t ^ (k - i) := by
            have h1 : t * s' = 1 := by dsimp only [t, s']; field_simp [hx'1_ne0, hy1_ne0]
            have h2 : t ^ k * s' ^ i = t ^ (k - i) := by
              conv_lhs => rw [← Nat.sub_add_cancel hik, pow_add]
              rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
            calc t ^ k * ((F.coeff i).1 * s' ^ i) = (F.coeff i).1 * (t ^ k * s' ^ i) := by ring
              _ = (F.coeff i).1 * t ^ (k - i) := by rw [h2]
          rw [hts]
          exact B.mul_mem (le_blowupChartSubalg P x' y (F.coeff i).2) (B.pow_mem ht_B (k - i))
        have hnum_B : t ^ Ndeg * a'.1 ∈ B := hFa ▸ hpow_mem Fa Ndeg (le_max_left _ _)
        have hden_B : t ^ Ndeg * b'.1 ∈ B := hFb ▸ hpow_mem Fb Ndeg (le_max_right _ _)
        have hden_not_q : (⟨t ^ Ndeg * b'.1, hden_B⟩ : B) ∉ q := by
          intro hmem
          have ht_unit : IsUnit (⟨t, ht_Q⟩ : Q.1) := by
            refine isUnit_iff_exists_inv.mpr ⟨⟨s', hs'_Q⟩, Subtype.ext ?_⟩
            change t * s' = 1; dsimp only [t, s']; field_simp [hx'1_ne0, hy1_ne0]
          have hpow_unit : IsUnit ((⟨t, ht_Q⟩ : Q.1) ^ Ndeg) := ht_unit.pow Ndeg
          have hEq_el : (⟨t, ht_Q⟩ : Q.1) ^ Ndeg * ⟨b'.1, hleB' b'.2⟩ = ⟨t ^ Ndeg * b'.1, hleB hden_B⟩ :=
            Subtype.ext (by simp)
          have hprod_m : (⟨t, ht_Q⟩ : Q.1) ^ Ndeg * ⟨b'.1, hleB' b'.2⟩ ∈ maximalIdeal Q.1 := by
            rw [hEq_el]; exact hmem
          exact hb' (((IsLocalRing.maximalIdeal.isMaximal Q.1).isPrime).mem_or_mem hprod_m |>.resolve_left
            fun h => (IsLocalRing.mem_maximalIdeal _).mp h hpow_unit)
        refine ⟨⟨t ^ Ndeg * a'.1, hnum_B⟩, ⟨t ^ Ndeg * b'.1, hden_B⟩, hden_not_q, ?_⟩
        have ht0 : t ≠ 0 := div_ne_zero hy1_ne0 hx'1_ne0
        rw [hze]; field_simp [pow_ne_zero Ndeg ht0]
      · rintro z ⟨a, b, hb, rfl⟩
        have hbu : IsUnit (⟨b.1, hleB b.2⟩ : Q.1) := by
          by_contra hnu; exact hb ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨ub, hub⟩ := hbu
        have hbinv : b.1⁻¹ ∈ Q.1 := by
          have h1 : b.1 * (ub⁻¹ : Q.1ˣ).1.1 = 1 :=
            congr_arg (fun w : Q.1 => w.1) (show (⟨b.1, hleB b.2⟩ : Q.1) * (ub⁻¹ : Q.1ˣ).1 = 1 by rw [← hub]; exact Units.mul_inv ub)
          have hb0 : b.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
          have h2 : b.1⁻¹ = (ub⁻¹ : Q.1ˣ).1.1 := by apply mul_left_cancel₀ hb0; rw [mul_inv_cancel₀ hb0, h1]
          exact h2 ▸ (ub⁻¹ : Q.1ˣ).1.2
        rw [div_eq_mul_inv]; exact Q.1.mul_mem (hleB a.2) hbinv
  -- 5. Map each `Q ∈ overP` injectively to a maximal ideal `n_Q` of `A'` with `O_Q ≃ locSubalgebra A' n_Q`!
  let fB : B →ₐ[C] L := (Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hB_le_C₀)
  have hQ_ideal : ∀ Q : {Q // Q ∈ overP},
      ∃ (n : Ideal A') (hn : n.IsMaximal),
        let hQ_C₀ : Q.1.1 ≤ C₀.1 :=
          strictTransform_val S' S hdom C₀ ▸ ((finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).mem_toFinset.mp Q.2).1
        ((Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hQ_C₀)).range =
          @locSubalgebra C L _ _ _ A' n hn.isPrime ∧
        (∀ b : B, (⟨fB b, ⟨b, rfl⟩⟩ : A') ∈ n ↔
          (⟨b.1, (hQ_chart Q.1 Q.2).choose b.2⟩ : Q.1.1) ∈ maximalIdeal Q.1.1) := fun Q =>
    range_residue_eq_locSubalgebra_of_locSubalgebra hB_le_C₀ (hQ_chart Q.1 Q.2).choose
      (strictTransform_val S' S hdom C₀ ▸ ((finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).mem_toFinset.mp Q.2).1)
      Q.1.ev (ProjModel.ClosedPt.ev_eq_zero_iff Q.1) (hQ_chart Q.1 Q.2).choose_spec
  let n_fn : {Q // Q ∈ overP} → Ideal A' := fun Q => (hQ_ideal Q).choose
  have hn_max : ∀ Q : {Q // Q ∈ overP}, (n_fn Q).IsMaximal := fun Q => (hQ_ideal Q).choose_spec.1
  have hn_loc : ∀ Q : {Q // Q ∈ overP},
      let hQ_C₀ : Q.1.1 ≤ C₀.1 :=
        strictTransform_val S' S hdom C₀ ▸ ((finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).mem_toFinset.mp Q.2).1
      ((Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hQ_C₀)).range =
        @locSubalgebra C L _ _ _ A' (n_fn Q) (hn_max Q).isPrime := fun Q => (hQ_ideal Q).choose_spec.2.1
  have hn_iff : ∀ (Q : {Q // Q ∈ overP}) (b : B), (⟨fB b, ⟨b, rfl⟩⟩ : A') ∈ n_fn Q ↔
      (⟨b.1, (hQ_chart Q.1 Q.2).choose b.2⟩ : Q.1.1) ∈ maximalIdeal Q.1.1 := fun Q => (hQ_ideal Q).choose_spec.2.2
  have hn_inj : Function.Injective n_fn := fun Q₁ Q₂ hEq => by
    apply Subtype.ext; apply Subtype.ext
    have h1 := (hQ_chart Q₁.1 Q₁.2).choose_spec
    have h2 := (hQ_chart Q₂.1 Q₂.2).choose_spec
    have hm_eq : (maximalIdeal Q₁.1.1).comap (Subalgebra.inclusion (hQ_chart Q₁.1 Q₁.2).choose).toRingHom =
        (maximalIdeal Q₂.1.1).comap (Subalgebra.inclusion (hQ_chart Q₂.1 Q₂.2).choose).toRingHom := by
      ext b
      change (⟨b.1, (hQ_chart Q₁.1 Q₁.2).choose b.2⟩ : Q₁.1.1) ∈ maximalIdeal Q₁.1.1 ↔
        (⟨b.1, (hQ_chart Q₂.1 Q₂.2).choose b.2⟩ : Q₂.1.1) ∈ maximalIdeal Q₂.1.1
      rw [← hn_iff Q₁ b, ← hn_iff Q₂ b, hEq]
    rw [h1, h2]
    exact locSubalgebra_congr hm_eq
  -- Apply `sum_finrank_loc_subalgQuot_le` to `S_n := overP.attach.image n_fn`!
  let S_n : Finset (Ideal A') := overP.attach.image n_fn
  have hSn_max : ∀ n ∈ S_n, n.IsMaximal := fun n hn => by
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hn; exact hn_max Q
  have hle_intA' : A' ≤ integralClosureC A' := hÃP_eq_intA' ▸ hA'_le_ÃP
  have hfin_intA' : FiniteDimensional C (subalgQuot A' (integralClosureC A') hle_intA') := by
    have := hstrict_A'.1
    exact Module.Finite.equiv (subalgQuotEquivOfEq hA'_le_ÃP hle_intA' hÃP_eq_intA')
  have hCRT := sum_finrank_loc_subalgQuot_le hle_intA' hfin_intA' S_n hSn_max
  have hfinrank_eq : Module.finrank C (subalgQuot A' (integralClosureC A') hle_intA') =
      Module.finrank C (subalgQuot A' Ã_P hA'_le_ÃP) :=
    LinearEquiv.finrank_eq (subalgQuotEquivOfEq hle_intA' hA'_le_ÃP hÃP_eq_intA'.symm)
  rw [hfinrank_eq] at hCRT
  -- Match each term `deltaLocal S' C_st Q.1` with the corresponding term of `hCRT`:
  have hsum_match : ∑ Q ∈ overP.attach,
      deltaLocal S' C_st Q.1 ((finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).mem_toFinset.mp Q.2).1 =
      ∑ n ∈ S_n.attach,
        Module.finrank C (subalgQuot (@locSubalgebra C L _ _ _ A' n.1 (hSn_max n.1 n.2).isPrime)
          (integralClosureC (@locSubalgebra C L _ _ _ A' n.1 (hSn_max n.1 n.2).isPrime))
          (fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : @locSubalgebra C L _ _ _ A' n.1 (hSn_max n.1 n.2).isPrime)))) := by
    refine Finset.sum_bij (fun Q _ => ⟨n_fn Q, Finset.mem_image_of_mem n_fn (Finset.mem_attach _ _)⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun Q₁ _ Q₂ _ hEq => hn_inj (congr_arg Subtype.val hEq))
      (fun n _ => by
        obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.mp n.2
        exact ⟨Q, hQ, Subtype.ext hQeq⟩)
      (fun Q _ => deltaLocal_eq_finrank_of_range_eq S' C_st Q.1 _ (strictTransform_val S' S hdom C₀) _ _ (hn_loc Q))
  rw [hsum_match]
  exact lt_of_le_of_lt hCRT hstrict_A'.2

/-- Consequently, `deltaLocal S C₀ P hP = 0` implies `multAt P.1 (localEq S P C₀) = 1`! -/
lemma multAt_eq_one_of_deltaLocal_eq_zero (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀) (hd0 : deltaLocal S C₀ P hP = 0) :
    multAt P.1 (localEq S P C₀) = 1 := by
  have hpos : 1 ≤ multAt P.1 (localEq S P C₀) := by
    have hm : localEq S P C₀ ∈ maximalIdeal P.1 :=
      IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P C₀ hP ▸ (primeDiv_comap_height_one S P C₀ hP).1).ne_top
        (Ideal.subset_span rfl)
    exact (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S P C₀)).mpr hm
  by_contra hne1
  have hm2 : 2 ≤ multAt P.1 (localEq S P C₀) := by omega
  have hlt := deltaLocal_blowup_sum_lt S C₀ P hP hm2
  rw [hd0] at hlt
  exact Nat.not_lt_zero _ hlt

/-- Helper: any closed point `Q` of `blowupPoint S P` off `excDiv S P` maps away from `P`. -/
private lemma blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (Q : (blowupPoint S P).toProjModel.ClosedPt)
    (hnot : ¬ Q.onDiv (excDiv S P)) :
    mapClosedPt (blowupPoint_dominates S P) Q ≠ P := fun hmap => by
  have hP_le : P.1 ≤ Q.1 := by
    have h := mapClosedPt_le (blowupPoint_dominates S P) Q; rwa [congr_arg Subtype.val hmap] at h
  have hdomPQ : ProjModel.IsDominatedBy P.1 Q.1 := ProjModel.ClosedPt.isDominatedBy_of_closedPt P Q hP_le
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  obtain ⟨k, m', hm', hQ_eq⟩ := Q.2
  have hk_le : (blowupPointModel S P).affineChart k ≤ Q.1 :=
    hQ_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
  obtain ⟨_, hQ_loc⟩ := Q.eq_locSubalgebra_of_le k hk_le
  rcases blowupPointModel_over_P_eq_chart_loc S P hmax Q.1 hdomPQ k hk_le hQ_loc with
    ⟨_, hu_in, hEq⟩ | ⟨_, hv_in, hEq⟩
  · apply hnot; change Q.1 ≤ (excDiv S P).1; rw [excDiv_val_eq_excDVR S P hmax, hEq]
    rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h), rfl⟩
  · apply hnot; have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rw [hmax, Set.pair_comm]
    change Q.1 ≤ (excDiv S P).1; rw [excDiv_val_eq_excDVR S P hmax', hEq]
    rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h), rfl⟩

/-- Helper: if `mapClosedPt (blowupPoint_dominates S P) Q ≠ P`, then `Q.1 = (mapClosedPt ... Q).1`. -/
private lemma blowupPoint_off_pt_eq (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    (Q : (blowupPoint S P).toProjModel.ClosedPt)
    (hne : mapClosedPt (blowupPoint_dominates S P) Q ≠ P) :
    Q.1 = (mapClosedPt (blowupPoint_dominates S P) Q).1 :=
  (blowupPoint_iso_off_pt S P (mapClosedPt (blowupPoint_dominates S P) Q) hne).1 Q
    (mapClosedPt_le (blowupPoint_dominates S P) Q)

/-- Helper: every `R ≠ P` on `S` has a preimage `Q` on `blowupPoint S P` with `Q.1 = R.1`. -/
private lemma blowupPoint_off_pt_exists (S : SmoothProjSurface C K) (P R : S.toProjModel.ClosedPt)
    (hne : R ≠ P) :
    ∃ Q : (blowupPoint S P).toProjModel.ClosedPt,
      mapClosedPt (blowupPoint_dominates S P) Q = R ∧ Q.1 = R.1 := by
  obtain ⟨Q, hQ1⟩ := (blowupPoint_iso_off_pt S P R hne).2
  exact ⟨Q, mapClosedPt_eq_of_le (blowupPoint_dominates S P) (hQ1 ▸ le_rfl), hQ1⟩

/-- **Strict Global Delta Drop**: Blowing up ANY singular point `P` of `C₀` strictly decreases
`totalDelta S C₀`! -/
theorem totalDelta_blowup_lt (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀)
    (hm2 : 2 ≤ multAt P.1 (localEq S P C₀)) :
    totalDelta (blowupPoint S P) (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) C₀) <
      totalDelta S C₀ := by
  classical
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let C_st := strictTransform S' S hdom C₀
  let E := excDiv S P
  let overP := (finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).toFinset
  let singS := insert P (finite_singular_pts S C₀).toFinset
  let singS' := (finite_singular_pts S' C_st).toFinset
  -- Build a common finite set `T'` covering `singS' ∪ overP` and all off-`P` preimages of `singS \ {P}`:
  let offP_lift : Finset S'.toProjModel.ClosedPt :=
    (singS.erase P).attach.image fun R =>
      (blowupPoint_off_pt_exists S P R.1 (Finset.mem_erase.mp R.2).1).choose
  let T' : Finset S'.toProjModel.ClosedPt := singS' ∪ overP ∪ offP_lift
  have hT'_sub : ∀ Q : S'.toProjModel.ClosedPt, (hQ : Q.onDiv C_st) → deltaLocal S' C_st Q hQ ≠ 0 → Q ∈ T' :=
    fun Q hQ hd => Finset.mem_union_left _ (Finset.mem_union_left _
      ((finite_singular_pts S' C_st).mem_toFinset.mpr ⟨hQ, hd⟩))
  rw [totalDelta_eq_sum_of_subset S' C_st T' hT'_sub]
  rw [totalDelta_eq_sum_of_subset S C₀ singS (fun R hR hd =>
    Finset.mem_insert_of_mem ((finite_singular_pts S C₀).mem_toFinset.mpr ⟨hR, hd⟩))]
  -- Split `T'` into `T'_on := T'.filter (·.onDiv E)` and `T'_off := T'.filter (¬ ·.onDiv E)`:
  rw [← Finset.sum_filter_add_sum_filter_not T' (fun Q : S'.toProjModel.ClosedPt => Q.onDiv E)]
  rw [← Finset.add_sum_erase singS _ (Finset.mem_insert_self P _), dite_eq_left hP]
  -- Part 1: sum over `T'.filter (·.onDiv E)` equals `∑ Q ∈ overP.attach, deltaLocal S' C_st Q < deltaLocal S C₀ P`!
  have hpart1 : (∑ Q ∈ T'.filter (fun Q : S'.toProjModel.ClosedPt => Q.onDiv E),
      if hQ : Q.onDiv C_st then deltaLocal S' C_st Q hQ else 0) < deltaLocal S C₀ P hP := by
    have hEq1 : (∑ Q ∈ T'.filter (fun Q : S'.toProjModel.ClosedPt => Q.onDiv E),
        if hQ : Q.onDiv C_st then deltaLocal S' C_st Q hQ else 0) =
        ∑ Q ∈ overP.attach,
          deltaLocal S' C_st Q.1 ((finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).mem_toFinset.mp Q.2).1 := by
      rw [← Finset.sum_subset (show overP ⊆ T'.filter (fun Q => Q.onDiv E) from fun Q hQ =>
        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hQ),
          ((finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).mem_toFinset.mp hQ).2⟩)
        (fun Q hQ hnot => by
          split_ifs with hQC_st
          · exact absurd ((finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).mem_toFinset.mpr
              ⟨hQC_st, (Finset.mem_filter.mp hQ).2⟩) hnot
          · rfl)]
      rw [← Finset.sum_attach overP]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [dite_eq_left ((finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).mem_toFinset.mp Q.2).1]
    rw [hEq1]
    exact deltaLocal_blowup_sum_lt S C₀ P hP hm2
  -- Part 2: sum over `T'.filter (¬ ·.onDiv E)` equals `∑ R ∈ singS.erase P, ...`!
  have hpart2 : (∑ Q ∈ T'.filter (fun Q : S'.toProjModel.ClosedPt => ¬ Q.onDiv E),
      if hQ : Q.onDiv C_st then deltaLocal S' C_st Q hQ else 0) =
      ∑ R ∈ singS.erase P, if hR : R.onDiv C₀ then deltaLocal S C₀ R hR else 0 := by
    have hbi : (∑ Q ∈ (T'.filter (fun Q => ¬ Q.onDiv E)).filter (fun Q => mapClosedPt hdom Q ∈ singS.erase P),
        if hQ : Q.onDiv C_st then deltaLocal S' C_st Q hQ else 0) =
        ∑ R ∈ singS.erase P, if hR : R.onDiv C₀ then deltaLocal S C₀ R hR else 0 := by
      refine Finset.sum_bij (fun Q _ => mapClosedPt hdom Q)
        (fun Q hQ => (Finset.mem_filter.mp hQ).2)
        (fun Q₁ hQ₁ Q₂ hQ₂ hEq => by
          have hne : mapClosedPt hdom Q₁ ≠ P := (Finset.mem_erase.mp (Finset.mem_filter.mp hQ₁).2).1
          exact Subtype.ext ((blowupPoint_off_pt_eq S P Q₁ hne).trans
            (by rw [hEq]; exact (blowupPoint_off_pt_eq S P Q₂ (hEq ▸ hne)).symm)))
        (fun R hR => by
          have hne : R ≠ P := (Finset.mem_erase.mp hR).1
          let Q := (blowupPoint_off_pt_exists S P R hne).choose
          have hQ_map : mapClosedPt hdom Q = R := (blowupPoint_off_pt_exists S P R hne).choose_spec.1
          have hQ_notE : ¬ Q.onDiv E := fun hQE => hne (hQ_map.symm.trans (mapClosedPt_eq_of_onDiv_excDiv S P Q hQE))
          have hQ_mem : Q ∈ offP_lift := Finset.mem_image.mpr ⟨⟨R, hR⟩, Finset.mem_attach _ _, rfl⟩
          exact ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hQ_mem, hQ_notE⟩,
            hQ_map ▸ hR⟩, hQ_map⟩)
        (fun Q hQ => by
          have hne : mapClosedPt hdom Q ≠ P := (Finset.mem_erase.mp (Finset.mem_filter.mp hQ).2).1
          have hQ1 : Q.1 = (mapClosedPt hdom Q).1 := blowupPoint_off_pt_eq S P Q hne
          have hC_st1 : C_st.1 = C₀.1 := strictTransform_val S' S hdom C₀
          have hiff_on : Q.onDiv C_st ↔ (mapClosedPt hdom Q).onDiv C₀ := by
            change Q.1 ≤ C_st.1 ↔ (mapClosedPt hdom Q).1 ≤ C₀.1; rw [hQ1, hC_st1]
          by_cases hQC_st : Q.onDiv C_st
          · rw [dite_eq_left hQC_st, dite_eq_left (hiff_on.mp hQC_st)]
            exact deltaLocal_congr_subalg hQC_st (hiff_on.mp hQC_st) hC_st1 hQ1
          · rw [dite_eq_right hQC_st, dite_eq_right (fun h => hQC_st (hiff_on.mpr h))])
    rw [← hbi]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun Q hQ hnot => ?_
    have hnotE : ¬ Q.onDiv E := (Finset.mem_filter.mp hQ).2
    split_ifs with hQC_st
    · by_contra hd_ne0
      have hne : mapClosedPt hdom Q ≠ P := blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv S P Q hnotE
      have hQ1 : Q.1 = (mapClosedPt hdom Q).1 := blowupPoint_off_pt_eq S P Q hne
      have hC_st1 : C_st.1 = C₀.1 := strictTransform_val S' S hdom C₀
      have hRon : (mapClosedPt hdom Q).onDiv C₀ := by change (mapClosedPt hdom Q).1 ≤ C₀.1; rw [← hQ1, ← hC_st1]; exact hQC_st
      have hdR_ne0 : deltaLocal S C₀ (mapClosedPt hdom Q) hRon ≠ 0 := by
        rw [← deltaLocal_congr_subalg hQC_st hRon hC_st1 hQ1]; exact hd_ne0
      have hR_in : mapClosedPt hdom Q ∈ singS.erase P :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem ((finite_singular_pts S C₀).mem_toFinset.mpr ⟨hRon, hdR_ne0⟩)⟩
      exact hnot (Finset.mem_filter.mpr ⟨hQ, hR_in⟩)
    · rfl
  omega

end CurveDelta

/-! ## Section 3: Phase (a) — Embedded Smoothness & General Adjunction Bound -/

section EmbeddedSmoothness

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- Standalone helper for `excDiv_isSmoothCurve`: a regular parameter `w'` of `Q.1` with
`ordVal E w' = 1` forces `multAt Q.1 (localEq S' Q E) = 1`. -/
private lemma multAt_eq_one_of_ordVal_param (S' : SmoothProjSurface C K)
    (E : S'.toProjModel.PrimeDiv) (Q : S'.toProjModel.ClosedPt) (hQE : Q.onDiv E)
    (w' t : Q.1) (hmaxQ : maximalIdeal Q.1 = Ideal.span ({w', t} : Set Q.1))
    (hw'_ne0 : w'.1 ≠ 0) (hord_w : S'.ordVal E w'.1 = 1) :
    multAt Q.1 (localEq S' Q E) = 1 := by
  have hw_E : w' ∈ Ideal.span ({localEq S' Q E} : Set Q.1) := by
    rw [← localEq_span_of_onDiv S' Q E hQE]
    exact ((dvrOrd_pos_iff E.1 hw'_ne0).mp (by change 0 < S'.ordVal E w'.1; rw [hord_w]; omega)).2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hw_E
  have hu_pos : 1 ≤ multAt Q.1 (localEq S' Q E) :=
    (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S' Q E)).mpr
      (IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S' Q E hQE ▸ (primeDiv_comap_height_one S' Q E hQE).1).ne_top
        (Ideal.subset_span rfl))
  have hu_le1 : multAt Q.1 (localEq S' Q E) ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ multAt Q.1 (localEq S' Q E) := by omega
    have hu_m2 : localEq S' Q E ∈ maximalIdeal Q.1 ^ 2 :=
      (Ideal.pow_le_pow_right hge2) (mem_pow_multAt (localEq_ne_zero S' Q E))
    have hw_m2 : w' ∈ maximalIdeal Q.1 ^ 2 := by
      rw [hr]; exact Ideal.mul_mem_right r _ hu_m2
    have h1Q : (1 : Q.1) ∉ maximalIdeal Q.1 := fun h1 =>
      (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact linear_combo_notMem_sq hmaxQ (a := 1) (b := 0) (Or.inl h1Q) (by simpa using hw_m2)
  omega

/-- Every exceptional divisor `excDiv S P` of a point blowup is a smooth curve! -/
theorem excDiv_isSmoothCurve (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt) :
    IsSmoothCurve (blowupPoint S P) (excDiv S P) := by
  intro Q hQE
  have hmapP : mapClosedPt (blowupPoint_dominates S P) Q = P := mapClosedPt_eq_of_onDiv_excDiv S P Q hQE
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have hu_ne0 : u ≠ 0 := (param_left_multAt_one hmax).1
  have hv_ne0 : v ≠ 0 := (param_left_multAt_one (by rw [hmax, Set.pair_comm])).1
  have hord_u : (blowupPoint S P).ordVal (excDiv S P) u.1 = 1 := by
    rw [ordVal_excDiv_eq_multAt S P hu_ne0, (param_left_multAt_one hmax).2]; norm_cast
  have hord_v : (blowupPoint S P).ordVal (excDiv S P) v.1 = 1 := by
    rw [ordVal_excDiv_eq_multAt S P hv_ne0, (param_left_multAt_one (by rw [hmax, Set.pair_comm])).2]; norm_cast
  rcases blowupPoint_closedPt_over_params S P hmax Q hmapP with
    ⟨c, hP_Q, ht, hmaxQ⟩ | ⟨c, hP_Q, ht, hmaxQ⟩
  · have h1 := multAt_eq_one_of_ordVal_param (blowupPoint S P) (excDiv S P) Q hQE
      ⟨u.1, hP_Q u.2⟩ (⟨v.1 / u.1, ht⟩ - algebraMap C Q.1 c)
    exact h1 hmaxQ (fun h0 => hu_ne0 (Subtype.ext h0)) hord_u
  · have h1 := multAt_eq_one_of_ordVal_param (blowupPoint S P) (excDiv S P) Q hQE
      ⟨v.1, hP_Q v.2⟩ (⟨u.1 / v.1, ht⟩ - algebraMap C Q.1 c)
    exact h1 hmaxQ (fun h0 => hv_ne0 (Subtype.ext h0)) hord_v

/-- The strict transform of a smooth curve under ANY point blowup remains smooth! -/
theorem strictTransform_isSmoothCurve_of_isSmoothCurve (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (C₀ : S.toProjModel.PrimeDiv)
    (hsmooth : IsSmoothCurve S C₀) :
    IsSmoothCurve (blowupPoint S P)
      (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) C₀) := by
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let C_st := strictTransform S' S hdom C₀
  let E := excDiv S P
  intro Q hQC_st
  by_cases hQE : Q.onDiv E
  · -- `Q ∈ C_st ∩ E`: since `C₀` is smooth, `P.onDiv C₀` and `C_st · E = mult_P(C₀) = 1`, so `localInter Q C_st E = 1`!
    have hP_on : P.onDiv C₀ := by
      by_contra hnot
      exact strictTransform_disjoint_excDiv_of_not_onDiv S P hnot Q ⟨hQC_st, hQE⟩
    have hm1 : multAt P.1 (localEq S P C₀) = 1 := hsmooth P hP_on
    have hinter1 : primeInterDistinct S' C_st E = 1 := by
      have h := inter_strictTransform_excDiv S P C₀
      rw [inter_single_single S' C_st E, one_mul, one_mul,
        primeInter_of_ne S' (strictTransform_ne_excDiv S P C₀), hm1] at h
      exact_mod_cast h
    have hloc_le : localInter S' Q C_st E ≤ 1 := by
      rw [← hinter1]
      unfold primeInterDistinct
      rw [dite_eq_right (strictTransform_ne_excDiv S P C₀)]
      exact Finset.single_le_sum (f := fun R => localInter S' R C_st E) (fun _ _ => Nat.zero_le _)
        ((finite_common_closedPt S' (strictTransform_ne_excDiv S P C₀)).mem_toFinset.mpr ⟨hQC_st, hQE⟩)
    have hloc_pos : 1 ≤ localInter S' Q C_st E :=
      (localInter_pos_iff S' Q (strictTransform_ne_excDiv S P C₀)).mpr ⟨hQC_st, hQE⟩
    have hloc_eq1 : localInter S' Q C_st E = 1 := by omega
    have hspan_max : maximalIdeal Q.1 = Ideal.span ({localEq S' Q C_st, localEq S' Q E} : Set Q.1) := by
      let I := Ideal.span ({localEq S' Q C_st, localEq S' Q E} : Set Q.1)
      have hlen_ne : Module.length Q.1 (Q.1 ⧸ I) ≠ ⊤ :=
        LocalSurface2D7000.length_quotient_span_pair_ne_top (localEq_ne_zero S' Q C_st)
          (localEq_coprime_of_ne S' Q (strictTransform_ne_excDiv S P C₀))
      have hlen1 : Module.length Q.1 (Q.1 ⧸ I) = 1 := by
        have h1 : (Module.length Q.1 (Q.1 ⧸ I)).toNat = 1 := hloc_eq1
        rw [← ENat.natCast_toNat hlen_ne, h1]; rfl
      have hsimple : IsSimpleModule Q.1 (Q.1 ⧸ I) := Module.length_eq_one_iff.mp hlen1
      have hI_max : I.IsMaximal := ideal_isMaximal_of_isSimpleModule_quot hsimple
      exact (IsLocalRing.eq_maximalIdeal hI_max).symm
    exact (param_left_multAt_one hspan_max).2
  · -- Off `E`, `Q.1 = (mapClosedPt hdom Q).1` and `C_st.1 = C₀.1`, so `deltaLocal = 0`, hence `multAt = 1`!
    have hne : mapClosedPt hdom Q ≠ P := blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv S P Q hQE
    have hQ1 : Q.1 = (mapClosedPt hdom Q).1 := blowupPoint_off_pt_eq S P Q hne
    have hC_st1 : C_st.1 = C₀.1 := strictTransform_val S' S hdom C₀
    have hRon : (mapClosedPt hdom Q).onDiv C₀ := by
      change (mapClosedPt hdom Q).1 ≤ C₀.1; rw [← hQ1, ← hC_st1]; exact hQC_st
    have hd0 : deltaLocal S' C_st Q hQC_st = 0 := by
      rw [deltaLocal_congr_subalg hQC_st hRon hC_st1 hQ1]
      exact deltaLocal_eq_zero_of_multAt_one S C₀ _ hRon (hsmooth _ hRon)
    exact multAt_eq_one_of_deltaLocal_eq_zero S' C_st Q hQC_st hd0

/-- **Phase (a) for a Single Curve (with Contracted-Divisor Tracking)**:
Any prime divisor `C₀` on a smooth projective surface `S` becomes smooth after a finite sequence
of point blowups, with every exceptional divisor smooth and every previously smooth divisor
staying smooth! -/
theorem exists_smooth_curve_resolution (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv) :
    ∃ (S' : SmoothProjSurface C K) (hdom : Dominates S'.toProjModel S.toProjModel)
      (E_all : Finset S'.toProjModel.PrimeDiv),
      IsSmoothCurve S' (strictTransform S' S hdom C₀) ∧
      (∀ E ∈ E_all, IsSmoothCurve S' E) ∧
      (∀ D : S'.toProjModel.PrimeDiv, (∀ C : S.toProjModel.PrimeDiv, D.1 ≠ C.1) → D ∈ E_all) ∧
      (∀ C : S.toProjModel.PrimeDiv, IsSmoothCurve S C → IsSmoothCurve S' (strictTransform S' S hdom C)) := by
  classical
  suffices ∀ (n : ℕ) (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv),
      totalDelta S C₀ ≤ n →
      ∃ (S' : SmoothProjSurface C K) (hdom : Dominates S'.toProjModel S.toProjModel)
        (E_all : Finset S'.toProjModel.PrimeDiv),
        IsSmoothCurve S' (strictTransform S' S hdom C₀) ∧
        (∀ E ∈ E_all, IsSmoothCurve S' E) ∧
        (∀ D : S'.toProjModel.PrimeDiv, (∀ C : S.toProjModel.PrimeDiv, D.1 ≠ C.1) → D ∈ E_all) ∧
        (∀ C : S.toProjModel.PrimeDiv, IsSmoothCurve S C → IsSmoothCurve S' (strictTransform S' S hdom C)) by
    exact this (totalDelta S C₀) S C₀ le_rfl
  intro n
  induction n with
  | zero =>
    intro S C₀ h0
    refine ⟨S, Dominates.refl S.toProjModel, ∅, ?_, fun _ h => absurd h (Finset.notMem_empty _),
      fun D hD => absurd rfl (hD D), fun C hsm => by
        have hEq : strictTransform S S (Dominates.refl S.toProjModel) C = C :=
          Subtype.ext (strictTransform_val S S (Dominates.refl S.toProjModel) C)
        rwa [hEq]⟩
    have hEq : strictTransform S S (Dominates.refl S.toProjModel) C₀ = C₀ :=
      Subtype.ext (strictTransform_val S S (Dominates.refl S.toProjModel) C₀)
    rw [hEq]
    intro P hP
    apply multAt_eq_one_of_deltaLocal_eq_zero S C₀ P hP
    by_contra hd_ne0
    have hmem : P ∈ (finite_singular_pts S C₀).toFinset :=
      (finite_singular_pts S C₀).mem_toFinset.mpr ⟨hP, hd_ne0⟩
    have hle : deltaLocal S C₀ P hP ≤ totalDelta S C₀ := by
      unfold totalDelta
      have hterm := Finset.single_le_sum
        (f := fun Q : S.toProjModel.ClosedPt => if hQ : Q.onDiv C₀ then deltaLocal S C₀ Q hQ else 0)
        (fun _ _ => Nat.zero_le _) hmem
      rwa [dite_eq_left hP] at hterm
    omega
  | succ k ih =>
    intro S C₀ hle
    by_cases hsm : IsSmoothCurve S C₀
    · refine ⟨S, Dominates.refl S.toProjModel, ∅, ?_, fun _ h => absurd h (Finset.notMem_empty _),
        fun D hD => absurd rfl (hD D), fun C hC => by
          have hEq : strictTransform S S (Dominates.refl S.toProjModel) C = C :=
            Subtype.ext (strictTransform_val S S (Dominates.refl S.toProjModel) C)
          rwa [hEq]⟩
      have hEq : strictTransform S S (Dominates.refl S.toProjModel) C₀ = C₀ :=
        Subtype.ext (strictTransform_val S S (Dominates.refl S.toProjModel) C₀)
      rwa [hEq]
    · -- Pick a singular point `P` on `C₀` (`multAt ≥ 2`), blow up `P`, and apply IH!
      have hex_sing : ∃ (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀), 2 ≤ multAt P.1 (localEq S P C₀) := by
        unfold IsSmoothCurve at hsm
        push Not at hsm
        obtain ⟨P, hP, hne1⟩ := hsm
        have hpos : 1 ≤ multAt P.1 (localEq S P C₀) :=
          (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S P C₀)).mpr
            (IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P C₀ hP ▸ (primeDiv_comap_height_one S P C₀ hP).1).ne_top
              (Ideal.subset_span rfl))
        exact ⟨P, hP, by omega⟩
      obtain ⟨P, hP, hm2⟩ := hex_sing
      let S₁ := blowupPoint S P
      let hdom₁ := blowupPoint_dominates S P
      let C₁ := strictTransform S₁ S hdom₁ C₀
      have hdrop : totalDelta S₁ C₁ ≤ k := by
        have hlt := totalDelta_blowup_lt S C₀ P hP hm2
        dsimp only [S₁, C₁]
        omega
      obtain ⟨S', hdom₂, E₂, hsmC', hsmE₂, hcontr₂, hpres₂⟩ := ih S₁ C₁ hdrop
      let hdom : Dominates S'.toProjModel S.toProjModel := Dominates.trans hdom₂ hdom₁
      let E₁' := strictTransform S' S₁ hdom₂ (excDiv S P)
      refine ⟨S', hdom, insert E₁' E₂, ?_, ?_, ?_, ?_⟩
      · have hEq : strictTransform S' S hdom C₀ = strictTransform S' S₁ hdom₂ C₁ :=
          Subtype.ext ((strictTransform_val S' S hdom C₀).trans
            ((strictTransform_val S₁ S hdom₁ C₀).symm.trans (strictTransform_val S' S₁ hdom₂ C₁).symm))
        rwa [hEq]
      · intro E hE
        rcases Finset.mem_insert.mp hE with rfl | hE₂
        · exact hpres₂ (excDiv S P) (excDiv_isSmoothCurve S P)
        · exact hsmE₂ E hE₂
      · intro D hD
        by_cases hex1 : ∃ C₁' : S₁.toProjModel.PrimeDiv, D.1 = C₁'.1
        · obtain ⟨C₁', hDC₁⟩ := hex1
          have hC₁_eq : C₁' = excDiv S P := by
            by_contra hneE
            obtain ⟨C, hC⟩ := exists_strictTransform_preimage_of_ne_excDiv S P hneE
            exact hD C (hDC₁.trans (by rw [← hC]; exact strictTransform_val S₁ S hdom₁ C))
          have hDE : D = E₁' := Subtype.ext (hDC₁.trans (by rw [hC₁_eq]; exact (strictTransform_val S' S₁ hdom₂ _).symm))
          rw [hDE]; exact Finset.mem_insert_self _ _
        · push Not at hex1
          exact Finset.mem_insert_of_mem (hcontr₂ D hex1)
      · intro C hsmC
        have hEq : strictTransform S' S hdom C = strictTransform S' S₁ hdom₂ (strictTransform S₁ S hdom₁ C) :=
          Subtype.ext ((strictTransform_val S' S hdom C).trans
            ((strictTransform_val S₁ S hdom₁ C).symm.trans (strictTransform_val S' S₁ hdom₂ _).symm))
        rw [hEq]
        exact hpres₂ _ (strictTransform_isSmoothCurve_of_isSmoothCurve S P C hsmC)

/-- **General Adjunction Lower Bound (Smooth OR Singular Prime Divisors!)**:
For EVERY prime divisor `C₀` on EVERY smooth projective surface `S` over `K / K0Field C`,
`-2 ≤ (K_S + C₀) · C₀`! -/
theorem general_adjunction_ge_neg_two
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
    (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv) :
    -2 ≤ inter S (canonicalDiv S + Finsupp.single C₀ 1) (Finsupp.single C₀ 1) := by
  classical
  suffices ∀ (n : ℕ) (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv),
      totalDelta S C₀ ≤ n →
      -2 ≤ inter S (canonicalDiv S + Finsupp.single C₀ 1) (Finsupp.single C₀ 1) by
    exact this (totalDelta S C₀) S C₀ le_rfl
  intro n
  induction n with
  | zero =>
    intro S C₀ h0
    have hsm : IsSmoothCurve S C₀ := fun P hP => by
      apply multAt_eq_one_of_deltaLocal_eq_zero S C₀ P hP
      by_contra hd_ne0
      have hmem : P ∈ (finite_singular_pts S C₀).toFinset :=
        (finite_singular_pts S C₀).mem_toFinset.mpr ⟨hP, hd_ne0⟩
      have hle : deltaLocal S C₀ P hP ≤ totalDelta S C₀ := by
        unfold totalDelta
        have hterm := Finset.single_le_sum
          (f := fun Q : S.toProjModel.ClosedPt => if hQ : Q.onDiv C₀ then deltaLocal S C₀ Q hQ else 0)
          (fun _ _ => Nat.zero_le _) hmem
        rwa [dite_eq_left hP] at hterm
      omega
    exact smooth_adjunction_ge_neg_two S C₀ hsm
  | succ k ih =>
    intro S C₀ hle
    by_cases hsm : IsSmoothCurve S C₀
    · exact smooth_adjunction_ge_neg_two S C₀ hsm
    · unfold IsSmoothCurve at hsm; push Not at hsm
      obtain ⟨P, hP, hne1⟩ := hsm
      have hpos : 1 ≤ multAt P.1 (localEq S P C₀) :=
        (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S P C₀)).mpr
          (IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P C₀ hP ▸ (primeDiv_comap_height_one S P C₀ hP).1).ne_top
            (Ideal.subset_span rfl))
      have hm2 : 2 ≤ multAt P.1 (localEq S P C₀) := by omega
      have hdrop_delta : totalDelta (blowupPoint S P)
          (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) C₀) ≤ k := by
        have := totalDelta_blowup_lt S C₀ P hP hm2; omega
      have hih := ih (blowupPoint S P) _ hdrop_delta
      have hdrop_adj := blowup_adjunction_drop S P C₀
      have hm_nn : (0 : ℤ) ≤ (multAt P.1 (localEq S P C₀) : ℤ) * ((multAt P.1 (localEq S P C₀) : ℤ) - 1) := by
        have : (1 : ℤ) ≤ (multAt P.1 (localEq S P C₀) : ℤ) := by exact_mod_cast hpos
        nlinarith
      linarith

/-- **Phase (a) for a Finite Curve System `Γ`**:
After finitely many point blowups, every curve in the total transform `Γ₁` (strict transforms of
`Γ` plus all contracted divisors) is smooth! -/
theorem exists_smooth_system_resolution (S : SmoothProjSurface C K)
    (Γ : Finset S.toProjModel.PrimeDiv) :
    ∃ (S₁ : SmoothProjSurface C K) (hdom : Dominates S₁.toProjModel S.toProjModel)
      (Γ₁ : Finset S₁.toProjModel.PrimeDiv),
      (∀ C ∈ Γ, strictTransform S₁ S hdom C ∈ Γ₁) ∧
      (∀ D : S₁.toProjModel.PrimeDiv, (∀ C : S.toProjModel.PrimeDiv, D.1 ≠ C.1) → D ∈ Γ₁) ∧
      (∀ C ∈ Γ₁, IsSmoothCurve S₁ C) := by
  classical
  suffices ∀ (n : ℕ) (S : SmoothProjSurface C K) (Γ : Finset S.toProjModel.PrimeDiv),
      (Γ.filter fun C => ¬ IsSmoothCurve S C).card ≤ n →
      ∃ (S₁ : SmoothProjSurface C K) (hdom : Dominates S₁.toProjModel S.toProjModel)
        (Γ₁ : Finset S₁.toProjModel.PrimeDiv),
        (∀ C ∈ Γ, strictTransform S₁ S hdom C ∈ Γ₁) ∧
        (∀ D : S₁.toProjModel.PrimeDiv, (∀ C : S.toProjModel.PrimeDiv, D.1 ≠ C.1) → D ∈ Γ₁) ∧
        (∀ C ∈ Γ₁, IsSmoothCurve S₁ C) by
    exact this _ S Γ le_rfl
  intro n
  induction n with
  | zero =>
    intro S Γ h0
    have hsm : ∀ C ∈ Γ, IsSmoothCurve S C := fun C hC => by
      by_contra hnsm
      have hpos : 0 < (Γ.filter fun C => ¬ IsSmoothCurve S C).card :=
        Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hnsm⟩⟩
      omega
    refine ⟨S, Dominates.refl S.toProjModel, Γ, ?_, fun D hD => absurd rfl (hD D), hsm⟩
    intro C hC
    have hEq : strictTransform S S (Dominates.refl S.toProjModel) C = C :=
      Subtype.ext (strictTransform_val S S (Dominates.refl S.toProjModel) C)
    rwa [hEq]
  | succ k ih =>
    intro S Γ hle
    by_cases hbad : (Γ.filter fun C => ¬ IsSmoothCurve S C).Nonempty
    · obtain ⟨C₀, hC₀_filt⟩ := hbad
      have hC₀_Γ : C₀ ∈ Γ := (Finset.mem_filter.mp hC₀_filt).1
      have hC₀_nsm : ¬ IsSmoothCurve S C₀ := (Finset.mem_filter.mp hC₀_filt).2
      obtain ⟨S', hdom', E_all, hsmC₀', hsmE', hcontr', hpres'⟩ := exists_smooth_curve_resolution S C₀
      let Γ' : Finset S'.toProjModel.PrimeDiv := Γ.image (strictTransform S' S hdom') ∪ E_all
      -- Count of non-smooth curves in `Γ'` is `≤ (Γ.filter ¬ smooth).card - 1 ≤ k`!
      have hcard_le : (Γ'.filter fun C => ¬ IsSmoothCurve S' C).card ≤ k := by
        have hsub : (Γ'.filter fun C => ¬ IsSmoothCurve S' C) ⊆
            ((Γ.filter fun C => ¬ IsSmoothCurve S C).erase C₀).image (strictTransform S' S hdom') := by
          intro D hD
          obtain ⟨hD_Γ', hD_nsm⟩ := Finset.mem_filter.mp hD
          rcases Finset.mem_union.mp hD_Γ' with hD_im | hD_E
          · obtain ⟨C, hC_Γ, rfl⟩ := Finset.mem_image.mp hD_im
            have hC_ne : C ≠ C₀ := fun hEq => hD_nsm (hEq ▸ hsmC₀')
            have hC_nsm : ¬ IsSmoothCurve S C := fun hsmC => hD_nsm (hpres' C hsmC)
            exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hC_ne, Finset.mem_filter.mpr ⟨hC_Γ, hC_nsm⟩⟩)
          · exact absurd (hsmE' D hD_E) hD_nsm
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_image_le (s := (Γ.filter fun C => ¬ IsSmoothCurve S C).erase C₀)
          (f := strictTransform S' S hdom')
        have h3 := Finset.card_erase_of_mem hC₀_filt
        omega
      obtain ⟨S₁, hdom₂, Γ₁, hst₂, hcontr₂, hsm₁⟩ := ih S' Γ' hcard_le
      let hdom : Dominates S₁.toProjModel S.toProjModel := Dominates.trans hdom₂ hdom'
      refine ⟨S₁, hdom, Γ₁, ?_, ?_, hsm₁⟩
      · intro C hC
        have hEq : strictTransform S₁ S hdom C = strictTransform S₁ S' hdom₂ (strictTransform S' S hdom' C) :=
          Subtype.ext ((strictTransform_val S₁ S hdom C).trans
            ((strictTransform_val S' S hdom' C).symm.trans (strictTransform_val S₁ S' hdom₂ _).symm))
        rw [hEq]
        exact hst₂ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hC))
      · intro D hD
        by_cases hex' : ∃ C' : S'.toProjModel.PrimeDiv, D.1 = C'.1
        · obtain ⟨C', hDC'⟩ := hex'
          have hC'_E : C' ∈ E_all := hcontr' C' fun C hEq => hD C (hDC'.trans hEq)
          have hDE : D = strictTransform S₁ S' hdom₂ C' :=
            Subtype.ext (hDC'.trans (strictTransform_val S₁ S' hdom₂ C').symm)
          rw [hDE]
          exact hst₂ C' (Finset.mem_union_right _ hC'_E)
        · push Not at hex'
          exact hcontr₂ D hex'
    · rw [Finset.not_nonempty_iff_eq_empty] at hbad
      have hsm : ∀ C ∈ Γ, IsSmoothCurve S C := fun C hC => by
        by_contra hnsm
        have hmem : C ∈ Γ.filter fun C => ¬ IsSmoothCurve S C := Finset.mem_filter.mpr ⟨hC, hnsm⟩
        rw [hbad] at hmem; exact Finset.notMem_empty C hmem
      refine ⟨S, Dominates.refl S.toProjModel, Γ, ?_, fun D hD => absurd rfl (hD D), hsm⟩
      intro C hC
      have hEq : strictTransform S S (Dominates.refl S.toProjModel) C = C :=
        Subtype.ext (strictTransform_val S S (Dominates.refl S.toProjModel) C)
      rwa [hEq]

end EmbeddedSmoothness

/-! ## Section 4: Phases (b) & (c) — Eliminating Tangencies & Triple Points (`IsSNCDivisor`) -/

section TransverseAndSNC

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- Total pairwise tangency excess `∑_{C₁ ≠ C₂ ∈ Γ} ∑_{P ∈ C₁ ∩ C₂} (I_P(C₁, C₂) - 1)`. -/
private noncomputable def tangencyExcess (S : SmoothProjSurface C K)
    (Γ : Finset S.toProjModel.PrimeDiv) : ℕ := by
  classical
  exact ∑ C₁ ∈ Γ, ∑ C₂ ∈ Γ,
    if h : C₁ = C₂ then 0
    else ∑ P ∈ (finite_common_closedPt S h).toFinset, (localInter S P C₁ C₂ - 1)

/-- Exact blowup relation for local intersection numbers of two distinct prime divisors `C₁ ≠ C₂`:
`∑_{Q ∈ E} I_Q(C_st₁, C_st₂) = I_P(C₁, C₂) - mult_P(C₁) * mult_P(C₂)`. -/
private lemma sum_localInter_strictTransform_over_pt (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {C₁ C₂ : S.toProjModel.PrimeDiv} (hne : C₁ ≠ C₂) :
    letI := Classical.decPred fun Q : (blowupPoint S P).toProjModel.ClosedPt => Q.onDiv (excDiv S P)
    let S' := blowupPoint S P
    let hdom := blowupPoint_dominates S P
    let C_st₁ := strictTransform S' S hdom C₁
    let C_st₂ := strictTransform S' S hdom C₂
    let E := excDiv S P
    let hne' : C_st₁ ≠ C_st₂ := fun h => hne (strictTransform_injective S' S hdom h)
    ∑ Q ∈ ((finite_common_closedPt S' hne').toFinset).filter (fun Q => Q.onDiv E),
      localInter S' Q C_st₁ C_st₂ + multAt P.1 (localEq S P C₁) * multAt P.1 (localEq S P C₂) =
      localInter S P C₁ C₂ := by
  classical
  dsimp only
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let C_st₁ := strictTransform S' S hdom C₁
  let C_st₂ := strictTransform S' S hdom C₂
  let E := excDiv S P
  have hne' : C_st₁ ≠ C_st₂ := fun h => hne (strictTransform_injective S' S hdom h)
  -- Global intersection formula from `SurfaceInter7000.inter_strictTransform`:
  have hglob : (primeInterDistinct S' C_st₁ C_st₂ : ℤ) =
      (primeInterDistinct S C₁ C₂ : ℤ) -
        (multAt P.1 (localEq S P C₁) : ℤ) * (multAt P.1 (localEq S P C₂) : ℤ) := by
    have h := inter_strictTransform S P C₁ C₂
    dsimp only at h
    rw [inter_single_single S' C_st₁ C_st₂, one_mul, one_mul, primeInter_of_ne S' hne',
      inter_single_single S C₁ C₂, one_mul, one_mul, primeInter_of_ne S hne] at h
    exact h
  have hglob_nat : primeInterDistinct S' C_st₁ C_st₂ +
      multAt P.1 (localEq S P C₁) * multAt P.1 (localEq S P C₂) = primeInterDistinct S C₁ C₂ := by
    omega
  -- Split `primeInterDistinct S' C_st₁ C_st₂` into `Q.onDiv E` and `¬ Q.onDiv E`, and
  -- `primeInterDistinct S C₁ C₂` into `{P}` and `≠ P`; off-`E` sums cancel identically!
  let T' := (finite_common_closedPt S' hne').toFinset
  let T := insert P (finite_common_closedPt S hne).toFinset
  have hS'_sum : primeInterDistinct S' C_st₁ C_st₂ =
      (∑ Q ∈ T'.filter (fun Q => Q.onDiv E), localInter S' Q C_st₁ C_st₂) +
      (∑ Q ∈ T'.filter (fun Q => ¬ Q.onDiv E), localInter S' Q C_st₁ C_st₂) := by
    rw [Finset.sum_filter_add_sum_filter_not]
    unfold primeInterDistinct; rw [dite_eq_right hne']
  have hS_sum : primeInterDistinct S C₁ C₂ =
      localInter S P C₁ C₂ + ∑ R ∈ T.erase P, localInter S R C₁ C₂ := by
    rw [primeInterDistinct_eq_sum_of_subset S hne T (fun R h₁ h₂ =>
      Finset.mem_insert_of_mem ((finite_common_closedPt S hne).mem_toFinset.mpr ⟨h₁, h₂⟩))]
    rw [← Finset.add_sum_erase T _ (Finset.mem_insert_self P _)]
  have hoff_eq : ∑ Q ∈ T'.filter (fun Q => ¬ Q.onDiv E), localInter S' Q C_st₁ C_st₂ =
      ∑ R ∈ T.erase P, localInter S R C₁ C₂ := by
    refine Finset.sum_bij (fun Q _ => mapClosedPt hdom Q)
      (fun Q hQ => by
        have hmem := Finset.mem_filter.mp hQ
        have hneP : mapClosedPt hdom Q ≠ P := blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv S P Q hmem.2
        have hQ1 : Q.1 = (mapClosedPt hdom Q).1 := blowupPoint_off_pt_eq S P Q hneP
        have ⟨h₁, h₂⟩ := (finite_common_closedPt S' hne').mem_toFinset.mp hmem.1
        have hR₁ : (mapClosedPt hdom Q).onDiv C₁ := by
          change (mapClosedPt hdom Q).1 ≤ C₁.1; rw [← hQ1, ← strictTransform_val S' S hdom C₁]; exact h₁
        have hR₂ : (mapClosedPt hdom Q).onDiv C₂ := by
          change (mapClosedPt hdom Q).1 ≤ C₂.1; rw [← hQ1, ← strictTransform_val S' S hdom C₂]; exact h₂
        exact Finset.mem_erase.mpr ⟨hneP, Finset.mem_insert_of_mem
          ((finite_common_closedPt S hne).mem_toFinset.mpr ⟨hR₁, hR₂⟩)⟩)
      (fun Q₁ hQ₁ Q₂ hQ₂ hEq => by
        have hne1 : mapClosedPt hdom Q₁ ≠ P := blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv S P Q₁ (Finset.mem_filter.mp hQ₁).2
        have h1 := blowupPoint_off_pt_eq S P Q₁ hne1
        have h2 := blowupPoint_off_pt_eq S P Q₂ (hEq ▸ hne1)
        exact Subtype.ext (h1.trans (by rw [hEq]; exact h2.symm)))
      (fun R hR => by
        have hneR : R ≠ P := (Finset.mem_erase.mp hR).1
        have hR_in := (Finset.mem_erase.mp hR).2
        have hR_comm : R.onDiv C₁ ∧ R.onDiv C₂ :=
          (finite_common_closedPt S hne).mem_toFinset.mp ((Finset.mem_insert.mp hR_in).resolve_left hneR)
        obtain ⟨Q, hQ_map, hQ1⟩ := blowupPoint_off_pt_exists S P R hneR
        have hQ_notE : ¬ Q.onDiv E := fun hQE => hneR (hQ_map.symm.trans (mapClosedPt_eq_of_onDiv_excDiv S P Q hQE))
        have hQ_comm : Q.onDiv C_st₁ ∧ Q.onDiv C_st₂ :=
          ⟨by change Q.1 ≤ C_st₁.1; rw [hQ1, strictTransform_val S' S hdom C₁]; exact hR_comm.1,
           by change Q.1 ≤ C_st₂.1; rw [hQ1, strictTransform_val S' S hdom C₂]; exact hR_comm.2⟩
        exact ⟨Q, Finset.mem_filter.mpr ⟨(finite_common_closedPt S' hne').mem_toFinset.mpr hQ_comm, hQ_notE⟩, hQ_map⟩)
      (fun Q hQ => by
        have hneP : mapClosedPt hdom Q ≠ P := blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv S P Q (Finset.mem_filter.mp hQ).2
        have hQ1 : Q.1 = (mapClosedPt hdom Q).1 := blowupPoint_off_pt_eq S P Q hneP
        exact localInter_congr_subalg hQ1 (strictTransform_val S' S hdom C₁) (strictTransform_val S' S hdom C₂))
  dsimp only [S', C_st₁, C_st₂, E, T'] at hglob_nat hS'_sum hS_sum hoff_eq ⊢
  omega

/-- **Phase (b) — Eliminating Tangencies**:
Given a smooth system `Γ` (`∀ C ∈ Γ, IsSmoothCurve S C`), blowing up a point of tangency
`localInter S P C₁ C₂ ≥ 2` keeps every curve smooth and strictly reduces `tangencyExcess`! -/
theorem exists_transverse_smooth_resolution (S : SmoothProjSurface C K)
    (Γ : Finset S.toProjModel.PrimeDiv) (hsm : ∀ C ∈ Γ, IsSmoothCurve S C) :
    ∃ (S₂ : SmoothProjSurface C K) (hdom : Dominates S₂.toProjModel S.toProjModel)
      (Γ₂ : Finset S₂.toProjModel.PrimeDiv),
      (∀ C ∈ Γ, strictTransform S₂ S hdom C ∈ Γ₂) ∧
      (∀ D : S₂.toProjModel.PrimeDiv, (∀ C : S.toProjModel.PrimeDiv, D.1 ≠ C.1) → D ∈ Γ₂) ∧
      (∀ C ∈ Γ₂, IsSmoothCurve S₂ C) ∧
      (∀ C₁ ∈ Γ₂, ∀ C₂ ∈ Γ₂, C₁ ≠ C₂ → ∀ P : S₂.toProjModel.ClosedPt, localInter S₂ P C₁ C₂ ≤ 1) := by
  classical
  suffices ∀ (n : ℕ) (S : SmoothProjSurface C K) (Γ : Finset S.toProjModel.PrimeDiv),
      (∀ C ∈ Γ, IsSmoothCurve S C) → tangencyExcess S Γ ≤ n →
      ∃ (S₂ : SmoothProjSurface C K) (hdom : Dominates S₂.toProjModel S.toProjModel)
        (Γ₂ : Finset S₂.toProjModel.PrimeDiv),
        (∀ C ∈ Γ, strictTransform S₂ S hdom C ∈ Γ₂) ∧
        (∀ D : S₂.toProjModel.PrimeDiv, (∀ C : S.toProjModel.PrimeDiv, D.1 ≠ C.1) → D ∈ Γ₂) ∧
        (∀ C ∈ Γ₂, IsSmoothCurve S₂ C) ∧
        (∀ C₁ ∈ Γ₂, ∀ C₂ ∈ Γ₂, C₁ ≠ C₂ → ∀ P : S₂.toProjModel.ClosedPt, localInter S₂ P C₁ C₂ ≤ 1) by
    exact this (tangencyExcess S Γ) S Γ hsm le_rfl
  intro n
  induction n with
  | zero =>
    intro S Γ hsm h0
    refine ⟨S, Dominates.refl S.toProjModel, Γ, ?_, fun D hD => absurd rfl (hD D), hsm, ?_⟩
    · intro C hC
      have hEq : strictTransform S S (Dominates.refl S.toProjModel) C = C :=
        Subtype.ext (strictTransform_val S S (Dominates.refl S.toProjModel) C)
      rwa [hEq]
    · intro C₁ hC₁ C₂ hC₂ hne P
      by_contra hgt
      push Not at hgt
      have hpos : 0 < localInter S P C₁ C₂ := by omega
      have hcomm := (localInter_pos_iff S P hne).mp hpos
      have hP_in : P ∈ (finite_common_closedPt S hne).toFinset :=
        (finite_common_closedPt S hne).mem_toFinset.mpr hcomm
      have hle1 : localInter S P C₁ C₂ - 1 ≤
          ∑ Q ∈ (finite_common_closedPt S hne).toFinset, (localInter S Q C₁ C₂ - 1) :=
        Finset.single_le_sum (f := fun Q => localInter S Q C₁ C₂ - 1) (fun _ _ => Nat.zero_le _) hP_in
      have hle2 : (∑ Q ∈ (finite_common_closedPt S hne).toFinset, (localInter S Q C₁ C₂ - 1)) ≤
          tangencyExcess S Γ := by
        unfold tangencyExcess
        have hinner := Finset.single_le_sum
          (f := fun D₂ => if h : C₁ = D₂ then 0 else ∑ Q ∈ (finite_common_closedPt S h).toFinset, (localInter S Q C₁ D₂ - 1))
          (fun _ _ => Nat.zero_le _) hC₂
        rw [dite_eq_right hne] at hinner
        exact hinner.trans (Finset.single_le_sum
          (f := fun D₁ => ∑ D₂ ∈ Γ, if h : D₁ = D₂ then 0 else ∑ Q ∈ (finite_common_closedPt S h).toFinset, (localInter S Q D₁ D₂ - 1))
          (fun _ _ => Nat.zero_le _) hC₁)
      omega
  | succ k ih =>
    intro S Γ hsm hle
    by_cases htrans : ∀ C₁ ∈ Γ, ∀ C₂ ∈ Γ, C₁ ≠ C₂ → ∀ P : S.toProjModel.ClosedPt, localInter S P C₁ C₂ ≤ 1
    · refine ⟨S, Dominates.refl S.toProjModel, Γ, ?_, fun D hD => absurd rfl (hD D), hsm, htrans⟩
      intro C hC
      have hEq : strictTransform S S (Dominates.refl S.toProjModel) C = C :=
        Subtype.ext (strictTransform_val S S (Dominates.refl S.toProjModel) C)
      rwa [hEq]
    · push Not at htrans
      obtain ⟨C₀₁, hC₀₁, C₀₂, hC₀₂, hne₀, P, hgt₁⟩ := htrans
      let S' := blowupPoint S P
      let hdom' := blowupPoint_dominates S P
      let E := excDiv S P
      let Γ' : Finset S'.toProjModel.PrimeDiv := insert E (Γ.image (strictTransform S' S hdom'))
      have hsm' : ∀ D ∈ Γ', IsSmoothCurve S' D := fun D hD => by
        rcases Finset.mem_insert.mp hD with rfl | hDim
        · exact excDiv_isSmoothCurve S P
        · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hDim
          exact strictTransform_isSmoothCurve_of_isSmoothCurve S P C (hsm C hC)
      -- Helper: for any `C ∈ Γ`, `E` has `localInter ≤ 1` with `strictTransform C` (hence 0 excess)!
      have hE_zero : ∀ C ∈ Γ, ∀ Q : S'.toProjModel.ClosedPt,
          localInter S' Q (strictTransform S' S hdom' C) E ≤ 1 := fun C hC Q => by
        have hm_le : multAt P.1 (localEq S P C) ≤ 1 := by
          by_cases hPC : P.onDiv C
          · exact (hsm C hC P hPC).le
          · rw [localEq_of_not_onDiv S P C hPC, multAt_eq_zero_iff_isUnit (one_ne_zero) |>.mpr isUnit_one]; omega
        have hinter : primeInterDistinct S' (strictTransform S' S hdom' C) E = multAt P.1 (localEq S P C) := by
          have h := inter_strictTransform_excDiv S P C
          rw [inter_single_single S' _ E, one_mul, one_mul, primeInter_of_ne S' (strictTransform_ne_excDiv S P C)] at h
          exact_mod_cast h
        by_cases hQ : Q.onDiv (strictTransform S' S hdom' C) ∧ Q.onDiv E
        · have hle_sum : localInter S' Q (strictTransform S' S hdom' C) E ≤
              primeInterDistinct S' (strictTransform S' S hdom' C) E := by
            unfold primeInterDistinct
            rw [dite_eq_right (strictTransform_ne_excDiv S P C)]
            exact Finset.single_le_sum (f := fun R => localInter S' R (strictTransform S' S hdom' C) E)
              (fun _ _ => Nat.zero_le _)
              ((finite_common_closedPt S' (strictTransform_ne_excDiv S P C)).mem_toFinset.mpr hQ)
          omega
        · have h0 : localInter S' Q (strictTransform S' S hdom' C) E = 0 := by
            by_contra hpos
            exact hQ ((localInter_pos_iff S' Q (strictTransform_ne_excDiv S P C)).mp (Nat.pos_of_ne_zero hpos))
          omega
      -- Helper comparing pair excess `(C_st₁, C_st₂)` vs `(C₁, C₂)`: always `≤`, and strictly `<` for `(C₀₁, C₀₂)`!
      have hpair_le : ∀ C₁ ∈ Γ, ∀ C₂ ∈ Γ, (hne : C₁ ≠ C₂) →
          let hne' : strictTransform S' S hdom' C₁ ≠ strictTransform S' S hdom' C₂ :=
            fun h => hne (strictTransform_injective S' S hdom' h)
          (∑ Q ∈ (finite_common_closedPt S' hne').toFinset,
              (localInter S' Q (strictTransform S' S hdom' C₁) (strictTransform S' S hdom' C₂) - 1)) ≤
            (∑ R ∈ (finite_common_closedPt S hne).toFinset, (localInter S R C₁ C₂ - 1)) ∧
          (2 ≤ localInter S P C₁ C₂ →
            (∑ Q ∈ (finite_common_closedPt S' hne').toFinset,
                (localInter S' Q (strictTransform S' S hdom' C₁) (strictTransform S' S hdom' C₂) - 1)) <
              (∑ R ∈ (finite_common_closedPt S hne).toFinset, (localInter S R C₁ C₂ - 1))) := by
        intro C₁ hC₁ C₂ hC₂ hne
        dsimp only
        let C_st₁ := strictTransform S' S hdom' C₁
        let C_st₂ := strictTransform S' S hdom' C₂
        have hne' : C_st₁ ≠ C_st₂ := fun h => hne (strictTransform_injective S' S hdom' h)
        let T' := (finite_common_closedPt S' hne').toFinset
        let T := insert P (finite_common_closedPt S hne).toFinset
        have hT'_split := (Finset.sum_filter_add_sum_filter_not T' (fun Q : S'.toProjModel.ClosedPt => Q.onDiv E)
          (fun Q => localInter S' Q C_st₁ C_st₂ - 1)).symm
        have hT_eq : ∑ R ∈ (finite_common_closedPt S hne).toFinset, (localInter S R C₁ C₂ - 1) =
            (localInter S P C₁ C₂ - 1) + ∑ R ∈ T.erase P, (localInter S R C₁ C₂ - 1) := by
          have hsub : (finite_common_closedPt S hne).toFinset ⊆ T := Finset.subset_insert P _
          rw [Finset.sum_subset hsub (fun R hR hnot => by
            have h0 : localInter S R C₁ C₂ = 0 := by
              by_contra hpos
              exact hnot ((finite_common_closedPt S hne).mem_toFinset.mpr
                ((localInter_pos_iff S R hne).mp (Nat.pos_of_ne_zero hpos)))
            omega)]
          rw [← Finset.add_sum_erase T _ (Finset.mem_insert_self P _)]
        have hoff_eq : ∑ Q ∈ T'.filter (fun Q => ¬ Q.onDiv E), (localInter S' Q C_st₁ C_st₂ - 1) =
            ∑ R ∈ T.erase P, (localInter S R C₁ C₂ - 1) := by
          refine Finset.sum_bij (fun Q _ => mapClosedPt hdom' Q)
            (fun Q hQ => by
              have hmem := Finset.mem_filter.mp hQ
              have hneP := blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv S P Q hmem.2
              have hQ1 := blowupPoint_off_pt_eq S P Q hneP
              have ⟨h₁, h₂⟩ := (finite_common_closedPt S' hne').mem_toFinset.mp hmem.1
              exact Finset.mem_erase.mpr ⟨hneP, Finset.mem_insert_of_mem ((finite_common_closedPt S hne).mem_toFinset.mpr
                ⟨by change (mapClosedPt hdom' Q).1 ≤ C₁.1; rw [← hQ1, ← strictTransform_val S' S hdom' C₁]; exact h₁,
                 by change (mapClosedPt hdom' Q).1 ≤ C₂.1; rw [← hQ1, ← strictTransform_val S' S hdom' C₂]; exact h₂⟩)⟩)
            (fun Q₁ hQ₁ Q₂ hQ₂ hEq => by
              have hne1 := blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv S P Q₁ (Finset.mem_filter.mp hQ₁).2
              exact Subtype.ext ((blowupPoint_off_pt_eq S P Q₁ hne1).trans
                (by rw [hEq]; exact (blowupPoint_off_pt_eq S P Q₂ (hEq ▸ hne1)).symm)))
            (fun R hR => by
              have hneR := (Finset.mem_erase.mp hR).1
              have hR_comm := (finite_common_closedPt S hne).mem_toFinset.mp
                ((Finset.mem_insert.mp (Finset.mem_erase.mp hR).2).resolve_left hneR)
              obtain ⟨Q, hQ_map, hQ1⟩ := blowupPoint_off_pt_exists S P R hneR
              have hQ_notE : ¬ Q.onDiv E := fun hQE => hneR (hQ_map.symm.trans (mapClosedPt_eq_of_onDiv_excDiv S P Q hQE))
              exact ⟨Q, Finset.mem_filter.mpr ⟨(finite_common_closedPt S' hne').mem_toFinset.mpr
                ⟨by change Q.1 ≤ C_st₁.1; rw [hQ1, strictTransform_val S' S hdom' C₁]; exact hR_comm.1,
                 by change Q.1 ≤ C_st₂.1; rw [hQ1, strictTransform_val S' S hdom' C₂]; exact hR_comm.2⟩, hQ_notE⟩, hQ_map⟩)
            (fun Q hQ => by
              have hneP := blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv S P Q (Finset.mem_filter.mp hQ).2
              rw [localInter_congr_subalg (blowupPoint_off_pt_eq S P Q hneP)
                (strictTransform_val S' S hdom' C₁) (strictTransform_val S' S hdom' C₂)])
        -- Over `E`, `∑_{Q ∈ E} I_Q(C_st₁, C_st₂) = I_P(C₁, C₂) - m₁ * m₂`!
        have hover_eq : ∑ Q ∈ T'.filter (fun Q => Q.onDiv E), localInter S' Q C_st₁ C_st₂ +
            multAt P.1 (localEq S P C₁) * multAt P.1 (localEq S P C₂) = localInter S P C₁ C₂ := by
          convert sum_localInter_strictTransform_over_pt S P hne
        have hover_le : ∑ Q ∈ T'.filter (fun Q => Q.onDiv E), (localInter S' Q C_st₁ C_st₂ - 1) ≤
            localInter S P C₁ C₂ - 1 := by
          by_cases hP_both : P.onDiv C₁ ∧ P.onDiv C₂
          · have hm1 : multAt P.1 (localEq S P C₁) = 1 := hsm C₁ hC₁ P hP_both.1
            have hm2 : multAt P.1 (localEq S P C₂) = 1 := hsm C₂ hC₂ P hP_both.2
            rw [hm1, hm2, mul_one] at hover_eq
            have hle_raw : ∑ Q ∈ T'.filter (fun Q => Q.onDiv E), (localInter S' Q C_st₁ C_st₂ - 1) ≤
                ∑ Q ∈ T'.filter (fun Q => Q.onDiv E), localInter S' Q C_st₁ C_st₂ :=
              Finset.sum_le_sum fun _ _ => Nat.sub_le _ 1
            omega
          · have h0 : localInter S P C₁ C₂ = 0 := by
              by_contra hpos; exact hP_both ((localInter_pos_iff S P hne).mp (Nat.pos_of_ne_zero hpos))
            have hsum0 : ∑ Q ∈ T'.filter (fun Q => Q.onDiv E), localInter S' Q C_st₁ C_st₂ = 0 := by omega
            have hall0 : ∀ Q ∈ T'.filter (fun Q => Q.onDiv E), localInter S' Q C_st₁ C_st₂ - 1 = 0 := fun Q hQ => by
              have := Finset.single_le_sum (f := fun Q => localInter S' Q C_st₁ C_st₂) (fun _ _ => Nat.zero_le _) hQ
              omega
            rw [Finset.sum_eq_zero hall0]; omega
        refine ⟨by rw [hT'_split, hT_eq, hoff_eq]; omega, fun hge2 => ?_⟩
        have hP_both : P.onDiv C₁ ∧ P.onDiv C₂ := (localInter_pos_iff S P hne).mp (by omega)
        have hm1 : multAt P.1 (localEq S P C₁) = 1 := hsm C₁ hC₁ P hP_both.1
        have hm2 : multAt P.1 (localEq S P C₂) = 1 := hsm C₂ hC₂ P hP_both.2
        rw [hm1, hm2, mul_one] at hover_eq
        have hsum_pos : 0 < ∑ Q ∈ T'.filter (fun Q => Q.onDiv E), localInter S' Q C_st₁ C_st₂ := by omega
        obtain ⟨Q₀, hQ₀_mem, hQ₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum_pos)
        have hlt_over : ∑ Q ∈ T'.filter (fun Q => Q.onDiv E), (localInter S' Q C_st₁ C_st₂ - 1) <
            ∑ Q ∈ T'.filter (fun Q => Q.onDiv E), localInter S' Q C_st₁ C_st₂ :=
          Finset.sum_lt_sum (fun _ _ => Nat.sub_le _ 1) ⟨Q₀, hQ₀_mem, by omega⟩
        rw [hT'_split, hT_eq, hoff_eq]
        omega
      -- Show `tangencyExcess S' Γ' < tangencyExcess S Γ`, hence `≤ k`!
      have hexcess_lt : tangencyExcess S' Γ' < tangencyExcess S Γ := by
        unfold tangencyExcess
        have hE_not_im : E ∉ Γ.image (strictTransform S' S hdom') := by
          rintro hmem
          obtain ⟨C, _, hCE⟩ := Finset.mem_image.mp hmem
          exact strictTransform_ne_excDiv S P C hCE
        -- Rewrite LHS sum over `insert E (Γ.image st)` dropping all `E`-terms (which are 0!):
        have hLHS : (∑ D₁ ∈ Γ', ∑ D₂ ∈ Γ',
            if h : D₁ = D₂ then 0 else ∑ Q ∈ (finite_common_closedPt S' h).toFinset, (localInter S' Q D₁ D₂ - 1)) =
            ∑ C₁ ∈ Γ, ∑ C₂ ∈ Γ,
              if h : C₁ = C₂ then 0 else
                ∑ Q ∈ (finite_common_closedPt S' (fun h' => h (strictTransform_injective S' S hdom' h'))).toFinset,
                  (localInter S' Q (strictTransform S' S hdom' C₁) (strictTransform S' S hdom' C₂) - 1) := by
          dsimp only [Γ']
          rw [Finset.sum_insert hE_not_im]
          have hE_row0 : (∑ D₂ ∈ insert E (Γ.image (strictTransform S' S hdom')),
              if h : E = D₂ then 0 else ∑ Q ∈ (finite_common_closedPt S' h).toFinset, (localInter S' Q E D₂ - 1)) = 0 := by
            refine Finset.sum_eq_zero fun D₂ hD₂ => ?_
            split_ifs with hEq
            · rfl
            · obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hD₂).resolve_left (Ne.symm hEq))
              refine Finset.sum_eq_zero fun Q _ => ?_
              have := hE_zero C₂ hC₂ Q
              rw [localInter_comm] at this; omega
          rw [hE_row0, zero_add, Finset.sum_image (fun _ _ _ _ h => strictTransform_injective S' S hdom' h)]
          refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
          rw [Finset.sum_insert hE_not_im]
          have hE_col0 : (if h : strictTransform S' S hdom' C₁ = E then 0
              else ∑ Q ∈ (finite_common_closedPt S' h).toFinset,
                (localInter S' Q (strictTransform S' S hdom' C₁) E - 1)) = 0 := by
            rw [dite_eq_right (strictTransform_ne_excDiv S P C₁)]
            refine Finset.sum_eq_zero fun Q _ => ?_
            have := hE_zero C₁ hC₁ Q; omega
          rw [hE_col0, zero_add, Finset.sum_image (fun _ _ _ _ h => strictTransform_injective S' S hdom' h)]
          refine Finset.sum_congr rfl fun C₂ _ => ?_
          by_cases hEq : C₁ = C₂
          · rw [dite_eq_left (congr_arg _ hEq), dite_eq_left hEq]
          · rw [dite_eq_right (fun h' => hEq (strictTransform_injective S' S hdom' h')), dite_eq_right hEq]
        rw [hLHS]
        refine Finset.sum_lt_sum (fun C₁ hC₁ => Finset.sum_le_sum fun C₂ hC₂ => ?_) ?_
        · by_cases hEq : C₁ = C₂
          · rw [dite_eq_left hEq, dite_eq_left hEq]
          · rw [dite_eq_right hEq, dite_eq_right hEq]
            exact (hpair_le C₁ hC₁ C₂ hC₂ hEq).1
        · refine ⟨C₀₁, hC₀₁, Finset.sum_lt_sum (fun C₂ hC₂ => ?_) ⟨C₀₂, hC₀₂, ?_⟩⟩
          · by_cases hEq : C₀₁ = C₂
            · rw [dite_eq_left hEq, dite_eq_left hEq]
            · rw [dite_eq_right hEq, dite_eq_right hEq]
              exact (hpair_le C₀₁ hC₀₁ C₂ hC₂ hEq).1
          · rw [dite_eq_right hne₀, dite_eq_right hne₀]
            exact (hpair_le C₀₁ hC₀₁ C₀₂ hC₀₂ hne₀).2 hgt₁
      obtain ⟨S₂, hdom₂, Γ₂, hst₂, hcontr₂, hsm₂, htrans₂⟩ := ih S' Γ' hsm' (by omega)
      let hdom : Dominates S₂.toProjModel S.toProjModel := Dominates.trans hdom₂ hdom'
      refine ⟨S₂, hdom, Γ₂, ?_, ?_, hsm₂, htrans₂⟩
      · intro C hC
        have hEq : strictTransform S₂ S hdom C = strictTransform S₂ S' hdom₂ (strictTransform S' S hdom' C) :=
          Subtype.ext ((strictTransform_val S₂ S hdom C).trans
            ((strictTransform_val S' S hdom' C).symm.trans (strictTransform_val S₂ S' hdom₂ _).symm))
        rw [hEq]
        exact hst₂ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hC))
      · intro D hD
        by_cases hex' : ∃ C' : S'.toProjModel.PrimeDiv, D.1 = C'.1
        · obtain ⟨C', hDC'⟩ := hex'
          have hC'_E : C' = E := by
            by_contra hneE
            obtain ⟨C, hC⟩ := exists_strictTransform_preimage_of_ne_excDiv S P hneE
            exact hD C (hDC'.trans (by rw [← hC]; exact strictTransform_val S' S hdom' C))
          have hDE : D = strictTransform S₂ S' hdom₂ E :=
            Subtype.ext (hDC'.trans (by rw [hC'_E]; exact (strictTransform_val S₂ S' hdom₂ E).symm))
          rw [hDE]
          exact hst₂ E (Finset.mem_insert_self _ _)
        · push Not at hex'
          exact hcontr₂ D hex'

/-- A finite set of prime divisors `Γ` on a smooth projective surface `S` is a **strict normal
crossings (SNC) divisor** if every component is smooth, every two distinct components meet
transversely (`localInter ≤ 1`), and at most two components pass through any closed point. -/
def IsSNCDivisor (S : SmoothProjSurface C K) (Γ : Finset S.toProjModel.PrimeDiv) : Prop :=
  (∀ C ∈ Γ, IsSmoothCurve S C) ∧
  (∀ C₁ ∈ Γ, ∀ C₂ ∈ Γ, C₁ ≠ C₂ → ∀ P : S.toProjModel.ClosedPt, localInter S P C₁ C₂ ≤ 1) ∧
  (∀ P : S.toProjModel.ClosedPt,
    letI := Classical.decPred fun C : S.toProjModel.PrimeDiv => P.onDiv C
    (Γ.filter fun C => P.onDiv C).card ≤ 2)

/-- The finite set of closed points where `≥ 3` curves of `Γ` meet. -/
private noncomputable def triplePts (S : SmoothProjSurface C K)
    (Γ : Finset S.toProjModel.PrimeDiv) : Finset S.toProjModel.ClosedPt := by
  classical
  let pairs := Γ.biUnion fun C₁ => Γ.biUnion fun C₂ =>
    if h : C₁ = C₂ then ∅ else (finite_common_closedPt S h).toFinset
  exact pairs.filter fun P => 3 ≤ (Γ.filter fun C => P.onDiv C).card

private lemma mem_triplePts_iff (S : SmoothProjSurface C K) (Γ : Finset S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) :
    letI := Classical.decPred fun C : S.toProjModel.PrimeDiv => P.onDiv C
    P ∈ triplePts S Γ ↔ 3 ≤ (Γ.filter fun C => P.onDiv C).card := by
  classical
  unfold triplePts
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hge3 => ⟨?_, hge3⟩⟩
  have hlt1 : 1 < (Γ.filter fun C => P.onDiv C).card := by omega
  obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.mp hlt1
  refine Finset.mem_biUnion.mpr ⟨C₁, (Finset.mem_filter.mp hC₁).1,
    Finset.mem_biUnion.mpr ⟨C₂, (Finset.mem_filter.mp hC₂).1, ?_⟩⟩
  rw [dite_eq_right hne]
  exact (finite_common_closedPt S hne).mem_toFinset.mpr
    ⟨(Finset.mem_filter.mp hC₁).2, (Finset.mem_filter.mp hC₂).2⟩

/-- **Phase (c) + Full Embedded 1D SNC Resolution Theorem**:
For ANY smooth projective surface `S` over `K` (in ANY characteristic!) and ANY finite set of
prime divisors `Γ : Finset S.toProjModel.PrimeDiv`, there exists a dominating smooth projective
surface `Y` carrying a finite set `Γ_Y : Finset Y.toProjModel.PrimeDiv` such that:
1. Every `C ∈ Γ` has `strictTransform Y S hdom C ∈ Γ_Y`;
2. Every prime divisor `D` of `Y` contracted by `Y → S` (i.e. `∀ C : S.PrimeDiv, D.1 ≠ C.1`) lies in `Γ_Y`;
3. `IsSNCDivisor Y Γ_Y`! -/
theorem exists_snc_resolution (S : SmoothProjSurface C K) (Γ : Finset S.toProjModel.PrimeDiv) :
    ∃ (Y : SmoothProjSurface C K) (hdom : Dominates Y.toProjModel S.toProjModel)
      (Γ_Y : Finset Y.toProjModel.PrimeDiv),
      (∀ C ∈ Γ, strictTransform Y S hdom C ∈ Γ_Y) ∧
      (∀ D : Y.toProjModel.PrimeDiv, (∀ C : S.toProjModel.PrimeDiv, D.1 ≠ C.1) → D ∈ Γ_Y) ∧
      IsSNCDivisor Y Γ_Y := by
  classical
  -- Phase (a) + Phase (b):
  obtain ⟨S₁, hdom₁, Γ₁, hst₁, hcontr₁, hsm₁⟩ := exists_smooth_system_resolution S Γ
  obtain ⟨S₂, hdom₂, Γ₂, hst₂, hcontr₂, hsm₂, htrans₂⟩ := exists_transverse_smooth_resolution S₁ Γ₁ hsm₁
  -- Phase (c): strong induction on `(triplePts S₂ Γ₂).card`!
  suffices hphaseC : ∀ (n : ℕ) (S_c : SmoothProjSurface C K) (Γ_c : Finset S_c.toProjModel.PrimeDiv),
      (∀ C ∈ Γ_c, IsSmoothCurve S_c C) →
      (∀ C₁ ∈ Γ_c, ∀ C₂ ∈ Γ_c, C₁ ≠ C₂ → ∀ P : S_c.toProjModel.ClosedPt, localInter S_c P C₁ C₂ ≤ 1) →
      (triplePts S_c Γ_c).card ≤ n →
      ∃ (Y : SmoothProjSurface C K) (hdom : Dominates Y.toProjModel S_c.toProjModel)
        (Γ_Y : Finset Y.toProjModel.PrimeDiv),
        (∀ C ∈ Γ_c, strictTransform Y S_c hdom C ∈ Γ_Y) ∧
        (∀ D : Y.toProjModel.PrimeDiv, (∀ C : S_c.toProjModel.PrimeDiv, D.1 ≠ C.1) → D ∈ Γ_Y) ∧
        IsSNCDivisor Y Γ_Y by
    obtain ⟨Y, hdom₃, Γ_Y, hst₃, hcontr₃, hsnc⟩ := hphaseC (triplePts S₂ Γ₂).card S₂ Γ₂ hsm₂ htrans₂ le_rfl
    let hdom₁₂ : Dominates S₂.toProjModel S.toProjModel := Dominates.trans hdom₂ hdom₁
    let hdom : Dominates Y.toProjModel S.toProjModel := Dominates.trans hdom₃ hdom₁₂
    refine ⟨Y, hdom, Γ_Y, ?_, ?_, hsnc⟩
    · intro C hC
      have hEq : strictTransform Y S hdom C =
          strictTransform Y S₂ hdom₃ (strictTransform S₂ S₁ hdom₂ (strictTransform S₁ S hdom₁ C)) :=
        Subtype.ext ((strictTransform_val Y S hdom C).trans
          ((strictTransform_val S₁ S hdom₁ C).symm.trans
            ((strictTransform_val S₂ S₁ hdom₂ _).symm.trans (strictTransform_val Y S₂ hdom₃ _).symm)))
      rw [hEq]; exact hst₃ _ (hst₂ _ (hst₁ C hC))
    · intro D hD
      by_cases hex₂ : ∃ C₂ : S₂.toProjModel.PrimeDiv, D.1 = C₂.1
      · obtain ⟨C₂, hDC₂⟩ := hex₂
        have hC₂_Γ₂ : C₂ ∈ Γ₂ := by
          by_cases hex₁ : ∃ C₁ : S₁.toProjModel.PrimeDiv, C₂.1 = C₁.1
          · obtain ⟨C₁, hC₂₁⟩ := hex₁
            have hC₁_Γ₁ : C₁ ∈ Γ₁ := hcontr₁ C₁ fun C hEq => hD C (hDC₂.trans (hC₂₁.trans hEq))
            have hC₂_eq : C₂ = strictTransform S₂ S₁ hdom₂ C₁ :=
              Subtype.ext (hC₂₁.trans (strictTransform_val S₂ S₁ hdom₂ C₁).symm)
            rw [hC₂_eq]; exact hst₂ C₁ hC₁_Γ₁
          · push Not at hex₁; exact hcontr₂ C₂ hex₁
        have hD_eq : D = strictTransform Y S₂ hdom₃ C₂ :=
          Subtype.ext (hDC₂.trans (strictTransform_val Y S₂ hdom₃ C₂).symm)
        rw [hD_eq]; exact hst₃ C₂ hC₂_Γ₂
      · push Not at hex₂; exact hcontr₃ D hex₂
  intro n
  induction n with
  | zero =>
    intro S_c Γ_c hsm htrans h0
    refine ⟨S_c, Dominates.refl S_c.toProjModel, Γ_c, ?_, fun D hD => absurd rfl (hD D), hsm, htrans, ?_⟩
    · intro C hC
      have hEq : strictTransform S_c S_c (Dominates.refl S_c.toProjModel) C = C :=
        Subtype.ext (strictTransform_val S_c S_c (Dominates.refl S_c.toProjModel) C)
      rwa [hEq]
    · intro P
      by_contra hgt
      have hmem : P ∈ triplePts S_c Γ_c := (mem_triplePts_iff S_c Γ_c P).mpr (by omega)
      have hpos := Finset.card_pos.mpr ⟨P, hmem⟩
      omega
  | succ k ih =>
    intro S_c Γ_c hsm htrans hle
    by_cases htri : (triplePts S_c Γ_c).Nonempty
    · obtain ⟨P, hP_tri⟩ := htri
      let S' := blowupPoint S_c P
      let hdom' := blowupPoint_dominates S_c P
      let E := excDiv S_c P
      let Γ' : Finset S'.toProjModel.PrimeDiv := insert E (Γ_c.image (strictTransform S' S_c hdom'))
      have hsm' : ∀ D ∈ Γ', IsSmoothCurve S' D := fun D hD => by
        rcases Finset.mem_insert.mp hD with rfl | hDim
        · exact excDiv_isSmoothCurve S_c P
        · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hDim
          exact strictTransform_isSmoothCurve_of_isSmoothCurve S_c P C (hsm C hC)
      -- Over `E`, NO two distinct strict transforms `C_st₁ ≠ C_st₂` can meet!
      have hdisjoint_over_E : ∀ C₁ ∈ Γ_c, ∀ C₂ ∈ Γ_c, C₁ ≠ C₂ → ∀ Q : S'.toProjModel.ClosedPt,
          Q.onDiv E → ¬ (Q.onDiv (strictTransform S' S_c hdom' C₁) ∧ Q.onDiv (strictTransform S' S_c hdom' C₂)) := by
        intro C₁ hC₁ C₂ hC₂ hne Q hQE ⟨hQ₁, hQ₂⟩
        have hmapP : mapClosedPt hdom' Q = P := mapClosedPt_eq_of_onDiv_excDiv S_c P Q hQE
        have hP_le_Q : P.1 ≤ Q.1 := by
          have h := mapClosedPt_le hdom' Q; rwa [congr_arg Subtype.val hmapP] at h
        have hP₁ : P.onDiv C₁ := by
          change P.1 ≤ C₁.1; rw [← strictTransform_val S' S_c hdom' C₁]; exact hP_le_Q.trans hQ₁
        have hP₂ : P.onDiv C₂ := by
          change P.1 ≤ C₂.1; rw [← strictTransform_val S' S_c hdom' C₂]; exact hP_le_Q.trans hQ₂
        have hm1 : multAt P.1 (localEq S_c P C₁) = 1 := hsm C₁ hC₁ P hP₁
        have hm2 : multAt P.1 (localEq S_c P C₂) = 1 := hsm C₂ hC₂ P hP₂
        have hloc_le1 : localInter S_c P C₁ C₂ ≤ 1 := htrans C₁ hC₁ C₂ hC₂ hne P
        have hne' : strictTransform S' S_c hdom' C₁ ≠ strictTransform S' S_c hdom' C₂ :=
          fun h => hne (strictTransform_injective S' S_c hdom' h)
        have hsum : ∑ R ∈ ((finite_common_closedPt S' hne').toFinset).filter (fun R => R.onDiv E),
            localInter S' R (strictTransform S' S_c hdom' C₁) (strictTransform S' S_c hdom' C₂) +
            multAt P.1 (localEq S_c P C₁) * multAt P.1 (localEq S_c P C₂) =
            localInter S_c P C₁ C₂ := by
          convert sum_localInter_strictTransform_over_pt S_c P hne
        rw [hm1, hm2, mul_one] at hsum
        have hQ_pos : 1 ≤ localInter S' Q (strictTransform S' S_c hdom' C₁) (strictTransform S' S_c hdom' C₂) :=
          (localInter_pos_iff S' Q hne').mpr ⟨hQ₁, hQ₂⟩
        have hQ_mem : Q ∈ ((finite_common_closedPt S' hne').toFinset).filter (fun R => R.onDiv E) :=
          Finset.mem_filter.mpr ⟨(finite_common_closedPt S' hne').mem_toFinset.mpr ⟨hQ₁, hQ₂⟩, hQE⟩
        have hQ_le := Finset.single_le_sum
          (f := fun R => localInter S' R (strictTransform S' S_c hdom' C₁) (strictTransform S' S_c hdom' C₂))
          (fun _ _ => Nat.zero_le _) hQ_mem
        omega
      -- Transversality is preserved for all pairs in `Γ'`:
      have htrans' : ∀ D₁ ∈ Γ', ∀ D₂ ∈ Γ', D₁ ≠ D₂ → ∀ Q : S'.toProjModel.ClosedPt, localInter S' Q D₁ D₂ ≤ 1 := by
        intro D₁ hD₁ D₂ hD₂ hne Q
        have hE_pair : ∀ C ∈ Γ_c, localInter S' Q (strictTransform S' S_c hdom' C) E ≤ 1 := fun C hC => by
          have hm_le : multAt P.1 (localEq S_c P C) ≤ 1 := by
            by_cases hPC : P.onDiv C
            · exact (hsm C hC P hPC).le
            · rw [localEq_of_not_onDiv S_c P C hPC, multAt_eq_zero_iff_isUnit one_ne_zero |>.mpr isUnit_one]; omega
          have hinter : primeInterDistinct S' (strictTransform S' S_c hdom' C) E = multAt P.1 (localEq S_c P C) := by
            have h := inter_strictTransform_excDiv S_c P C
            rw [inter_single_single S' _ E, one_mul, one_mul, primeInter_of_ne S' (strictTransform_ne_excDiv S_c P C)] at h
            exact_mod_cast h
          by_cases hQ : Q.onDiv (strictTransform S' S_c hdom' C) ∧ Q.onDiv E
          · have hle_sum : localInter S' Q (strictTransform S' S_c hdom' C) E ≤
                primeInterDistinct S' (strictTransform S' S_c hdom' C) E := by
              unfold primeInterDistinct; rw [dite_eq_right (strictTransform_ne_excDiv S_c P C)]
              exact Finset.single_le_sum (f := fun R => localInter S' R (strictTransform S' S_c hdom' C) E)
                (fun _ _ => Nat.zero_le _)
                ((finite_common_closedPt S' (strictTransform_ne_excDiv S_c P C)).mem_toFinset.mpr hQ)
            omega
          · have h0 : localInter S' Q (strictTransform S' S_c hdom' C) E = 0 := by
              by_contra hpos
              exact hQ ((localInter_pos_iff S' Q (strictTransform_ne_excDiv S_c P C)).mp (Nat.pos_of_ne_zero hpos))
            omega
        rcases Finset.mem_insert.mp hD₁ with rfl | hD₁_im
        · obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hD₂).resolve_left (Ne.symm hne))
          rw [localInter_comm]; exact hE_pair C₂ hC₂
        · rcases Finset.mem_insert.mp hD₂ with rfl | hD₂_im
          · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hD₁_im
            exact hE_pair C₁ hC₁
          · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hD₁_im
            obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hD₂_im
            have hneC : C₁ ≠ C₂ := fun h => hne (congr_arg _ h)
            by_cases hQE : Q.onDiv E
            · have h0 : localInter S' Q (strictTransform S' S_c hdom' C₁) (strictTransform S' S_c hdom' C₂) = 0 := by
                by_contra hpos
                exact hdisjoint_over_E C₁ hC₁ C₂ hC₂ hneC Q hQE
                  ((localInter_pos_iff S' Q hne).mp (Nat.pos_of_ne_zero hpos))
              omega
            · have hneP := blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv S_c P Q hQE
              rw [localInter_congr_subalg (blowupPoint_off_pt_eq S_c P Q hneP)
                (strictTransform_val S' S_c hdom' C₁) (strictTransform_val S' S_c hdom' C₂)]
              exact htrans C₁ hC₁ C₂ hC₂ hneC (mapClosedPt hdom' Q)
      -- No point on `E` is a triple point of `Γ'`, and `mapClosedPt hdom'` embeds `triplePts S' Γ'` into `(triplePts S_c Γ_c).erase P`!
      have htri_card : (triplePts S' Γ').card ≤ k := by
        have hnotE_of_tri : ∀ Q ∈ triplePts S' Γ', ¬ Q.onDiv E := fun Q hQ hQE => by
          have hge3 : 3 ≤ (Γ'.filter fun D => Q.onDiv D).card := by
            convert (mem_triplePts_iff S' Γ' Q).mp hQ
          have hge2 : 2 ≤ ((Γ'.filter fun D => Q.onDiv D).erase E).card := by
            have hE_mem : E ∈ Γ'.filter fun D => Q.onDiv D :=
              Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hQE⟩
            have h1 := Finset.card_erase_of_mem hE_mem
            omega
          obtain ⟨D₁, hD₁, D₂, hD₂, hneD⟩ := Finset.one_lt_card.mp (by omega : 1 < ((Γ'.filter fun D => Q.onDiv D).erase E).card)
          have hD₁_neE := (Finset.mem_erase.mp hD₁).1
          have hD₂_neE := (Finset.mem_erase.mp hD₂).1
          have hD₁_filt := Finset.mem_filter.mp (Finset.mem_erase.mp hD₁).2
          have hD₂_filt := Finset.mem_filter.mp (Finset.mem_erase.mp hD₂).2
          obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hD₁_filt.1).resolve_left hD₁_neE)
          obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hD₂_filt.1).resolve_left hD₂_neE)
          exact hdisjoint_over_E C₁ hC₁ C₂ hC₂ (fun h => hneD (congr_arg _ h)) Q hQE ⟨hD₁_filt.2, hD₂_filt.2⟩
        have hinj : Set.InjOn (mapClosedPt hdom') (triplePts S' Γ' : Set S'.toProjModel.ClosedPt) := by
          intro Q₁ hQ₁ Q₂ hQ₂ hEq
          have hne1 := blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv S_c P Q₁ (hnotE_of_tri Q₁ hQ₁)
          exact Subtype.ext ((blowupPoint_off_pt_eq S_c P Q₁ hne1).trans
            (by rw [hEq]; exact (blowupPoint_off_pt_eq S_c P Q₂ (hEq ▸ hne1)).symm))
        have himg_sub : (triplePts S' Γ').image (mapClosedPt hdom') ⊆ (triplePts S_c Γ_c).erase P := by
          intro R hR
          obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
          have hnotE := hnotE_of_tri Q hQ
          have hneP := blowupPoint_mapClosedPt_ne_of_not_onDiv_excDiv S_c P Q hnotE
          have hQ1 := blowupPoint_off_pt_eq S_c P Q hneP
          refine Finset.mem_erase.mpr ⟨hneP, (mem_triplePts_iff S_c Γ_c _).mpr ?_⟩
          have hge3 : 3 ≤ (Γ'.filter fun D => Q.onDiv D).card := by
            convert (mem_triplePts_iff S' Γ' Q).mp hQ
          have hsub_C : (Γ'.filter fun D => Q.onDiv D) ⊆
              (Γ_c.filter fun C => (mapClosedPt hdom' Q).onDiv C).image (strictTransform S' S_c hdom') := by
            intro D hD
            obtain ⟨hD_Γ', hDQ⟩ := Finset.mem_filter.mp hD
            have hD_neE : D ≠ E := fun hEq => hnotE (hEq ▸ hDQ)
            obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hD_Γ').resolve_left hD_neE)
            refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, ?_⟩)
            change (mapClosedPt hdom' Q).1 ≤ C.1
            rw [← hQ1, ← strictTransform_val S' S_c hdom' C]; exact hDQ
          have h1 := Finset.card_le_card hsub_C
          have h2 := Finset.card_image_le (s := Γ_c.filter fun C => (mapClosedPt hdom' Q).onDiv C)
            (f := strictTransform S' S_c hdom')
          have h3 : 3 ≤ (Γ_c.filter fun C => (mapClosedPt hdom' Q).onDiv C).card := by omega
          convert h3
        have h1 : (triplePts S' Γ').card = ((triplePts S' Γ').image (mapClosedPt hdom')).card :=
          (Finset.card_image_of_injOn hinj).symm
        have h2 := Finset.card_le_card himg_sub
        have h3 := Finset.card_erase_of_mem hP_tri
        have hP_pos : 0 < (triplePts S_c Γ_c).card := Finset.card_pos.mpr ⟨P, hP_tri⟩
        omega
      obtain ⟨Y, hdom₂, Γ_Y, hst₂, hcontr₂, hsnc⟩ := ih S' Γ' hsm' htrans' htri_card
      let hdom : Dominates Y.toProjModel S_c.toProjModel := Dominates.trans hdom₂ hdom'
      refine ⟨Y, hdom, Γ_Y, ?_, ?_, hsnc⟩
      · intro C hC
        have hEq : strictTransform Y S_c hdom C = strictTransform Y S' hdom₂ (strictTransform S' S_c hdom' C) :=
          Subtype.ext ((strictTransform_val Y S_c hdom C).trans
            ((strictTransform_val S' S_c hdom' C).symm.trans (strictTransform_val Y S' hdom₂ _).symm))
        rw [hEq]; exact hst₂ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hC))
      · intro D hD
        by_cases hex' : ∃ C' : S'.toProjModel.PrimeDiv, D.1 = C'.1
        · obtain ⟨C', hDC'⟩ := hex'
          have hC'_E : C' = E := by
            by_contra hneE
            obtain ⟨C, hC⟩ := exists_strictTransform_preimage_of_ne_excDiv S_c P hneE
            exact hD C (hDC'.trans (by rw [← hC]; exact strictTransform_val S' S_c hdom' C))
          have hDE : D = strictTransform Y S' hdom₂ E :=
            Subtype.ext (hDC'.trans (by rw [hC'_E]; exact (strictTransform_val Y S' hdom₂ E).symm))
          rw [hDE]; exact hst₂ E (Finset.mem_insert_self _ _)
        · push Not at hex'; exact hcontr₂ D hex'
    · rw [Finset.not_nonempty_iff_eq_empty] at htri
      refine ⟨S_c, Dominates.refl S_c.toProjModel, Γ_c, ?_, fun D hD => absurd rfl (hD D), hsm, htrans, ?_⟩
      · intro C hC
        have hEq : strictTransform S_c S_c (Dominates.refl S_c.toProjModel) C = C :=
          Subtype.ext (strictTransform_val S_c S_c (Dominates.refl S_c.toProjModel) C)
        rwa [hEq]
      · intro P
        by_contra hgt
        have hmem : P ∈ triplePts S_c Γ_c := (mem_triplePts_iff S_c Γ_c P).mpr (by omega)
        rw [htri] at hmem; exact Finset.notMem_empty P hmem

/-- **SNC Local Regular Parameters**:
At EVERY closed point `P` of a smooth projective surface `Y` with an SNC divisor `Γ_Y`,
there exist regular parameters `u, v : P.1` (`maximalIdeal P.1 = Ideal.span {u, v}`) such that
every `D ∈ Γ_Y` passing through `P` has `localEq Y P D = u` or `localEq Y P D = v` (up to ideal equality)! -/
theorem snc_local_params (Y : SmoothProjSurface C K) (Γ_Y : Finset Y.toProjModel.PrimeDiv)
    (hsnc : IsSNCDivisor Y Γ_Y) (P : Y.toProjModel.ClosedPt) :
    ∃ (u v : P.1),
      maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1) ∧
      ∀ D ∈ Γ_Y, P.onDiv D →
        Ideal.span ({localEq Y P D} : Set P.1) = Ideal.span ({u} : Set P.1) ∨
        Ideal.span ({localEq Y P D} : Set P.1) = Ideal.span ({v} : Set P.1) := by
  classical
  let F := Γ_Y.filter fun D => P.onDiv D
  have hcard : F.card ≤ 2 := by convert hsnc.2.2 P
  by_cases h0 : F.card = 0
  · obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
    refine ⟨u, v, hmax, fun D hD hPD => ?_⟩
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨D, Finset.mem_filter.mpr ⟨hD, hPD⟩⟩
    omega
  · by_cases h1 : F.card = 1
    · obtain ⟨D₁, hF1⟩ := Finset.card_eq_one.mp h1
      have hD₁_mem : D₁ ∈ F := hF1.symm ▸ Finset.mem_singleton_self D₁
      have hD₁_Γ : D₁ ∈ Γ_Y := (Finset.mem_filter.mp hD₁_mem).1
      have hD₁_P : P.onDiv D₁ := (Finset.mem_filter.mp hD₁_mem).2
      obtain ⟨v, hmax⟩ := exists_regular_params_of_multAt_one (hsnc.1 D₁ hD₁_Γ P hD₁_P)
      refine ⟨localEq Y P D₁, v, hmax, fun D hD hPD => ?_⟩
      have hD_eq : D = D₁ := Finset.mem_singleton.mp (hF1 ▸ Finset.mem_filter.mpr ⟨hD, hPD⟩)
      subst hD_eq; exact Or.inl rfl
    · have h2 : F.card = 2 := by omega
      obtain ⟨D₁, D₂, hne, hF2⟩ := Finset.card_eq_two.mp h2
      have hD₁_mem : D₁ ∈ F := hF2.symm ▸ Finset.mem_insert_self D₁ {D₂}
      have hD₂_mem : D₂ ∈ F := hF2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self D₂)
      have hD₁_Γ : D₁ ∈ Γ_Y := (Finset.mem_filter.mp hD₁_mem).1
      have hD₁_P : P.onDiv D₁ := (Finset.mem_filter.mp hD₁_mem).2
      have hD₂_Γ : D₂ ∈ Γ_Y := (Finset.mem_filter.mp hD₂_mem).1
      have hD₂_P : P.onDiv D₂ := (Finset.mem_filter.mp hD₂_mem).2
      have hloc_le : localInter Y P D₁ D₂ ≤ 1 := hsnc.2.1 D₁ hD₁_Γ D₂ hD₂_Γ hne P
      have hloc_pos : 1 ≤ localInter Y P D₁ D₂ := (localInter_pos_iff Y P hne).mpr ⟨hD₁_P, hD₂_P⟩
      have hloc1 : localInter Y P D₁ D₂ = 1 := by omega
      -- `localInterLength P.1 (localEq Y P D₁) (localEq Y P D₂) = 1` gives `maximalIdeal P.1 = Ideal.span {u₁, u₂}`!
      let I := Ideal.span ({localEq Y P D₁, localEq Y P D₂} : Set P.1)
      have hlen_ne : Module.length P.1 (P.1 ⧸ I) ≠ ⊤ :=
        LocalSurface2D7000.length_quotient_span_pair_ne_top (localEq_ne_zero Y P D₁)
          (localEq_coprime_of_ne Y P hne)
      have hlen1 : Module.length P.1 (P.1 ⧸ I) = 1 := by
        have h1 : (Module.length P.1 (P.1 ⧸ I)).toNat = 1 := hloc1
        rw [← ENat.natCast_toNat hlen_ne, h1]; rfl
      have hsimple : IsSimpleModule P.1 (P.1 ⧸ I) := Module.length_eq_one_iff.mp hlen1
      have hI_max : I.IsMaximal := ideal_isMaximal_of_isSimpleModule_quot hsimple
      have hmax : maximalIdeal P.1 = Ideal.span ({localEq Y P D₁, localEq Y P D₂} : Set P.1) :=
        (IsLocalRing.eq_maximalIdeal hI_max).symm
      refine ⟨localEq Y P D₁, localEq Y P D₂, hmax, fun D hD hPD => ?_⟩
      have hDF : D ∈ ({D₁, D₂} : Finset Y.toProjModel.PrimeDiv) := hF2 ▸ Finset.mem_filter.mpr ⟨hD, hPD⟩
      rcases Finset.mem_insert.mp hDF with rfl | hD2
      · exact Or.inl rfl
      · rw [Finset.mem_singleton.mp hD2]; exact Or.inr rfl

end TransverseAndSNC

end EmbeddedSNC7000
