import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import ProximityPrize.SubmissionLower.HirzebruchJung7000

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Formal Tame Abhyankar Lemma & Cyclic Quotient Classification (`TameAbhyankar7000`)

Proves the formal tame Abhyankar theorem in arbitrary characteristic `p = 0` or `p > d`:

If `A = C⟦u⟧⟦v⟧` (`C` algebraically closed) and `B` is a finite normal local domain over `A`
of degree `d = [Frac(B) : Frac(A)]` with `char(C) = 0 ∨ d < char(C)`, unramified at every
height-1 prime of `A` except possibly `(u)` and `(v)`, then `B` is isomorphic to either:
- `C⟦x₁⟧⟦y₁⟧` (already smooth), or
- `CyclicQuotientRing C n q` (`C⟦x₁⟧⟦y₁⟧^{μ_n}` with `2 ≤ n`, `1 ≤ q < n`, `Nat.Coprime n q`).

Architecture:
1. **Separability, Primitive Roots, and Complete Locality**:
   - `isSeparable_of_finrank_lt_ringChar`: finite extensions of degree `< char` (or char 0) are separable.
   - `exists_isPrimitiveRoot_of_isAlgClosed`: algebraically closed fields contain primitive `e`-th
     roots of unity whenever `(e : C) ≠ 0`.
   - `isLocalRing_of_finite_normal_domain_over_powerSeries`: every finite normal domain over
     `C⟦u⟧⟦v⟧` is local (proved via `LocalSurface2D7000.free_of_finite_normal_over_smoothLocal2D`
     and coordinatewise `(u, v)`-adic Newton lifting `e_{k+1} = 3 e_k^2 - 2 e_k^3`).
2. **Diagonal Galois Theory & Pseudo-Reflection Quotient on `ZMod e × ZMod e`**:
   - Eliminates pseudo-reflections `(a, 0)` and `(0, b)` in any `H ≤ ZMod e × ZMod e` via the
     scaled subgroup `H' = {(k₁ • a, k₂ • b) | (a, b) ∈ H}`, reducing `A'^H` to either
     `C⟦x₁⟧⟦y₁⟧` or `CyclicQuotientRing C n q`.
   - Proves `Frac(C⟦x⟧⟦y⟧) / Frac(C⟦x^e⟧⟦y^e⟧)` is Galois with group `ZMod e × ZMod e`.
3. **Unified 1D Tame Abhyankar for DVRs** (Stage 2).
4. **Main Theorem `tame_abhyankar_cyclic_quotient`** (Stage 2).
-/

namespace TameAbhyankar7000

open IsLocalRing HirzebruchJung7000

/-! ## Section 1: Separability, Primitive Roots, and Complete Locality -/

section Helpers

/-- Any finite field extension `L / K` with `ringChar K = 0` or `[L : K] < ringChar K` is
automatically separable. -/
lemma isSeparable_of_finrank_lt_ringChar {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (htame : ringChar K = 0 ∨ Module.finrank K L < ringChar K) :
    Algebra.IsSeparable K L := by
  constructor
  intro x
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hirr : Irreducible (minpoly K x) := minpoly.irreducible hint
  have hdeg_le : (minpoly K x).natDegree ≤ Module.finrank K L := by
    let hpb := Algebra.adjoin.powerBasis' hint
    have h1 : (minpoly K x).natDegree = Module.finrank K (Algebra.adjoin K ({x} : Set L)) := by
      rw [← Algebra.adjoin.powerBasis'_dim hint, ← hpb.finrank]
    rw [h1]
    exact Submodule.finrank_le (Algebra.adjoin K ({x} : Set L)).toSubmodule
  have hdeg_pos : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hint
  have hder_ne : Polynomial.derivative (minpoly K x) ≠ 0 := by
    intro h0
    have hlead : (Polynomial.derivative (minpoly K x)).coeff ((minpoly K x).natDegree - 1) = 0 := by
      rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative] at hlead
    have hsub : (minpoly K x).natDegree - 1 + 1 = (minpoly K x).natDegree := by omega
    rw [hsub, Polynomial.coeff_natDegree, (minpoly.monic hint).leadingCoeff, one_mul] at hlead
    have hcast_ne : (((minpoly K x).natDegree : ℕ) : K) ≠ 0 := by
      rcases htame with h0c | hlt
      · have : CharP K 0 := h0c ▸ ringChar.charP K
        have : CharZero K := CharP.charP_to_charZero K
        exact Nat.cast_ne_zero.mpr (by omega)
      · intro hzero
        have hdvd : ringChar K ∣ (minpoly K x).natDegree :=
          (CharP.cast_eq_zero_iff K (ringChar K) _).mp hzero
        have hle := Nat.le_of_dvd hdeg_pos hdvd
        omega
    have hsub' : (((minpoly K x).natDegree - 1 : ℕ) : K) + 1 =
        (((minpoly K x).natDegree : ℕ) : K) := by
      simpa using congr_arg (Nat.cast (R := K)) hsub
    exact hcast_ne (hsub' ▸ hlead)
  unfold IsSeparable Polynomial.Separable
  have hndvd : ¬ (minpoly K x ∣ Polynomial.derivative (minpoly K x)) := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hder_ne
    have hlt := Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hdeg_pos)
    omega
  exact hirr.isCoprime_or_dvd (Polynomial.derivative (minpoly K x)) |>.resolve_right hndvd

/-- Every algebraically closed field `C` contains a primitive `e`-th root of unity whenever
`0 < e` and `(e : C) ≠ 0`. -/
theorem exists_isPrimitiveRoot_of_isAlgClosed (C : Type*) [Field C] [IsAlgClosed C]
    (e : ℕ) (he : 0 < e) (hne : (e : C) ≠ 0) :
    ∃ ζ : C, IsPrimitiveRoot ζ e := by
  have : NeZero e := ⟨Nat.ne_of_gt he⟩
  let p : Polynomial C := Polynomial.X ^ e - 1
  have hp_sep : p.Separable := by
    have h1 : (1 : C) ≠ 0 := one_ne_zero
    simpa [p, Polynomial.C_1] using Polynomial.separable_X_pow_sub_C (1 : C) hne h1
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hp_deg : p.natDegree = e := by
    simpa [p, Polynomial.C_1] using Polynomial.natDegree_X_pow_sub_C (n := e) (a := (1 : C))
  have hcard_roots : p.roots.card = e := by
    rw [Polynomial.splits_iff_card_roots.mp hp_splits, hp_deg]
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hp_sep
  classical
  let s : Finset C := p.roots.toFinset
  have hs_card : s.card = e := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  have hs_eq : ∀ x : C, x ∈ s ↔ x ^ e = 1 := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
      intro h0
      have := congr_arg Polynomial.natDegree h0
      rw [hp_deg, Polynomial.natDegree_zero] at this
      omega), Polynomial.IsRoot.def]
    simp [p, sub_eq_zero]
  let eEquiv : rootsOfUnity e C ≃ s :=
    { toFun := fun u => ⟨(u.1 : C), (hs_eq (u.1 : C)).mpr (by
        have hu : (u.1 : Cˣ) ^ e = 1 := (mem_rootsOfUnity e u.1).mp u.2
        rw [← Units.val_pow_eq_pow_val, hu, Units.val_one])⟩
      invFun := fun x =>
        have hxe : x.1 ^ e = 1 := (hs_eq x.1).mp x.2
        have hx0 : x.1 ≠ 0 := by
          intro h0; rw [h0, zero_pow (Nat.ne_of_gt he)] at hxe; exact zero_ne_one hxe
        ⟨Units.mk0 x.1 hx0, by rw [mem_rootsOfUnity]; apply Units.ext; exact hxe⟩
      left_inv := fun u => by apply Subtype.ext; apply Units.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl }
  let : Fintype (rootsOfUnity e C) := Fintype.ofEquiv s eEquiv.symm
  have hcard_rou : Fintype.card (rootsOfUnity e C) = e := by
    rw [Fintype.card_congr eEquiv, Fintype.card_coe, hs_card]
  have hcyc : IsCyclic (rootsOfUnity e C) := rootsOfUnity.isCyclic C e
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord : orderOf g = e := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_eq_fintype_card, hcard_rou] at h1
    exact h1
  refine ⟨((g : Cˣ) : C), ?_⟩
  rw [IsPrimitiveRoot.iff_orderOf]
  have hinj : Function.Injective (fun u : rootsOfUnity e C => ((u : Cˣ) : C)) := fun u₁ u₂ h =>
    Subtype.ext (Units.ext h)
  have hhom : ((g : Cˣ) : C) =
      (Units.coeHom C).comp (rootsOfUnity e C).subtype g := rfl
  rw [hhom, orderOf_injective _ hinj g, hord]

/-- Any finite normal domain `B` over `A = PowerSeries (PowerSeries C)` is a **local ring**!
Proved cleanly without general Henselian-ring theory:
1. By `LocalSurface2D7000.free_of_finite_normal_over_smoothLocal2D`, `B` is free of finite rank
   `r` over `A`.
2. If `B` had two distinct maximal ideals `M₁ ≠ M₂`, then `B / m B` (a finite-dimensional
   `C`-algebra) has finitely many maximal ideals (`≤ r`) whose intersection is nilpotent,
   yielding `e₀ ∈ B` with `e₀ ∉ M₁`, `1 - e₀ ∉ M₂`, and `e₀ * (1 - e₀) ∈ m B`.
3. Running the characteristic-free Newton lift `e_{k+1} = 3 e_k^2 - 2 e_k^3` yields a
   coordinatewise `(u, v)`-adic limit `e ∈ B` with `e^2 = e`, `e ≠ 0`, `e ≠ 1`, contradicting
   `IsDomain B`! -/
theorem isLocalRing_of_finite_normal_domain_over_powerSeries
    {C B : Type*} [Field C] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (PowerSeries (PowerSeries C)) B]
    [Module.Finite (PowerSeries (PowerSeries C)) B]
    [Module.IsTorsionFree (PowerSeries (PowerSeries C)) B] :
    IsLocalRing B := by
  let A := PowerSeries (PowerSeries C)
  have : LocalSurface2D7000.IsSmoothLocal2D A := LocalSurface2D7000.IsSmoothLocal2D.isSmoothLocal2D_powerSeries C
  have hfree : Module.Free A B := LocalSurface2D7000.IsSmoothLocal2D.free_of_finite_normal_over_smoothLocal2D
  let ι := Module.Free.ChooseBasisIndex A B
  let : Fintype ι := Fintype.ofFinite ι
  let r : ℕ := Fintype.card ι
  let bas : Module.Basis (Fin r) A B :=
    (Module.Free.chooseBasis A B).reindex (Fintype.equivFin ι)
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let m : Ideal A := IsLocalRing.maximalIdeal A
  let mB : Ideal B := m.map (algebraMap A B)
  -- Every maximal ideal of `B` contains `mB` (since `M ∩ A = m` by Going-Up / integrality).
  have hmB_le_max : ∀ M : Ideal B, M.IsMaximal → mB ≤ M := by
    intro M hM
    rw [Ideal.map_le_iff_le_comap]
    have hunder_max : (M.under A).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) M
    have hunder_eq : M.under A = m := IsLocalRing.eq_maximalIdeal hunder_max
    exact le_of_eq hunder_eq.symm
  -- Helper: `C`-algebra structure on `B ⧸ mB` (and `A ⧸ m ≃ C`), showing `dim_C(B ⧸ mB) ≤ r`.
  let : Algebra C A := inferInstance
  let : Algebra C B := (algebraMap A B).comp (algebraMap C A) |>.toAlgebra
  have : IsScalarTower C A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra C (B ⧸ mB) := (Ideal.Quotient.mk mB).comp (algebraMap C B) |>.toAlgebra
  -- Every `f ∈ A` decomposes as `f = algebraMap C A (coeff 0 (coeff 0 f)) + f₀` with `f₀ ∈ m`.
  have hA_split : ∀ f : A,
      f - algebraMap C A (PowerSeries.coeff 0 (PowerSeries.coeff 0 f)) ∈ m := by
    intro f
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
    have hmap : algebraMap C A (PowerSeries.coeff 0 (PowerSeries.coeff 0 f)) =
        PowerSeries.C (PowerSeries.C (PowerSeries.coeff 0 (PowerSeries.coeff 0 f))) := by
      simp [A, PowerSeries.algebraMap_apply, PowerSeries.C_eq_algebraMap]
    rw [hmap, map_sub, map_sub]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have hspan_bar : Submodule.span C (Set.range (fun i : Fin r => Ideal.Quotient.mk mB (bas i))) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hx := (bas.sum_repr x).symm
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    let f : A := bas.repr x i
    let c : C := PowerSeries.coeff 0 (PowerSeries.coeff 0 f)
    have hdiff : Ideal.Quotient.mk mB (f • bas i) = c • Ideal.Quotient.mk mB (bas i) := by
      have heq : f • bas i - algebraMap C B c * bas i =
          algebraMap A B (f - algebraMap C A c) * bas i := by
        rw [Algebra.smul_def, map_sub, sub_mul]; rfl
      have hmem : f • bas i - algebraMap C B c * bas i ∈ mB := by
        rw [heq]; exact Ideal.mul_mem_right (bas i) mB (Ideal.mem_map_of_mem _ (hA_split f))
      have hquot := (Ideal.Quotient.eq (I := mB)).mpr hmem
      rw [hquot]
      change Ideal.Quotient.mk mB (algebraMap C B c * bas i) =
        Ideal.Quotient.mk mB (algebraMap C B c) * Ideal.Quotient.mk mB (bas i)
      exact map_mul _ _ _
    rw [hdiff]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
  have hfin_bar : FiniteDimensional C (B ⧸ mB) := by
    classical
    exact Module.Finite.of_fg_top ⟨Finset.univ.image (fun i : Fin r => Ideal.Quotient.mk mB (bas i)), by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hspan_bar⟩
  apply IsLocalRing.of_unique_max_ideal
  obtain ⟨M₁, hM₁⟩ := Ideal.exists_maximal B
  refine ⟨M₁, hM₁, fun M₂ hM₂ => ?_⟩
  by_contra hne
  have hcard_le : ∀ S : Finset (Ideal B), (∀ M ∈ S, M.IsMaximal) →
      S.card ≤ Module.finrank C (B ⧸ mB) := by
    intro S hS
    let : ∀ M : S, Algebra C (B ⧸ M.1) := fun M =>
      (Ideal.Quotient.mk M.1).comp (algebraMap C B) |>.toAlgebra
    have hle : ∀ M : S, mB ≤ M.1 := fun M => hmB_le_max M.1 (hS M.1 M.2)
    let ψ : (B ⧸ mB) →ₗ[C] (∀ M : S, B ⧸ M.1) :=
      { toFun := fun q M => Ideal.Quotient.factor (hle M) q
        map_add' := fun x y => by ext M; exact map_add _ _ _
        map_smul' := fun c x => by
          ext M
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk M.1 (algebraMap C B c * b) =
            Ideal.Quotient.mk M.1 (algebraMap C B c) * Ideal.Quotient.mk M.1 b
          exact map_mul _ _ _ }
    have hψ_surj : Function.Surjective ψ := by
      have hpair : Pairwise (fun M N : S => IsCoprime M.1 N.1) := by
        intro M N hMN
        have hne' : M.1 ≠ N.1 := fun h => hMN (Subtype.ext h)
        exact Ideal.isCoprime_iff_sup_eq.mpr
          ((hS M.1 M.2).coprime_of_ne (hS N.1 N.2) hne')
      intro f
      obtain ⟨q, hq⟩ := (Ideal.quotientInfRingEquivPiQuotient (fun M : S => M.1) hpair).surjective f
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨Ideal.Quotient.mk mB b, ?_⟩
      ext M
      exact congr_fun hq M
    have h1 : Module.finrank C (∀ M : S, B ⧸ M.1) ≤ Module.finrank C (B ⧸ mB) :=
      LinearMap.finrank_le_finrank_of_surjective hψ_surj
    have : ∀ M : S, FiniteDimensional C (B ⧸ M.1) := fun M =>
      Module.Finite.of_surjective
        ((LinearMap.proj (R := C) M).comp ψ)
        ((Function.surjective_eval M).comp hψ_surj)
    have hpos : ∀ M : S, 1 ≤ Module.finrank C (B ⧸ M.1) := fun M => by
      have : Nontrivial (B ⧸ M.1) := Ideal.Quotient.nontrivial_iff.mpr (hS M.1 M.2).ne_top
      exact Module.finrank_pos
    have hsum : S.card ≤ Module.finrank C (∀ M : S, B ⧸ M.1) := by
      rw [Module.finrank_pi_fintype]
      calc S.card = ∑ _M : S, 1 := by simp
        _ ≤ ∑ M : S, Module.finrank C (B ⧸ M.1) := Finset.sum_le_sum fun M _ => hpos M
    exact hsum.trans h1
  -- Take a maximal-cardinality finset `S` of maximal ideals of `B` (contains EVERY maximal ideal!).
  have hS_exists : ∃ S : Finset (Ideal B), (∀ M ∈ S, M.IsMaximal) ∧ (∀ M : Ideal B, M.IsMaximal → M ∈ S) := by
    classical
    let P : ℕ → Prop := fun k => ∃ S : Finset (Ideal B), (∀ M ∈ S, M.IsMaximal) ∧ S.card = k
    have hP0 : ∃ k, P k := ⟨0, ∅, by simp, rfl⟩
    have hP_bdd : ∀ k, P k → k ≤ Module.finrank C (B ⧸ mB) := by
      rintro k ⟨S, hS, rfl⟩; exact hcard_le S hS
    -- Pick the largest `k ≤ finrank C (B ⧸ mB)` satisfying `P k`.
    let ks := (Finset.range (Module.finrank C (B ⧸ mB) + 1)).filter P
    have hks_ne : ks.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ⟨∅, by simp, rfl⟩⟩⟩
    let kmax := ks.max' hks_ne
    have hkmax_mem : kmax ∈ ks := Finset.max'_mem ks hks_ne
    obtain ⟨S, hS_max, hS_card⟩ := (Finset.mem_filter.mp hkmax_mem).2
    refine ⟨S, hS_max, fun M hM => ?_⟩
    by_contra hnot
    let S' := insert M S
    have hS'_max : ∀ N ∈ S', N.IsMaximal := by
      intro N hN
      rcases Finset.mem_insert.mp hN with rfl | hNS
      · exact hM
      · exact hS_max N hNS
    have hS'_card : S'.card = kmax + 1 := by rw [Finset.card_insert_of_notMem hnot, hS_card]
    have hle_fr : kmax + 1 ≤ Module.finrank C (B ⧸ mB) := hS'_card ▸ hcard_le S' hS'_max
    have hin : kmax + 1 ∈ ks := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨S', hS'_max, hS'_card⟩⟩
    have hle_max := Finset.le_max' ks (kmax + 1) hin
    omega
  obtain ⟨S, hS_max, hS_all⟩ := hS_exists
  -- Step B: Produce `e₀ ∈ B` with `e₀ ∉ M₁`, `1 - e₀ ∉ M₂`, and `e₀ * (1 - e₀) ∈ mB`!
  classical
  have hM₁_mem : M₁ ∈ S := hS_all M₁ hM₁
  have hM₂_mem : M₂ ∈ S := hS_all M₂ hM₂
  let S_rest : Finset (Ideal B) := S.erase M₁
  have hM₂_rest : M₂ ∈ S_rest := Finset.mem_erase.mpr ⟨hne, hM₂_mem⟩
  let I₂ : Ideal B := ⨅ N ∈ S_rest, N
  have hsup : M₁ ⊔ I₂ = ⊤ := by
    suffices ∀ T : Finset (Ideal B), (∀ N ∈ T, N.IsMaximal ∧ M₁ ≠ N) →
        M₁ ⊔ (⨅ N ∈ T, N) = ⊤ by
      exact this S_rest fun N hN =>
        ⟨hS_max N (Finset.mem_of_mem_erase hN), (Finset.mem_erase.mp hN).1.symm⟩
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert N T hNT ih =>
      intro hT
      have hN_spec := hT N (Finset.mem_insert_self N T)
      have hsupN : M₁ ⊔ N = ⊤ := hM₁.coprime_of_ne hN_spec.1 hN_spec.2
      have hsupT : M₁ ⊔ (⨅ K ∈ T, K) = ⊤ := ih fun K hK => hT K (Finset.mem_insert_of_mem hK)
      obtain ⟨m₁, hm₁, n, hn, hmn1⟩ := Submodule.mem_sup.mp (show (1 : B) ∈ M₁ ⊔ N by rw [hsupN]; trivial)
      obtain ⟨m₂, hm₂, t, ht, hmt1⟩ := Submodule.mem_sup.mp
        (show (1 : B) ∈ M₁ ⊔ (⨅ K ∈ T, K) by rw [hsupT]; trivial)
      rw [eq_top_iff]
      intro z _
      have h1 : (1 : B) ∈ M₁ ⊔ (⨅ K ∈ insert N T, K) := by
        have h1eq : (m₁ * m₂ + m₁ * t + n * m₂) + n * t = 1 := by
          calc (m₁ * m₂ + m₁ * t + n * m₂) + n * t = (m₁ + n) * (m₂ + t) := by ring
            _ = 1 * 1 := by rw [hmn1, hmt1]
            _ = 1 := one_mul 1
        rw [← h1eq]
        refine Submodule.add_mem_sup
          (add_mem (add_mem (Ideal.mul_mem_right m₂ M₁ hm₁) (Ideal.mul_mem_right t M₁ hm₁))
            (Ideal.mul_mem_left M₁ n hm₂)) ?_
        rw [Ideal.mem_iInf]
        intro K
        rw [Ideal.mem_iInf]
        intro hK
        rcases Finset.mem_insert.mp hK with rfl | hKT
        · exact Ideal.mul_mem_right t K hn
        · have hle : (⨅ L ∈ T, L) ≤ K := iInf₂_le K hKT
          exact Ideal.mul_mem_left K n (hle ht)
      simpa using Ideal.mul_mem_left _ z h1
  have h1_mem : (1 : B) ∈ M₁ ⊔ I₂ := by rw [hsup]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1_mem
  have hab_all : ∀ M : Ideal B, M.IsMaximal → a * b ∈ M := by
    intro M hM
    by_cases h1 : M = M₁
    · subst h1; exact Ideal.mul_mem_right b M ha
    · have hM_rest : M ∈ S_rest := Finset.mem_erase.mpr ⟨h1, hS_all M hM⟩
      have hle : I₂ ≤ M := iInf₂_le M hM_rest
      exact Ideal.mul_mem_left M a (hle hb)
  let xbar : B ⧸ mB := Ideal.Quotient.mk mB (a * b)
  have hnilp : ∃ k : ℕ, 1 ≤ k ∧ xbar ^ k = 0 := by
    let V : ℕ → Submodule C (B ⧸ mB) := fun k =>
      Submodule.span C (Set.range fun q : B ⧸ mB => xbar ^ k * q)
    have hanti : ∀ k, V (k + 1) ≤ V k := by
      intro k
      rw [Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      exact Submodule.subset_span ⟨xbar * q, by dsimp only; rw [pow_succ, mul_assoc]⟩
    have hex_eq : ∃ k : ℕ, 1 ≤ k ∧ V k = V (k + 1) := by
      by_contra hall
      push Not at hall
      have hstrict : ∀ k : ℕ, 1 ≤ k → Module.finrank C (V (k + 1)) < Module.finrank C (V k) := by
        intro k hk
        exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hanti k) (Ne.symm (hall k hk)))
      have hdrop : ∀ j : ℕ, Module.finrank C (V (j + 1)) + j ≤ Module.finrank C (V 1) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have hlt := hstrict (j + 1) (by omega)
          omega
      have hbig := hdrop (Module.finrank C (V 1) + 1)
      omega
    obtain ⟨k, hk1, hVk⟩ := hex_eq
    have hmem : xbar ^ k ∈ V (k + 1) := by
      rw [← hVk]
      exact Submodule.subset_span ⟨1, by dsimp only; rw [mul_one]⟩
    have hV_form : ∀ y ∈ V (k + 1), ∃ q : B ⧸ mB, y = xbar ^ (k + 1) * q := by
      intro y hy
      refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hy
      · rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩
      · rintro _ _ _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩; exact ⟨q₁ + q₂, by ring⟩
      · rintro c _ _ ⟨q, rfl⟩
        exact ⟨algebraMap C (B ⧸ mB) c * q, by
          change algebraMap C (B ⧸ mB) c * (xbar ^ (k + 1) * q) = _
          ring⟩
    obtain ⟨q, hq⟩ := hV_form (xbar ^ k) hmem
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hunit_B : IsUnit (1 - a * b * y) := by
      by_contra hnu
      obtain ⟨M, hM, hmemM⟩ := Ideal.exists_le_maximal (Ideal.span ({1 - a * b * y} : Set B))
        (Ideal.span_singleton_ne_top hnu)
      have h1_sub : 1 - a * b * y ∈ M := hmemM (Ideal.subset_span rfl)
      have haby : a * b * y ∈ M := Ideal.mul_mem_right y M (hab_all M hM)
      have h1M : (1 : B) ∈ M := by
        have : (1 : B) = (1 - a * b * y) + a * b * y := by ring
        rw [this]; exact add_mem h1_sub haby
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
    have hunit_bar : IsUnit (1 - xbar * Ideal.Quotient.mk mB y) := by
      have : 1 - xbar * Ideal.Quotient.mk mB y = Ideal.Quotient.mk mB (1 - a * b * y) := by
        simp [xbar]
      rw [this]
      exact hunit_B.map (Ideal.Quotient.mk mB)
    have hmul0 : xbar ^ k * (1 - xbar * Ideal.Quotient.mk mB y) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, ← hq, sub_self]
    refine ⟨k, hk1, hunit_bar.mul_left_eq_zero.mp hmul0⟩
  obtain ⟨k, hk1, hxk0⟩ := hnilp
  have habk_mB : (a * b) ^ k ∈ mB := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [xbar] using hxk0
  -- Binomial split of `1 = (a + b)^(2 * k) = a^k * P + b^k * Q`!
  let P : B := ∑ i ∈ (Finset.range (2 * k + 1)).filter (fun i => k ≤ i),
    a ^ (i - k) * b ^ (2 * k - i) * ((2 * k).choose i : B)
  let Q : B := ∑ i ∈ (Finset.range (2 * k + 1)).filter (fun i => ¬ (k ≤ i)),
    a ^ i * b ^ (2 * k - i - k) * ((2 * k).choose i : B)
  have hsplit1 : a ^ k * P + b ^ k * Q = 1 := by
    have hbin : (a + b) ^ (2 * k) = 1 := by rw [hab, one_pow]
    rw [← hbin, add_pow]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * k + 1)) (fun i => k ≤ i)]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : k ≤ i := (Finset.mem_filter.mp hi).2
      have hpow : a ^ k * a ^ (i - k) = a ^ i := by rw [← pow_add, Nat.add_sub_of_le hik]
      calc a ^ k * (a ^ (i - k) * b ^ (2 * k - i) * ((2 * k).choose i : B))
          = (a ^ k * a ^ (i - k)) * b ^ (2 * k - i) * ((2 * k).choose i : B) := by ring
        _ = a ^ i * b ^ (2 * k - i) * ((2 * k).choose i : B) := by rw [hpow]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < k := by have := (Finset.mem_filter.mp hi).2; omega
      have hpow : b ^ k * b ^ (2 * k - i - k) = b ^ (2 * k - i) := by
        rw [← pow_add]; congr 1; omega
      calc b ^ k * (a ^ i * b ^ (2 * k - i - k) * ((2 * k).choose i : B))
          = a ^ i * (b ^ k * b ^ (2 * k - i - k)) * ((2 * k).choose i : B) := by ring
        _ = a ^ i * b ^ (2 * k - i) * ((2 * k).choose i : B) := by rw [hpow]
  let e₀ : B := b ^ k * Q
  have h1_sub_e₀ : 1 - e₀ = a ^ k * P := by linear_combination -hsplit1
  have he₀_M₂ : e₀ ∈ M₂ := by
    have hle : I₂ ≤ M₂ := iInf₂_le M₂ hM₂_rest
    exact Ideal.mul_mem_right Q M₂ (Ideal.pow_mem_of_mem M₂ (hle hb) k (by omega))
  have h1e₀_M₁ : 1 - e₀ ∈ M₁ := by
    rw [h1_sub_e₀]
    exact Ideal.mul_mem_right P M₁ (Ideal.pow_mem_of_mem M₁ ha k (by omega))
  have he₀_idemp : e₀ ^ 2 - e₀ ∈ mB := by
    have heq : e₀ ^ 2 - e₀ = - (e₀ * (1 - e₀)) := by ring
    rw [heq, h1_sub_e₀]
    have hprod : e₀ * (a ^ k * P) = (a * b) ^ k * (P * Q) := by
      dsimp only [e₀]; rw [mul_pow]; ring
    rw [hprod]
    exact neg_mem (Ideal.mul_mem_right (P * Q) mB habk_mB)
  -- Step C: Newton lift `e_{n+1} = 3 * e_n^2 - 2 * e_n^3`!
  let seq : ℕ → B := Nat.rec e₀ (fun _ prev => 3 * prev ^ 2 - 2 * prev ^ 3)
  have hseq_idemp : ∀ n : ℕ, seq n ^ 2 - seq n ∈ mB ^ (2 ^ n) := by
    intro n
    induction n with
    | zero => simpa [seq] using he₀_idemp
    | succ n ih =>
      have hid : seq (n + 1) ^ 2 - seq (n + 1) =
          (seq n ^ 2 - seq n) ^ 2 * (4 * (seq n ^ 2 - seq n) - 3) := by
        change (3 * seq n ^ 2 - 2 * seq n ^ 3) ^ 2 - (3 * seq n ^ 2 - 2 * seq n ^ 3) = _
        ring
      rw [hid, pow_succ, mul_two, pow_add]
      exact Ideal.mul_mem_right _ _ (by rw [sq]; exact Ideal.mul_mem_mul ih ih)
  have hseq_step : ∀ n : ℕ, seq (n + 1) - seq n ∈ mB ^ (2 ^ n) := by
    intro n
    have hid : seq (n + 1) - seq n = (seq n ^ 2 - seq n) * (1 - 2 * seq n) := by
      change (3 * seq n ^ 2 - 2 * seq n ^ 3) - seq n = _
      ring
    rw [hid]
    exact Ideal.mul_mem_right _ _ (hseq_idemp n)
  have hseq_mod : ∀ n : ℕ, seq n - e₀ ∈ mB := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have h1 : seq (n + 1) - e₀ = (seq (n + 1) - seq n) + (seq n - e₀) := by ring
      rw [h1]
      have hpow_le : mB ^ (2 ^ n) ≤ mB := Ideal.pow_le_self (by positivity)
      exact add_mem (hpow_le (hseq_step n)) ih
  -- Helper: Every `f ∈ m ^ d` in `A = PowerSeries (PowerSeries C)` has `coeff a (coeff b f) = 0` for `a + b < d`.
  have hm_pow_coeff : ∀ (d : ℕ) (f : A), f ∈ m ^ d →
      ∀ a b : ℕ, a + b < d → PowerSeries.coeff a (PowerSeries.coeff b f) = 0 := by
    intro d
    induction d with
    | zero => intro _ _ _ _ h; omega
    | succ d ih =>
      rw [pow_succ]
      intro f hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro x hx y hy a b hab
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
          PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hy
        rw [PowerSeries.coeff_mul, map_sum]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_antidiagonal] at hr
        by_cases hy0 : r.2 = 0 ∧ p.2 = 0
        · rw [hy0.1, hy0.2]
          have : PowerSeries.coeff 0 (PowerSeries.coeff 0 y) = 0 := by
            simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hy
          rw [this, mul_zero]
        · have hlt : r.1 + p.1 < d := by omega
          rw [ih x hx r.1 p.1 hlt, zero_mul]
      · intro x y hx hy a b hab
        rw [map_add, map_add, hx a b hab, hy a b hab, add_zero]
  -- Helper: `z ∈ mB ^ d` iff every `bas.repr z i ∈ m ^ d`!
  have hrepr_mem_mpow' : ∀ (d : ℕ) (z : B), z ∈ mB ^ d → ∀ i : Fin r, bas.repr z i ∈ m ^ d := by
    intro d z hz
    have hmap : mB ^ d = (m ^ d).map (algebraMap A B) := (Ideal.map_pow (algebraMap A B) m d).symm
    rw [hmap] at hz
    refine Submodule.span_induction ?_ (fun i => by simp) ?_ ?_ hz
    · rintro _ ⟨f, hf, rfl⟩ i
      have h1 : algebraMap A B f = f • (1 : B) := by rw [Algebra.smul_def, mul_one]
      rw [h1, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hf
    · intro x y _ _ ihx ihy i
      rw [map_add, Finsupp.coe_add, Pi.add_apply]; exact add_mem (ihx i) (ihy i)
    · intro s x _ ihx i
      have hx_eq : s • x = ∑ l : Fin r, bas.repr x l • (s * bas l) := by
        rw [smul_eq_mul]
        conv_lhs => rw [← bas.sum_repr x]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring
      rw [hx_eq, map_sum, Finset.sum_apply']
      refine Ideal.sum_mem _ fun l _ => ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (ihx l)
  -- Coordinate stabilization: for `k ≥ a + b`, `coeff a (coeff b (bas.repr (seq k) i))` is constant!
  have hstab : ∀ (i : Fin r) (a b k : ℕ), a + b < 2 ^ k →
      PowerSeries.coeff a (PowerSeries.coeff b (bas.repr (seq (k + 1)) i)) =
      PowerSeries.coeff a (PowerSeries.coeff b (bas.repr (seq k) i)) := by
    intro i a b k hlt
    have hsub := hrepr_mem_mpow' (2 ^ k) (seq (k + 1) - seq k) (hseq_step k) i
    have h0 := hm_pow_coeff (2 ^ k) _ hsub a b hlt
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, map_sub, map_sub, sub_eq_zero] at h0
    exact h0
  have hstab_ge : ∀ (i : Fin r) (a b k₁ k₂ : ℕ), k₁ ≤ k₂ → a + b < 2 ^ k₁ →
      PowerSeries.coeff a (PowerSeries.coeff b (bas.repr (seq k₂) i)) =
      PowerSeries.coeff a (PowerSeries.coeff b (bas.repr (seq k₁) i)) := by
    intro i a b k₁ k₂ hle hlt
    induction hle with
    | refl => rfl
    | @step m hkm ih =>
      have hpow : 2 ^ k₁ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hkm
      rw [hstab i a b m (by omega), ih]
  -- Construct the limit `e ∈ B`!
  let c_lim : Fin r → A := fun i =>
    PowerSeries.mk fun b => PowerSeries.mk fun a =>
      PowerSeries.coeff a (PowerSeries.coeff b (bas.repr (seq (a + b)) i))
  let e : B := ∑ i : Fin r, c_lim i • bas i
  have hrepr_e : ∀ i : Fin r, bas.repr e i = c_lim i := by
    intro i
    simp [e, map_sum, map_smul, Finsupp.single_apply]
  -- Helper: `e - seq k ∈ mB ^ k` (in fact every coord `(a, b)` with `a + b < 2^k` vanishes)!
  have he_sub_seq_coeff : ∀ (k : ℕ) (i : Fin r) (a b : ℕ), a + b < 2 ^ k →
      PowerSeries.coeff a (PowerSeries.coeff b (bas.repr (e - seq k) i)) = 0 := by
    intro k i a b hlt
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, hrepr_e, map_sub, map_sub, sub_eq_zero]
    simp only [c_lim, PowerSeries.coeff_mk]
    have hlt_ab : a + b < 2 ^ (a + b) := Nat.lt_two_pow_self
    by_cases hle : k ≤ a + b
    · exact hstab_ge i a b k (a + b) hle hlt
    · exact (hstab_ge i a b (a + b) k (by omega) hlt_ab).symm
  -- Helper: `f ∈ A` with all coeffs `a + b < N` equal to 0 lies in `m ^ N`!
  have hmem_mpow_of_coeff : ∀ (N : ℕ) (f : A),
      (∀ a b : ℕ, a + b < N → PowerSeries.coeff a (PowerSeries.coeff b f) = 0) → f ∈ m ^ N := by
    intro N
    induction N with
    | zero => intro f _; simp
    | succ N ih =>
      intro f hf
      have hf00 : PowerSeries.coeff 0 (PowerSeries.coeff 0 f) = 0 := hf 0 0 (by omega)
      -- Split `f = u * f₁ + v * f₂` where `f₁` and `f₂` have all coeffs `a + b < N` equal to 0!
      let u : A := PowerSeries.C (PowerSeries.X : PowerSeries C)
      let v : A := PowerSeries.X
      let f₁ : A := PowerSeries.C (PowerSeries.mk fun a => PowerSeries.coeff (a + 1) (PowerSeries.coeff 0 f))
      let f₂ : A := PowerSeries.mk fun b => PowerSeries.coeff (b + 1) f
      have hf_eq : f = u * f₁ + v * f₂ := by
        ext b a
        cases b with
        | zero =>
          simp only [map_add, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
            PowerSeries.constantCoeff_X, zero_mul, add_zero, PowerSeries.constantCoeff_C, u, v, f₁]
          rw [← PowerSeries.coeff_zero_eq_constantCoeff]
          cases a with
          | zero =>
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
              zero_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, hf00]
          | succ a => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
        | succ b =>
          simp only [map_add, u, v, f₁, f₂]
          rw [← map_mul, PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h => (Nat.succ_ne_zero b h).elim),
            map_zero, zero_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      have hu_m : u ∈ m := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
          PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]; simp [u]
      have hv_m : v ∈ m := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
          PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]; simp [v]
      have hf₁_mem : f₁ ∈ m ^ N := by
        apply ih
        intro a b hab
        cases b with
        | zero =>
          simp only [f₁, PowerSeries.coeff_C, ↓reduceIte, PowerSeries.coeff_mk]
          exact hf (a + 1) 0 (by omega)
        | succ b =>
          simp [f₁]
      have hf₂_mem : f₂ ∈ m ^ N := by
        apply ih
        intro a b hab
        simp only [f₂, PowerSeries.coeff_mk]
        exact hf a (b + 1) (by omega)
      rw [hf_eq, pow_succ]
      exact add_mem (mul_comm u f₁ ▸ Ideal.mul_mem_mul hf₁_mem hu_m)
        (mul_comm v f₂ ▸ Ideal.mul_mem_mul hf₂_mem hv_m)
  -- Therefore `e - seq k ∈ mB ^ (2 ^ k)` for EVERY `k : ℕ`!
  have he_sub_seq : ∀ k : ℕ, e - seq k ∈ mB ^ (2 ^ k) := by
    intro k
    have hsum : e - seq k = ∑ i : Fin r, bas.repr (e - seq k) i • bas i := (bas.sum_repr _).symm
    rw [hsum]
    refine Ideal.sum_mem _ fun i _ => ?_
    have hfi : bas.repr (e - seq k) i ∈ m ^ (2 ^ k) :=
      hmem_mpow_of_coeff (2 ^ k) _ (he_sub_seq_coeff k i)
    rw [Algebra.smul_def, ← Ideal.map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hfi)
  -- Hence `e^2 - e ∈ mB ^ (2 ^ k)` for EVERY `k`, so `e^2 - e = 0`!
  have he_idemp : e ^ 2 - e = 0 := by
    have hmem_all : ∀ k : ℕ, e ^ 2 - e ∈ mB ^ (2 ^ k) := by
      intro k
      have hid : e ^ 2 - e = (e - seq k) * (e + seq k - 1) + (seq k ^ 2 - seq k) := by ring
      rw [hid]
      exact add_mem (Ideal.mul_mem_right _ _ (he_sub_seq k)) (hseq_idemp k)
    apply bas.repr.injective
    apply Finsupp.ext
    intro i
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    ext b a
    rw [map_zero, map_zero]
    exact hm_pow_coeff (2 ^ (a + b)) _ (hrepr_mem_mpow' (2 ^ (a + b)) _ (hmem_all (a + b)) i)
      a b Nat.lt_two_pow_self
  -- Yet `e - e₀ ∈ mB`, so `e ≠ 0` and `e ≠ 1`, contradicting `IsDomain B`!
  have he_sub_e₀ : e - e₀ ∈ mB := by
    simpa [seq] using he_sub_seq 0
  have he_ne0 : e ≠ 0 := by
    intro h0
    have h1 : 1 - e₀ ∈ M₁ := h1e₀_M₁
    have h2 : e₀ ∈ M₁ := by
      have : e₀ = -(e - e₀) := by rw [h0]; ring
      rw [this]; exact neg_mem (hmB_le_max M₁ hM₁ he_sub_e₀)
    have h1M₁ : (1 : B) ∈ M₁ := by
      have : (1 : B) = (1 - e₀) + e₀ := by ring
      rw [this]; exact add_mem h1 h2
    exact hM₁.ne_top (Ideal.eq_top_of_isUnit_mem M₁ h1M₁ isUnit_one)
  have he_ne1 : e ≠ 1 := by
    intro h1
    have h2 : 1 - e₀ ∈ M₂ := hmB_le_max M₂ hM₂ (h1 ▸ he_sub_e₀)
    have h1M₂ : (1 : B) ∈ M₂ := by
      have : (1 : B) = (1 - e₀) + e₀ := by ring
      rw [this]; exact add_mem h2 he₀_M₂
    exact hM₂.ne_top (Ideal.eq_top_of_isUnit_mem M₂ h1M₂ isUnit_one)
  have hmul : e * (e - 1) = 0 := by linear_combination he_idemp
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact he_ne0 h0
  · exact he_ne1 (sub_eq_zero.mp h1)

end Helpers

/-! ## Section 2: Diagonal Galois Theory & Pseudo-Reflection Quotient on `ZMod e × ZMod e` -/

section DiagonalGalois

/-- The anisotropic bivariate substitution `f(u, v) ↦ f(u^{k₁}, v^{k₂})` on
`PowerSeries (PowerSeries C)`. -/
noncomputable def powNXY (C : Type*) [Field C] (k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    PowerSeries (PowerSeries C) →+* PowerSeries (PowerSeries C) :=
  (powN1 (PowerSeries C) k₂ hk₂).comp (PowerSeries.map (powN1 C k₁ hk₁))

lemma coeff_powNXY (C : Type*) [Field C] (k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (f : PowerSeries (PowerSeries C)) (a b : ℕ) :
    PowerSeries.coeff a (PowerSeries.coeff b (powNXY C k₁ k₂ hk₁ hk₂ f)) =
      if k₂ ∣ b then (if k₁ ∣ a then PowerSeries.coeff (a / k₁) (PowerSeries.coeff (b / k₂) f) else 0)
      else 0 := by
  simp only [powNXY, RingHom.comp_apply, coeff_powN1]
  split_ifs with hb ha
  · simp [PowerSeries.coeff_map, coeff_powN1, ha]
  · simp [PowerSeries.coeff_map, coeff_powN1, ha]
  · simp

lemma powNXY_injective (C : Type*) [Field C] (k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    Function.Injective (powNXY C k₁ k₂ hk₁ hk₂) := by
  intro f g hfg
  ext b a
  have h := congr_arg (fun s => PowerSeries.coeff (k₁ * a) (PowerSeries.coeff (k₂ * b) s)) hfg
  simp only [coeff_powNXY, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left _ hk₁, Nat.mul_div_cancel_left _ hk₂] at h
  exact h

/-- Any subgroup `H` of `ZMod e` (`e > 0`) of cardinality `k` satisfies `k ∣ e`, `0 < k`, and
`∀ x : ZMod e, x ∈ H ↔ k • x = 0`! -/
lemma addSubgroup_zmod_iff_smul_eq_zero {e : ℕ} [NeZero e] (H : AddSubgroup (ZMod e)) :
    let k := Nat.card H
    0 < k ∧ k ∣ e ∧ (∀ x : ZMod e, x ∈ H ↔ k • x = 0) := by
  intro k
  have hk_pos : 0 < k := Nat.card_pos
  have hk_dvd : k ∣ e := by
    have h1 : Nat.card H ∣ Nat.card (ZMod e) := AddSubgroup.card_addSubgroup_dvd_card H
    simpa [Nat.card_eq_fintype_card, ZMod.card] using h1
  refine ⟨hk_pos, hk_dvd, ?_⟩
  let T : Finset (ZMod e) := Finset.univ.filter (fun x : ZMod e => k • x = 0)
  have hH_sub_T : ∀ x : ZMod e, x ∈ H → x ∈ T := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdvd_ord : addOrderOf (⟨x, hx⟩ : H) ∣ k := addOrderOf_dvd_natCard (⟨x, hx⟩ : H)
    obtain ⟨t, ht⟩ := hdvd_ord
    have h1 : k • (⟨x, hx⟩ : H) = 0 := by
      rw [ht, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    exact congr_arg Subtype.val h1
  obtain ⟨d, hd⟩ := hk_dvd
  have hd_pos : 0 < d := by
    have he_pos : 0 < e := NeZero.pos e
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd
    omega
  have hT_eq : T = (Finset.range k).image (fun j : ℕ => ((j * d : ℕ) : ZMod e)) := by
    ext x
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hkx
      rw [nsmul_eq_mul] at hkx
      have hkx' : ((k * x.val : ℕ) : ZMod e) = 0 := by simpa [ZMod.natCast_zmod_val] using hkx
      rw [ZMod.natCast_eq_zero_iff] at hkx'
      have hd_dvd : d ∣ x.val := by
        obtain ⟨t, ht⟩ := hkx'
        refine ⟨t, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hk_pos
        calc k * x.val = e * t := ht
          _ = k * (d * t) := by rw [hd]; ring
      obtain ⟨j, hj⟩ := hd_dvd
      have hjk : j < k := by
        have hxlt : x.val < e := x.val_lt
        rw [hj, hd] at hxlt
        nlinarith
      refine ⟨j, hjk, ?_⟩
      have : j * d = x.val := by linarith
      rw [this, ZMod.natCast_zmod_val]
    · rintro ⟨j, _, rfl⟩
      rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      refine ⟨j, ?_⟩
      rw [hd]; ring
  have hT_card : T.card = k := by
    rw [hT_eq, Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁' : j₁ < k := Finset.mem_coe.mp hj₁ |> Finset.mem_range.mp
    have hj₂' : j₂ < k := Finset.mem_coe.mp hj₂ |> Finset.mem_range.mp
    have h1 : (j₁ * d) % e = (j₂ * d) % e := by
      have hval := congr_arg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      exact hval
    rw [Nat.mod_eq_of_lt (by rw [hd]; nlinarith), Nat.mod_eq_of_lt (by rw [hd]; nlinarith)] at h1
    exact Nat.eq_of_mul_eq_mul_right hd_pos h1
  classical
  let Hfin : Finset (ZMod e) := Finset.univ.filter (fun x => x ∈ H)
  have hHfin_sub : Hfin ⊆ T := fun x hx => hH_sub_T x (Finset.mem_filter.mp hx).2
  have hHfin_card : Hfin.card = k := by
    rw [← Fintype.card_coe]
    have : Nat.card H = Fintype.card H := Nat.card_eq_fintype_card
    rw [show k = Fintype.card H from this]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have heq_fin : Hfin = T := Finset.eq_of_subset_of_card_le hHfin_sub (by omega)
  intro x
  constructor
  · intro hx; exact (Finset.mem_filter.mp (hH_sub_T x hx)).2
  · intro hkx
    have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx⟩
    rw [← heq_fin] at hxT
    exact (Finset.mem_filter.mp hxT).2

/-- **Pseudo-Reflection Elimination on `ZMod e × ZMod e`**:
For ANY subgroup `H ≤ ZMod e × ZMod e` (`e > 0`), there exist positive divisors `k₁, k₂, n ∣ e`
and `q < n` with `Nat.Coprime n q` (and `1 ≤ q` whenever `2 ≤ n`) such that for EVERY `(i, j) : ℕ × ℕ`:
`(∀ (a, b) ∈ H, a * (i : ZMod e) + b * (j : ZMod e) = 0)`
iff `k₁ ∣ i ∧ k₂ ∣ j ∧ n ∣ (i / k₁) + q * (j / k₂)`! -/
theorem subgroup_zmod_prod_cyclic_normal_form {e : ℕ} [NeZero e]
    (H : AddSubgroup (ZMod e × ZMod e)) :
    ∃ (k₁ k₂ n q : ℕ), 0 < k₁ ∧ 0 < k₂ ∧ 0 < n ∧ q < n ∧ Nat.Coprime n q ∧
      ∀ i j : ℕ,
        (∀ p ∈ H, p.1 * (i : ZMod e) + p.2 * (j : ZMod e) = 0) ↔
          (k₁ ∣ i ∧ k₂ ∣ j ∧ n ∣ (i / k₁) + q * (j / k₂)) := by
  have he_pos : 0 < e := NeZero.pos e
  let H₁ : AddSubgroup (ZMod e) :=
    { carrier := { a | (a, 0) ∈ H }
      zero_mem' := H.zero_mem
      add_mem' := fun {a₁ a₂} h₁ h₂ => by simpa using H.add_mem h₁ h₂
      neg_mem' := fun {a} h => by simpa using H.neg_mem h }
  let H₂ : AddSubgroup (ZMod e) :=
    { carrier := { b | (0, b) ∈ H }
      zero_mem' := H.zero_mem
      add_mem' := fun {b₁ b₂} h₁ h₂ => by simpa using H.add_mem h₁ h₂
      neg_mem' := fun {b} h => by simpa using H.neg_mem h }
  obtain ⟨hk₁_pos, hk₁_dvd, hH₁_iff⟩ := addSubgroup_zmod_iff_smul_eq_zero H₁
  obtain ⟨hk₂_pos, hk₂_dvd, hH₂_iff⟩ := addSubgroup_zmod_iff_smul_eq_zero H₂
  let k₁ : ℕ := Nat.card H₁
  let k₂ : ℕ := Nat.card H₂
  -- Characterize orthogonality to `H₁` (`k₁ ∣ i`) and `H₂` (`k₂ ∣ j`).
  have horth₁ : ∀ i : ℕ, (∀ a ∈ H₁, a * (i : ZMod e) = 0) ↔ k₁ ∣ i := by
    obtain ⟨d₁, hd₁⟩ := hk₁_dvd
    have hd₁_pos : 0 < d₁ := by
      by_contra h0
      have hd0 : d₁ = 0 := by omega
      rw [hd0, mul_zero] at hd₁
      omega
    have hd₁_mem : (d₁ : ZMod e) ∈ H₁ := by
      rw [hH₁_iff, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨1, by rw [mul_one]; exact hd₁.symm⟩
    intro i
    constructor
    · intro hall
      have h0 := hall (d₁ : ZMod e) hd₁_mem
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
      obtain ⟨t, ht⟩ := h0
      refine ⟨t, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hd₁_pos
      calc d₁ * i = e * t := ht
        _ = d₁ * (k₁ * t) := by rw [hd₁]; ring
    · rintro ⟨t, rfl⟩ a ha
      have hka : k₁ • a = 0 := (hH₁_iff a).mp ha
      rw [Nat.cast_mul, ← mul_assoc, mul_comm a (k₁ : ZMod e), ← nsmul_eq_mul, hka, zero_mul]
  have horth₂ : ∀ j : ℕ, (∀ b ∈ H₂, b * (j : ZMod e) = 0) ↔ k₂ ∣ j := by
    obtain ⟨d₂, hd₂⟩ := hk₂_dvd
    have hd₂_pos : 0 < d₂ := by
      by_contra h0
      have hd0 : d₂ = 0 := by omega
      rw [hd0, mul_zero] at hd₂
      omega
    have hd₂_mem : (d₂ : ZMod e) ∈ H₂ := by
      rw [hH₂_iff, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨1, by rw [mul_one]; exact hd₂.symm⟩
    intro j
    constructor
    · intro hall
      have h0 := hall (d₂ : ZMod e) hd₂_mem
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
      obtain ⟨t, ht⟩ := h0
      refine ⟨t, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hd₂_pos
      calc d₂ * j = e * t := ht
        _ = d₂ * (k₂ * t) := by rw [hd₂]; ring
    · rintro ⟨t, rfl⟩ b hb
      have hkb : k₂ • b = 0 := (hH₂_iff b).mp hb
      rw [Nat.cast_mul, ← mul_assoc, mul_comm b (k₂ : ZMod e), ← nsmul_eq_mul, hkb, zero_mul]
  -- Scaled subgroup `H' = {(k₁ • a, k₂ • b) | (a, b) ∈ H} ≤ ZMod e × ZMod e`.
  let scale : (ZMod e × ZMod e) →+ (ZMod e × ZMod e) :=
    { toFun := fun p => (k₁ • p.1, k₂ • p.2)
      map_zero' := by simp
      map_add' := fun p q => by ext <;> simp [smul_add] }
  let H' : AddSubgroup (ZMod e × ZMod e) := H.map scale
  -- Both coordinate projections are INJECTIVE on `H'`!
  have hfst_zero : ∀ p ∈ H', p.2 = 0 → p.1 = 0 := by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩ hb0
    change k₂ • b = 0 at hb0
    have hb_H₂ : b ∈ H₂ := (hH₂_iff b).mpr hb0
    have ha_H₁ : a ∈ H₁ := by
      change (a, 0) ∈ H
      have hsub : (a, b) - (0, b) ∈ H := H.sub_mem hab hb_H₂
      simpa using hsub
    exact (hH₁_iff a).mp ha_H₁
  have hsnd_zero : ∀ p ∈ H', p.1 = 0 → p.2 = 0 := by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩ ha0
    change k₁ • a = 0 at ha0
    have ha_H₁ : a ∈ H₁ := (hH₁_iff a).mpr ha0
    have hb_H₂ : b ∈ H₂ := by
      change (0, b) ∈ H
      have hsub : (a, b) - (a, 0) ∈ H := H.sub_mem hab ha_H₁
      simpa using hsub
    exact (hH₂_iff b).mp hb_H₂
  -- Image `P₁ := H'.map fst ≤ ZMod e` has cardinality `n = Nat.card H'` (`n ∣ e`).
  let P₁ : AddSubgroup (ZMod e) := H'.map (AddMonoidHom.fst (ZMod e) (ZMod e))
  obtain ⟨hn_pos, hn_dvd, hP₁_iff⟩ := addSubgroup_zmod_iff_smul_eq_zero P₁
  let n : ℕ := Nat.card P₁
  obtain ⟨d, hd⟩ := hn_dvd
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd
    omega
  have hd_P₁ : (d : ZMod e) ∈ P₁ := by
    rw [hP₁_iff, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨1, by rw [mul_one]; exact hd.symm⟩
  obtain ⟨g, hg_mem, hg_fst_raw⟩ := hd_P₁
  have hg_fst : g.1 = (d : ZMod e) := hg_fst_raw
  -- Since `n • g.1 = 0` and `fst` is injective on `H'`, `n • g = 0`, so `n • g.2 = 0`!
  have hng : n • g = 0 := by
    have hng_mem : n • g ∈ H' := H'.nsmul_mem hg_mem n
    have h1 : (n • g).1 = 0 := by
      change n • g.1 = 0
      rw [hg_fst, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨1, by rw [mul_one]; exact hd.symm⟩
    exact Prod.ext h1 (hsnd_zero (n • g) hng_mem h1)
  -- Since `n • g.2 = 0`, `d ∣ g.2.val`; write `g.2.val = q' * d`.
  have hd_dvd_g2 : d ∣ g.2.val := by
    have h2 : n • g.2 = 0 := congr_arg Prod.snd hng
    rw [nsmul_eq_mul] at h2
    have h2' : ((n * g.2.val : ℕ) : ZMod e) = 0 := by simpa [ZMod.natCast_zmod_val] using h2
    rw [ZMod.natCast_eq_zero_iff] at h2'
    obtain ⟨t, ht⟩ := h2'
    refine ⟨t, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hn_pos
    calc n * g.2.val = e * t := ht
      _ = n * (d * t) := by rw [hd]; ring
  obtain ⟨q', hq'⟩ := hd_dvd_g2
  let q : ℕ := q' % n
  have hq_lt : q < n := Nat.mod_lt q' hn_pos
  have hg2_eq : g.2 = ((q * d : ℕ) : ZMod e) := by
    have hval : g.2 = ((d * q' : ℕ) : ZMod e) := by rw [← hq', ZMod.natCast_zmod_val]
    rw [hval]
    have hdivmod := Nat.div_add_mod q' n
    have hcalc : d * q' = q * d + e * (q' / n) := by
      rw [hd]; dsimp only [q]; nlinarith
    rw [hcalc, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  -- `g` generates ALL of `H'` (since every `p ∈ H'` has `p.1 ∈ P₁`, so `p.1 = m • d = (m • g).1`!).
  have hg_gen : ∀ p ∈ H', ∃ m : ℕ, p = m • g := by
    intro p hp
    have hp1 : p.1 ∈ P₁ := ⟨p, hp, rfl⟩
    have hnp1 : n • p.1 = 0 := (hP₁_iff p.1).mp hp1
    rw [nsmul_eq_mul] at hnp1
    have hnp1' : ((n * p.1.val : ℕ) : ZMod e) = 0 := by simpa [ZMod.natCast_zmod_val] using hnp1
    rw [ZMod.natCast_eq_zero_iff] at hnp1'
    have hd_dvd_p1 : d ∣ p.1.val := by
      obtain ⟨t, ht⟩ := hnp1'
      refine ⟨t, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hn_pos
      calc n * p.1.val = e * t := ht
        _ = n * (d * t) := by rw [hd]; ring
    obtain ⟨m, hm⟩ := hd_dvd_p1
    refine ⟨m, ?_⟩
    have hdiff_mem : p - m • g ∈ H' := H'.sub_mem hp (H'.nsmul_mem hg_mem m)
    have hdiff1 : (p - m • g).1 = 0 := by
      change p.1 - m • g.1 = 0
      rw [hg_fst, nsmul_eq_mul, ← Nat.cast_mul, mul_comm m d, ← hm, ZMod.natCast_zmod_val, sub_self]
    have hdiff2 : (p - m • g).2 = 0 := hsnd_zero _ hdiff_mem hdiff1
    exact sub_eq_zero.mp (Prod.ext hdiff1 hdiff2)
  -- `Nat.Coprime n q` (from injectivity of `snd` on `H'`!).
  have hcop : Nat.Coprime n q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let c := Nat.gcd n q
    have hc_pos : 0 < c := Nat.gcd_pos_of_pos_left q hn_pos
    have hc_n : c ∣ n := Nat.gcd_dvd_left n q
    have hc_q : c ∣ q := Nat.gcd_dvd_right n q
    obtain ⟨m, hm⟩ := hc_n
    obtain ⟨s, hs⟩ := hc_q
    have hmg_mem : m • g ∈ H' := H'.nsmul_mem hg_mem m
    have hmg2 : (m • g).2 = 0 := by
      change m • g.2 = 0
      rw [hg2_eq, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      refine ⟨s, ?_⟩
      calc m * (q * d) = m * ((c * s) * d) := by rw [hs]
        _ = (c * m) * d * s := by ring
        _ = n * d * s := by rw [← hm]
        _ = e * s := by rw [← hd]
    have hmg1 : (m • g).1 = 0 := hfst_zero _ hmg_mem hmg2
    change m • g.1 = 0 at hmg1
    rw [hg_fst, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hmg1
    obtain ⟨t, ht⟩ := hmg1
    have hn_dvd_m : n ∣ m := by
      refine ⟨t, ?_⟩
      apply Nat.eq_of_mul_eq_mul_right hd_pos
      calc m * d = e * t := ht
        _ = (n * t) * d := by rw [hd]; ring
    have hm_pos : 0 < m := by nlinarith
    have hle : n ≤ m := Nat.le_of_dvd hm_pos hn_dvd_m
    have : c = 1 := by nlinarith
    exact this
  refine ⟨k₁, k₂, n, q, hk₁_pos, hk₂_pos, hn_pos, hq_lt, hcop, fun i j => ?_⟩
  constructor
  · intro hall
    have hk₁i : k₁ ∣ i := (horth₁ i).mp fun a ha => by
      have h := hall (a, 0) ha; simpa using h
    have hk₂j : k₂ ∣ j := (horth₂ j).mp fun b hb => by
      have h := hall (0, b) hb; simpa using h
    refine ⟨hk₁i, hk₂j, ?_⟩
    obtain ⟨i', rfl⟩ := hk₁i
    obtain ⟨j', rfl⟩ := hk₂j
    rw [Nat.mul_div_cancel_left _ hk₁_pos, Nat.mul_div_cancel_left _ hk₂_pos]
    -- Evaluate orthogonality at `g = scale (a, b) ∈ H'`!
    obtain ⟨⟨a, b⟩, hab, hgab⟩ := hg_mem
    have h0 := hall (a, b) hab
    have h1 : g.1 * (i' : ZMod e) + g.2 * (j' : ZMod e) = 0 := by
      have hga : k₁ • a = g.1 := congr_arg Prod.fst hgab
      have hgb : k₂ • b = g.2 := congr_arg Prod.snd hgab
      rw [← hga, ← hgb, nsmul_eq_mul, nsmul_eq_mul]
      have h0' : a * ((k₁ : ZMod e) * (i' : ZMod e)) + b * ((k₂ : ZMod e) * (j' : ZMod e)) = 0 := by
        simpa [Nat.cast_mul] using h0
      linear_combination h0'
    rw [hg_fst, hg2_eq] at h1
    have h2 : ((d * (i' + q * j') : ℕ) : ZMod e) = 0 := by
      push_cast at h1 ⊢; linear_combination h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    obtain ⟨t, ht⟩ := h2
    refine ⟨t, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    calc d * (i' + q * j') = e * t := ht
      _ = d * (n * t) := by rw [hd]; ring
  · rintro ⟨hk₁i, hk₂j, hndvd⟩ p hp
    obtain ⟨i', rfl⟩ := hk₁i
    obtain ⟨j', rfl⟩ := hk₂j
    rw [Nat.mul_div_cancel_left _ hk₁_pos, Nat.mul_div_cancel_left _ hk₂_pos] at hndvd
    obtain ⟨m, hm⟩ := hg_gen (scale p) ⟨p, hp, rfl⟩
    have hm1 : k₁ • p.1 = m • g.1 := congr_arg Prod.fst hm
    have hm2 : k₂ • p.2 = m • g.2 := congr_arg Prod.snd hm
    calc p.1 * ((k₁ * i' : ℕ) : ZMod e) + p.2 * ((k₂ * j' : ℕ) : ZMod e)
        = (k₁ • p.1) * (i' : ZMod e) + (k₂ • p.2) * (j' : ZMod e) := by
          simp only [nsmul_eq_mul, Nat.cast_mul]; ring
      _ = (m • g.1) * (i' : ZMod e) + (m • g.2) * (j' : ZMod e) := by rw [hm1, hm2]
      _ = (m : ZMod e) * (g.1 * (i' : ZMod e) + g.2 * (j' : ZMod e)) := by
          simp only [nsmul_eq_mul]; ring
      _ = (m : ZMod e) * ((d * (i' + q * j') : ℕ) : ZMod e) := by
          rw [hg_fst, hg2_eq]; push_cast; ring
      _ = 0 := by
          obtain ⟨t, ht⟩ := hndvd
          have hz : ((d * (i' + q * j') : ℕ) : ZMod e) = 0 := by
            rw [ZMod.natCast_eq_zero_iff]
            refine ⟨t, ?_⟩
            rw [ht, hd]; ring
          rw [hz, mul_zero]

private lemma pow_eq_pow_of_modEq {C : Type*} [Field C] {e : ℕ} {ζ : C}
    (hζ : IsPrimitiveRoot ζ e) {m₁ m₂ : ℕ} (h : m₁ ≡ m₂ [MOD e]) :
    ζ ^ m₁ = ζ ^ m₂ := by
  have hred : ∀ m : ℕ, ζ ^ m = ζ ^ (m % e) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m e]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [hred m₁, hred m₂, h]

/-- The diagonal automorphism `σ_{a, b}` of `C⟦x⟧⟦y⟧` sending `x ↦ ζ^a x`, `y ↦ ζ^b y`
(for `IsPrimitiveRoot ζ e`). -/
noncomputable def diagAutSeries (C : Type*) [Field C] {e : ℕ} [NeZero e] {ζ : C}
    (hζ : IsPrimitiveRoot ζ e) (ab : ZMod e × ZMod e) :
    PowerSeries (PowerSeries C) ≃+* PowerSeries (PowerSeries C) :=
  let φ : (ZMod e × ZMod e) → (PowerSeries (PowerSeries C) →+* PowerSeries (PowerSeries C)) :=
    fun p =>
      { toFun := fun f => PowerSeries.mk fun b => PowerSeries.mk fun a =>
          ζ ^ (p.1.val * a + p.2.val * b) * PowerSeries.coeff a (PowerSeries.coeff b f)
        map_zero' := by ext b a; simp
        map_one' := by
          ext b a
          simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
          by_cases hb : b = 0
          · subst hb
            simp only [↓reduceIte, PowerSeries.coeff_one]
            by_cases ha : a = 0
            · subst ha; simp
            · simp [ha]
          · simp [hb]
        map_add' := fun f g => by
          ext b a; simp only [PowerSeries.coeff_mk, map_add, mul_add]
        map_mul' := fun f g => by
          ext b a
          simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun pb hpb => ?_
          rw [Finset.mem_antidiagonal] at hpb
          refine Finset.sum_congr rfl fun pa hpa => ?_
          rw [Finset.mem_antidiagonal] at hpa
          have hexp : p.1.val * a + p.2.val * b =
              (p.1.val * pa.1 + p.2.val * pb.1) + (p.1.val * pa.2 + p.2.val * pb.2) := by
            rw [← hpa, ← hpb]; ring
          rw [hexp, pow_add]; ring }
  have hcomp : ∀ p q : ZMod e × ZMod e, ∀ f, φ p (φ q f) = φ (p + q) f := by
    intro p q f
    ext b a
    simp only [φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
      ← mul_assoc, ← pow_add]
    congr 1
    apply pow_eq_pow_of_modEq hζ
    have h1 : (p.1 + q.1).val ≡ p.1.val + q.1.val [MOD e] := by
      rw [ZMod.val_add]; exact Nat.mod_modEq _ _
    have h2 : (p.2 + q.2).val ≡ p.2.val + q.2.val [MOD e] := by
      rw [ZMod.val_add]; exact Nat.mod_modEq _ _
    have hsum : (p.1.val * a + p.2.val * b) + (q.1.val * a + q.2.val * b) =
        (p.1.val + q.1.val) * a + (p.2.val + q.2.val) * b := by ring
    rw [hsum]
    exact (h1.symm.mul_right a).add (h2.symm.mul_right b)
  have hid : ∀ f, φ 0 f = f := by
    intro f; ext b a; simp [φ]
  { toFun := φ ab
    invFun := φ (-ab)
    left_inv := fun f => by rw [hcomp, neg_add_cancel, hid]
    right_inv := fun f => by rw [hcomp, add_neg_cancel, hid]
    map_mul' := map_mul (φ ab)
    map_add' := map_add (φ ab) }

lemma coeff_diagAutSeries (C : Type*) [Field C] {e : ℕ} [NeZero e] {ζ : C}
    (hζ : IsPrimitiveRoot ζ e) (ab : ZMod e × ZMod e) (f : PowerSeries (PowerSeries C)) (a b : ℕ) :
    PowerSeries.coeff a (PowerSeries.coeff b (diagAutSeries C hζ ab f)) =
      ζ ^ (ab.1.val * a + ab.2.val * b) * PowerSeries.coeff a (PowerSeries.coeff b f) := by
  simp [diagAutSeries]

lemma diagAutSeries_powN2 (C : Type*) [Field C] {e : ℕ} [NeZero e] {ζ : C}
    (hζ : IsPrimitiveRoot ζ e) (ab : ZMod e × ZMod e) (g : PowerSeries (PowerSeries C)) :
    diagAutSeries C hζ ab (powN2 C e (NeZero.pos e) g) = powN2 C e (NeZero.pos e) g := by
  ext b a
  rw [coeff_diagAutSeries, coeff_powN2]
  split_ifs with hb ha
  · obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    have hpow : ζ ^ (ab.1.val * (e * a') + ab.2.val * (e * b')) = 1 := by
      have : ab.1.val * (e * a') + ab.2.val * (e * b') = e * (ab.1.val * a' + ab.2.val * b') := by ring
      rw [this, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hpow, one_mul]
  · simp
  · simp

lemma diagAutSeries_add (C : Type*) [Field C] {e : ℕ} [NeZero e] {ζ : C}
    (hζ : IsPrimitiveRoot ζ e) (p q : ZMod e × ZMod e) (f : PowerSeries (PowerSeries C)) :
    diagAutSeries C hζ p (diagAutSeries C hζ q f) = diagAutSeries C hζ (p + q) f := by
  ext b a
  simp only [coeff_diagAutSeries, ← mul_assoc, ← pow_add]
  congr 1
  apply pow_eq_pow_of_modEq hζ
  have h1 : (p.1 + q.1).val ≡ p.1.val + q.1.val [MOD e] := by
    rw [ZMod.val_add]; exact Nat.mod_modEq _ _
  have h2 : (p.2 + q.2).val ≡ p.2.val + q.2.val [MOD e] := by
    rw [ZMod.val_add]; exact Nat.mod_modEq _ _
  have hsum : (p.1.val * a + p.2.val * b) + (q.1.val * a + q.2.val * b) =
      (p.1.val + q.1.val) * a + (p.2.val + q.2.val) * b := by ring
  rw [hsum]
  exact (h1.symm.mul_right a).add (h2.symm.mul_right b)

/-- Fraction-field embedding induced by `powN2 C e he`. -/
noncomputable def powN2FracMap (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    FractionRing (PowerSeries (PowerSeries C)) →+* FractionRing (PowerSeries (PowerSeries C)) :=
  IsLocalization.map (M := nonZeroDivisors (PowerSeries (PowerSeries C)))
    (T := nonZeroDivisors (PowerSeries (PowerSeries C)))
    (S := FractionRing (PowerSeries (PowerSeries C)))
    (FractionRing (PowerSeries (PowerSeries C))) (powN2 C e he)
    (fun _ hx => mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff (powN2 C e he) (powN2_injective C e he)).mpr (nonZeroDivisors.ne_zero hx)))

/-- The subfield of `FractionRing (PowerSeries (PowerSeries C))` equal to the image of
`powN2FracMap C e he` (i.e. `C((x^e, y^e))` inside `C((x, y))`). Using a `Subfield` gives a unique
canonical `Algebra (powN2Subfield C e he) (FractionRing ...)` with zero clash against `Algebra.id`. -/
noncomputable def powN2Subfield (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    Subfield (FractionRing (PowerSeries (PowerSeries C))) :=
  (powN2FracMap C e he).fieldRange

/-- The intersection subring `PowerSeries (PowerSeries C) ∩ K_B` for an intermediate field `K_B`
between `powN2Subfield C e he` and `FractionRing (PowerSeries (PowerSeries C))`. -/
def powN2InterSubring {C : Type*} [Field C] {e : ℕ} {he : 0 < e}
    (K_B : IntermediateField (powN2Subfield C e he) (FractionRing (PowerSeries (PowerSeries C)))) :
    Subring (PowerSeries (PowerSeries C)) where
  carrier := { f | algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) f ∈ K_B }
  mul_mem' := fun {x y} hx hy => by
    change algebraMap _ _ (x * y) ∈ K_B; rw [map_mul]; exact K_B.mul_mem hx hy
  one_mem' := by
    change algebraMap _ _ 1 ∈ K_B; rw [map_one]; exact K_B.one_mem
  add_mem' := fun {x y} hx hy => by
    change algebraMap _ _ (x + y) ∈ K_B; rw [map_add]; exact K_B.add_mem hx hy
  zero_mem' := by
    change algebraMap _ _ 0 ∈ K_B; rw [map_zero]; exact K_B.zero_mem
  neg_mem' := fun {x} hx => by
    change algebraMap _ _ (-x) ∈ K_B; rw [map_neg]; exact K_B.neg_mem hx

/-- Lift of `diagAutSeries C hζ ab` to a field endomorphism of `FractionRing (PowerSeries (PowerSeries C))`. -/
noncomputable def diagAutFrac (C : Type*) [Field C] {e : ℕ} [NeZero e] {ζ : C}
    (hζ : IsPrimitiveRoot ζ e) (ab : ZMod e × ZMod e) :
    FractionRing (PowerSeries (PowerSeries C)) →+* FractionRing (PowerSeries (PowerSeries C)) :=
  IsLocalization.map
    (M := nonZeroDivisors (PowerSeries (PowerSeries C)))
    (T := nonZeroDivisors (PowerSeries (PowerSeries C)))
    (FractionRing (PowerSeries (PowerSeries C)))
    (diagAutSeries C hζ ab).toRingHom
    (fun _ hx => mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.ne_zero hx ((diagAutSeries C hζ ab).injective (by simpa using h0)))

theorem diagAutFrac_algebraMap (C : Type*) [Field C] {e : ℕ} [NeZero e] {ζ : C}
    (hζ : IsPrimitiveRoot ζ e) (ab : ZMod e × ZMod e) (f : PowerSeries (PowerSeries C)) :
    diagAutFrac C hζ ab (algebraMap (PowerSeries (PowerSeries C)) _ f) =
      algebraMap (PowerSeries (PowerSeries C)) _ (diagAutSeries C hζ ab f) := by
  exact IsLocalization.map_eq _ f

theorem diagAutFrac_comp (C : Type*) [Field C] {e : ℕ} [NeZero e] {ζ : C}
    (hζ : IsPrimitiveRoot ζ e) (p q : ZMod e × ZMod e)
    (z : FractionRing (PowerSeries (PowerSeries C))) :
    diagAutFrac C hζ p (diagAutFrac C hζ q z) = diagAutFrac C hζ (p + q) z := by
  obtain ⟨⟨f, g⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries (PowerSeries C))) z
  have hg0 : algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
      (diagAutSeries C hζ (p + q) g.1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries (PowerSeries C)) _)).mpr fun h0 =>
      nonZeroDivisors.ne_zero g.2 ((diagAutSeries C hζ (p + q)).injective (by simp [h0]))
  apply mul_right_cancel₀ hg0
  have h1 := congr_arg (fun w => diagAutFrac C hζ p (diagAutFrac C hζ q w)) hz
  simp only [map_mul, diagAutFrac_algebraMap, diagAutSeries_add] at h1
  have h2 := congr_arg (diagAutFrac C hζ (p + q)) hz
  simp only [map_mul, diagAutFrac_algebraMap] at h2
  rw [h1, ← h2]

theorem diagAutFrac_zero (C : Type*) [Field C] {e : ℕ} [NeZero e] {ζ : C}
    (hζ : IsPrimitiveRoot ζ e) (z : FractionRing (PowerSeries (PowerSeries C))) :
    diagAutFrac C hζ 0 z = z := by
  obtain ⟨⟨f, g⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries (PowerSeries C))) z
  have hg0 : algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) g.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries (PowerSeries C)) _)).mpr
      (nonZeroDivisors.ne_zero g.2)
  have h0_ser : ∀ h : PowerSeries (PowerSeries C), diagAutSeries C hζ 0 h = h := fun h => by
    ext b a; simp [coeff_diagAutSeries]
  apply mul_right_cancel₀ hg0
  have h1 := congr_arg (diagAutFrac C hζ 0) hz
  simp only [map_mul, diagAutFrac_algebraMap, h0_ser] at h1
  rw [h1, hz]

theorem diagAutFrac_fix_powN2Subfield (C : Type*) [Field C] {e : ℕ} (he : 0 < e) [NeZero e] {ζ : C}
    (hζ : IsPrimitiveRoot ζ e) (ab : ZMod e × ZMod e) (x : powN2Subfield C e he) :
    diagAutFrac C hζ ab x.1 = x.1 := by
  let A := PowerSeries (PowerSeries C)
  let K' := FractionRing A
  obtain ⟨y, hy⟩ := x.2
  rw [← hy]
  obtain ⟨⟨f, g⟩, hyfg⟩ := IsLocalization.surj (nonZeroDivisors A) y
  have hpow_eq : ∀ h : A, powN2FracMap C e he (algebraMap A K' h) =
      algebraMap A K' (powN2 C e he h) := fun h => IsLocalization.map_eq _ h
  have hg0 : powN2FracMap C e he (algebraMap A K' g.1) ≠ 0 := by
    rw [hpow_eq]
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K')).mpr
      ((map_ne_zero_iff (powN2 C e he) (powN2_injective C e he)).mpr (nonZeroDivisors.ne_zero g.2))
  apply mul_right_cancel₀ hg0
  have hfixA : ∀ h : A, diagAutFrac C hζ ab (powN2FracMap C e he (algebraMap A K' h)) =
      powN2FracMap C e he (algebraMap A K' h) := by
    intro h
    rw [hpow_eq, diagAutFrac_algebraMap, diagAutSeries_powN2]
  have h1 := congr_arg (fun w => diagAutFrac C hζ ab (powN2FracMap C e he w)) hyfg
  rw [map_mul, map_mul, hfixA g.1, hfixA f] at h1
  have h2 := congr_arg (powN2FracMap C e he) hyfg
  rw [map_mul] at h2
  rw [h1, ← h2]

/-- Lift of `diagAutSeries C hζ ab` to a Galois automorphism in
`Gal(FractionRing (PowerSeries (PowerSeries C)) / powN2Subfield C e he)`. -/
noncomputable def diagAutAlgEquiv (C : Type*) [Field C] {e : ℕ} (he : 0 < e) [NeZero e] {ζ : C}
    (hζ : IsPrimitiveRoot ζ e) (ab : ZMod e × ZMod e) :
    FractionRing (PowerSeries (PowerSeries C)) ≃ₐ[powN2Subfield C e he]
      FractionRing (PowerSeries (PowerSeries C)) where
  toFun := diagAutFrac C hζ ab
  invFun := diagAutFrac C hζ (-ab)
  left_inv z := by rw [diagAutFrac_comp, neg_add_cancel, diagAutFrac_zero]
  right_inv z := by rw [diagAutFrac_comp, add_neg_cancel, diagAutFrac_zero]
  map_mul' := map_mul (diagAutFrac C hζ ab)
  map_add' := map_add (diagAutFrac C hζ ab)
  commutes' x := diagAutFrac_fix_powN2Subfield C he hζ ab x

/-- **Galois Fixed-Subring Classification**:
View `C((x^e, y^e))` as `powN2Subfield C e he` inside `K' := FractionRing (PowerSeries (PowerSeries C))`.
Then `K' / powN2Subfield C e he` is Galois with `Gal(K' / powN2Subfield C e he) ≃ ZMod e × ZMod e`,
AND for ANY intermediate field `K_B` (`powN2Subfield C e he ⊆ K_B ⊆ K'`), the ring
`powN2InterSubring K_B` (`A' ∩ K_B`) is isomorphic either to `PowerSeries (PowerSeries C)` or to
`CyclicQuotientRing C n q` (`2 ≤ n`, `1 ≤ q < n`, `Nat.Coprime n q`)! -/
theorem invariant_subring_of_intermediateField_powN2
    (C : Type*) [Field C] [IsAlgClosed C]
    (e : ℕ) (he : 0 < e) (hne : (e : C) ≠ 0)
    (K_B : IntermediateField (powN2Subfield C e he) (FractionRing (PowerSeries (PowerSeries C)))) :
    Nonempty (powN2InterSubring K_B ≃+* PowerSeries (PowerSeries C)) ∨
      ∃ n q : ℕ, 2 ≤ n ∧ 1 ≤ q ∧ q < n ∧ Nat.Coprime n q ∧
        Nonempty (powN2InterSubring K_B ≃+* CyclicQuotientRing C n q) := by
  classical
  let A := PowerSeries (PowerSeries C)
  let K' := FractionRing A
  let K_A := powN2Subfield C e he
  let R_B := powN2InterSubring K_B
  let embA : A → K_A := fun h =>
    ⟨algebraMap A K' (powN2 C e he h), ⟨algebraMap A K' h, IsLocalization.map_eq _ h⟩⟩
  have : NeZero e := ⟨Nat.ne_of_gt he⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed C e he hne
  -- Step 1: `finrank K_A K' ≤ e^2` (since `eq_sum_slice2` spans `A'` over `A` by `e^2` monomials!).
  have hfin_K' : FiniteDimensional K_A K' ∧ Module.finrank K_A K' ≤ e * e := by
    let gens : Finset K' :=
      (Finset.range e ×ˢ Finset.range e).image fun p : ℕ × ℕ =>
        algebraMap A K' (mono2 C p.1 p.2)
    have hspan : Submodule.span K_A (gens : Set K') = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨⟨f, g⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors A) z
      have hmem_A' : ∀ h : A, algebraMap A K' h ∈ Submodule.span K_A (gens : Set K') := by
        intro h
        have hdecomp := eq_sum_slice2 C e he h
        rw [hdecomp, map_sum]
        refine Submodule.sum_mem _ fun i hi => ?_
        rw [map_sum]
        refine Submodule.sum_mem _ fun j hj => ?_
        rw [map_mul]
        have hpow_map : algebraMap A K' (powN2 C e he (slice2 C e h i j)) =
            algebraMap K_A K' (embA (slice2 C e h i j)) := rfl
        rw [hpow_map, mul_comm, ← Algebra.smul_def]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩)
      let g_norm : A := ∏ ab : ZMod e × ZMod e, diagAutSeries C hζ ab g
      have hg_norm_inv : ∀ ab : ZMod e × ZMod e, diagAutSeries C hζ ab g_norm = g_norm := by
        intro ab
        simp only [g_norm, map_prod]
        refine Fintype.prod_equiv (Equiv.addLeft ab) _ _ fun p => ?_
        exact diagAutSeries_add C hζ ab p g
      have hfixed_range : ∀ h : A,
          (∀ ab : ZMod e × ZMod e, diagAutSeries C hζ ab h = h) →
          ∃ h₀ : A, powN2 C e he h₀ = h := by
        intro h hfix
        refine ⟨slice2 C e h 0 0, ?_⟩
        ext b a
        rw [coeff_powN2, coeff_slice2]
        by_cases hb : e ∣ b
        · simp only [hb, ↓reduceIte]
          by_cases ha : e ∣ a
          · simp only [ha, ↓reduceIte]
            obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb
            simp [Nat.mul_div_cancel_left _ he]
          · simp only [ha, ↓reduceIte]
            symm
            by_contra hne0
            have h1 := congr_arg (fun s => PowerSeries.coeff a (PowerSeries.coeff b s))
              (hfix ((1 : ZMod e), 0))
            rw [coeff_diagAutSeries] at h1
            have hmul : (ζ ^ ((1 : ZMod e).val * a + (0 : ZMod e).val * b) - 1) *
                PowerSeries.coeff a (PowerSeries.coeff b h) = 0 := by
              linear_combination h1
            have hz1 : ζ ^ ((1 : ZMod e).val * a + (0 : ZMod e).val * b) = 1 :=
              sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne0)
            have hdvd := hζ.dvd_of_pow_eq_one _ hz1
            simp only [ZMod.val_zero, zero_mul, add_zero] at hdvd
            by_cases he1 : e = 1
            · subst he1; exact ha (one_dvd a)
            · have hval1 : (1 : ZMod e).val = 1 := ZMod.val_one'' he1
              rw [hval1, one_mul] at hdvd
              exact ha hdvd
        · simp only [hb, ↓reduceIte]
          symm
          by_contra hne0
          have h1 := congr_arg (fun s => PowerSeries.coeff a (PowerSeries.coeff b s))
            (hfix (0, (1 : ZMod e)))
          rw [coeff_diagAutSeries] at h1
          have hmul : (ζ ^ ((0 : ZMod e).val * a + (1 : ZMod e).val * b) - 1) *
              PowerSeries.coeff a (PowerSeries.coeff b h) = 0 := by
            linear_combination h1
          have hz1 : ζ ^ ((0 : ZMod e).val * a + (1 : ZMod e).val * b) = 1 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne0)
          have hdvd := hζ.dvd_of_pow_eq_one _ hz1
          simp only [ZMod.val_zero, zero_mul, zero_add] at hdvd
          by_cases he1 : e = 1
          · subst he1; exact hb (one_dvd b)
          · have hval1 : (1 : ZMod e).val = 1 := ZMod.val_one'' he1
            rw [hval1, one_mul] at hdvd
            exact hb hdvd
      obtain ⟨g₀, hg₀⟩ := hfixed_range g_norm hg_norm_inv
      let g_cof : A :=
        ∏ ab ∈ Finset.univ.erase (0 : ZMod e × ZMod e), diagAutSeries C hζ ab g
      have hg_prod : g.1 * g_cof = powN2 C e he g₀ := by
        rw [hg₀]
        dsimp only [g_norm, g_cof]
        have h0_eq : diagAutSeries C hζ 0 g.1 = g.1 := by
          ext b a; simp [coeff_diagAutSeries]
        calc g.1 * ∏ ab ∈ Finset.univ.erase (0 : ZMod e × ZMod e), diagAutSeries C hζ ab g.1
            = diagAutSeries C hζ 0 g.1 *
                ∏ ab ∈ Finset.univ.erase (0 : ZMod e × ZMod e), diagAutSeries C hζ ab g.1 := by
              rw [h0_eq]
          _ = ∏ ab : ZMod e × ZMod e, diagAutSeries C hζ ab g.1 :=
              Finset.mul_prod_erase Finset.univ (fun ab => diagAutSeries C hζ ab g.1)
                (Finset.mem_univ (0 : ZMod e × ZMod e))
      have hg₀_ne0 : g₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hg₀
        have hne_all : ∀ ab : ZMod e × ZMod e, diagAutSeries C hζ ab g.1 ≠ 0 := fun ab h =>
          nonZeroDivisors.ne_zero g.2
            ((map_eq_zero_iff (diagAutSeries C hζ ab) (diagAutSeries C hζ ab).injective).mp h)
        exact Finset.prod_ne_zero_iff.mpr (fun ab _ => hne_all ab) hg₀.symm
      have hz_eq : z = (algebraMap K_A K' (embA g₀))⁻¹ * algebraMap A K' (f * g_cof) := by
        have hg'_ne0 : algebraMap A K' g.1 ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective A K')).mpr (nonZeroDivisors.ne_zero g.2)
        have hg₀'_ne0 : algebraMap K_A K' (embA g₀) ≠ 0 :=
          (map_ne_zero_iff (algebraMap A K') (IsFractionRing.injective A K')).mpr
            ((map_ne_zero_iff (powN2 C e he) (powN2_injective C e he)).mpr hg₀_ne0)
        rw [eq_inv_mul_iff_mul_eq₀ hg₀'_ne0]
        apply mul_right_cancel₀ hg'_ne0
        have hmap_g₀ : algebraMap K_A K' (embA g₀) = algebraMap A K' (g.1 * g_cof) := by
          change algebraMap A K' (powN2 C e he g₀) = _
          rw [← hg_prod]
        rw [hmap_g₀, map_mul, map_mul]
        calc algebraMap A K' g.1 * algebraMap A K' g_cof * z * algebraMap A K' g.1
            = (z * algebraMap A K' g.1) * algebraMap A K' g_cof * algebraMap A K' g.1 := by ring
          _ = algebraMap A K' f * algebraMap A K' g_cof * algebraMap A K' g.1 := by rw [hz]
      rw [hz_eq, ← map_inv₀, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (hmem_A' (f * g_cof))
    have : FiniteDimensional K_A K' := Module.Finite.of_fg_top ⟨gens, hspan⟩
    refine ⟨this, ?_⟩
    have h1 := finrank_span_le_card (R := K_A) (gens : Set K')
    rw [hspan, finrank_top] at h1
    have h2 : (gens : Set K').toFinset.card ≤ e * e := by
      have hcard_gens : gens.card ≤ e * e :=
        (Finset.card_image_le).trans (by simp [Finset.card_product])
      simpa using hcard_gens
    simpa [Nat.card_eq_fintype_card] using h1.trans h2
  have : FiniteDimensional K_A K' := hfin_K'.1
  -- Step 2: `diagAutAlgEquiv` gives an injective hom `ZMod e × ZMod e ↪ Gal(K' / K_A)`.
  let liftAut : (ZMod e × ZMod e) → (K' ≃ₐ[K_A] K') := diagAutAlgEquiv C he hζ
  have hlift_apply : ∀ (ab : ZMod e × ZMod e) (f : A),
      liftAut ab (algebraMap A K' f) = algebraMap A K' (diagAutSeries C hζ ab f) :=
    fun ab f => diagAutFrac_algebraMap C hζ ab f
  have hlift_inj : Function.Injective liftAut := by
    intro p q hpq
    have hu : liftAut p (algebraMap A K' (mono2 C 1 0)) =
        liftAut q (algebraMap A K' (mono2 C 1 0)) :=
      congr_arg (fun σ : K' ≃ₐ[K_A] K' => σ (algebraMap A K' (mono2 C 1 0))) hpq
    have hv : liftAut p (algebraMap A K' (mono2 C 0 1)) =
        liftAut q (algebraMap A K' (mono2 C 0 1)) :=
      congr_arg (fun σ : K' ≃ₐ[K_A] K' => σ (algebraMap A K' (mono2 C 0 1))) hpq
    rw [hlift_apply, hlift_apply] at hu hv
    have hu' := IsFractionRing.injective A K' hu
    have hv' := IsFractionRing.injective A K' hv
    have hcu := congr_arg (fun s => PowerSeries.coeff 1 (PowerSeries.coeff 0 s)) hu'
    have hcv := congr_arg (fun s => PowerSeries.coeff 0 (PowerSeries.coeff 1 s)) hv'
    simp only [coeff_diagAutSeries, coeff_mono2_eq, and_self, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at hcu hcv
    have hpow_eq : ∀ a b : ZMod e, ζ ^ a.val = ζ ^ b.val → a = b := by
      intro a b h
      have hmod := hζ.pow_inj a.val_lt b.val_lt h
      exact (ZMod.val_injective e) hmod
    exact Prod.ext (hpow_eq p.1 q.1 hcu) (hpow_eq p.2 q.2 hcv)
  -- Step 3: `Nat.card Gal(K'/K_A) = finrank K_A K' = e^2`, so `IsGalois K_A K'` and `liftAut` is bijective!
  have hcard_ge : e * e ≤ Nat.card (K' ≃ₐ[K_A] K') := by
    rw [Nat.card_eq_fintype_card]
    have hcard_dom : Fintype.card (ZMod e × ZMod e) = e * e := by
      rw [Fintype.card_prod, ZMod.card]
    rw [← hcard_dom]
    exact Fintype.card_le_of_injective liftAut hlift_inj
  have hcard_le : Nat.card (K' ≃ₐ[K_A] K') ≤ Module.finrank K_A K' := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  have hcard_eq : Nat.card (K' ≃ₐ[K_A] K') = Module.finrank K_A K' :=
    le_antisymm hcard_le (hfin_K'.2.trans hcard_ge)
  have : IsGalois K_A K' := IsGalois.of_card_aut_eq_finrank K_A K' hcard_eq
  have hlift_bij : Function.Bijective liftAut := by
    refine ⟨hlift_inj, ?_⟩
    have hcard_eq2 : Fintype.card (ZMod e × ZMod e) = Fintype.card (K' ≃ₐ[K_A] K') := by
      have : Nat.card (K' ≃ₐ[K_A] K') = e * e := by omega
      rw [Nat.card_eq_fintype_card] at this
      rw [this, Fintype.card_prod, ZMod.card]
    exact (Fintype.bijective_iff_injective_and_card liftAut).mpr ⟨hlift_inj, hcard_eq2⟩ |>.2
  -- Step 4: Pull back `K_B.fixingSubgroup` along `liftAut` to an `AddSubgroup (ZMod e × ZMod e)`!
  have hlift_add : ∀ p q : ZMod e × ZMod e, liftAut (p + q) = (liftAut p).trans (liftAut q) := by
    intro p q
    ext z
    change diagAutFrac C hζ (p + q) z = diagAutFrac C hζ q (diagAutFrac C hζ p z)
    rw [diagAutFrac_comp, add_comm]
  have hlift_zero : liftAut 0 = AlgEquiv.refl := by
    ext z
    exact diagAutFrac_zero C hζ z
  let H : AddSubgroup (ZMod e × ZMod e) :=
    { carrier := { ab | liftAut ab ∈ K_B.fixingSubgroup }
      zero_mem' := by change liftAut 0 ∈ K_B.fixingSubgroup; rw [hlift_zero]; exact Subgroup.one_mem _
      add_mem' := fun {p q} hp hq => by
        change liftAut (p + q) ∈ K_B.fixingSubgroup
        rw [hlift_add]
        -- `p.trans q = q * p` in `AlgEquiv.aut`.
        exact Subgroup.mul_mem _ hq hp
      neg_mem' := fun {p} hp => by
        change liftAut (-p) ∈ K_B.fixingSubgroup
        have hinv : liftAut (-p) = (liftAut p)⁻¹ := by
          apply mul_right_cancel (b := liftAut p)
          rw [inv_mul_cancel]
          have h := hlift_add p (-p)
          rw [add_neg_cancel, hlift_zero] at h
          exact h.symm
        rw [hinv]; exact Subgroup.inv_mem _ hp }
  -- Characterize `f ∈ R_B` by coefficients using `IsGalois.fixedField_fixingSubgroup`!
  have hRB_iff : ∀ f : PowerSeries (PowerSeries C), f ∈ R_B ↔
      ∀ a b : ℕ, PowerSeries.coeff a (PowerSeries.coeff b f) ≠ 0 →
        ∀ p ∈ H, p.1 * (a : ZMod e) + p.2 * (b : ZMod e) = 0 := by
    intro f
    have hfix_iff : f ∈ R_B ↔ ∀ p ∈ H, diagAutSeries C hζ p f = f := by
      change algebraMap (PowerSeries (PowerSeries C)) K' f ∈ K_B ↔ _
      rw [← IsGalois.fixedField_fixingSubgroup K_B, IntermediateField.mem_fixedField_iff]
      constructor
      · intro h p hp
        have h1 := h (liftAut p) hp
        rw [hlift_apply] at h1
        exact IsFractionRing.injective _ K' h1
      · intro h σ hσ
        obtain ⟨p, rfl⟩ := hlift_bij.2 σ
        rw [hlift_apply, h p hσ]
    rw [hfix_iff]
    constructor
    · intro h a b hab p hp
      have h1 := congr_arg (fun s => PowerSeries.coeff a (PowerSeries.coeff b s)) (h p hp)
      rw [coeff_diagAutSeries] at h1
      have hmul : (ζ ^ (p.1.val * a + p.2.val * b) - 1) *
          PowerSeries.coeff a (PowerSeries.coeff b f) = 0 := by linear_combination h1
      have hz1 : ζ ^ (p.1.val * a + p.2.val * b) = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hab)
      have hdvd := hζ.dvd_of_pow_eq_one _ hz1
      have hzero : ((p.1.val * a + p.2.val * b : ℕ) : ZMod e) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simpa [ZMod.natCast_zmod_val] using hzero
    · intro h p hp
      ext b a
      rw [coeff_diagAutSeries]
      by_cases hab : PowerSeries.coeff a (PowerSeries.coeff b f) = 0
      · rw [hab, mul_zero]
      · have hz0 := h a b hab p hp
        have hz0' : ((p.1.val * a + p.2.val * b : ℕ) : ZMod e) = 0 := by
          simpa [ZMod.natCast_zmod_val] using hz0
        have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hz0'
        obtain ⟨t, ht⟩ := hdvd
        rw [ht, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  -- Step 5: Apply `subgroup_zmod_prod_cyclic_normal_form H` and match via `powNXY`!
  obtain ⟨k₁, k₂, n, q, hk₁, hk₂, hn_pos, hq_lt, hcop, hchar⟩ :=
    subgroup_zmod_prod_cyclic_normal_form H
  by_cases hn1 : n = 1
  · left
    -- `powNXY C k₁ k₂ : C⟦x₁⟧⟦y₁⟧ ≃+* R_B`!
    have hmem : ∀ g : PowerSeries (PowerSeries C), powNXY C k₁ k₂ hk₁ hk₂ g ∈ R_B := by
      intro g
      rw [hRB_iff]
      intro a b hab
      rw [coeff_powNXY] at hab
      have hk₂b : k₂ ∣ b := by by_contra h; simp [h] at hab
      have hk₁a : k₁ ∣ a := by by_contra h; simp [hk₂b, h] at hab
      exact (hchar a b).mpr ⟨hk₁a, hk₂b, by rw [hn1]; exact one_dvd _⟩
    let φ : PowerSeries (PowerSeries C) →+* R_B := (powNXY C k₁ k₂ hk₁ hk₂).codRestrict R_B hmem
    have hφ_inj : Function.Injective φ := fun g₁ g₂ h =>
      powNXY_injective C k₁ k₂ hk₁ hk₂ (congr_arg Subtype.val h)
    have hφ_surj : Function.Surjective φ := by
      intro f
      let g : PowerSeries (PowerSeries C) :=
        PowerSeries.mk fun b => PowerSeries.mk fun a =>
          PowerSeries.coeff (k₁ * a) (PowerSeries.coeff (k₂ * b) f.1)
      refine ⟨g, Subtype.ext ?_⟩
      ext b a
      change PowerSeries.coeff a (PowerSeries.coeff b (powNXY C k₁ k₂ hk₁ hk₂ g)) = _
      rw [coeff_powNXY]
      by_cases hb : k₂ ∣ b
      · by_cases ha : k₁ ∣ a
        · simp only [hb, ha, ↓reduceIte, g, PowerSeries.coeff_mk]
          rw [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]
        · simp only [hb, ha, ↓reduceIte]
          symm; by_contra hne0
          exact ha ((hchar a b).mp ((hRB_iff f.1).mp f.2 a b hne0)).1
      · simp only [hb, ↓reduceIte]
        symm; by_contra hne0
        exact hb ((hchar a b).mp ((hRB_iff f.1).mp f.2 a b hne0)).2.1
    exact ⟨(RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩
  · right
    have hn2 : 2 ≤ n := by omega
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, Nat.coprime_zero_right] at hcop
      omega
    refine ⟨n, q, hn2, hq1, hq_lt, hcop, ?_⟩
    -- `powNXY C k₁ k₂` restricts to `CyclicQuotientRing C n q ≃+* R_B`!
    have hmem : ∀ g : CyclicQuotientRing C n q, powNXY C k₁ k₂ hk₁ hk₂ g.1 ∈ R_B := by
      intro g
      rw [hRB_iff]
      intro a b hab
      rw [coeff_powNXY] at hab
      have hk₂b : k₂ ∣ b := by by_contra h; simp [h] at hab
      have hk₁a : k₁ ∣ a := by by_contra h; simp [hk₂b, h] at hab
      simp only [hk₂b, hk₁a, ↓reduceIte] at hab
      exact (hchar a b).mpr ⟨hk₁a, hk₂b, g.2 (a / k₁) (b / k₂) hab⟩
    let φ : CyclicQuotientRing C n q →+* R_B :=
      { toFun := fun g => ⟨powNXY C k₁ k₂ hk₁ hk₂ g.1, hmem g⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun g₁ g₂ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun g₁ g₂ => Subtype.ext (map_add _ _ _) }
    have hφ_inj : Function.Injective φ := fun g₁ g₂ h =>
      Subtype.ext (powNXY_injective C k₁ k₂ hk₁ hk₂ (congr_arg Subtype.val h))
    have hφ_surj : Function.Surjective φ := by
      intro f
      let g : PowerSeries (PowerSeries C) :=
        PowerSeries.mk fun b => PowerSeries.mk fun a =>
          PowerSeries.coeff (k₁ * a) (PowerSeries.coeff (k₂ * b) f.1)
      have hg_mem : g ∈ CyclicQuotientRing C n q := by
        intro a b hab
        simp only [g, PowerSeries.coeff_mk] at hab
        have h := ((hchar (k₁ * a) (k₂ * b)).mp ((hRB_iff f.1).mp f.2 (k₁ * a) (k₂ * b) hab)).2.2
        rwa [Nat.mul_div_cancel_left _ hk₁, Nat.mul_div_cancel_left _ hk₂] at h
      refine ⟨⟨g, hg_mem⟩, Subtype.ext ?_⟩
      ext b a
      change PowerSeries.coeff a (PowerSeries.coeff b (powNXY C k₁ k₂ hk₁ hk₂ g)) = _
      rw [coeff_powNXY]
      by_cases hb : k₂ ∣ b
      · by_cases ha : k₁ ∣ a
        · simp only [hb, ha, ↓reduceIte, g, PowerSeries.coeff_mk]
          rw [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]
        · simp only [hb, ha, ↓reduceIte]
          symm; by_contra hne0
          exact ha ((hchar a b).mp ((hRB_iff f.1).mp f.2 a b hne0)).1
      · simp only [hb, ↓reduceIte]
        symm; by_contra hne0
        exact hb ((hchar a b).mp ((hRB_iff f.1).mp f.2 a b hne0)).2.1
    exact ⟨(RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩

end DiagonalGalois

/-! ### Section 3: Unified 1D Tame Abhyankar for DVRs -/

section DVRUnramified

open IsLocalRing

/-- The canonical `(V ⧸ maximalIdeal V)`-algebra structure on `B ⧸ Q` when `algebraMap V B π ∈ Q`
for a uniformizer `π` of a DVR `V`. -/
@[instance_reducible]
noncomputable def dvrQuotientAlg {V B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing B] [Algebra V B] {π : V} (hπ : Irreducible π)
    (Q : Ideal B) (hπQ : algebraMap V B π ∈ Q) :
    Algebra (V ⧸ maximalIdeal V) (B ⧸ Q) :=
  (Ideal.Quotient.lift (maximalIdeal V) ((Ideal.Quotient.mk Q).comp (algebraMap V B)) fun a ha => by
    have hm : maximalIdeal V = Ideal.span ({π} : Set V) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
    rw [hm, Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    change Ideal.Quotient.mk Q (algebraMap V B (π * c)) = 0
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ Q hπQ).toAlgebra

/-- The canonical `(V ⧸ m)`-algebra structure on `B ⧸ Ideal.map (algebraMap V B) m`. -/
@[instance_reducible]
noncomputable def quotMapAlg {V B : Type*} [CommRing V] [CommRing B] [Algebra V B] (m : Ideal V) :
    Algebra (V ⧸ m) (B ⧸ Ideal.map (algebraMap V B) m) :=
  (Ideal.Quotient.lift m ((Ideal.Quotient.mk (Ideal.map (algebraMap V B) m)).comp (algebraMap V B))
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)).toAlgebra

/-- If `E` is a local commutative `k`-algebra (`k` a field) and `α : E` is a root of a separable
polynomial `f : Polynomial k`, then `Algebra.adjoin k {α}` is `k`-algebra isomorphic to a quotient
field `Polynomial k ⧸ I` (`I` maximal) which is separable over `k`.
Proof: `ker(aeval α) = (g)` with `g ∣ f` separable; if `g = g₁ g₂` non-units, then
`IsCoprime g₁ g₂`, so `u g₁ + v g₂ = 1` in `k[X]`, and locality of `E` forces `aeval α g₁ = 0`
or `aeval α g₂ = 0`, contradicting `¬ IsUnit g₁, ¬ IsUnit g₂`. -/
theorem subalgebra_adjoin_root_separable_of_isLocalRing
    {k E : Type*} [Field k] [CommRing E] [IsLocalRing E] [Algebra k E]
    (α : E) (f : Polynomial k) (hf_sep : f.Separable) (hf_root : Polynomial.aeval α f = 0) :
    ∃ (I : Ideal (Polynomial k)) (_ : I.IsMaximal),
      letI := Ideal.Quotient.field I
      Algebra.IsSeparable k (Polynomial k ⧸ I) ∧
      Nonempty ((Polynomial k ⧸ I) ≃ₐ[k] Algebra.adjoin k ({α} : Set E)) := by
  classical
  let φ : Polynomial k →ₐ[k] E := Polynomial.aeval α
  let I : Ideal (Polynomial k) := RingHom.ker φ.toRingHom
  let g : Polynomial k := Submodule.IsPrincipal.generator I
  have hI_eq : I = Ideal.span ({g} : Set (Polynomial k)) :=
    (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hf_mem : f ∈ I := by
    change Polynomial.aeval α f = 0; exact hf_root
  have hgf : g ∣ f := by
    rw [hI_eq, Ideal.mem_span_singleton] at hf_mem; exact hf_mem
  have hg_sep : g.Separable := by
    obtain ⟨h, rfl⟩ := hgf
    obtain ⟨u, v, huv⟩ := hf_sep
    refine ⟨u * h + v * Polynomial.derivative h, v * h, ?_⟩
    rw [Polynomial.derivative_mul] at huv
    linear_combination huv
  have hg_ne0 : g ≠ 0 := by
    intro h0
    rw [h0] at hg_sep
    obtain ⟨u, v, huv⟩ := hg_sep
    simp only [mul_zero, Polynomial.derivative_zero, add_zero] at huv
    exact zero_ne_one huv
  have hg_nu : ¬ IsUnit g := by
    intro hu
    have h1I : (1 : Polynomial k) ∈ I := by
      rw [hI_eq, Ideal.mem_span_singleton]; exact hu.dvd
    have : φ 1 = 0 := h1I
    simp at this
  have hg_irr : Irreducible g := by
    refine ⟨hg_nu, fun g₁ g₂ hmul => ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hnu₁, hnu₂⟩ := hnot
    -- `g = g₁ * g₂` is separable, hence `IsCoprime g₁ g₂`!
    have hcop : IsCoprime g₁ g₂ := by
      obtain ⟨a, b, hab⟩ := hg_sep
      rw [hmul, Polynomial.derivative_mul] at hab
      refine ⟨a * g₂ + b * Polynomial.derivative g₂, b * Polynomial.derivative g₁, ?_⟩
      linear_combination hab
    obtain ⟨u, v, huv⟩ := hcop
    have hadd1 : φ (u * g₁) + φ (v * g₂) = 1 := by
      rw [← map_add, huv, map_one]
    have hu_or : IsUnit (φ (u * g₁)) ∨ IsUnit (φ (v * g₂)) :=
      IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hadd1.symm ▸ isUnit_one)
    have hfg : φ g = 0 := by
      have hgI : g ∈ I := by rw [hI_eq]; exact Ideal.subset_span (Set.mem_singleton g)
      exact hgI
    rcases hu_or with hu₁ | hu₂
    · have hprod0 : φ (u * g₁) * φ g₂ = 0 := by
        rw [← map_mul, mul_assoc, ← hmul, map_mul, hfg, mul_zero]
      have hg₂0 : φ g₂ = 0 := hu₁.mul_right_eq_zero.mp hprod0
      have hg₂I : g₂ ∈ I := hg₂0
      rw [hI_eq, Ideal.mem_span_singleton] at hg₂I
      obtain ⟨q, hq⟩ := hg₂I
      have h1 : g₂ * (1 - g₁ * q) = 0 := by
        calc g₂ * (1 - g₁ * q) = g₂ - (g₁ * g₂) * q := by ring
          _ = g₂ - g * q := by rw [← hmul]
          _ = 0 := sub_eq_zero.mpr hq
      have hg₂_ne0 : g₂ ≠ 0 := fun h => hg_ne0 (by rw [hmul, h, mul_zero])
      have hq1 : g₁ * q = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hg₂_ne0) |>.symm
      exact hnu₁ (isUnit_iff_exists_inv.mpr ⟨q, hq1⟩)
    · have hprod0 : φ (v * g₂) * φ g₁ = 0 := by
        rw [← map_mul]
        have : v * g₂ * g₁ = v * g := by rw [hmul]; ring
        rw [this, map_mul, hfg, mul_zero]
      have hg₁0 : φ g₁ = 0 := hu₂.mul_right_eq_zero.mp hprod0
      have hg₁I : g₁ ∈ I := hg₁0
      rw [hI_eq, Ideal.mem_span_singleton] at hg₁I
      obtain ⟨q, hq⟩ := hg₁I
      have h1 : g₁ * (1 - g₂ * q) = 0 := by
        calc g₁ * (1 - g₂ * q) = g₁ - (g₁ * g₂) * q := by ring
          _ = g₁ - g * q := by rw [← hmul]
          _ = 0 := sub_eq_zero.mpr hq
      have hg₁_ne0 : g₁ ≠ 0 := fun h => hg_ne0 (by rw [hmul, h, zero_mul])
      have hq1 : g₂ * q = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hg₁_ne0) |>.symm
      exact hnu₂ (isUnit_iff_exists_inv.mpr ⟨q, hq1⟩)
  have hI_max : I.IsMaximal := by
    rw [hI_eq]; exact PrincipalIdealRing.isMaximal_of_irreducible hg_irr
  let : Field (Polynomial k ⧸ I) := Ideal.Quotient.field I
  let K := Algebra.adjoin k ({α} : Set E)
  have hrange : φ.range = K := (Algebra.adjoin_singleton_eq_range_aeval k α).symm
  let ψ : Polynomial k →ₐ[k] K :=
    φ.codRestrict K fun p => hrange ▸ ⟨p, rfl⟩
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    rw [← hrange] at hy
    obtain ⟨p, rfl⟩ := hy
    exact ⟨p, rfl⟩
  have hψ_ker : RingHom.ker ψ.toRingHom = I := by
    ext p
    simp [ψ, I, Subtype.ext_iff]
  let e : (Polynomial k ⧸ I) ≃ₐ[k] K :=
    (Ideal.quotientEquivAlgOfEq k hψ_ker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hψ_surj)
  -- Separability on `Q := Polynomial k ⧸ I` (canonical `Ideal.Quotient.field I`!):
  have hsepQ : Algebra.IsSeparable k (Polynomial k ⧸ I) := by
    let Q := Polynomial k ⧸ I
    let x₀ : Q := Ideal.Quotient.mk I Polynomial.X
    have hx₀_aeval : ∀ p : Polynomial k, Polynomial.aeval x₀ p = Ideal.Quotient.mk I p := fun p => by
      have h1 : Polynomial.aeval x₀ p = Ideal.Quotient.mkₐ k I p := by
        conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
        rw [Polynomial.aeval_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow, Algebra.smul_def]
        rfl
      exact h1
    have hx₀_root : Polynomial.aeval x₀ f = 0 := by
      rw [hx₀_aeval]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hf_mem
    have hx₀_sep : IsSeparable k x₀ := by
      have hdvd : minpoly k x₀ ∣ f := minpoly.dvd k x₀ hx₀_root
      obtain ⟨q, hq⟩ := hdvd
      obtain ⟨u, v, huv⟩ := hf_sep
      rw [hq, Polynomial.derivative_mul] at huv
      exact ⟨u * q + v * Polynomial.derivative q, v * q, by linear_combination huv⟩
    have hadj_top : IntermediateField.adjoin k ({x₀} : Set Q) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← hx₀_aeval p, Polynomial.aeval_eq_sum_range]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (pow_mem (IntermediateField.mem_adjoin_simple_self k x₀) i)
    have hsep_adj : Algebra.IsSeparable k (IntermediateField.adjoin k ({x₀} : Set Q)) :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable k Q).mpr hx₀_sep
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin k ({x₀} : Set Q) := hadj_top ▸ trivial
    have hsy : IsSeparable k (⟨y, hy⟩ : IntermediateField.adjoin k ({x₀} : Set Q)) :=
      Algebra.IsSeparable.isSeparable k _
    have hmp : minpoly k (⟨y, hy⟩ : IntermediateField.adjoin k ({x₀} : Set Q)) = minpoly k y :=
      (minpoly.algHom_eq (IntermediateField.val (IntermediateField.adjoin k ({x₀} : Set Q)))
        Subtype.val_injective (⟨y, hy⟩ : IntermediateField.adjoin k ({x₀} : Set Q))).symm
    rwa [IsSeparable, ← hmp]
  exact ⟨I, hI_max, hsepQ, ⟨e⟩⟩

/-- Characteristic-free nilpotent trace vanishing: if `f : E →ₗ[κ] E` on a finite-dimensional
`κ`-vector space satisfies `f ∘ f = 0`, then `LinearMap.trace κ E f = 0`.
Proof: extend a basis of `ker f` to a basis of `E`; since `range f ≤ ker f`, every diagonal
entry of `f` in that basis is zero! -/
theorem linearMap_trace_eq_zero_of_comp_self_eq_zero
    {κ E : Type*} [Field κ] [AddCommGroup E] [Module κ E] [FiniteDimensional κ E]
    (f : E →ₗ[κ] E) (hf2 : f.comp f = 0) : LinearMap.trace κ E f = 0 := by
  classical
  let K : Submodule κ E := LinearMap.ker f
  have hrange : LinearMap.range f ≤ K := by
    rintro _ ⟨x, rfl⟩
    change f (f x) = 0
    exact LinearMap.congr_fun hf2 x
  obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
  let bK := Module.Basis.ofVectorSpace κ K
  let bL := Module.Basis.ofVectorSpace κ L
  have : Finite (Module.Basis.ofVectorSpaceIndex κ K) := inferInstance
  have : Finite (Module.Basis.ofVectorSpaceIndex κ L) := inferInstance
  let : Fintype (Module.Basis.ofVectorSpaceIndex κ K) := Fintype.ofFinite _
  let : Fintype (Module.Basis.ofVectorSpaceIndex κ L) := Fintype.ofFinite _
  let eKL : (K × L) ≃ₗ[κ] E := Submodule.prodEquivOfIsCompl K L hKL
  let b : Module.Basis (Module.Basis.ofVectorSpaceIndex κ K ⊕ Module.Basis.ofVectorSpaceIndex κ L) κ E :=
    (bK.prod bL).map eKL
  rw [LinearMap.trace_eq_matrix_trace κ b, Matrix.trace]
  refine Finset.sum_eq_zero fun idx _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have heKL_apply : ∀ (x : K) (y : L), eKL (x, y) = x.1 + y.1 := fun x y => rfl
  cases idx with
  | inl i =>
    have hb_mem : b (Sum.inl i) ∈ K := by
      have hb_eq : b (Sum.inl i) = eKL (bK i, 0) := by
        simp [b, Module.Basis.map_apply, Module.Basis.prod_apply]
      rw [hb_eq, heKL_apply, ZeroMemClass.coe_zero, add_zero]
      exact (bK i).2
    have hf0 : f (b (Sum.inl i)) = 0 := hb_mem
    rw [hf0, map_zero, Finsupp.zero_apply]
  | inr j =>
    have hfm : f (b (Sum.inr j)) ∈ K := hrange ⟨b (Sum.inr j), rfl⟩
    have heq : eKL.symm (f (b (Sum.inr j))) = (⟨f (b (Sum.inr j)), hfm⟩, 0) := by
      apply eKL.injective
      rw [LinearEquiv.apply_symm_apply, heKL_apply, ZeroMemClass.coe_zero, add_zero]
    change (bK.prod bL).repr (eKL.symm (f (b (Sum.inr j)))) (Sum.inr j) = 0
    rw [heq]
    simp [Module.Basis.prod_repr_inr]

/-- If `x ^ 2 = 0` in a finite-dimensional `κ`-algebra `E`, then `Algebra.trace κ E (x * y) = 0`
for every `y : E`. -/
theorem trace_mul_eq_zero_of_sq_eq_zero
    {κ E : Type*} [Field κ] [CommRing E] [Algebra κ E] [FiniteDimensional κ E]
    {x : E} (hx2 : x ^ 2 = 0) (y : E) : Algebra.trace κ E (x * y) = 0 := by
  change LinearMap.trace κ E (Algebra.lmul κ E (x * y)) = 0
  apply linearMap_trace_eq_zero_of_comp_self_eq_zero
  ext z
  simp only [LinearMap.comp_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', LinearMap.zero_apply]
  calc x * y * (x * y * z) = x ^ 2 * (y ^ 2 * z) := by ring
    _ = 0 := by rw [hx2, zero_mul]

/-- Reduction of the discriminant modulo a maximal ideal `m` of `V`:
if `B` is a free `V`-algebra with finite basis `b : Basis (Fin r) V B`, then the images
`b̄ i := mk (b i)` form a `(V ⧸ m)`-basis of `E := B ⧸ m B`, and
`mk (Algebra.discr V b) = Algebra.discr (V ⧸ m) b̄`. -/
theorem mk_discr_eq_discr_quotient
    {V B : Type*} [CommRing V] [CommRing B] [Algebra V B]
    (m : Ideal V) [m.IsMaximal] {r : ℕ} (b : Module.Basis (Fin r) V B) :
    letI : Algebra (V ⧸ m) (B ⧸ Ideal.map (algebraMap V B) m) := quotMapAlg m
    ∃ bbar : Module.Basis (Fin r) (V ⧸ m) (B ⧸ Ideal.map (algebraMap V B) m),
      (∀ i, bbar i = Ideal.Quotient.mk (Ideal.map (algebraMap V B) m) (b i)) ∧
      Ideal.Quotient.mk m (Algebra.discr V b) = Algebra.discr (V ⧸ m) bbar := by
  classical
  let κ := V ⧸ m
  let mB : Ideal B := Ideal.map (algebraMap V B) m
  let E := B ⧸ mB
  let : Field κ := Ideal.Quotient.field m
  let : Algebra κ E := quotMapAlg m
  have hsmul_mk : ∀ (a : V) (z : B),
      (Ideal.Quotient.mk m a) • (Ideal.Quotient.mk mB z) = Ideal.Quotient.mk mB (a • z) := by
    intro a z
    rw [Algebra.smul_def, Algebra.smul_def]
    change Ideal.Quotient.lift m ((Ideal.Quotient.mk mB).comp (algebraMap V B)) _ (Ideal.Quotient.mk m a) *
      Ideal.Quotient.mk mB z = Ideal.Quotient.mk mB (algebraMap V B a * z)
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, map_mul]
  have hrepr_mB : ∀ z ∈ mB, ∀ i : Fin r, b.repr z i ∈ m := by
    intro z hz
    refine Submodule.span_induction (p := fun w _ => ∀ i : Fin r, b.repr w i ∈ m) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, rfl⟩ i
      have h1 : algebraMap V B a = a • (1 : B) := by rw [Algebra.smul_def, mul_one]
      rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact m.mul_mem_right _ ha
    · intro i; simp
    · intro x y _ _ hx hy i; rw [map_add, Finsupp.add_apply]; exact m.add_mem (hx i) (hy i)
    · intro c x _ hx i
      have hx_eq : x = ∑ j : Fin r, b.repr x j • b j := (b.sum_repr x).symm
      have hcx : c • x = ∑ j : Fin r, b.repr x j • (c * b j) := by
        conv_lhs => rw [hx_eq]
        simp only [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def]; ring
      rw [hcx, map_sum]
      change (Finsupp.applyAddHom i) (∑ j : Fin r, b.repr (b.repr x j • (c * b j))) ∈ m
      rw [map_sum]
      refine m.sum_mem fun j _ => ?_
      change b.repr (b.repr x j • (c * b j)) i ∈ m
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact m.mul_mem_right _ (hx j)
  let v : Fin r → E := fun i => Ideal.Quotient.mk mB (b i)
  have hv_li : LinearIndependent κ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose lift hlift using fun j => Ideal.Quotient.mk_surjective (g j)
    have hsum_eq : Ideal.Quotient.mk mB (∑ j, lift j • b j) = 0 := by
      rw [map_sum]
      calc ∑ j : Fin r, Ideal.Quotient.mk mB (lift j • b j)
          = ∑ j : Fin r, g j • v j := Finset.sum_congr rfl fun j _ => by
              rw [← hlift j, hsmul_mk]
        _ = 0 := hg
    have hmem : ∑ j, lift j • b j ∈ mB := Ideal.Quotient.eq_zero_iff_mem.mp hsum_eq
    have hi_mem : lift i ∈ m := by
      have h := hrepr_mB _ hmem i
      rw [map_sum] at h
      have h2 : (Finsupp.applyAddHom i) (∑ j : Fin r, b.repr (lift j • b j)) ∈ m := h
      rw [map_sum] at h2
      simpa [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using h2
    rw [← hlift i]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hi_mem
  have hv_span : ⊤ ≤ Submodule.span κ (Set.range v) := by
    intro q _
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hz : Ideal.Quotient.mk mB z = ∑ i : Fin r, Ideal.Quotient.mk m (b.repr z i) • v i := by
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (hsmul_mk (b.repr z i) (b i)).symm
    rw [hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bbar : Module.Basis (Fin r) κ E := Module.Basis.mk hv_li hv_span
  have hbbar_apply : ∀ i, bbar i = Ideal.Quotient.mk mB (b i) := fun i => by
    simp [bbar, v]
  refine ⟨bbar, hbbar_apply, ?_⟩
  -- Compare `mk (trace V B x)` with `trace κ E (mk x)` via `LinearMap.toMatrix`.
  have hrepr_mk : ∀ (z : B) (i : Fin r),
      bbar.repr (Ideal.Quotient.mk mB z) i = Ideal.Quotient.mk m (b.repr z i) := by
    intro z i
    have hz : Ideal.Quotient.mk mB z = ∑ j : Fin r, Ideal.Quotient.mk m (b.repr z j) • bbar j := by
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hbbar_apply, hsmul_mk]
    rw [hz, map_sum]
    change (Finsupp.applyAddHom i) (∑ j : Fin r, bbar.repr (Ideal.Quotient.mk m (b.repr z j) • bbar j)) = _
    rw [map_sum]
    simp [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
  have htrace_mk : ∀ x : B,
      Ideal.Quotient.mk m (Algebra.trace V B x) = Algebra.trace κ E (Ideal.Quotient.mk mB x) := by
    intro x
    change Ideal.Quotient.mk m (LinearMap.trace V B (Algebra.lmul V B x)) =
      LinearMap.trace κ E (Algebra.lmul κ E (Ideal.Quotient.mk mB x))
    rw [LinearMap.trace_eq_matrix_trace V b, LinearMap.trace_eq_matrix_trace κ bbar,
      Matrix.trace, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', hbbar_apply, ← map_mul, hrepr_mk]
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply, hbbar_apply, ← map_mul]
  exact htrace_mk (b i * b j)

/-- In a Dedekind domain `B`, for a nonzero element `x ∈ B` and a maximal ideal `Q` with `x ∈ Q`:
`maximalIdeal (Localization.AtPrime Q) = Ideal.span {algebraMap B _ x}` if and only if `Q` appears
with multiplicity `1` in the prime ideal factorization of `Ideal.span {x}`. -/
theorem dedekind_maximalIdeal_loc_eq_span_iff_count_eq_one
    {B : Type*} [CommRing B] [IsDedekindDomain B]
    {x : B} (hx0 : x ≠ 0) (Q : Ideal B) [Q.IsMaximal] (hxQ : x ∈ Q) :
    let W := Localization.AtPrime Q
    maximalIdeal W = Ideal.span ({algebraMap B W x} : Set W) ↔
      Multiset.count Q (UniqueFactorizationMonoid.factors (Ideal.span ({x} : Set B))) = 1 := by
  classical
  intro W
  have hspan_ne0 : Ideal.span ({x} : Set B) ≠ ⊥ := by
    intro h0; exact hx0 (Ideal.span_singleton_eq_bot.mp h0)
  let F := UniqueFactorizationMonoid.factors (Ideal.span ({x} : Set B))
  have hF_pr : ∀ P ∈ F, Prime P := fun P hP =>
    UniqueFactorizationMonoid.prime_of_factor P hP
  have hF_prod : F.prod = Ideal.span ({x} : Set B) :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.factors_prod hspan_ne0)
  have hQ_ne0 : Q ≠ ⊥ := fun h0 => hx0 (Ideal.mem_bot.mp (h0 ▸ hxQ))
  have hQ_pr : Prime Q := Ideal.prime_of_isPrime hQ_ne0 inferInstance
  have hQ_dvd : Q ∣ Ideal.span ({x} : Set B) :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxQ))
  have hQ_mem : Q ∈ F := by
    rw [← hF_prod] at hQ_dvd
    obtain ⟨P, hPF, hQP⟩ := hQ_pr.exists_mem_multiset_dvd hQ_dvd
    have hP_ne0 : P ≠ ⊥ := (hF_pr P hPF).ne_zero
    have hP_prime : P.IsPrime := Ideal.isPrime_of_prime (hF_pr P hPF)
    have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne0
    have hle : P ≤ Q := Ideal.dvd_iff_le.mp hQP
    have heq : P = Q := hP_max.eq_of_le (‹Q.IsMaximal›).ne_top hle
    exact heq ▸ hPF
  have hcount_pos : 1 ≤ Multiset.count Q F := Multiset.one_le_count_iff_mem.mpr hQ_mem
  have hW_dvr : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hQ_ne0 W
  constructor
  · intro hmax
    by_contra hne1
    change Multiset.count Q F ≠ 1 at hne1
    have hge2 : 2 ≤ Multiset.count Q F := by omega
    have hQ2_dvd : Q ^ 2 ∣ Ideal.span ({x} : Set B) := by
      rw [← hF_prod, sq]
      have hsub : Multiset.replicate 2 Q ≤ F :=
        Multiset.le_iff_count.mpr fun P => by
          rw [Multiset.count_replicate]
          split_ifs with hPQ
          · subst hPQ; exact hge2
          · exact Nat.zero_le _
      simpa using Multiset.prod_dvd_prod_of_le hsub
    have hx_Q2 : x ∈ Q ^ 2 :=
      Ideal.dvd_iff_le.mp hQ2_dvd (Ideal.subset_span (Set.mem_singleton x))
    have hx_mW2 : algebraMap B W x ∈ maximalIdeal W ^ 2 := by
      have hmap_Q : Ideal.map (algebraMap B W) Q = maximalIdeal W :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal Q W)
      rw [← hmap_Q, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hx_Q2
    have hle : maximalIdeal W ≤ maximalIdeal W ^ 2 := by
      conv_lhs => rw [hmax]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mW2)
    have hne : maximalIdeal W ^ 2 ≠ maximalIdeal W := by
      intro heq
      have hne0 : maximalIdeal W ≠ ⊥ := IsDiscreteValuationRing.not_a_field W
      have h1 : maximalIdeal W * maximalIdeal W = maximalIdeal W * 1 := by
        rw [← sq, heq, mul_one]
      have hm1 : maximalIdeal W = 1 := mul_left_cancel₀ hne0 h1
      exact (IsLocalRing.maximalIdeal.isMaximal W).ne_top (hm1.trans Ideal.one_eq_top)
    exact hne (le_antisymm (Ideal.pow_le_self (by norm_num)) hle)
  · intro hcount1
    change Multiset.count Q F = 1 at hcount1
    let G := F.erase Q
    have hFG : Q ::ₘ G = F := Multiset.cons_erase hQ_mem
    have hQ_not_G : Q ∉ G := by
      intro hmem
      have hc : Multiset.count Q G = Multiset.count Q F - 1 := Multiset.count_erase_self Q F
      have h1 : 1 ≤ Multiset.count Q G := Multiset.one_le_count_iff_mem.mpr hmem
      omega
    have hnot_le : ¬ (G.prod ≤ Q) := by
      intro hle
      have hdvd : Q ∣ G.prod := Ideal.dvd_iff_le.mpr hle
      obtain ⟨P, hPG, hQP⟩ := hQ_pr.exists_mem_multiset_dvd hdvd
      have hPF : P ∈ F := Multiset.mem_of_mem_erase hPG
      have hP_ne0 : P ≠ ⊥ := (hF_pr P hPF).ne_zero
      have hP_max : P.IsMaximal := (Ideal.isPrime_of_prime (hF_pr P hPF)).isMaximal hP_ne0
      have heq : P = Q := hP_max.eq_of_le (‹Q.IsMaximal›).ne_top (Ideal.dvd_iff_le.mp hQP)
      exact hQ_not_G (heq ▸ hPG)
    obtain ⟨s, hsG, hsQ⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    apply le_antisymm
    · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q W, Ideal.map_le_iff_le_comap]
      intro q hq
      have hsq : s * q ∈ Ideal.span ({x} : Set B) := by
        rw [← hF_prod, ← hFG, Multiset.prod_cons, mul_comm]
        exact Ideal.mul_mem_mul hsG hq
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hsq
      have hs_unit : IsUnit (algebraMap B W s) :=
        IsLocalization.map_units W (⟨s, hsQ⟩ : Q.primeCompl)
      change algebraMap B W q ∈ Ideal.span ({algebraMap B W x} : Set W)
      rw [Ideal.mem_span_singleton]
      refine ⟨(↑(hs_unit.unit⁻¹) : W) * algebraMap B W b, ?_⟩
      have h1 : algebraMap B W s * algebraMap B W q = algebraMap B W x * algebraMap B W b := by
        rw [← map_mul, ← map_mul, hb]
      calc algebraMap B W q
          = (↑(hs_unit.unit⁻¹) : W) * (algebraMap B W s * algebraMap B W q) := by
            rw [← mul_assoc]
            have hinv : (↑(hs_unit.unit⁻¹) : W) * algebraMap B W s = 1 := by
              have h := Units.inv_mul hs_unit.unit
              rw [hs_unit.unit_spec] at h
              exact h
            rw [hinv, one_mul]
        _ = (↑(hs_unit.unit⁻¹) : W) * (algebraMap B W x * algebraMap B W b) := by rw [h1]
        _ = algebraMap B W x * ((↑(hs_unit.unit⁻¹) : W) * algebraMap B W b) := by ring
    · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q W]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ hxQ))

/-- If `B` is a finite free Dedekind domain over a DVR `V` (uniformizer `π`) and
`Algebra.discr V b ∉ maximalIdeal V`, then every maximal ideal `Q` of `B` over `π` has
ramification index `1` (`count Q (factors (π B)) = 1`, equivalently `m_{B_Q} = π B_Q`). -/
theorem dvr_ramIdx_eq_one_of_discr_not_mem
    {V B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing B] [IsDedekindDomain B] [Algebra V B] [Module.IsTorsionFree V B]
    {r : ℕ} (b : Module.Basis (Fin r) V B) (hdiscr : Algebra.discr V b ∉ maximalIdeal V)
    {π : V} (hπ : Irreducible π) (Q : Ideal B) [Q.IsMaximal] (hπQ : algebraMap V B π ∈ Q) :
    Multiset.count Q (UniqueFactorizationMonoid.factors
      (Ideal.span ({algebraMap V B π} : Set B))) = 1 := by
  classical
  let m := maximalIdeal V
  have hm_eq : m = Ideal.span ({π} : Set V) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hmB_eq : Ideal.map (algebraMap V B) m = Ideal.span ({algebraMap V B π} : Set B) := by
    rw [hm_eq, Ideal.map_span, Set.image_singleton]
  let κ := V ⧸ m
  let : Field κ := Ideal.Quotient.field m
  let mB := Ideal.map (algebraMap V B) m
  let E := B ⧸ mB
  let : Algebra κ E := quotMapAlg m
  obtain ⟨bbar, _, hdiscr_eq⟩ := mk_discr_eq_discr_quotient m b
  have : FiniteDimensional κ E := Module.Finite.of_basis bbar
  have hdiscr_ne0 : Algebra.discr κ bbar ≠ 0 := by
    rw [← hdiscr_eq]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hdiscr
  -- Show `E` has no nonzero square-zero element!
  have hred : ∀ x : E, x ^ 2 = 0 → x = 0 := by
    intro x hx2
    by_contra hx0
    let v : Fin r → κ := fun i => bbar.repr x i
    have hv0 : v ≠ 0 := fun h =>
      hx0 (bbar.repr.injective (Finsupp.ext fun i => by simpa [v] using congr_fun h i))
    have hmul : (Algebra.traceMatrix κ bbar).mulVec v = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        Pi.zero_apply]
      have hsum : ∑ j : Fin r, Algebra.trace κ E (bbar i * bbar j) * v j =
          Algebra.trace κ E (bbar i * x) := by
        conv_rhs => rw [← bbar.sum_repr x]
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
      rw [hsum, mul_comm]
      exact trace_mul_eq_zero_of_sq_eq_zero hx2 (bbar i)
    have hdet0 : (Algebra.traceMatrix κ bbar).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hmul⟩
    exact hdiscr_ne0 hdet0
  -- Deduce `count Q F = 1`!
  have hπB_ne0 : algebraMap V B π ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective V B)).mpr hπ.ne_zero
  have hspan_ne0 : Ideal.span ({algebraMap V B π} : Set B) ≠ ⊥ := by
    intro h0; exact hπB_ne0 (Ideal.span_singleton_eq_bot.mp h0)
  let F := UniqueFactorizationMonoid.factors (Ideal.span ({algebraMap V B π} : Set B))
  have hF_pr : ∀ P ∈ F, Prime P := fun P hP => UniqueFactorizationMonoid.prime_of_factor P hP
  have hF_prod : F.prod = Ideal.span ({algebraMap V B π} : Set B) :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.factors_prod hspan_ne0)
  have hQ_ne0 : Q ≠ ⊥ := fun h0 => hπB_ne0 (Ideal.mem_bot.mp (h0 ▸ hπQ))
  have hQ_pr : Prime Q := Ideal.prime_of_isPrime hQ_ne0 inferInstance
  have hQ_mem : Q ∈ F := by
    have hdvd : Q ∣ F.prod :=
      hF_prod ▸ Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπQ))
    obtain ⟨P, hPF, hQP⟩ := hQ_pr.exists_mem_multiset_dvd hdvd
    have hP_max : P.IsMaximal :=
      (Ideal.isPrime_of_prime (hF_pr P hPF)).isMaximal (hF_pr P hPF).ne_zero
    have heq : P = Q := hP_max.eq_of_le (‹Q.IsMaximal›).ne_top (Ideal.dvd_iff_le.mp hQP)
    exact heq ▸ hPF
  have hge1 : 1 ≤ Multiset.count Q F := Multiset.one_le_count_iff_mem.mpr hQ_mem
  by_contra hne1
  change Multiset.count Q F ≠ 1 at hne1
  have hge2 : 2 ≤ Multiset.count Q F := by omega
  let G := F.erase Q
  have hFG : Q ::ₘ G = F := Multiset.cons_erase hQ_mem
  have hG_ne_F : G.prod ≠ F.prod := by
    intro heq
    have hG_ne0 : G.prod ≠ ⊥ := by
      intro h0
      have : F.prod = ⊥ := by rw [← hFG, Multiset.prod_cons, h0, Ideal.mul_bot]
      exact hspan_ne0 (hF_prod ▸ this)
    have h1 : G.prod * Q = G.prod * 1 := by
      rw [mul_comm, ← Multiset.prod_cons, hFG, heq, mul_one]
    have hQ1 : Q = 1 := mul_left_cancel₀ hG_ne0 h1
    exact (‹Q.IsMaximal›).ne_top (hQ1.trans Ideal.one_eq_top)
  have hF_le_G : F.prod ≤ G.prod := by
    rw [← hFG, Multiset.prod_cons]; exact Ideal.mul_le_right
  have hnot_le : ¬ (G.prod ≤ F.prod) := fun h => hG_ne_F (le_antisymm h hF_le_G)
  obtain ⟨a, haG, haF⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hF_le_GG : F ≤ G + G := by
    rw [Multiset.le_iff_count]
    intro P
    rw [Multiset.count_add]
    by_cases hPQ : P = Q
    · subst hPQ; rw [Multiset.count_erase_self]; omega
    · rw [Multiset.count_erase_of_ne hPQ]; omega
  have ha2 : a ^ 2 ∈ mB := by
    dsimp only [mB]
    rw [hmB_eq, ← hF_prod]
    have hdvd : F.prod ∣ G.prod * G.prod := by
      rw [← Multiset.prod_add]; exact Multiset.prod_dvd_prod_of_le hF_le_GG
    exact Ideal.dvd_iff_le.mp hdvd (by rw [sq]; exact Ideal.mul_mem_mul haG haG)
  have hmk_sq : (Ideal.Quotient.mk mB a) ^ 2 = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr ha2
  have hmk0 : Ideal.Quotient.mk mB a = 0 := hred _ hmk_sq
  exact haF (hF_prod ▸ hmB_eq ▸ Ideal.Quotient.eq_zero_iff_mem.mp hmk0)

/-- Converse: if `B` is a finite free Dedekind domain over a DVR `V` (uniformizer `π`, residue
field `κ = V ⧸ m`) such that every maximal ideal `Q` of `B` containing `π` has ramification
index `1` and separable residue field `(B ⧸ Q) / κ`, then `Algebra.discr V b ∉ maximalIdeal V`! -/
theorem discr_not_mem_of_dvr_unramified_every_prime
    {V B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing B] [IsDedekindDomain B] [Algebra V B] [Module.IsTorsionFree V B]
    {r : ℕ} (b : Module.Basis (Fin r) V B) {π : V} (hπ : Irreducible π)
    (hunram : ∀ (Q : Ideal B) [Q.IsMaximal] (hπQ : algebraMap V B π ∈ Q),
      Multiset.count Q (UniqueFactorizationMonoid.factors
        (Ideal.span ({algebraMap V B π} : Set B))) = 1 ∧
      letI : Algebra (V ⧸ maximalIdeal V) (B ⧸ Q) := dvrQuotientAlg hπ Q hπQ
      Algebra.IsSeparable (V ⧸ maximalIdeal V) (B ⧸ Q)) :
    Algebra.discr V b ∉ maximalIdeal V := by
  classical
  let m := maximalIdeal V
  have hm_eq : m = Ideal.span ({π} : Set V) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hmB_eq : Ideal.map (algebraMap V B) m = Ideal.span ({algebraMap V B π} : Set B) := by
    rw [hm_eq, Ideal.map_span, Set.image_singleton]
  let κ := V ⧸ m
  let : Field κ := Ideal.Quotient.field m
  let mB := Ideal.map (algebraMap V B) m
  let E := B ⧸ mB
  let : Algebra κ E := quotMapAlg m
  obtain ⟨bbar, _, hdiscr_eq⟩ := mk_discr_eq_discr_quotient m b
  have : FiniteDimensional κ E := Module.Finite.of_basis bbar
  -- Factor `mB = Ideal.span {π}` as `⨅ Q ∈ S, Q` where `S = F.toFinset`!
  have hπB_ne0 : algebraMap V B π ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective V B)).mpr hπ.ne_zero
  have hspan_ne0 : Ideal.span ({algebraMap V B π} : Set B) ≠ ⊥ := by
    intro h0; exact hπB_ne0 (Ideal.span_singleton_eq_bot.mp h0)
  let F := UniqueFactorizationMonoid.factors (Ideal.span ({algebraMap V B π} : Set B))
  have hF_pr : ∀ P ∈ F, Prime P := fun P hP => UniqueFactorizationMonoid.prime_of_factor P hP
  have hF_prod : F.prod = Ideal.span ({algebraMap V B π} : Set B) :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.factors_prod hspan_ne0)
  let S : Finset (Ideal B) := F.toFinset
  have hS_max : ∀ Q ∈ S, Q.IsMaximal := fun Q hQ => by
    have hQF : Q ∈ F := Multiset.mem_toFinset.mp hQ
    exact (Ideal.isPrime_of_prime (hF_pr Q hQF)).isMaximal (hF_pr Q hQF).ne_zero
  have hS_π : ∀ Q ∈ S, algebraMap V B π ∈ Q := fun Q hQ => by
    have hQF : Q ∈ F := Multiset.mem_toFinset.mp hQ
    have hdvd : Q ∣ Ideal.span ({algebraMap V B π} : Set B) :=
      hF_prod ▸ Multiset.dvd_prod hQF
    exact Ideal.dvd_iff_le.mp hdvd (Ideal.subset_span (Set.mem_singleton _))
  have hF_nodup : F.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro Q
    by_cases hQF : Q ∈ F
    · have : Q.IsMaximal := hS_max Q (Multiset.mem_toFinset.mpr hQF)
      have h1 : Multiset.count Q F = 1 := (hunram Q (hS_π Q (Multiset.mem_toFinset.mpr hQF))).1
      omega
    · rw [Multiset.count_eq_zero.mpr hQF]; exact Nat.zero_le _
  have hmB_inf : mB = ⨅ Q : S, Q.1 := by
    dsimp only [mB]
    rw [hmB_eq, ← hF_prod]
    have hval : S.val = F := Multiset.toFinset_val F ▸ Multiset.dedup_eq_self.mpr hF_nodup
    have hprod_fin : F.prod = ∏ Q ∈ S, Q := by rw [Finset.prod_eq_multiset_prod, hval]; simp
    rw [hprod_fin, iInf_subtype]
    have hgen : ∀ (T : Finset (Ideal B)), (∀ Q ∈ T, Q.IsMaximal) →
        ∏ Q ∈ T, Q = ⨅ Q ∈ T, Q := by
      intro T
      refine Finset.induction_on T ?_ ?_
      · intro _; simp [Ideal.one_eq_top]
      · intro Q T hQT ih hmax
        rw [Finset.prod_insert hQT, Finset.iInf_insert, ← ih (fun P hP => hmax P (Finset.mem_insert_of_mem hP))]
        have hQmax : Q.IsMaximal := hmax Q (Finset.mem_insert_self Q T)
        have hcop : IsCoprime Q (∏ P ∈ T, P) := by
          have : ∀ P ∈ T, IsCoprime Q P := fun P hP => by
            have hPmax : P.IsMaximal := hmax P (Finset.mem_insert_of_mem hP)
            exact Ideal.isCoprime_iff_sup_eq.mpr
              (Ideal.IsMaximal.coprime_of_ne hQmax hPmax (fun heq => hQT (heq ▸ hP)))
          exact IsCoprime.prod_right this
        exact Ideal.mul_eq_inf_of_isCoprime hcop
    exact hgen S hS_max
  -- CRT `κ`-algebra equiv `eCRT : E ≃ₐ[κ] ∏ Q : S, (B ⧸ Q.1)`!
  have : ∀ Q : S, Q.1.IsMaximal := fun Q => hS_max Q.1 Q.2
  let : ∀ Q : S, Field (B ⧸ Q.1) := fun Q => Ideal.Quotient.field Q.1
  let : ∀ Q : S, Algebra κ (B ⧸ Q.1) := fun Q => dvrQuotientAlg hπ Q.1 (hS_π Q.1 Q.2)
  have hpair : Pairwise fun (P Q : S) => IsCoprime P.1 Q.1 := fun P Q hne =>
    Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne (hS_max P.1 P.2) (hS_max Q.1 Q.2) (fun h => hne (Subtype.ext h)))
  let eRing : E ≃+* (∀ Q : S, B ⧸ Q.1) :=
    (Ideal.quotEquivOfEq hmB_inf).trans (Ideal.quotientInfRingEquivPiQuotient (fun Q : S => Q.1) hpair)
  let eAlg : E ≃ₐ[κ] (∀ Q : S, B ⧸ Q.1) :=
    { eRing with
      commutes' := fun c => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        ext Q
        have hlhs : algebraMap κ E (Ideal.Quotient.mk m a) = Ideal.Quotient.mk mB (algebraMap V B a) :=
          Ideal.Quotient.lift_mk _ _ _
        have hrhs : algebraMap κ (B ⧸ Q.1) (Ideal.Quotient.mk m a) =
            Ideal.Quotient.mk Q.1 (algebraMap V B a) := Ideal.Quotient.lift_mk _ _ _
        change eRing (algebraMap κ E (Ideal.Quotient.mk m a)) Q =
          algebraMap κ (B ⧸ Q.1) (Ideal.Quotient.mk m a)
        rw [hlhs, hrhs]
        rfl }
  -- Prove `Algebra.trace κ (∏ Q : S, B ⧸ Q.1) x = ∑ Q : S, Algebra.trace κ (B ⧸ Q.1) (x Q)`!
  have hfin_Q : ∀ Q : S, FiniteDimensional κ (B ⧸ Q.1) := fun Q => by
    let proj : E →ₗ[κ] (B ⧸ Q.1) :=
      (LinearMap.proj Q).comp eAlg.toLinearMap
    have hsurj : Function.Surjective proj := fun y =>
      ⟨eAlg.symm (Pi.single Q y), by simp [proj]⟩
    exact Module.Finite.of_surjective proj hsurj
  have htrace_prod : ∀ x : (∀ Q : S, B ⧸ Q.1),
      Algebra.trace κ (∀ Q : S, B ⧸ Q.1) x = ∑ Q : S, Algebra.trace κ (B ⧸ Q.1) (x Q) := by
    intro x
    let bQ : ∀ Q : S, Module.Basis (Module.Basis.ofVectorSpaceIndex κ (B ⧸ Q.1)) κ (B ⧸ Q.1) :=
      fun Q => Module.Basis.ofVectorSpace κ (B ⧸ Q.1)
    have : ∀ Q : S, Finite (Module.Basis.ofVectorSpaceIndex κ (B ⧸ Q.1)) := fun Q => by
      have := hfin_Q Q; infer_instance
    let : ∀ Q : S, Fintype (Module.Basis.ofVectorSpaceIndex κ (B ⧸ Q.1)) :=
      fun Q => Fintype.ofFinite _
    let bAll : Module.Basis (Σ Q : S, Module.Basis.ofVectorSpaceIndex κ (B ⧸ Q.1)) κ
        (∀ Q : S, B ⧸ Q.1) := Pi.basis bQ
    change LinearMap.trace κ _ (Algebra.lmul κ _ x) =
      ∑ Q : S, LinearMap.trace κ _ (Algebra.lmul κ _ (x Q))
    rw [LinearMap.trace_eq_matrix_trace κ bAll, Matrix.trace, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [LinearMap.trace_eq_matrix_trace κ (bQ Q), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
    have hmul_single : x * bAll ⟨Q, i⟩ = Pi.single Q (x Q * bQ Q i) := by
      ext P
      by_cases hPQ : P = Q
      · subst hPQ; simp [bAll, Pi.basis_apply]
      · simp [bAll, Pi.basis_apply, Pi.single_eq_of_ne hPQ]
    rw [hmul_single]
    simp [bAll, Pi.basis_repr]
  -- Now prove `Algebra.discr κ bbar ≠ 0`!
  intro hmem_m
  have hdiscr0 : Algebra.discr κ bbar = 0 := by
    rw [← hdiscr_eq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem_m
  obtain ⟨v, hv0, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdiscr0
  let x : E := ∑ j : Fin r, v j • bbar j
  have hx0 : x ≠ 0 := by
    intro h0
    apply hv0; ext j
    have h1 : (Finsupp.applyAddHom j) (bbar.repr x) = 0 := by rw [h0, map_zero, map_zero]
    simp only [x, map_sum] at h1
    simpa [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using h1
  have htr_all : ∀ y : E, Algebra.trace κ E (y * x) = 0 := by
    intro y
    conv_lhs => rw [← bbar.sum_repr y]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_mul_assoc, map_smul]
    have hi0 : Algebra.trace κ E (bbar i * x) = 0 := by
      have h := congr_fun hmul0 i
      simp only [Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        Pi.zero_apply] at h
      have hsum : Algebra.trace κ E (bbar i * x) =
          ∑ j : Fin r, Algebra.trace κ E (bbar i * bbar j) * v j := by
        simp only [x, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
      rw [hsum, h]
    rw [hi0, smul_zero]
  let x' : ∀ Q : S, B ⧸ Q.1 := eAlg x
  have hx'0 : x' ≠ 0 := fun h => hx0 (eAlg.injective (by simpa [x'] using h))
  have ⟨Q₀, hQ₀_ne0⟩ : ∃ Q₀ : S, x' Q₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx'0 (funext h)
  -- Since `(B ⧸ Q₀.1) / κ` is separable, `Algebra.trace κ (B ⧸ Q₀.1)` is not identically zero!
  have : FiniteDimensional κ (B ⧸ Q₀.1) := hfin_Q Q₀
  have : Algebra.IsSeparable κ (B ⧸ Q₀.1) := (hunram Q₀.1 (hS_π Q₀.1 Q₀.2)).2
  obtain ⟨z, hz_tr⟩ : ∃ z : B ⧸ Q₀.1, Algebra.trace κ (B ⧸ Q₀.1) z ≠ 0 := by
    let bQ₀ := Module.Basis.ofVectorSpace κ (B ⧸ Q₀.1)
    have : Finite (Module.Basis.ofVectorSpaceIndex κ (B ⧸ Q₀.1)) := inferInstance
    let : Fintype (Module.Basis.ofVectorSpaceIndex κ (B ⧸ Q₀.1)) := Fintype.ofFinite _
    have hd_ne0 : Algebra.discr κ bQ₀ ≠ 0 := Algebra.discr_not_zero_of_basis κ bQ₀
    by_contra hall
    push Not at hall
    have hm0 : Algebra.traceMatrix κ bQ₀ = 0 := by
      ext i j; simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hall]
    rw [Algebra.discr_def, hm0] at hd_ne0
    have hnonempty : Nonempty (Module.Basis.ofVectorSpaceIndex κ (B ⧸ Q₀.1)) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h10 : (1 : B ⧸ Q₀.1) = 0 := by
        have := (bQ₀.sum_repr 1).symm
        simp at this
      exact one_ne_zero h10
    have : Nonempty (Module.Basis.ofVectorSpaceIndex κ (B ⧸ Q₀.1)) := hnonempty
    exact hd_ne0 Matrix.det_zero
  let y' : ∀ Q : S, B ⧸ Q.1 := Pi.single Q₀ (z * (x' Q₀)⁻¹)
  have htr_eq : Algebra.trace κ E (eAlg.symm y' * x) = Algebra.trace κ (∀ Q : S, B ⧸ Q.1) (y' * x') := by
    have h1 := Algebra.trace_eq_of_algEquiv eAlg (eAlg.symm y' * x)
    simpa [x', map_mul] using h1.symm
  have htr_nz : Algebra.trace κ (∀ Q : S, B ⧸ Q.1) (y' * x') ≠ 0 := by
    rw [htrace_prod]
    have hsum_single : ∑ Q : S, Algebra.trace κ (B ⧸ Q.1) ((y' * x') Q) =
        Algebra.trace κ (B ⧸ Q₀.1) z := by
      rw [Finset.sum_eq_single Q₀]
      · simp [y', mul_assoc, inv_mul_cancel₀ hQ₀_ne0]
      · intro Q _ hQne
        simp [y', Pi.single_eq_of_ne hQne]
      · intro h; exact absurd (Finset.mem_univ Q₀) h
    rw [hsum_single]; exact hz_tr
  exact htr_nz (htr_eq ▸ htr_all (eAlg.symm y'))

/-- Helper 1 for 1D Tame Abhyankar: in a Dedekind domain `B₀` over a DVR `V₀` (uniformizer `π₀`),
at any maximal ideal `Q₀` containing `π₀`, extract a uniformizer `p ∈ Q₀` of `(B₀)_{Q₀}` and
elements `a, s ∈ B₀ \ Q₀` satisfying `s * π₀ = a * p ^ e₀`, where `e₀ = count Q₀ (factors (π₀ B₀)) ≥ 1`. -/
lemma dvr_extract_ram_relation
    {V₀ B₀ : Type*} [CommRing V₀] [IsDomain V₀] [IsDiscreteValuationRing V₀]
    [CommRing B₀] [IsDedekindDomain B₀] [Algebra V₀ B₀] [Module.IsTorsionFree V₀ B₀]
    {π₀ : V₀} (hπ₀ : Irreducible π₀) (Q₀ : Ideal B₀) [Q₀.IsMaximal]
    (hπ₀_Q₀ : algebraMap V₀ B₀ π₀ ∈ Q₀) :
    let e₀ := Multiset.count Q₀ (UniqueFactorizationMonoid.factors
      (Ideal.span ({algebraMap V₀ B₀ π₀} : Set B₀)))
    ∃ (p a s : B₀),
      p ∈ Q₀ ∧ p ≠ 0 ∧ a ∉ Q₀ ∧ s ∉ Q₀ ∧ 1 ≤ e₀ ∧
      maximalIdeal (Localization.AtPrime Q₀) =
        Ideal.span ({algebraMap B₀ (Localization.AtPrime Q₀) p} : Set (Localization.AtPrime Q₀)) ∧
      s * algebraMap V₀ B₀ π₀ = a * p ^ e₀ := by
  classical
  intro e₀
  have hπ₀_B₀_ne0 : algebraMap V₀ B₀ π₀ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective V₀ B₀)).mpr hπ₀.ne_zero
  have hQ₀_ne0 : Q₀ ≠ ⊥ := fun h0 => hπ₀_B₀_ne0 (Ideal.mem_bot.mp (h0 ▸ hπ₀_Q₀))
  let F₀ := UniqueFactorizationMonoid.factors (Ideal.span ({algebraMap V₀ B₀ π₀} : Set B₀))
  let W₀ := Localization.AtPrime Q₀
  have : IsDiscreteValuationRing W₀ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B₀ hQ₀_ne0 W₀
  obtain ⟨ϖ₀, hϖ₀_irr⟩ := IsDiscreteValuationRing.exists_irreducible W₀
  obtain ⟨⟨p, s₁⟩, hϖ₀_eq⟩ := IsLocalization.surj Q₀.primeCompl ϖ₀
  have hp_irr : Irreducible (algebraMap B₀ W₀ p) := by
    have hs₁_u : IsUnit (algebraMap B₀ W₀ s₁.1) := IsLocalization.map_units W₀ s₁
    have hassoc : Associated ϖ₀ (algebraMap B₀ W₀ p) := ⟨hs₁_u.unit, hϖ₀_eq⟩
    exact hassoc.irreducible hϖ₀_irr
  have hmaxW₀ : maximalIdeal W₀ = Ideal.span ({algebraMap B₀ W₀ p} : Set W₀) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hp_irr
  have hp_Q₀ : p ∈ Q₀ := by
    have hmem : algebraMap B₀ W₀ p ∈ maximalIdeal W₀ := by
      rw [hmaxW₀]; exact Ideal.subset_span (Set.mem_singleton _)
    by_contra hpQ
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem (IsLocalization.map_units W₀ (⟨p, hpQ⟩ : Q₀.primeCompl))
  have hp_ne0 : p ≠ 0 := fun h0 => hp_irr.ne_zero (by rw [h0, map_zero])
  have hπ₀_W₀_ne0 : algebraMap B₀ W₀ (algebraMap V₀ B₀ π₀) ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective W₀ Q₀.primeCompl_le_nonZeroDivisors)).mpr hπ₀_B₀_ne0
  obtain ⟨e', w₀, hw₀_eq⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ₀_W₀_ne0 hp_irr
  have he'_eq : e' = e₀ := by
    have hspan_ne0 : Ideal.span ({algebraMap V₀ B₀ π₀} : Set B₀) ≠ ⊥ := by
      intro h0; exact hπ₀_B₀_ne0 (Ideal.span_singleton_eq_bot.mp h0)
    have hF₀_pr : ∀ P ∈ F₀, Prime P := fun P hP => UniqueFactorizationMonoid.prime_of_factor P hP
    have hF₀_prod : F₀.prod = Ideal.span ({algebraMap V₀ B₀ π₀} : Set B₀) :=
      associated_iff_eq.mp (UniqueFactorizationMonoid.factors_prod hspan_ne0)
    let G₀ := F₀.filter (· ≠ Q₀)
    have hF₀_split : F₀ = Multiset.replicate e₀ Q₀ + G₀ := by
      ext P
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases hPQ : P = Q₀
      · subst hPQ; simp [e₀, F₀]
      · simp [hPQ, Ne.symm hPQ]
    have hG₀_not_le : ¬ (G₀.prod ≤ Q₀) := by
      intro hle
      have hQ₀_pr : Prime Q₀ := Ideal.prime_of_isPrime hQ₀_ne0 inferInstance
      obtain ⟨P, hPG, hQP⟩ := hQ₀_pr.exists_mem_multiset_dvd (Ideal.dvd_iff_le.mpr hle)
      have hPF := (Multiset.mem_filter.mp hPG).1
      have hPne := (Multiset.mem_filter.mp hPG).2
      have hP_max : P.IsMaximal :=
        (Ideal.isPrime_of_prime (hF₀_pr P hPF)).isMaximal (hF₀_pr P hPF).ne_zero
      exact hPne (hP_max.eq_of_le (‹Q₀.IsMaximal›).ne_top (Ideal.dvd_iff_le.mp hQP))
    obtain ⟨t, htG, htQ₀⟩ := IsConcreteLE.not_le_iff_exists.mp hG₀_not_le
    have hmapG : Ideal.map (algebraMap B₀ W₀) G₀.prod = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ htG)
        (IsLocalization.map_units W₀ (⟨t, htQ₀⟩ : Q₀.primeCompl))
    have hmap_lhs : Ideal.map (algebraMap B₀ W₀) (Ideal.span ({algebraMap V₀ B₀ π₀} : Set B₀)) =
        maximalIdeal W₀ ^ e₀ := by
      rw [← hF₀_prod, hF₀_split, Multiset.prod_add, Multiset.prod_replicate, Ideal.map_mul,
        Ideal.map_pow, hmapG, Ideal.mul_top, IsLocalization.AtPrime.map_eq_maximalIdeal Q₀ W₀]
    have hmap_rhs : Ideal.map (algebraMap B₀ W₀) (Ideal.span ({algebraMap V₀ B₀ π₀} : Set B₀)) =
        maximalIdeal W₀ ^ e' := by
      rw [Ideal.map_span, Set.image_singleton, hw₀_eq, Ideal.span_singleton_mul_left_unit w₀.isUnit,
        hmaxW₀, Ideal.span_singleton_pow]
    have hpow_eq : maximalIdeal W₀ ^ e' = maximalIdeal W₀ ^ e₀ := hmap_rhs.symm.trans hmap_lhs
    by_contra hne
    have hcontr : ∀ a b : ℕ, a < b → maximalIdeal W₀ ^ a = maximalIdeal W₀ ^ b → False := by
      intro a b hab heq
      have hsub : b = a + (b - a) := by omega
      rw [hsub, pow_add] at heq
      have h1 : maximalIdeal W₀ ^ a * 1 = maximalIdeal W₀ ^ a * maximalIdeal W₀ ^ (b - a) := by
        rw [mul_one]; exact heq
      have hne0 : maximalIdeal W₀ ^ a ≠ ⊥ := pow_ne_zero a (IsDiscreteValuationRing.not_a_field W₀)
      have htop : maximalIdeal W₀ ^ (b - a) = ⊤ :=
        (mul_left_cancel₀ hne0 h1).symm.trans Ideal.one_eq_top
      have hle : maximalIdeal W₀ ^ (b - a) ≤ maximalIdeal W₀ := Ideal.pow_le_self (by omega)
      exact (IsLocalRing.maximalIdeal.isMaximal W₀).ne_top (eq_top_iff.mpr (htop ▸ hle))
    rcases lt_or_gt_of_ne hne with h | h
    · exact hcontr e' e₀ h hpow_eq
    · exact hcontr e₀ e' h hpow_eq.symm
  subst he'_eq
  have he₀_pos : 1 ≤ e₀ := by
    by_contra h0
    have he0 : e₀ = 0 := by omega
    rw [he0, pow_zero, mul_one] at hw₀_eq
    have hmem : algebraMap B₀ W₀ (algebraMap V₀ B₀ π₀) ∈ maximalIdeal W₀ := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q₀ W₀]
      exact Ideal.mem_map_of_mem _ hπ₀_Q₀
    rw [hw₀_eq] at hmem
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem w₀.isUnit
  obtain ⟨⟨a, s⟩, hs_eq⟩ := IsLocalization.surj Q₀.primeCompl (w₀ : W₀)
  have ha_not_Q₀ : a ∉ Q₀ := by
    intro haQ₀
    have hmem : (w₀ : W₀) * algebraMap B₀ W₀ s.1 ∈ maximalIdeal W₀ := by
      rw [hs_eq, ← IsLocalization.AtPrime.map_eq_maximalIdeal Q₀ W₀]
      exact Ideal.mem_map_of_mem _ haQ₀
    have hu : IsUnit ((w₀ : W₀) * algebraMap B₀ W₀ s.1) :=
      w₀.isUnit.mul (IsLocalization.map_units W₀ s)
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu
  have hrel_B₀ : s.1 * algebraMap V₀ B₀ π₀ = a * p ^ e₀ := by
    apply IsLocalization.injective W₀ Q₀.primeCompl_le_nonZeroDivisors
    rw [map_mul, map_mul, map_pow]
    calc algebraMap B₀ W₀ s.1 * algebraMap B₀ W₀ (algebraMap V₀ B₀ π₀)
        = ((w₀ : W₀) * algebraMap B₀ W₀ s.1) * algebraMap B₀ W₀ p ^ e₀ := by
          rw [hw₀_eq]; ring
      _ = algebraMap B₀ W₀ a * algebraMap B₀ W₀ p ^ e₀ := by rw [hs_eq]
  exact ⟨p, a, s.1, hp_Q₀, hp_ne0, ha_not_Q₀, s.2, he₀_pos, hmaxW₀, hrel_B₀⟩

/-- Helper 2 for 1D Tame Abhyankar: if `B₀` is a finite `V₀`-algebra, `ιB : B₀ →+* B'` is
compatible with `V₀ → V`, and `β : B'` satisfies `β ^ e₀ = ιB c₀ * algebraMap V B' v₀` with
`1 ≤ e₀`, then `Algebra.adjoin V (Set.range ιB ∪ {β})` is a finite `V`-module. -/
lemma dvr_adjoin_beta_finite
    {V₀ V B₀ B' : Type*} [CommRing V₀] [CommRing V] [Algebra V₀ V]
    [CommRing B₀] [Algebra V₀ B₀] [Module.Finite V₀ B₀]
    [CommRing B'] [Algebra V B']
    (ιB : B₀ →+* B') (hιB_V₀ : ∀ a : V₀, ιB (algebraMap V₀ B₀ a) = algebraMap V B' (algebraMap V₀ V a))
    (β : B') {e₀ : ℕ} (he₀_pos : 1 ≤ e₀) (c₀ : B₀) (v₀ : V)
    (hβ_pow : β ^ e₀ = ιB c₀ * algebraMap V B' v₀) :
    Module.Finite V (Algebra.adjoin V (Set.range ιB ∪ {β})) := by
  classical
  let R_fin : Subalgebra V B' := Algebra.adjoin V (Set.range ιB ∪ {β})
  obtain ⟨S₀, hS₀⟩ := Module.Finite.fg_top (R := V₀) (M := B₀)
  let mkB : B₀ → R_fin := fun x => ⟨ιB x, Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)⟩
  let mkβ : R_fin := ⟨β, Algebra.subset_adjoin (Or.inr rfl)⟩
  let gens : Finset R_fin :=
    (S₀ ×ˢ Finset.range e₀).image fun pq => mkB pq.1 * mkβ ^ pq.2
  let T : Submodule V R_fin := Submodule.span V (gens : Set R_fin)
  have hmem_ιB : ∀ x : B₀, mkB x ∈ T := by
    intro x
    have hx : x ∈ Submodule.span V₀ (S₀ : Set B₀) := hS₀ ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ => mkB y ∈ T) ?_ ?_ ?_ ?_ hx
    · intro y hy
      have hmem_g : mkB y * mkβ ^ 0 ∈ gens :=
        Finset.mem_image.mpr ⟨(y, 0), Finset.mem_product.mpr ⟨hy, Finset.mem_range.mpr he₀_pos⟩, rfl⟩
      have heq : mkB y = mkB y * mkβ ^ 0 := by rw [pow_zero, mul_one]
      rw [heq]; exact Submodule.subset_span hmem_g
    · have : mkB 0 = 0 := Subtype.ext (map_zero ιB)
      rw [this]; exact Submodule.zero_mem T
    · intro y₁ y₂ _ _ h₁ h₂
      have : mkB (y₁ + y₂) = mkB y₁ + mkB y₂ := Subtype.ext (map_add ιB y₁ y₂)
      rw [this]; exact T.add_mem h₁ h₂
    · intro c y _ hy
      have : mkB (c • y) = (algebraMap V₀ V c) • mkB y := by
        apply Subtype.ext
        simp only [mkB, Algebra.smul_def, map_mul, hιB_V₀]; rfl
      rw [this]; exact T.smul_mem _ hy
  have hmul_ιB : ∀ (x : B₀) (z : R_fin), z ∈ T → mkB x * z ∈ T := by
    intro x z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ hmem
      obtain ⟨⟨y, j⟩, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
      have hxy : x * y ∈ Submodule.span V₀ (S₀ : Set B₀) := hS₀ ▸ Submodule.mem_top
      have hstep : ∀ w : B₀, w ∈ Submodule.span V₀ (S₀ : Set B₀) → mkB w * mkβ ^ j ∈ T := by
        intro w hw
        refine Submodule.span_induction (p := fun u _ => mkB u * mkβ ^ j ∈ T) ?_ ?_ ?_ ?_ hw
        · intro u hu
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨(u, j), Finset.mem_product.mpr ⟨hu, (Finset.mem_product.mp hj).2⟩, rfl⟩))
        · have : mkB 0 * mkβ ^ j = 0 := Subtype.ext (by simp [mkB])
          rw [this]; exact T.zero_mem
        · intro u₁ u₂ _ _ h₁ h₂
          have : mkB (u₁ + u₂) * mkβ ^ j = mkB u₁ * mkβ ^ j + mkB u₂ * mkβ ^ j :=
            Subtype.ext (by simp [mkB, add_mul])
          rw [this]; exact T.add_mem h₁ h₂
        · intro c u _ hu
          have : mkB (c • u) * mkβ ^ j = (algebraMap V₀ V c) • (mkB u * mkβ ^ j) := by
            apply Subtype.ext
            simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap, mkB, mkβ,
              Algebra.smul_def, map_mul, hιB_V₀]
            ring
          rw [this]; exact T.smul_mem _ hu
      have heq : mkB x * (mkB y * mkβ ^ j) = mkB (x * y) * mkβ ^ j :=
        Subtype.ext (by simp [mkB, mul_assoc])
      rw [heq]; exact hstep (x * y) hxy
    · rw [mul_zero]; exact T.zero_mem
    · intro z₁ z₂ _ _ h₁ h₂; rw [mul_add]; exact T.add_mem h₁ h₂
    · intro c z₁ _ h₁; rw [mul_smul_comm]; exact T.smul_mem c h₁
  have hmul_β : ∀ z : R_fin, z ∈ T → mkβ * z ∈ T := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ hmem
      obtain ⟨⟨y, j⟩, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
      have hj_lt : j < e₀ := Finset.mem_range.mp (Finset.mem_product.mp hj).2
      have hy_S : y ∈ S₀ := (Finset.mem_product.mp hj).1
      by_cases hj1 : j + 1 < e₀
      · have heq : mkβ * (mkB y * mkβ ^ j) = mkB y * mkβ ^ (j + 1) := by
          rw [pow_succ]; ring
        rw [heq]
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(y, j + 1), Finset.mem_product.mpr ⟨hy_S, Finset.mem_range.mpr hj1⟩, rfl⟩))
      · have hj_eq : j + 1 = e₀ := by omega
        have heq : mkβ * (mkB y * mkβ ^ j) = v₀ • (mkB c₀ * mkB y) := by
          apply Subtype.ext
          simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap, mkB, mkβ, Algebra.smul_def]
          have h1 : β * (ιB y * β ^ j) = ιB y * β ^ e₀ := by rw [← hj_eq, pow_succ]; ring
          rw [h1, hβ_pow]; ring
        rw [heq]
        exact T.smul_mem v₀ (hmul_ιB c₀ _ (hmem_ιB y))
    · rw [mul_zero]; exact T.zero_mem
    · intro z₁ z₂ _ _ h₁ h₂; rw [mul_add]; exact T.add_mem h₁ h₂
    · intro c z₁ _ h₁; rw [mul_smul_comm]; exact T.smul_mem c h₁
  have hT_top : T = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw⟩ _
    have h1T : (1 : R_fin) ∈ T := by
      have : (1 : R_fin) = mkB 1 := Subtype.ext (map_one ιB).symm
      rw [this]; exact hmem_ιB 1
    have hmul_T : ∀ z₁ ∈ T, ∀ z₂ ∈ T, z₁ * z₂ ∈ T := by
      intro z₁ hz₁ z₂ hz₂
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz₁
      · rintro _ hmem
        obtain ⟨⟨y, j⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
        have hpow : ∀ (k : ℕ) (w : R_fin), w ∈ T → mkβ ^ k * w ∈ T := by
          intro k
          induction k with
          | zero => intro w hw; simpa using hw
          | succ k ihk =>
            intro w hw
            rw [pow_succ', mul_assoc]
            exact hmul_β _ (ihk w hw)
        rw [mul_assoc]; exact hmul_ιB y _ (hpow j z₂ hz₂)
      · rw [zero_mul]; exact T.zero_mem
      · intro a₁ a₂ _ _ h₁ h₂; rw [add_mul]; exact T.add_mem h₁ h₂
      · intro c a₁ _ h₁; rw [smul_mul_assoc]; exact T.smul_mem c h₁
    have hT_sub : ∀ u (hu : u ∈ R_fin), (⟨u, hu⟩ : R_fin) ∈ T := by
      intro u hu
      refine Algebra.adjoin_induction (p := fun u hu => (⟨u, hu⟩ : R_fin) ∈ T) ?_ ?_ ?_ ?_ hu
      · rintro z (⟨x, rfl⟩ | hz)
        · exact hmem_ιB x
        · have : (⟨z, Algebra.subset_adjoin (Or.inr hz)⟩ : R_fin) = mkβ * 1 :=
            Subtype.ext (by change z = β * 1; rw [mul_one]; exact hz)
          rw [this]; exact hmul_β 1 h1T
      · intro c
        have : (⟨algebraMap V B' c, R_fin.algebraMap_mem c⟩ : R_fin) = c • (1 : R_fin) := by
          apply Subtype.ext; simp [Algebra.smul_def]
        rw [this]; exact T.smul_mem c h1T
      · intro x y hx hy h₁ h₂; exact T.add_mem h₁ h₂
      · intro x y hx hy h₁ h₂; exact hmul_T ⟨x, hx⟩ h₁ ⟨y, hy⟩ h₂
    exact hT_sub w hw
  exact Module.Finite.of_fg_top ⟨gens, hT_top⟩

/-- Abstract field-tower step: if `K₁` is a separable field extension of `κ` inside a local
`κ`-algebra `E`, `βbar ∈ E` satisfies `βbar ^ e₀ = cbar` (`cbar ∈ K₁ \ {0}`, `(e₀ : κ) ≠ 0`, `1 ≤ e₀`),
and every `z ∈ E` is a quotient `a / b` of elements of `K₁[βbar]` with `IsUnit b`, then `E` is
a field and `Algebra.IsSeparable κ E`. Extracting `Field K₁` as a parameter avoids `whnf` unfolding
`IsField.toField`! -/
lemma local_ring_separable_of_adjoin_root_tower
    {κ K₁ E : Type*} [Field κ] [Field K₁] [Algebra κ K₁] [Algebra.IsSeparable κ K₁]
    [CommRing E] [IsLocalRing E] [Algebra κ E] [Algebra K₁ E] [IsScalarTower κ K₁ E]
    (βbar : E) (cbar : K₁) (hcbar : cbar ≠ 0) {e₀ : ℕ} (he₀ : 1 ≤ e₀) (he₀_ne : ((e₀ : ℕ) : κ) ≠ 0)
    (hβ_pow : βbar ^ e₀ = algebraMap K₁ E cbar)
    (hcover : ∀ z : E, ∃ a b : Algebra.adjoin K₁ ({βbar} : Set E), IsUnit b.1 ∧ z * b.1 = a.1) :
    IsField E ∧ Algebra.IsSeparable κ E := by
  let f₂ : Polynomial K₁ := Polynomial.X ^ e₀ - Polynomial.C cbar
  have hf₂_sep : f₂.Separable := by
    have he₀_K₁ : ((e₀ : ℕ) : K₁) ≠ 0 := by
      intro h0
      have : algebraMap κ K₁ ((e₀ : ℕ) : κ) = 0 := by simpa using h0
      exact he₀_ne ((map_eq_zero_iff (algebraMap κ K₁) (algebraMap κ K₁).injective).mp this)
    have hder : Polynomial.derivative f₂ = Polynomial.C ((e₀ : ℕ) : K₁) * Polynomial.X ^ (e₀ - 1) := by
      simp [f₂, Polynomial.derivative_pow]
    refine ⟨-Polynomial.C cbar⁻¹, Polynomial.C (cbar⁻¹ * ((e₀ : ℕ) : K₁)⁻¹) * Polynomial.X, ?_⟩
    rw [hder]
    have hsub_e : e₀ = (e₀ - 1) + 1 := by omega
    calc -Polynomial.C cbar⁻¹ * (Polynomial.X ^ e₀ - Polynomial.C cbar) +
          Polynomial.C (cbar⁻¹ * ((e₀ : ℕ) : K₁)⁻¹) * Polynomial.X *
            (Polynomial.C ((e₀ : ℕ) : K₁) * Polynomial.X ^ (e₀ - 1))
        = -Polynomial.C cbar⁻¹ * Polynomial.X ^ e₀ + Polynomial.C (cbar⁻¹ * cbar) +
          Polynomial.C (cbar⁻¹ * (((e₀ : ℕ) : K₁)⁻¹ * ((e₀ : ℕ) : K₁))) *
            (Polynomial.X ^ (e₀ - 1) * Polynomial.X) := by
          simp only [map_mul]; ring
      _ = -Polynomial.C cbar⁻¹ * Polynomial.X ^ e₀ + 1 +
          Polynomial.C cbar⁻¹ * Polynomial.X ^ e₀ := by
          rw [inv_mul_cancel₀ hcbar, inv_mul_cancel₀ he₀_K₁, mul_one, map_one,
            ← pow_succ, ← hsub_e]
      _ = 1 := by ring
  have hf₂_root : Polynomial.aeval βbar f₂ = 0 := by
    simp only [f₂, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hβ_pow, sub_self]
  obtain ⟨I₂, hI₂_max, hQ₂_sep, ⟨e₂⟩⟩ :=
    subalgebra_adjoin_root_separable_of_isLocalRing (k := K₁) (E := E) βbar f₂ hf₂_sep hf₂_root
  let Q₂ := Polynomial K₁ ⧸ I₂
  let : Field Q₂ := Ideal.Quotient.field I₂
  have : Algebra.IsSeparable K₁ Q₂ := hQ₂_sep
  let K₂ := Algebra.adjoin K₁ ({βbar} : Set E)
  have hK₂_field : IsField K₂ := e₂.symm.toRingEquiv.isField (Field.toIsField Q₂)
  have hK₂_top : ∀ z : E, z ∈ K₂ := by
    intro z
    obtain ⟨a, b, hbu, hzb⟩ := hcover z
    have hb_ne0 : b ≠ 0 := fun h0 => hbu.ne_zero (congr_arg Subtype.val h0)
    obtain ⟨inv_b, hinv_b⟩ := hK₂_field.mul_inv_cancel hb_ne0
    have hinv_val : b.1 * inv_b.1 = 1 := congr_arg Subtype.val hinv_b
    have hz_eq : z = a.1 * inv_b.1 := by
      calc z = z * (b.1 * inv_b.1) := by rw [hinv_val, mul_one]
        _ = (z * b.1) * inv_b.1 := by ring
        _ = a.1 * inv_b.1 := by rw [hzb]
    rw [hz_eq]
    exact K₂.mul_mem a.2 inv_b.2
  have : IsScalarTower κ K₁ Q₂ := IsScalarTower.of_algebraMap_eq fun c => rfl
  let e_K₂_E : K₂ ≃ₐ[κ] E :=
    AlgEquiv.ofBijective (K₂.val.restrictScalars κ)
      ⟨Subtype.val_injective, fun z => ⟨⟨z, hK₂_top z⟩, rfl⟩⟩
  let e_Q₂_E : Q₂ ≃ₐ[κ] E := (e₂.restrictScalars κ).trans e_K₂_E
  have hE_field : IsField E := e_Q₂_E.symm.toRingEquiv.isField (Field.toIsField Q₂)
  have : Algebra.IsSeparable κ Q₂ := Algebra.IsSeparable.trans κ K₁ Q₂
  have hsep_E : Algebra.IsSeparable κ E := by
    refine ⟨fun y => ?_⟩
    have h1 : IsSeparable κ (e_Q₂_E.symm y) := Algebra.IsSeparable.isSeparable κ (e_Q₂_E.symm y)
    have hmp : minpoly κ (e_Q₂_E.symm y) = minpoly κ y := by
      have h := minpoly.algHom_eq e_Q₂_E.toAlgHom e_Q₂_E.injective (e_Q₂_E.symm y)
      change minpoly κ (e_Q₂_E (e_Q₂_E.symm y)) = minpoly κ (e_Q₂_E.symm y) at h
      rw [AlgEquiv.apply_symm_apply] at h
      exact h.symm
    rwa [IsSeparable, ← hmp]
  exact ⟨hE_field, hsep_E⟩

/-- Helper 3 for 1D Tame Abhyankar: given `R_fin = V[ιB(B₀), β] ⊆ B'` with `β * ιB p = ιB s * π_V^m`
and `β^{e₀} = ιB (s^{e₀-1} a) * u_V⁻¹`, at `Q_fin = Q ∩ R_fin` (`R_loc = (R_fin)_{Q_fin}`), the
quotient `R_loc ⧸ π_V R_loc` is a finite separable field extension of `V ⧸ m_V`, and
`maximalIdeal R_loc = Ideal.span {π_V}`! -/
lemma dvr_quotient_separable_of_ram_relation
    {V₀ V B₀ B' : Type*}
    [CommRing V₀] [IsDomain V₀] [IsDiscreteValuationRing V₀]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Algebra V₀ V]
    {π₀ : V₀} (hπ₀ : Irreducible π₀) {π_V : V} (hπ_V : Irreducible π_V)
    {e_V : ℕ} (he_V : 1 ≤ e_V) {u_V : Vˣ}
    (hram_V : algebraMap V₀ V π₀ = (u_V : V) * π_V ^ e_V)
    [CommRing B₀] [IsDedekindDomain B₀] [Algebra V₀ B₀] [Module.Finite V₀ B₀]
    [CommRing B'] [IsDomain B'] [Algebra V B']
    (ιB : B₀ →+* B') (hιB_V₀ : ∀ a : V₀, ιB (algebraMap V₀ B₀ a) = algebraMap V B' (algebraMap V₀ V a))
    (Q : Ideal B') [Q.IsPrime] (hπ_V_Q : algebraMap V B' π_V ∈ Q)
    (hQ₀_max : (Q.comap ιB).IsMaximal)
    (hπ₀_Q₀ : algebraMap V₀ B₀ π₀ ∈ Q.comap ιB)
    (hsep_Q₀ : letI := dvrQuotientAlg hπ₀ (Q.comap ιB) hπ₀_Q₀
      Algebra.IsSeparable (V₀ ⧸ maximalIdeal V₀) (B₀ ⧸ Q.comap ιB))
    {p a s : B₀} (ha_not_Q₀ : a ∉ Q.comap ιB) (hs_not_Q₀ : s ∉ Q.comap ιB)
    (hmaxW₀ : maximalIdeal (Localization.AtPrime (Q.comap ιB)) =
      Ideal.span ({algebraMap B₀ (Localization.AtPrime (Q.comap ιB)) p} :
        Set (Localization.AtPrime (Q.comap ιB))))
    {e₀ m_exp : ℕ} (he₀_pos : 1 ≤ e₀) (hm_pos : 1 ≤ m_exp)
    (he₀_ne0 : ((e₀ : ℕ) : V ⧸ maximalIdeal V) ≠ 0)
    (β : B')
    (hβ_mul_p : β * ιB p = ιB s * algebraMap V B' π_V ^ m_exp)
    (hβ_pow_B : β ^ e₀ = ιB (s ^ (e₀ - 1) * a) * algebraMap V B' (↑(u_V⁻¹) : V))
    (R_fin : Subalgebra V B') (hR_fin : R_fin = Algebra.adjoin V (Set.range ιB ∪ {β}))
    (R_loc : Type*) [CommRing R_loc] [IsLocalRing R_loc]
    [Algebra V R_loc] [Algebra R_fin R_loc] [IsScalarTower V R_fin R_loc]
    [IsLocalization.AtPrime R_loc (Q.comap R_fin.val.toRingHom)] :
    let I_π : Ideal R_loc := Ideal.span ({algebraMap V R_loc π_V} : Set R_loc)
    maximalIdeal R_loc = I_π ∧
      letI : Algebra (V ⧸ maximalIdeal V) (R_loc ⧸ I_π) :=
        dvrQuotientAlg hπ_V I_π (Ideal.subset_span (Set.mem_singleton _))
      Algebra.IsSeparable (V ⧸ maximalIdeal V) (R_loc ⧸ I_π) := by
  classical
  let Q₀ : Ideal B₀ := Q.comap ιB
  have : Q₀.IsMaximal := hQ₀_max
  let W₀ := Localization.AtPrime Q₀
  let Q_fin : Ideal R_fin := Q.comap R_fin.val.toRingHom
  have : Q_fin.IsPrime := Ideal.IsPrime.comap R_fin.val.toRingHom
  let π_loc : R_loc := algebraMap V R_loc π_V
  let I_π : Ideal R_loc := Ideal.span ({algebraMap V R_loc π_V} : Set R_loc)
  have hI_π_le : I_π ≤ maximalIdeal R_loc := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q_fin R_loc]
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    rw [IsScalarTower.algebraMap_apply V R_fin R_loc]
    exact Ideal.mem_map_of_mem _ (show algebraMap V R_fin π_V ∈ Q_fin from hπ_V_Q)
  have hI_π_ne_top : I_π ≠ ⊤ := fun htop =>
    (IsLocalRing.maximalIdeal.isMaximal R_loc).ne_top (eq_top_iff.mpr (htop ▸ hI_π_le))
  let E_loc := R_loc ⧸ I_π
  have : Nontrivial E_loc := Ideal.Quotient.nontrivial_iff.mpr hI_π_ne_top
  have : IsLocalRing E_loc := IsLocalRing.of_surjective' (Ideal.Quotient.mk I_π)
    Ideal.Quotient.mk_surjective
  let κ_V := V ⧸ maximalIdeal V
  let : Field κ_V := Ideal.Quotient.field (maximalIdeal V)
  have hmV_eq : maximalIdeal V = Ideal.span ({π_V} : Set V) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π_V).mp hπ_V
  let : Algebra κ_V E_loc := dvrQuotientAlg hπ_V I_π (Ideal.subset_span (Set.mem_singleton _))
  let ι_B₀_Rfin : B₀ →+* R_fin :=
    { toFun := fun x => ⟨ιB x, hR_fin.symm ▸ Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)⟩
      map_one' := Subtype.ext (map_one ιB)
      map_mul' := fun x y => Subtype.ext (map_mul ιB x y)
      map_zero' := Subtype.ext (map_zero ιB)
      map_add' := fun x y => Subtype.ext (map_add ιB x y) }
  let β_fin : R_fin := ⟨β, hR_fin.symm ▸ Algebra.subset_adjoin (Or.inr rfl)⟩
  have hβ_not_Qfin : β_fin ∉ Q_fin := by
    intro hβQ
    have hpowQ : β_fin ^ e₀ ∈ Q_fin := by
      have : e₀ = (e₀ - 1) + 1 := by omega
      rw [this, pow_succ]
      exact Ideal.mul_mem_left Q_fin _ hβQ
    have hpow_eq : β_fin ^ e₀ =
        ι_B₀_Rfin (s ^ (e₀ - 1) * a) * algebraMap V R_fin (↑(u_V⁻¹) : V) := Subtype.ext hβ_pow_B
    rw [hpow_eq] at hpowQ
    have hsa_Q : ι_B₀_Rfin (s ^ (e₀ - 1) * a) ∈ Q_fin := by
      have h1 := Ideal.mul_mem_right (algebraMap V R_fin (u_V : V)) Q_fin hpowQ
      rw [mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one] at h1
      exact h1
    have hsa_Q₀ : s ^ (e₀ - 1) * a ∈ Q₀ := hsa_Q
    rcases (‹Q₀.IsMaximal›).isPrime.mem_or_mem hsa_Q₀ with hs_pow | haQ
    · exact hs_not_Q₀ ((‹Q₀.IsMaximal›).isPrime.mem_of_pow_mem _ hs_pow)
    · exact ha_not_Q₀ haQ
  have hp_mem_Iπ : algebraMap R_fin R_loc (ι_B₀_Rfin p) ∈ I_π := by
    have hmul_loc : algebraMap R_fin R_loc β_fin * algebraMap R_fin R_loc (ι_B₀_Rfin p) =
        algebraMap R_fin R_loc (ι_B₀_Rfin s) * π_loc ^ m_exp := by
      rw [← map_mul]
      have h1 : β_fin * ι_B₀_Rfin p = ι_B₀_Rfin s * algebraMap V R_fin π_V ^ m_exp :=
        Subtype.ext hβ_mul_p
      rw [h1, map_mul, map_pow, ← IsScalarTower.algebraMap_apply V R_fin R_loc]
    have hβu : IsUnit (algebraMap R_fin R_loc β_fin) :=
      IsLocalization.map_units R_loc (⟨β_fin, hβ_not_Qfin⟩ : Q_fin.primeCompl)
    have hinv : (↑(hβu.unit⁻¹) : R_loc) * algebraMap R_fin R_loc β_fin = 1 := by
      have h := Units.inv_mul hβu.unit; rwa [hβu.unit_spec] at h
    have hp_eq : algebraMap R_fin R_loc (ι_B₀_Rfin p) =
        (↑(hβu.unit⁻¹) : R_loc) * algebraMap R_fin R_loc (ι_B₀_Rfin s) * π_loc ^ m_exp := by
      calc algebraMap R_fin R_loc (ι_B₀_Rfin p)
          = (↑(hβu.unit⁻¹) : R_loc) * (algebraMap R_fin R_loc β_fin * algebraMap R_fin R_loc (ι_B₀_Rfin p)) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = _ := by rw [hmul_loc, mul_assoc]
    rw [hp_eq]
    have hm1 : m_exp = (m_exp - 1) + 1 := by omega
    rw [hm1, pow_succ, ← mul_assoc]
    exact Ideal.mul_mem_left I_π _ (Ideal.subset_span (Set.mem_singleton _))
  have hQ₀_to_zero : ∀ q ∈ Q₀, Ideal.Quotient.mk I_π (algebraMap R_fin R_loc (ι_B₀_Rfin q)) = 0 := by
    intro q hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hq_W₀ : algebraMap B₀ W₀ q ∈ Ideal.span ({algebraMap B₀ W₀ p} : Set W₀) := by
      rw [← hmaxW₀, ← IsLocalization.AtPrime.map_eq_maximalIdeal Q₀ W₀]
      exact Ideal.mem_map_of_mem _ hq
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hq_W₀
    obtain ⟨⟨b, t⟩, ht_eq⟩ := IsLocalization.surj Q₀.primeCompl w
    have htb : t.1 * q = b * p := by
      apply IsLocalization.injective W₀ Q₀.primeCompl_le_nonZeroDivisors
      rw [map_mul, map_mul]
      calc algebraMap B₀ W₀ t.1 * algebraMap B₀ W₀ q
          = (w * algebraMap B₀ W₀ t.1) * algebraMap B₀ W₀ p := by rw [hw]; ring
        _ = algebraMap B₀ W₀ b * algebraMap B₀ W₀ p := by rw [ht_eq]
    have htu : IsUnit (algebraMap R_fin R_loc (ι_B₀_Rfin t.1)) :=
      IsLocalization.map_units R_loc (⟨ι_B₀_Rfin t.1, fun h => t.2 h⟩ : Q_fin.primeCompl)
    have hinv : (↑(htu.unit⁻¹) : R_loc) * algebraMap R_fin R_loc (ι_B₀_Rfin t.1) = 1 := by
      have h := Units.inv_mul htu.unit; rwa [htu.unit_spec] at h
    have hq_eq : algebraMap R_fin R_loc (ι_B₀_Rfin q) =
        (↑(htu.unit⁻¹) : R_loc) * algebraMap R_fin R_loc (ι_B₀_Rfin b) *
          algebraMap R_fin R_loc (ι_B₀_Rfin p) := by
      have h1 : algebraMap R_fin R_loc (ι_B₀_Rfin t.1) * algebraMap R_fin R_loc (ι_B₀_Rfin q) =
          algebraMap R_fin R_loc (ι_B₀_Rfin b) * algebraMap R_fin R_loc (ι_B₀_Rfin p) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, htb]
      calc algebraMap R_fin R_loc (ι_B₀_Rfin q)
          = (↑(htu.unit⁻¹) : R_loc) *
              (algebraMap R_fin R_loc (ι_B₀_Rfin t.1) * algebraMap R_fin R_loc (ι_B₀_Rfin q)) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = _ := by rw [h1, mul_assoc]
    rw [hq_eq]
    exact Ideal.mul_mem_left I_π _ hp_mem_Iπ
  -- Factor `B₀ → E_loc` through `κ_Q₀ := B₀ ⧸ Q₀`!
  let κ_V₀ := V₀ ⧸ maximalIdeal V₀
  let κ_Q₀ := B₀ ⧸ Q₀
  let : Field κ_V₀ := Ideal.Quotient.field (maximalIdeal V₀)
  let : Field κ_Q₀ := Ideal.Quotient.field Q₀
  have hmV₀_eq : maximalIdeal V₀ = Ideal.span ({π₀} : Set V₀) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π₀).mp hπ₀
  let : Algebra κ_V₀ κ_Q₀ := dvrQuotientAlg hπ₀ Q₀ hπ₀_Q₀
  have : Algebra.IsSeparable κ_V₀ κ_Q₀ := hsep_Q₀
  have : FiniteDimensional κ_V₀ κ_Q₀ := by
    obtain ⟨S₀, hS₀⟩ := Module.Finite.fg_top (R := V₀) (M := B₀)
    refine Module.Finite.of_fg_top ⟨S₀.image (Ideal.Quotient.mk Q₀), ?_⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : x ∈ Submodule.span V₀ (S₀ : Set B₀) := hS₀ ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ => Ideal.Quotient.mk Q₀ w ∈ _) ?_ ?_ ?_ ?_ hx
    · intro w hw; exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw))
    · rw [map_zero]; exact zero_mem _
    · intro w₁ w₂ _ _ h₁ h₂; rw [map_add]; exact add_mem h₁ h₂
    · intro c w _ hw
      have : Ideal.Quotient.mk Q₀ (c • w) =
          (Ideal.Quotient.mk (maximalIdeal V₀) c) • Ideal.Quotient.mk Q₀ w := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        have hlift : algebraMap κ_V₀ κ_Q₀ (Ideal.Quotient.mk (maximalIdeal V₀) c) =
            Ideal.Quotient.mk Q₀ (algebraMap V₀ B₀ c) := Ideal.Quotient.lift_mk _ _ _
        rw [hlift]
      rw [this]; exact Submodule.smul_mem _ _ hw
  let ι_V₀_V : κ_V₀ →+* κ_V :=
    Ideal.Quotient.lift (maximalIdeal V₀) ((Ideal.Quotient.mk (maximalIdeal V)).comp (algebraMap V₀ V))
      fun a ha => by
        rw [hmV₀_eq, Ideal.mem_span_singleton] at ha
        obtain ⟨c, rfl⟩ := ha
        change Ideal.Quotient.mk (maximalIdeal V) (algebraMap V₀ V (π₀ * c)) = 0
        rw [map_mul, hram_V, Ideal.Quotient.eq_zero_iff_mem]
        have hpow : π_V ^ e_V ∈ maximalIdeal V := by
          have : e_V = (e_V - 1) + 1 := by omega
          rw [this, pow_succ]
          exact Ideal.mul_mem_left _ _ (by rw [hmV_eq]; exact Ideal.subset_span rfl)
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hpow)
  let j₀ : κ_Q₀ →+* E_loc :=
    Ideal.Quotient.lift Q₀ ((Ideal.Quotient.mk I_π).comp ((algebraMap R_fin R_loc).comp ι_B₀_Rfin))
      hQ₀_to_zero
  have hj₀_compat : j₀.comp (algebraMap κ_V₀ κ_Q₀) = (algebraMap κ_V E_loc).comp ι_V₀_V := by
    apply Ideal.Quotient.ringHom_ext
    ext a
    change j₀ (algebraMap κ_V₀ κ_Q₀ (Ideal.Quotient.mk (maximalIdeal V₀) a)) =
      algebraMap κ_V E_loc (ι_V₀_V (Ideal.Quotient.mk (maximalIdeal V₀) a))
    have h1 : algebraMap κ_V₀ κ_Q₀ (Ideal.Quotient.mk (maximalIdeal V₀) a) =
        Ideal.Quotient.mk Q₀ (algebraMap V₀ B₀ a) := Ideal.Quotient.lift_mk _ _ _
    have h2 : ι_V₀_V (Ideal.Quotient.mk (maximalIdeal V₀) a) =
        Ideal.Quotient.mk (maximalIdeal V) (algebraMap V₀ V a) := Ideal.Quotient.lift_mk _ _ _
    have h3 : algebraMap κ_V E_loc (Ideal.Quotient.mk (maximalIdeal V) (algebraMap V₀ V a)) =
        Ideal.Quotient.mk I_π (algebraMap V R_loc (algebraMap V₀ V a)) := Ideal.Quotient.lift_mk _ _ _
    rw [h1, h2, h3]
    change Ideal.Quotient.mk I_π (algebraMap R_fin R_loc (ι_B₀_Rfin (algebraMap V₀ B₀ a))) = _
    congr 1
    have h4 : ι_B₀_Rfin (algebraMap V₀ B₀ a) = algebraMap V R_fin (algebraMap V₀ V a) :=
      Subtype.ext (hιB_V₀ a)
    rw [h4, ← IsScalarTower.algebraMap_apply V R_fin R_loc]
  -- Step A: Primitive element `θ` of `κ_Q₀ / κ_V₀` gives field `K₁ = κ_V[j₀ θ] ⊆ E_loc`!
  obtain ⟨θ, hθ_gen⟩ := Field.exists_primitive_element κ_V₀ κ_Q₀
  let f₁ : Polynomial κ_V := (minpoly κ_V₀ θ).map ι_V₀_V
  have hf₁_sep : f₁.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable κ_V₀ θ)
  have hf₁_root : Polynomial.aeval (j₀ θ) f₁ = 0 := by
    have h1 : Polynomial.aeval θ (minpoly κ_V₀ θ) = 0 := minpoly.aeval κ_V₀ θ
    have h2 := congr_arg j₀ h1
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hj₀_compat] at h2
    simpa [f₁, Polynomial.aeval_def, Polynomial.eval₂_map] using h2
  obtain ⟨I₁, hI₁_max, hQ₁_sep, ⟨e₁⟩⟩ :=
    subalgebra_adjoin_root_separable_of_isLocalRing (j₀ θ) f₁ hf₁_sep hf₁_root
  let K₁ := Polynomial κ_V ⧸ I₁
  let : Field K₁ := Ideal.Quotient.field I₁
  have : Algebra.IsSeparable κ_V K₁ := hQ₁_sep
  let ι_K₁ : K₁ →ₐ[κ_V] E_loc := (Algebra.adjoin κ_V ({j₀ θ} : Set E_loc)).val.comp e₁.toAlgHom
  let : Algebra K₁ E_loc := ι_K₁.toRingHom.toAlgebra
  have : IsScalarTower κ_V K₁ E_loc := IsScalarTower.of_algebraMap_eq fun c => (ι_K₁.commutes c).symm
  have hj₀_mem_adj : ∀ y : κ_Q₀, j₀ y ∈ Algebra.adjoin κ_V ({j₀ θ} : Set E_loc) := by
    intro y
    have hy : y ∈ IntermediateField.adjoin κ_V₀ ({θ} : Set κ_Q₀) := hθ_gen ▸ trivial
    have hfin_adj : (IntermediateField.adjoin κ_V₀ ({θ} : Set κ_Q₀)).toSubalgebra =
        Algebra.adjoin κ_V₀ ({θ} : Set κ_Q₀) :=
      IntermediateField.adjoin_toSubalgebra (F := κ_V₀) ({θ} : Set κ_Q₀)
    have hy_alg : y ∈ Algebra.adjoin κ_V₀ ({θ} : Set κ_Q₀) := hfin_adj ▸ hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy_alg
    obtain ⟨P, rfl⟩ := hy_alg
    have hP : j₀ (Polynomial.aeval θ P) = Polynomial.aeval (j₀ θ) (P.map ι_V₀_V) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map, hj₀_compat]
    change j₀ (Polynomial.aeval θ P) ∈ _
    rw [hP, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨P.map ι_V₀_V, rfl⟩
  let lift₀ : κ_Q₀ → K₁ := fun y => e₁.symm ⟨j₀ y, hj₀_mem_adj y⟩
  have hlift₀ : ∀ y : κ_Q₀, algebraMap K₁ E_loc (lift₀ y) = j₀ y := fun y => by
    change (e₁ (e₁.symm ⟨j₀ y, hj₀_mem_adj y⟩) : E_loc) = j₀ y
    rw [AlgEquiv.apply_symm_apply]
  -- Step B: Call `local_ring_separable_of_adjoin_root_tower` for `K₁ ⊆ K₁[β̄] = E_loc`!
  let βbar : E_loc := Ideal.Quotient.mk I_π (algebraMap R_fin R_loc β_fin)
  let cbar : K₁ :=
    lift₀ (Ideal.Quotient.mk Q₀ (s ^ (e₀ - 1) * a)) *
      algebraMap κ_V K₁ (Ideal.Quotient.mk (maximalIdeal V) (↑(u_V⁻¹) : V))
  have hcbar_val : algebraMap K₁ E_loc cbar =
      j₀ (Ideal.Quotient.mk Q₀ (s ^ (e₀ - 1) * a)) *
        algebraMap κ_V E_loc (Ideal.Quotient.mk (maximalIdeal V) (↑(u_V⁻¹) : V)) := by
    rw [map_mul, hlift₀]
    exact congr_arg _ (ι_K₁.commutes _)
  have hcbar_ne0 : cbar ≠ 0 := by
    intro h0
    have hmul0 : j₀ (Ideal.Quotient.mk Q₀ (s ^ (e₀ - 1) * a)) *
        algebraMap κ_V E_loc (Ideal.Quotient.mk (maximalIdeal V) (↑(u_V⁻¹) : V)) = 0 := by
      rw [← hcbar_val, h0, map_zero]
    have hu_unit : IsUnit (algebraMap κ_V E_loc (Ideal.Quotient.mk (maximalIdeal V) (↑(u_V⁻¹) : V))) :=
      (u_V⁻¹.isUnit.map (Ideal.Quotient.mk (maximalIdeal V))).map (algebraMap κ_V E_loc)
    have hjsa0 : j₀ (Ideal.Quotient.mk Q₀ (s ^ (e₀ - 1) * a)) = 0 :=
      hu_unit.mul_left_eq_zero.mp hmul0
    have hmk0 : Ideal.Quotient.mk Q₀ (s ^ (e₀ - 1) * a) = 0 :=
      (RingHom.injective j₀) (hjsa0.trans (map_zero j₀).symm)
    have hsaQ₀ : s ^ (e₀ - 1) * a ∈ Q₀ := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    rcases (‹Q₀.IsMaximal›).isPrime.mem_or_mem hsaQ₀ with hsp | haq
    · exact hs_not_Q₀ ((‹Q₀.IsMaximal›).isPrime.mem_of_pow_mem _ hsp)
    · exact ha_not_Q₀ haq
  have hβbar_pow : βbar ^ e₀ = algebraMap K₁ E_loc cbar := by
    rw [hcbar_val]
    change (Ideal.Quotient.mk I_π (algebraMap R_fin R_loc β_fin)) ^ e₀ = _
    rw [← map_pow, ← map_pow]
    have h1 : β_fin ^ e₀ = ι_B₀_Rfin (s ^ (e₀ - 1) * a) * algebraMap V R_fin (↑(u_V⁻¹) : V) :=
      Subtype.ext hβ_pow_B
    rw [h1, map_mul, map_mul]
    have hlhs_u : Ideal.Quotient.mk I_π (algebraMap R_fin R_loc (algebraMap V R_fin (↑(u_V⁻¹) : V))) =
        algebraMap κ_V E_loc (Ideal.Quotient.mk (maximalIdeal V) (↑(u_V⁻¹) : V)) := by
      rw [← IsScalarTower.algebraMap_apply V R_fin R_loc]
      exact (Ideal.Quotient.lift_mk (maximalIdeal V)
        ((Ideal.Quotient.mk I_π).comp (algebraMap V R_loc)) _).symm
    rw [hlhs_u]
    rfl
  have hRfin_in_K₂ : ∀ r : R_fin,
      Ideal.Quotient.mk I_π (algebraMap R_fin R_loc r) ∈ Algebra.adjoin K₁ ({βbar} : Set E_loc) := by
    rintro ⟨u, hu⟩
    have hu' : u ∈ Algebra.adjoin V (Set.range ιB ∪ {β}) := hR_fin ▸ hu
    refine Algebra.adjoin_induction (p := fun u hu' =>
      Ideal.Quotient.mk I_π (algebraMap R_fin R_loc ⟨u, hR_fin.symm ▸ hu'⟩) ∈
        Algebra.adjoin K₁ ({βbar} : Set E_loc))
      ?_ ?_ ?_ ?_ hu'
    · rintro z (⟨x, rfl⟩ | hz)
      · have hx_eq : Ideal.Quotient.mk I_π (algebraMap R_fin R_loc
            ⟨ιB x, hR_fin.symm ▸ Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)⟩) =
            algebraMap K₁ E_loc (lift₀ (Ideal.Quotient.mk Q₀ x)) := by
          rw [hlift₀]; rfl
        rw [hx_eq]
        exact (Algebra.adjoin K₁ ({βbar} : Set E_loc)).algebraMap_mem _
      · have hz_eq : Ideal.Quotient.mk I_π (algebraMap R_fin R_loc
            ⟨z, hR_fin.symm ▸ Algebra.subset_adjoin (Or.inr hz)⟩) = βbar := by
          congr 2; exact Subtype.ext hz
        rw [hz_eq]
        exact Algebra.subset_adjoin rfl
    · intro c
      have hc0 : (⟨algebraMap V B' c, hR_fin.symm ▸ Subalgebra.algebraMap_mem _ c⟩ : R_fin) =
          algebraMap V R_fin c := rfl
      have hc : Ideal.Quotient.mk I_π (algebraMap R_fin R_loc (algebraMap V R_fin c)) =
          algebraMap κ_V E_loc (Ideal.Quotient.mk (maximalIdeal V) c) := by
        rw [← IsScalarTower.algebraMap_apply V R_fin R_loc]
        exact (Ideal.Quotient.lift_mk (maximalIdeal V)
          ((Ideal.Quotient.mk I_π).comp (algebraMap V R_loc)) _).symm
      rw [hc0, hc, IsScalarTower.algebraMap_apply κ_V K₁ E_loc]
      exact (Algebra.adjoin K₁ ({βbar} : Set E_loc)).algebraMap_mem
        (algebraMap κ_V K₁ (Ideal.Quotient.mk (maximalIdeal V) c))
    · intro x y hx hy h₁ h₂
      have : (⟨x + y, hR_fin.symm ▸ Subalgebra.add_mem _ hx hy⟩ : R_fin) =
          ⟨x, hR_fin.symm ▸ hx⟩ + ⟨y, hR_fin.symm ▸ hy⟩ := rfl
      rw [this, map_add, map_add]; exact Subalgebra.add_mem _ h₁ h₂
    · intro x y hx hy h₁ h₂
      have : (⟨x * y, hR_fin.symm ▸ Subalgebra.mul_mem _ hx hy⟩ : R_fin) =
          ⟨x, hR_fin.symm ▸ hx⟩ * ⟨y, hR_fin.symm ▸ hy⟩ := rfl
      rw [this, map_mul, map_mul]; exact Subalgebra.mul_mem _ h₁ h₂
  have hcover : ∀ z : E_loc, ∃ a b : Algebra.adjoin K₁ ({βbar} : Set E_loc),
      IsUnit b.1 ∧ z * b.1 = a.1 := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj Q_fin.primeCompl w
    refine ⟨⟨Ideal.Quotient.mk I_π (algebraMap R_fin R_loc r), hRfin_in_K₂ r⟩,
      ⟨Ideal.Quotient.mk I_π (algebraMap R_fin R_loc t.1), hRfin_in_K₂ t.1⟩,
      (IsLocalization.map_units R_loc t).map (Ideal.Quotient.mk I_π), ?_⟩
    rw [← map_mul, hrt]
  obtain ⟨hE_field, hsep_E⟩ :=
    local_ring_separable_of_adjoin_root_tower βbar cbar hcbar_ne0 he₀_pos he₀_ne0 hβbar_pow hcover
  have hI_max : I_π.IsMaximal := Ideal.Quotient.maximal_ideal_iff_isField_quotient I_π |>.mpr hE_field
  have hmax_Rloc : maximalIdeal R_loc = I_π := (IsLocalRing.eq_maximalIdeal hI_max).symm
  exact ⟨hmax_Rloc, hsep_E⟩

/-- Helper 4 for 1D Tame Abhyankar: transfer residue-field separability across an isomorphism
`eRW : R_loc ≃ₐ[V] W` where `W = B'_Q` and `maximalIdeal R_loc = Ideal.span {π_V}`. Keeping
`R_loc` and `W` abstract avoids unfolding `Localization.AtPrime` inside `Algebra.IsSeparable`. -/
lemma dvr_transfer_separable_from_loc
    {V B' R_loc W : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {π_V : V} (hπ_V : Irreducible π_V)
    [CommRing B'] [Algebra V B']
    (Q : Ideal B') [Q.IsMaximal] (hπ_V_Q : algebraMap V B' π_V ∈ Q)
    [CommRing R_loc] [IsLocalRing R_loc] [Algebra V R_loc]
    [CommRing W] [IsLocalRing W] [Algebra V W] [Algebra B' W] [IsScalarTower V B' W]
    [IsLocalization.AtPrime W Q]
    (eRW : R_loc ≃ₐ[V] W)
    (hmax_Rloc : maximalIdeal R_loc = Ideal.span ({algebraMap V R_loc π_V} : Set R_loc))
    (hsep_E : let I_π : Ideal R_loc := Ideal.span ({algebraMap V R_loc π_V} : Set R_loc)
      letI : Algebra (V ⧸ maximalIdeal V) (R_loc ⧸ I_π) :=
        dvrQuotientAlg hπ_V I_π (Ideal.subset_span (Set.mem_singleton _))
      Algebra.IsSeparable (V ⧸ maximalIdeal V) (R_loc ⧸ I_π)) :
    letI : Algebra (V ⧸ maximalIdeal V) (B' ⧸ Q) := dvrQuotientAlg hπ_V Q hπ_V_Q
    Algebra.IsSeparable (V ⧸ maximalIdeal V) (B' ⧸ Q) := by
  let I_π : Ideal R_loc := Ideal.span ({algebraMap V R_loc π_V} : Set R_loc)
  let κ_V := V ⧸ maximalIdeal V
  let : Field κ_V := Ideal.Quotient.field (maximalIdeal V)
  let : Algebra κ_V (R_loc ⧸ I_π) := dvrQuotientAlg hπ_V I_π (Ideal.subset_span (Set.mem_singleton _))
  let : Algebra κ_V (B' ⧸ Q) := dvrQuotientAlg hπ_V Q hπ_V_Q
  have hker_Q : RingHom.ker (((Ideal.Quotient.mk I_π).comp eRW.symm.toRingHom).comp
      (algebraMap B' W)) = Q := by
    ext x
    simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    change eRW.symm (algebraMap B' W x) ∈ Ideal.span ({algebraMap V R_loc π_V} : Set R_loc) ↔ x ∈ Q
    rw [← hmax_Rloc]
    have h1 : eRW.symm (algebraMap B' W x) ∈ maximalIdeal R_loc ↔
        algebraMap B' W x ∈ maximalIdeal W := by
      have hm : Ideal.comap eRW.symm.toRingHom (maximalIdeal R_loc) = maximalIdeal W :=
        IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ eRW.symm.surjective)
      exact SetLike.ext_iff.mp hm (algebraMap B' W x)
    rw [h1]
    constructor
    · intro hmem
      by_contra hxQ
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem (IsLocalization.map_units W (⟨x, hxQ⟩ : Q.primeCompl))
    · intro hxQ
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q W]
      exact Ideal.mem_map_of_mem _ hxQ
  have hsurj_Q : Function.Surjective (((Ideal.Quotient.mk I_π).comp eRW.symm.toRingHom).comp
      (algebraMap B' W)) := by
    intro y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj Q.primeCompl (eRW w)
    let : Field (B' ⧸ Q) := Ideal.Quotient.field Q
    have ht_ne0 : Ideal.Quotient.mk Q t.1 ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp t.2
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk Q b * (Ideal.Quotient.mk Q t.1)⁻¹)
    refine ⟨b', ?_⟩
    have hdiff_Q : b' * t.1 - b ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hb', mul_assoc,
        inv_mul_cancel₀ ht_ne0, mul_one, sub_self]
    have hdiff_mW : algebraMap B' W (b' * t.1 - b) ∈ maximalIdeal W := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q W]
      exact Ideal.mem_map_of_mem _ hdiff_Q
    have hwt : (algebraMap B' W b' - eRW w) * algebraMap B' W t.1 ∈ maximalIdeal W := by
      rw [sub_mul, ← map_mul, hbt, ← map_sub]; exact hdiff_mW
    have htu : IsUnit (algebraMap B' W t.1) := IsLocalization.map_units W t
    have hsub_mW : algebraMap B' W b' - eRW w ∈ maximalIdeal W := by
      have h1 := Ideal.mul_mem_right (↑(htu.unit⁻¹) : W) (maximalIdeal W) hwt
      have hinv : algebraMap B' W t.1 * (↑(htu.unit⁻¹) : W) = 1 := by
        have h := Units.mul_inv htu.unit; rwa [htu.unit_spec] at h
      rw [mul_assoc, hinv, mul_one] at h1
      exact h1
    have hsub_Iπ : eRW.symm (algebraMap B' W b') - w ∈ I_π := by
      change eRW.symm (algebraMap B' W b') - w ∈ Ideal.span ({algebraMap V R_loc π_V} : Set R_loc)
      rw [← hmax_Rloc]
      have hm : Ideal.comap eRW.symm.toRingHom (maximalIdeal R_loc) = maximalIdeal W :=
        IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ eRW.symm.surjective)
      have : eRW.symm (algebraMap B' W b' - eRW w) ∈ maximalIdeal R_loc := by
        rw [← hm] at hsub_mW; exact hsub_mW
      simpa [map_sub] using this
    exact (Ideal.Quotient.eq (I := I_π)).mpr hsub_Iπ
  let e_Q_E : (B' ⧸ Q) ≃ₐ[κ_V] (R_loc ⧸ I_π) :=
    { (Ideal.quotEquivOfEq hker_Q.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj_Q) with
      commutes' := fun c => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        have h1 : algebraMap κ_V (B' ⧸ Q) (Ideal.Quotient.mk (maximalIdeal V) a) =
            Ideal.Quotient.mk Q (algebraMap V B' a) := Ideal.Quotient.lift_mk _ _ _
        have h2 : algebraMap κ_V (R_loc ⧸ I_π) (Ideal.Quotient.mk (maximalIdeal V) a) =
            Ideal.Quotient.mk I_π (algebraMap V R_loc a) := Ideal.Quotient.lift_mk _ _ _
        rw [h1, h2]
        change Ideal.Quotient.mk I_π (eRW.symm (algebraMap B' W (algebraMap V B' a))) = _
        congr 1
        rw [← IsScalarTower.algebraMap_apply V B' W a, eRW.symm.commutes] }
  have : Algebra.IsSeparable κ_V (R_loc ⧸ I_π) := hsep_E
  refine ⟨fun y => ?_⟩
  have h1 : IsSeparable κ_V (e_Q_E y) := Algebra.IsSeparable.isSeparable κ_V (e_Q_E y)
  have hmp : minpoly κ_V y = minpoly κ_V (e_Q_E y) :=
    (minpoly.algHom_eq e_Q_E.toAlgHom e_Q_E.injective y).symm
  rwa [IsSeparable, hmp]

/-- Helper 5 for 1D Tame Abhyankar: if `R_fin ⊆ B'_V ⊆ L` has fraction field `L`, `Q` is a prime of
`B'_V` containing `π_V`, and `R_loc = (R_fin)_{Q ∩ R_fin}` is a valuation ring with
`maximalIdeal R_loc = Ideal.span {π_V}`, then the canonical `V`-algebra map `R_loc → (B'_V)_Q` is
a `V`-algebra isomorphism! Keeping `R_loc` and `W` abstract avoids unfolding `Localization.AtPrime`. -/
lemma dvr_valuationRing_loc_equiv_dvr
    {V L : Type*} [CommRing V] [IsDomain V] [Field L] [Algebra V L]
    (π_V : V)
    (B'_V : Subalgebra V L)
    (Q : Ideal B'_V) [Q.IsPrime] (hπ_V_Q : algebraMap V B'_V π_V ∈ Q)
    (R_fin : Subalgebra V B'_V)
    (hF_Rfin_top : ∀ z : L, ∃ (a b : R_fin), b ≠ 0 ∧ z * b.1.1 = a.1.1)
    (R_loc W : Type*)
    [CommRing R_loc] [IsDomain R_loc] [ValuationRing R_loc]
    [Algebra V R_loc] [Algebra R_fin R_loc] [IsScalarTower V R_fin R_loc]
    [IsLocalization.AtPrime R_loc (Q.comap R_fin.val.toRingHom)]
    [CommRing W] [IsDomain W] [IsLocalRing W]
    [Algebra V W] [Algebra B'_V W] [IsScalarTower V B'_V W]
    [IsLocalization.AtPrime W Q]
    (hmax_Rloc : maximalIdeal R_loc = Ideal.span ({algebraMap V R_loc π_V} : Set R_loc)) :
    Nonempty (R_loc ≃ₐ[V] W) := by
  let Q_fin : Ideal R_fin := Q.comap R_fin.val.toRingHom
  have : Q_fin.IsPrime := Ideal.IsPrime.comap R_fin.val.toRingHom
  let π_loc : R_loc := algebraMap V R_loc π_V
  let I_π : Ideal R_loc := Ideal.span ({π_loc} : Set R_loc)
  have hmap_u : ∀ s : Q_fin.primeCompl,
      IsUnit (((algebraMap B'_V W).comp R_fin.val.toRingHom) s.1) :=
    fun s => IsLocalization.map_units W (⟨s.1.1, show s.1.1 ∉ Q from s.2⟩ : Q.primeCompl)
  let φ_loc_ring : R_loc →+* W :=
    IsLocalization.lift (M := Q_fin.primeCompl) (g := (algebraMap B'_V W).comp R_fin.val.toRingHom) hmap_u
  let φ_loc : R_loc →ₐ[V] W :=
    { φ_loc_ring with
      commutes' := fun v => by
        rw [IsScalarTower.algebraMap_apply V R_fin R_loc]
        exact (IsLocalization.lift_eq hmap_u (algebraMap V R_fin v)).trans
          (IsScalarTower.algebraMap_apply V B'_V W v).symm }
  have hφ_loc_comp : ∀ r : R_fin, φ_loc (algebraMap R_fin R_loc r) = algebraMap B'_V W r.1 :=
    fun r => IsLocalization.lift_eq hmap_u r
  let embW : W →+* L := IsLocalization.lift (M := Q.primeCompl)
    (g := B'_V.val.toRingHom)
    (fun s => isUnit_iff_ne_zero.mpr fun h0 => by
      have hs0 : s.1 = 0 := Subtype.ext h0
      exact s.2 (hs0 ▸ Q.zero_mem))
  have hembW_eq : ∀ b : B'_V, embW (algebraMap B'_V W b) = b.1 := fun b => IsLocalization.lift_eq _ b
  have hW_inj : Function.Injective embW := by
    intro w₁ w₂ h
    obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj Q.primeCompl w₁
    obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.surj Q.primeCompl w₂
    have hL : a₁.1 * s₂.1.1 = a₂.1 * s₁.1.1 := by
      have h1' := congr_arg embW h₁
      have h2' := congr_arg embW h₂
      simp only [map_mul, hembW_eq] at h1' h2'
      calc a₁.1 * s₂.1.1 = embW w₁ * s₁.1.1 * s₂.1.1 := by rw [← h1']
        _ = embW w₂ * s₂.1.1 * s₁.1.1 := by rw [h]; ring
        _ = a₂.1 * s₁.1.1 := by rw [h2']
    have hB' : a₁ * s₂.1 = a₂ * s₁.1 := Subtype.ext hL
    have hs₁_ne0 : algebraMap B'_V W s₁.1 ≠ 0 := (IsLocalization.map_units W s₁).ne_zero
    have hs₂_ne0 : algebraMap B'_V W s₂.1 ≠ 0 := (IsLocalization.map_units W s₂).ne_zero
    apply mul_right_cancel₀ hs₁_ne0
    apply mul_right_cancel₀ hs₂_ne0
    calc w₁ * algebraMap B'_V W s₁.1 * algebraMap B'_V W s₂.1
        = algebraMap B'_V W a₁ * algebraMap B'_V W s₂.1 := by rw [h₁]
      _ = algebraMap B'_V W a₂ * algebraMap B'_V W s₁.1 := by rw [← map_mul, ← map_mul, hB']
      _ = w₂ * algebraMap B'_V W s₂.1 * algebraMap B'_V W s₁.1 := by rw [h₂]
      _ = w₂ * algebraMap B'_V W s₁.1 * algebraMap B'_V W s₂.1 := by ring
  have hφ_inj : Function.Injective φ_loc := by
    intro x₁ x₂ h
    obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj Q_fin.primeCompl x₁
    obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.surj Q_fin.primeCompl x₂
    have heq_W : algebraMap B'_V W (a₁.1 * s₂.1.1) = algebraMap B'_V W (a₂.1 * s₁.1.1) := by
      rw [map_mul, map_mul, ← hφ_loc_comp, ← hφ_loc_comp, ← hφ_loc_comp, ← hφ_loc_comp]
      have h1' := congr_arg φ_loc h₁
      have h2' := congr_arg φ_loc h₂
      rw [map_mul] at h1' h2'
      calc φ_loc (algebraMap R_fin R_loc a₁) * φ_loc (algebraMap R_fin R_loc s₂.1)
          = φ_loc x₁ * φ_loc (algebraMap R_fin R_loc s₁.1) * φ_loc (algebraMap R_fin R_loc s₂.1) := by
            rw [← h1']
        _ = φ_loc x₂ * φ_loc (algebraMap R_fin R_loc s₂.1) * φ_loc (algebraMap R_fin R_loc s₁.1) := by
            rw [h]; ring
        _ = φ_loc (algebraMap R_fin R_loc a₂) * φ_loc (algebraMap R_fin R_loc s₁.1) := by rw [h2']
    have heq_Rfin : a₁ * s₂.1 = a₂ * s₁.1 :=
      Subtype.ext (IsLocalization.injective W Q.primeCompl_le_nonZeroDivisors heq_W)
    have hs₁_ne0 : algebraMap R_fin R_loc s₁.1 ≠ 0 := (IsLocalization.map_units R_loc s₁).ne_zero
    have hs₂_ne0 : algebraMap R_fin R_loc s₂.1 ≠ 0 := (IsLocalization.map_units R_loc s₂).ne_zero
    apply mul_right_cancel₀ hs₁_ne0
    apply mul_right_cancel₀ hs₂_ne0
    calc x₁ * algebraMap R_fin R_loc s₁.1 * algebraMap R_fin R_loc s₂.1
        = algebraMap R_fin R_loc a₁ * algebraMap R_fin R_loc s₂.1 := by rw [h₁]
      _ = algebraMap R_fin R_loc a₂ * algebraMap R_fin R_loc s₁.1 := by
          rw [← map_mul, ← map_mul, heq_Rfin]
      _ = x₂ * algebraMap R_fin R_loc s₂.1 * algebraMap R_fin R_loc s₁.1 := by rw [h₂]
      _ = x₂ * algebraMap R_fin R_loc s₁.1 * algebraMap R_fin R_loc s₂.1 := by ring
  have hφ_surj : Function.Surjective φ_loc := by
    intro w
    obtain ⟨a, b, hb0, hab⟩ := hF_Rfin_top (embW w)
    let aL : R_loc := algebraMap R_fin R_loc a
    let bL : R_loc := algebraMap R_fin R_loc b
    have hbL_ne0 : bL ≠ 0 := fun h0 =>
      hb0 (IsLocalization.injective R_loc Q_fin.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm))
    have hw_eq : w * φ_loc bL = φ_loc aL := by
      apply hW_inj
      rw [map_mul, hφ_loc_comp, hφ_loc_comp, hembW_eq, hembW_eq]
      exact hab
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond aL bL
    · by_cases hcu : IsUnit c
      · refine ⟨(↑(hcu.unit⁻¹) : R_loc), ?_⟩
        have hbφ_ne0 : φ_loc bL ≠ 0 := fun h0 => hbL_ne0 (hφ_inj (h0.trans (map_zero φ_loc).symm))
        apply mul_right_cancel₀ hbφ_ne0
        have hinv : (↑(hcu.unit⁻¹) : R_loc) * c = 1 := by
          have h := Units.inv_mul hcu.unit; rwa [hcu.unit_spec] at h
        rw [hw_eq, ← hc, map_mul, ← mul_assoc, mul_comm (φ_loc (↑(hcu.unit⁻¹) : R_loc)), mul_assoc,
          ← map_mul, hinv, map_one, mul_one]
      · exfalso
        have hc_mem : c ∈ I_π := by
          change c ∈ Ideal.span ({algebraMap V R_loc π_V} : Set R_loc)
          rw [← hmax_Rloc]; exact (IsLocalRing.mem_maximalIdeal c).mpr hcu
        obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hc_mem
        have hφc_mW : φ_loc c ∈ maximalIdeal W := by
          rw [hd, map_mul]
          have hπW : φ_loc π_loc ∈ maximalIdeal W := by
            have : φ_loc π_loc = algebraMap B'_V W (algebraMap V B'_V π_V) := by
              change φ_loc (algebraMap V R_loc π_V) = _
              rw [AlgHom.commutes, IsScalarTower.algebraMap_apply V B'_V W]
            rw [this, ← IsLocalization.AtPrime.map_eq_maximalIdeal Q W]
            exact Ideal.mem_map_of_mem _ hπ_V_Q
          exact Ideal.mul_mem_right _ _ hπW
        have hwc1 : w * φ_loc c = 1 := by
          have hbφ_ne0 : φ_loc bL ≠ 0 := fun h0 => hbL_ne0 (hφ_inj (h0.trans (map_zero φ_loc).symm))
          apply mul_right_cancel₀ hbφ_ne0
          calc w * φ_loc c * φ_loc bL = (w * φ_loc bL) * φ_loc c := by ring
            _ = φ_loc aL * φ_loc c := by rw [hw_eq]
            _ = φ_loc (aL * c) := (map_mul _ _ _).symm
            _ = 1 * φ_loc bL := by rw [hc, one_mul]
        have h1mW : (1 : W) ∈ maximalIdeal W := hwc1 ▸ Ideal.mul_mem_left _ w hφc_mW
        exact (IsLocalRing.maximalIdeal.isMaximal W).ne_top (Ideal.eq_top_of_isUnit_mem _ h1mW isUnit_one)
    · refine ⟨c, ?_⟩
      have hbφ_ne0 : φ_loc bL ≠ 0 := fun h0 => hbL_ne0 (hφ_inj (h0.trans (map_zero φ_loc).symm))
      apply mul_right_cancel₀ hbφ_ne0
      rw [hw_eq, ← hc, map_mul, mul_comm]
  exact ⟨AlgEquiv.ofBijective φ_loc ⟨hφ_inj, hφ_surj⟩⟩

/-- Helper 6 for 1D Tame Abhyankar: combines `dvr_quotient_separable_of_ram_relation`,
`dvr_valuationRing_loc_equiv_dvr`, and `dvr_transfer_separable_from_loc` on abstract localizations
`R_loc` and `W`, so `Localization.AtPrime` is synthesized only once at the call site! -/
lemma dvr_finish_from_loc_pair
    {V₀ V L : Type*}
    [CommRing V₀] [IsDomain V₀] [IsDiscreteValuationRing V₀]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Algebra V₀ V]
    {π₀ : V₀} (hπ₀ : Irreducible π₀) {π_V : V} (hπ_V : Irreducible π_V)
    {e_V : ℕ} (he_V : 1 ≤ e_V) {u_V : Vˣ}
    (hram_V : algebraMap V₀ V π₀ = (u_V : V) * π_V ^ e_V)
    [Field L] [Algebra V L]
    {B₀ : Type*} [CommRing B₀] [IsDedekindDomain B₀] [Algebra V₀ B₀] [Module.Finite V₀ B₀]
    (B'_V : Subalgebra V L) [IsDedekindDomain B'_V]
    (hπB'_ne0 : algebraMap V B'_V π_V ≠ 0)
    (ιB : B₀ →+* B'_V) (hιB_V₀ : ∀ a : V₀, ιB (algebraMap V₀ B₀ a) = algebraMap V B'_V (algebraMap V₀ V a))
    (Q : Ideal B'_V) [Q.IsMaximal] (hπ_V_Q : algebraMap V B'_V π_V ∈ Q)
    (hQ₀_max : (Q.comap ιB).IsMaximal)
    (hπ₀_Q₀ : algebraMap V₀ B₀ π₀ ∈ Q.comap ιB)
    (hsep_Q₀ : letI := dvrQuotientAlg hπ₀ (Q.comap ιB) hπ₀_Q₀
      Algebra.IsSeparable (V₀ ⧸ maximalIdeal V₀) (B₀ ⧸ Q.comap ιB))
    {p a s : B₀} (ha_not_Q₀ : a ∉ Q.comap ιB) (hs_not_Q₀ : s ∉ Q.comap ιB)
    (hmaxW₀ : maximalIdeal (Localization.AtPrime (Q.comap ιB)) =
      Ideal.span ({algebraMap B₀ (Localization.AtPrime (Q.comap ιB)) p} :
        Set (Localization.AtPrime (Q.comap ιB))))
    {e₀ m_exp : ℕ} (he₀_pos : 1 ≤ e₀) (hm_pos : 1 ≤ m_exp)
    (he₀_ne0 : ((e₀ : ℕ) : V ⧸ maximalIdeal V) ≠ 0)
    (β : B'_V)
    (hβ_mul_p : β * ιB p = ιB s * algebraMap V B'_V π_V ^ m_exp)
    (hβ_pow_B : β ^ e₀ = ιB (s ^ (e₀ - 1) * a) * algebraMap V B'_V (↑(u_V⁻¹) : V))
    (R_fin : Subalgebra V B'_V) (hR_fin : R_fin = Algebra.adjoin V (Set.range ιB ∪ {β}))
    (hF_Rfin_top : ∀ z : L, ∃ (a b : R_fin), b ≠ 0 ∧ z * b.1.1 = a.1.1)
    (R_loc W : Type*)
    [CommRing R_loc] [IsDomain R_loc] [IsLocalRing R_loc] [IsNoetherianRing R_loc]
    [Algebra V R_loc] [Algebra R_fin R_loc] [IsScalarTower V R_fin R_loc]
    [IsLocalization.AtPrime R_loc (Q.comap R_fin.val.toRingHom)]
    [CommRing W] [IsDomain W] [IsLocalRing W]
    [Algebra V W] [Algebra B'_V W] [IsScalarTower V B'_V W]
    [IsLocalization.AtPrime W Q] :
    maximalIdeal W = Ideal.span ({algebraMap V W π_V} : Set W) ∧
      letI : Algebra (V ⧸ maximalIdeal V) (B'_V ⧸ Q) := dvrQuotientAlg hπ_V Q hπ_V_Q
      Algebra.IsSeparable (V ⧸ maximalIdeal V) (B'_V ⧸ Q) := by
  let Q_fin : Ideal R_fin := Q.comap R_fin.val.toRingHom
  have : Q_fin.IsPrime := Ideal.IsPrime.comap R_fin.val.toRingHom
  obtain ⟨hmax_Rloc, hsep_E⟩ :=
    dvr_quotient_separable_of_ram_relation hπ₀ hπ_V he_V hram_V ιB hιB_V₀ Q hπ_V_Q
      hQ₀_max hπ₀_Q₀ hsep_Q₀ ha_not_Q₀ hs_not_Q₀ hmaxW₀ he₀_pos hm_pos he₀_ne0 β hβ_mul_p hβ_pow_B
      R_fin hR_fin R_loc
  let π_loc : R_loc := algebraMap V R_loc π_V
  have hπ_loc_ne0 : π_loc ≠ 0 := by
    intro h0
    have hfin0 : algebraMap V R_fin π_V = 0 :=
      IsLocalization.injective R_loc Q_fin.primeCompl_le_nonZeroDivisors
        (by rw [map_zero, ← IsScalarTower.algebraMap_apply V R_fin R_loc]; exact h0)
    exact hπB'_ne0 (congr_arg Subtype.val hfin0)
  have hnot_field : ¬ IsField R_loc := by
    intro hf
    have hm_bot : maximalIdeal R_loc = ⊥ := isField_iff_maximalIdeal_eq.mp hf
    have : π_loc ∈ (⊥ : Ideal R_loc) := by
      rw [← hm_bot, hmax_Rloc]; exact Ideal.subset_span (Set.mem_singleton _)
    exact hπ_loc_ne0 this
  have hpr_loc : (maximalIdeal R_loc).IsPrincipal := ⟨⟨π_loc, hmax_Rloc⟩⟩
  have hRloc_val : ValuationRing R_loc :=
    ((IsDiscreteValuationRing.TFAE R_loc hnot_field).out 5 2).mp hpr_loc
  obtain ⟨eRW⟩ := dvr_valuationRing_loc_equiv_dvr π_V B'_V Q hπ_V_Q R_fin hF_Rfin_top R_loc W hmax_Rloc
  have hmaxW : maximalIdeal W = Ideal.span ({algebraMap V W π_V} : Set W) := by
    have h1 : maximalIdeal W = Ideal.map eRW.toRingHom (maximalIdeal R_loc) :=
      (IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv eRW.toRingEquiv)).symm
    rw [h1, hmax_Rloc, Ideal.map_span, Set.image_singleton]
    have : eRW.toRingHom π_loc = algebraMap V W π_V := eRW.commutes π_V
    rw [this]
  exact ⟨hmaxW, dvr_transfer_separable_from_loc hπ_V Q hπ_V_Q eRW hmax_Rloc hsep_E⟩

/-- **Unified 1D Tame Abhyankar Theorem for DVRs**:
Let `V₀ ⊆ V` be DVRs (uniformizers `π₀, π_V`, `π₀ = u_V * π_V^{e_V}` with `1 ≤ e_V`, `u_V ∈ Vˣ`),
`K_B / Frac(V₀)` finite separable, `L / Frac(V)` finite separable generated over `Frac(V)` by `K_B`,
`B₀ = integralClosure V₀ K_B`, `B'_V = integralClosure V L`.
If for every maximal ideal `Q₀` of `B₀` over `π₀`:
  1. `e₀ := count Q₀ (factors (π₀ B₀))` divides `e_V`,
  2. `(e₀ : V ⧸ m_V) ≠ 0`, and
  3. `(B₀ ⧸ Q₀) / (V₀ ⧸ m_{V₀})` is separable,
then for EVERY maximal ideal `Q` of `B'_V` over `π_V`:
  - `count Q (factors (π_V B'_V)) = 1`, AND
  - `(B'_V ⧸ Q) / (V ⧸ m_V)` is separable! -/
theorem dvr_unramified_of_tame_div_ramIdx
    {V₀ V K_B L : Type*}
    [CommRing V₀] [IsDomain V₀] [IsDiscreteValuationRing V₀]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Algebra V₀ V] [Module.IsTorsionFree V₀ V]
    {π₀ : V₀} (hπ₀ : Irreducible π₀)
    {π_V : V} (hπ_V : Irreducible π_V)
    {e_V : ℕ} (he_V : 1 ≤ e_V) {u_V : Vˣ}
    (hram_V : algebraMap V₀ V π₀ = (u_V : V) * π_V ^ e_V)
    [Field K_B] [Algebra V₀ K_B] [Algebra (FractionRing V₀) K_B]
    [IsScalarTower V₀ (FractionRing V₀) K_B]
    [FiniteDimensional (FractionRing V₀) K_B] [Algebra.IsSeparable (FractionRing V₀) K_B]
    [Field L] [Algebra V L] [Algebra (FractionRing V) L]
    [IsScalarTower V (FractionRing V) L]
    [FiniteDimensional (FractionRing V) L] [Algebra.IsSeparable (FractionRing V) L]
    [Algebra V₀ L] [IsScalarTower V₀ V L]
    [Algebra K_B L] [IsScalarTower V₀ K_B L]
    (hgen_L : Algebra.adjoin (FractionRing V) (Set.range (algebraMap K_B L)) = ⊤)
    (htame : ∀ (Q₀ : Ideal (integralClosure V₀ K_B)) [Q₀.IsMaximal]
      (hπ₀Q₀ : algebraMap V₀ (integralClosure V₀ K_B) π₀ ∈ Q₀),
      let e₀ := Multiset.count Q₀ (UniqueFactorizationMonoid.factors
        (Ideal.span ({algebraMap V₀ (integralClosure V₀ K_B) π₀} : Set (integralClosure V₀ K_B))))
      e₀ ∣ e_V ∧
      ((e₀ : ℕ) : V ⧸ maximalIdeal V) ≠ 0 ∧
      letI : Algebra (V₀ ⧸ maximalIdeal V₀) (integralClosure V₀ K_B ⧸ Q₀) :=
        dvrQuotientAlg hπ₀ Q₀ hπ₀Q₀
      Algebra.IsSeparable (V₀ ⧸ maximalIdeal V₀) (integralClosure V₀ K_B ⧸ Q₀)) :
    ∀ (Q : Ideal (integralClosure V L)) [Q.IsMaximal]
      (hπVQ : algebraMap V (integralClosure V L) π_V ∈ Q),
      Multiset.count Q (UniqueFactorizationMonoid.factors
        (Ideal.span ({algebraMap V (integralClosure V L) π_V} : Set (integralClosure V L)))) = 1 ∧
      letI : Algebra (V ⧸ maximalIdeal V) (integralClosure V L ⧸ Q) :=
        dvrQuotientAlg hπ_V Q hπVQ
      Algebra.IsSeparable (V ⧸ maximalIdeal V) (integralClosure V L ⧸ Q) := by
  classical
  let B₀ := integralClosure V₀ K_B
  let B'_V := integralClosure V L
  have : IsDedekindDomain B₀ := integralClosure.isDedekindDomain_fractionRing V₀ K_B
  have : IsDedekindDomain B'_V := integralClosure.isDedekindDomain_fractionRing V L
  have : Module.Finite V₀ B₀ := IsIntegralClosure.finite V₀ (FractionRing V₀) K_B B₀
  have : Module.Finite V B'_V := IsIntegralClosure.finite V (FractionRing V) L B'_V
  have : IsFractionRing B₀ K_B :=
    IsIntegralClosure.isFractionRing_of_finite_extension V₀ (FractionRing V₀) K_B B₀
  have : IsFractionRing B'_V L :=
    IsIntegralClosure.isFractionRing_of_finite_extension V (FractionRing V) L B'_V
  have : Module.IsTorsionFree V₀ K_B := Module.IsTorsionFree.trans_faithfulSMul V₀ (FractionRing V₀) K_B
  have : Module.IsTorsionFree V₀ B₀ := IsIntegralClosure.isTorsionFree V₀ K_B
  have : Module.IsTorsionFree V L := Module.IsTorsionFree.trans_faithfulSMul V (FractionRing V) L
  have : Module.IsTorsionFree V B'_V := IsIntegralClosure.isTorsionFree V L
  let ιB : B₀ →+* B'_V :=
    { toFun := fun x =>
        ⟨algebraMap K_B L x.1, by
          have hintL : IsIntegral V₀ (algebraMap K_B L x.1) := x.2.map (IsScalarTower.toAlgHom V₀ K_B L)
          obtain ⟨P, hP_mon, hP_eval⟩ := hintL
          refine ⟨P.map (algebraMap V₀ V), hP_mon.map _, ?_⟩
          rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq V₀ V L]
          exact hP_eval⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hιB_inj : Function.Injective ιB := fun x y h =>
    Subtype.ext ((algebraMap K_B L).injective (congr_arg Subtype.val h))
  have hιB_V₀ : ∀ a : V₀, ιB (algebraMap V₀ B₀ a) = algebraMap V B'_V (algebraMap V₀ V a) := fun a => by
    apply Subtype.ext
    change algebraMap K_B L (algebraMap V₀ K_B a) = algebraMap V L (algebraMap V₀ V a)
    rw [← IsScalarTower.algebraMap_apply V₀ K_B L, ← IsScalarTower.algebraMap_apply V₀ V L]
  intro Q hQ_max hπ_V_Q
  let Q₀ : Ideal B₀ := Q.comap ιB
  have hπ₀_Q₀ : algebraMap V₀ B₀ π₀ ∈ Q₀ := by
    change ιB (algebraMap V₀ B₀ π₀) ∈ Q
    rw [hιB_V₀, hram_V, map_mul, map_pow]
    have hpow_Q : algebraMap V B'_V π_V ^ e_V ∈ Q := by
      have : e_V = (e_V - 1) + 1 := by omega
      rw [this, pow_succ]
      exact Ideal.mul_mem_left Q _ hπ_V_Q
    exact Ideal.mul_mem_left Q _ hpow_Q
  have hπ₀_B₀_ne0 : algebraMap V₀ B₀ π₀ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective V₀ B₀)).mpr hπ₀.ne_zero
  have hQ₀_ne0 : Q₀ ≠ ⊥ := fun h0 => hπ₀_B₀_ne0 (Ideal.mem_bot.mp (h0 ▸ hπ₀_Q₀))
  have : Q₀.IsPrime := Ideal.IsPrime.comap ιB
  have hQ₀_max : Q₀.IsMaximal := (‹Q₀.IsPrime›).isMaximal hQ₀_ne0
  let e₀ := Multiset.count Q₀ (UniqueFactorizationMonoid.factors
    (Ideal.span ({algebraMap V₀ B₀ π₀} : Set B₀)))
  obtain ⟨he₀_dvd, he₀_ne0, hsep_Q₀⟩ := htame Q₀ hπ₀_Q₀
  -- Step 1: Extract uniformizer `p ∈ Q₀` and `s * π₀ = a * p ^ e₀`!
  obtain ⟨p, a, s, _, hp_ne0, ha_not_Q₀, hs_not_Q₀, he₀_pos, hmaxW₀, hrel_B₀⟩ :=
    dvr_extract_ram_relation hπ₀ Q₀ hπ₀_Q₀
  -- Step 2: Construct `β = s * π_V^m / p ∈ B'_V`!
  obtain ⟨m_exp, hm_exp⟩ := he₀_dvd
  have hm_pos : 1 ≤ m_exp := by
    by_contra h0
    have : m_exp = 0 := by omega
    rw [this, mul_zero] at hm_exp
    omega
  have hpL_ne0 : algebraMap K_B L p.1 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K_B L).injective).mpr fun h0 => hp_ne0 (Subtype.ext h0)
  let βL : L := algebraMap K_B L s.1 * algebraMap V L π_V ^ m_exp * (algebraMap K_B L p.1)⁻¹
  have hβ_pow : βL ^ e₀ = algebraMap K_B L (s ^ (e₀ - 1) * a).1 * algebraMap V L (↑(u_V⁻¹) : V) := by
    have hrel_L : algebraMap K_B L s.1 * algebraMap V L (u_V : V) * algebraMap V L π_V ^ e_V =
        algebraMap K_B L a.1 * algebraMap K_B L p.1 ^ e₀ := by
      have h1 := congr_arg (fun z : B₀ => algebraMap K_B L z.1) hrel_B₀
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow] at h1
      have hπ₀_L : algebraMap K_B L (algebraMap V₀ B₀ π₀).1 =
          algebraMap V L (u_V : V) * algebraMap V L π_V ^ e_V := by
        change algebraMap K_B L (algebraMap V₀ K_B π₀) = _
        rw [← IsScalarTower.algebraMap_apply V₀ K_B L, IsScalarTower.algebraMap_apply V₀ V L,
          hram_V, map_mul, map_pow]
      rw [hπ₀_L] at h1
      linear_combination h1
    have hpe_ne0 : algebraMap K_B L p.1 ^ e₀ ≠ 0 := pow_ne_zero e₀ hpL_ne0
    have hu_ne0 : algebraMap V L (u_V : V) ≠ 0 := (u_V.isUnit.map (algebraMap V L)).ne_zero
    apply mul_right_cancel₀ hpe_ne0
    apply mul_right_cancel₀ hu_ne0
    have hu_inv : algebraMap V L (↑(u_V⁻¹) : V) * algebraMap V L (u_V : V) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hsub_e : e₀ = (e₀ - 1) + 1 := by omega
    calc βL ^ e₀ * algebraMap K_B L p.1 ^ e₀ * algebraMap V L (u_V : V)
        = (algebraMap K_B L s.1 ^ e₀ * algebraMap V L π_V ^ (m_exp * e₀)) *
            ((algebraMap K_B L p.1)⁻¹ ^ e₀ * algebraMap K_B L p.1 ^ e₀) *
            algebraMap V L (u_V : V) := by
          simp only [βL, mul_pow, ← pow_mul]; ring
      _ = algebraMap K_B L s.1 ^ e₀ * algebraMap V L π_V ^ e_V * algebraMap V L (u_V : V) := by
          rw [← mul_pow, inv_mul_cancel₀ hpL_ne0, one_pow, mul_one, mul_comm m_exp e₀, ← hm_exp]
      _ = algebraMap K_B L s.1 ^ (e₀ - 1) *
            (algebraMap K_B L s.1 * algebraMap V L (u_V : V) * algebraMap V L π_V ^ e_V) := by
          conv_lhs => rw [hsub_e, pow_succ]
          ring
      _ = algebraMap K_B L s.1 ^ (e₀ - 1) * (algebraMap K_B L a.1 * algebraMap K_B L p.1 ^ e₀) := by
          rw [hrel_L]
      _ = algebraMap K_B L (s ^ (e₀ - 1) * a).1 * algebraMap V L (↑(u_V⁻¹) : V) *
            algebraMap K_B L p.1 ^ e₀ * algebraMap V L (u_V : V) := by
          simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
          calc algebraMap K_B L s.1 ^ (e₀ - 1) * (algebraMap K_B L a.1 * algebraMap K_B L p.1 ^ e₀)
              = algebraMap K_B L s.1 ^ (e₀ - 1) * algebraMap K_B L a.1 *
                  algebraMap K_B L p.1 ^ e₀ * 1 := by ring
            _ = algebraMap K_B L s.1 ^ (e₀ - 1) * algebraMap K_B L a.1 *
                  algebraMap K_B L p.1 ^ e₀ * (algebraMap V L (↑(u_V⁻¹) : V) * algebraMap V L (u_V : V)) := by
                rw [hu_inv]
            _ = _ := by ring
  have hβ_int : IsIntegral V βL := by
    let cB : B'_V := ιB (s ^ (e₀ - 1) * a) * algebraMap V B'_V (↑(u_V⁻¹) : V)
    have hc_eq : βL ^ e₀ = cB.1 := by rw [hβ_pow]; rfl
    have hβ_int_B' : IsIntegral B'_V βL :=
      ⟨Polynomial.X ^ e₀ - Polynomial.C cB,
        Polynomial.monic_X_pow_sub_C cB (Nat.ne_of_gt he₀_pos), by
        simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
          ← hc_eq]⟩
    have : Algebra.IsIntegral V B'_V := IsIntegralClosure.isIntegral_algebra V L
    exact isIntegral_trans βL hβ_int_B'
  let β : B'_V := ⟨βL, hβ_int⟩
  have hβ_mul_p : β * ιB p = ιB s * algebraMap V B'_V π_V ^ m_exp := by
    apply Subtype.ext
    change βL * algebraMap K_B L p.1 = algebraMap K_B L s.1 * algebraMap V L π_V ^ m_exp
    simp [βL, mul_assoc, inv_mul_cancel₀ hpL_ne0]
  have hβ_pow_B : β ^ e₀ = ιB (s ^ (e₀ - 1) * a) * algebraMap V B'_V (↑(u_V⁻¹) : V) :=
    Subtype.ext hβ_pow
  -- Step 3: `R_fin = V[ιB(B₀), β]` is finite over `V`, hence Noetherian, and `R_loc ⧸ π_V` is separable!
  let R_fin : Subalgebra V B'_V := Algebra.adjoin V (Set.range ιB ∪ {β})
  have : Module.Finite V R_fin :=
    dvr_adjoin_beta_finite ιB hιB_V₀ β he₀_pos (s ^ (e₀ - 1) * a) (↑(u_V⁻¹) : V) hβ_pow_B
  have : IsNoetherianRing R_fin :=
    isNoetherianRing_iff.mpr (isNoetherian_of_tower V (isNoetherian_of_isNoetherianRing_of_finite V R_fin))
  let Q_fin : Ideal R_fin := Q.comap R_fin.val.toRingHom
  have : Q_fin.IsPrime := Ideal.IsPrime.comap R_fin.val.toRingHom
  let R_loc := Localization.AtPrime Q_fin
  let : CommRing R_loc := inferInstance
  let W := Localization.AtPrime Q
  have : IsNoetherianRing R_loc := IsLocalization.isNoetherianRing Q_fin.primeCompl R_loc inferInstance
  have hπB'_ne0 : algebraMap V B'_V π_V ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective V B'_V)).mpr hπ_V.ne_zero
  let ι_B₀_Rfin : B₀ →+* R_fin :=
    { toFun := fun x => ⟨ιB x, Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)⟩
      map_one' := Subtype.ext (map_one ιB)
      map_mul' := fun x y => Subtype.ext (map_mul ιB x y)
      map_zero' := Subtype.ext (map_zero ιB)
      map_add' := fun x y => Subtype.ext (map_add ιB x y) }
  let F_Rfin : Subfield L :=
    { carrier := { z : L | ∃ (a b : R_fin), b ≠ 0 ∧ z * b.1.1 = a.1.1 }
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change (x * y) * (b₁.1.1 * b₂.1.1) = a₁.1.1 * a₂.1.1
        calc x * y * (b₁.1.1 * b₂.1.1) = (x * b₁.1.1) * (y * b₂.1.1) := by ring
          _ = a₁.1.1 * a₂.1.1 := by rw [h₁, h₂]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change (x + y) * (b₁.1.1 * b₂.1.1) = a₁.1.1 * b₂.1.1 + a₂.1.1 * b₁.1.1
        calc (x + y) * (b₁.1.1 * b₂.1.1) = (x * b₁.1.1) * b₂.1.1 + (y * b₂.1.1) * b₁.1.1 := by ring
          _ = a₁.1.1 * b₂.1.1 + a₂.1.1 * b₁.1.1 := by rw [h₁, h₂]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro x ⟨a, b, hb, h⟩
        refine ⟨-a, b, hb, ?_⟩
        change (-x) * b.1.1 = -(a.1.1); rw [neg_mul, h]
      inv_mem' := by
        rintro x ⟨a, b, hb, h⟩
        by_cases ha0 : a = 0
        · have hx0 : x = 0 := by
            have hbL : (b.1.1 : L) ≠ 0 := fun h0 => hb (Subtype.ext (Subtype.ext h0))
            have haL : (a.1.1 : L) = 0 := by rw [ha0]; rfl
            rw [haL] at h
            exact (mul_eq_zero.mp h).resolve_right hbL
          rw [hx0, inv_zero]; exact ⟨0, 1, one_ne_zero, by simp⟩
        · refine ⟨b, a, ha0, ?_⟩
          have hx0 : x ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at h
            exact ha0 (Subtype.ext (Subtype.ext h.symm))
          calc x⁻¹ * a.1.1 = x⁻¹ * (x * b.1.1) := by rw [h]
            _ = b.1.1 := inv_mul_cancel_left₀ hx0 _ }
  have hF_Rfin_top : ∀ z : L, z ∈ F_Rfin := by
    have hK'_le : ∀ c : FractionRing V, algebraMap (FractionRing V) L c ∈ F_Rfin := by
      intro c
      obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors V) c
      refine ⟨algebraMap V R_fin u, algebraMap V R_fin v.1, ?_, ?_⟩
      · intro h0
        have hB0 : algebraMap V B'_V v.1 = 0 := congr_arg Subtype.val h0
        exact nonZeroDivisors.ne_zero v.2 (FaithfulSMul.algebraMap_injective V B'_V (hB0.trans (map_zero _).symm))
      · have h1 := congr_arg (algebraMap (FractionRing V) L) huv
        rw [map_mul, ← IsScalarTower.algebraMap_apply V (FractionRing V) L,
          ← IsScalarTower.algebraMap_apply V (FractionRing V) L] at h1
        exact h1
    have hKB_le : ∀ x : K_B, algebraMap K_B L x ∈ F_Rfin := by
      intro x
      obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors B₀) x
      refine ⟨ι_B₀_Rfin u, ι_B₀_Rfin v.1, ?_, ?_⟩
      · intro h0
        exact nonZeroDivisors.ne_zero v.2 (hιB_inj ((congr_arg Subtype.val h0).trans (map_zero ιB).symm))
      · have h1 := congr_arg (algebraMap K_B L) huv
        rw [map_mul] at h1
        exact h1
    intro z
    have hz : z ∈ Algebra.adjoin (FractionRing V) (Set.range (algebraMap K_B L)) := hgen_L ▸ trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, rfl⟩; exact hKB_le x
    · intro c; exact hK'_le c
    · intro x y _ _ hx hy; exact F_Rfin.add_mem hx hy
    · intro x y _ _ hx hy; exact F_Rfin.mul_mem hx hy
  obtain ⟨hmaxW, hsepQ⟩ := dvr_finish_from_loc_pair hπ₀ hπ_V he_V hram_V B'_V hπB'_ne0 ιB hιB_V₀ Q hπ_V_Q
    hQ₀_max hπ₀_Q₀ hsep_Q₀ ha_not_Q₀ hs_not_Q₀ hmaxW₀ he₀_pos hm_pos he₀_ne0 β hβ_mul_p hβ_pow_B
    R_fin rfl hF_Rfin_top R_loc W
  exact ⟨(dedekind_maximalIdeal_loc_eq_span_iff_count_eq_one hπB'_ne0 Q hπ_V_Q).mp hmaxW, hsepQ⟩

/-- **Corollary (DVR Discriminant Non-Vanishing)**:
Under the exact hypotheses of `dvr_unramified_of_tame_div_ramIdx`, for ANY finite `V`-basis `b`
of `integralClosure V L`, `Algebra.discr V b ∉ maximalIdeal V`. -/
theorem dvr_discr_not_mem_of_tame_div_ramIdx
    {V₀ V K_B L : Type*}
    [CommRing V₀] [IsDomain V₀] [IsDiscreteValuationRing V₀]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Algebra V₀ V] [Module.IsTorsionFree V₀ V]
    {π₀ : V₀} (hπ₀ : Irreducible π₀)
    {π_V : V} (hπ_V : Irreducible π_V)
    {e_V : ℕ} (he_V : 1 ≤ e_V) {u_V : Vˣ}
    (hram_V : algebraMap V₀ V π₀ = (u_V : V) * π_V ^ e_V)
    [Field K_B] [Algebra V₀ K_B] [Algebra (FractionRing V₀) K_B]
    [IsScalarTower V₀ (FractionRing V₀) K_B]
    [FiniteDimensional (FractionRing V₀) K_B] [Algebra.IsSeparable (FractionRing V₀) K_B]
    [Field L] [Algebra V L] [Algebra (FractionRing V) L]
    [IsScalarTower V (FractionRing V) L]
    [FiniteDimensional (FractionRing V) L] [Algebra.IsSeparable (FractionRing V) L]
    [Algebra V₀ L] [IsScalarTower V₀ V L]
    [Algebra K_B L] [IsScalarTower V₀ K_B L]
    (hgen_L : Algebra.adjoin (FractionRing V) (Set.range (algebraMap K_B L)) = ⊤)
    (htame : ∀ (Q₀ : Ideal (integralClosure V₀ K_B)) [Q₀.IsMaximal]
      (hπ₀Q₀ : algebraMap V₀ (integralClosure V₀ K_B) π₀ ∈ Q₀),
      let e₀ := Multiset.count Q₀ (UniqueFactorizationMonoid.factors
        (Ideal.span ({algebraMap V₀ (integralClosure V₀ K_B) π₀} : Set (integralClosure V₀ K_B))))
      e₀ ∣ e_V ∧
      ((e₀ : ℕ) : V ⧸ maximalIdeal V) ≠ 0 ∧
      letI : Algebra (V₀ ⧸ maximalIdeal V₀) (integralClosure V₀ K_B ⧸ Q₀) :=
        dvrQuotientAlg hπ₀ Q₀ hπ₀Q₀
      Algebra.IsSeparable (V₀ ⧸ maximalIdeal V₀) (integralClosure V₀ K_B ⧸ Q₀))
    {r : ℕ} (b : Module.Basis (Fin r) V (integralClosure V L)) :
    Algebra.discr V b ∉ maximalIdeal V := by
  have : IsDedekindDomain (integralClosure V L) := integralClosure.isDedekindDomain_fractionRing V L
  have : Module.IsTorsionFree V L := Module.IsTorsionFree.trans_faithfulSMul V (FractionRing V) L
  have : Module.IsTorsionFree V (integralClosure V L) := IsIntegralClosure.isTorsionFree V L
  exact discr_not_mem_of_dvr_unramified_every_prime b hπ_V
    (dvr_unramified_of_tame_div_ramIdx hπ₀ hπ_V he_V hram_V hgen_L htame)

end DVRUnramified

/-! ### Section 4: Formal Tame Abhyankar Theorem (`tame_abhyankar_cyclic_quotient`) -/

section TameAbhyankarMain

open IsLocalRing LocalSurface2D7000

/-- `powN2 C e he` sends the monomial `x^a y^b` to `x^(e*a) y^(e*b)`. -/
lemma powN2_mono2 (C : Type*) [Field C] (e : ℕ) (he : 0 < e) (a b : ℕ) :
    powN2 C e he (mono2 C a b) = mono2 C (e * a) (e * b) := by
  ext j i
  rw [coeff_powN2, coeff_mono2_eq]
  by_cases hj : e ∣ j
  · by_cases hi : e ∣ i
    · simp only [hj, hi, ↓reduceIte, coeff_mono2_eq]
      obtain ⟨j', rfl⟩ := hj
      obtain ⟨i', rfl⟩ := hi
      rw [Nat.mul_div_cancel_left _ he, Nat.mul_div_cancel_left _ he]
      by_cases hia : i' = a
      · by_cases hjb : j' = b
        · subst hia; subst hjb; simp
        · have h2 : e * j' ≠ e * b := fun h => hjb (Nat.eq_of_mul_eq_mul_left he h)
          simp [hjb, h2]
      · have h1 : e * i' ≠ e * a := fun h => hia (Nat.eq_of_mul_eq_mul_left he h)
        simp [hia, h1]
    · simp only [hj, hi, ↓reduceIte]
      have hne : ¬ (i = e * a ∧ j = e * b) := fun h => hi ⟨a, h.1⟩
      simp [coeff_mono2_eq, hne]
  · simp only [hj, ↓reduceIte]
    have hne : ¬ (i = e * a ∧ j = e * b) := fun h => hj ⟨b, h.2⟩
    simp [coeff_mono2_eq, hne]

/-- Powers of monomials `(x^a y^b)^k = x^(k*a) y^(k*b)`. -/
lemma mono2_pow (C : Type*) [Field C] (a b k : ℕ) :
    (mono2 C a b) ^ k = mono2 C (k * a) (k * b) := by
  simp only [mono2, mul_pow, ← pow_mul, mul_comm a k, mul_comm b k]

/-- For a nonzero element `x` of a domain `S` integral over a domain `R`, the minimal polynomial
`minpoly R x` has nonzero constant term. -/
lemma minpoly_coeff_zero_ne_zero {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] {x : S} (hx0 : x ≠ 0) (hx_int : IsIntegral R x) :
    (minpoly R x).coeff 0 ≠ 0 := by
  let g := minpoly R x
  have hg_mon : g.Monic := minpoly.monic hx_int
  have hg_eval : Polynomial.aeval x g = 0 := minpoly.aeval R x
  intro hc0
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
  have hq_mon : q.Monic := by
    have h1 : (Polynomial.X * q).Monic := hq ▸ hg_mon
    rwa [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at h1
  have hq_eval : Polynomial.aeval x q = 0 := by
    have h1 : x * Polynomial.aeval x q = 0 := by
      have := congr_arg (Polynomial.aeval x) hq
      rw [hg_eval, map_mul, Polynomial.aeval_X] at this; exact this.symm
    exact (mul_eq_zero.mp h1).resolve_left hx0
  have hdeg_le : g.degree ≤ q.degree := minpoly.min R x hq_mon hq_eval
  have hg_deg : g.degree = (g.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hg_mon.ne_zero
  have hq_deg : q.degree = (q.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hq_mon.ne_zero
  rw [hg_deg, hq_deg] at hdeg_le
  have hnat_le : g.natDegree ≤ q.natDegree := WithBot.coe_le_coe.mp hdeg_le
  have hdeg_eq : g.natDegree = q.natDegree + 1 := by
    have hq' : g = Polynomial.X * q := hq
    rw [hq', Polynomial.natDegree_X_mul hq_mon.ne_zero]
  omega

/-- The subring `C⟦x^e⟧⟦y^e⟧ ⊆ C⟦x⟧⟦y⟧` equal to the range of `powN2 C e he`. Using a `Subring`
gives a distinct type from `C⟦x⟧⟦y⟧`, avoiding any `Algebra.id` vs `(powN2 ...).toAlgebra` diamond. -/
noncomputable def powN2Subring (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    Subring (PowerSeries (PowerSeries C)) :=
  (powN2 C e he).range

/-- The ring isomorphism `C⟦u⟧⟦v⟧ ≃+* C⟦x^e⟧⟦y^e⟧`. -/
noncomputable def powN2RingEquiv (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    PowerSeries (PowerSeries C) ≃+* powN2Subring C e he :=
  RingEquiv.ofBijective (powN2 C e he).rangeRestrict
    ⟨fun _ _ h => powN2_injective C e he (congr_arg Subtype.val h),
      fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

/-- `C⟦x⟧⟦y⟧` is a finite (hence integral) module over `C⟦x^e⟧⟦y^e⟧`, via `eq_sum_slice2`. -/
lemma powN2Subring_module_finite (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    Module.Finite (powN2Subring C e he) (PowerSeries (PowerSeries C)) := by
  classical
  let gens : Finset (PowerSeries (PowerSeries C)) :=
    (Finset.range e ×ˢ Finset.range e).image fun pq => mono2 C pq.1 pq.2
  refine Module.Finite.of_fg_top ⟨gens, ?_⟩
  rw [eq_top_iff]
  intro f _
  rw [eq_sum_slice2 C e he f]
  refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun j hj => ?_
  let c : powN2Subring C e he := ⟨powN2 C e he (slice2 C e f i j), ⟨slice2 C e f i j, rfl⟩⟩
  have hsmul : mono2 C i j * powN2 C e he (slice2 C e f i j) = c • mono2 C i j := by
    change _ = powN2 C e he (slice2 C e f i j) * mono2 C i j
    ring
  rw [hsmul]
  exact Submodule.smul_mem _ c (Submodule.subset_span
    (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩)))

lemma powN2Subring_isIntegral (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    Algebra.IsIntegral (powN2Subring C e he) (PowerSeries (PowerSeries C)) := by
  have : Module.Finite (powN2Subring C e he) (PowerSeries (PowerSeries C)) :=
    powN2Subring_module_finite C e he
  exact Algebra.IsIntegral.of_finite (powN2Subring C e he) (PowerSeries (PowerSeries C))

/-- The canonical algebra map from `powN2Subring C e he` into `powN2Subfield C e he`. -/
noncomputable def powN2SubringToSubfield (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    powN2Subring C e he →+* powN2Subfield C e he where
  toFun := fun x =>
    ⟨algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) x.1, by
      obtain ⟨y, hy⟩ := x.2
      refine ⟨algebraMap (PowerSeries (PowerSeries C)) _ y, ?_⟩
      change powN2FracMap C e he (algebraMap _ _ y) = algebraMap _ _ x.1
      rw [← hy]
      exact IsLocalization.map_eq _ y⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' := fun x y => Subtype.ext (map_add _ _ _)

/-- `powN2Subfield C e he` is a fraction ring of `powN2Subring C e he`. -/
lemma powN2Subring_isFractionRing (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    letI : Algebra (powN2Subring C e he) (powN2Subfield C e he) :=
      (powN2SubringToSubfield C e he).toAlgebra
    IsFractionRing (powN2Subring C e he) (powN2Subfield C e he) := by
  let : Algebra (powN2Subring C e he) (powN2Subfield C e he) :=
    (powN2SubringToSubfield C e he).toAlgebra
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro s
    refine isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 ?_
    have h1 : algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) s.1.1 = 0 :=
      congr_arg Subtype.val h0
    exact Subtype.ext (IsFractionRing.injective (PowerSeries (PowerSeries C)) _ (h1.trans (map_zero _).symm))
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := hz
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries (PowerSeries C))) w
    have hs_mem : (⟨powN2 C e he s.1, ⟨s.1, rfl⟩⟩ : powN2Subring C e he) ∈
        nonZeroDivisors (powN2Subring C e he) :=
      mem_nonZeroDivisors_of_ne_zero fun h0 =>
        nonZeroDivisors.ne_zero s.2 (powN2_injective C e he
          ((congr_arg Subtype.val h0).trans (map_zero _).symm))
    refine ⟨(⟨powN2 C e he a, ⟨a, rfl⟩⟩, ⟨⟨powN2 C e he s.1, ⟨s.1, rfl⟩⟩, hs_mem⟩), ?_⟩
    apply Subtype.ext
    change z * algebraMap _ _ (powN2 C e he s.1) = algebraMap _ _ (powN2 C e he a)
    have h1 := congr_arg (powN2FracMap C e he) has
    rw [map_mul] at h1
    change powN2FracMap C e he w * powN2FracMap C e he (algebraMap _ _ s.1) =
      powN2FracMap C e he (algebraMap _ _ a) at h1
    have hmap : ∀ u : PowerSeries (PowerSeries C),
        powN2FracMap C e he (algebraMap _ _ u) = algebraMap _ _ (powN2 C e he u) :=
      fun u => IsLocalization.map_eq _ u
    rw [hw, hmap, hmap] at h1
    exact h1
  · intro x y hxy
    have h1 : algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) x.1 =
        algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) y.1 :=
      congr_arg Subtype.val hxy
    exact ⟨1, by simp [Subtype.ext (IsFractionRing.injective (PowerSeries (PowerSeries C)) _ h1)]⟩

/-- Localization of any 2D smooth local ring at a height-1 prime is a DVR, and any principal
generator of the prime becomes a uniformizer. -/
lemma localization_at_height_one_prime_isDVR
    {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    (P : Ideal R) [P.IsPrime] (hht : P.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime P) ∧
      ∃ π : R, P = Ideal.span ({π} : Set R) ∧ Irreducible (algebraMap R (Localization.AtPrime P) π) := by
  obtain ⟨hP_ne0, hP_ne_max⟩ := (IsSmoothLocal2D.height_eq_one_iff P).mp hht
  obtain ⟨⟨π, hπP⟩⟩ := IsSmoothLocal2D.height_one_prime_principal P hP_ne0 hP_ne_max
  have hπP' : P = Ideal.span ({π} : Set R) := hπP
  have hπ0 : π ≠ 0 := fun h0 => hP_ne0 (by rw [hπP', h0, Ideal.span_singleton_zero])
  let V := Localization.AtPrime P
  have hmaxV : maximalIdeal V = Ideal.span ({algebraMap R V π} : Set V) := by
    have h1 := congr_arg (Ideal.map (algebraMap R V)) hπP'
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal P V, Ideal.map_span, Set.image_singleton] at h1
    exact h1
  have hπV0 : algebraMap R V π ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective V P.primeCompl_le_nonZeroDivisors)).mpr hπ0
  have hnot_field : ¬ IsField V := by
    intro hf
    have hbot : maximalIdeal V = ⊥ := isField_iff_maximalIdeal_eq.mp hf
    have : algebraMap R V π ∈ (⊥ : Ideal V) := by
      rw [← hbot, hmaxV]; exact Ideal.subset_span (Set.mem_singleton _)
    exact hπV0 this
  have hprV : (maximalIdeal V).IsPrincipal := ⟨⟨algebraMap R V π, hmaxV⟩⟩
  have hdvr : IsDiscreteValuationRing V := ((IsDiscreteValuationRing.TFAE V hnot_field).out 5 1).mp hprV
  have hirr : Irreducible (algebraMap R V π) := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmaxV
  exact ⟨hdvr, π, hπP, hirr⟩

/-- **DVR Ramification & Residue Degree Bound**:
For a DVR `V₀` (uniformizer `π₀`), a Dedekind domain `B₀` that is free of rank `d` over `V₀`,
and any maximal ideal `Q₀` of `B₀` over `π₀`:
1. `1 ≤ e₀` and `e₀ ≤ d`, where `e₀ = count Q₀ (factors (π₀ B₀))`;
2. `Module.finrank (V₀ ⧸ m_{V₀}) (B₀ ⧸ Q₀) ≤ d`. -/
lemma dvr_ramIdx_and_resField_le_finrank
    {V₀ B₀ : Type*} [CommRing V₀] [IsDomain V₀] [IsDiscreteValuationRing V₀]
    [CommRing B₀] [IsDedekindDomain B₀] [Algebra V₀ B₀] [Module.IsTorsionFree V₀ B₀]
    {π₀ : V₀} (hπ₀ : Irreducible π₀)
    {d : ℕ} (b : Module.Basis (Fin d) V₀ B₀)
    (Q₀ : Ideal B₀) [Q₀.IsMaximal] (hπ₀Q₀ : algebraMap V₀ B₀ π₀ ∈ Q₀) :
    let e₀ := Multiset.count Q₀ (UniqueFactorizationMonoid.factors
      (Ideal.span ({algebraMap V₀ B₀ π₀} : Set B₀)))
    1 ≤ e₀ ∧ e₀ ≤ d ∧
      letI : Algebra (V₀ ⧸ maximalIdeal V₀) (B₀ ⧸ Q₀) := dvrQuotientAlg hπ₀ Q₀ hπ₀Q₀
      Module.finrank (V₀ ⧸ maximalIdeal V₀) (B₀ ⧸ Q₀) ≤ d := by
  classical
  let m₀ := maximalIdeal V₀
  have hm₀_eq : m₀ = Ideal.span ({π₀} : Set V₀) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π₀).mp hπ₀
  let I : Ideal B₀ := Ideal.span ({algebraMap V₀ B₀ π₀} : Set B₀)
  have hI_eq_map : I = Ideal.map (algebraMap V₀ B₀) m₀ := by
    rw [hm₀_eq, Ideal.map_span, Set.image_singleton]
  have hπ₀B₀_ne0 : algebraMap V₀ B₀ π₀ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective V₀ B₀)).mpr hπ₀.ne_zero
  have hI_ne0 : I ≠ ⊥ := fun h0 => hπ₀B₀_ne0 (Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span (Set.mem_singleton _)))
  have hI_le_Q₀ : I ≤ Q₀ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ₀Q₀)
  -- Step 1: `B₀ ⧸ I` has a `(V₀ ⧸ m₀)`-basis of cardinality `d`, so `finrank (V₀ ⧸ m₀) (B₀ ⧸ I) = d`!
  let κ₀ := V₀ ⧸ m₀
  let : Field κ₀ := Ideal.Quotient.field m₀
  let : Algebra κ₀ (B₀ ⧸ I) := dvrQuotientAlg hπ₀ I (Ideal.subset_span (Set.mem_singleton _))
  have hker_aux : ∀ x : B₀, (∀ i : Fin d, b.repr x i ∈ m₀) ↔ x ∈ I := by
    intro x
    rw [hI_eq_map]
    constructor
    · intro hx
      rw [← b.sum_repr x]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right (b i) _ (Ideal.mem_map_of_mem _ (hx i))
    · intro hx
      have hx' : x ∈ m₀ • (⊤ : Submodule V₀ B₀) := by rwa [Ideal.smul_top_eq_map]
      refine Submodule.smul_induction_on (p := fun y => ∀ i, b.repr y i ∈ m₀) hx' ?_ ?_
      · intro r hr y _ i
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ hr
      · intro y₁ y₂ h₁ h₂ i
        rw [map_add, Finsupp.add_apply]; exact add_mem (h₁ i) (h₂ i)
  let φ : (B₀ ⧸ I) →ₗ[κ₀] (Fin d → κ₀) :=
    { toFun := fun q => Quotient.liftOn' q (fun x i => Ideal.Quotient.mk m₀ (b.repr x i)) (fun x₁ x₂ h => by
        have hsub : x₁ - x₂ ∈ I := (Submodule.quotientRel_def I).mp h
        funext i
        rw [← sub_eq_zero, ← map_sub, ← Finsupp.sub_apply, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact (hker_aux (x₁ - x₂)).mpr hsub i)
      map_add' := fun q₁ q₂ => Quotient.inductionOn' q₁ fun x₁ => Quotient.inductionOn' q₂ fun x₂ => by
        funext i
        change Ideal.Quotient.mk m₀ (b.repr (x₁ + x₂) i) =
          Ideal.Quotient.mk m₀ (b.repr x₁ i) + Ideal.Quotient.mk m₀ (b.repr x₂ i)
        rw [map_add, Finsupp.add_apply, map_add]
      map_smul' := fun c q => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hsc : (Ideal.Quotient.mk m₀ r : κ₀) • Ideal.Quotient.mk I x =
            Ideal.Quotient.mk I (r • x) := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          have hlift : algebraMap κ₀ (B₀ ⧸ I) (Ideal.Quotient.mk m₀ r) =
              Ideal.Quotient.mk I (algebraMap V₀ B₀ r) := Ideal.Quotient.lift_mk m₀ _ _
          rw [hlift]
        change Quotient.liftOn' ((Ideal.Quotient.mk m₀ r : κ₀) • Ideal.Quotient.mk I x) _ _ = _
        rw [hsc]
        funext i
        change Ideal.Quotient.mk m₀ (b.repr (r • x) i) =
          Ideal.Quotient.mk m₀ r * Ideal.Quotient.mk m₀ (b.repr x i)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Quotient.inductionOn' with
    | h x =>
      change Ideal.Quotient.mk I x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hker_aux]
      intro i
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congr_fun hq i)
  have hφ_surj : Function.Surjective φ := by
    intro f
    choose r hr using fun i => Ideal.Quotient.mk_surjective (f i)
    refine ⟨Ideal.Quotient.mk I (∑ i, r i • b i), ?_⟩
    funext i
    change Ideal.Quotient.mk m₀ ((Finsupp.lapply i : (Fin d →₀ V₀) →ₗ[V₀] V₀) (b.repr (∑ j, r j • b j))) = f i
    rw [map_sum, map_sum, Finset.sum_eq_single i]
    · simp [hr i]
    · intro j _ hji; simp [Finsupp.single_eq_of_ne hji.symm]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  let eBI : (B₀ ⧸ I) ≃ₗ[κ₀] (Fin d → κ₀) := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hfin_BI : Module.finrank κ₀ (B₀ ⧸ I) = d := by
    rw [eBI.finrank_eq, Module.finrank_fin_fun]
  have : FiniteDimensional κ₀ (B₀ ⧸ I) := Module.Finite.equiv eBI.symm
  -- Step 2: `finrank κ₀ (B₀ ⧸ Q₀) ≤ d` via the surjection `B₀ ⧸ I ↠ B₀ ⧸ Q₀`!
  let : Algebra κ₀ (B₀ ⧸ Q₀) := dvrQuotientAlg hπ₀ Q₀ hπ₀Q₀
  let projQ : (B₀ ⧸ I) →ₗ[κ₀] (B₀ ⧸ Q₀) :=
    { toFun := Ideal.Quotient.factor hI_le_Q₀
      map_add' := map_add (Ideal.Quotient.factor hI_le_Q₀)
      map_smul' := fun c q => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        have h1 : (Ideal.Quotient.mk m₀ r : κ₀) • Ideal.Quotient.mk I x =
            Ideal.Quotient.mk I (algebraMap V₀ B₀ r * x) := by
          rw [Algebra.smul_def, map_mul]
          have hlift : algebraMap κ₀ (B₀ ⧸ I) (Ideal.Quotient.mk m₀ r) =
              Ideal.Quotient.mk I (algebraMap V₀ B₀ r) := Ideal.Quotient.lift_mk m₀ _ _
          rw [hlift]
        have h2 : (Ideal.Quotient.mk m₀ r : κ₀) • Ideal.Quotient.mk Q₀ x =
            Ideal.Quotient.mk Q₀ (algebraMap V₀ B₀ r * x) := by
          rw [Algebra.smul_def, map_mul]
          have hlift : algebraMap κ₀ (B₀ ⧸ Q₀) (Ideal.Quotient.mk m₀ r) =
              Ideal.Quotient.mk Q₀ (algebraMap V₀ B₀ r) := Ideal.Quotient.lift_mk m₀ _ _
          rw [hlift]
        change Ideal.Quotient.factor hI_le_Q₀ ((Ideal.Quotient.mk m₀ r : κ₀) • Ideal.Quotient.mk I x) = _
        rw [h1, Ideal.Quotient.factor_mk, RingHom.id_apply, Ideal.Quotient.factor_mk, h2] }
  have hf_le : Module.finrank κ₀ (B₀ ⧸ Q₀) ≤ d := by
    have hsurj : Function.Surjective projQ := Ideal.Quotient.factor_surjective hI_le_Q₀
    have h1 := LinearMap.finrank_range_add_finrank_ker projQ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hfin_BI] at h1
    omega
  -- Step 3: `1 ≤ e₀` and `e₀ ≤ d` via the strictly descending chain `Q₀^k / I` (`0 ≤ k ≤ e₀`)!
  let F := UniqueFactorizationMonoid.factors I
  let e₀ := Multiset.count Q₀ F
  have hQ₀_ne0 : Q₀ ≠ ⊥ := fun h0 => hI_ne0 (eq_bot_iff.mpr (h0 ▸ hI_le_Q₀))
  have hQ₀_prime : Prime Q₀ := Ideal.prime_of_isPrime hQ₀_ne0 inferInstance
  have hF_prod : Associated F.prod I := UniqueFactorizationMonoid.factors_prod hI_ne0
  have hF_eq : F.prod = I := associated_iff_eq.mp hF_prod
  have hQ₀_mem_F : Q₀ ∈ F := by
    have hQ₀_dvd_I : Q₀ ∣ I := Ideal.dvd_iff_le.mpr hI_le_Q₀
    rw [← hF_eq] at hQ₀_dvd_I
    obtain ⟨p, hpF, hpass⟩ := hQ₀_prime.exists_mem_multiset_dvd hQ₀_dvd_I
    have hp_pr : Prime p := UniqueFactorizationMonoid.prime_of_factor p hpF
    have hpeq : Q₀ = p := by
      have hp_le : p ≤ Q₀ := Ideal.le_of_dvd hpass
      have hQ_le : Q₀ ≤ p := ((Ideal.isPrime_of_prime hp_pr).isMaximal hp_pr.ne_zero).eq_of_le
        (‹Q₀.IsMaximal›).ne_top hp_le ▸ le_refl _
      exact le_antisymm hQ_le hp_le
    exact hpeq ▸ hpF
  have he₀_pos : 1 ≤ e₀ := Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hQ₀_mem_F)
  have hI_le_pow : I ≤ Q₀ ^ e₀ := by
    have hdvd : Q₀ ^ e₀ ∣ F.prod := by
      rw [← Multiset.prod_replicate]
      exact Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp (le_refl e₀))
    rw [hF_eq] at hdvd
    exact Ideal.le_of_dvd hdvd
  let S : ℕ → Submodule κ₀ (B₀ ⧸ I) := fun k =>
    { carrier := { q | ∃ x ∈ Q₀ ^ k, Ideal.Quotient.mk I x = q }
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁ + x₂, add_mem hx₁ hx₂, map_add _ _ _⟩
      zero_mem' := ⟨0, zero_mem _, map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        refine ⟨algebraMap V₀ B₀ r * x, Ideal.mul_mem_left _ _ hx, ?_⟩
        rw [Algebra.smul_def, map_mul]
        have hlift : algebraMap κ₀ (B₀ ⧸ I) (Ideal.Quotient.mk m₀ r) =
            Ideal.Quotient.mk I (algebraMap V₀ B₀ r) := Ideal.Quotient.lift_mk m₀ _ _
        rw [hlift] }
  have hS_lt : ∀ k : ℕ, k < e₀ → S (k + 1) < S k := by
    intro k hk
    have hle : S (k + 1) ≤ S k := by
      rintro q ⟨x, hx, rfl⟩
      exact ⟨x, Ideal.pow_le_pow_right (Nat.le_succ k) hx, rfl⟩
    refine lt_of_le_of_ne hle fun heq => ?_
    have hpow_le : Q₀ ^ k ≤ Q₀ ^ (k + 1) := by
      intro x hx
      have hmem : Ideal.Quotient.mk I x ∈ S (k + 1) := heq.symm ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hmem
      have hdiff : x - y ∈ I := Ideal.Quotient.eq.mp hyx.symm
      have hI_le_k1 : I ≤ Q₀ ^ (k + 1) := hI_le_pow.trans (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hk))
      have : x = y + (x - y) := by ring
      rw [this]; exact add_mem hy (hI_le_k1 hdiff)
    have hpow_eq : Q₀ ^ k * Q₀ = Q₀ ^ k * 1 := by
      rw [← pow_succ, mul_one]; exact le_antisymm (Ideal.pow_le_pow_right (Nat.le_succ k)) hpow_le
    have hQ1 : Q₀ = 1 := mul_left_cancel₀ (pow_ne_zero k hQ₀_ne0) hpow_eq
    exact (‹Q₀.IsMaximal›).ne_top (hQ1.trans Ideal.one_eq_top)
  have hS_drop : ∀ k : ℕ, k ≤ e₀ → Module.finrank κ₀ (S k) + k ≤ Module.finrank κ₀ (S 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hlt := Submodule.finrank_lt_finrank_of_lt (hS_lt k (Nat.lt_of_succ_le hk))
      have hih := ih (Nat.le_of_succ_le hk)
      omega
  have he₀_le : e₀ ≤ d := by
    have h1 := hS_drop e₀ (le_refl e₀)
    have h2 : Module.finrank κ₀ (S 0) ≤ Module.finrank κ₀ (B₀ ⧸ I) := Submodule.finrank_le (S 0)
    rw [hfin_BI] at h2
    omega
  exact ⟨he₀_pos, he₀_le, hf_le⟩

/-- On `A = C⟦x⟧⟦y⟧`, pulling back any height-1 prime `P` along `powN2 C e he` gives a height-1
prime `P₀`, and `P₀ = (x) ↔ P = (x)` and `P₀ = (y) ↔ P = (y)`. -/
lemma powN2_height_one_comap
    (C : Type*) [Field C] (e : ℕ) (he : 0 < e)
    (P : Ideal (PowerSeries (PowerSeries C))) [P.IsPrime] (hht : P.height = 1) :
    let P₀ : Ideal (PowerSeries (PowerSeries C)) := P.comap (powN2 C e he)
    P₀.IsPrime ∧ P₀.height = 1 ∧
      (P₀ = Ideal.span ({mono2 C 1 0} : Set _) ↔ P = Ideal.span ({mono2 C 1 0} : Set _)) ∧
      (P₀ = Ideal.span ({mono2 C 0 1} : Set _) ↔ P = Ideal.span ({mono2 C 0 1} : Set _)) := by
  let A := PowerSeries (PowerSeries C)
  let P₀ : Ideal A := P.comap (powN2 C e he)
  have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap (powN2 C e he)
  have hP_ne0 : P ≠ ⊥ := ((IsSmoothLocal2D.height_eq_one_iff P).mp hht).1
  have hP_ne_max : P ≠ maximalIdeal A := ((IsSmoothLocal2D.height_eq_one_iff P).mp hht).2
  have hP₀_ne0 : P₀ ≠ ⊥ := by
    intro hbot
    have hne : ∃ p ∈ P, p ≠ 0 := by
      by_contra h
      push Not at h
      exact hP_ne0 (eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (h x hx))
    obtain ⟨p, hpP, hp0⟩ := hne
    have : Algebra.IsIntegral (powN2Subring C e he) A := powN2Subring_isIntegral C e he
    have hp_int : IsIntegral (powN2Subring C e he) p := Algebra.IsIntegral.isIntegral p
    let f := minpoly (powN2Subring C e he) p
    have hf_eval : Polynomial.aeval p f = 0 := minpoly.aeval _ p
    have hc0_ne0 : f.coeff 0 ≠ 0 := minpoly_coeff_zero_ne_zero hp0 hp_int
    have hc0_mem_P : (f.coeff 0 : A) ∈ P := by
      have hsum : (f.coeff 0 : A) + ∑ i ∈ Finset.range f.natDegree,
          (f.coeff (i + 1) : A) * p ^ (i + 1) = 0 := by
        have h1 : Polynomial.aeval p f =
            ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i : A) * p ^ i := by
          rw [Polynomial.aeval_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def]; rfl
        rw [hf_eval, Finset.sum_range_succ'] at h1
        simpa [add_comm] using h1.symm
      have hrest : ∑ i ∈ Finset.range f.natDegree, (f.coeff (i + 1) : A) * p ^ (i + 1) ∈ P := by
        refine sum_mem fun i _ => ?_
        rw [pow_succ, ← mul_assoc]
        exact Ideal.mul_mem_left P _ hpP
      have : (f.coeff 0 : A) = -(∑ i ∈ Finset.range f.natDegree, (f.coeff (i + 1) : A) * p ^ (i + 1)) :=
        eq_neg_of_add_eq_zero_left hsum
      rw [this]; exact neg_mem hrest
    obtain ⟨a₀, ha₀⟩ := (f.coeff 0).2
    have ha₀_P₀ : a₀ ∈ P₀ := by
      change powN2 C e he a₀ ∈ P
      rwa [ha₀]
    rw [hbot, Ideal.mem_bot] at ha₀_P₀
    exact hc0_ne0 (Subtype.ext (by rw [← ha₀, ha₀_P₀, map_zero]; rfl))
  have hpow_x : powN2 C e he (mono2 C 1 0) = (mono2 C 1 0) ^ e := by
    rw [powN2_mono2, mono2_pow]
  have hpow_y : powN2 C e he (mono2 C 0 1) = (mono2 C 0 1) ^ e := by
    rw [powN2_mono2, mono2_pow]
  have hmaxA : maximalIdeal A = Ideal.span ({mono2 C 1 0, mono2 C 0 1} : Set A) := by
    ext f
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
    constructor
    · intro hf0
      -- Write `f = mono2 1 0 * g + mono2 0 1 * h` by shifting coefficients:
      have h1 : f = PowerSeries.C (PowerSeries.constantCoeff f) +
          PowerSeries.X * PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) f) := by
        ext b; cases b with
        | zero => simp
        | succ b => simp [PowerSeries.coeff_succ_X_mul]
      have h2 : PowerSeries.constantCoeff f =
          PowerSeries.C (PowerSeries.constantCoeff (PowerSeries.constantCoeff f)) +
            PowerSeries.X * PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) (PowerSeries.constantCoeff f)) := by
        ext a; cases a with
        | zero => simp
        | succ a => simp [PowerSeries.coeff_succ_X_mul]
      have hc0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff f) = 0 := hf0
      rw [hc0, map_zero, zero_add] at h2
      rw [h2, map_mul] at h1
      rw [h1]
      have hm1 : PowerSeries.C (PowerSeries.X : PowerSeries C) = mono2 C 1 0 := by
        simp [mono2]
      have hm2 : (PowerSeries.X : A) = mono2 C 0 1 := by
        simp [mono2]
      rw [hm1, hm2]
      exact add_mem
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · intro hf
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂])
        (fun a _ _ hb => by
          rw [smul_eq_mul, map_mul, map_mul, hb, mul_zero]) hf
      rintro z (rfl | rfl)
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
          coeff_mono2_eq]; simp
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
          coeff_mono2_eq]; simp
  have hP₀_ne_max : P₀ ≠ maximalIdeal A := by
    intro hmax
    have hx_P₀ : mono2 C 1 0 ∈ P₀ := by rw [hmax, hmaxA]; exact Ideal.subset_span (by simp)
    have hy_P₀ : mono2 C 0 1 ∈ P₀ := by rw [hmax, hmaxA]; exact Ideal.subset_span (by simp)
    have hx_P : mono2 C 1 0 ∈ P := by
      have : (mono2 C 1 0) ^ e ∈ P := hpow_x ▸ hx_P₀
      exact (‹P.IsPrime›).mem_of_pow_mem e this
    have hy_P : mono2 C 0 1 ∈ P := by
      have : (mono2 C 0 1) ^ e ∈ P := hpow_y ▸ hy_P₀
      exact (‹P.IsPrime›).mem_of_pow_mem e this
    have hle : maximalIdeal A ≤ P := by
      rw [hmaxA, Ideal.span_le]
      rintro z (rfl | rfl) <;> assumption
    exact hP_ne_max (le_antisymm (IsLocalRing.le_maximalIdeal (‹P.IsPrime›).ne_top) hle)
  have hP₀_ht : P₀.height = 1 :=
    (IsSmoothLocal2D.height_eq_one_iff P₀).mpr ⟨hP₀_ne0, hP₀_ne_max⟩
  have hspan_eq : ∀ (m : A), powN2 C e he m = m ^ e →
      (Ideal.span ({m} : Set A)).IsPrime → (Ideal.span ({m} : Set A)).height = 1 →
      (P₀ = Ideal.span ({m} : Set A) ↔ P = Ideal.span ({m} : Set A)) := by
    intro m hm_pow hm_pr hm_ht
    constructor
    · intro hP₀m
      have hm_P₀ : m ∈ P₀ := by rw [hP₀m]; exact Ideal.subset_span (Set.mem_singleton m)
      have hm_P : m ∈ P := (‹P.IsPrime›).mem_of_pow_mem e (hm_pow ▸ hm_P₀)
      have hle : Ideal.span ({m} : Set A) ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm_P)
      have hlt_max : P < maximalIdeal A :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (‹P.IsPrime›).ne_top) hP_ne_max
      exact (IsSmoothLocal2D.eq_of_prime_lt_prime
        ((IsSmoothLocal2D.height_eq_one_iff _).mp hm_ht).1 hlt_max hle).symm
    · intro hPm
      have hm_P : m ∈ P := by rw [hPm]; exact Ideal.subset_span (Set.mem_singleton m)
      have hm_P₀ : m ∈ P₀ := by
        change powN2 C e he m ∈ P
        rw [hm_pow]
        have : e = (e - 1) + 1 := by omega
        rw [this, pow_succ]
        exact Ideal.mul_mem_left P _ hm_P
      have hle : Ideal.span ({m} : Set A) ≤ P₀ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm_P₀)
      have hlt_max : P₀ < maximalIdeal A :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP₀_prime.ne_top) hP₀_ne_max
      exact (IsSmoothLocal2D.eq_of_prime_lt_prime
        ((IsSmoothLocal2D.height_eq_one_iff _).mp hm_ht).1 hlt_max hle).symm
  have hreg_xy := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxA
  have hx_pr : (Ideal.span ({mono2 C 1 0} : Set A)).IsPrime :=
    (Ideal.span_singleton_prime hreg_xy.1).mpr hreg_xy.2.1
  have hx_ht : (Ideal.span ({mono2 C 1 0} : Set A)).height = 1 :=
    (IsSmoothLocal2D.height_eq_one_iff _).mpr
      ⟨fun h => hreg_xy.1 (by simpa [Ideal.span_singleton_eq_bot] using h),
        fun h => hreg_xy.2.2.1 (h ▸ (by rw [hmaxA]; exact Ideal.subset_span (by simp)))⟩
  have hmaxA' : maximalIdeal A = Ideal.span ({mono2 C 0 1, mono2 C 1 0} : Set A) := by
    rw [hmaxA, Set.pair_comm]
  have hreg_yx := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxA'
  have hy_pr : (Ideal.span ({mono2 C 0 1} : Set A)).IsPrime :=
    (Ideal.span_singleton_prime hreg_yx.1).mpr hreg_yx.2.1
  have hy_ht : (Ideal.span ({mono2 C 0 1} : Set A)).height = 1 :=
    (IsSmoothLocal2D.height_eq_one_iff _).mpr
      ⟨fun h => hreg_yx.1 (by simpa [Ideal.span_singleton_eq_bot] using h),
        fun h => hreg_yx.2.2.1 (h ▸ (by rw [hmaxA']; exact Ideal.subset_span (by simp)))⟩
  exact ⟨hP₀_prime, hP₀_ht, hspan_eq _ hpow_x hx_pr hx_ht, hspan_eq _ hpow_y hy_pr hy_ht⟩

/-- A ring homomorphism between fields preserves `ringChar`. -/
lemma ringChar_eq_of_ringHom {C K : Type*} [Field C] [Field K] (f : C →+* K) :
    ringChar K = ringChar C := by
  apply ringChar.eq_iff.mpr
  refine ⟨fun n => ?_⟩
  rw [← ringChar.spec C n]
  exact ⟨fun h => f.injective (by simpa using h), fun h => by have h1 := congr_arg f h; simpa using h1⟩

/-- If `R ⊆ B` is a finite torsion-free extension of domains and `K = Frac(B)`, then `K` is
obtained from `B` by inverting only the nonzero elements of `R` (via minimal polynomials). -/
lemma isLocalization_fractionRing_of_finite_integral
    {R B K : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [Algebra R B] [Module.Finite R B] [Module.IsTorsionFree R B]
    [Field K] [Algebra R K] [Algebra B K] [IsScalarTower R B K] [IsFractionRing B K] :
    IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors R)) K := by
  have hinj : Function.Injective (algebraMap R K) := by
    have : algebraMap R K = (algebraMap B K).comp (algebraMap R B) :=
      RingHom.ext fun x => IsScalarTower.algebraMap_apply R B K x
    rw [this]
    exact (IsFractionRing.injective B K).comp (FaithfulSMul.algebraMap_injective R B)
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, r, hr, rfl⟩
    rw [← IsScalarTower.algebraMap_apply R B K]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hr))
  · intro z
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors B) z
    have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
    have hs_int : IsIntegral R s.1 := Algebra.IsIntegral.isIntegral s.1
    let g := minpoly R s.1
    have hg_eval : Polynomial.aeval s.1 g = 0 := minpoly.aeval R s.1
    have hc0_ne0 : g.coeff 0 ≠ 0 := minpoly_coeff_zero_ne_zero (nonZeroDivisors.ne_zero s.2) hs_int
    let t : B := -(∑ i ∈ Finset.range g.natDegree, algebraMap R B (g.coeff (i + 1)) * s.1 ^ i)
    have hst : s.1 * t = algebraMap R B (g.coeff 0) := by
      have h1 : Polynomial.aeval s.1 g =
          ∑ i ∈ Finset.range (g.natDegree + 1), algebraMap R B (g.coeff i) * s.1 ^ i := by
        rw [Polynomial.aeval_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]
      rw [hg_eval, Finset.sum_range_succ'] at h1
      have hmul : s.1 * (-t) = ∑ i ∈ Finset.range g.natDegree, algebraMap R B (g.coeff (i + 1)) * s.1 ^ (i + 1) := by
        simp only [t, neg_neg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
      have hsum0 : algebraMap R B (g.coeff 0) + s.1 * (-t) = 0 := by
        rw [hmul]; simpa [add_comm] using h1.symm
      linear_combination -hsum0
    refine ⟨(x * t, ⟨algebraMap R B (g.coeff 0), g.coeff 0, mem_nonZeroDivisors_of_ne_zero hc0_ne0, rfl⟩), ?_⟩
    change z * algebraMap B K (algebraMap R B (g.coeff 0)) = algebraMap B K (x * t)
    rw [← hst, map_mul, map_mul, ← mul_assoc, hxs]
  · intro x₁ x₂ h
    exact ⟨1, by simp [IsFractionRing.injective B K h]⟩

/-- Canonical isomorphism `FractionRing A ≃+* FractionRing V` for any localization `V = A_P` of a
domain `A` at a prime ideal `P`. -/
noncomputable def ringEquiv_fractionRing_localization_atPrime
    {A V : Type*} [CommRing A] [IsDomain A] [CommRing V] [IsDomain V]
    [Algebra A V] (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime V P] :
    FractionRing A ≃+* FractionRing V :=
  let f₁ : FractionRing A →+* FractionRing V :=
    IsLocalization.lift (M := nonZeroDivisors A)
      (g := (algebraMap V (FractionRing V)).comp (algebraMap A V))
      (fun s => isUnit_iff_ne_zero.mpr (by
        change algebraMap V (FractionRing V) (algebraMap A V s.1) ≠ 0
        exact (map_ne_zero_iff _ (IsFractionRing.injective V (FractionRing V))).mpr
          ((map_ne_zero_iff _ (IsLocalization.injective V P.primeCompl_le_nonZeroDivisors)).mpr
            (nonZeroDivisors.ne_zero s.2))))
  let f₂_V : V →+* FractionRing A :=
    IsLocalization.lift (M := P.primeCompl) (g := algebraMap A (FractionRing A))
      (fun s => IsLocalization.map_units (FractionRing A)
        ⟨s.1, P.primeCompl_le_nonZeroDivisors s.2⟩)
  have hf₂_V_inj : Function.Injective f₂_V := by
    intro x₁ x₂ hx
    obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj P.primeCompl x₁
    obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.surj P.primeCompl x₂
    have hK : algebraMap A (FractionRing A) (a₁ * s₂.1) = algebraMap A (FractionRing A) (a₂ * s₁.1) := by
      have h1' := congr_arg f₂_V h₁
      have h2' := congr_arg f₂_V h₂
      simp only [map_mul, f₂_V, IsLocalization.lift_eq] at h1' h2'
      rw [map_mul, map_mul]
      calc algebraMap A (FractionRing A) a₁ * algebraMap A (FractionRing A) s₂.1
          = f₂_V x₁ * algebraMap A (FractionRing A) s₁.1 * algebraMap A (FractionRing A) s₂.1 := by rw [← h1']
        _ = f₂_V x₂ * algebraMap A (FractionRing A) s₂.1 * algebraMap A (FractionRing A) s₁.1 := by rw [hx]; ring
        _ = algebraMap A (FractionRing A) a₂ * algebraMap A (FractionRing A) s₁.1 := by rw [h2']
    have hA : a₁ * s₂.1 = a₂ * s₁.1 := IsFractionRing.injective A (FractionRing A) hK
    apply mul_right_cancel₀ (IsLocalization.map_units V s₁).ne_zero
    apply mul_right_cancel₀ (IsLocalization.map_units V s₂).ne_zero
    calc x₁ * algebraMap A V s₁.1 * algebraMap A V s₂.1
        = algebraMap A V a₁ * algebraMap A V s₂.1 := by rw [h₁]
      _ = algebraMap A V a₂ * algebraMap A V s₁.1 := by rw [← map_mul, ← map_mul, hA]
      _ = x₂ * algebraMap A V s₂.1 * algebraMap A V s₁.1 := by rw [h₂]
      _ = x₂ * algebraMap A V s₁.1 * algebraMap A V s₂.1 := by ring
  let f₂ : FractionRing V →+* FractionRing A :=
    IsLocalization.lift (M := nonZeroDivisors V) (g := f₂_V)
      (fun s => isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff f₂_V hf₂_V_inj).mpr (nonZeroDivisors.ne_zero s.2)))
  have hleft : f₂.comp f₁ = RingHom.id (FractionRing A) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    change f₂ (f₁ (algebraMap A (FractionRing A) a)) = algebraMap A (FractionRing A) a
    dsimp only [f₁, f₂, f₂_V]
    rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, IsLocalization.lift_eq]
  have hright : f₁.comp f₂ = RingHom.id (FractionRing V) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors V)
    apply IsLocalization.ringHom_ext P.primeCompl
    ext a
    change f₁ (f₂ (algebraMap V (FractionRing V) (algebraMap A V a))) =
      algebraMap V (FractionRing V) (algebraMap A V a)
    dsimp only [f₁, f₂, f₂_V]
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq, IsLocalization.lift_eq, RingHom.comp_apply]
  { toFun := f₁
    invFun := f₂
    left_inv := fun z => RingHom.congr_fun hleft z
    right_inv := fun z => RingHom.congr_fun hright z
    map_mul' := map_mul f₁
    map_add' := map_add f₁ }

lemma ringEquiv_fractionRing_localization_atPrime_apply
    {A V : Type*} [CommRing A] [IsDomain A] [CommRing V] [IsDomain V]
    [Algebra A V] (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime V P] (a : A) :
    ringEquiv_fractionRing_localization_atPrime P (algebraMap A (FractionRing A) a) =
      algebraMap V (FractionRing V) (algebraMap A V a) :=
  IsLocalization.lift_eq (M := nonZeroDivisors A)
    (g := (algebraMap V (FractionRing V)).comp (algebraMap A V)) _ a

/-- Integral closure in a field `L` commutes with localization at a prime `P`:
`integralClosure V L` is the localization of `integralClosure A L` at `P.primeCompl`. -/
lemma isLocalization_atPrime_integralClosure_field
    {A V L : Type*} [CommRing A] [IsDomain A] [CommRing V] [IsDomain V]
    [Algebra A V] (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime V P]
    [Field L] [Algebra A L] [Algebra V L] [IsScalarTower A V L] :
    let ι : integralClosure A L →+* integralClosure V L :=
      { toFun := fun x => ⟨x.1, x.2.tower_top⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    letI : Algebra (integralClosure A L) (integralClosure V L) := ι.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) P.primeCompl)
      (integralClosure V L) := by
  let ι : integralClosure A L →+* integralClosure V L :=
    { toFun := fun x => ⟨x.1, x.2.tower_top⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (integralClosure A L) (integralClosure V L) := ι.toAlgebra
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, s, hs, rfl⟩
    have hu : IsUnit (algebraMap A V s) := IsLocalization.map_units V ⟨s, hs⟩
    have heq : algebraMap (integralClosure A L) (integralClosure V L) (algebraMap A _ s) =
        algebraMap V (integralClosure V L) (algebraMap A V s) :=
      Subtype.ext (IsScalarTower.algebraMap_apply A V L s)
    rw [heq]; exact hu.map (algebraMap V (integralClosure V L))
  · rintro ⟨y, hy⟩
    obtain ⟨⟨s, hs⟩, hsy⟩ := IsIntegral.exists_multiple_integral_of_isLocalization P.primeCompl y hy
    refine ⟨(⟨s • y, hsy⟩, ⟨algebraMap A _ s, s, hs, rfl⟩), Subtype.ext ?_⟩
    change y * algebraMap A L s = s • y
    rw [mul_comm, Algebra.smul_def]
  · intro x₁ x₂ h
    have hval : x₁.1 = x₂.1 := congr_arg (fun z : integralClosure V L => z.1) h
    exact ⟨1, by rw [Submonoid.coe_one, one_mul, one_mul]; exact Subtype.ext hval⟩

/-- Opaque-DVR core of `tame_abhyankar_codim1_discr_not_mem`: isolating all `V₀, V` DVR algebra,
localization, and `dvr_discr_not_mem_of_tame_div_ramIdx` steps behind opaque types prevents
`whnf` and typeclass search from unfolding `PowerSeries (PowerSeries C)` or `Localization.AtPrime`. -/
lemma tame_abhyankar_codim1_discr_from_dvrs
    {A₀ A V₀ V B L : Type*}
    [CommRing A₀] [IsDomain A₀] [CommRing A] [IsDomain A] [Algebra A₀ A]
    (P₀_sub : Ideal A₀) [P₀_sub.IsPrime] (P : Ideal A) [P.IsPrime]
    [CommRing V₀] [IsDomain V₀] [IsDiscreteValuationRing V₀] [Algebra A₀ V₀]
    [IsLocalization.AtPrime V₀ P₀_sub]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra A V]
    [IsLocalization.AtPrime V P]
    [Algebra V₀ V] [Module.IsTorsionFree V₀ V]
    (hV_compat : ∀ a : A₀, algebraMap V₀ V (algebraMap A₀ V₀ a) = algebraMap A V (algebraMap A₀ A a))
    {π₀ : V₀} (hπ₀_irr : Irreducible π₀) {π_V : V} (hπ_irr : Irreducible π_V)
    {e_V : ℕ} {u_V : Vˣ} (he_V_pos : 1 ≤ e_V)
    (hram_V : algebraMap V₀ V π₀ = (u_V : V) * π_V ^ e_V)
    {d p : ℕ} (htame_d : p = 0 ∨ d < p)
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra A₀ B]
    (b_B : Module.Basis (Fin d) A₀ B)
    (hdiv_or_unram : e_V = d.factorial ∨ Algebra.discr A₀ b_B ∉ P₀_sub)
    [Field L] [Algebra A L] [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
    [FiniteDimensional (FractionRing A) L] [Algebra.IsSeparable (FractionRing A) L]
    (ι_KB : FractionRing B →+* L)
    (hι_KB_compat : ∀ a : A₀,
      ι_KB (algebraMap B (FractionRing B) (algebraMap A₀ B a)) =
        algebraMap A L (algebraMap A₀ A a))
    (hgen_L : Algebra.adjoin (FractionRing A) (Set.range ι_KB) = ⊤)
    (hP₀_comap : ∀ s : A₀, s ∈ P₀_sub.primeCompl → algebraMap A₀ A s ∈ P.primeCompl)
    (hchar_FV₀ : ringChar (FractionRing V₀) = p)
    (hchar_V₀ : ringChar (V₀ ⧸ maximalIdeal V₀) = p)
    (hchar_V : ringChar (V ⧸ maximalIdeal V) = p)
    {r : ℕ} (b : Module.Basis (Fin r) A (integralClosure A L)) :
    Algebra.discr A b ∉ P := by
  classical
  have : Module.Finite A₀ B := Module.Finite.of_basis b_B
  have : Module.Free A₀ B := Module.Free.of_basis b_B
  have : Module.IsTorsionFree A₀ B := inferInstance
  -- Wire up the field algebras `V₀ → Frac(V₀) → Frac(B)` and `V → Frac(V) → L`:
  let K_B := FractionRing B
  let φ_A₀_KB : A₀ →+* K_B := (algebraMap B K_B).comp (algebraMap A₀ B)
  have hφ_A₀_KB_inj : Function.Injective φ_A₀_KB :=
    (IsFractionRing.injective B K_B).comp (FaithfulSMul.algebraMap_injective A₀ B)
  let φ_V₀_KB : V₀ →+* K_B :=
    IsLocalization.lift (M := P₀_sub.primeCompl) (g := φ_A₀_KB)
      (fun s => isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff φ_A₀_KB hφ_A₀_KB_inj).mpr
          (nonZeroDivisors.ne_zero (P₀_sub.primeCompl_le_nonZeroDivisors s.2))))
  have hφ_V₀_KB_inj : Function.Injective φ_V₀_KB := by
    intro x₁ x₂ hx
    obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj P₀_sub.primeCompl x₁
    obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.surj P₀_sub.primeCompl x₂
    have hKB : φ_A₀_KB (a₁ * s₂.1) = φ_A₀_KB (a₂ * s₁.1) := by
      have h1' := congr_arg φ_V₀_KB h₁
      have h2' := congr_arg φ_V₀_KB h₂
      simp only [map_mul, φ_V₀_KB, IsLocalization.lift_eq] at h1' h2'
      rw [map_mul, map_mul]
      calc φ_A₀_KB a₁ * φ_A₀_KB s₂.1 = φ_V₀_KB x₁ * φ_A₀_KB s₁.1 * φ_A₀_KB s₂.1 := by rw [← h1']
        _ = φ_V₀_KB x₂ * φ_A₀_KB s₂.1 * φ_A₀_KB s₁.1 := by rw [hx]; ring
        _ = φ_A₀_KB a₂ * φ_A₀_KB s₁.1 := by rw [h2']
    have hA₀ : a₁ * s₂.1 = a₂ * s₁.1 := hφ_A₀_KB_inj hKB
    apply mul_right_cancel₀ (IsLocalization.map_units V₀ s₁).ne_zero
    apply mul_right_cancel₀ (IsLocalization.map_units V₀ s₂).ne_zero
    calc x₁ * algebraMap A₀ V₀ s₁.1 * algebraMap A₀ V₀ s₂.1
        = algebraMap A₀ V₀ a₁ * algebraMap A₀ V₀ s₂.1 := by rw [h₁]
      _ = algebraMap A₀ V₀ a₂ * algebraMap A₀ V₀ s₁.1 := by rw [← map_mul, ← map_mul, hA₀]
      _ = x₂ * algebraMap A₀ V₀ s₂.1 * algebraMap A₀ V₀ s₁.1 := by rw [h₂]
      _ = x₂ * algebraMap A₀ V₀ s₁.1 * algebraMap A₀ V₀ s₂.1 := by ring
  let : Algebra V₀ K_B := φ_V₀_KB.toAlgebra
  let φ_FV₀_KB : FractionRing V₀ →+* K_B :=
    IsLocalization.lift (M := nonZeroDivisors V₀) (g := φ_V₀_KB)
      (fun s => isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff φ_V₀_KB hφ_V₀_KB_inj).mpr (nonZeroDivisors.ne_zero s.2)))
  let : Algebra (FractionRing V₀) K_B := φ_FV₀_KB.toAlgebra
  have : IsScalarTower V₀ (FractionRing V₀) K_B :=
    IsScalarTower.of_algebraMap_eq fun v => (IsLocalization.lift_eq _ v).symm
  have hφ_A_L_inj : Function.Injective (algebraMap A L) := by
    have : algebraMap A L = (algebraMap (FractionRing A) L).comp (algebraMap A (FractionRing A)) :=
      RingHom.ext fun x => IsScalarTower.algebraMap_apply A (FractionRing A) L x
    rw [this]
    exact (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective A (FractionRing A))
  let φ_V_L : V →+* L :=
    IsLocalization.lift (M := P.primeCompl) (g := algebraMap A L)
      (fun s => isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff _ hφ_A_L_inj).mpr
          (nonZeroDivisors.ne_zero (P.primeCompl_le_nonZeroDivisors s.2))))
  have hφ_V_L_inj : Function.Injective φ_V_L := by
    intro x₁ x₂ hx
    obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj P.primeCompl x₁
    obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.surj P.primeCompl x₂
    have hL : algebraMap A L (a₁ * s₂.1) = algebraMap A L (a₂ * s₁.1) := by
      have h1' := congr_arg φ_V_L h₁
      have h2' := congr_arg φ_V_L h₂
      simp only [map_mul, φ_V_L, IsLocalization.lift_eq] at h1' h2'
      rw [map_mul, map_mul]
      calc algebraMap A L a₁ * algebraMap A L s₂.1 = φ_V_L x₁ * algebraMap A L s₁.1 * algebraMap A L s₂.1 := by rw [← h1']
        _ = φ_V_L x₂ * algebraMap A L s₂.1 * algebraMap A L s₁.1 := by rw [hx]; ring
        _ = algebraMap A L a₂ * algebraMap A L s₁.1 := by rw [h2']
    have hA : a₁ * s₂.1 = a₂ * s₁.1 := hφ_A_L_inj hL
    apply mul_right_cancel₀ (IsLocalization.map_units V s₁).ne_zero
    apply mul_right_cancel₀ (IsLocalization.map_units V s₂).ne_zero
    calc x₁ * algebraMap A V s₁.1 * algebraMap A V s₂.1
        = algebraMap A V a₁ * algebraMap A V s₂.1 := by rw [h₁]
      _ = algebraMap A V a₂ * algebraMap A V s₁.1 := by rw [← map_mul, ← map_mul, hA]
      _ = x₂ * algebraMap A V s₂.1 * algebraMap A V s₁.1 := by rw [h₂]
      _ = x₂ * algebraMap A V s₁.1 * algebraMap A V s₂.1 := by ring
  let : Algebra V L := φ_V_L.toAlgebra
  have : IsScalarTower A V L :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  let φ_FV_L : FractionRing V →+* L :=
    IsLocalization.lift (M := nonZeroDivisors V) (g := φ_V_L)
      (fun s => isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff φ_V_L hφ_V_L_inj).mpr (nonZeroDivisors.ne_zero s.2)))
  let : Algebra (FractionRing V) L := φ_FV_L.toAlgebra
  have : IsScalarTower V (FractionRing V) L :=
    IsScalarTower.of_algebraMap_eq fun v => (IsLocalization.lift_eq _ v).symm
  let : Algebra V₀ L := (φ_V_L.comp (algebraMap V₀ V)).toAlgebra
  have : IsScalarTower V₀ V L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra K_B L := ι_KB.toAlgebra
  have : IsScalarTower V₀ K_B L := IsScalarTower.of_algebraMap_eq fun v => by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P₀_sub.primeCompl v
    have hs_L_ne0 : algebraMap A L (algebraMap A₀ A s.1) ≠ 0 :=
      (map_ne_zero_iff _ hφ_A_L_inj).mpr
        (nonZeroDivisors.ne_zero (P.primeCompl_le_nonZeroDivisors (hP₀_comap s.1 s.2)))
    apply mul_right_cancel₀ hs_L_ne0
    have h1 := congr_arg (fun w => ι_KB (φ_V₀_KB w)) hs
    have h2 := congr_arg (fun w => φ_V_L (algebraMap V₀ V w)) hs
    simp only [map_mul, φ_V₀_KB, IsLocalization.lift_eq, φ_A₀_KB, RingHom.comp_apply] at h1
    rw [map_mul, map_mul, hV_compat, hV_compat] at h2
    simp only [φ_V_L, IsLocalization.lift_eq] at h2
    rw [hι_KB_compat, hι_KB_compat] at h1
    change φ_V_L (algebraMap V₀ V v) * algebraMap A L (algebraMap A₀ A s.1) =
      ι_KB (φ_V₀_KB v) * algebraMap A L (algebraMap A₀ A s.1)
    rw [h2, ← h1]
  -- Identify `FractionRing V ≃+* FractionRing A` to transfer `FiniteDimensional`, `IsSeparable`, `hgen_L`:
  let eFV : FractionRing A ≃+* FractionRing V := ringEquiv_fractionRing_localization_atPrime P
  have heFV_L : ∀ z : FractionRing A, algebraMap (FractionRing V) L (eFV z) = algebraMap (FractionRing A) L z := by
    intro z
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors A) z
    have hs_ne0 : algebraMap A L s.1 ≠ 0 :=
      (map_ne_zero_iff _ hφ_A_L_inj).mpr (nonZeroDivisors.ne_zero s.2)
    apply mul_right_cancel₀ hs_ne0
    have h1 := congr_arg (fun w => algebraMap (FractionRing V) L (eFV w)) hz
    have h2 := congr_arg (algebraMap (FractionRing A) L) hz
    rw [map_mul, map_mul] at h1
    rw [map_mul, ← IsScalarTower.algebraMap_apply A (FractionRing A) L,
      ← IsScalarTower.algebraMap_apply A (FractionRing A) L] at h2
    have heFV_a : ∀ x : A, algebraMap (FractionRing V) L (eFV (algebraMap A (FractionRing A) x)) =
        algebraMap A L x := fun x => by
      rw [ringEquiv_fractionRing_localization_atPrime_apply, ← IsScalarTower.algebraMap_apply V (FractionRing V) L]
      exact IsLocalization.lift_eq _ x
    rw [heFV_a, heFV_a] at h1
    rw [h1, ← h2]
  have : FiniteDimensional (FractionRing V) L := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := FractionRing A) (M := L)
    refine Module.Finite.of_fg_top ⟨S, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span (FractionRing A) (S : Set L) := hS ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span (FractionRing V) (S : Set L))
      ?_ ?_ ?_ ?_ hx
    · intro y hy; exact Submodule.subset_span hy
    · exact zero_mem _
    · intro y₁ y₂ _ _ h₁ h₂; exact add_mem h₁ h₂
    · intro c y _ hy
      have : c • y = (eFV c) • y := by rw [Algebra.smul_def, Algebra.smul_def, heFV_L]
      rw [this]; exact Submodule.smul_mem _ _ hy
  have : Algebra.IsSeparable (FractionRing V) L := by
    refine ⟨fun y => ?_⟩
    have h1 : IsSeparable (FractionRing A) y := Algebra.IsSeparable.isSeparable (FractionRing A) y
    have hmp_dvd : minpoly (FractionRing V) y ∣ (minpoly (FractionRing A) y).map eFV.toRingHom := by
      refine minpoly.dvd _ y ?_
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (FractionRing V) L).comp eFV.toRingHom = algebraMap (FractionRing A) L :=
        RingHom.ext heFV_L
      rw [hcomp]
      exact minpoly.aeval (FractionRing A) y
    have hsep_map : ((minpoly (FractionRing A) y).map eFV.toRingHom).Separable :=
      Polynomial.Separable.map h1
    obtain ⟨q, hq⟩ := hmp_dvd
    obtain ⟨u, v, huv⟩ := hsep_map
    rw [hq, Polynomial.derivative_mul] at huv
    exact ⟨u * q + v * Polynomial.derivative q, v * q, by linear_combination huv⟩
  have hgen_L_V : Algebra.adjoin (FractionRing V) (Set.range (algebraMap K_B L)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin (FractionRing A) (Set.range ι_KB) := hgen_L ▸ trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨w, rfl⟩; exact Algebra.subset_adjoin ⟨w, rfl⟩
    · intro c
      rw [← heFV_L c]
      exact Subalgebra.algebraMap_mem _ (eFV c)
    · intro x₁ x₂ _ _ h₁ h₂; exact Subalgebra.add_mem _ h₁ h₂
    · intro x₁ x₂ _ _ h₁ h₂; exact Subalgebra.mul_mem _ h₁ h₂
  -- Localize `B → B₀ = integralClosure V₀ K_B` and lift the `A₀`-basis `b_B` to `b₀` and `b_KB`:
  let B₀ := integralClosure V₀ K_B
  have hB_int_V₀ : ∀ x : B, IsIntegral V₀ (algebraMap B K_B x) := fun x => by
    have : Algebra.IsIntegral A₀ B := Algebra.IsIntegral.of_finite A₀ B
    have hx : IsIntegral A₀ x := Algebra.IsIntegral.isIntegral x
    obtain ⟨f, hf_mon, hf_eval⟩ := hx
    refine ⟨f.map (algebraMap A₀ V₀), hf_mon.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap V₀ K_B).comp (algebraMap A₀ V₀) = (algebraMap B K_B).comp (algebraMap A₀ B) := by
      ext a; exact IsLocalization.lift_eq _ a
    rw [hcomp, ← Polynomial.hom_eval₂, hf_eval, map_zero]
  let ι_B_B₀ : B →+* B₀ :=
    { toFun := fun x => ⟨algebraMap B K_B x, hB_int_V₀ x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  let : Algebra B B₀ := ι_B_B₀.toAlgebra
  let : Algebra A₀ B₀ := ((algebraMap V₀ B₀).comp (algebraMap A₀ V₀)).toAlgebra
  have : IsScalarTower A₀ V₀ B₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A₀ B B₀ := IsScalarTower.of_algebraMap_eq fun a => by
    apply Subtype.ext
    change algebraMap V₀ K_B (algebraMap A₀ V₀ a) = algebraMap B K_B (algebraMap A₀ B a)
    exact IsLocalization.lift_eq _ a
  have hB₀_loc : IsLocalization (Algebra.algebraMapSubmonoid B P₀_sub.primeCompl) B₀ := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨_, s, hs, rfl⟩
      have hu : IsUnit (algebraMap A₀ V₀ s) := IsLocalization.map_units V₀ ⟨s, hs⟩
      have heq : algebraMap B B₀ (algebraMap A₀ B s) = algebraMap V₀ B₀ (algebraMap A₀ V₀ s) :=
        (IsScalarTower.algebraMap_apply A₀ B B₀ s).symm
      rw [heq]; exact hu.map (algebraMap V₀ B₀)
    · rintro ⟨y, hy⟩
      have : IsScalarTower A₀ V₀ K_B := IsScalarTower.of_algebraMap_eq fun a =>
        (IsLocalization.lift_eq _ a).symm
      obtain ⟨⟨s, hs⟩, hsy⟩ := IsIntegral.exists_multiple_integral_of_isLocalization P₀_sub.primeCompl y hy
      have hsy_B : IsIntegral B (s • y) := by
        obtain ⟨f, hf_mon, hf_eval⟩ := hsy
        refine ⟨f.map (algebraMap A₀ B), hf_mon.map _, ?_⟩
        rw [Polynomial.eval₂_map]; exact hf_eval
      obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hsy_B
      refine ⟨(x, ⟨algebraMap A₀ B s, s, hs, rfl⟩), Subtype.ext ?_⟩
      change y * algebraMap B K_B (algebraMap A₀ B s) = algebraMap B K_B x
      rw [hx, mul_comm, Algebra.smul_def]; rfl
    · intro x₁ x₂ h
      exact ⟨1, by simp [IsFractionRing.injective B K_B (congr_arg Subtype.val h)]⟩
  let b₀ : Module.Basis (Fin d) V₀ B₀ := b_B.localizationLocalization V₀ P₀_sub.primeCompl B₀
  have hdiscr_b₀ : Algebra.discr V₀ b₀ = algebraMap A₀ V₀ (Algebra.discr A₀ b_B) :=
    Algebra.discr_localizationLocalization A₀ P₀_sub.primeCompl B₀ b_B
  have : Module.Finite V₀ B₀ := Module.Finite.of_basis b₀
  have : Module.Free V₀ B₀ := Module.Free.of_basis b₀
  have : Module.IsTorsionFree V₀ B₀ :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x h => by
      have hv : algebraMap V₀ K_B a * x.1 = 0 := by
        have := congr_arg Subtype.val h
        simpa [Algebra.smul_def] using this
      exact (mul_eq_zero.mp hv).imp (fun h0 => hφ_V₀_KB_inj (h0.trans (map_zero _).symm)) Subtype.ext
  have : IsFractionRing B₀ K_B := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · intro s; exact isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
    · intro z
      obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors B) z
      have hs_mem : ι_B_B₀ s.1 ∈ nonZeroDivisors B₀ := mem_nonZeroDivisors_of_ne_zero fun h0 =>
        nonZeroDivisors.ne_zero s.2 (IsFractionRing.injective B K_B
          ((congr_arg Subtype.val h0).trans (map_zero _).symm))
      exact ⟨(ι_B_B₀ x, ⟨ι_B_B₀ s.1, hs_mem⟩), hxs⟩
    · intro x₁ x₂ h; exact ⟨1, by simp [Subtype.ext h]⟩
  have : IsLocalization (Algebra.algebraMapSubmonoid B₀ (nonZeroDivisors V₀)) K_B :=
    isLocalization_fractionRing_of_finite_integral
  let b_KB : Module.Basis (Fin d) (FractionRing V₀) K_B :=
    b₀.localizationLocalization (FractionRing V₀) (nonZeroDivisors V₀) K_B
  have : FiniteDimensional (FractionRing V₀) K_B := Module.Finite.of_basis b_KB
  have hKB_finrank : Module.finrank (FractionRing V₀) K_B = d := by
    rw [Module.finrank_eq_card_basis b_KB, Fintype.card_fin]
  have : Algebra.IsSeparable (FractionRing V₀) K_B := by
    refine isSeparable_of_finrank_lt_ringChar ?_
    rw [hchar_FV₀, hKB_finrank]; exact htame_d
  have : IsDedekindDomain B₀ := integralClosure.isDedekindDomain_fractionRing V₀ K_B
  -- Verify `htame` for `dvr_discr_not_mem_of_tame_div_ramIdx`:
  have htame_dvr : ∀ (Q₀ : Ideal B₀) [Q₀.IsMaximal]
      (hπ₀Q₀ : algebraMap V₀ B₀ π₀ ∈ Q₀),
      let e₀ := Multiset.count Q₀ (UniqueFactorizationMonoid.factors
        (Ideal.span ({algebraMap V₀ B₀ π₀} : Set B₀)))
      e₀ ∣ e_V ∧
      ((e₀ : ℕ) : V ⧸ maximalIdeal V) ≠ 0 ∧
      letI : Algebra (V₀ ⧸ maximalIdeal V₀) (B₀ ⧸ Q₀) := dvrQuotientAlg hπ₀_irr Q₀ hπ₀Q₀
      Algebra.IsSeparable (V₀ ⧸ maximalIdeal V₀) (B₀ ⧸ Q₀) := by
    intro Q₀ hQ₀_max hπ₀Q₀
    obtain ⟨he₀_pos, he₀_le, hf₀_le⟩ := dvr_ramIdx_and_resField_le_finrank hπ₀_irr b₀ Q₀ hπ₀Q₀
    set e₀ := Multiset.count Q₀ (UniqueFactorizationMonoid.factors
      (Ideal.span ({algebraMap V₀ B₀ π₀} : Set B₀)))
    refine ⟨?_, ?_, ?_⟩
    · rcases hdiv_or_unram with he_eq | hdiscr_not_P₀
      · rw [he_eq]
        exact Nat.dvd_factorial he₀_pos he₀_le
      · have hdiscr_not_mV₀ : Algebra.discr V₀ b₀ ∉ maximalIdeal V₀ := by
          rw [hdiscr_b₀]
          intro hmem
          exact (IsLocalRing.maximalIdeal.isMaximal V₀).ne_top
            (Ideal.eq_top_of_isUnit_mem _ hmem
              (IsLocalization.map_units V₀ (⟨Algebra.discr A₀ b_B, hdiscr_not_P₀⟩ : P₀_sub.primeCompl)))
        have he1 : e₀ = 1 := dvr_ramIdx_eq_one_of_discr_not_mem b₀ hdiscr_not_mV₀ hπ₀_irr Q₀ hπ₀Q₀
        rw [he1]; exact one_dvd e_V
    · let : Field (V ⧸ maximalIdeal V) := Ideal.Quotient.field (maximalIdeal V)
      intro h0
      have hdvd : ringChar (V ⧸ maximalIdeal V) ∣ e₀ := (ringChar.spec _ e₀).mp h0
      rw [hchar_V] at hdvd
      rcases htame_d with hc0 | hlt
      · rw [hc0, zero_dvd_iff] at hdvd; omega
      · exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · let : Field (V₀ ⧸ maximalIdeal V₀) := Ideal.Quotient.field (maximalIdeal V₀)
      let : Field (B₀ ⧸ Q₀) := Ideal.Quotient.field Q₀
      let : Algebra (V₀ ⧸ maximalIdeal V₀) (B₀ ⧸ Q₀) := dvrQuotientAlg hπ₀_irr Q₀ hπ₀Q₀
      have : FiniteDimensional (V₀ ⧸ maximalIdeal V₀) (B₀ ⧸ Q₀) := by
        obtain ⟨S₀, hS₀⟩ := Module.Finite.fg_top (R := V₀) (M := B₀)
        refine Module.Finite.of_fg_top ⟨S₀.image (Ideal.Quotient.mk Q₀), ?_⟩
        rw [eq_top_iff]; intro y _; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hx : x ∈ Submodule.span V₀ (S₀ : Set B₀) := hS₀ ▸ Submodule.mem_top
        refine Submodule.span_induction (p := fun w _ => Ideal.Quotient.mk Q₀ w ∈ _) ?_ ?_ ?_ ?_ hx
        · intro w hw; exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw))
        · rw [map_zero]; exact zero_mem _
        · intro w₁ w₂ _ _ h₁ h₂; rw [map_add]; exact add_mem h₁ h₂
        · intro c w _ hw
          have : Ideal.Quotient.mk Q₀ (c • w) =
              (Ideal.Quotient.mk (maximalIdeal V₀) c) • Ideal.Quotient.mk Q₀ w := by
            rw [Algebra.smul_def, Algebra.smul_def, map_mul]
            have hlift : algebraMap (V₀ ⧸ maximalIdeal V₀) (B₀ ⧸ Q₀)
                (Ideal.Quotient.mk (maximalIdeal V₀) c) =
                Ideal.Quotient.mk Q₀ (algebraMap V₀ B₀ c) := Ideal.Quotient.lift_mk (maximalIdeal V₀) _ _
            rw [hlift]
          rw [this]; exact Submodule.smul_mem _ _ hw
      refine isSeparable_of_finrank_lt_ringChar ?_
      rw [hchar_V₀]
      rcases htame_d with hc0 | hlt
      · exact Or.inl hc0
      · exact Or.inr (lt_of_le_of_lt hf₀_le hlt)
  -- Localize `integralClosure A L → integralClosure V L` and apply `dvr_discr_not_mem_of_tame_div_ramIdx`!
  let B' := integralClosure A L
  let B'_V := integralClosure V L
  let ι_B' : B' →+* B'_V :=
    { toFun := fun x => ⟨x.1, x.2.tower_top⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra B' B'_V := ι_B'.toAlgebra
  let : Algebra A B'_V := ((algebraMap V B'_V).comp (algebraMap A V)).toAlgebra
  have : IsScalarTower A V B'_V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B' B'_V := IsScalarTower.of_algebraMap_eq fun a =>
    Subtype.ext (IsScalarTower.algebraMap_apply A V L a).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid B' P.primeCompl) B'_V :=
    isLocalization_atPrime_integralClosure_field P
  let b_V : Module.Basis (Fin r) V B'_V := b.localizationLocalization V P.primeCompl B'_V
  have hdiscr_V : Algebra.discr V b_V = algebraMap A V (Algebra.discr A b) :=
    Algebra.discr_localizationLocalization A P.primeCompl B'_V b
  have hnot_mV : Algebra.discr V b_V ∉ maximalIdeal V :=
    dvr_discr_not_mem_of_tame_div_ramIdx hπ₀_irr hπ_irr he_V_pos hram_V hgen_L_V htame_dvr b_V
  intro hmemP
  apply hnot_mV
  rw [hdiscr_V, ← IsLocalization.AtPrime.map_eq_maximalIdeal P V]
  exact Ideal.mem_map_of_mem _ hmemP

/-- Codimension-1 unramifiedness step for `tame_abhyankar_cyclic_quotient`:
Given `A = C⟦x⟧⟦y⟧`, `A₀ = C⟦x^e⟧⟦y^e⟧`, `B` finite normal of rank `d` over `A₀` (`e = d!`),
`L` generated over `K_A` by `K_B = Frac(B)` with `d < char C` (or char 0), and `B` unramified
over `A₀` outside `(x^e)` and `(y^e)`, then for EVERY height-1 prime `P` of `A` and every finite
`A`-basis `b` of `integralClosure A L`, `Algebra.discr A b ∉ P`! -/
lemma tame_abhyankar_codim1_discr_not_mem
    {C B L : Type*} [Field C]
    {d : ℕ}
    (htame_d : ringChar C = 0 ∨ d < ringChar C)
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (powN2Subring C d.factorial (Nat.factorial_pos d)) B]
    (b_B : Module.Basis (Fin d) (powN2Subring C d.factorial (Nat.factorial_pos d)) B)
    (hbranch₀ : ∀ (P₀ : Ideal (powN2Subring C d.factorial (Nat.factorial_pos d))) [P₀.IsPrime],
      P₀.height = 1 →
      P₀ ≠ Ideal.span ({⟨mono2 C d.factorial 0, ⟨mono2 C 1 0, by rw [powN2_mono2]; simp⟩⟩} : Set _) →
      P₀ ≠ Ideal.span ({⟨mono2 C 0 d.factorial, ⟨mono2 C 0 1, by rw [powN2_mono2]; simp⟩⟩} : Set _) →
      Algebra.discr (powN2Subring C d.factorial (Nat.factorial_pos d)) b_B ∉ P₀)
    [Field L]
    [Algebra (PowerSeries (PowerSeries C)) L]
    [Algebra (FractionRing (PowerSeries (PowerSeries C))) L]
    [IsScalarTower (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) L]
    [FiniteDimensional (FractionRing (PowerSeries (PowerSeries C))) L]
    [Algebra.IsSeparable (FractionRing (PowerSeries (PowerSeries C))) L]
    (ι_KB : FractionRing B →+* L)
    (hι_KB_compat : ∀ a : powN2Subring C d.factorial (Nat.factorial_pos d),
      ι_KB (algebraMap B (FractionRing B) (algebraMap _ B a)) =
        algebraMap (PowerSeries (PowerSeries C)) L a.1)
    (hgen_L : Algebra.adjoin (FractionRing (PowerSeries (PowerSeries C))) (Set.range ι_KB) = ⊤)
    (P : Ideal (PowerSeries (PowerSeries C))) [P.IsPrime] (hP_ht : P.height = 1)
    {r : ℕ} (b : Module.Basis (Fin r) (PowerSeries (PowerSeries C))
      (integralClosure (PowerSeries (PowerSeries C)) L)) :
    Algebra.discr (PowerSeries (PowerSeries C)) b ∉ P := by
  classical
  let e := d.factorial
  have he : 0 < e := Nat.factorial_pos d
  let A := PowerSeries (PowerSeries C)
  let A₀ := powN2Subring C e he
  let eA : A ≃+* A₀ := powN2RingEquiv C e he
  have : IsSmoothLocal2D A₀ := IsSmoothLocal2D.of_ringEquiv eA
  -- Pull back `P` to `P₀_sub` in `A₀`, localize to DVRs `V₀ → V`:
  let P₀ : Ideal A := P.comap (powN2 C e he)
  obtain ⟨hP₀_pr, hP₀_ht, hP₀x_iff, hP₀y_iff⟩ := powN2_height_one_comap C e he P hP_ht
  let P₀_sub : Ideal A₀ := P.comap A₀.subtype
  have hP₀_sub_pr : P₀_sub.IsPrime := Ideal.IsPrime.comap A₀.subtype
  have hP₀_sub_eq : P₀_sub = Ideal.map eA.toRingHom P₀ := by
    ext ⟨y, x, rfl⟩
    change powN2 C e he x ∈ P ↔ _
    rw [Ideal.mem_map_iff_of_surjective eA.toRingHom eA.surjective]
    constructor
    · intro h; exact ⟨x, h, Subtype.ext rfl⟩
    · rintro ⟨x', hx', hx'eq⟩
      have : x' = x := powN2_injective C e he (congr_arg Subtype.val hx'eq)
      rwa [← this]
  have hP₀_sub_ht : P₀_sub.height = 1 := by
    have h1 : P₀_sub ≠ ⊥ := fun h0 => by
      have hne0 := ((IsSmoothLocal2D.height_eq_one_iff P₀).mp hP₀_ht).1
      apply hne0
      rw [eq_bot_iff]
      intro a ha
      have : eA a ∈ P₀_sub := by rw [hP₀_sub_eq]; exact Ideal.mem_map_of_mem _ ha
      rw [h0, Ideal.mem_bot] at this
      exact Ideal.mem_bot.mpr (eA.injective (this.trans (map_zero eA).symm))
    have h2 : P₀_sub ≠ maximalIdeal A₀ := fun hmax => by
      have hnemax := ((IsSmoothLocal2D.height_eq_one_iff P₀).mp hP₀_ht).2
      apply hnemax
      have hm : Ideal.comap eA.toRingHom (maximalIdeal A₀) = maximalIdeal A :=
        IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ eA.surjective)
      rw [← hm, ← hmax]
      ext a
      change eA.toRingHom a ∈ P₀_sub ↔ a ∈ P₀
      rw [hP₀_sub_eq, Ideal.mem_map_iff_of_surjective eA.toRingHom eA.surjective]
      exact ⟨fun ⟨a', ha', heq⟩ => (eA.injective heq) ▸ ha', fun h => ⟨a, h, rfl⟩⟩
    exact (IsSmoothLocal2D.height_eq_one_iff P₀_sub).mpr ⟨h1, h2⟩
  obtain ⟨hV₀_dvr, π₀_raw, hP₀_sub_span, hπ₀_irr⟩ := localization_at_height_one_prime_isDVR P₀_sub hP₀_sub_ht
  obtain ⟨hV_dvr, π_raw, hP_span, hπ_irr⟩ := localization_at_height_one_prime_isDVR P hP_ht
  let V₀ := Localization.AtPrime P₀_sub
  let V := Localization.AtPrime P
  -- Canonical DVR embedding `V₀ → V`:
  let φ_V : V₀ →+* V :=
    IsLocalization.map V A₀.subtype (show P₀_sub.primeCompl ≤ P.primeCompl.comap A₀.subtype from
      fun s hs => hs)
  have hφ_V_inj : Function.Injective φ_V := by
    intro x₁ x₂ hx
    obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj P₀_sub.primeCompl x₁
    obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.surj P₀_sub.primeCompl x₂
    have hV_eq : algebraMap A V (a₁.1 * s₂.1.1) = algebraMap A V (a₂.1 * s₁.1.1) := by
      have h1' := congr_arg φ_V h₁
      have h2' := congr_arg φ_V h₂
      simp only [map_mul, φ_V, IsLocalization.map_eq, Subring.coe_subtype] at h1' h2'
      rw [map_mul, map_mul]
      calc algebraMap A V a₁.1 * algebraMap A V s₂.1.1
          = φ_V x₁ * algebraMap A V s₁.1.1 * algebraMap A V s₂.1.1 := by rw [← h1']
        _ = φ_V x₂ * algebraMap A V s₂.1.1 * algebraMap A V s₁.1.1 := by rw [hx]; ring
        _ = algebraMap A V a₂.1 * algebraMap A V s₁.1.1 := by rw [h2']
    have hA_eq : a₁ * s₂.1 = a₂ * s₁.1 :=
      Subtype.ext (IsLocalization.injective V P.primeCompl_le_nonZeroDivisors hV_eq)
    apply mul_right_cancel₀ (IsLocalization.map_units V₀ s₁).ne_zero
    apply mul_right_cancel₀ (IsLocalization.map_units V₀ s₂).ne_zero
    calc x₁ * algebraMap A₀ V₀ s₁.1 * algebraMap A₀ V₀ s₂.1
        = algebraMap A₀ V₀ a₁ * algebraMap A₀ V₀ s₂.1 := by rw [h₁]
      _ = algebraMap A₀ V₀ a₂ * algebraMap A₀ V₀ s₁.1 := by rw [← map_mul, ← map_mul, hA_eq]
      _ = x₂ * algebraMap A₀ V₀ s₂.1 * algebraMap A₀ V₀ s₁.1 := by rw [h₂]
      _ = x₂ * algebraMap A₀ V₀ s₁.1 * algebraMap A₀ V₀ s₂.1 := by ring
  let : Algebra V₀ V := φ_V.toAlgebra
  have : FaithfulSMul V₀ V := (faithfulSMul_iff_algebraMap_injective V₀ V).mpr hφ_V_inj
  have : Module.IsTorsionFree V₀ V := Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x h => by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun h0 => hφ_V_inj (h0.trans (map_zero _).symm)) id
  -- Choose uniformizers `π₀ : V₀`, `π_V : V` and find `e_V ≥ 1`, `u_V : Vˣ` with `π₀ = u_V * π_V^{e_V}`:
  let π₀ : V₀ := algebraMap A₀ V₀ π₀_raw
  let π_V : V := algebraMap A V π_raw
  have hπ₀_V_ne0 : algebraMap V₀ V π₀ ≠ 0 :=
    (map_ne_zero_iff _ hφ_V_inj).mpr hπ₀_irr.ne_zero
  obtain ⟨e_V, u_V, hram_V⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ₀_V_ne0 hπ_irr
  have he_V_pos : 1 ≤ e_V := by
    by_contra h0
    have he0 : e_V = 0 := by omega
    rw [he0, pow_zero, mul_one] at hram_V
    have hπ₀_P : π₀_raw.1 ∈ P := by
      have : π₀_raw ∈ P₀_sub := by rw [hP₀_sub_span]; exact Ideal.subset_span (Set.mem_singleton _)
      exact this
    have hmem_mV : algebraMap V₀ V π₀ ∈ maximalIdeal V := by
      change φ_V (algebraMap A₀ V₀ π₀_raw) ∈ maximalIdeal V
      rw [IsLocalization.map_eq, ← IsLocalization.AtPrime.map_eq_maximalIdeal P V]
      exact Ideal.mem_map_of_mem _ hπ₀_P
    rw [hram_V] at hmem_mV
    exact (IsLocalRing.maximalIdeal.isMaximal V).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem_mV u_V.isUnit)
  -- Either `P ∈ {(x), (y)}` (giving `e_V = e = d!`) or `B / A₀` is unramified at `P₀_sub`:
  have hdiv_or_unram : e_V = e ∨ Algebra.discr A₀ b_B ∉ P₀_sub := by
    by_cases hcoord : P = Ideal.span ({mono2 C 1 0} : Set A) ∨ P = Ideal.span ({mono2 C 0 1} : Set A)
    · left
      have hcoord_gen : ∃ (m : A) (hm_mem : m ^ e ∈ A₀), m ≠ 0 ∧ P = Ideal.span ({m} : Set A) ∧
          P₀_sub = Ideal.span ({(⟨m ^ e, hm_mem⟩ : A₀)} : Set A₀) := by
        rcases hcoord with hPx | hPy
        · have hP₀x : P₀ = Ideal.span ({mono2 C 1 0} : Set A) := hP₀x_iff.mpr hPx
          have hmem_x : (mono2 C 1 0) ^ e ∈ A₀ := ⟨mono2 C 1 0, by rw [powN2_mono2, mono2_pow]⟩
          refine ⟨mono2 C 1 0, hmem_x, fun h0 => by
            have := congr_arg (fun f => PowerSeries.coeff 1 (PowerSeries.coeff 0 f)) h0
            rw [coeff_mono2_eq] at this; simp at this, hPx, ?_⟩
          rw [hP₀_sub_eq, hP₀x, Ideal.map_span, Set.image_singleton]
          congr 1; apply Set.singleton_eq_singleton_iff.mpr; apply Subtype.ext
          change powN2 C e he (mono2 C 1 0) = (mono2 C 1 0) ^ e
          rw [powN2_mono2, mono2_pow]
        · have hP₀y : P₀ = Ideal.span ({mono2 C 0 1} : Set A) := hP₀y_iff.mpr hPy
          have hmem_y : (mono2 C 0 1) ^ e ∈ A₀ := ⟨mono2 C 0 1, by rw [powN2_mono2, mono2_pow]⟩
          refine ⟨mono2 C 0 1, hmem_y, fun h0 => by
            have := congr_arg (fun f => PowerSeries.coeff 0 (PowerSeries.coeff 1 f)) h0
            rw [coeff_mono2_eq] at this; simp at this, hPy, ?_⟩
          rw [hP₀_sub_eq, hP₀y, Ideal.map_span, Set.image_singleton]
          congr 1; apply Set.singleton_eq_singleton_iff.mpr; apply Subtype.ext
          change powN2 C e he (mono2 C 0 1) = (mono2 C 0 1) ^ e
          rw [powN2_mono2, mono2_pow]
      obtain ⟨m, hm_mem, hm0, hPm, hP₀m⟩ := hcoord_gen
      have hmaxV_m : maximalIdeal V = Ideal.span ({algebraMap A V m} : Set V) := by
        have h1 := congr_arg (Ideal.map (algebraMap A V)) hPm
        rw [IsLocalization.AtPrime.map_eq_maximalIdeal P V, Ideal.map_span, Set.image_singleton] at h1
        exact h1
      have hmaxV_π : maximalIdeal V = Ideal.span ({π_V} : Set V) :=
        (IsDiscreteValuationRing.irreducible_iff_uniformizer π_V).mp hπ_irr
      have hmaxV₀_me : maximalIdeal V₀ = Ideal.span ({algebraMap A₀ V₀ ⟨m ^ e, hm_mem⟩} : Set V₀) := by
        have h1 := congr_arg (Ideal.map (algebraMap A₀ V₀)) hP₀m
        rw [IsLocalization.AtPrime.map_eq_maximalIdeal P₀_sub V₀, Ideal.map_span, Set.image_singleton] at h1
        exact h1
      have hmaxV₀_π₀ : maximalIdeal V₀ = Ideal.span ({π₀} : Set V₀) :=
        (IsDiscreteValuationRing.irreducible_iff_uniformizer π₀).mp hπ₀_irr
      have hass_m : Associated (algebraMap A V m) π_V :=
        Ideal.span_singleton_eq_span_singleton.mp (hmaxV_m.symm.trans hmaxV_π)
      have hass_me : Associated (algebraMap A₀ V₀ ⟨m ^ e, hm_mem⟩) π₀ :=
        Ideal.span_singleton_eq_span_singleton.mp (hmaxV₀_me.symm.trans hmaxV₀_π₀)
      have hass_V : Associated (π_V ^ e) (π_V ^ e_V) := by
        have h1 : Associated (algebraMap V₀ V (algebraMap A₀ V₀ ⟨m ^ e, hm_mem⟩)) (algebraMap V₀ V π₀) :=
          hass_me.map (algebraMap V₀ V)
        have h2 : algebraMap V₀ V (algebraMap A₀ V₀ ⟨m ^ e, hm_mem⟩) = (algebraMap A V m) ^ e := by
          change φ_V (algebraMap A₀ V₀ ⟨m ^ e, hm_mem⟩) = _
          rw [IsLocalization.map_eq]
          exact map_pow (algebraMap A V) m e
        rw [h2, hram_V] at h1
        have h3 : Associated (π_V ^ e) ((algebraMap A V m) ^ e) := by
          obtain ⟨u, hu⟩ := hass_m.symm
          exact ⟨u ^ e, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
        have h4 : Associated ((u_V : V) * π_V ^ e_V) (π_V ^ e_V) := associated_unit_mul_left _ _ u_V.isUnit
        exact (h3.trans h1).trans h4
      have hspan_pow : Ideal.span ({π_V ^ e} : Set V) = Ideal.span ({π_V ^ e_V} : Set V) :=
        Ideal.span_singleton_eq_span_singleton.mpr hass_V
      have hpow_m : maximalIdeal V ^ e = maximalIdeal V ^ e_V := by
        rw [hmaxV_π, Ideal.span_singleton_pow, Ideal.span_singleton_pow, hspan_pow]
      by_contra hne
      have hlt_or : e < e_V ∨ e_V < e := Nat.lt_or_gt_of_ne (Ne.symm hne)
      have hm_ne0 : maximalIdeal V ≠ ⊥ := fun h0 =>
        hπ_irr.ne_zero (Ideal.mem_bot.mp (h0 ▸ hmaxV_π ▸ Ideal.subset_span (Set.mem_singleton _)))
      have hcontra : ∀ a b : ℕ, a < b → maximalIdeal V ^ a = maximalIdeal V ^ b → False := by
        intro a b hab heq
        have hdiff : b = a + (b - a) := by omega
        have hmul : maximalIdeal V ^ a * 1 = maximalIdeal V ^ a * maximalIdeal V ^ (b - a) := by
          rw [mul_one, ← pow_add, ← hdiff, heq]
        have h1 : (1 : Ideal V) = maximalIdeal V ^ (b - a) :=
          mul_left_cancel₀ (pow_ne_zero a hm_ne0) hmul
        have hle : maximalIdeal V ^ (b - a) ≤ maximalIdeal V :=
          Ideal.pow_le_self (by omega)
        exact (IsLocalRing.maximalIdeal.isMaximal V).ne_top
          (eq_top_iff.mpr ((Ideal.one_eq_top.symm.trans h1).le.trans hle))
      rcases hlt_or with hlt | hgt
      · exact hcontra e e_V hlt hpow_m
      · exact hcontra e_V e hgt hpow_m.symm
    · right
      push Not at hcoord
      have hP₀_ne_x : P₀_sub ≠ Ideal.span ({⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN2_mono2]; simp⟩⟩} : Set A₀) := by
        intro hEq
        apply hcoord.1
        apply hP₀x_iff.mp
        ext a
        have h1 : eA a ∈ P₀_sub ↔ a ∈ P₀ := by
          rw [hP₀_sub_eq]
          change eA.toRingHom a ∈ Ideal.map eA.toRingHom P₀ ↔ a ∈ P₀
          rw [Ideal.mem_map_iff_of_surjective eA.toRingHom eA.surjective]
          exact ⟨fun ⟨a', ha', heq⟩ => (eA.injective heq) ▸ ha', fun h => ⟨a, h, rfl⟩⟩
        rw [← h1, hEq, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨⟨y, x, rfl⟩, hy⟩
          refine ⟨x, powN2_injective C e he ?_⟩
          have hv := congr_arg Subtype.val hy
          change powN2 C e he a = mono2 C e 0 * powN2 C e he x at hv
          rw [map_mul, hv]; congr 1
          rw [powN2_mono2]; simp
        · rintro ⟨x, rfl⟩
          refine ⟨eA x, Subtype.ext ?_⟩
          change powN2 C e he (mono2 C 1 0 * x) = mono2 C e 0 * powN2 C e he x
          rw [map_mul, powN2_mono2]; simp
      have hP₀_ne_y : P₀_sub ≠ Ideal.span ({⟨mono2 C 0 e, ⟨mono2 C 0 1, by rw [powN2_mono2]; simp⟩⟩} : Set A₀) := by
        intro hEq
        apply hcoord.2
        apply hP₀y_iff.mp
        ext a
        have h1 : eA a ∈ P₀_sub ↔ a ∈ P₀ := by
          rw [hP₀_sub_eq]
          change eA.toRingHom a ∈ Ideal.map eA.toRingHom P₀ ↔ a ∈ P₀
          rw [Ideal.mem_map_iff_of_surjective eA.toRingHom eA.surjective]
          exact ⟨fun ⟨a', ha', heq⟩ => (eA.injective heq) ▸ ha', fun h => ⟨a, h, rfl⟩⟩
        rw [← h1, hEq, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨⟨y, x, rfl⟩, hy⟩
          refine ⟨x, powN2_injective C e he ?_⟩
          have hv := congr_arg Subtype.val hy
          change powN2 C e he a = mono2 C 0 e * powN2 C e he x at hv
          rw [map_mul, hv]; congr 1
          rw [powN2_mono2]; simp
        · rintro ⟨x, rfl⟩
          refine ⟨eA x, Subtype.ext ?_⟩
          change powN2 C e he (mono2 C 0 1 * x) = mono2 C 0 e * powN2 C e he x
          rw [map_mul, powN2_mono2]; simp
      exact hbranch₀ P₀_sub hP₀_sub_ht hP₀_ne_x hP₀_ne_y
  have hchar_FV₀ : ringChar (FractionRing V₀) = ringChar C :=
    ringChar_eq_of_ringHom (((algebraMap V₀ (FractionRing V₀)).comp (algebraMap A₀ V₀)).comp
      (eA.toRingHom.comp (PowerSeries.C.comp PowerSeries.C)))
  have hchar_V₀ : ringChar (V₀ ⧸ maximalIdeal V₀) = ringChar C := by
    let : Field (V₀ ⧸ maximalIdeal V₀) := Ideal.Quotient.field (maximalIdeal V₀)
    exact ringChar_eq_of_ringHom (((Ideal.Quotient.mk (maximalIdeal V₀)).comp (algebraMap A₀ V₀)).comp
      (eA.toRingHom.comp (PowerSeries.C.comp PowerSeries.C)))
  have hchar_V : ringChar (V ⧸ maximalIdeal V) = ringChar C := by
    let : Field (V ⧸ maximalIdeal V) := Ideal.Quotient.field (maximalIdeal V)
    exact ringChar_eq_of_ringHom (((Ideal.Quotient.mk (maximalIdeal V)).comp (algebraMap A V)).comp
      (PowerSeries.C.comp PowerSeries.C))
  exact tame_abhyankar_codim1_discr_from_dvrs P₀_sub P
    (fun a => IsLocalization.map_eq _ a)
    hπ₀_irr hπ_irr he_V_pos hram_V htame_d b_B hdiv_or_unram ι_KB hι_KB_compat hgen_L
    (fun s hs => hs) hchar_FV₀ hchar_V₀ hchar_V b

/-- Elementary fact: if a prime `p` divides `d!`, then `p ≤ d`. -/
lemma prime_le_of_dvd_factorial {p : ℕ} (hp : Nat.Prime p) :
    ∀ {d : ℕ}, p ∣ d.factorial → p ≤ d
  | 0, hdvd => absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by have := hp.two_le; omega)
  | d + 1, hdvd => by
    rw [Nat.factorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos d) h1
    · exact Nat.le_succ_of_le (prime_le_of_dvd_factorial hp h2)

/-- Opaque-field compositum helper: given `K₀ → K_A` and a finite extension `K_B / K₀` with basis
`b_KB : Fin d → K_B`, there exists a `K₀`-compatible embedding `ι_B : K_B →+* AlgebraicClosure K_A`
such that `L_sub = K_A(ι_B(K_B))` is spanned over `K_A` by `{ι_B (b_KB i)}` and has degree `≤ d`. -/
lemma compositum_of_finite_extension
    {K₀ K_A K_B : Type*} [Field K₀] [Field K_A] [Field K_B]
    [Algebra K₀ K_A] [Algebra K₀ K_B]
    {d : ℕ} (b_KB : Module.Basis (Fin d) K₀ K_B) :
    ∃ (ι_B : K_B →+* AlgebraicClosure K_A),
      (∀ c : K₀, ι_B (algebraMap K₀ K_B c) = algebraMap K_A (AlgebraicClosure K_A) (algebraMap K₀ K_A c)) ∧
      let L_sub : IntermediateField K_A (AlgebraicClosure K_A) :=
        IntermediateField.adjoin K_A (Set.range ι_B)
      Submodule.span K_A (Set.range fun i : Fin d =>
        (⟨ι_B (b_KB i), IntermediateField.subset_adjoin K_A _ ⟨b_KB i, rfl⟩⟩ : L_sub)) = ⊤ ∧
      FiniteDimensional K_A L_sub ∧
      Module.finrank K_A L_sub ≤ d := by
  classical
  have : FiniteDimensional K₀ K_B := Module.Finite.of_basis b_KB
  let Ω := AlgebraicClosure K_A
  let ι_B_alg : K_B →ₐ[K₀] Ω := IsAlgClosed.lift
  let ι_B : K_B →+* Ω := ι_B_alg.toRingHom
  have hcompat : ∀ c : K₀, ι_B (algebraMap K₀ K_B c) = algebraMap K_A Ω (algebraMap K₀ K_A c) :=
    fun c => (ι_B_alg.commutes c).trans (IsScalarTower.algebraMap_apply K₀ K_A Ω c)
  let L_sub : IntermediateField K_A Ω := IntermediateField.adjoin K_A (Set.range ι_B)
  have hL_span : Submodule.span K_A (Set.range fun i : Fin d =>
      (⟨ι_B (b_KB i), IntermediateField.subset_adjoin K_A _ ⟨b_KB i, rfl⟩⟩ : L_sub)) = ⊤ := by
    let V : Submodule K_A L_sub := Submodule.span K_A (Set.range fun i : Fin d =>
      (⟨ι_B (b_KB i), IntermediateField.subset_adjoin K_A _ ⟨b_KB i, rfl⟩⟩ : L_sub))
    have hι_mem : ∀ x : K_B, (⟨ι_B x, IntermediateField.subset_adjoin K_A _ ⟨x, rfl⟩⟩ : L_sub) ∈ V := by
      intro x
      have hx : x = ∑ i : Fin d, b_KB.repr x i • b_KB i := (b_KB.sum_repr x).symm
      have hval : (⟨ι_B x, IntermediateField.subset_adjoin K_A _ ⟨x, rfl⟩⟩ : L_sub) =
          ∑ i : Fin d, (algebraMap K₀ K_A (b_KB.repr x i)) •
            (⟨ι_B (b_KB i), IntermediateField.subset_adjoin K_A _ ⟨b_KB i, rfl⟩⟩ : L_sub) := by
        apply Subtype.ext
        change ι_B x = L_sub.val (∑ i : Fin d, (algebraMap K₀ K_A (b_KB.repr x i)) •
          (⟨ι_B (b_KB i), IntermediateField.subset_adjoin K_A _ ⟨b_KB i, rfl⟩⟩ : L_sub))
        conv_lhs => rw [hx, map_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_mul, hcompat, map_smul, Algebra.smul_def]
        rfl
      rw [hval]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hV_mul : ∀ u ∈ V, ∀ v ∈ V, u * v ∈ V := by
      intro u hu v hv
      refine Submodule.span_induction ?_ (by rw [zero_mul]; exact zero_mem _)
        (fun a₁ a₂ _ _ h₁ h₂ => by rw [add_mul]; exact add_mem h₁ h₂)
        (fun c a₁ _ h₁ => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h₁) hu
      rintro _ ⟨i, rfl⟩
      refine Submodule.span_induction ?_ (by rw [mul_zero]; exact zero_mem _)
        (fun a₁ a₂ _ _ h₁ h₂ => by rw [mul_add]; exact add_mem h₁ h₂)
        (fun c a₁ _ h₁ => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h₁) hv
      rintro _ ⟨j, rfl⟩
      have : (⟨ι_B (b_KB i), IntermediateField.subset_adjoin K_A _ ⟨b_KB i, rfl⟩⟩ : L_sub) *
          ⟨ι_B (b_KB j), IntermediateField.subset_adjoin K_A _ ⟨b_KB j, rfl⟩⟩ =
          ⟨ι_B (b_KB i * b_KB j), IntermediateField.subset_adjoin K_A _ ⟨b_KB i * b_KB j, rfl⟩⟩ :=
        Subtype.ext (map_mul ι_B _ _).symm
      rw [this]; exact hι_mem _
    have h1V : (1 : L_sub) ∈ V := by
      have : (1 : L_sub) = ⟨ι_B 1, IntermediateField.subset_adjoin K_A _ ⟨1, rfl⟩⟩ :=
        Subtype.ext (map_one ι_B).symm
      rw [this]; exact hι_mem 1
    have hadj_eq : L_sub.toSubalgebra = Algebra.adjoin K_A (Set.range ι_B) :=
      IntermediateField.adjoin_toSubalgebra (Set.range ι_B)
    rw [eq_top_iff]
    rintro ⟨w, hw⟩ _
    have hw_alg : w ∈ Algebra.adjoin K_A (Set.range ι_B) := by
      rw [← hadj_eq]; exact hw
    have hres : ∃ hL : w ∈ L_sub, (⟨w, hL⟩ : L_sub) ∈ V := by
      refine Algebra.adjoin_induction (p := fun y _ => ∃ hL : y ∈ L_sub, (⟨y, hL⟩ : L_sub) ∈ V)
        ?_ ?_ ?_ ?_ hw_alg
      · rintro _ ⟨x, rfl⟩
        exact ⟨IntermediateField.subset_adjoin K_A _ ⟨x, rfl⟩, hι_mem x⟩
      · intro c
        refine ⟨L_sub.algebraMap_mem c, ?_⟩
        have : (⟨algebraMap K_A Ω c, L_sub.algebraMap_mem c⟩ : L_sub) = c • (1 : L_sub) := by
          apply Subtype.ext
          change algebraMap K_A Ω c = (c • (1 : L_sub) : L_sub).1
          rw [Algebra.smul_def, mul_one]; rfl
        rw [this]; exact V.smul_mem c h1V
      · rintro _ _ _ _ ⟨hL₁, hV₁⟩ ⟨hL₂, hV₂⟩
        exact ⟨L_sub.add_mem hL₁ hL₂, V.add_mem hV₁ hV₂⟩
      · rintro _ _ _ _ ⟨hL₁, hV₁⟩ ⟨hL₂, hV₂⟩
        exact ⟨L_sub.mul_mem hL₁ hL₂, hV_mul _ hV₁ _ hV₂⟩
    exact hres.2
  have hL_fin : FiniteDimensional K_A L_sub :=
    Module.Finite.of_fg_top ⟨(Finset.univ : Finset (Fin d)).image fun i =>
      ⟨ι_B (b_KB i), IntermediateField.subset_adjoin K_A _ ⟨b_KB i, rfl⟩⟩, by
      simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hL_span⟩
  have hL_finrank : Module.finrank K_A L_sub ≤ d := by
    let f : (Fin d → K_A) →ₗ[K_A] L_sub :=
      { toFun := fun v => ∑ i : Fin d, v i •
          (⟨ι_B (b_KB i), IntermediateField.subset_adjoin K_A _ ⟨b_KB i, rfl⟩⟩ : L_sub)
        map_add' := fun v w => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, smul_smul] }
    have hf_surj : Function.Surjective f := by
      intro z
      have hz : z ∈ Submodule.span K_A (Set.range fun i : Fin d =>
          (⟨ι_B (b_KB i), IntermediateField.subset_adjoin K_A _ ⟨b_KB i, rfl⟩⟩ : L_sub)) :=
        hL_span ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hz
      exact hz
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, Module.finrank_fin_fun] at h1
    omega
  exact ⟨ι_B, hcompat, hL_span, hL_fin, hL_finrank⟩

/-- **Formal Tame Abhyankar Theorem & Cyclic Quotient Classification**:
Let `C` be an algebraically closed field and `A = C⟦u⟧⟦v⟧`. Let `B` be a finite, torsion-free,
integrally closed domain over `A` of rank `d = Module.finrank A B` satisfying the tameness
hypothesis `char(C) = 0 ∨ d < char(C)`. Suppose `B / A` is unramified at every height-1 prime
`P₀` of `A` other than `(u)` and `(v)` (i.e., `Algebra.discr A b ∉ P₀` for every finite `A`-basis
`b` of `B`). Then `B` is ring-isomorphic either to `C⟦x₁⟧⟦y₁⟧` (smooth) or to a formal cyclic
quotient singularity `CyclicQuotientRing C n q` (`2 ≤ n`, `1 ≤ q < n`, `Nat.Coprime n q`)! -/
theorem tame_abhyankar_cyclic_quotient
    {C B : Type*} [Field C] [IsAlgClosed C]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (PowerSeries (PowerSeries C)) B]
    [Module.Finite (PowerSeries (PowerSeries C)) B]
    [Module.IsTorsionFree (PowerSeries (PowerSeries C)) B]
    (htame : ringChar C = 0 ∨ Module.finrank (PowerSeries (PowerSeries C)) B < ringChar C)
    (hbranch : ∀ (P₀ : Ideal (PowerSeries (PowerSeries C))) [P₀.IsPrime],
      P₀.height = 1 →
      P₀ ≠ Ideal.span ({mono2 C 1 0} : Set (PowerSeries (PowerSeries C))) →
      P₀ ≠ Ideal.span ({mono2 C 0 1} : Set (PowerSeries (PowerSeries C))) →
      ∀ {r : ℕ} (b : Module.Basis (Fin r) (PowerSeries (PowerSeries C)) B),
        Algebra.discr (PowerSeries (PowerSeries C)) b ∉ P₀) :
    Nonempty (B ≃+* PowerSeries (PowerSeries C)) ∨
    ∃ (n q : ℕ), 2 ≤ n ∧ 1 ≤ q ∧ q < n ∧ Nat.Coprime n q ∧
      Nonempty (B ≃+* CyclicQuotientRing C n q) := by
  classical
  let A := PowerSeries (PowerSeries C)
  let K_A := FractionRing A
  -- Step 1: `B` is free of finite rank `d ≥ 1` over `A`; set `e := d!`.
  have : Module.Free A B := IsSmoothLocal2D.free_of_finite_normal_over_smoothLocal2D
  let ι_idx := Module.Free.ChooseBasisIndex A B
  let : Fintype ι_idx := Fintype.ofFinite ι_idx
  let d : ℕ := Fintype.card ι_idx
  let b_raw : Module.Basis (Fin d) A B := (Module.Free.chooseBasis A B).reindex (Fintype.equivFin ι_idx)
  have hd_eq : Module.finrank A B = d := by rw [Module.finrank_eq_card_basis b_raw, Fintype.card_fin]
  have htame_d : ringChar C = 0 ∨ d < ringChar C := hd_eq ▸ htame
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have h1 : (1 : B) = ∑ i : Fin d, b_raw.repr 1 i • b_raw i := (b_raw.sum_repr 1).symm
    have hfin0 : (Finset.univ : Finset (Fin d)) = ∅ := by
      ext i; exact absurd i.2 (by omega)
    rw [hfin0, Finset.sum_empty] at h1
    exact one_ne_zero h1
  let e : ℕ := d.factorial
  have he : 0 < e := Nat.factorial_pos d
  have hne_e : (e : C) ≠ 0 := by
    intro h0
    have hdvd : ringChar C ∣ e := (ringChar.spec C e).mp h0
    rcases htame_d with hc0 | hlt
    · rw [hc0, zero_dvd_iff] at hdvd; omega
    · have hpr : Nat.Prime (ringChar C) :=
        (CharP.char_is_prime_or_zero C (ringChar C)).resolve_right (by omega)
      have hle : ringChar C ≤ d := prime_le_of_dvd_factorial hpr hdvd
      omega
  -- Step 2: Transport `B` to an `A₀ := powN2Subring C e he`-algebra and embed `Frac(B)` into `AlgebraicClosure K_A`.
  let A₀ := powN2Subring C e he
  let eA : A ≃+* A₀ := powN2RingEquiv C e he
  let K₀ := powN2Subfield C e he
  let : Algebra A₀ K₀ := (powN2SubringToSubfield C e he).toAlgebra
  have : IsFractionRing A₀ K₀ := powN2Subring_isFractionRing C e he
  let : Algebra A₀ B := ((algebraMap A B).comp eA.symm.toRingHom).toAlgebra
  let b_B : Module.Basis (Fin d) A₀ B :=
    { repr :=
        { toFun := fun x => (b_raw.repr x).mapRange eA (map_zero eA)
          map_add' := fun x y => by ext i; simp [map_add]
          map_smul' := fun a x => by
            ext i
            have hsmul : a • x = (eA.symm a) • x := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
            rw [hsmul, map_smul]
            simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
              map_mul, RingEquiv.apply_symm_apply]
          invFun := fun f => b_raw.repr.symm (f.mapRange eA.symm (map_zero eA.symm))
          left_inv := fun x => by
            have : ((b_raw.repr x).mapRange eA (map_zero eA)).mapRange eA.symm (map_zero eA.symm) =
                b_raw.repr x := by ext i; simp
            dsimp only
            rw [this, LinearEquiv.symm_apply_apply]
          right_inv := fun f => by
            ext i
            simp only [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, RingEquiv.apply_symm_apply] } }
  have hb_B_apply : ∀ i : Fin d, b_B i = b_raw i := fun i => by
    change b_raw.repr.symm ((Finsupp.single i (1 : A₀)).mapRange eA.symm (map_zero eA.symm)) = b_raw i
    have : (Finsupp.single i (1 : A₀)).mapRange eA.symm (map_zero eA.symm) = Finsupp.single i (1 : A) := by
      ext j; by_cases h : j = i <;> simp [h]
    rw [this]; exact b_raw.repr_symm_single_one i
  have hdiscr_B : Algebra.discr A₀ b_B = eA (Algebra.discr A b_raw) := by
    have htr : ∀ x : B, Algebra.trace A₀ B x = eA (Algebra.trace A B x) := fun x => by
      rw [Algebra.trace_eq_matrix_trace b_B, Algebra.trace_eq_matrix_trace b_raw]
      simp only [Matrix.trace, Matrix.diag, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
        LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb_B_apply]
      rfl
    simp only [Algebra.discr_def, Algebra.traceMatrix, Matrix.det_apply, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    change Algebra.trace A₀ B (b_B (σ i) * b_B i) = eA (Algebra.trace A B (b_raw (σ i) * b_raw i))
    rw [hb_B_apply, hb_B_apply, htr]
  have : Module.Finite A₀ B := Module.Finite.of_basis b_B
  have : Module.Free A₀ B := Module.Free.of_basis b_B
  have : Module.IsTorsionFree A₀ B := inferInstance
  -- Build `Algebra K₀ (FractionRing B)` and embed `FractionRing B` over `K₀` into `Ω := AlgebraicClosure K_A`:
  let K_B := FractionRing B
  let φ_A₀_KB : A₀ →+* K_B := (algebraMap B K_B).comp (algebraMap A₀ B)
  have hφ_A₀_KB_inj : Function.Injective φ_A₀_KB :=
    (IsFractionRing.injective B K_B).comp (FaithfulSMul.algebraMap_injective A₀ B)
  let φ_K₀_KB : K₀ →+* K_B :=
    IsLocalization.lift (M := nonZeroDivisors A₀) (g := φ_A₀_KB)
      (fun s => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ_A₀_KB hφ_A₀_KB_inj).mpr (nonZeroDivisors.ne_zero s.2)))
  let : Algebra K₀ K_B := φ_K₀_KB.toAlgebra
  have : IsScalarTower A₀ K₀ K_B := IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A₀)) K_B :=
    isLocalization_fractionRing_of_finite_integral
  let b_KB : Module.Basis (Fin d) K₀ K_B := b_B.localizationLocalization K₀ (nonZeroDivisors A₀) K_B
  obtain ⟨ι_B, hι_B_compat, hL_span, hL_fin, hL_finrank⟩ :=
    compositum_of_finite_extension (K_A := K_A) b_KB
  let Ω := AlgebraicClosure K_A
  let L_sub : IntermediateField K_A Ω := IntermediateField.adjoin K_A (Set.range ι_B)
  have : Algebra.IsSeparable K_A L_sub := by
    let φC : C →+* K_A := (algebraMap A K_A).comp (PowerSeries.C.comp PowerSeries.C)
    have hchar := ringChar_eq_of_ringHom φC
    refine isSeparable_of_finrank_lt_ringChar ?_
    rw [hchar]
    rcases htame_d with hc0 | hlt
    · exact Or.inl hc0
    · exact Or.inr (lt_of_le_of_lt hL_finrank hlt)
  -- Step 3: Form `B' := integralClosure A L_sub`; prove `B'` is finite, normal, local, and unramified in codim 1!
  let : Algebra A L_sub := ((algebraMap K_A L_sub).comp (algebraMap A K_A)).toAlgebra
  have : IsScalarTower A K_A L_sub := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B' := integralClosure A L_sub
  have : UniqueFactorizationMonoid A := IsSmoothLocal2D.ufd_of_smoothLocal2D
  have : Module.Finite A B' := IsIntegralClosure.finite A K_A L_sub B'
  have : IsFractionRing B' L_sub := IsIntegralClosure.isFractionRing_of_finite_extension A K_A L_sub B'
  have hA_L_inj : Function.Injective (algebraMap A L_sub) :=
    (algebraMap K_A L_sub).injective.comp (IsFractionRing.injective A K_A)
  have : FaithfulSMul A L_sub := (faithfulSMul_iff_algebraMap_injective A L_sub).mpr hA_L_inj
  have : Module.IsTorsionFree A B' :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x h => by
      have hv : algebraMap A L_sub a * x.1 = 0 := by
        have := congr_arg Subtype.val h
        simpa [Algebra.smul_def] using this
      exact (mul_eq_zero.mp hv).imp (fun h0 => hA_L_inj (h0.trans (map_zero _).symm)) Subtype.ext
  have : IsIntegrallyClosed B' :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn L_sub).mpr
      (IsIntegrallyClosedIn.of_isIntegralClosure (R := A))
  have : IsLocalRing B' := isLocalRing_of_finite_normal_domain_over_powerSeries (C := C)
  -- Build `ι_KB_L : K_B →+* L_sub` and verify `hgen_L` + `hbranch₀`:
  let ι_KB_L : K_B →+* L_sub :=
    { toFun := fun x => ⟨ι_B x, IntermediateField.subset_adjoin K_A _ ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one ι_B)
      map_mul' := fun x y => Subtype.ext (map_mul ι_B x y)
      map_zero' := Subtype.ext (map_zero ι_B)
      map_add' := fun x y => Subtype.ext (map_add ι_B x y) }
  have hι_KB_compat : ∀ a : A₀, ι_KB_L (algebraMap B K_B (algebraMap A₀ B a)) = algebraMap A L_sub a.1 := by
    intro a
    apply Subtype.ext
    have h1 : algebraMap B K_B (algebraMap A₀ B a) = algebraMap K₀ K_B (algebraMap A₀ K₀ a) := by
      change φ_A₀_KB a = φ_K₀_KB (algebraMap A₀ K₀ a)
      exact (IsLocalization.lift_eq _ a).symm
    change ι_B (algebraMap B K_B (algebraMap A₀ B a)) = algebraMap K_A Ω (algebraMap A K_A a.1)
    rw [h1, hι_B_compat]
    rfl
  have hgen_L : Algebra.adjoin K_A (Set.range ι_KB_L) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Submodule.span K_A (Set.range fun i : Fin d =>
        (⟨ι_B (b_KB i), IntermediateField.subset_adjoin K_A _ ⟨b_KB i, rfl⟩⟩ : L_sub)) :=
      hL_span ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, rfl⟩ := hz
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (c i)) (Algebra.subset_adjoin ⟨b_KB i, rfl⟩)
  have hbranch₀ : ∀ (P₀ : Ideal A₀) [P₀.IsPrime],
      P₀.height = 1 →
      P₀ ≠ Ideal.span ({⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN2_mono2]; simp⟩⟩} : Set A₀) →
      P₀ ≠ Ideal.span ({⟨mono2 C 0 e, ⟨mono2 C 0 1, by rw [powN2_mono2]; simp⟩⟩} : Set A₀) →
      Algebra.discr A₀ b_B ∉ P₀ := by
    intro P₀ hP₀_pr hP₀_ht hnx hny hmem
    have : IsSmoothLocal2D A₀ := IsSmoothLocal2D.of_ringEquiv eA
    let P_raw : Ideal A := P₀.comap eA.toRingHom
    have hP_raw_pr : P_raw.IsPrime := Ideal.IsPrime.comap eA.toRingHom
    have hP_raw_ht : P_raw.height = 1 := by
      have hne0 : P_raw ≠ ⊥ := fun h0 => ((IsSmoothLocal2D.height_eq_one_iff P₀).mp hP₀_ht).1 (by
        rw [eq_bot_iff]; intro x hx
        have : eA.symm x ∈ P_raw := by change eA (eA.symm x) ∈ P₀; simpa using hx
        rw [h0, Ideal.mem_bot] at this
        exact Ideal.mem_bot.mpr (eA.symm.injective (this.trans (map_zero eA.symm).symm)))
      have hnemax : P_raw ≠ maximalIdeal A := fun hmax => ((IsSmoothLocal2D.height_eq_one_iff P₀).mp hP₀_ht).2 (by
        have hm : Ideal.comap eA.toRingHom (maximalIdeal A₀) = maximalIdeal A :=
          IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ eA.surjective)
        ext x
        have h1 : x ∈ P₀ ↔ eA.symm x ∈ P_raw := by
          change x ∈ P₀ ↔ eA (eA.symm x) ∈ P₀; simp
        have h2 : x ∈ maximalIdeal A₀ ↔ eA.symm x ∈ maximalIdeal A := by
          rw [← hm]; change x ∈ maximalIdeal A₀ ↔ eA (eA.symm x) ∈ maximalIdeal A₀; simp
        rw [h1, h2, hmax])
      exact (IsSmoothLocal2D.height_eq_one_iff P_raw).mpr ⟨hne0, hnemax⟩
    have hraw_nx : P_raw ≠ Ideal.span ({mono2 C 1 0} : Set A) := fun hEq => hnx (by
      ext x
      have h1 : x ∈ P₀ ↔ eA.symm x ∈ P_raw := by
        change x ∈ P₀ ↔ eA (eA.symm x) ∈ P₀; simp
      rw [h1, hEq, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨eA a, ?_⟩
        have h2 := congr_arg eA ha
        rw [RingEquiv.apply_symm_apply, map_mul] at h2
        rw [h2]; congr 1
        apply Subtype.ext; change powN2 C e he (mono2 C 1 0) = mono2 C e 0; rw [powN2_mono2]; simp
      · rintro ⟨a, ha⟩
        refine ⟨eA.symm a, ?_⟩
        have h2 := congr_arg eA.symm ha
        rw [map_mul] at h2; rw [h2]; congr 1
        apply eA.injective; rw [RingEquiv.apply_symm_apply]
        apply Subtype.ext; change mono2 C e 0 = powN2 C e he (mono2 C 1 0); rw [powN2_mono2]; simp)
    have hraw_ny : P_raw ≠ Ideal.span ({mono2 C 0 1} : Set A) := fun hEq => hny (by
      ext x
      have h1 : x ∈ P₀ ↔ eA.symm x ∈ P_raw := by
        change x ∈ P₀ ↔ eA (eA.symm x) ∈ P₀; simp
      rw [h1, hEq, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨eA a, ?_⟩
        have h2 := congr_arg eA ha
        rw [RingEquiv.apply_symm_apply, map_mul] at h2
        rw [h2]; congr 1
        apply Subtype.ext; change powN2 C e he (mono2 C 0 1) = mono2 C 0 e; rw [powN2_mono2]; simp
      · rintro ⟨a, ha⟩
        refine ⟨eA.symm a, ?_⟩
        have h2 := congr_arg eA.symm ha
        rw [map_mul] at h2; rw [h2]; congr 1
        apply eA.injective; rw [RingEquiv.apply_symm_apply]
        apply Subtype.ext; change mono2 C 0 e = powN2 C e he (mono2 C 0 1); rw [powN2_mono2]; simp)
    apply hbranch P_raw hP_raw_ht hraw_nx hraw_ny b_raw
    change eA (Algebra.discr A b_raw) ∈ P₀
    rwa [← hdiscr_B]
  -- Step 4: Apply Zariski-Nagata Purity (`finite_normal_unramified_codim1_eq_self`) to `A → B'`!
  have hunram : ∀ (P : Ideal A) [P.IsPrime], P.height = 1 →
      ∀ {r : ℕ} (b : Module.Basis (Fin r) A B'), Algebra.discr A b ∉ P :=
    fun P _ hP_ht _ b =>
      tame_abhyankar_codim1_discr_not_mem htame_d b_B hbranch₀ ι_KB_L hι_KB_compat hgen_L P hP_ht b
  let : Algebra C A := (PowerSeries.C.comp PowerSeries.C).toAlgebra
  let : Algebra C B' := ((algebraMap A B').comp (algebraMap C A)).toAlgebra
  have : IsScalarTower C A B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hres_A : Function.Surjective (algebraMap C (ResidueField A)) := fun q => by
    obtain ⟨f, rfl⟩ := residue_surjective q
    refine ⟨PowerSeries.constantCoeff (PowerSeries.constantCoeff f), ?_⟩
    rw [← sub_eq_zero]
    change residue A (PowerSeries.C (PowerSeries.C (PowerSeries.constantCoeff (PowerSeries.constantCoeff f)))) -
      residue A f = 0
    rw [← map_sub]
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
      map_sub, map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, sub_self]
    exact not_isUnit_zero
  have hAB'_bij : Function.Bijective (algebraMap A B') :=
    finite_normal_unramified_codim1_eq_self hres_A hunram
  -- Step 5: `A ≃ B'` implies `K_A ≃ L_sub`, embedding `K_B` into `K_A` over `K₀` with `B ≃+* powN2InterSubring K_B_img`!
  have hKAL_bij : Function.Bijective (algebraMap K_A L_sub) := by
    refine ⟨(algebraMap K_A L_sub).injective, fun z => ?_⟩
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors B') z
    obtain ⟨a, ha⟩ := hAB'_bij.2 x
    obtain ⟨b, hb⟩ := hAB'_bij.2 s.1
    have hb0 : b ≠ 0 := fun h0 => nonZeroDivisors.ne_zero s.2 (by rw [← hb, h0, map_zero])
    refine ⟨IsLocalization.mk' K_A a ⟨b, mem_nonZeroDivisors_of_ne_zero hb0⟩, ?_⟩
    have hbs_ne0 : (s.1 : L_sub) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
    apply mul_right_cancel₀ hbs_ne0
    have hsb : (s.1 : L_sub) = algebraMap K_A L_sub (algebraMap A K_A b) := by
      rw [← hb]; exact IsScalarTower.algebraMap_apply A K_A L_sub b
    have hxa : (x : L_sub) = algebraMap K_A L_sub (algebraMap A K_A a) := by
      rw [← ha]; exact IsScalarTower.algebraMap_apply A K_A L_sub a
    have hxs' : z * (s.1 : L_sub) = (x : L_sub) := hxs
    rw [hxs', hsb, hxa, ← map_mul, IsLocalization.mk'_spec]
  let eKL : K_A ≃+* L_sub := RingEquiv.ofBijective (algebraMap K_A L_sub) hKAL_bij
  let emb : K_B →+* K_A := eKL.symm.toRingHom.comp ι_KB_L
  have hemb_K₀ : ∀ c : K₀, emb (algebraMap K₀ K_B c) = c.1 := by
    intro c
    apply eKL.injective
    change eKL (eKL.symm (ι_KB_L (algebraMap K₀ K_B c))) = algebraMap K_A L_sub c.1
    rw [RingEquiv.apply_symm_apply]
    apply Subtype.ext
    change ι_B (algebraMap K₀ K_B c) = algebraMap K_A Ω c.1
    exact hι_B_compat c
  let embAlg : K_B →ₐ[K₀] K_A := { emb with commutes' := hemb_K₀ }
  let K_B_img : IntermediateField K₀ K_A := embAlg.fieldRange
  -- Show `B ≃+* powN2InterSubring K_B_img`:
  have hB_to_A : ∀ x : B, ∃ a : A, algebraMap A K_A a = emb (algebraMap B K_B x) := by
    intro x
    have hx_int : IsIntegral A₀ x := (Algebra.IsIntegral.of_finite A₀ B).isIntegral x
    obtain ⟨f, hf_mon, hf_eval⟩ := hx_int
    have hemb_int : IsIntegral A (emb (algebraMap B K_B x)) := by
      refine ⟨f.map A₀.subtype, hf_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap A K_A).comp A₀.subtype = emb.comp ((algebraMap B K_B).comp (algebraMap A₀ B)) := by
        ext a
        have h1 : algebraMap B K_B (algebraMap A₀ B a) = algebraMap K₀ K_B (algebraMap A₀ K₀ a) := by
          change φ_A₀_KB a = φ_K₀_KB (algebraMap A₀ K₀ a)
          exact (IsLocalization.lift_eq _ a).symm
        change algebraMap A K_A a.1 = emb (algebraMap B K_B (algebraMap A₀ B a))
        rw [h1, hemb_K₀]; rfl
      rw [hcomp, ← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂, hf_eval, map_zero, map_zero]
    exact IsIntegrallyClosed.isIntegral_iff.mp hemb_int
  choose toA htoA using hB_to_A
  let φB : B →+* powN2InterSubring K_B_img :=
    { toFun := fun x => ⟨toA x, by
        change algebraMap A K_A (toA x) ∈ K_B_img
        rw [htoA x]
        exact ⟨algebraMap B K_B x, rfl⟩⟩
      map_one' := Subtype.ext (by
        change toA 1 = 1
        exact IsFractionRing.injective A K_A (by rw [htoA, map_one, map_one, map_one]))
      map_mul' := fun x y => Subtype.ext (by
        change toA (x * y) = toA x * toA y
        exact IsFractionRing.injective A K_A (by rw [htoA, map_mul, map_mul, map_mul, htoA, htoA]))
      map_zero' := Subtype.ext (by
        change toA 0 = 0
        exact IsFractionRing.injective A K_A (by rw [htoA, map_zero, map_zero, map_zero]))
      map_add' := fun x y => Subtype.ext (by
        change toA (x + y) = toA x + toA y
        exact IsFractionRing.injective A K_A (by rw [htoA, map_add, map_add, map_add, htoA, htoA])) }
  have hφB_inj : Function.Injective φB := fun x₁ x₂ h => by
    have hA : toA x₁ = toA x₂ := congr_arg Subtype.val h
    have hK : emb (algebraMap B K_B x₁) = emb (algebraMap B K_B x₂) := by rw [← htoA, ← htoA, hA]
    exact IsFractionRing.injective B K_B (emb.injective hK)
  have hφB_surj : Function.Surjective φB := by
    rintro ⟨a, ha⟩
    obtain ⟨z, hz⟩ := ha
    have ha_int_A₀ : IsIntegral A₀ a := (powN2Subring_isIntegral C e he).isIntegral a
    obtain ⟨f, hf_mon, hf_eval⟩ := ha_int_A₀
    have hz_int_B : IsIntegral B z := by
      refine ⟨f.map (algebraMap A₀ B), hf_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      apply emb.injective
      rw [map_zero, Polynomial.hom_eval₂]
      have hcomp : emb.comp ((algebraMap B K_B).comp (algebraMap A₀ B)) = (algebraMap A K_A).comp A₀.subtype := by
        ext c
        have h1 : algebraMap B K_B (algebraMap A₀ B c) = algebraMap K₀ K_B (algebraMap A₀ K₀ c) := by
          change φ_A₀_KB c = φ_K₀_KB (algebraMap A₀ K₀ c)
          exact (IsLocalization.lift_eq _ c).symm
        change emb (algebraMap B K_B (algebraMap A₀ B c)) = algebraMap A K_A c.1
        rw [h1, hemb_K₀]; rfl
      have hf_eval' : Polynomial.eval₂ A₀.subtype a f = 0 := hf_eval
      rw [hcomp, show emb z = algebraMap A K_A a from hz, ← Polynomial.hom_eval₂,
        hf_eval', map_zero]
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz_int_B
    refine ⟨x, Subtype.ext (IsFractionRing.injective A K_A ?_)⟩
    change algebraMap A K_A (toA x) = algebraMap A K_A a
    rw [htoA x, hx, hz]
  let eB : B ≃+* powN2InterSubring K_B_img := RingEquiv.ofBijective φB ⟨hφB_inj, hφB_surj⟩
  -- Step 6: Apply Diagonal Galois Classification (`invariant_subring_of_intermediateField_powN2`)!
  rcases invariant_subring_of_intermediateField_powN2 C e he hne_e K_B_img with
    hSmooth | ⟨n, q, hn2, hq1, hq_lt, hcop, hCyc⟩
  · obtain ⟨eSmooth⟩ := hSmooth
    exact Or.inl ⟨eB.trans eSmooth⟩
  · obtain ⟨eCyc⟩ := hCyc
    exact Or.inr ⟨n, q, hn2, hq1, hq_lt, hcop, ⟨eB.trans eCyc⟩⟩

end TameAbhyankarMain

end TameAbhyankar7000
