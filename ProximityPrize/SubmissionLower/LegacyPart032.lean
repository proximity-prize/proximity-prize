-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ge2
open scoped nonZeroDivisors Polynomial WithZero Pointwise
open Polynomial IsDedekindDomain Module
section Prelims
theorem k4e
    {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (p : Submodule k M) (T : M →ₗ[k] M) (hT : ∀ x ∈ p, T x ∈ p) :
    LinearMap.trace k M T =
      LinearMap.trace k p (T.restrict hT) +
      LinearMap.trace k (M ⧸ p) (p.mapQ p T (by
        intro x hx
        exact Submodule.mem_comap.mpr (hT x hx))) := by
  classical
  obtain ⟨q, hpq⟩ := Submodule.exists_isCompl p
  let e : (p × q) ≃ₗ[k] M := Submodule.prodEquivOfIsCompl p q hpq
  let eQ : q ≃ₗ[k] (M ⧸ p) :=
    LinearEquiv.ofBijective (p.mkQ.comp q.subtype) ⟨by
      intro x y hxy
      have hsub : ((x - y : q) : M) ∈ p := by
        rw [← Submodule.Quotient.mk_eq_zero]
        simpa [map_sub, sub_eq_zero] using hxy
      have hmem : ((x - y : q) : M) ∈ p ⊓ q := ⟨hsub, (x - y).2⟩
      rw [hpq.inf_eq_bot, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp (Subtype.ext hmem), by
      intro z
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective p z
      have hm : m ∈ p ⊔ q := by rw [hpq.sup_eq_top]; trivial
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hm
      refine ⟨⟨y, hy⟩, ?_⟩
      change Submodule.Quotient.mk (p := p) y = Submodule.Quotient.mk (p := p) (x + y)
      rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero p).mpr hx, zero_add]⟩
  let bp := Module.Free.chooseBasis k p
  let bq := Module.Free.chooseBasis k q
  let b : Basis (Module.Free.ChooseBasisIndex k p ⊕ Module.Free.ChooseBasisIndex k q) k M :=
    (bp.prod bq).map e
  let bQ : Basis (Module.Free.ChooseBasisIndex k q) k (M ⧸ p) := bq.map eQ
  rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.trace_eq_matrix_trace k bp,
    LinearMap.trace_eq_matrix_trace k bQ]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hb : b (Sum.inl i) = (bp i : M) := by simp [b, e]
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb]
    have heq : T (bp i : M) = e (T.restrict hT (bp i), 0) := by
      simp [e, LinearMap.restrict_apply]
    rw [heq]
    simp [b]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hb : b (Sum.inr j) = (bq j : M) := by simp [b, e]
    have hbQ : bQ j = Submodule.Quotient.mk (p := p) (bq j : M) := rfl
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb, hbQ]
    set v := e.symm (T (bq j : M))
    have hv : T (bq j : M) = (v.1 : M) + (v.2 : M) := by
      have := e.apply_symm_apply (T (bq j : M))
      simpa [v, e] using this.symm
    have h1 : b.repr (T (bq j : M)) (Sum.inr j) = bq.repr v.2 j := by
      simp [b, v]
    have h2 : p.mapQ p T (fun x hx => Submodule.mem_comap.mpr (hT x hx))
        (Submodule.Quotient.mk (p := p) (bq j : M)) = eQ v.2 := by
      rw [Submodule.mapQ_apply, hv, Submodule.Quotient.mk_add,
        (Submodule.Quotient.mk_eq_zero p).mpr v.1.2, zero_add]
      rfl
    rw [h1, h2]
    simp [bQ]
class k1z (F K : Type*) [Field F] [Field K] [Algebra F K] : Prop where
  k3x : ∀ {x : K}, IsAlgebraic F x → x ∈ Set.range (algebraMap F K)
instance k1z.of_isAlgClosed (F K : Type*) [Field F] [IsAlgClosed F]
    [Field K] [Algebra F K] : k1z F K where
  k3x {x} hx := by
    have hq : (minpoly F x).leadingCoeff = 1 := minpoly.monic hx.isIntegral
    have hdeg : (minpoly F x).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible hx.isIntegral)
    have haeval : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
    rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg, hq, map_one, one_mul, map_add,
      Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at haeval
    exact ⟨-(minpoly F x).coeff 0, by rw [map_neg, ← haeval]⟩
theorem k3o (E L : Type*) [Field E] [Field L] [Algebra E L]
    [FiniteDimensional E L] (h : ringChar E = 0 ∨ Module.finrank E L < ringChar E) :
    Algebra.IsSeparable E L := by
  rcases h with h0 | hlt
  · have : CharP E 0 := ⟨by simpa [h0] using ringChar.spec E⟩
    have : CharZero E := CharP.charP_to_charZero E
    infer_instance
  · constructor
    intro x
    have hxint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
    have hirr : Irreducible (minpoly E x) := minpoly.irreducible hxint
    have hdeg_le : (minpoly E x).natDegree ≤ Module.finrank E L := by
      have h1 : Module.finrank E (IntermediateField.adjoin E ({x} : Set L)) =
          (minpoly E x).natDegree := IntermediateField.adjoin.finrank hxint
      have h2 : Module.finrank E (IntermediateField.adjoin E ({x} : Set L)) ≤
          Module.finrank E L :=
        Submodule.finrank_le (IntermediateField.adjoin E ({x} : Set L)).toSubmodule
      omega
    have hdeg_pos : 0 < (minpoly E x).natDegree := minpoly.natDegree_pos hxint
    have hdeg_lt : (minpoly E x).natDegree < ringChar E := lt_of_le_of_lt hdeg_le hlt
    have hderiv_ne : Polynomial.derivative (minpoly E x) ≠ 0 := by
      intro h0
      have hcoeff := congr_arg (fun p => p.coeff ((minpoly E x).natDegree - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
        Nat.sub_add_cancel hdeg_pos, (minpoly.monic hxint).coeff_natDegree, one_mul] at hcoeff
      have hcast : ((minpoly E x).natDegree : E) = 0 := by
        rw [← Nat.sub_add_cancel hdeg_pos, Nat.cast_add, Nat.cast_one]
        exact hcoeff
      have hdvd : ringChar E ∣ (minpoly E x).natDegree :=
        (CharP.cast_eq_zero_iff E (ringChar E) _).mp hcast
      exact Nat.not_lt.mpr (Nat.le_of_dvd hdeg_pos hdvd) hdeg_lt
    exact (Polynomial.separable_iff_derivative_ne_zero hirr).mpr hderiv_ne
section LiftFracSep
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
lemma k3n {A E B L : Type*} [CommRing A] [IsDomain A]
    [Field E] [Algebra A E] [IsFractionRing A E]
    [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra A B] [Algebra E L] [Algebra A L] [IsScalarTower A E L] [IsScalarTower A B L]
    [Module.IsTorsionFree A B] [Algebra.IsSeparable E L] :
    Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  have H : RingHom.comp (algebraMap (FractionRing A) (FractionRing B))
      ↑(FractionRing.algEquiv A E).symm.toRingEquiv =
      RingHom.comp ↑(FractionRing.algEquiv B L).symm.toRingEquiv (algebraMap E L) := by
    apply IsLocalization.ringHom_ext A⁰
    ext a
    simp only [RingHom.coe_comp, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
      Function.comp_apply, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply A B L, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  exact Algebra.IsSeparable.of_equiv_equiv _ _ H
end LiftFracSep
end Prelims
section FunctionFieldRings
noncomputable def k2S (F : Type*) [Field F] : Valuation (RatFunc F) ℤᵐ⁰ :=
  @RatFunc.inftyValuation F _ (Classical.decEq _)
lemma k2Z {F : Type*} [Field F] {r : RatFunc F} (hr : r ≠ 0) :
    k2S F r = WithZero.exp r.intDegree := by
  let _ := Classical.decEq (RatFunc F)
  exact RatFunc.inftyValuation_of_ne_zero F hr
lemma k2V {F : Type*} [Field F] :
    k2S F (RatFunc.X : RatFunc F) = WithZero.exp 1 := by
  let _ := Classical.decEq (RatFunc F)
  exact RatFunc.inftyValuation.X F
lemma k2W {F : Type*} [Field F] :
    k2S F ((RatFunc.X : RatFunc F)⁻¹) = WithZero.exp (-1) := by
  rw [map_inv₀, k2V, ← WithZero.exp_neg]
lemma k2T {F : Type*} [Field F] {c : F} (hc : c ≠ 0) :
    k2S F (RatFunc.C c) = 1 := by
  let _ := Classical.decEq (RatFunc F)
  exact RatFunc.inftyValuation.C F hc
lemma k2U {F : Type*} [Field F] (c : F) :
    k2S F (RatFunc.C c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [k2T hc]
lemma k20 {F : Type*} [Field F] {p : F[X]} (hp : p ≠ 0) :
    k2S F (algebraMap F[X] (RatFunc F) p) = WithZero.exp (p.natDegree : ℤ) := by
  let _ := Classical.decEq (RatFunc F)
  exact RatFunc.inftyValuation.polynomial F hp
noncomputable abbrev k1y (F : Type*) [Field F] : ValuationSubring (RatFunc F) :=
  (k2S F).valuationSubring
lemma k2k (n : ℤ) : (WithZero.exp (1 : ℤ)) ^ n = WithZero.exp n := by
  rw [← WithZero.exp_zsmul]
  simp
instance k2Y (F : Type*) [Field F] :
    Nontrivial (k2S F).valueGroup := by
  have h1 : (1 : (ℤᵐ⁰)ˣ) ∈ (k2S F).valueGroup := one_mem _
  have h2 : Units.mk0 (WithZero.exp (1 : ℤ)) WithZero.coe_ne_zero ∈ (k2S F).valueGroup := by
    rw [MonoidWithZeroHom.mem_valueGroup_iff_of_comm]
    refine ⟨1, by simp, RatFunc.X, ?_⟩
    simp [k2V]
    rfl
  refine ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, ?_⟩⟩
  intro h
  have hval : (1 : ℤᵐ⁰) = WithZero.exp (1 : ℤ) := by
    have h' := congr_arg (fun x : (k2S F).valueGroup => (x.1 : ℤᵐ⁰)) h
    exact h'
  rw [← WithZero.exp_zero, WithZero.exp_inj] at hval
  omega
instance k2X (F : Type*) [Field F] :
    IsCyclic (k2S F).valueGroup := by
  have : IsCyclic (ℤᵐ⁰)ˣ :=
    isCyclic_of_surjective WithZero.unitsWithZeroEquiv.symm.toMonoidHom
      WithZero.unitsWithZeroEquiv.symm.surjective
  infer_instance
instance k2Q (F : Type*) [Field F] :
    IsDiscreteValuationRing (k1y F) := by
  change IsDiscreteValuationRing (k2S F).valuationSubring
  infer_instance
noncomputable instance k2O (F : Type*) [Field F] : Algebra F (k1y F) :=
  ((algebraMap F (RatFunc F)).codRestrict (k1y F).toSubring fun c => by
    change k2S F (RatFunc.C c) ≤ 1
    exact k2U c).toAlgebra
instance k2R (F : Type*) [Field F] :
    IsScalarTower F (k1y F) (RatFunc F) :=
  ⟨fun c x y => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    rfl⟩
noncomputable def k2K (F : Type*) [Field F] :
    HeightOneSpectrum (k1y F) :=
  IsDiscreteValuationRing.maximalIdeal (k1y F)
noncomputable def k39 (F : Type*) [Field F] : k1y F :=
  ⟨(RatFunc.X : RatFunc F)⁻¹, by
    change k2S F ((RatFunc.X : RatFunc F)⁻¹) ≤ 1
    rw [k2W, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega⟩
lemma k2L (F : Type*) [Field F] :
    (k2K F).valuation (RatFunc F) = k2S F := by
  have heq : ((k2K F).valuation (RatFunc F)).IsEquiv (k2S F) := by
    have h1 := IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv (k1y F)
    have h2 : (k1y F).valuation.IsEquiv (k2S F) :=
      (Valuation.isEquiv_iff_valuationSubring _ _).mpr
        (ValuationSubring.valuationSubring_valuation (k1y F))
    exact h1.trans h2
  have hlt_iff : ∀ r : RatFunc F,
      (k2K F).valuation (RatFunc F) r < 1 ↔ k2S F r < 1 :=
    fun r => Valuation.isEquiv_iff_val_lt_one.mp heq
  have ht_val : (k2K F).valuation (RatFunc F) (RatFunc.X : RatFunc F)⁻¹ =
      WithZero.exp (-1) := by
    have hmem : k39 F ∈ (k2K F).asIdeal := by
      rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem,
        ← HeightOneSpectrum.valuation_of_algebraMap (K := RatFunc F)]
      change (k2K F).valuation (RatFunc F) ((RatFunc.X : RatFunc F)⁻¹) < 1
      rw [hlt_iff, k2W, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hnot : k39 F ∉ (k2K F).asIdeal ^ 2 := by
      intro h2
      have hv : (k2K F).valuation (RatFunc F) ((RatFunc.X : RatFunc F)⁻¹) ≤
          WithZero.exp (-2) := by
        rw [show ((RatFunc.X : RatFunc F)⁻¹) =
              algebraMap (k1y F) (RatFunc F) (k39 F) from rfl,
          HeightOneSpectrum.valuation_of_algebraMap]
        exact (HeightOneSpectrum.intValuation_le_pow_iff_mem _ _ 2).mpr h2
      obtain ⟨π, hπ⟩ := (k2K F).valuation_exists_uniformizer (RatFunc F)
      have hπ_lt : (k2K F).valuation (RatFunc F) π < 1 := by
        rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      have hπ_inf : k2S F π < 1 := (hlt_iff π).mp hπ_lt
      have hπ_ne : π ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hπ
        exact WithZero.zero_ne_coe hπ
      rw [k2Z hπ_ne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hπ_inf
      have hπ_le : k2S F π ≤ k2S F ((RatFunc.X : RatFunc F)⁻¹) := by
        rw [k2Z hπ_ne, k2W, WithZero.exp_le_exp]; omega
      have hπ_le' : (k2K F).valuation (RatFunc F) π ≤
          (k2K F).valuation (RatFunc F) ((RatFunc.X : RatFunc F)⁻¹) :=
        (heq _ _).mpr hπ_le
      have hcontr : WithZero.exp (-1 : ℤ) ≤ WithZero.exp (-2 : ℤ) :=
        hπ ▸ hπ_le'.trans hv
      rw [WithZero.exp_le_exp] at hcontr
      omega
    have hle1 : (k2K F).valuation (RatFunc F) ((RatFunc.X : RatFunc F)⁻¹) ≤
        WithZero.exp (-1) := by
      rw [show ((RatFunc.X : RatFunc F)⁻¹) =
            algebraMap (k1y F) (RatFunc F) (k39 F) from rfl,
        HeightOneSpectrum.valuation_of_algebraMap]
      exact (HeightOneSpectrum.intValuation_le_pow_iff_mem _ _ 1).mpr (by simpa using hmem)
    have hgt2 : WithZero.exp (-2 : ℤ) <
        (k2K F).valuation (RatFunc F) ((RatFunc.X : RatFunc F)⁻¹) := by
      by_contra hle2
      push Not at hle2
      apply hnot
      rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem,
        ← HeightOneSpectrum.valuation_of_algebraMap (K := RatFunc F)]
      exact hle2
    have hne : (k2K F).valuation (RatFunc F) ((RatFunc.X : RatFunc F)⁻¹) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (inv_ne_zero RatFunc.X_ne_zero)
    set k := WithZero.log ((k2K F).valuation (RatFunc F) ((RatFunc.X : RatFunc F)⁻¹))
    have hk : (k2K F).valuation (RatFunc F) ((RatFunc.X : RatFunc F)⁻¹) =
        WithZero.exp k := (WithZero.exp_log hne).symm
    rw [hk, WithZero.exp_le_exp] at hle1
    rw [hk, WithZero.exp_lt_exp] at hgt2
    have : k = -1 := by omega
    rw [hk, this]
  ext r
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hdeg := k2Z hr
    have hunit : k2S F (r * (RatFunc.X : RatFunc F) ^ (-r.intDegree)) = 1 := by
      rw [map_mul, map_zpow₀, hdeg, k2V, k2k, ← WithZero.exp_add,
        add_neg_cancel, WithZero.exp_zero]
    have hunit' : (k2K F).valuation (RatFunc F)
        (r * (RatFunc.X : RatFunc F) ^ (-r.intDegree)) = 1 := by
      have h1 : k2S F (r * (RatFunc.X : RatFunc F) ^ (-r.intDegree)) ≤ k2S F 1 := by
        rw [hunit, map_one]
      have h2 : k2S F 1 ≤ k2S F (r * (RatFunc.X : RatFunc F) ^ (-r.intDegree)) := by
        rw [hunit, map_one]
      exact le_antisymm (by simpa using (heq _ _).mpr h1) (by simpa using (heq _ _).mpr h2)
    have hX : (k2K F).valuation (RatFunc F) (RatFunc.X : RatFunc F) = WithZero.exp 1 := by
      have := congr_arg Inv.inv ht_val
      simpa [map_inv₀, ← WithZero.exp_neg] using this
    rw [map_mul, map_zpow₀, hX, k2k] at hunit'
    rw [hdeg]
    have hmul := congr_arg (· * WithZero.exp r.intDegree) hunit'
    simpa [mul_assoc, ← WithZero.exp_add] using hmul
lemma k2v (F : Type*) [Field F] :
    Module.finrank F (k1y F ⧸ (k2K F).asIdeal) = 1 := by
  have : (k2K F).asIdeal.IsMaximal :=
    IsLocalRing.maximalIdeal.isMaximal (k1y F)
  let : Field (k1y F ⧸ (k2K F).asIdeal) :=
    Ideal.Quotient.field (k2K F).asIdeal
  have hbij : Function.Bijective (algebraMap F (k1y F ⧸ (k2K F).asIdeal)) := by
    refine ⟨(algebraMap F _).injective, ?_⟩
    intro q
    obtain ⟨⟨r, hr⟩, rfl⟩ := Ideal.Quotient.mk_surjective q
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨0, by simp; rfl⟩
    · induction r using RatFunc.induction_on with
      | f p s hs =>
        have hp0 : p ≠ 0 := by intro h0; apply hr0; simp [h0]
        have hdeg_le : p.natDegree ≤ s.natDegree := by
          change k2S F (algebraMap F[X] (RatFunc F) p /
            algebraMap F[X] (RatFunc F) s) ≤ 1 at hr
          rw [map_div₀, k20 hp0, k20 hs,
            ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp] at hr
          omega
        refine ⟨p.coeff s.natDegree / s.leadingCoeff, ?_⟩
        rw [IsScalarTower.algebraMap_apply F (k1y F)
            (k1y F ⧸ (k2K F).asIdeal),
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
        rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem,
          ← HeightOneSpectrum.valuation_of_algebraMap (K := RatFunc F),
          k2L]
        change k2S F (RatFunc.C (p.coeff s.natDegree / s.leadingCoeff) -
          algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) s) < 1
        set c := p.coeff s.natDegree / s.leadingCoeff
        set num : F[X] := Polynomial.C c * s - p
        have hdiff : RatFunc.C c - algebraMap F[X] (RatFunc F) p /
            algebraMap F[X] (RatFunc F) s =
            algebraMap F[X] (RatFunc F) num / algebraMap F[X] (RatFunc F) s := by
          have hs' : algebraMap F[X] (RatFunc F) s ≠ 0 := by simpa using hs
          rw [eq_div_iff hs', sub_mul, div_mul_cancel₀ _ hs']
          simp [num, RatFunc.algebraMap_C]
        rw [hdiff]
        rcases eq_or_ne num 0 with ad4 | ad4
        · simp [ad4]
        · rw [map_div₀, k20 ad4, k20 hs,
            ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
          have hle_deg : num.natDegree ≤ s.natDegree := by
            calc num.natDegree ≤ max (Polynomial.C c * s).natDegree p.natDegree :=
                  Polynomial.natDegree_sub_le _ _
              _ ≤ max s.natDegree s.natDegree :=
                  max_le_max (Polynomial.natDegree_C_mul_le c s) hdeg_le
              _ = s.natDegree := max_self _
          have hlt : num.natDegree < s.natDegree := by
            refine lt_of_le_of_ne hle_deg ?_
            intro heq
            have hcoeff_ne : num.coeff s.natDegree ≠ 0 := by
              rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr ad4
            apply hcoeff_ne
            simp only [num, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c,
              Polynomial.coeff_natDegree, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hs),
              sub_self]
          omega
  let e : F ≃ₗ[F] (k1y F ⧸ (k2K F).asIdeal) :=
    (AlgEquiv.ofBijective (Algebra.ofId F _) hbij).toLinearEquiv
  rw [← e.finrank_eq, Module.finrank_self]
lemma k2P (F : Type*) [Field F] (p : HeightOneSpectrum (k1y F)) :
    p = k2K F := by
  ext1
  have hmax : p.asIdeal.IsMaximal := p.isMaximal
  exact IsLocalRing.eq_maximalIdeal hmax
end FunctionFieldRings
section PlacesAndProductFormula
variable (F K : Type*) [Field F] [Field K]
  [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
  [Algebra F[X] K] [IsScalarTower F[X] (RatFunc F) K] [IsScalarTower F F[X] K]
  [Algebra (k1y F) K] [IsScalarTower (k1y F) (RatFunc F) K]
  [IsScalarTower F (k1y F) K]
noncomputable abbrev gfb : Type _ := integralClosure F[X] K
noncomputable abbrev k1A : Type _ := integralClosure (k1y F) K
noncomputable instance k21 : Algebra F (gfb F K) :=
  Algebra.compHom (gfb F K) (algebraMap F F[X])
instance k3a : IsScalarTower F F[X] (gfb F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance k3b : IsScalarTower F (gfb F K) K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap F K c =
      algebraMap (gfb F K) K (algebraMap F[X] (gfb F K) (algebraMap F F[X] c))
    rw [← IsScalarTower.algebraMap_apply F[X] (gfb F K) K,
      ← IsScalarTower.algebraMap_apply F F[X] K]
noncomputable instance k22 : Algebra F (k1A F K) :=
  Algebra.compHom (k1A F K) (algebraMap F (k1y F))
instance k29 : IsScalarTower F (k1y F) (k1A F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance k3c : IsScalarTower F (k1A F K) K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap F K c =
      algebraMap (k1A F K) K (algebraMap (k1y F) (k1A F K) (algebraMap F (k1y F) c))
    rw [← IsScalarTower.algebraMap_apply (k1y F) (k1A F K) K,
      ← IsScalarTower.algebraMap_apply F (k1y F) K]
section FiniteSeparable
variable [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K]
instance k25 : IsFractionRing (gfb F K) K :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc F) K
instance k27 : IsIntegrallyClosed (gfb F K) :=
  integralClosure.isIntegrallyClosedOfFiniteExtension (RatFunc F)
instance k23 : IsDedekindDomain (gfb F K) :=
  IsIntegralClosure.isDedekindDomain F[X] (RatFunc F) K (gfb F K)
instance k3h : Module.Finite F[X] (gfb F K) :=
  IsIntegralClosure.finite F[X] (RatFunc F) K (gfb F K)
instance k3g : Module.IsTorsionFree F[X] K :=
  Module.IsTorsionFree.trans_faithfulSMul F[X] (RatFunc F) K
instance k3d : Module.IsTorsionFree (k1y F) K :=
  Module.IsTorsionFree.trans_faithfulSMul (k1y F) (RatFunc F) K
instance k3e : Module.IsTorsionFree F[X] (gfb F K) :=
  IsIntegralClosure.isTorsionFree F[X] K
instance k3j : Module.Free F[X] (gfb F K) :=
  IsIntegralClosure.module_free F[X] (RatFunc F) K (gfb F K)
instance k26 : IsFractionRing (k1A F K) K :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc F) K
instance k28 : IsIntegrallyClosed (k1A F K) :=
  integralClosure.isIntegrallyClosedOfFiniteExtension (RatFunc F)
instance k24 : IsDedekindDomain (k1A F K) :=
  IsIntegralClosure.isDedekindDomain (k1y F) (RatFunc F) K (k1A F K)
instance k3i : Module.Finite (k1y F) (k1A F K) :=
  IsIntegralClosure.finite (k1y F) (RatFunc F) K (k1A F K)
instance k3f : Module.IsTorsionFree (k1y F) (k1A F K) :=
  IsIntegralClosure.isTorsionFree (k1y F) K
instance k3k : Module.Free (k1y F) (k1A F K) :=
  IsIntegralClosure.module_free (k1y F) (RatFunc F) K (k1A F K)
lemma k2t : Module.finrank F[X] (gfb F K) = Module.finrank (RatFunc F) K :=
  IsIntegralClosure.rank F[X] (RatFunc F) K (gfb F K)
lemma k2u : Module.finrank (k1y F) (k1A F K) = Module.finrank (RatFunc F) K :=
  IsIntegralClosure.rank (k1y F) (RatFunc F) K (k1A F K)
lemma k2M (w : HeightOneSpectrum (k1A F K)) :
    w.asIdeal.LiesOver (k2K F).asIdeal := by
  have hunder_ne : w.asIdeal.under (k1y F) ≠ ⊥ := by
    intro hbot
    have : Algebra.IsIntegral (k1y F) (k1A F K) :=
      IsIntegralClosure.isIntegral_algebra (k1y F) K
    exact w.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
  have hprime : (w.asIdeal.under (k1y F)).IsPrime := inferInstance
  let p : HeightOneSpectrum (k1y F) := ⟨w.asIdeal.under (k1y F), hprime, hunder_ne⟩
  have hp : p = k2K F := k2P F p
  have heq : w.asIdeal.under (k1y F) = (k2K F).asIdeal :=
    congr_arg HeightOneSpectrum.asIdeal hp
  exact ⟨heq.symm⟩
instance k2q : Finite (HeightOneSpectrum (k1A F K)) := by
  have hmap_ne : (k2K F).asIdeal.map (algebraMap (k1y F) (k1A F K)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (k2K F).ne_bot
  let S := (UniqueFactorizationMonoid.normalizedFactors
    ((k2K F).asIdeal.map (algebraMap (k1y F) (k1A F K)))).toFinset
  refine Finite.of_injective (f := fun w : HeightOneSpectrum (k1A F K) =>
    (⟨w.asIdeal, ?_⟩ : S)) ?_
  · simp only [S, Multiset.mem_toFinset]
    have hle : (k2K F).asIdeal.map (algebraMap (k1y F) (k1A F K)) ≤ w.asIdeal := by
      have := k2M F K w
      exact Ideal.map_le_iff_le_comap.mpr (Ideal.LiesOver.over (p := (k2K F).asIdeal)).le
    exact (Ideal.mem_normalizedFactors_iff hmap_ne).mpr ⟨w.isPrime, hle⟩
  · intro w₁ w₂ h
    exact HeightOneSpectrum.ext (congr_arg Subtype.val h)
abbrev Place := HeightOneSpectrum (gfb F K) ⊕ HeightOneSpectrum (k1A F K)
noncomputable def Place.val (P : Place F K) : Valuation K ℤᵐ⁰ :=
  match P with
  | Sum.inl v => v.valuation K
  | Sum.inr w => w.valuation K
open scoped Classical in
noncomputable def Place.ord (P : Place F K) (f : K) : ℤ :=
  if f = 0 then 0 else -WithZero.log (Place.val F K P f)
lemma Place.ggk (P : Place F K) {f : K} (hf : f ≠ 0) :
    Place.val F K P f = WithZero.exp (-Place.ord F K P f) := by
  simp only [Place.ord, ite_eq_right hf, neg_neg]
  have hne : Place.val F K P f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
  exact (WithZero.exp_log hne).symm
lemma Place.k4j (P : Place F K) {f : K} (hf : f ≠ 0) (n : ℤ) :
    Place.val F K P f ≤ WithZero.exp n ↔ -n ≤ Place.ord F K P f := by
  rw [Place.ggk F K P hf, WithZero.exp_le_exp]
  omega
lemma Place.ord_mul (P : Place F K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    Place.ord F K P (f * g) = Place.ord F K P f + Place.ord F K P g := by
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have h1 := Place.ggk F K P hfg
  rw [map_mul, Place.ggk F K P hf, Place.ggk F K P hg,
    ← WithZero.exp_add, WithZero.exp_inj] at h1
  omega
lemma Place.ord_one (P : Place F K) : Place.ord F K P 1 = 0 := by
  simp [Place.ord]
lemma Place.ord_inv (P : Place F K) {f : K} (hf : f ≠ 0) :
    Place.ord F K P f⁻¹ = -Place.ord F K P f := by
  have h := Place.ord_mul F K P hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, Place.ord_one] at h
  omega
lemma Place.ord_div (P : Place F K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    Place.ord F K P (f / g) = Place.ord F K P f - Place.ord F K P g := by
  rw [div_eq_mul_inv, Place.ord_mul F K P hf (inv_ne_zero hg), Place.ord_inv F K P hg]
  ring
lemma Place.k4h (P : Place F K) {c : F} (hc : c ≠ 0) :
    Place.val F K P (algebraMap F K c) = 1 := by
  cases P with
  | inl v =>
    change v.valuation K (algebraMap F K c) = 1
    rw [IsScalarTower.algebraMap_apply F (gfb F K) K]
    have hunit : IsUnit (algebraMap F (gfb F K) c) :=
      (IsUnit.mk0 c hc).map (algebraMap F (gfb F K))
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact fun hmem => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
  | inr w =>
    change w.valuation K (algebraMap F K c) = 1
    rw [IsScalarTower.algebraMap_apply F (k1A F K) K]
    have hunit : IsUnit (algebraMap F (k1A F K) c) :=
      (IsUnit.mk0 c hc).map (algebraMap F (k1A F K))
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact fun hmem => w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
lemma Place.k4k (P : Place F K) (c : F) (f : K) :
    Place.val F K P (c • f) ≤ Place.val F K P f := by
  rw [Algebra.smul_def, map_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Place.k4h F K P hc, one_mul]
lemma Place.k2j (P : Place F K) :
    ∃ π : K, π ≠ 0 ∧ Place.val F K P π = WithZero.exp (-1) := by
  cases P with
  | inl v =>
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
    refine ⟨π, ?_, hπ⟩
    intro h0; rw [h0, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
  | inr w =>
    obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
    refine ⟨π, ?_, hπ⟩
    intro h0; rw [h0, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
lemma Place.finite_support (f : K) (hf : f ≠ 0) :
    {P : Place F K | Place.ord F K P f ≠ 0}.Finite := by
  have hfin_poles : {v : HeightOneSpectrum (gfb F K) | 1 < v.valuation K f}.Finite :=
    HeightOneSpectrum.Support.finite (gfb F K) f
  have hfin_zeros : {v : HeightOneSpectrum (gfb F K) | 1 < v.valuation K f⁻¹}.Finite :=
    HeightOneSpectrum.Support.finite (gfb F K) f⁻¹
  have hfin : {v : HeightOneSpectrum (gfb F K) | Place.ord F K (Sum.inl v) f ≠ 0}.Finite := by
    refine (hfin_poles.union hfin_zeros).subset fun v hv => ?_
    simp only [Set.mem_ofPred_eq, Place.ord, ite_eq_right hf, ne_eq, neg_eq_zero] at hv
    have hvne : v.valuation K f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
    have hne1 : v.valuation K f ≠ 1 := by
      intro h1; apply hv; change WithZero.log (v.valuation K f) = 0; rw [h1]; exact WithZero.log_one
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · right
      change 1 < v.valuation K f⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr hvne)).mpr hlt
    · left; exact hgt
  have hinf : {w : HeightOneSpectrum (k1A F K) | Place.ord F K (Sum.inr w) f ≠ 0}.Finite :=
    Set.toFinite _
  exact (hfin.image Sum.inl).union (hinf.image Sum.inr) |>.subset fun P hP => by
    cases P with
    | inl v => exact Or.inl ⟨v, hP, rfl⟩
    | inr w => exact Or.inr ⟨w, hP, rfl⟩
noncomputable def Place.deg (P : Place F K) : ℕ :=
  match P with
  | Sum.inl v => Module.finrank F (gfb F K ⧸ v.asIdeal)
  | Sum.inr w => Module.finrank F (k1A F K ⧸ w.asIdeal)
lemma k2w {p : F[X]} (hp : Irreducible p) :
    Module.finrank F (F[X] ⧸ Ideal.span ({p} : Set F[X])) = p.natDegree := by
  let : (Ideal.span ({p} : Set F[X])).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  let : Field (F[X] ⧸ Ideal.span ({p} : Set F[X])) := Ideal.Quotient.field _
  let pb := AdjoinRoot.powerBasis hp.ne_zero
  change Module.finrank F (AdjoinRoot p) = p.natDegree
  rw [pb.finrank]
  rfl
lemma k2m (p : HeightOneSpectrum F[X]) :
    FiniteDimensional F (F[X] ⧸ p.asIdeal) := by
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal p.asIdeal
  have hg' : p.asIdeal = Ideal.span ({g} : Set F[X]) := by
    simpa [Ideal.submodule_span_eq] using hg
  have hg0 : g ≠ 0 := by
    intro h0; apply p.ne_bot; rw [hg', h0, Ideal.span_singleton_zero]
  have hirr : Irreducible g := by
    have hprime : Prime g := by
      rw [← Ideal.span_singleton_prime hg0, ← hg']; exact p.isPrime
    exact hprime.irreducible
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have : FiniteDimensional F (AdjoinRoot g) := pb.finite
  let e : AdjoinRoot g ≃ₗ[F] (F[X] ⧸ p.asIdeal) :=
    (Ideal.quotientEquivAlgOfEq F hg'.symm).toLinearEquiv
  exact Module.Finite.equiv e
lemma k2x {A B : Type*} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] [Algebra A B] [IsScalarTower F A B]
    [Module.Finite A B] (p : Ideal A) (P : Ideal B)
    [p.IsMaximal] [P.IsMaximal] [P.LiesOver p] [FiniteDimensional F (A ⧸ p)] :
    FiniteDimensional F (B ⧸ P) ∧
      Module.finrank F (B ⧸ P) = Module.finrank F (A ⧸ p) * P.inertiaDeg A := by
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let : Field (B ⧸ P) := Ideal.Quotient.field P
  let : Algebra (A ⧸ p) (B ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.LiesOver.over (p := p)).le
  have : IsScalarTower A (A ⧸ p) (B ⧸ P) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F (A ⧸ p) (B ⧸ P) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply F A (A ⧸ p),
        ← IsScalarTower.algebraMap_apply A (A ⧸ p) (B ⧸ P),
        ← IsScalarTower.algebraMap_apply F A (B ⧸ P)]
  have : Module.Finite (A ⧸ p) (B ⧸ P) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ P)
  have : FiniteDimensional F (B ⧸ P) := Module.Finite.trans (A ⧸ p) (B ⧸ P)
  refine ⟨inferInstance, ?_⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal p P, Module.finrank_mul_finrank F (A ⧸ p) (B ⧸ P)]
lemma Place.k2n (P : Place F K) :
    match P with
    | Sum.inl v => FiniteDimensional F (gfb F K ⧸ v.asIdeal)
    | Sum.inr w => FiniteDimensional F (k1A F K ⧸ w.asIdeal) := by
  cases P with
  | inl v =>
    have : v.asIdeal.IsMaximal := v.isMaximal
    have hp_ne : v.asIdeal.under F[X] ≠ ⊥ := by
      intro hbot
      have : Algebra.IsIntegral F[X] (gfb F K) :=
        IsIntegralClosure.isIntegral_algebra F[X] K
      exact v.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
    let p : HeightOneSpectrum F[X] := ⟨v.asIdeal.under F[X], inferInstance, hp_ne⟩
    have : p.asIdeal.IsMaximal := p.isMaximal
    have : v.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
    have := k2m F p
    exact (k2x F p.asIdeal v.asIdeal).1
  | inr w =>
    have : w.asIdeal.IsMaximal := w.isMaximal
    have : (k2K F).asIdeal.IsMaximal := (k2K F).isMaximal
    have := k2M F K w
    have : FiniteDimensional F (k1y F ⧸ (k2K F).asIdeal) :=
      Module.finite_of_finrank_pos (by rw [k2v]; omega)
    exact (k2x F (k2K F).asIdeal w.asIdeal).1
lemma Place.deg_pos (P : Place F K) : 0 < Place.deg F K P := by
  have hfd := Place.k2n F K P
  cases P with
  | inl v =>
    have : FiniteDimensional F (gfb F K ⧸ v.asIdeal) := hfd
    have : Nontrivial (gfb F K ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr v.isPrime.ne_top
    exact Module.finrank_pos
  | inr w =>
    have : FiniteDimensional F (k1A F K ⧸ w.asIdeal) := hfd
    have : Nontrivial (k1A F K ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr w.isPrime.ne_top
    exact Module.finrank_pos
lemma Place.k1U (w : HeightOneSpectrum (k1A F K)) :
    Place.deg F K (Sum.inr w) = w.asIdeal.inertiaDeg (k1y F) := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : (k2K F).asIdeal.IsMaximal := (k2K F).isMaximal
  have := k2M F K w
  have : FiniteDimensional F (k1y F ⧸ (k2K F).asIdeal) :=
    Module.finite_of_finrank_pos (by rw [k2v]; omega)
  have h := (k2x F (k2K F).asIdeal w.asIdeal).2
  rw [k2v, one_mul] at h
  exact h
lemma Place.k1T [IsAlgClosed F] (P : Place F K) :
    Place.deg F K P = 1 := by
  have hfd := Place.k2n F K P
  cases P with
  | inl v =>
    have : v.asIdeal.IsMaximal := v.isMaximal
    let : Field (gfb F K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : FiniteDimensional F (gfb F K ⧸ v.asIdeal) := hfd
    have hbij : Function.Bijective (algebraMap F (gfb F K ⧸ v.asIdeal)) :=
      ⟨(algebraMap F _).injective, fun x =>
        k1z.k3x (Algebra.IsAlgebraic.isAlgebraic x)⟩
    let e : F ≃ₗ[F] (gfb F K ⧸ v.asIdeal) :=
      (AlgEquiv.ofBijective (Algebra.ofId F _) hbij).toLinearEquiv
    exact (e.finrank_eq.symm.trans (Module.finrank_self F))
  | inr w =>
    have : w.asIdeal.IsMaximal := w.isMaximal
    let : Field (k1A F K ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have : FiniteDimensional F (k1A F K ⧸ w.asIdeal) := hfd
    have hbij : Function.Bijective (algebraMap F (k1A F K ⧸ w.asIdeal)) :=
      ⟨(algebraMap F _).injective, fun x =>
        k1z.k3x (Algebra.IsAlgebraic.isAlgebraic x)⟩
    let e : F ≃ₗ[F] (k1A F K ⧸ w.asIdeal) :=
      (AlgEquiv.ofBijective (Algebra.ofId F _) hbij).toLinearEquiv
    exact (e.finrank_eq.symm.trans (Module.finrank_self F))
noncomputable def k2A {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra F R]
    (I : Ideal R) : ℕ :=
  ((UniqueFactorizationMonoid.normalizedFactors I).map
    (fun Q => Module.finrank F (R ⧸ Q))).sum
lemma k2I {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra F R] :
    k2A F (⊤ : Ideal R) = 0 := by
  simp [k2A, ← Ideal.one_eq_top]
lemma k2B {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra F R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    k2A F (I * J) = k2A F I + k2A F J := by
  classical
  have hI0 : I ≠ 0 := hI
  have hJ0 : J ≠ 0 := hJ
  have hfac := UniqueFactorizationMonoid.normalizedFactors_mul hI0 hJ0
  simp only [k2A, hfac, Multiset.map_add, Multiset.sum_add]
lemma k2C {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra F R]
    {I : Ideal R} (hI : I ≠ ⊥) (n : ℕ) :
    k2A F (I ^ n) = n * k2A F I := by
  induction n with
  | zero => simp [k2I]
  | succ n ih =>
    rw [pow_succ, k2B F (pow_ne_zero n hI) hI, ih]
    ring
lemma k2D {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra F R]
    {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    k2A F P = Module.finrank F (R ⧸ P) := by
  have hirr : Irreducible P := (Ideal.prime_of_isPrime hP0 hP).irreducible
  simp only [k2A, UniqueFactorizationMonoid.normalizedFactors_irreducible hirr,
    normalize_eq, Multiset.map_singleton, Multiset.sum_singleton]
lemma k2E {A E B L : Type*} [CommRing A] [IsDedekindDomain A]
    [Field E] [Algebra A E] [IsFractionRing A E]
    [CommRing B] [IsDedekindDomain B]
    [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra F A] [Algebra F B] [Algebra A B] [IsScalarTower F A B]
    [Algebra E L] [Algebra A L] [IsScalarTower A E L] [IsScalarTower A B L]
    [Module.Finite A B] [Module.IsTorsionFree A B] [Algebra.IsSeparable E L]
    (hfinA : ∀ p : HeightOneSpectrum A, FiniteDimensional F (A ⧸ p.asIdeal))
    {I : Ideal B} (hI : I ≠ ⊥) :
    k2A F (Ideal.relNorm A I) = k2A F I := by
  let _ : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
  have _ : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    k3n (A := A) (E := E) (B := B) (L := L)
  have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
    Ideal.prod_normalizedFactors_eq_self hI
  rw [← hprod]
  refine Multiset.prod_induction
    (fun J : Ideal B => J ≠ ⊥ → k2A F (Ideal.relNorm A J) = k2A F J)
    _ (fun J₁ J₂ h₁ h₂ hJ => ?_) (fun _ => by simp [k2I]) (fun Q hQ _ => ?_)
    (by rwa [hprod])
  · have hJ₁ : J₁ ≠ ⊥ := fun h0 => hJ (by rw [h0, Ideal.bot_mul])
    have hJ₂ : J₂ ≠ ⊥ := fun h0 => hJ (by rw [h0, Ideal.mul_bot])
    rw [map_mul, k2B F (Ideal.relNorm_eq_bot_iff.not.mpr hJ₁)
        (Ideal.relNorm_eq_bot_iff.not.mpr hJ₂),
      k2B F hJ₁ hJ₂, h₁ hJ₁, h₂ hJ₂]
  · have hQ0 : Q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ
    have hQp : Q.IsPrime := ((Ideal.mem_normalizedFactors_iff hI).mp hQ).1
    have : Q.IsPrime := hQp
    have : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ0 hQp
    have hp0 : Q.under A ≠ ⊥ := by
      intro hbot
      exact hQ0 (Ideal.eq_bot_of_under_eq_bot hbot)
    let p : HeightOneSpectrum A := ⟨Q.under A, inferInstance, hp0⟩
    have : p.asIdeal.IsMaximal := p.isMaximal
    have : Q.LiesOver p.asIdeal := ⟨rfl⟩
    have := hfinA p
    rw [Ideal.relNorm_eq_pow_of_isMaximal Q p.asIdeal, k2C F hp0,
      k2D F p.isPrime hp0, k2D F hQp hQ0,
      (k2x F p.asIdeal Q).2, mul_comm]
lemma k2H {p : F[X]} (hp : p ≠ 0) :
    k2A F (Ideal.span ({p} : Set F[X])) = p.natDegree := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hp
  | h₂ u hu =>
    rw [Ideal.span_singleton_eq_top.mpr hu, k2I]
    exact (Polynomial.natDegree_eq_zero_of_isUnit hu).symm
  | h₃ a q ha hq ih =>
    have hq0 : q ≠ 0 := hq.ne_zero
    rw [← Ideal.span_singleton_mul_span_singleton,
      k2B F (by simp [hq0]) (by simp [ha]),
      ih ha, Polynomial.natDegree_mul hq0 ha]
    have hP : (Ideal.span ({q} : Set F[X])).IsPrime :=
      (Ideal.span_singleton_prime hq0).mpr hq
    rw [k2D F hP (by simp [hq0]),
      k2w F hq.irreducible]
lemma k2G {r : k1y F} (hr : r ≠ 0) :
    (k2A F (Ideal.span ({r} : Set (k1y F))) : ℤ) = -(r.1 : RatFunc F).intDegree := by
  have hr0 : (r.1 : RatFunc F) ≠ 0 := by
    intro h0; exact hr (Subtype.ext h0)
  have hval := k2Z hr0
  have hval_le : k2S F r.1 ≤ 1 := r.2
  rw [hval, ← WithZero.exp_zero, WithZero.exp_le_exp] at hval_le
  set n : ℕ := (-(r.1 : RatFunc F).intDegree).toNat
  have hn : (n : ℤ) = -(r.1 : RatFunc F).intDegree := Int.toNat_of_nonneg (by omega)
  have hval_eq : (k2K F).intValuation r = WithZero.exp (-(n : ℤ)) := by
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := RatFunc F),
      k2L]
    change k2S F r.1 = WithZero.exp (-(n : ℤ))
    rw [hval, hn, neg_neg]
  have hcount : (Associates.mk (k2K F).asIdeal).count
      (Associates.mk (Ideal.span ({r} : Set (k1y F)))).factors = n := by
    rw [HeightOneSpectrum.intValuation_if_neg _ hr, WithZero.exp_inj, neg_inj, Int.natCast_inj] at hval_eq
    exact hval_eq
  have hsr : Ideal.span ({r} : Set (k1y F)) ≠ ⊥ := by simp [hr]
  have hall : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span ({r} : Set (k1y F))), Q = (k2K F).asIdeal := by
    intro Q hQ
    have hQ0 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ
    have hQp := ((Ideal.mem_normalizedFactors_iff hsr).mp hQ).1
    exact congr_arg HeightOneSpectrum.asIdeal
      (k2P F ⟨Q, hQp, hQ0⟩)
  have hfac_eq : UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span ({r} : Set (k1y F))) =
      Multiset.replicate n (k2K F).asIdeal := by
    rw [Multiset.eq_replicate]
    refine ⟨?_, hall⟩
    have hcnt := Ideal.count_associates_factors_eq hsr (k2K F).isPrime (k2K F).ne_bot
    have hcard : (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span ({r} : Set (k1y F)))).card =
        (UniqueFactorizationMonoid.normalizedFactors
          (Ideal.span ({r} : Set (k1y F)))).count (k2K F).asIdeal := by
      have h1 := Multiset.eq_replicate_card.mpr hall
      conv_rhs => rw [h1]
      rw [Multiset.count_replicate_self]
    rw [hcard, ← hcnt]
    exact hcount
  simp only [k2A, hfac_eq, Multiset.map_replicate, Multiset.sum_replicate,
    smul_eq_mul, k2v, mul_one, hn]
lemma k2F {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] [Algebra F R]
    {b : R} (hb : b ≠ 0) :
    (k2A F (Ideal.span ({b} : Set R)) : ℤ) =
      ∑ᶠ v : HeightOneSpectrum R,
        (-WithZero.log (v.valuation L (algebraMap R L b))) *
          (Module.finrank F (R ⧸ v.asIdeal) : ℤ) := by
  classical
  have hsb : Ideal.span ({b} : Set R) ≠ ⊥ := by simp [hb]
  let S : Finset (HeightOneSpectrum R) :=
    ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({b} : Set R))).toFinset).attach.image
      (fun ⟨Q, hQ⟩ =>
        ⟨Q, ((Ideal.mem_normalizedFactors_iff hsb).mp (Multiset.mem_toFinset.mp hQ)).1,
          UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hQ)⟩)
  have hsupp : Function.support (fun v : HeightOneSpectrum R =>
      (-WithZero.log (v.valuation L (algebraMap R L b))) *
        (Module.finrank F (R ⧸ v.asIdeal) : ℤ)) ⊆ S := by
    intro v hv
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv
    have hvlog : v.valuation L (algebraMap R L b) ≠ 1 := by
      intro h1; apply hv.1; rw [h1, WithZero.log_one, neg_zero]
    have hvlt : v.valuation L (algebraMap R L b) < 1 :=
      lt_of_le_of_ne (v.valuation_le_one b) hvlog
    rw [HeightOneSpectrum.valuation_lt_one_iff_dvd] at hvlt
    have hmem : v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({b} : Set R)) :=
      (Ideal.mem_normalizedFactors_iff hsb).mpr ⟨v.isPrime, Ideal.le_of_dvd hvlt⟩
    exact Finset.mem_image.mpr
      ⟨⟨v.asIdeal, Multiset.mem_toFinset.mpr hmem⟩, Finset.mem_attach _ _, rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hcnt : ∀ v : HeightOneSpectrum R,
      -WithZero.log (v.valuation L (algebraMap R L b)) =
        ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({b} : Set R))).count v.asIdeal : ℤ) := by
    intro v
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg _ hb,
      WithZero.log_exp, neg_neg, Ideal.count_associates_factors_eq hsb v.isPrime v.ne_bot]
  simp_rw [hcnt]
  unfold k2A
  have hms : ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({b} : Set R))).map
      (fun Q => Module.finrank F (R ⧸ Q))).sum =
      ∑ Q ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({b} : Set R))).toFinset,
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({b} : Set R))).count Q *
          Module.finrank F (R ⧸ Q) := by
    rw [Finset.sum_multiset_map_count]
    simp [smul_eq_mul]
  rw [hms]
  push_cast
  symm
  refine Finset.sum_bij (fun v _ => v.asIdeal) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hv
    obtain ⟨Q, hQ, rfl⟩ := hv
    exact hQ
  · intro v₁ _ v₂ _ h; exact HeightOneSpectrum.ext h
  · intro Q hQ
    have hQ' := Multiset.mem_toFinset.mp hQ
    refine ⟨⟨Q, ((Ideal.mem_normalizedFactors_iff hsb).mp hQ').1,
      UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ'⟩, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨Q, hQ⟩, Finset.mem_attach _ _, rfl⟩
  · intro _ _; rfl
abbrev Divisor := Place F K →₀ ℤ
noncomputable def Divisor.deg (D : Divisor F K) : ℤ :=
  D.sum fun P n => n * (Place.deg F K P : ℤ)
@[simp] lemma Divisor.deg_zero : Divisor.deg F K 0 = 0 := by simp [Divisor.deg]
lemma Divisor.deg_add (D₁ D₂ : Divisor F K) :
    Divisor.deg F K (D₁ + D₂) = Divisor.deg F K D₁ + Divisor.deg F K D₂ := by
  simp only [Divisor.deg]
  rw [Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)]
lemma Divisor.deg_neg (D : Divisor F K) :
    Divisor.deg F K (-D) = -Divisor.deg F K D := by
  have h := Divisor.deg_add F K D (-D)
  rw [add_neg_cancel, Divisor.deg_zero] at h
  omega
lemma Divisor.k1Z (D₁ D₂ : Divisor F K) :
    Divisor.deg F K (D₁ - D₂) = Divisor.deg F K D₁ - Divisor.deg F K D₂ := by
  rw [sub_eq_add_neg, Divisor.deg_add, Divisor.deg_neg, sub_eq_add_neg]
lemma Divisor.k1Y (P : Place F K) (n : ℤ) :
    Divisor.deg F K (Finsupp.single P n) = n * (Place.deg F K P : ℤ) := by
  simp [Divisor.deg]
lemma Divisor.deg_smul (k : ℤ) (D : Divisor F K) :
    Divisor.deg F K (k • D) = k * Divisor.deg F K D := by
  simp only [Divisor.deg]
  rw [Finsupp.sum_smul_index' (fun _ => by ring)]
  simp only [smul_eq_mul, mul_assoc, Finsupp.mul_sum]
lemma Divisor.k1V {D₁ D₂ : Divisor F K} (h : D₁ ≤ D₂) :
    Divisor.deg F K D₁ ≤ Divisor.deg F K D₂ := by
  have hdiff : 0 ≤ D₂ - D₁ := sub_nonneg.mpr h
  suffices 0 ≤ Divisor.deg F K (D₂ - D₁) by
    rw [Divisor.k1Z] at this; omega
  exact Finsupp.sum_nonneg fun P _ =>
    mul_nonneg (hdiff P) (Int.natCast_nonneg _)
open scoped Classical in
noncomputable def k3D (f : K) : Divisor F K :=
  if hf : f = 0 then 0
  else Finsupp.onFinset (Place.finite_support F K f hf).toFinset (Place.ord F K · f)
    (fun _ hP => (Set.Finite.mem_toFinset _).mpr hP)
lemma k3E {f : K} (hf : f ≠ 0) (P : Place F K) :
    k3D F K f P = Place.ord F K P f := by
  simp [k3D, hf]
theorem k1X {f : K} (hf : f ≠ 0) :
    Divisor.deg F K (k3D F K f) = 0 := by
  classical
  have hsplit : Divisor.deg F K (k3D F K f) =
      (∑ᶠ v : HeightOneSpectrum (gfb F K),
        Place.ord F K (Sum.inl v) f * (Place.deg F K (Sum.inl v) : ℤ)) +
      (∑ᶠ w : HeightOneSpectrum (k1A F K),
        Place.ord F K (Sum.inr w) f * (Place.deg F K (Sum.inr w) : ℤ)) := by
    have hfin_all := Place.finite_support F K f hf
    let S := hfin_all.toFinset
    have hdeg_S : Divisor.deg F K (k3D F K f) =
        ∑ P ∈ S, Place.ord F K P f * (Place.deg F K P : ℤ) := by
      unfold Divisor.deg
      rw [Finsupp.sum_of_support_subset (k3D F K f) (s := S) (fun P hP => by
        rw [Finsupp.mem_support_iff, k3E F K hf] at hP
        exact (Set.Finite.mem_toFinset _).mpr hP) (fun P n => n * (Place.deg F K P : ℤ))
        (fun _ _ => by simp)]
      exact Finset.sum_congr rfl fun P _ => by rw [k3E F K hf]
    let S₁ : Finset (HeightOneSpectrum (gfb F K)) :=
      S.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    let S₂ : Finset (HeightOneSpectrum (k1A F K)) :=
      S.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
    have h1 : (∑ᶠ v : HeightOneSpectrum (gfb F K),
        Place.ord F K (Sum.inl v) f * (Place.deg F K (Sum.inl v) : ℤ)) =
        ∑ v ∈ S₁, Place.ord F K (Sum.inl v) f * (Place.deg F K (Sum.inl v) : ℤ) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv
      exact Finset.mem_preimage.mpr ((Set.Finite.mem_toFinset _).mpr hv.1)
    have h2 : (∑ᶠ w : HeightOneSpectrum (k1A F K),
        Place.ord F K (Sum.inr w) f * (Place.deg F K (Sum.inr w) : ℤ)) =
        ∑ w ∈ S₂, Place.ord F K (Sum.inr w) f * (Place.deg F K (Sum.inr w) : ℤ) := by
      refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hw
      exact Finset.mem_preimage.mpr ((Set.Finite.mem_toFinset _).mpr hw.1)
    rw [hdeg_S, h1, h2]
    have hdisj : Disjoint (S₁.image Sum.inl) (S₂.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨_, _, h⟩
      cases h
    have hunion : S = S₁.image Sum.inl ∪ S₂.image Sum.inr := by
      ext P
      cases P with
      | inl v => simp [S₁]
      | inr w => simp [S₂]
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  have hfin_norm : (∑ᶠ v : HeightOneSpectrum (gfb F K),
      Place.ord F K (Sum.inl v) f * (Place.deg F K (Sum.inl v) : ℤ)) =
      (Algebra.norm (RatFunc F) f).intDegree := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := gfb F K) f
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      intro h0; apply hf; simp [h0]
    have haK : algebraMap (gfb F K) K a ≠ 0 := by
      simpa using ha0
    have hbK : algebraMap (gfb F K) K b ≠ 0 := by
      simpa using hb0
    have hord : ∀ v : HeightOneSpectrum (gfb F K),
        Place.ord F K (Sum.inl v) (algebraMap (gfb F K) K a / algebraMap (gfb F K) K b) *
          (Place.deg F K (Sum.inl v) : ℤ) =
        (-WithZero.log (v.valuation K (algebraMap (gfb F K) K a))) *
          (Module.finrank F (gfb F K ⧸ v.asIdeal) : ℤ) -
        (-WithZero.log (v.valuation K (algebraMap (gfb F K) K b))) *
          (Module.finrank F (gfb F K ⧸ v.asIdeal) : ℤ) := by
      intro v
      rw [Place.ord_div F K (Sum.inl v) haK hbK]
      simp only [Place.ord, Place.val, Place.deg, ite_eq_right haK, ite_eq_right hbK]
      ring
    simp_rw [hord]
    have hsupp_a : (Function.support fun v : HeightOneSpectrum (gfb F K) =>
        (-WithZero.log (v.valuation K (algebraMap (gfb F K) K a))) *
          (Module.finrank F (gfb F K ⧸ v.asIdeal) : ℤ)).Finite := by
      refine (Place.finite_support F K (algebraMap (gfb F K) K a) haK).preimage
        Sum.inl_injective.injOn |>.subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv
      change Place.ord F K (Sum.inl v) (algebraMap (gfb F K) K a) ≠ 0
      rw [Place.ord, ite_eq_right haK]
      exact hv.1
    have hsupp_b : (Function.support fun v : HeightOneSpectrum (gfb F K) =>
        (-WithZero.log (v.valuation K (algebraMap (gfb F K) K b))) *
          (Module.finrank F (gfb F K ⧸ v.asIdeal) : ℤ)).Finite := by
      refine (Place.finite_support F K (algebraMap (gfb F K) K b) hbK).preimage
        Sum.inl_injective.injOn |>.subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv
      change Place.ord F K (Sum.inl v) (algebraMap (gfb F K) K b) ≠ 0
      rw [Place.ord, ite_eq_right hbK]
      exact hv.1
    have hda : k2A F (Ideal.span ({a} : Set (gfb F K))) =
        k2A F (Ideal.relNorm F[X] (Ideal.span ({a} : Set (gfb F K)))) :=
      (k2E F (A := F[X]) (E := RatFunc F) (L := K)
        (k2m F) (I := Ideal.span {a}) (by simp [ha0])).symm
    have hdb : k2A F (Ideal.span ({b} : Set (gfb F K))) =
        k2A F (Ideal.relNorm F[X] (Ideal.span ({b} : Set (gfb F K)))) :=
      (k2E F (A := F[X]) (E := RatFunc F) (L := K)
        (k2m F) (I := Ideal.span {b}) (by simp [hb0])).symm
    rw [finsum_sub_distrib hsupp_a hsupp_b,
      ← k2F F (L := K) ha0,
      ← k2F F (L := K) hb0,
      hda, hdb, Ideal.relNorm_singleton, Ideal.relNorm_singleton]
    have hna : Algebra.intNorm F[X] (gfb F K) a ≠ 0 := by simpa using ha0
    have hnb : Algebra.intNorm F[X] (gfb F K) b ≠ 0 := by simpa using hb0
    have hnorm_div : Algebra.norm (RatFunc F)
        (algebraMap (gfb F K) K a / algebraMap (gfb F K) K b) =
        Algebra.norm (RatFunc F) (algebraMap (gfb F K) K a) /
          Algebra.norm (RatFunc F) (algebraMap (gfb F K) K b) := by
      have hnb_ne : Algebra.norm (RatFunc F) (algebraMap (gfb F K) K b) ≠ 0 := by
        rw [← Algebra.algebraMap_intNorm (A := F[X]) (K := RatFunc F) (L := K) b]
        simpa using hnb
      rw [eq_div_iff hnb_ne, ← map_mul, div_mul_cancel₀ _ hbK]
    rw [k2H F hna, k2H F hnb, hnorm_div,
      ← Algebra.algebraMap_intNorm (A := F[X]) (K := RatFunc F) (L := K) a,
      ← Algebra.algebraMap_intNorm (A := F[X]) (K := RatFunc F) (L := K) b,
      RatFunc.intDegree_div (by simpa using hna) (by simpa using hnb),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  have hinf_norm : (∑ᶠ w : HeightOneSpectrum (k1A F K),
      Place.ord F K (Sum.inr w) f * (Place.deg F K (Sum.inr w) : ℤ)) =
      -(Algebra.norm (RatFunc F) f).intDegree := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := k1A F K) f
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      intro h0; apply hf; simp [h0]
    have haK : algebraMap (k1A F K) K a ≠ 0 := by simpa using ha0
    have hbK : algebraMap (k1A F K) K b ≠ 0 := by simpa using hb0
    have hord : ∀ w : HeightOneSpectrum (k1A F K),
        Place.ord F K (Sum.inr w) (algebraMap (k1A F K) K a / algebraMap (k1A F K) K b) *
          (Place.deg F K (Sum.inr w) : ℤ) =
        (-WithZero.log (w.valuation K (algebraMap (k1A F K) K a))) *
          (Module.finrank F (k1A F K ⧸ w.asIdeal) : ℤ) -
        (-WithZero.log (w.valuation K (algebraMap (k1A F K) K b))) *
          (Module.finrank F (k1A F K ⧸ w.asIdeal) : ℤ) := by
      intro w
      rw [Place.ord_div F K (Sum.inr w) haK hbK]
      simp only [Place.ord, Place.val, Place.deg, ite_eq_right haK, ite_eq_right hbK]
      ring
    simp_rw [hord]
    have hda : k2A F (Ideal.span ({a} : Set (k1A F K))) =
        k2A F (Ideal.relNorm (k1y F) (Ideal.span ({a} : Set (k1A F K)))) :=
      (k2E F (A := k1y F) (E := RatFunc F) (L := K) (fun p => by
        rw [k2P F p]
        exact Module.finite_of_finrank_pos (by rw [k2v]; omega))
        (I := Ideal.span {a}) (by simp [ha0])).symm
    have hdb : k2A F (Ideal.span ({b} : Set (k1A F K))) =
        k2A F (Ideal.relNorm (k1y F) (Ideal.span ({b} : Set (k1A F K)))) :=
      (k2E F (A := k1y F) (E := RatFunc F) (L := K) (fun p => by
        rw [k2P F p]
        exact Module.finite_of_finrank_pos (by rw [k2v]; omega))
        (I := Ideal.span {b}) (by simp [hb0])).symm
    rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _),
      ← k2F F (L := K) ha0,
      ← k2F F (L := K) hb0,
      hda, hdb, Ideal.relNorm_singleton, Ideal.relNorm_singleton]
    have hna : Algebra.intNorm (k1y F) (k1A F K) a ≠ 0 := by simpa using ha0
    have hnb : Algebra.intNorm (k1y F) (k1A F K) b ≠ 0 := by simpa using hb0
    have hnorm_div : Algebra.norm (RatFunc F)
        (algebraMap (k1A F K) K a / algebraMap (k1A F K) K b) =
        Algebra.norm (RatFunc F) (algebraMap (k1A F K) K a) /
          Algebra.norm (RatFunc F) (algebraMap (k1A F K) K b) := by
      have hnb_ne : Algebra.norm (RatFunc F) (algebraMap (k1A F K) K b) ≠ 0 := by
        rw [← Algebra.algebraMap_intNorm (A := k1y F) (K := RatFunc F) (L := K) b]
        simpa using hnb
      rw [eq_div_iff hnb_ne, ← map_mul, div_mul_cancel₀ _ hbK]
    rw [k2G F hna, k2G F hnb, hnorm_div,
      ← Algebra.algebraMap_intNorm (A := k1y F) (K := RatFunc F) (L := K) a,
      ← Algebra.algebraMap_intNorm (A := k1y F) (K := RatFunc F) (L := K) b]
    have hna' : (algebraMap (k1y F) (RatFunc F)
        (Algebra.intNorm (k1y F) (k1A F K) a)) ≠ 0 := by simpa using hna
    have hnb' : (algebraMap (k1y F) (RatFunc F)
        (Algebra.intNorm (k1y F) (k1A F K) b)) ≠ 0 := by simpa using hnb
    rw [RatFunc.intDegree_div hna' hnb']
    change -(algebraMap (k1y F) (RatFunc F)
        (Algebra.intNorm (k1y F) (k1A F K) a)).intDegree -
      -(algebraMap (k1y F) (RatFunc F)
        (Algebra.intNorm (k1y F) (k1A F K) b)).intDegree = _
    ring
  rw [hsplit, hfin_norm, hinf_norm, add_neg_cancel]
noncomputable def k3Y (D : Divisor F K) : Submodule F K where
  carrier := { f : K | ∀ P : Place F K, Place.val F K P f ≤ WithZero.exp (D P) }
  zero_mem' P := by simp
  add_mem' ha hb P := (ValuationClass.map_add_le_max _ _ _).trans (max_le (ha P) (hb P))
  smul_mem' c _ hf P := (Place.k4k F K P c _).trans (hf P)
lemma k31 {D₁ D₂ : Divisor F K} (h : D₁ ≤ D₂) :
    k3Y F K D₁ ≤ k3Y F K D₂ := fun _ hf P =>
  (hf P).trans (WithZero.exp_le_exp.mpr (h P))
lemma k32 {D₁ D₂ : Divisor F K} {f g : K}
    (hf : f ∈ k3Y F K D₁) (hg : g ∈ k3Y F K D₂) :
    f * g ∈ k3Y F K (D₁ + D₂) := fun P => by
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hf P) (hg P)
lemma k30 {D : Divisor F K} (hD : Divisor.deg F K D < 0) :
    k3Y F K D = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hf0
  have hle : (0 : Divisor F K) ≤ k3D F K f + D := by
    intro P
    rw [Finsupp.zero_apply, Finsupp.add_apply, k3E F K hf0]
    have h1 := (Place.k4j F K P hf0 (D P)).mp (hf P)
    omega
  have hdeg := Divisor.k1V F K hle
  rw [Divisor.deg_zero, Divisor.deg_add, k1X F K hf0, zero_add] at hdeg
  omega
structure k1x where
  val : Place F K → K
  k1Q : ∀ᶠ P in Filter.cofinite, Place.val F K P (val P) ≤ 1
@[ext]
lemma k1x.ext {α β : k1x F K} (h : ∀ P, α.val P = β.val P) : α = β := by
  cases α; cases β; simp only [k1x.mk.injEq]; exact funext h
noncomputable instance : CommRing (k1x F K) where
  zero := ⟨0, Filter.Eventually.of_forall fun P => by simp⟩
  one := ⟨1, Filter.Eventually.of_forall fun P => by simp⟩
  add α β := ⟨α.val + β.val, by
    filter_upwards [α.k1Q, β.k1Q] with P hPa hPb
    exact (Valuation.map_add (Place.val F K P) _ _).trans (max_le hPa hPb)⟩
  neg α := ⟨-α.val, by
    filter_upwards [α.k1Q] with P hPa
    change Place.val F K P (-(α.val P)) ≤ 1
    rwa [Valuation.map_neg]⟩
  sub α β := ⟨α.val - β.val, by
    filter_upwards [α.k1Q, β.k1Q] with P hPa hPb
    exact (Valuation.map_sub (Place.val F K P) _ _).trans (max_le hPa hPb)⟩
  mul α β := ⟨α.val * β.val, by
    filter_upwards [α.k1Q, β.k1Q] with P hPa hPb
    change Place.val F K P (α.val P * β.val P) ≤ 1
    rw [map_mul]
    exact mul_le_one' hPa hPb⟩
  nsmul n α := ⟨fun P => n • α.val P, by
    filter_upwards [α.k1Q] with P hPa
    have hnat : Place.val F K P (n : K) ≤ 1 := by
      have : (n : K) = algebraMap F K (n : F) := by simp
      rw [this]
      rcases eq_or_ne (n : F) 0 with h0 | hne
      · simp [h0]
      · rw [Place.k4h F K P hne]
    rw [nsmul_eq_mul, map_mul]
    exact mul_le_one' hnat hPa⟩
  zsmul n α := ⟨fun P => n • α.val P, by
    filter_upwards [α.k1Q] with P hPa
    have hint : Place.val F K P (n : K) ≤ 1 := by
      have : (n : K) = algebraMap F K (n : F) := by simp
      rw [this]
      rcases eq_or_ne (n : F) 0 with h0 | hne
      · simp [h0]
      · rw [Place.k4h F K P hne]
    rw [zsmul_eq_mul, map_mul]
    exact mul_le_one' hint hPa⟩
  npow n α := ⟨fun P => α.val P ^ n, by
    filter_upwards [α.k1Q] with P hPa
    rw [map_pow]
    exact pow_le_one₀ zero_le hPa⟩
  nsmul_zero _ := k1x.ext F K fun _ => zero_smul ℕ _
  nsmul_succ _ _ := k1x.ext F K fun _ => succ_nsmul _ _
  zsmul_zero' _ := k1x.ext F K fun _ => zero_smul ℤ _
  zsmul_succ' n α := k1x.ext F K fun P => by
    change (((n.succ : ℕ) : ℤ) • α.val P) = ((n : ℤ) • α.val P) + α.val P
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n α := k1x.ext F K fun P => by
    change (Int.negSucc n • α.val P) = -((((n.succ : ℕ) : ℤ)) • α.val P)
    rw [Int.negSucc_eq, neg_smul]
    rfl
  npow_zero _ := k1x.ext F K fun _ => pow_zero _
  npow_succ _ _ := k1x.ext F K fun _ => pow_succ _ _
  add_assoc _ _ _ := k1x.ext F K fun _ => add_assoc _ _ _
  zero_add _ := k1x.ext F K fun _ => zero_add _
  add_zero _ := k1x.ext F K fun _ => add_zero _
  neg_add_cancel _ := k1x.ext F K fun _ => neg_add_cancel _
  add_comm _ _ := k1x.ext F K fun _ => add_comm _ _
  sub_eq_add_neg _ _ := k1x.ext F K fun _ => sub_eq_add_neg _ _
  left_distrib _ _ _ := k1x.ext F K fun _ => left_distrib _ _ _
  right_distrib _ _ _ := k1x.ext F K fun _ => right_distrib _ _ _
  zero_mul _ := k1x.ext F K fun _ => zero_mul _
  mul_zero _ := k1x.ext F K fun _ => mul_zero _
  mul_assoc _ _ _ := k1x.ext F K fun _ => mul_assoc _ _ _
  one_mul _ := k1x.ext F K fun _ => one_mul _
  mul_one _ := k1x.ext F K fun _ => mul_one _
  mul_comm _ _ := k1x.ext F K fun _ => mul_comm _ _
noncomputable instance : SMul F (k1x F K) where
  smul c α := ⟨fun P => c • α.val P, by
    filter_upwards [α.k1Q] with P hPa
    exact (Place.k4k F K P c _).trans hPa⟩
@[simp] lemma k1x.val_zero (P : Place F K) : (0 : k1x F K).val P = 0 := rfl
@[simp] lemma k1x.val_one (P : Place F K) : (1 : k1x F K).val P = 1 := rfl
@[simp] lemma k1x.val_add (α β : k1x F K) (P : Place F K) :
    (α + β).val P = α.val P + β.val P := rfl
@[simp] lemma k1x.val_neg (α : k1x F K) (P : Place F K) :
    (-α).val P = -α.val P := rfl
@[simp] lemma k1x.val_sub (α β : k1x F K) (P : Place F K) :
    (α - β).val P = α.val P - β.val P := rfl
@[simp] lemma k1x.val_mul (α β : k1x F K) (P : Place F K) :
    (α * β).val P = α.val P * β.val P := rfl
@[simp] lemma k1x.val_smul (c : F) (α : k1x F K) (P : Place F K) :
    (c • α).val P = c • α.val P := rfl
noncomputable instance : Module F (k1x F K) where
  one_smul α := k1x.ext F K fun P => one_smul F (α.val P)
  mul_smul c₁ c₂ α := k1x.ext F K fun P => mul_smul c₁ c₂ (α.val P)
  smul_zero c := k1x.ext F K fun _ => smul_zero c
  smul_add c α β := k1x.ext F K fun P => smul_add c (α.val P) (β.val P)
  add_smul c₁ c₂ α := k1x.ext F K fun P => add_smul c₁ c₂ (α.val P)
  zero_smul α := k1x.ext F K fun P => zero_smul F (α.val P)
noncomputable instance : Algebra F (k1x F K) :=
  Algebra.ofModule (fun c α β => k1x.ext F K fun P => smul_mul_assoc c (α.val P) (β.val P))
    (fun c α β => k1x.ext F K fun P => mul_smul_comm c (α.val P) (β.val P))
@[simp] lemma k1x.k4i {ι : Type*} (s : Finset ι) (f : ι → k1x F K) (P : Place F K) :
    (∑ i ∈ s, f i).val P = ∑ i ∈ s, (f i).val P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]
noncomputable def k1x.diag : K →ₐ[F] k1x F K where
  toFun f := ⟨fun _ => f, by
    rcases eq_or_ne f 0 with rfl | hf
    · exact Filter.Eventually.of_forall fun _ => by simp
    · rw [Filter.eventually_cofinite]
      refine (Place.finite_support F K f hf).subset fun P hP => ?_
      simp only [Set.mem_ofPred_eq, not_le] at hP
      intro hord
      have hv := Place.ggk F K P hf
      rw [hord, neg_zero, WithZero.exp_zero] at hv
      exact lt_irrefl (1 : ℤᵐ⁰) (hv ▸ hP)⟩
  map_one' := k1x.ext F K fun _ => rfl
  map_mul' _ _ := k1x.ext F K fun _ => rfl
  map_zero' := k1x.ext F K fun _ => rfl
  map_add' _ _ := k1x.ext F K fun _ => rfl
  commutes' c := k1x.ext F K fun P => by
    change algebraMap F K c = (algebraMap F (k1x F K) c).val P
    rw [Algebra.algebraMap_eq_smul_one (R := F) (A := k1x F K), k1x.val_smul, k1x.val_one,
      Algebra.algebraMap_eq_smul_one]
@[simp] lemma k1x.k14 (f : K) (P : Place F K) : (k1x.diag F K f).val P = f := rfl
noncomputable def k1x.ofDiv (D : Divisor F K) : Submodule F (k1x F K) where
  carrier := { α | ∀ P : Place F K, Place.val F K P (α.val P) ≤ WithZero.exp (D P) }
  zero_mem' P := by simp
  add_mem' ha hb P := (Valuation.map_add (Place.val F K P) _ _).trans (max_le (ha P) (hb P))
  smul_mem' c _ hα P := (Place.k4k F K P c _).trans (hα P)
lemma k1x.k3y {D₁ D₂ : Divisor F K} (h : D₁ ≤ D₂) :
    k1x.ofDiv F K D₁ ≤ k1x.ofDiv F K D₂ := fun _ hα P =>
  (hα P).trans (WithZero.exp_le_exp.mpr (h P))
noncomputable def k1x.single (P : Place F K) (x : K) : k1x F K :=
  open scoped Classical in
  ⟨fun Q => if Q = P then x else 0, by
    classical
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton P).subset fun Q hQ => ?_
    simp only [Set.mem_ofPred_eq, not_le] at hQ
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), map_zero] at hQ
    exact not_lt_of_ge (zero_le : (0 : ℤᵐ⁰) ≤ 1) hQ⟩
@[simp] lemma k1x.k35 (P : Place F K) (x : K) :
    (k1x.single F K P x).val P = x := by
  classical simp [k1x.single]
lemma k1x.k34 {P Q : Place F K} (h : Q ≠ P) (x : K) :
    (k1x.single F K P x).val Q = 0 := by
  classical simp [k1x.single, h]
noncomputable def k1x.k38 (D : Divisor F K) : Submodule F (k1x F K) :=
  k1x.ofDiv F K D ⊔ LinearMap.range (k1x.diag F K).toLinearMap
noncomputable def k3p {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra F R] [Algebra R K] [IsFractionRing R K] [IsScalarTower F R K]
    (v : HeightOneSpectrum R) (n : ℤ) : Submodule F K where
  carrier := { x : K | v.valuation K x ≤ WithZero.exp n }
  zero_mem' := by simp
  add_mem' ha hb := (Valuation.map_add (v.valuation K) _ _).trans (max_le ha hb)
  smul_mem' c x hx := by
    change v.valuation K (c • x) ≤ WithZero.exp n
    rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply F R K]
    exact (mul_le_mul' (v.valuation_le_one (algebraMap F R c)) le_rfl).trans (by simpa using hx)
lemma k3q {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra F R] [Algebra R K] [IsFractionRing R K] [IsScalarTower F R K]
    (v : HeightOneSpectrum R) {m n : ℤ} (h : m ≤ n) :
    k3p F K v m ≤ k3p F K v n :=
  fun _ hx => hx.trans (WithZero.exp_le_exp.mpr h)
lemma k4q (γ : ℤᵐ⁰) :
    γ < 1 ↔ γ ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp
  · rw [← WithZero.exp_log hγ, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega
noncomputable def k3u {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra F R] [Algebra R K] [IsFractionRing R K] [IsScalarTower F R K]
    (v : HeightOneSpectrum R) :
    (R ⧸ v.asIdeal) ≃ₗ[F]
      (k3p F K v 0 ⧸
        (k3p F K v (-1)).comap (k3p F K v 0).subtype) := by
  let V0 := k3p F K v 0
  let Vm := (k3p F K v (-1)).comap V0.subtype
  let φ : R →ₗ[F] (V0 ⧸ Vm) :=
    { toFun := fun r => Submodule.Quotient.mk ⟨algebraMap R K r, by
        change v.valuation K (algebraMap R K r) ≤ WithZero.exp 0
        rw [WithZero.exp_zero]; exact v.valuation_le_one r⟩
      map_add' := fun r₁ r₂ => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add _ _ _
      map_smul' := fun c r => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        change algebraMap R K (c • r) = c • algebraMap R K r
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F R K] }
  have hker : LinearMap.ker φ = v.asIdeal.restrictScalars F := by
    ext r
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    change Submodule.Quotient.mk ⟨algebraMap R K r, _⟩ = (0 : V0 ⧸ Vm) ↔ r ∈ v.asIdeal
    rw [Submodule.Quotient.mk_eq_zero]
    change v.valuation K (algebraMap R K r) ≤ WithZero.exp (-1) ↔ r ∈ v.asIdeal
    rw [← k4q, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective Vm q
    have hx1 : v.valuation K x ≤ 1 := by simpa [V0, k3p] using hx
    obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer v hx1 1
    refine ⟨a, ?_⟩
    rw [show φ a = Submodule.Quotient.mk ⟨algebraMap R K a, _⟩ from rfl, Submodule.Quotient.eq]
    change v.valuation K (algebraMap R K a - x) ≤ WithZero.exp (-1)
    rw [← k4q]
    simpa using ha
  have e1 : (R ⧸ LinearMap.ker φ) ≃ₗ[F] (V0 ⧸ Vm) :=
    φ.quotKerEquivOfSurjective hsurj
  have e2 : (R ⧸ v.asIdeal) ≃ₗ[F] (R ⧸ LinearMap.ker φ) :=
    Submodule.quotEquivOfEq (v.asIdeal.restrictScalars F) (LinearMap.ker φ) hker.symm
  exact e2.trans e1
noncomputable def k3t {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra F R] [Algebra R K] [IsFractionRing R K] [IsScalarTower F R K]
    (v : HeightOneSpectrum R) (n : ℤ) :
    (k3p F K v (n + 1) ⧸
        (k3p F K v n).comap (k3p F K v (n + 1)).subtype) ≃ₗ[F]
      (R ⧸ v.asIdeal) := by
  let π := (v.valuation_exists_uniformizer K).choose
  have hπ : v.valuation K π = WithZero.exp (-1) := (v.valuation_exists_uniformizer K).choose_spec
  have hπ0 : π ≠ 0 := by intro h0; rw [h0, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
  have hpow : ∀ m : ℤ, v.valuation K (π ^ m) = WithZero.exp (-m) := fun m => by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]; simp
  let mulE : k3p F K v (n + 1) ≃ₗ[F] k3p F K v 0 :=
    { toFun := fun x => ⟨π ^ (n + 1) * x.1, by
        change v.valuation K (π ^ (n + 1) * x.1) ≤ WithZero.exp 0
        rw [map_mul, hpow]
        calc WithZero.exp (-(n + 1)) * v.valuation K x.1
            ≤ WithZero.exp (-(n + 1)) * WithZero.exp (n + 1) := mul_le_mul' le_rfl x.2
          _ = WithZero.exp 0 := by rw [← WithZero.exp_add, neg_add_cancel]⟩
      invFun := fun y => ⟨(π ^ (n + 1))⁻¹ * y.1, by
        change v.valuation K ((π ^ (n + 1))⁻¹ * y.1) ≤ WithZero.exp (n + 1)
        rw [map_mul, map_inv₀, hpow, ← WithZero.exp_neg, neg_neg]
        calc WithZero.exp (n + 1) * v.valuation K y.1
            ≤ WithZero.exp (n + 1) * WithZero.exp 0 := mul_le_mul' le_rfl y.2
          _ = WithZero.exp (n + 1) := by rw [WithZero.exp_zero, mul_one]⟩
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (by
        change π ^ (n + 1) * (c • x.1) = c • (π ^ (n + 1) * x.1)
        rw [Algebra.smul_def, Algebra.smul_def]; ring)
      left_inv := fun x => Subtype.ext (by simp [inv_mul_cancel_left₀ (zpow_ne_zero _ hπ0)])
      right_inv := fun y => Subtype.ext (by simp [mul_inv_cancel_left₀ (zpow_ne_zero _ hπ0)]) }
  let S1 := (k3p F K v n).comap (k3p F K v (n + 1)).subtype
  let S0 := (k3p F K v (-1)).comap (k3p F K v 0).subtype
  have hfwd : ∀ x ∈ S1, mulE x ∈ S0 := by
    intro x hx
    change v.valuation K (π ^ (n + 1) * x.1) ≤ WithZero.exp (-1)
    rw [map_mul, hpow]
    calc WithZero.exp (-(n + 1)) * v.valuation K x.1
        ≤ WithZero.exp (-(n + 1)) * WithZero.exp n := mul_le_mul' le_rfl hx
      _ = WithZero.exp (-1) := by rw [← WithZero.exp_add]; congr 1; omega
  have hbwd : ∀ y ∈ S0, mulE.symm y ∈ S1 := by
    intro y hy
    change v.valuation K ((π ^ (n + 1))⁻¹ * y.1) ≤ WithZero.exp n
    rw [map_mul, map_inv₀, hpow, ← WithZero.exp_neg, neg_neg]
    calc WithZero.exp (n + 1) * v.valuation K y.1
        ≤ WithZero.exp (n + 1) * WithZero.exp (-1) := mul_le_mul' le_rfl hy
      _ = WithZero.exp n := by rw [← WithZero.exp_add]; congr 1; omega
  let fwd : (k3p F K v (n + 1) ⧸ S1) →ₗ[F] (k3p F K v 0 ⧸ S0) :=
    S1.liftQ (S0.mkQ.comp mulE.toLinearMap) fun x hx => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hfwd x hx
  let bwd : (k3p F K v 0 ⧸ S0) →ₗ[F] (k3p F K v (n + 1) ⧸ S1) :=
    S0.liftQ (S1.mkQ.comp mulE.symm.toLinearMap) fun y hy => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hbwd y hy
  let eQuot : (k3p F K v (n + 1) ⧸ S1) ≃ₗ[F] (k3p F K v 0 ⧸ S0) :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun q => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective S0 q
        change S0.mkQ (mulE (mulE.symm y)) = S0.mkQ y
        rw [mulE.apply_symm_apply])
      (LinearMap.ext fun q => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S1 q
        change S1.mkQ (mulE.symm (mulE x)) = S1.mkQ x
        rw [mulE.symm_apply_apply])
  exact eQuot.trans (k3u F K v).symm
noncomputable def k3r {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra F R] [Algebra R K] [IsFractionRing R K] [IsScalarTower F R K]
    (v : HeightOneSpectrum R) {a b c d : ℤ} (h1 : a = b) (h2 : c = d) :
    (k3p F K v a ⧸ (k3p F K v c).comap (k3p F K v a).subtype) ≃ₗ[F]
      (k3p F K v b ⧸ (k3p F K v d).comap (k3p F K v b).subtype) := by
  subst h1; subst h2; exact LinearEquiv.refl F _
lemma k3s {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra F R] [Algebra R K] [IsFractionRing R K] [IsScalarTower F R K]
    (v : HeightOneSpectrum R) [FiniteDimensional F (R ⧸ v.asIdeal)] (m : ℤ) (k : ℕ) :
    FiniteDimensional F
        (k3p F K v (m + k) ⧸
          (k3p F K v m).comap (k3p F K v (m + k)).subtype) ∧
      Module.finrank F
        (k3p F K v (m + k) ⧸
          (k3p F K v m).comap (k3p F K v (m + k)).subtype) =
        k * Module.finrank F (R ⧸ v.asIdeal) := by
  induction k with
  | zero =>
    have h0 : m + ((0 : ℕ) : ℤ) = m := by simp
    rw [h0, zero_mul]
    have heq : (k3p F K v m).comap (k3p F K v m).subtype = ⊤ := by
      ext ⟨x, hx⟩; exact ⟨fun _ => trivial, fun _ => hx⟩
    have : Subsingleton (k3p F K v m ⧸
        (k3p F K v m).comap (k3p F K v m).subtype) := by
      rw [heq]; infer_instance
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  | succ k ih =>
    obtain ⟨hfd_k, hdim_k⟩ := ih
    let V0 := k3p F K v m
    let Vk := k3p F K v (m + (k : ℕ))
    let V1 := k3p F K v (m + ((k + 1 : ℕ) : ℤ))
    have hV1_eq : m + ((k + 1 : ℕ) : ℤ) = (m + (k : ℕ)) + 1 := by push_cast; ring
    let sub0 : Submodule F V1 := V0.comap V1.subtype
    let subk : Submodule F V1 := Vk.comap V1.subtype
    have hle : sub0 ≤ subk := fun x hx =>
      k3q F K v (by omega : m ≤ m + (k : ℕ)) hx
    let Q := V1 ⧸ sub0
    let subQ : Submodule F Q := subk.map sub0.mkQ
    have hsubQ_equiv : subQ ≃ₗ[F] (Vk ⧸ V0.comap Vk.subtype) := by
      let incl : Vk →ₗ[F] subQ :=
        { toFun := fun x => ⟨sub0.mkQ ⟨x.1, k3q F K v (by omega) x.2⟩,
            Submodule.mem_map_of_mem x.2⟩
          map_add' := fun x y => Subtype.ext (map_add sub0.mkQ
            ⟨x.1, k3q F K v (by omega) x.2⟩
            ⟨y.1, k3q F K v (by omega) y.2⟩)
          map_smul' := fun c x => Subtype.ext (map_smul sub0.mkQ c
            ⟨x.1, k3q F K v (by omega) x.2⟩) }
      have hker : LinearMap.ker incl = V0.comap Vk.subtype := by
        ext ⟨x, hx⟩
        rw [LinearMap.mem_ker, Subtype.ext_iff]
        change sub0.mkQ ⟨x, _⟩ = 0 ↔ x ∈ V0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rfl
      have hsurj : Function.Surjective incl := by
        rintro ⟨_, ⟨⟨x, hx1⟩, hxk, rfl⟩⟩
        exact ⟨⟨x, hxk⟩, rfl⟩
      exact (incl.quotKerEquivOfSurjective hsurj).symm.trans
        (Submodule.quotEquivOfEq _ _ hker)
    have hquotQ_equiv : (Q ⧸ subQ) ≃ₗ[F] (R ⧸ v.asIdeal) := by
      have e1 : (Q ⧸ subQ) ≃ₗ[F] (V1 ⧸ subk) := Submodule.quotientQuotientEquivQuotient sub0 subk hle
      have e2 : (V1 ⧸ subk) ≃ₗ[F]
          (k3p F K v ((m + (k : ℕ)) + 1) ⧸
            (k3p F K v (m + (k : ℕ))).comap
              (k3p F K v ((m + (k : ℕ)) + 1)).subtype) :=
        k3r F K v hV1_eq rfl
      exact e1.trans (e2.trans (k3t F K v (m + (k : ℕ))))
    have : FiniteDimensional F subQ := Module.Finite.equiv hsubQ_equiv.symm
    have : FiniteDimensional F (Q ⧸ subQ) := Module.Finite.equiv hquotQ_equiv.symm
    have : FiniteDimensional F Q :=
      Module.Finite.of_submodule_quotient subQ
    refine ⟨inferInstance, ?_⟩
    have hadd := Submodule.finrank_quotient_add_finrank subQ
    rw [hquotQ_equiv.finrank_eq, hsubQ_equiv.finrank_eq, hdim_k] at hadd
    change Module.finrank F Q = _
    rw [← hadd]
    ring
noncomputable def k3z : Place F K → ℤ → Submodule F K
  | Sum.inl v, n => k3p F K v n
  | Sum.inr w, n => k3p F K w n
lemma k3w (P : Place F K) (n : ℤ) (x : K) :
    x ∈ k3z F K P n ↔ Place.val F K P x ≤ WithZero.exp n := by
  cases P <;> rfl
lemma k3A (P : Place F K) {m n : ℤ} (h : m ≤ n) :
    FiniteDimensional F
        (k3z F K P n ⧸ (k3z F K P m).comap (k3z F K P n).subtype) ∧
      Module.finrank F
        (k3z F K P n ⧸ (k3z F K P m).comap (k3z F K P n).subtype) =
        (n - m).toNat * Place.deg F K P := by
  have hk : m + ((n - m).toNat : ℤ) = n := by omega
  have hfd := Place.k2n F K P
  cases P with
  | inl v =>
    have : FiniteDimensional F (gfb F K ⧸ v.asIdeal) := hfd
    have hres := k3s F K v m (n - m).toNat
    rw [hk] at hres
    exact hres
  | inr w =>
    have : FiniteDimensional F (k1A F K ⧸ w.asIdeal) := hfd
    have hres := k3s F K w m (n - m).toNat
    rw [hk] at hres
    exact hres
noncomputable def k1E {D D' : Divisor F K} (_h : D ≤ D') :
    (k1x.ofDiv F K D' ⧸ (k1x.ofDiv F K D).comap (k1x.ofDiv F K D').subtype) ≃ₗ[F]
      (∀ P : (D' - D).support,
        k3z F K P.1 (D' P.1) ⧸
          (k3z F K P.1 (D P.1)).comap (k3z F K P.1 (D' P.1)).subtype) := by
  let S : Finset (Place F K) := (D' - D).support
  let Q := fun P : S =>
    k3z F K P.1 (D' P.1) ⧸
      (k3z F K P.1 (D P.1)).comap (k3z F K P.1 (D' P.1)).subtype
  let Φ : k1x.ofDiv F K D' →ₗ[F] (∀ P : S, Q P) :=
    { toFun := fun α P => Submodule.Quotient.mk ⟨α.1.val P.1, (k3w F K P.1 (D' P.1) _).mpr (α.2 P.1)⟩
      map_add' := fun _ _ => funext fun _ => by rw [Pi.add_apply, ← Submodule.Quotient.mk_add]; rfl
      map_smul' := fun _ _ => funext fun _ => by
        rw [RingHom.id_apply, Pi.smul_apply, ← Submodule.Quotient.mk_smul]; rfl }
  let subA := (k1x.ofDiv F K D).comap (k1x.ofDiv F K D').subtype
  have hker_iff : ∀ x : k1x.ofDiv F K D', Φ x = 0 ↔ x ∈ subA := by
    classical
    rintro ⟨α, hα'⟩
    constructor
    · intro h0 P
      by_cases hP : P ∈ S
      · have hP0 := congr_fun h0 ⟨P, hP⟩
        change Submodule.Quotient.mk ⟨α.val P, (k3w F K P (D' P) _).mpr (hα' P)⟩ =
          (0 : Q ⟨P, hP⟩) at hP0
        rw [Submodule.Quotient.mk_eq_zero] at hP0
        exact (k3w F K P (D P) _).mp hP0
      · have heq : D' P = D P := by
          have : (D' - D) P = 0 := Finsupp.notMem_support_iff.mp hP
          rw [Finsupp.sub_apply] at this; omega
        rw [← heq]; exact hα' P
    · intro hD
      funext ⟨P, hP⟩
      change Submodule.Quotient.mk ⟨α.val P, (k3w F K P (D' P) _).mpr (hα' P)⟩ =
        (0 : Q ⟨P, hP⟩)
      rw [Submodule.Quotient.mk_eq_zero]
      exact (k3w F K P (D P) _).mpr (hD P)
  have hsurj : Function.Surjective Φ := by
    classical
    intro g
    choose lift hlift using fun P : S => Submodule.Quotient.mk_surjective _ (g P)
    let α : k1x F K := ∑ P ∈ S.attach, k1x.single F K P.1 (lift P).1
    have hα_apply : ∀ P : Place F K,
        α.val P = if hP : P ∈ S then (lift ⟨P, hP⟩).1 else 0 := by
      intro P
      rw [k1x.k4i]
      by_cases hP : P ∈ S
      · rw [dite_eq_left hP, Finset.sum_eq_single ⟨P, hP⟩]
        · exact k1x.k35 F K P _
        · intro Q _ hQne
          exact k1x.k34 F K (fun h => hQne (Subtype.ext h.symm)) _
        · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
      · rw [dite_eq_right hP, Finset.sum_eq_zero]
        intro Q _
        exact k1x.k34 F K (by rintro rfl; exact hP Q.2) _
    have hαD' : α ∈ k1x.ofDiv F K D' := by
      intro P
      rw [hα_apply P]
      split_ifs with hP
      · exact (k3w F K P (D' P) _).mp (lift ⟨P, hP⟩).2
      · simp
    refine ⟨⟨α, hαD'⟩, ?_⟩
    funext ⟨P, hP⟩
    change Submodule.Quotient.mk ⟨α.val P, (k3w F K P (D' P) _).mpr (hαD' P)⟩ =
      g ⟨P, hP⟩
    have hsub : (⟨α.val P, (k3w F K P (D' P) _).mpr (hαD' P)⟩ :
        k3z F K P (D' P)) = lift ⟨P, hP⟩ := by
      apply Subtype.ext
      change α.val P = (lift ⟨P, hP⟩).1
      rw [hα_apply P, dite_eq_left hP]
    rw [hsub, hlift ⟨P, hP⟩]
  let Ψ : (k1x.ofDiv F K D' ⧸ subA) →ₗ[F] (∀ P : S, Q P) :=
    { toFun := Quotient.lift Φ fun x y hxy => by
        have hsub : x - y ∈ subA := by
          have : (Submodule.Quotient.mk x : k1x.ofDiv F K D' ⧸ subA) =
              Submodule.Quotient.mk y := Quotient.sound hxy
          exact (Submodule.Quotient.eq subA).mp this
        have h0 : Φ (x - y) = 0 := (hker_iff (x - y)).mpr hsub
        rw [map_sub] at h0
        exact funext fun P => sub_eq_zero.mp (congr_fun h0 P)
      map_add' := fun q₁ q₂ => by
        obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective subA q₁
        obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective subA q₂
        exact map_add Φ x₁ x₂
      map_smul' := fun c q => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective subA q
        exact map_smul Φ c x }
  have hΨ_bij : Function.Bijective Ψ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective subA q
      rw [Submodule.Quotient.mk_eq_zero]
      exact (hker_iff x).mp hq
    · intro g
      obtain ⟨x, rfl⟩ := hsurj g
      exact ⟨subA.mkQ x, rfl⟩
  exact LinearEquiv.ofBijective Ψ hΨ_bij
lemma k1F {D D' : Divisor F K} (h : D ≤ D') :
    FiniteDimensional F
        (k1x.ofDiv F K D' ⧸ (k1x.ofDiv F K D).comap (k1x.ofDiv F K D').subtype) ∧
      Module.finrank F
        (k1x.ofDiv F K D' ⧸ (k1x.ofDiv F K D).comap (k1x.ofDiv F K D').subtype) =
        (Divisor.deg F K D' - Divisor.deg F K D).toNat := by
  classical
  let e := k1E F K h
  have : ∀ P : (D' - D).support,
      FiniteDimensional F
        (k3z F K P.1 (D' P.1) ⧸
          (k3z F K P.1 (D P.1)).comap (k3z F K P.1 (D' P.1)).subtype) :=
    fun P => (k3A F K P.1 (h P.1)).1
  have : ∀ P : (D' - D).support,
      Module.Free F
        (k3z F K P.1 (D' P.1) ⧸
          (k3z F K P.1 (D P.1)).comap (k3z F K P.1 (D' P.1)).subtype) :=
    fun _ => Module.Free.of_divisionRing _ _
  have : FiniteDimensional F
      (k1x.ofDiv F K D' ⧸ (k1x.ofDiv F K D).comap (k1x.ofDiv F K D').subtype) :=
    Module.Finite.equiv e.symm
  refine ⟨inferInstance, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  have hsum : (∑ P : (D' - D).support,
      Module.finrank F
        (k3z F K P.1 (D' P.1) ⧸
          (k3z F K P.1 (D P.1)).comap (k3z F K P.1 (D' P.1)).subtype)) =
      ∑ P ∈ (D' - D).support, (D' P - D P).toNat * Place.deg F K P := by
    rw [← Finset.sum_coe_sort (D' - D).support]
    exact Finset.sum_congr rfl fun P _ => (k3A F K P.1 (h P.1)).2
  rw [hsum]
  have hdeg_nonneg : 0 ≤ Divisor.deg F K D' - Divisor.deg F K D :=
    sub_nonneg.mpr (Divisor.k1V F K h)
  apply Nat.cast_injective (R := ℤ)
  rw [Int.toNat_of_nonneg hdeg_nonneg, ← Divisor.k1Z, Nat.cast_sum]
  unfold Divisor.deg
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hP : 0 ≤ D' P - D P := sub_nonneg.mpr (h P)
  rw [Nat.cast_mul, Finsupp.sub_apply, Int.toNat_of_nonneg hP]
lemma k33 {D D' : Divisor F K} (h : D ≤ D') :
    FiniteDimensional F (k3Y F K D' ⧸ (k3Y F K D).comap (k3Y F K D').subtype) ∧
    FiniteDimensional F
      (k1x.k38 F K D' ⧸ (k1x.k38 F K D).comap (k1x.k38 F K D').subtype) ∧
    Module.finrank F (k3Y F K D' ⧸ (k3Y F K D).comap (k3Y F K D').subtype) +
      Module.finrank F
        (k1x.k38 F K D' ⧸ (k1x.k38 F K D).comap (k1x.k38 F K D').subtype) =
      (Divisor.deg F K D' - Divisor.deg F K D).toNat := by
  obtain ⟨hfdA, hdimA⟩ := k1F F K h
  let subA := (k1x.ofDiv F K D).comap (k1x.ofDiv F K D').subtype
  let subS := (k1x.k38 F K D).comap (k1x.k38 F K D').subtype
  let subL := (k3Y F K D).comap (k3Y F K D').subtype
  let QA := k1x.ofDiv F K D' ⧸ subA
  let QS := k1x.k38 F K D' ⧸ subS
  let QL := k3Y F K D' ⧸ subL
  let ψ0 : k1x.ofDiv F K D' →ₗ[F] QS :=
    subS.mkQ.comp (Submodule.inclusion (le_sup_left : k1x.ofDiv F K D' ≤ k1x.k38 F K D'))
  have hker_le : subA ≤ LinearMap.ker ψ0 := by
    intro α hα
    rw [LinearMap.mem_ker]
    change subS.mkQ ⟨α.1, Submodule.mem_sup_left α.2⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left hα
  let ψ : QA →ₗ[F] QS := subA.liftQ ψ0 hker_le
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := Submodule.Quotient.mk_surjective subS q
    obtain ⟨α, hα, β, hβ, rfl⟩ := Submodule.mem_sup.mp hγ
    refine ⟨subA.mkQ ⟨α, hα⟩, ?_⟩
    change subS.mkQ ⟨α, Submodule.mem_sup_left hα⟩ = subS.mkQ ⟨α + β, hγ⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change α - (α + β) ∈ k1x.k38 F K D
    rw [sub_add_cancel_left]
    exact neg_mem (Submodule.mem_sup_right hβ)
  let ι0 : k3Y F K D' →ₗ[F] LinearMap.ker ψ :=
    { toFun := fun f =>
        ⟨subA.mkQ ⟨k1x.diag F K f.1, fun P => f.2 P⟩, by
          rw [LinearMap.mem_ker]
          change subS.mkQ ⟨k1x.diag F K f.1, _⟩ = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.mem_sup_right (LinearMap.mem_range.mpr ⟨f.1, rfl⟩)⟩
      map_add' := fun f g => Subtype.ext (by
        change subA.mkQ ⟨k1x.diag F K (f.1 + g.1), _⟩ =
          subA.mkQ ⟨k1x.diag F K f.1, _⟩ + subA.mkQ ⟨k1x.diag F K g.1, _⟩
        rw [← map_add]; congr 1)
      map_smul' := fun c f => Subtype.ext (by
        change subA.mkQ ⟨k1x.diag F K (c • f.1), _⟩ =
          c • subA.mkQ ⟨k1x.diag F K f.1, _⟩
        rw [← map_smul]; congr 1) }
  have hι0_ker : LinearMap.ker ι0 = subL := by
    ext ⟨f, hf'⟩
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change subA.mkQ ⟨k1x.diag F K f, _⟩ = 0 ↔ f ∈ k3Y F K D
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have hι0_surj : Function.Surjective ι0 := by
    rintro ⟨q, hq⟩
    obtain ⟨⟨α, hα'⟩, rfl⟩ := Submodule.Quotient.mk_surjective subA q
    rw [LinearMap.mem_ker] at hq
    change subS.mkQ ⟨α, Submodule.mem_sup_left hα'⟩ = 0 at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨β, hβ, γ, ⟨f, rfl⟩, hαeq⟩ := Submodule.mem_sup.mp hq
    change β + k1x.diag F K f = α at hαeq
    have hfD' : f ∈ k3Y F K D' := by
      intro P
      have hsub : k1x.diag F K f = α - β := by
        rw [← hαeq]; abel
      have hmem : k1x.diag F K f ∈ k1x.ofDiv F K D' := by
        rw [hsub]; exact sub_mem hα' (k1x.k3y F K h hβ)
      exact hmem P
    refine ⟨⟨f, hfD'⟩, Subtype.ext ?_⟩
    change subA.mkQ ⟨k1x.diag F K f, fun P => hfD' P⟩ = subA.mkQ ⟨α, hα'⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change k1x.diag F K f - α ∈ k1x.ofDiv F K D
    have hdiff : k1x.diag F K f - α = -β := by rw [← hαeq]; abel
    rw [hdiff]; exact neg_mem hβ
  let eKer : QL ≃ₗ[F] LinearMap.ker ψ :=
    (Submodule.quotEquivOfEq _ _ hι0_ker.symm).trans (ι0.quotKerEquivOfSurjective hι0_surj)
  let eIm : (QA ⧸ LinearMap.ker ψ) ≃ₗ[F] QS := ψ.quotKerEquivOfSurjective hψ_surj
  have : FiniteDimensional F (LinearMap.ker ψ) := inferInstance
  have : FiniteDimensional F (QA ⧸ LinearMap.ker ψ) := inferInstance
  have : FiniteDimensional F QL := Module.Finite.equiv eKer.symm
  have : FiniteDimensional F QS := Module.Finite.equiv eIm
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hrank := Submodule.finrank_quotient_add_finrank (LinearMap.ker ψ)
  rw [eIm.finrank_eq, ← eKer.finrank_eq, hdimA] at hrank
  dsimp only [QL, QS, subL, subS] at hrank
  omega
instance k2o (D : Divisor F K) :
    FiniteDimensional F (k3Y F K D) := by
  have hne : Nonempty (HeightOneSpectrum (k1A F K)) := by
    have : Algebra.IsIntegral (k1y F) (k1A F K) :=
      IsIntegralClosure.isIntegral_algebra (k1y F) K
    have : (k2K F).asIdeal.IsMaximal := (k2K F).isMaximal
    obtain ⟨Q, hQmax, hQover⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := k1A F K) (k2K F).asIdeal
    have hQ0 : Q ≠ ⊥ := by
      intro hbot
      have hunder : Q.under (k1y F) = (k2K F).asIdeal := hQover.over.symm
      rw [hbot] at hunder
      apply (k2K F).ne_bot
      rw [← hunder, Ideal.under, Ideal.comap_bot_of_injective _
        (FaithfulSMul.algebraMap_injective (k1y F) (k1A F K))]
    exact ⟨⟨Q, hQmax.isPrime, hQ0⟩⟩
  obtain ⟨w⟩ := hne
  let m : ℤ := max 0 (Divisor.deg F K D) + 1
  let D₀ : Divisor F K := D - Finsupp.single (Sum.inr w) m
  have hle : D₀ ≤ D := by
    intro P
    rw [Finsupp.sub_apply]
    by_cases hP : P = Sum.inr w
    · subst hP; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hP]; omega
  have hdeg0 : Divisor.deg F K D₀ < 0 := by
    rw [Divisor.k1Z, Divisor.k1Y]
    have hpos : (1 : ℤ) ≤ (Place.deg F K (Sum.inr w) : ℤ) :=
      by exact_mod_cast Place.deg_pos F K (Sum.inr w)
    have hm : 0 ≤ max 0 (Divisor.deg F K D) := le_max_left _ _
    have hm' : Divisor.deg F K D ≤ max 0 (Divisor.deg F K D) := le_max_right _ _
    nlinarith
  have hbot : k3Y F K D₀ = ⊥ := k30 F K hdeg0
  have hfd_q := (k33 F K hle).1
  have hcomap : (k3Y F K D₀).comap (k3Y F K D).subtype = ⊥ := by
    rw [hbot, Submodule.comap_bot, Submodule.ker_subtype]
  let e : k3Y F K D ≃ₗ[F]
      (k3Y F K D ⧸ (k3Y F K D₀).comap (k3Y F K D).subtype) :=
    (Submodule.quotEquivOfEqBot _ hcomap).symm
  exact Module.Finite.equiv e.symm
noncomputable def k3V (D : Divisor F K) : ℕ :=
  Module.finrank F (k3Y F K D)
lemma k3W {D : Divisor F K} (hD : Divisor.deg F K D < 0) :
    k3V F K D = 0 := by
  simp [k3V, k30 F K hD]
lemma k3X [k1z F K] : k3V F K 0 = 1 := by
  let A0 : Subalgebra F K :=
    { carrier := (k3Y F K 0 : Set K)
      add_mem' := (k3Y F K 0).add_mem
      one_mem' := fun P => by
        change Place.val F K P 1 ≤ WithZero.exp ((0 : Divisor F K) P)
        simp
      mul_mem' := fun hf hg => by simpa using k32 F K hf hg
      algebraMap_mem' := fun c P => by
        change Place.val F K P (algebraMap F K c) ≤ WithZero.exp 0
        rw [WithZero.exp_zero]
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · rw [Place.k4h F K P hc] }
  have : FiniteDimensional F A0 := inferInstanceAs (FiniteDimensional F (k3Y F K 0))
  have hmem : ∀ f ∈ k3Y F K 0, f ∈ Set.range (algebraMap F K) := by
    intro f hf
    have hint : IsIntegral F (⟨f, hf⟩ : A0) := Algebra.IsIntegral.isIntegral (⟨f, hf⟩ : A0)
    have hintK : IsIntegral F f := IsIntegral.map A0.val hint
    exact k1z.k3x hintK.isAlgebraic
  have hspan : k3Y F K 0 = Submodule.span F ({(1 : K)} : Set K) := by
    apply le_antisymm
    · intro f hf
      obtain ⟨c, rfl⟩ := hmem f hf
      rw [Submodule.mem_span_singleton]
      exact ⟨c, by simp [Algebra.smul_def]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact A0.one_mem
  rw [k3V, hspan, finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)]
lemma k1R {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K]
    (S : Finset (HeightOneSpectrum R)) (f : S → K) (k : S → ℕ)
    (hf : ∀ v : S, v.1.valuation K (f v) ≤ 1) :
    ∃ y : R, ∀ v : S,
      v.1.valuation K (algebraMap R K y - f v) ≤ WithZero.exp (-(k v : ℤ)) := by
  classical
  have hlocal : ∀ v : S, ∃ yv : R,
      v.1.valuation K (algebraMap R K yv - f v) ≤ WithZero.exp (-(k v : ℤ)) := by
    intro v
    obtain ⟨yv, hyv⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer v.1 (hf v)
      (Units.mk0 (WithZero.exp (-(k v : ℤ))) WithZero.coe_ne_zero)
    exact ⟨yv, le_of_lt hyv⟩
  choose yv hyv using hlocal
  let I : S → Ideal R := fun v => v.1.asIdeal ^ (k v)
  have hpair : Pairwise fun u v : S => IsCoprime (I u) (I v) := by
    intro u v huv
    have hne : u.1.asIdeal ≠ v.1.asIdeal := fun h => huv (Subtype.ext (HeightOneSpectrum.ext h))
    have hcop : IsCoprime u.1.asIdeal v.1.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr (u.1.isMaximal.coprime_of_ne v.1.isMaximal hne)
    exact hcop.pow
  let e := Ideal.quotientInfRingEquivPiQuotient I hpair
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e.symm fun v => Ideal.Quotient.mk (I v) (yv v))
  refine ⟨y, fun v => ?_⟩
  have hev : Ideal.Quotient.mk (I v) y = Ideal.Quotient.mk (I v) (yv v) := by
    have h1 := congr_arg (fun z => e z v) hy
    simpa [e, Ideal.quotientInfRingEquivPiQuotient_mk_apply] using h1
  have hmem : y - yv v ∈ v.1.asIdeal ^ (k v) := Ideal.Quotient.eq.mp hev
  have hval_diff : v.1.valuation K (algebraMap R K y - algebraMap R K (yv v)) ≤
      WithZero.exp (-(k v : ℤ)) := by
    rw [← map_sub, HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_le_pow_iff_mem v.1 _ (k v)).mpr hmem
  have hsplit : algebraMap R K y - f v =
      (algebraMap R K y - algebraMap R K (yv v)) + (algebraMap R K (yv v) - f v) := by ring
  rw [hsplit]
  exact (Valuation.map_add (v.1.valuation K) _ _).trans (max_le hval_diff (hyv v))
lemma k2r (p : HeightOneSpectrum F[X]) :
    {v : HeightOneSpectrum (gfb F K) | v.asIdeal.under F[X] = p.asIdeal}.Finite := by
  have hmap_ne : p.asIdeal.map (algebraMap F[X] (gfb F K)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot p.ne_bot
  let S := (UniqueFactorizationMonoid.normalizedFactors
    (p.asIdeal.map (algebraMap F[X] (gfb F K)))).toFinset
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (gfb F K) => v.asIdeal)
      {v | v.asIdeal.under F[X] = p.asIdeal} :=
    fun _ _ _ _ h => HeightOneSpectrum.ext h
  refine Set.Finite.of_finite_image (f := fun v : HeightOneSpectrum (gfb F K) => v.asIdeal)
    (S.finite_toSet.subset ?_) hinj
  rintro _ ⟨v, hv, rfl⟩
  simp only [S, Finset.mem_coe, Multiset.mem_toFinset]
  have hle : p.asIdeal.map (algebraMap F[X] (gfb F K)) ≤ v.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr hv.ge
  exact (Ideal.mem_normalizedFactors_iff hmap_ne).mpr ⟨v.isPrime, hle⟩
lemma k1C (α : k1x F K) :
    ∃ z : K, ∀ v : HeightOneSpectrum (gfb F K), v.valuation K (α.val (Sum.inl v) - z) ≤ 1 := by
  classical
  have hbad_fin : {v : HeightOneSpectrum (gfb F K) | 1 < v.valuation K (α.val (Sum.inl v))}.Finite := by
    have hcof : {P : Place F K | ¬ Place.val F K P (α.val P) ≤ 1}.Finite :=
      Filter.eventually_cofinite.mp α.k1Q
    exact (hcof.preimage Sum.inl_injective.injOn).subset fun v hv => by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hv ⊢
      exact hv
  let S_bad : Finset (HeightOneSpectrum (gfb F K)) := hbad_fin.toFinset
  have hunder_ne : ∀ v : HeightOneSpectrum (gfb F K), v.asIdeal.under F[X] ≠ ⊥ := by
    intro v hbot
    have : Algebra.IsIntegral F[X] (gfb F K) := IsIntegralClosure.isIntegral_algebra F[X] K
    exact v.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
  let underP : HeightOneSpectrum (gfb F K) → HeightOneSpectrum F[X] :=
    fun v => ⟨v.asIdeal.under F[X], inferInstance, hunder_ne v⟩
  let P_bad : Finset (HeightOneSpectrum F[X]) := S_bad.image underP
  have hstep : ∀ p : HeightOneSpectrum F[X],
      ∃ zp : K,
        (∀ v : HeightOneSpectrum (gfb F K), underP v = p →
          v.valuation K (α.val (Sum.inl v) - zp) ≤ 1) ∧
        (∀ v : HeightOneSpectrum (gfb F K), underP v ≠ p →
          v.valuation K zp ≤ 1) := by
    intro p
    obtain ⟨π, hπ_gen⟩ := IsPrincipalIdealRing.principal p.asIdeal
    have hπ_span : p.asIdeal = Ideal.span ({π} : Set F[X]) := by
      simpa [Ideal.submodule_span_eq] using hπ_gen
    have hπ0 : π ≠ 0 := by
      intro h0; apply p.ne_bot; rw [hπ_span, h0, Ideal.span_singleton_zero]
    have hπ : p.intValuation π = WithZero.exp (-1) := p.intValuation_singleton hπ0 hπ_span
    have hπK0 : algebraMap F[X] K π ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]
      exact (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hπ0)
    let Tp : Finset (HeightOneSpectrum (gfb F K)) := (k2r F K p).toFinset
    have hTp_mem : ∀ v, v ∈ Tp ↔ underP v = p := fun v => by
      simp [Tp, underP, HeightOneSpectrum.ext_iff]
    let N : ℕ := Tp.sup fun v => (WithZero.log (v.valuation K (α.val (Sum.inl v)))).toNat
    have hval_π : ∀ v ∈ Tp,
        v.valuation K (algebraMap F[X] K π) =
          WithZero.exp (-(v.asIdeal.ramificationIdx F[X] : ℤ)) := by
      intro v hv
      have huv : underP v = p := (hTp_mem v).mp hv
      have : v.asIdeal.LiesOver p.asIdeal := ⟨(congr_arg HeightOneSpectrum.asIdeal huv).symm⟩
      rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) K,
        ← HeightOneSpectrum.valuation_liesOver (A := F[X]) (K := RatFunc F) (L := K) p v,
        HeightOneSpectrum.valuation_of_algebraMap, hπ, ← WithZero.exp_nsmul]
      simp
    have hval_mul : ∀ v : Tp,
        v.1.valuation K (algebraMap F[X] K (π ^ N) * α.val (Sum.inl v.1)) ≤ 1 := by
      intro ⟨v, hv⟩
      rcases eq_or_ne (α.val (Sum.inl v)) 0 with h0 | hne
      · simp [h0]
      · have he_pos : 1 ≤ v.asIdeal.ramificationIdx F[X] := by
          have huv : underP v = p := (hTp_mem v).mp hv
          have : v.asIdeal.LiesOver p.asIdeal := ⟨(congr_arg HeightOneSpectrum.asIdeal huv).symm⟩
          exact Ideal.ramificationIdx_pos_of_isDedekindDomain' v.asIdeal p.ne_bot
        have hlog_le : WithZero.log (v.valuation K (α.val (Sum.inl v))) ≤ (N : ℤ) := by
          have h1 : (WithZero.log (v.valuation K (α.val (Sum.inl v)))).toNat ≤ N :=
            Finset.le_sup (f := fun u => (WithZero.log (u.valuation K (α.val (Sum.inl u)))).toNat) hv
          omega
        have hval_ne : v.valuation K (α.val (Sum.inl v)) ≠ 0 :=
          (Valuation.ne_zero_iff (v.valuation K)).mpr hne
        rw [map_mul, map_pow, map_pow, hval_π v hv, ← WithZero.exp_nsmul,
          ← WithZero.exp_log hval_ne, ← WithZero.exp_add,
          ← WithZero.exp_zero, WithZero.exp_le_exp]
        simp only [nsmul_eq_mul, mul_neg]
        nlinarith
    obtain ⟨y, hy⟩ := k1R K Tp
      (fun v => algebraMap F[X] K (π ^ N) * α.val (Sum.inl v.1))
      (fun v => N * v.1.asIdeal.ramificationIdx F[X]) hval_mul
    refine ⟨algebraMap (gfb F K) K y / algebraMap F[X] K (π ^ N), ?_, ?_⟩
    · intro v huv
      have hv : v ∈ Tp := (hTp_mem v).mpr huv
      have hπN : algebraMap F[X] K (π ^ N) ≠ 0 := by rw [map_pow]; exact pow_ne_zero N hπK0
      have hdiv : α.val (Sum.inl v) - algebraMap (gfb F K) K y / algebraMap F[X] K (π ^ N) =
          -(algebraMap (gfb F K) K y - algebraMap F[X] K (π ^ N) * α.val (Sum.inl v)) /
            algebraMap F[X] K (π ^ N) := by
        field_simp [hπN]; ring
      rw [hdiv, map_div₀, Valuation.map_neg]
      have hden : v.valuation K (algebraMap F[X] K (π ^ N)) =
          WithZero.exp (-((N * v.asIdeal.ramificationIdx F[X] : ℕ) : ℤ)) := by
        rw [map_pow, map_pow, hval_π v hv, ← WithZero.exp_nsmul]
        simp [Nat.cast_mul]
      rw [hden]
      have ad4 := hy ⟨v, hv⟩
      rw [div_le_one₀ (by simp)]
      exact ad4
    · intro v hne
      have hπ_unit : v.valuation K (algebraMap F[X] K π) = 1 := by
        rw [IsScalarTower.algebraMap_apply F[X] (gfb F K) K,
          HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
        intro hmem
        apply hne
        apply HeightOneSpectrum.ext
        have hunder_le : p.asIdeal ≤ v.asIdeal.under F[X] := by
          rw [hπ_span, Ideal.span_singleton_le_iff_mem]
          exact hmem
        exact (p.isMaximal.eq_of_le (v.isPrime.under F[X]).ne_top hunder_le).symm
      rw [map_div₀, map_pow, map_pow, hπ_unit, one_pow, div_one]
      exact v.valuation_le_one y
  choose zp hzp_same hzp_other using hstep
  refine ⟨∑ p ∈ P_bad, zp p, fun v => ?_⟩
  by_cases hv : underP v ∈ P_bad
  · have hsplit : α.val (Sum.inl v) - ∑ p ∈ P_bad, zp p =
        (α.val (Sum.inl v) - zp (underP v)) - ∑ p ∈ P_bad.erase (underP v), zp p := by
      rw [← Finset.add_sum_erase _ _ hv]; ring
    rw [hsplit]
    refine (Valuation.map_sub (v.valuation K) _ _).trans (max_le (hzp_same (underP v) v rfl) ?_)
    exact (v.valuation K).map_sum_le fun p hp =>
      hzp_other p v (Ne.symm (Finset.ne_of_mem_erase hp))
  · have hα_le : v.valuation K (α.val (Sum.inl v)) ≤ 1 := by
      by_contra hlt
      push Not at hlt
      have hvS : v ∈ S_bad := (Set.Finite.mem_toFinset _).mpr hlt
      exact hv (Finset.mem_image_of_mem underP hvS)
    refine (Valuation.map_sub (v.valuation K) _ _).trans (max_le hα_le ?_)
    exact (v.valuation K).map_sum_le fun p hp =>
      hzp_other p v (fun heq => hv (heq ▸ hp))
lemma k3K (r : RatFunc F) :
    ∃ (q : F[X]) (s : RatFunc F),
      r = algebraMap F[X] (RatFunc F) q + s ∧ k2S F s < 1 := by
  induction r using RatFunc.induction_on with
  | f p d hd =>
    refine ⟨p / d, algebraMap F[X] (RatFunc F) (p % d) / algebraMap F[X] (RatFunc F) d, ?_, ?_⟩
    · have hd' : algebraMap F[X] (RatFunc F) d ≠ 0 := by simpa using hd
      rw [eq_comm, add_div_eq_mul_add_div _ _ hd', ← map_mul, ← map_add]
      congr 2
      have := EuclideanDomain.div_add_mod p d
      rwa [mul_comm] at this
    · rcases eq_or_ne (p % d) 0 with h0 | hne
      · simp [h0]
      · rw [map_div₀, k20 hne, k20 hd,
          ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        have hd_pos : 0 < d.natDegree := by
          by_contra h0
          have hdeg0 : d.natDegree = 0 := by omega
          have hunit : IsUnit d := Polynomial.isUnit_iff_degree_eq_zero.mpr
            (by rw [Polynomial.degree_eq_natDegree hd, hdeg0]; rfl)
          have hmod0 : p % d = 0 := EuclideanDomain.mod_eq_zero.mpr hunit.dvd
          exact hne hmod0
        have := Polynomial.natDegree_mod_lt p (Nat.ne_of_gt hd_pos)
        omega
lemma k18 {ι : Type*} (s : Finset ι) (f : ι → Divisor F K) (P : Place F K) :
    (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, Finsupp.add_apply, ih]
lemma k1D (f : HeightOneSpectrum (k1A F K) → K) :
    ∃ y : K, ∀ w : HeightOneSpectrum (k1A F K), w.valuation K (f w - y) ≤ 1 := by
  classical
  have : Finite (HeightOneSpectrum (k1A F K)) := k2q F K
  let S_inf : Finset (HeightOneSpectrum (k1A F K)) :=
    (Set.finite_univ : (Set.univ : Set (HeightOneSpectrum (k1A F K))).Finite).toFinset
  have hS_mem : ∀ w, w ∈ S_inf := fun w => (Set.Finite.mem_toFinset _).mpr trivial
  let N : ℕ := S_inf.sup fun w => (WithZero.log (w.valuation K (f w))).toNat
  have hval_tInv : ∀ w : HeightOneSpectrum (k1A F K),
      w.valuation K (algebraMap (k1y F) K (k39 F)) =
        WithZero.exp (-(w.asIdeal.ramificationIdx (k1y F) : ℤ)) := by
    intro w
    have := k2M F K w
    rw [IsScalarTower.algebraMap_apply (k1y F) (RatFunc F) K,
      ← HeightOneSpectrum.valuation_liesOver (A := k1y F) (K := RatFunc F) (L := K)
        (k2K F) w,
      k2L]
    change k2S F (RatFunc.X : RatFunc F)⁻¹ ^ w.asIdeal.ramificationIdx (k1y F) = _
    rw [k2W, ← WithZero.exp_nsmul]
    simp
  have hβ_mul : ∀ w : S_inf,
      w.1.valuation K (algebraMap (k1y F) K ((k39 F) ^ N) * f w.1) ≤ 1 := by
    intro ⟨w, hw⟩
    rcases eq_or_ne (f w) 0 with h0 | hne
    · simp [h0]
    · have := k2M F K w
      have he_pos : 1 ≤ w.asIdeal.ramificationIdx (k1y F) :=
        Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal (k2K F).ne_bot
      have hlog_le : WithZero.log (w.valuation K (f w)) ≤ (N : ℤ) := by
        have h1 : (WithZero.log (w.valuation K (f w))).toNat ≤ N :=
          Finset.le_sup (f := fun u => (WithZero.log (u.valuation K (f u))).toNat) hw
        omega
      have hval_ne : w.valuation K (f w) ≠ 0 :=
        (Valuation.ne_zero_iff (w.valuation K)).mpr hne
      rw [map_mul, map_pow, map_pow, hval_tInv w, ← WithZero.exp_nsmul,
        ← WithZero.exp_log hval_ne, ← WithZero.exp_add,
        ← WithZero.exp_zero, WithZero.exp_le_exp]
      simp only [nsmul_eq_mul, mul_neg]
      nlinarith
  obtain ⟨y_int, hy_int⟩ := k1R K S_inf
    (fun w => algebraMap (k1y F) K ((k39 F) ^ N) * f w.1)
    (fun w => N * w.1.asIdeal.ramificationIdx (k1y F)) hβ_mul
  refine ⟨algebraMap (k1A F K) K y_int / algebraMap (k1y F) K ((k39 F) ^ N), fun w => ?_⟩
  have htN : algebraMap (k1y F) K ((k39 F) ^ N) ≠ 0 := by
    rw [map_pow, IsScalarTower.algebraMap_apply (k1y F) (RatFunc F) K]
    exact pow_ne_zero N ((map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr
      (inv_ne_zero RatFunc.X_ne_zero))
  have hdiv : f w - algebraMap (k1A F K) K y_int / algebraMap (k1y F) K ((k39 F) ^ N) =
      -(algebraMap (k1A F K) K y_int -
        algebraMap (k1y F) K ((k39 F) ^ N) * f w) /
        algebraMap (k1y F) K ((k39 F) ^ N) := by
    field_simp [htN]; ring
  rw [hdiv, map_div₀, Valuation.map_neg]
  have hden : w.valuation K (algebraMap (k1y F) K ((k39 F) ^ N)) =
      WithZero.exp (-((N * w.asIdeal.ramificationIdx (k1y F) : ℕ) : ℤ)) := by
    rw [map_pow, map_pow, hval_tInv w, ← WithZero.exp_nsmul]
    simp [Nat.cast_mul]
  rw [hden, div_le_one₀ (by simp)]
  exact hy_int ⟨w, hS_mem w⟩
lemma k2f :
    ∃ D_M : Divisor F K, 0 ≤ D_M ∧ k1x.k38 F K D_M = ⊤ := by
  classical
  have : Finite (HeightOneSpectrum (k1A F K)) := k2q F K
  let S_inf : Finset (HeightOneSpectrum (k1A F K)) :=
    (Set.finite_univ : (Set.univ : Set (HeightOneSpectrum (k1A F K))).Finite).toFinset
  have hS_inf : ∀ w, w ∈ S_inf := fun w => (Set.Finite.mem_toFinset _).mpr trivial
  let ι := Module.Free.ChooseBasisIndex F[X] (gfb F K)
  let u : Basis ι F[X] (gfb F K) := Module.Free.chooseBasis F[X] (gfb F K)
  have : Finite ι := Module.Finite.finite_basis u
  let S_ι : Finset ι := (Set.finite_univ : (Set.univ : Set ι).Finite).toFinset
  have hS_ι : ∀ i, i ∈ S_ι := fun i => (Set.Finite.mem_toFinset _).mpr trivial
  have : IsLocalization (Algebra.algebraMapSubmonoid (gfb F K) F[X]⁰) K :=
    IsIntegralClosure.isLocalization F[X] (RatFunc F) K (gfb F K)
  let uK : Basis ι (RatFunc F) K := u.localizationLocalization (RatFunc F) F[X]⁰ K
  let gM : ι × HeightOneSpectrum (k1A F K) → ℕ := fun p =>
    (WithZero.log (p.2.valuation K (algebraMap (gfb F K) K (u p.1)))).toNat
  let M : ℕ := (S_ι ×ˢ S_inf).sup gM
  have hM_le : ∀ (i : ι) (w : HeightOneSpectrum (k1A F K)), gM (i, w) ≤ M := fun i w =>
    Finset.le_sup (f := gM) (Finset.mem_product.mpr ⟨hS_ι i, hS_inf w⟩)
  let D_M : Divisor F K := ∑ w ∈ S_inf, Finsupp.single (Sum.inr w) (M : ℤ)
  have hDM_nonneg : 0 ≤ D_M := by
    intro P
    rw [Finsupp.zero_apply]
    simp only [D_M, k18]
    exact Finset.sum_nonneg fun w _ => by
      by_cases h : P = Sum.inr w
      · subst h; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne h]
  have hDM_inl : ∀ v : HeightOneSpectrum (gfb F K), D_M (Sum.inl v) = 0 := fun v => by
    simp only [D_M, k18]
    exact Finset.sum_eq_zero fun w _ => Finsupp.single_eq_of_ne (by simp)
  have hDM_inr : ∀ w : HeightOneSpectrum (k1A F K), D_M (Sum.inr w) = (M : ℤ) := fun w => by
    simp only [D_M, k18]
    rw [Finset.sum_eq_single w]
    · exact Finsupp.single_eq_same
    · intro w' _ hne; exact Finsupp.single_eq_of_ne (fun h => hne (Sum.inr.inj h).symm)
    · intro hnot; exact absurd (hS_inf w) hnot
  refine ⟨D_M, hDM_nonneg, ?_⟩
  rw [eq_top_iff]
  intro α _
  obtain ⟨z₁, hz₁⟩ := k1C F K α
  let β : k1x F K := α - k1x.diag F K z₁
  obtain ⟨y, hy_approx⟩ := k1D F K (fun w => β.val (Sum.inr w))
  choose q s hqs hs_lt using fun i : ι => k3K F (uK.repr y i)
  let z₂_int : gfb F K := ∑ i ∈ S_ι, q i • u i
  let z₂ : K := algebraMap (gfb F K) K z₂_int
  have huK_apply : ∀ i : ι, uK i = algebraMap (gfb F K) K (u i) := fun i =>
    Basis.localizationLocalization_apply (RatFunc F) F[X]⁰ K u i
  have hy_sub_z₂ : y - z₂ = ∑ i ∈ S_ι, (s i) • uK i := by
    have hsupp : (uK.repr y).support ⊆ S_ι := fun i _ => hS_ι i
    have hy_eq : y = ∑ i ∈ S_ι, (uK.repr y i) • uK i := by
      conv_lhs => rw [← uK.linearCombination_repr y]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_subset hsupp fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    have hz₂_eq : z₂ = ∑ i ∈ S_ι, (algebraMap F[X] (RatFunc F) (q i)) • uK i := by
      simp only [z₂, z₂_int, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply F[X] (gfb F K) K,
        IsScalarTower.algebraMap_apply F[X] (RatFunc F) K, huK_apply i]
    rw [hy_eq, hz₂_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hqs i, add_smul, add_sub_cancel_left]
  have hmem_DM : α - k1x.diag F K (z₁ + z₂) ∈ k1x.ofDiv F K D_M := by
    intro P
    have hdiff : (α - k1x.diag F K (z₁ + z₂)).val P = β.val P - z₂ := by
      simp only [β, k1x.val_sub, k1x.k14]; ring
    rw [hdiff]
    cases P with
    | inl v =>
      rw [hDM_inl v, WithZero.exp_zero]
      exact (Valuation.map_sub (v.valuation K) _ _).trans (max_le (hz₁ v) (v.valuation_le_one z₂_int))
    | inr w =>
      rw [hDM_inr w]
      have hrew : β.val (Sum.inr w) - z₂ = (β.val (Sum.inr w) - y) + (y - z₂) := by ring
      rw [hrew]
      refine (Valuation.map_add (w.valuation K) _ _).trans (max_le ?_ ?_)
      · exact (hy_approx w).trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
      · rw [hy_sub_z₂]
        refine (w.valuation K).map_sum_le fun i _ => ?_
        rw [Algebra.smul_def, map_mul]
        have hs_val : w.valuation K (algebraMap (RatFunc F) K (s i)) ≤ 1 := by
          have := k2M F K w
          rw [← HeightOneSpectrum.valuation_liesOver (A := k1y F) (K := RatFunc F) (L := K)
            (k2K F) w, k2L]
          exact pow_le_one₀ zero_le (le_of_lt (hs_lt i))
        have hu_val : w.valuation K (uK i) ≤ WithZero.exp (M : ℤ) := by
          rw [huK_apply i]
          rcases eq_or_ne (algebraMap (gfb F K) K (u i)) 0 with h0 | hne
          · simp [h0]
          · have hval_ne : w.valuation K (algebraMap (gfb F K) K (u i)) ≠ 0 :=
              (Valuation.ne_zero_iff (w.valuation K)).mpr hne
            rw [← WithZero.exp_log hval_ne, WithZero.exp_le_exp]
            have hle : (WithZero.log (w.valuation K (algebraMap (gfb F K) K (u i)))).toNat ≤ M :=
              hM_le i w
            omega
        calc w.valuation K (algebraMap (RatFunc F) K (s i)) * w.valuation K (uK i)
            ≤ 1 * WithZero.exp (M : ℤ) := mul_le_mul' hs_val hu_val
          _ = WithZero.exp (M : ℤ) := one_mul _
  have hα_eq : α = (α - k1x.diag F K (z₁ + z₂)) + k1x.diag F K (z₁ + z₂) := by abel
  rw [hα_eq]
  exact Submodule.add_mem_sup hmem_DM (LinearMap.mem_range.mpr ⟨z₁ + z₂, rfl⟩)
instance k2l (D : Divisor F K) :
    FiniteDimensional F (k1x F K ⧸ k1x.k38 F K D) := by
  obtain ⟨D_M, _, htop⟩ := k2f F K
  let D₁ : Divisor F K := D ⊔ D_M
  have hle1 : D ≤ D₁ := le_sup_left
  have hleM : D_M ≤ D₁ := le_sup_right
  have htop1 : k1x.k38 F K D₁ = ⊤ :=
    eq_top_iff.mpr (htop.ge.trans (sup_le_sup_right (k1x.k3y F K hleM) _))
  have hfd_step : FiniteDimensional F
      (k1x.k38 F K D₁ ⧸ (k1x.k38 F K D).comap (k1x.k38 F K D₁).subtype) :=
    (k33 F K hle1).2.1
  let f : k1x F K →ₗ[F]
      (k1x.k38 F K D₁ ⧸ (k1x.k38 F K D).comap (k1x.k38 F K D₁).subtype) :=
    { toFun := fun α => Submodule.Quotient.mk ⟨α, htop1 ▸ Submodule.mem_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf_ker : LinearMap.ker f = k1x.k38 F K D := by
    ext α
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk ⟨α, _⟩ =
      (0 : k1x.k38 F K D₁ ⧸ (k1x.k38 F K D).comap (k1x.k38 F K D₁).subtype) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨⟨α, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨α, rfl⟩
  exact Module.Finite.equiv ((Submodule.quotEquivOfEq _ _ hf_ker.symm).trans
    (f.quotKerEquivOfSurjective hf_surj)).symm
noncomputable def k36 (D : Divisor F K) : ℕ :=
  Module.finrank F (k1x F K ⧸ k1x.k38 F K D)
noncomputable def k2z : ℕ :=
  k36 F K 0
lemma k19 {D D' : Divisor F K} (h : D ≤ D') :
    ((k3V F K D' : ℤ) - (k36 F K D' : ℤ)) -
      ((k3V F K D : ℤ) - (k36 F K D : ℤ)) =
      Divisor.deg F K D' - Divisor.deg F K D := by
  have hstep := (k33 F K h).2.2
  have hL_le : k3Y F K D ≤ k3Y F K D' := k31 F K h
  have hL_add : Module.finrank F (k3Y F K D' ⧸ (k3Y F K D).comap (k3Y F K D').subtype) +
      k3V F K D = k3V F K D' := by
    have h1 := Submodule.finrank_quotient_add_finrank ((k3Y F K D).comap (k3Y F K D').subtype)
    have h2 : Module.finrank F ((k3Y F K D).comap (k3Y F K D').subtype) = k3V F K D := by
      let e : k3Y F K D ≃ₗ[F] ((k3Y F K D).comap (k3Y F K D').subtype) :=
        { toFun := fun x => ⟨⟨x.1, hL_le x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq.symm
    rw [h2] at h1
    exact h1
  have hS_le : k1x.k38 F K D ≤ k1x.k38 F K D' :=
    sup_le_sup_right (k1x.k3y F K h) _
  have hS_add : k36 F K D' +
      Module.finrank F
        (k1x.k38 F K D' ⧸ (k1x.k38 F K D).comap (k1x.k38 F K D').subtype) =
      k36 F K D := by
    let Q := k1x F K ⧸ k1x.k38 F K D
    let subQ : Submodule F Q := (k1x.k38 F K D').map (k1x.k38 F K D).mkQ
    have hq1 : (Q ⧸ subQ) ≃ₗ[F] (k1x F K ⧸ k1x.k38 F K D') :=
      Submodule.quotientQuotientEquivQuotient (k1x.k38 F K D) (k1x.k38 F K D') hS_le
    have hq2 : subQ ≃ₗ[F]
        (k1x.k38 F K D' ⧸ (k1x.k38 F K D).comap (k1x.k38 F K D').subtype) := by
      let incl : k1x.k38 F K D' →ₗ[F] subQ :=
        { toFun := fun x => ⟨(k1x.k38 F K D).mkQ x.1, Submodule.mem_map_of_mem x.2⟩
          map_add' := fun x y => Subtype.ext (map_add (k1x.k38 F K D).mkQ x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul (k1x.k38 F K D).mkQ c x.1) }
      have hker : LinearMap.ker incl =
          (k1x.k38 F K D).comap (k1x.k38 F K D').subtype := by
        ext ⟨x, hx⟩
        rw [LinearMap.mem_ker, Subtype.ext_iff]
        change (k1x.k38 F K D).mkQ x = 0 ↔ x ∈ k1x.k38 F K D
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hsurj : Function.Surjective incl := by
        rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
      exact (incl.quotKerEquivOfSurjective hsurj).symm.trans (Submodule.quotEquivOfEq _ _ hker)
    have hadd := Submodule.finrank_quotient_add_finrank subQ
    rw [hq1.finrank_eq, hq2.finrank_eq] at hadd
    exact hadd
  have hdeg_nonneg : 0 ≤ Divisor.deg F K D' - Divisor.deg F K D :=
    sub_nonneg.mpr (Divisor.k1V F K h)
  omega
theorem k3U [k1z F K] (D : Divisor F K) :
    (k3V F K D : ℤ) - (k36 F K D : ℤ) =
      Divisor.deg F K D + 1 - (k2z F K : ℤ) := by
  let D₁ : Divisor F K := D ⊔ 0
  have h1 := k19 F K (le_sup_left : D ≤ D₁)
  have h2 := k19 F K (le_sup_right : (0 : Divisor F K) ≤ D₁)
  rw [k3X F K, Divisor.deg_zero] at h2
  change ((k3V F K D₁ : ℤ) - (k36 F K D₁ : ℤ)) -
      ((1 : ℤ) - (k2z F K : ℤ)) = Divisor.deg F K D₁ - 0 at h2
  dsimp only [D₁] at h1 h2
  omega
lemma k2g : Nonempty (HeightOneSpectrum (k1A F K)) := by
  have : Algebra.IsIntegral (k1y F) (k1A F K) :=
    IsIntegralClosure.isIntegral_algebra (k1y F) K
  have : (k2K F).asIdeal.IsMaximal := (k2K F).isMaximal
  obtain ⟨Q, hQmax, hQover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := k1A F K) (k2K F).asIdeal
  have hQ0 : Q ≠ ⊥ := by
    intro hbot
    have hunder : Q.under (k1y F) = (k2K F).asIdeal := hQover.over.symm
    rw [hbot] at hunder
    apply (k2K F).ne_bot
    rw [← hunder, Ideal.under, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective (k1y F) (k1A F K))]
  exact ⟨⟨Q, hQmax.isPrime, hQ0⟩⟩
noncomputable def k2N :
    F ≃ₗ[F] (k1y F ⧸ (k2K F).asIdeal) := by
  let φ : F →ₗ[F] (k1y F ⧸ (k2K F).asIdeal) :=
    Algebra.linearMap F (k1y F ⧸ (k2K F).asIdeal)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    have hmem : algebraMap F (k1y F) c ∈ (k2K F).asIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp hc
    have hunit : IsUnit (algebraMap F (k1y F) c) :=
      (IsUnit.mk0 c hc0).map (algebraMap F (k1y F))
    exact (k2K F).isMaximal.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
  have hsurj : Function.Surjective φ := by
    have : FiniteDimensional F (k1y F ⧸ (k2K F).asIdeal) :=
      Module.finite_of_finrank_pos (by rw [k2v]; exact Nat.one_pos)
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, k2v]
  exact LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
noncomputable def k2a : k1y F →ₗ[F] F :=
  (k2N F).symm.toLinearMap.comp
    (Ideal.Quotient.mkₐ F (k2K F).asIdeal).toLinearMap
lemma k2b (c : F) : k2a F (algebraMap F (k1y F) c) = c := by
  change (k2N F).symm (k2N F c) = c
  exact (k2N F).symm_apply_apply c
lemma k2d : k2a F 1 = 1 := by
  simpa using k2b F 1
lemma k2c (u : k1y F) :
    k2a F u = 0 ↔ k2S F u.1 < 1 := by
  have h1 : k2a F u = 0 ↔ u ∈ (k2K F).asIdeal := by
    change (k2N F).symm (Ideal.Quotient.mk (k2K F).asIdeal u) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  rw [h1]
  have h2 : u ∈ (k2K F).asIdeal ↔
      (k2K F).valuation (RatFunc F) u.1 < 1 := by
    rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := RatFunc F)]
    rfl
  rw [h2, k2L]
noncomputable def k3J : Submodule F (RatFunc F) where
  carrier := Set.range (algebraMap F[X] (RatFunc F))
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨p, rfl⟩
    refine ⟨Polynomial.C c * p, ?_⟩
    rw [map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
    rfl
noncomputable def k3I : Submodule F (RatFunc F) where
  carrier := { r : RatFunc F | k2S F r < 1 }
  zero_mem' := by simp
  add_mem' ha hb := (Valuation.map_add (k2S F) _ _).trans_lt (max_lt ha hb)
  smul_mem' c r hr := by
    change k2S F (c • r) < 1
    rw [Algebra.smul_def, map_mul]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hc1 : k2S F (algebraMap F (RatFunc F) c) = 1 := by
        rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
        change k2S F (algebraMap F[X] (RatFunc F) (Polynomial.C c)) = 1
        rw [k20 (Polynomial.C_ne_zero.mpr hc), Polynomial.natDegree_C]
        simp
      rw [hc1, one_mul]; exact hr
lemma k3l : IsCompl (k3J F) (k3I F) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro r ⟨q, rfl⟩ hr
    change k2S F (algebraMap F[X] (RatFunc F) q) < 1 at hr
    by_cases hq : q = 0
    · simp [hq]
    · rw [k20 hq, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hr
      omega
  · rw [codisjoint_iff, eq_top_iff]
    intro r _
    obtain ⟨q, s, rfl, hs⟩ := k3K F r
    exact Submodule.add_mem_sup ⟨q, rfl⟩ hs
noncomputable def k3L : RatFunc F →ₗ[F] F :=
  let resNeg : k3I F →ₗ[F] F :=
    { toFun := fun s => k2a F ⟨RatFunc.X * s.1, by
        change k2S F (RatFunc.X * s.1) ≤ 1
        have hs1 : k2S F s.1 ≤ WithZero.exp (-1) :=
          (k4q _).mp s.2
        rw [map_mul, k2V]
        calc WithZero.exp (1 : ℤ) * k2S F s.1
            ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) := mul_le_mul' le_rfl hs1
          _ = 1 := by rw [← WithZero.exp_add]; simp⟩
      map_add' := fun s₁ s₂ => by
        rw [← map_add]; congr 1; apply Subtype.ext; exact mul_add _ _ _
      map_smul' := fun c s => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
        change RatFunc.X * (c • s.1) = (c • (⟨RatFunc.X * s.1, _⟩ : k1y F)).1
        rw [Algebra.smul_def, Algebra.smul_def]
        change RatFunc.X * (algebraMap F (RatFunc F) c * s.1) =
          algebraMap (k1y F) (RatFunc F) (algebraMap F (k1y F) c) * (RatFunc.X * s.1)
        rw [← IsScalarTower.algebraMap_apply F (k1y F) (RatFunc F)]
        ring }
  resNeg.comp ((LinearMap.snd F (k3J F) (k3I F)).comp
    (Submodule.prodEquivOfIsCompl (k3J F) (k3I F)
      (k3l F)).symm.toLinearMap)
lemma k3Q (q : F[X]) :
    k3L F (algebraMap F[X] (RatFunc F) q) = 0 := by
  have he : (Submodule.prodEquivOfIsCompl (k3J F) (k3I F)
      (k3l F)).symm (algebraMap F[X] (RatFunc F) q) =
      (⟨algebraMap F[X] (RatFunc F) q, ⟨q, rfl⟩⟩, 0) :=
    (Submodule.prodEquivOfIsCompl _ _ _).symm_apply_eq.mpr (by simp)
  dsimp only [k3L, LinearMap.comp_apply, LinearMap.snd_apply, LinearEquiv.coe_coe]
  rw [he]
  exact map_zero _
lemma k3P {s : RatFunc F} (hs : k2S F s < 1) :
    k3L F s = k2a F ⟨RatFunc.X * s, by
      change k2S F (RatFunc.X * s) ≤ 1
      have hs1 : k2S F s ≤ WithZero.exp (-1) := (k4q _).mp hs
      rw [map_mul, k2V]
      calc WithZero.exp (1 : ℤ) * k2S F s
          ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) := mul_le_mul' le_rfl hs1
        _ = 1 := by rw [← WithZero.exp_add]; simp⟩ := by
  have he : (Submodule.prodEquivOfIsCompl (k3J F) (k3I F)
      (k3l F)).symm s = (0, ⟨s, hs⟩) :=
    (Submodule.prodEquivOfIsCompl _ _ _).symm_apply_eq.mpr (by simp)
  dsimp only [k3L, LinearMap.comp_apply, LinearMap.snd_apply, LinearEquiv.coe_coe]
  rw [he]
  rfl
lemma k3N {r : RatFunc F} (hr : k2S F r ≤ WithZero.exp (-2)) :
    k3L F r = 0 := by
  have hlt : k2S F r < 1 := hr.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  rw [k3P F hlt, k2c]
  change k2S F (RatFunc.X * r) < 1
  rw [map_mul, k2V]
  calc WithZero.exp (1 : ℤ) * k2S F r
      ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-2 : ℤ) := mul_le_mul' le_rfl hr
    _ = WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add]; congr 1
    _ < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
lemma k3O {r : RatFunc F} (hr : k2S F r = WithZero.exp (-1)) :
    k3L F r ≠ 0 := by
  have hlt : k2S F r < 1 := by rw [hr, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  rw [k3P F hlt, ne_eq, k2c]
  change ¬ k2S F (RatFunc.X * r) < 1
  rw [map_mul, k2V, hr, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  exact lt_irrefl 1
lemma k3M {π : F[X]} (hπ : π.Monic) (hdeg : 1 ≤ π.natDegree) :
    k3L F (algebraMap F[X] (RatFunc F) (X ^ (π.natDegree - 1)) /
      algebraMap F[X] (RatFunc F) π) = 1 := by
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπR0 : algebraMap F[X] (RatFunc F) π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hπ0
  let r : RatFunc F := algebraMap F[X] (RatFunc F) (X ^ (π.natDegree - 1)) /
    algebraMap F[X] (RatFunc F) π
  have hr_val : k2S F r = WithZero.exp (-1) := by
    rw [map_div₀, k20 (pow_ne_zero _ Polynomial.X_ne_zero),
      k20 hπ0, Polynomial.natDegree_X_pow, ← WithZero.exp_sub]
    congr 1; omega
  have hlt : k2S F r < 1 := by rw [hr_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  rw [k3P F hlt]
  have hX_eq : RatFunc.X = algebraMap F[X] (RatFunc F) Polynomial.X := rfl
  have hdiff_lt : k2S F (RatFunc.X * r - 1) < 1 := by
    have hsub : RatFunc.X * r - 1 =
        algebraMap F[X] (RatFunc F) (Polynomial.X ^ π.natDegree - π) /
          algebraMap F[X] (RatFunc F) π := by
      simp only [r, hX_eq]
      rw [mul_div_assoc', ← map_mul, ← pow_succ', Nat.sub_add_cancel hdeg,
        div_sub_one hπR0, ← map_sub]
    rw [hsub]
    rcases eq_or_ne (Polynomial.X ^ π.natDegree - π) 0 with h0 | hne
    · simp [h0]
    · rw [map_div₀, k20 hne, k20 hπ0,
        ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      have hlt_deg : (Polynomial.X ^ π.natDegree - π).natDegree < π.natDegree := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hne]
        have hdeg_le : (Polynomial.X ^ π.natDegree - π).degree ≤ (π.natDegree : WithBot ℕ) := by
          refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
          · rw [Polynomial.degree_X_pow]
          · exact Polynomial.degree_le_natDegree
        refine lt_of_le_of_ne hdeg_le fun heq => ?_
        have hcoeff : (Polynomial.X ^ π.natDegree - π).coeff π.natDegree = 0 := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, ← Polynomial.leadingCoeff,
            hπ.leadingCoeff, sub_self]
        have hnat : (Polynomial.X ^ π.natDegree - π).natDegree = π.natDegree :=
          Polynomial.natDegree_eq_of_degree_eq_some heq
        have hlc : (Polynomial.X ^ π.natDegree - π).leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr hne
        rw [Polynomial.leadingCoeff, hnat] at hlc
        exact hlc hcoeff
      omega
  let u : k1y F := ⟨RatFunc.X * r, by
    change k2S F (RatFunc.X * r) ≤ 1
    rw [map_mul, k2V, hr_val, ← WithZero.exp_add]; simp⟩
  have hsub0 : k2a F (u - 1) = 0 := (k2c F (u - 1)).mpr hdiff_lt
  rw [map_sub, sub_eq_zero, k2d] at hsub0
  exact hsub0
lemma k2h {p : HeightOneSpectrum F[X]} {r : RatFunc F}
    (hp : p.valuation (RatFunc F) r = WithZero.exp 1)
    (hq : ∀ q : HeightOneSpectrum F[X], q ≠ p → q.valuation (RatFunc F) r ≤ 1) :
    ∃ c : F[X], k3L F (algebraMap F[X] (RatFunc F) c * r) ≠ 0 := by
  obtain ⟨π₀, hπ₀_gen⟩ := IsPrincipalIdealRing.principal p.asIdeal
  have hπ₀_span : p.asIdeal = Ideal.span ({π₀} : Set F[X]) := by
    simpa [Ideal.submodule_span_eq] using hπ₀_gen
  have hπ₀0 : π₀ ≠ 0 := by
    intro h0; apply p.ne_bot; rw [hπ₀_span, h0, Ideal.span_singleton_zero]
  let π : F[X] := Polynomial.C π₀.leadingCoeff⁻¹ * π₀
  have hπ_monic : π.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hπ₀0)]
  have hπ_span : p.asIdeal = Ideal.span ({π} : Set F[X]) := by
    rw [hπ₀_span]
    have hu : IsUnit (Polynomial.C π₀.leadingCoeff⁻¹) :=
      Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hπ₀0)))
    exact (Ideal.span_singleton_mul_left_unit hu π₀).symm
  have hπ_irred : Irreducible π := by
    have hprime : Prime π := by
      rw [← Ideal.span_singleton_prime hπ_monic.ne_zero, ← hπ_span]; exact p.isPrime
    exact hprime.irreducible
  have hπ_deg : 1 ≤ π.natDegree := by
    by_contra h0
    have hd0 : π.natDegree = 0 := by omega
    exact hπ_irred.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hπ_monic.ne_zero, hd0]; rfl))
  have hπ_val_p : p.valuation (RatFunc F) (algebraMap F[X] (RatFunc F) π) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact p.intValuation_singleton hπ_monic.ne_zero hπ_span
  have hmul_int : ∀ q : HeightOneSpectrum F[X],
      q.valuation (RatFunc F) (algebraMap F[X] (RatFunc F) π * r) ≤ 1 := by
    intro q
    rw [map_mul]
    by_cases hqp : q = p
    · subst hqp; rw [hπ_val_p, hp, ← WithZero.exp_add]; simp
    · exact mul_le_one' (q.valuation_le_one π) (hq q hqp)
  obtain ⟨f, hf⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc F) _ hmul_int
  have hπR0 : algebraMap F[X] (RatFunc F) π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hπ_monic.ne_zero
  have hr_eq : r = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) π := by
    rw [eq_div_iff hπR0, mul_comm]; exact hf.symm
  have hndvd : ¬ π ∣ f := by
    rintro ⟨g, rfl⟩
    have hrg : r = algebraMap F[X] (RatFunc F) g := by
      rw [hr_eq, map_mul, mul_div_cancel_left₀ _ hπR0]
    have hle1 : p.valuation (RatFunc F) r ≤ 1 := by rw [hrg]; exact p.valuation_le_one g
    rw [hp, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle1
    omega
  have hcop : IsCoprime f π := (hπ_irred.coprime_iff_not_dvd.mpr hndvd).symm
  obtain ⟨u, v, huv⟩ := hcop
  let c : F[X] := X ^ (π.natDegree - 1) * u
  let b : F[X] := X ^ (π.natDegree - 1) * v
  have hbez : c * f + b * π = X ^ (π.natDegree - 1) := by
    calc c * f + b * π = X ^ (π.natDegree - 1) * (u * f + v * π) := by ring
      _ = X ^ (π.natDegree - 1) := by rw [huv, mul_one]
  refine ⟨c, ?_⟩
  have hcr : algebraMap F[X] (RatFunc F) c * r =
      algebraMap F[X] (RatFunc F) (X ^ (π.natDegree - 1)) / algebraMap F[X] (RatFunc F) π -
        algebraMap F[X] (RatFunc F) b := by
    rw [hr_eq, mul_div_assoc', ← map_mul, eq_sub_iff_add_eq,
      ← mul_div_cancel_right₀ (algebraMap F[X] (RatFunc F) b) hπR0, ← add_div,
      ← map_mul, ← map_add, hbez]
  rw [hcr, map_sub, k3M F hπ_monic hπ_deg, k3Q, sub_zero]
  exact one_ne_zero
lemma k3v
    {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
    {I : Ideal B} (hI : I ≠ ⊥) (x : L) :
    x ∈ ((I : FractionalIdeal B⁰ L)⁻¹ : FractionalIdeal B⁰ L) ↔
      ∀ v : HeightOneSpectrum B,
        v.valuation L x ≤
          WithZero.exp ((UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal : ℤ) := by
  have hI0 : (I : FractionalIdeal B⁰ L) ≠ 0 := by simpa using hI
  rw [inv_eq_one_div, FractionalIdeal.mem_div_iff_of_ne_zero hI0]
  constructor
  · intro hx v
    let n := (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal
    have hnotle : ¬ I ≤ v.asIdeal ^ (n + 1) := by
      intro hle
      have hdvd : v.asIdeal ^ (n + 1) ∣ I := Ideal.dvd_iff_le.mpr hle
      have hcount := UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero _ v.ne_bot) hI |>.mp hdvd
      have hpow_nf : UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ (n + 1)) =
          Multiset.replicate (n + 1) v.asIdeal := by
        rw [UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible v.prime.irreducible,
          normalize_eq, Multiset.nsmul_singleton]
      rw [hpow_nf] at hcount
      have hle_cnt := Multiset.le_iff_count.mp hcount v.asIdeal
      simp only [Multiset.count_replicate_self] at hle_cnt
      omega
    rw [IsConcreteLE.le_iff] at hnotle
    push Not at hnotle
    obtain ⟨a, haI, hanot⟩ := hnotle
    have ha_gt : WithZero.exp (-((n + 1 : ℕ) : ℤ)) < v.valuation L (algebraMap B L a) := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      by_contra hle
      push Not at hle
      exact hanot ((v.intValuation_le_pow_iff_mem a (n + 1)).mp hle)
    have ha0 : a ≠ 0 := by
      rintro rfl; rw [map_zero, map_zero] at ha_gt; exact not_lt_of_ge zero_le ha_gt
    have ha_ge : WithZero.exp (-(n : ℤ)) ≤ v.valuation L (algebraMap B L a) := by
      have hne : v.valuation L (algebraMap B L a) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr ha0)
      rw [← WithZero.exp_log hne, WithZero.exp_lt_exp] at ha_gt
      rw [← WithZero.exp_log hne, WithZero.exp_le_exp]
      omega
    have hxa : x * algebraMap B L a ∈ (1 : FractionalIdeal B⁰ L) :=
      hx (algebraMap B L a) ((FractionalIdeal.mem_coeIdeal B⁰).mpr ⟨a, haI, rfl⟩)
    rw [FractionalIdeal.mem_one_iff] at hxa
    obtain ⟨b, hb⟩ := hxa
    have hmul_le : v.valuation L (algebraMap B L a) * v.valuation L x ≤ 1 := by
      rw [mul_comm, ← map_mul, ← hb]
      exact v.valuation_le_one b
    have hstep : WithZero.exp (-(n : ℤ)) * v.valuation L x ≤ 1 :=
      (mul_le_mul' ha_ge le_rfl).trans hmul_le
    calc v.valuation L x
        = WithZero.exp (n : ℤ) * (WithZero.exp (-(n : ℤ)) * v.valuation L x) := by
          rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (n : ℤ) * 1 := mul_le_mul' le_rfl hstep
      _ = WithZero.exp (n : ℤ) := mul_one _
  · intro hv y hy
    obtain ⟨a, haI, rfl⟩ := (FractionalIdeal.mem_coeIdeal B⁰).mp hy
    rw [FractionalIdeal.mem_one_iff]
    change x * algebraMap B L a ∈ (algebraMap B L).range
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one L
    intro v
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · let n := (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal
      have ha_pow : a ∈ v.asIdeal ^ n := by
        have hdvd_I : v.asIdeal ^ n ∣ I := by
          rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
            (pow_ne_zero _ v.ne_bot) hI]
          rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible v.prime.irreducible,
            normalize_eq, Multiset.nsmul_singleton, Multiset.le_iff_count]
          intro q
          by_cases hq : q = v.asIdeal
          · subst hq; simp [n]
          · simp [Multiset.count_replicate, Ne.symm hq]
        exact (Ideal.dvd_iff_le.mp hdvd_I) haI
      have hva : v.valuation L (algebraMap B L a) ≤ WithZero.exp (-(n : ℤ)) := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact (v.intValuation_le_pow_iff_mem a n).mpr ha_pow
      rw [map_mul]
      calc v.valuation L x * v.valuation L (algebraMap B L a)
          ≤ WithZero.exp (n : ℤ) * WithZero.exp (-(n : ℤ)) := mul_le_mul' (hv v) hva
        _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
lemma k4f
    {A E B L : Type*} [CommRing A] [IsDedekindDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
    [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra A B] [Algebra E L] [Algebra A L] [IsScalarTower A E L] [IsScalarTower A B L]
    [IsIntegralClosure B A L] [Module.Finite A B] [Module.IsTorsionFree A B]
    [FiniteDimensional E L] [Algebra.IsSeparable E L]
    {x : L}
    (hx : ∀ v : HeightOneSpectrum B,
      v.valuation L x ≤
        WithZero.exp ((UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count v.asIdeal : ℤ)) :
    Algebra.trace E L x ∈ (algebraMap A E).range := by
  have hdiff_ne : differentIdeal A B ≠ ⊥ := by
    intro hbot
    have h0 : ((differentIdeal A B : Ideal B) : FractionalIdeal B⁰ L) = 0 := by simp [hbot]
    rw [coeIdeal_differentIdeal A E L B, inv_eq_zero] at h0
    exact FractionalIdeal.dual_ne_zero A E (one_ne_zero : (1 : FractionalIdeal B⁰ L) ≠ 0) h0
  have hx_inv : x ∈ ((differentIdeal A B : FractionalIdeal B⁰ L)⁻¹ : FractionalIdeal B⁰ L) :=
    (k3v hdiff_ne x).mpr hx
  rw [coeIdeal_differentIdeal A E L B, inv_inv] at hx_inv
  have htr := (FractionalIdeal.mem_dual (one_ne_zero : (1 : FractionalIdeal B⁰ L) ≠ 0)).mp hx_inv 1
    (FractionalIdeal.one_mem_one B⁰)
  simpa [Algebra.traceForm_apply] using htr
lemma k2i
    {A E B L : Type*} [CommRing A] [IsDedekindDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
    [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra A B] [Algebra E L] [Algebra A L] [IsScalarTower A E L] [IsScalarTower A B L]
    [IsIntegralClosure B A L] [Module.Finite A B] [Module.IsTorsionFree A B]
    [FiniteDimensional E L] [Algebra.IsSeparable E L]
    (v₀ : HeightOneSpectrum B) :
    ∃ x : L,
      v₀.valuation L x ≤
        WithZero.exp ((UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count v₀.asIdeal + 1 : ℤ) ∧
      (∀ v : HeightOneSpectrum B, v ≠ v₀ →
        v.valuation L x ≤
          WithZero.exp ((UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count v.asIdeal : ℤ)) ∧
      Algebra.trace E L x ∉ (algebraMap A E).range := by
  have hdiff_ne : differentIdeal A B ≠ ⊥ := by
    intro hbot
    have h0 : ((differentIdeal A B : Ideal B) : FractionalIdeal B⁰ L) = 0 := by simp [hbot]
    rw [coeIdeal_differentIdeal A E L B, inv_eq_zero] at h0
    exact FractionalIdeal.dual_ne_zero A E (one_ne_zero : (1 : FractionalIdeal B⁰ L) ≠ 0) h0
  let I : Ideal B := differentIdeal A B * v₀.asIdeal
  have hI_ne : I ≠ ⊥ := mul_ne_zero hdiff_ne v₀.ne_bot
  have hnotle : ¬ differentIdeal A B ≤ I := by
    intro hle
    have hdvd : I ∣ differentIdeal A B := Ideal.dvd_iff_le.mpr hle
    have hmul : differentIdeal A B * v₀.asIdeal ∣ differentIdeal A B * ⊤ := by
      simpa [I] using hdvd
    have htop_dvd : v₀.asIdeal ∣ (⊤ : Ideal B) :=
      (mul_dvd_mul_iff_left hdiff_ne).mp hmul
    exact v₀.isMaximal.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp htop_dvd))
  rw [differentialIdeal_le_iff (K := E) (L := L) hI_ne] at hnotle
  rw [Submodule.map_le_iff_le_comap, IsConcreteLE.le_iff] at hnotle
  push Not at hnotle
  obtain ⟨x, hxI, hxnot⟩ := hnotle
  have hx_mem : x ∈ ((I : FractionalIdeal B⁰ L)⁻¹ : FractionalIdeal B⁰ L) := hxI
  have hx_tr : Algebra.trace E L x ∉ (algebraMap A E).range := by
    intro hmem
    apply hxnot
    rw [Submodule.mem_comap, LinearMap.coe_restrictScalars, Submodule.mem_one]
    exact hmem
  have hv_all := (k3v hI_ne x).mp hx_mem
  have hnf : UniqueFactorizationMonoid.normalizedFactors I =
      UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B) + {v₀.asIdeal} := by
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hdiff_ne v₀.ne_bot,
      UniqueFactorizationMonoid.normalizedFactors_irreducible v₀.prime.irreducible, normalize_eq]
  refine ⟨x, ?_, ?_, hx_tr⟩
  · have h := hv_all v₀
    rw [hnf, Multiset.count_add, Multiset.count_singleton_self] at h
    simpa [Nat.cast_add] using h
  · intro v hne
    have h := hv_all v
    have hne_id : v₀.asIdeal ≠ v.asIdeal := fun heq => hne (HeightOneSpectrum.ext heq.symm)
    simp only [hnf, Multiset.count_add, Multiset.count_singleton, hne_id.symm,
      ↓reduceIte, add_zero] at h
    exact h
noncomputable def gf0 : Divisor F K :=
  open scoped Classical in
  have : Finite (HeightOneSpectrum (k1A F K)) := k2q F K
  ∑ w ∈ (Set.finite_univ : (Set.univ : Set (HeightOneSpectrum (k1A F K))).Finite).toFinset,
    Finsupp.single (Sum.inr w) (w.asIdeal.ramificationIdx (k1y F) : ℤ)
lemma k3B (v : HeightOneSpectrum (gfb F K)) : gf0 F K (Sum.inl v) = 0 := by
  classical
  unfold gf0
  rw [k18]
  exact Finset.sum_eq_zero fun w _ => Finsupp.single_eq_of_ne (by simp)
lemma k3C (w : HeightOneSpectrum (k1A F K)) :
    gf0 F K (Sum.inr w) = (w.asIdeal.ramificationIdx (k1y F) : ℤ) := by
  classical
  have : Finite (HeightOneSpectrum (k1A F K)) := k2q F K
  unfold gf0
  rw [k18, Finset.sum_eq_single w]
  · exact Finsupp.single_eq_same
  · intro w' _ hne; exact Finsupp.single_eq_of_ne (fun h => hne (Sum.inr.inj h).symm)
  · intro hnot; exact absurd ((Set.Finite.mem_toFinset _).mpr trivial) hnot
lemma k1W : Divisor.deg F K (gf0 F K) = (Module.finrank (RatFunc F) K : ℤ) := by
  classical
  have : Finite (HeightOneSpectrum (k1A F K)) := k2q F K
  let _ : Fintype (HeightOneSpectrum (k1A F K)) := Fintype.ofFinite _
  let S_inf : Finset (HeightOneSpectrum (k1A F K)) :=
    (Set.finite_univ : (Set.univ : Set (HeightOneSpectrum (k1A F K))).Finite).toFinset
  have hS_eq : S_inf = Finset.univ := by ext w; simp [S_inf]
  have hsupp : (gf0 F K).support ⊆ S_inf.image Sum.inr := by
    intro P hP
    cases P with
    | inl v => exact absurd (k3B F K v) (Finsupp.mem_support_iff.mp hP)
    | inr w => exact Finset.mem_image.mpr ⟨w, (Set.Finite.mem_toFinset _).mpr trivial, rfl⟩
  unfold Divisor.deg
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => by simp),
    Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h), hS_eq]
  have h_eq : ∑ w : HeightOneSpectrum (k1A F K),
        gf0 F K (Sum.inr w) * (Place.deg F K (Sum.inr w) : ℤ) =
      ((∑ w : HeightOneSpectrum (k1A F K),
        w.asIdeal.ramificationIdx (k1y F) * w.asIdeal.inertiaDeg (k1y F) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [k3C, Place.k1U, Nat.cast_mul]
  rw [h_eq]
  norm_cast
  let e : HeightOneSpectrum (k1A F K) ≃ (k2K F).asIdeal.primesOver (k1A F K) :=
    { toFun := fun w => ⟨w.asIdeal, w.isPrime, k2M F K w⟩
      invFun := fun P => ⟨P.1, P.2.1, by
        intro hbot
        have hunder : P.1.under (k1y F) = (k2K F).asIdeal := P.2.2.over.symm
        rw [hbot] at hunder
        apply (k2K F).ne_bot
        rw [← hunder, Ideal.under, Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective (k1y F) (k1A F K))]⟩
      left_inv := fun w => HeightOneSpectrum.ext rfl
      right_inv := fun P => Subtype.ext rfl }
  let _ : Fintype ((k2K F).asIdeal.primesOver (k1A F K)) := Fintype.ofEquiv _ e
  have hsum_eq : ∑ w : HeightOneSpectrum (k1A F K),
        w.asIdeal.ramificationIdx (k1y F) * w.asIdeal.inertiaDeg (k1y F) =
      ∑ q : (k2K F).asIdeal.primesOver (k1A F K),
        q.1.ramificationIdx (k1y F) * q.1.inertiaDeg (k1y F) := by
    exact Equiv.sum_comp e fun q => q.1.ramificationIdx (k1y F) * q.1.inertiaDeg (k1y F)
  rw [hsum_eq, ← k2u F K]
  exact Ideal.sum_ramification_inertia_eq_finrank (k2K F).asIdeal (k1A F K)
noncomputable def k17 : Place F K → ℕ
  | Sum.inl v =>
      (UniqueFactorizationMonoid.normalizedFactors (differentIdeal F[X] (gfb F K))).count v.asIdeal
  | Sum.inr w =>
      (UniqueFactorizationMonoid.normalizedFactors (differentIdeal (k1y F) (k1A F K))).count w.asIdeal
lemma k2s : { P : Place F K | k17 F K P ≠ 0 }.Finite := by
  have hfin : { v : HeightOneSpectrum (gfb F K) | k17 F K (Sum.inl v) ≠ 0 }.Finite := by
    let S := (UniqueFactorizationMonoid.normalizedFactors (differentIdeal F[X] (gfb F K))).toFinset
    have hinj : Set.InjOn (fun v : HeightOneSpectrum (gfb F K) => v.asIdeal)
        { v | k17 F K (Sum.inl v) ≠ 0 } := fun _ _ _ _ h => HeightOneSpectrum.ext h
    refine Set.Finite.of_finite_image (S.finite_toSet.subset ?_) hinj
    rintro _ ⟨v, hv, rfl⟩
    simp only [S, Finset.mem_coe, Multiset.mem_toFinset]
    exact Multiset.count_pos.mp (Nat.pos_of_ne_zero hv)
  have hinf : { w : HeightOneSpectrum (k1A F K) | k17 F K (Sum.inr w) ≠ 0 }.Finite :=
    have := k2q F K
    Set.toFinite _
  refine ((hfin.image Sum.inl).union (hinf.image Sum.inr)).subset fun P hP => ?_
  cases P with
  | inl v => exact Or.inl ⟨v, hP, rfl⟩
  | inr w => exact Or.inr ⟨w, hP, rfl⟩
noncomputable def gfz : Divisor F K :=
  open scoped Classical in
  Finsupp.onFinset (k2s F K).toFinset (fun P => (k17 F K P : ℤ))
    (fun _ hP => (Set.Finite.mem_toFinset _).mpr (by simpa using hP))
lemma k16 (P : Place F K) : gfz F K P = (k17 F K P : ℤ) := rfl
lemma gfA : 0 ≤ gfz F K := fun P => by
  rw [Finsupp.zero_apply, k16]; exact Nat.cast_nonneg _
noncomputable def k1G : Divisor F K :=
  gfz F K - (2 : ℤ) • gf0 F K
lemma k1H (v : HeightOneSpectrum (gfb F K)) :
    k1G F K (Sum.inl v) = gfz F K (Sum.inl v) := by
  simp [k1G, Finsupp.sub_apply, k3B]
lemma k1I (w : HeightOneSpectrum (k1A F K)) :
    k1G F K (Sum.inr w) =
      gfz F K (Sum.inr w) - 2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ) := by
  simp [k1G, Finsupp.sub_apply, k3C]
lemma k2e (α : k1x F K) :
    ∃ p : K × K,
      (∀ v : HeightOneSpectrum (gfb F K),
        v.valuation K (α.val (Sum.inl v) - p.1) ≤ WithZero.exp (gfz F K (Sum.inl v))) ∧
      (∀ w : HeightOneSpectrum (k1A F K),
        w.valuation K (α.val (Sum.inr w) - p.2) ≤ WithZero.exp (k1G F K (Sum.inr w))) := by
  obtain ⟨z, hz⟩ := k1C F K α
  have hX2 : algebraMap (RatFunc F) K (RatFunc.X ^ 2) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr (pow_ne_zero 2 RatFunc.X_ne_zero)
  obtain ⟨y₀, hy₀⟩ := k1D F K
    (fun w => algebraMap (RatFunc F) K (RatFunc.X ^ 2) * α.val (Sum.inr w))
  let y : K := y₀ / algebraMap (RatFunc F) K (RatFunc.X ^ 2)
  refine ⟨(z, y), fun v => ?_, fun w => ?_⟩
  · exact (hz v).trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, k16]; exact Nat.cast_nonneg _)
  · have hdiv : α.val (Sum.inr w) - y =
        (algebraMap (RatFunc F) K (RatFunc.X ^ 2) * α.val (Sum.inr w) - y₀) /
          algebraMap (RatFunc F) K (RatFunc.X ^ 2) := by
      simp only [y]; field_simp [hX2]
    have hval_X2 : w.valuation K (algebraMap (RatFunc F) K (RatFunc.X ^ 2)) =
        WithZero.exp (2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ)) := by
      have := k2M F K w
      rw [← HeightOneSpectrum.valuation_liesOver (A := k1y F) (K := RatFunc F) (L := K)
        (k2K F) w, k2L, map_pow, k2V,
        ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
      simp [mul_comm]
    rw [hdiv, map_div₀, hval_X2, k1I]
    calc w.valuation K (algebraMap (RatFunc F) K (RatFunc.X ^ 2) * α.val (Sum.inr w) - y₀) /
            WithZero.exp (2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ))
        ≤ 1 / WithZero.exp (2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' (hy₀ w) le_rfl
      _ = WithZero.exp (-(2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ))) := by
          rw [one_div, WithZero.exp_neg]
      _ ≤ WithZero.exp (gfz F K (Sum.inr w) - 2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ)) := by
          rw [WithZero.exp_le_exp, k16]; omega
lemma k3R (α : k1x F K) {z₁ y₁ z₂ y₂ : K}
    (hz₁ : ∀ v, v.valuation K (α.val (Sum.inl v) - z₁) ≤ WithZero.exp (gfz F K (Sum.inl v)))
    (hy₁ : ∀ w, w.valuation K (α.val (Sum.inr w) - y₁) ≤ WithZero.exp (k1G F K (Sum.inr w)))
    (hz₂ : ∀ v, v.valuation K (α.val (Sum.inl v) - z₂) ≤ WithZero.exp (gfz F K (Sum.inl v)))
    (hy₂ : ∀ w, w.valuation K (α.val (Sum.inr w) - y₂) ≤ WithZero.exp (k1G F K (Sum.inr w))) :
    k3L F (Algebra.trace (RatFunc F) K (y₁ - z₁)) =
      k3L F (Algebra.trace (RatFunc F) K (y₂ - z₂)) := by
  have hz_diff : Algebra.trace (RatFunc F) K (z₁ - z₂) ∈ (algebraMap F[X] (RatFunc F)).range := by
    apply k4f (A := F[X]) (E := RatFunc F) (B := gfb F K) (L := K)
    intro v
    have hsplit : z₁ - z₂ = (α.val (Sum.inl v) - z₂) - (α.val (Sum.inl v) - z₁) := by ring
    rw [hsplit]
    exact (Valuation.map_sub (v.valuation K) _ _).trans (max_le (hz₂ v) (hz₁ v))
  have hz_res : k3L F (Algebra.trace (RatFunc F) K (z₁ - z₂)) = 0 := by
    obtain ⟨q, hq⟩ := hz_diff
    rw [← hq]; exact k3Q F q
  have hy_diff : Algebra.trace (RatFunc F) K
      (algebraMap (RatFunc F) K (RatFunc.X ^ 2) * (y₁ - y₂)) ∈
        (algebraMap (k1y F) (RatFunc F)).range := by
    apply k4f (A := k1y F) (E := RatFunc F) (B := k1A F K) (L := K)
    intro w
    have hsplit : y₁ - y₂ = (α.val (Sum.inr w) - y₂) - (α.val (Sum.inr w) - y₁) := by ring
    have hval_X2 : w.valuation K (algebraMap (RatFunc F) K (RatFunc.X ^ 2)) =
        WithZero.exp (2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ)) := by
      have := k2M F K w
      rw [← HeightOneSpectrum.valuation_liesOver (A := k1y F) (K := RatFunc F) (L := K)
        (k2K F) w, k2L, map_pow, k2V,
        ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
      simp [mul_comm]
    rw [map_mul, hval_X2, hsplit]
    have hle := (Valuation.map_sub (w.valuation K) _ _).trans (max_le (hy₂ w) (hy₁ w))
    rw [k1I] at hle
    calc WithZero.exp (2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ)) *
            w.valuation K ((α.val (Sum.inr w) - y₂) - (α.val (Sum.inr w) - y₁))
        ≤ WithZero.exp (2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ)) *
            WithZero.exp (gfz F K (Sum.inr w) - 2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ)) :=
          mul_le_mul' le_rfl hle
      _ = WithZero.exp (gfz F K (Sum.inr w)) := by rw [← WithZero.exp_add]; congr 1; ring
  have hy_res : k3L F (Algebra.trace (RatFunc F) K (y₁ - y₂)) = 0 := by
    apply k3N
    obtain ⟨u, hu⟩ := hy_diff
    have htr_mul : RatFunc.X ^ 2 * Algebra.trace (RatFunc F) K (y₁ - y₂) = u.1 := by
      rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul] at hu
      exact hu.symm
    have hle1 : k2S F (RatFunc.X ^ 2 * Algebra.trace (RatFunc F) K (y₁ - y₂)) ≤ 1 := by
      rw [htr_mul]; exact u.2
    rw [map_mul, map_pow, k2V, ← WithZero.exp_nsmul] at hle1
    calc k2S F (Algebra.trace (RatFunc F) K (y₁ - y₂))
        = WithZero.exp (-2 : ℤ) * (WithZero.exp (2 : ℤ) * k2S F (Algebra.trace (RatFunc F) K (y₁ - y₂))) := by
          rw [← mul_assoc, ← WithZero.exp_add]; simp
      _ ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul' le_rfl (by simpa using hle1)
      _ = WithZero.exp (-2 : ℤ) := mul_one _
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  have hrew : (y₁ - z₁) - (y₂ - z₂) = (y₁ - y₂) - (z₁ - z₂) := by ring
  rw [hrew, map_sub, map_sub, hy_res, hz_res, sub_zero]
noncomputable def k1J : k1x F K →ₗ[F] F where
  toFun α :=
    let p := (k2e F K α).choose
    k3L F (Algebra.trace (RatFunc F) K (p.2 - p.1))
  map_add' α β := by
    let pα := (k2e F K α).choose
    have hpα := (k2e F K α).choose_spec
    let pβ := (k2e F K β).choose
    have hpβ := (k2e F K β).choose_spec
    let pγ := (k2e F K (α + β)).choose
    have hpγ := (k2e F K (α + β)).choose_spec
    have hz_sum : ∀ v, v.valuation K ((α + β).val (Sum.inl v) - (pα.1 + pβ.1)) ≤
        WithZero.exp (gfz F K (Sum.inl v)) := fun v => by
      have h : (α + β).val (Sum.inl v) - (pα.1 + pβ.1) =
          (α.val (Sum.inl v) - pα.1) + (β.val (Sum.inl v) - pβ.1) := by simp; ring
      rw [h]; exact (Valuation.map_add (v.valuation K) _ _).trans (max_le (hpα.1 v) (hpβ.1 v))
    have hy_sum : ∀ w, w.valuation K ((α + β).val (Sum.inr w) - (pα.2 + pβ.2)) ≤
        WithZero.exp (k1G F K (Sum.inr w)) := fun w => by
      have h : (α + β).val (Sum.inr w) - (pα.2 + pβ.2) =
          (α.val (Sum.inr w) - pα.2) + (β.val (Sum.inr w) - pβ.2) := by simp; ring
      rw [h]; exact (Valuation.map_add (w.valuation K) _ _).trans (max_le (hpα.2 w) (hpβ.2 w))
    change k3L F (Algebra.trace (RatFunc F) K (pγ.2 - pγ.1)) =
      k3L F (Algebra.trace (RatFunc F) K (pα.2 - pα.1)) +
      k3L F (Algebra.trace (RatFunc F) K (pβ.2 - pβ.1))
    rw [k3R F K (α + β) hpγ.1 hpγ.2 hz_sum hy_sum]
    have hrew : pα.2 + pβ.2 - (pα.1 + pβ.1) = (pα.2 - pα.1) + (pβ.2 - pβ.1) := by ring
    rw [hrew, map_add, map_add]
  map_smul' c α := by
    let pα := (k2e F K α).choose
    have hpα := (k2e F K α).choose_spec
    let pγ := (k2e F K (c • α)).choose
    have hpγ := (k2e F K (c • α)).choose_spec
    have hz_smul : ∀ v, v.valuation K ((c • α).val (Sum.inl v) - c • pα.1) ≤
        WithZero.exp (gfz F K (Sum.inl v)) := fun v => by
      have h : (c • α).val (Sum.inl v) - c • pα.1 = c • (α.val (Sum.inl v) - pα.1) := by
        simp [smul_sub]
      rw [h]; exact (Place.k4k F K (Sum.inl v) c _).trans (hpα.1 v)
    have hy_smul : ∀ w, w.valuation K ((c • α).val (Sum.inr w) - c • pα.2) ≤
        WithZero.exp (k1G F K (Sum.inr w)) := fun w => by
      have h : (c • α).val (Sum.inr w) - c • pα.2 = c • (α.val (Sum.inr w) - pα.2) := by
        simp [smul_sub]
      rw [h]; exact (Place.k4k F K (Sum.inr w) c _).trans (hpα.2 w)
    change k3L F (Algebra.trace (RatFunc F) K (pγ.2 - pγ.1)) =
      c • k3L F (Algebra.trace (RatFunc F) K (pα.2 - pα.1))
    rw [k3R F K (c • α) hpγ.1 hpγ.2 hz_smul hy_smul,
      ← smul_sub, LinearMap.map_smul_of_tower, map_smul]
lemma k1L (α : k1x F K) {z y : K}
    (hz : ∀ v, v.valuation K (α.val (Sum.inl v) - z) ≤ WithZero.exp (gfz F K (Sum.inl v)))
    (hy : ∀ w, w.valuation K (α.val (Sum.inr w) - y) ≤ WithZero.exp (k1G F K (Sum.inr w))) :
    k1J F K α = k3L F (Algebra.trace (RatFunc F) K (y - z)) := by
  let p := (k2e F K α).choose
  have hp := (k2e F K α).choose_spec
  exact k3R F K α hp.1 hp.2 hz hy
lemma k1K (x : K) : k1J F K (k1x.diag F K x) = 0 := by
  rw [k1L F K (k1x.diag F K x) (z := x) (y := x)
    (fun v => by simp) (fun w => by simp)]
  simp
lemma k1N {α : k1x F K} (hα : α ∈ k1x.ofDiv F K (k1G F K)) :
    k1J F K α = 0 := by
  rw [k1L F K α (z := 0) (y := 0)
    (fun v => by simpa [Place.val, k1H] using hα (Sum.inl v))
    (fun w => by simpa [Place.val] using hα (Sum.inr w))]
  simp
lemma k1O {α : k1x F K} (hα : α ∈ k1x.k38 F K (k1G F K)) :
    k1J F K α = 0 := by
  obtain ⟨β, hβ, γ, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hα
  rw [map_add, k1N F K hβ]
  change 0 + k1J F K (k1x.diag F K x) = 0
  rw [k1K, add_zero]
lemma k1P (D : Divisor F K) :
    (∀ α ∈ k1x.ofDiv F K D, k1J F K α = 0) ↔ D ≤ k1G F K := by
  constructor
  · intro hvan P
    by_contra hlt
    push Not at hlt
    cases P with
    | inl v₀ =>
      obtain ⟨x, hx0, hx_other, hx_not⟩ :=
        k2i (A := F[X]) (E := RatFunc F) (B := gfb F K) (L := K) v₀
      have hunder_ne : v₀.asIdeal.under F[X] ≠ ⊥ := by
        intro hbot
        have : Algebra.IsIntegral F[X] (gfb F K) := IsIntegralClosure.isIntegral_algebra F[X] K
        exact v₀.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
      let p : HeightOneSpectrum F[X] := ⟨v₀.asIdeal.under F[X], inferInstance, hunder_ne⟩
      have : v₀.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
      obtain ⟨π, hπ_gen⟩ := IsPrincipalIdealRing.principal p.asIdeal
      have hπ_span : p.asIdeal = Ideal.span ({π} : Set F[X]) := by
        simpa [Ideal.submodule_span_eq] using hπ_gen
      have hπ0 : π ≠ 0 := by
        intro h0; apply p.ne_bot; rw [hπ_span, h0, Ideal.span_singleton_zero]
      have hπ_val_p : p.valuation (RatFunc F) (algebraMap F[X] (RatFunc F) π) = WithZero.exp (-1) := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact p.intValuation_singleton hπ0 hπ_span
      have hπx_tr : Algebra.trace (RatFunc F) K (algebraMap F[X] K π * x) ∈
          (algebraMap F[X] (RatFunc F)).range := by
        apply k4f (A := F[X]) (E := RatFunc F) (B := gfb F K) (L := K)
        intro v
        rw [map_mul]
        by_cases hv : v = v₀
        · subst hv
          have he_pos : 1 ≤ v.asIdeal.ramificationIdx F[X] :=
            Ideal.ramificationIdx_pos_of_isDedekindDomain' v.asIdeal p.ne_bot
          have hval_πv : v.valuation K (algebraMap F[X] K π) ≤ WithZero.exp (-1) := by
            rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) K,
              ← HeightOneSpectrum.valuation_liesOver (A := F[X]) (K := RatFunc F) (L := K) p v,
              hπ_val_p, ← WithZero.exp_nsmul, WithZero.exp_le_exp]
            simp; omega
          calc v.valuation K (algebraMap F[X] K π) * v.valuation K x
              ≤ WithZero.exp (-1) * WithZero.exp ((k17 F K (Sum.inl v) : ℤ) + 1) :=
                mul_le_mul' hval_πv (by simpa [k17] using hx0)
            _ = WithZero.exp (k17 F K (Sum.inl v) : ℤ) := by
                rw [← WithZero.exp_add]; congr 1; ring
        · have hπv : v.valuation K (algebraMap F[X] K π) ≤ 1 := by
            rw [IsScalarTower.algebraMap_apply F[X] (gfb F K) K]
            exact v.valuation_le_one (algebraMap F[X] (gfb F K) π)
          exact (mul_le_mul' hπv (hx_other v hv)).trans (by rw [one_mul])
      obtain ⟨g, hg⟩ := hπx_tr
      have htr_mul : algebraMap F[X] (RatFunc F) π * Algebra.trace (RatFunc F) K x =
          algebraMap F[X] (RatFunc F) g := by
        rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) K, ← Algebra.smul_def,
          LinearMap.map_smul, smul_eq_mul] at hg
        exact hg.symm
      have hq_le : ∀ q : HeightOneSpectrum F[X], q ≠ p →
          q.valuation (RatFunc F) (Algebra.trace (RatFunc F) K x) ≤ 1 := by
        intro q hne
        have hπ_unit : q.valuation (RatFunc F) (algebraMap F[X] (RatFunc F) π) = 1 := by
          rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
          intro hmem
          apply hne
          apply HeightOneSpectrum.ext
          exact (p.isMaximal.eq_of_le q.isPrime.ne_top
            (by rw [hπ_span, Ideal.span_singleton_le_iff_mem]; exact hmem)).symm
        have hval := congr_arg (q.valuation (RatFunc F)) htr_mul
        rw [map_mul, hπ_unit, one_mul] at hval
        rw [hval]; exact q.valuation_le_one g
      have hp_eq : p.valuation (RatFunc F) (Algebra.trace (RatFunc F) K x) = WithZero.exp 1 := by
        have hle : p.valuation (RatFunc F) (Algebra.trace (RatFunc F) K x) ≤ WithZero.exp 1 := by
          have hval := congr_arg (p.valuation (RatFunc F)) htr_mul
          rw [map_mul, hπ_val_p] at hval
          have h1 : WithZero.exp (-1) * p.valuation (RatFunc F) (Algebra.trace (RatFunc F) K x) ≤ 1 := by
            rw [hval]; exact p.valuation_le_one g
          calc p.valuation (RatFunc F) (Algebra.trace (RatFunc F) K x)
              = WithZero.exp 1 * (WithZero.exp (-1) * p.valuation (RatFunc F) (Algebra.trace (RatFunc F) K x)) := by
                rw [← mul_assoc, ← WithZero.exp_add]; simp
            _ ≤ WithZero.exp 1 * 1 := mul_le_mul' le_rfl h1
            _ = WithZero.exp 1 := mul_one _
        have hgt : 1 < p.valuation (RatFunc F) (Algebra.trace (RatFunc F) K x) := by
          by_contra hle1
          push Not at hle1
          apply hx_not
          apply HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc F)
          intro q
          by_cases hqp : q = p
          · subst hqp; exact hle1
          · exact hq_le q hqp
        have hne0 : p.valuation (RatFunc F) (Algebra.trace (RatFunc F) K x) ≠ 0 :=
          ne_of_gt (lt_of_le_of_lt zero_le hgt)
        rw [← WithZero.exp_log hne0] at hle hgt ⊢
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hgt
        rw [WithZero.exp_le_exp] at hle
        congr 1; omega
      obtain ⟨c, hc⟩ := k2h F hp_eq hq_le
      let x' : K := algebraMap F[X] K c * x
      let α : k1x F K := k1x.single F K (Sum.inl v₀) x'
      have hαD : α ∈ k1x.ofDiv F K D := by
        intro Q
        by_cases hQ : Q = Sum.inl v₀
        · subst hQ
          rw [k1x.k35]
          change v₀.valuation K (algebraMap F[X] K c * x) ≤ WithZero.exp (D (Sum.inl v₀))
          rw [map_mul, IsScalarTower.algebraMap_apply F[X] (gfb F K) K]
          calc v₀.valuation K (algebraMap (gfb F K) K (algebraMap F[X] (gfb F K) c)) * v₀.valuation K x
              ≤ 1 * WithZero.exp ((k17 F K (Sum.inl v₀) : ℤ) + 1) :=
                mul_le_mul' (v₀.valuation_le_one _) (by simpa [k17] using hx0)
            _ = WithZero.exp (k1G F K (Sum.inl v₀) + 1) := by
                rw [one_mul, k1H, k16]
            _ ≤ WithZero.exp (D (Sum.inl v₀)) := WithZero.exp_le_exp.mpr (by omega)
        · rw [k1x.k34 F K hQ]; simp
      have hω_eval : k1J F K α =
          k3L F (Algebra.trace (RatFunc F) K (0 - x')) := by
        apply k1L F K α (z := x') (y := 0)
        · intro v
          by_cases hv : v = v₀
          · subst hv; rw [k1x.k35, sub_self, map_zero]; exact zero_le
          · rw [k1x.k34 F K (fun h => hv (Sum.inl.inj h)), zero_sub, Valuation.map_neg,
              map_mul, IsScalarTower.algebraMap_apply F[X] (gfb F K) K]
            exact (mul_le_mul' (v.valuation_le_one _) (hx_other v hv)).trans (by rw [one_mul]; rfl)
        · intro w
          rw [k1x.k34 F K (by simp), sub_zero, map_zero]; exact zero_le
      have hω0 := hvan α hαD
      rw [hω_eval, zero_sub, map_neg, map_neg, neg_eq_zero] at hω0
      have htr_c : Algebra.trace (RatFunc F) K x' =
          algebraMap F[X] (RatFunc F) c * Algebra.trace (RatFunc F) K x := by
        have h1 : x' = (algebraMap F[X] (RatFunc F) c) • x := by
          simp only [x', Algebra.smul_def, IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]
        rw [h1, LinearMap.map_smul, smul_eq_mul]
      rw [htr_c] at hω0
      exact hc hω0
    | inr w₀ =>
      obtain ⟨x, hx0, hx_other, hx_not⟩ :=
        k2i (A := k1y F) (E := RatFunc F)
          (B := k1A F K) (L := K) w₀
      have htr_le1 : k2S F (Algebra.trace (RatFunc F) K x) ≤ WithZero.exp 1 := by
        have htInv_tr : Algebra.trace (RatFunc F) K (algebraMap (k1y F) K (k39 F) * x) ∈
            (algebraMap (k1y F) (RatFunc F)).range := by
          apply k4f (A := k1y F) (E := RatFunc F)
            (B := k1A F K) (L := K)
          intro w
          rw [map_mul]
          by_cases hw : w = w₀
          · subst hw
            have := k2M F K w
            have he_pos : 1 ≤ w.asIdeal.ramificationIdx (k1y F) :=
              Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal (k2K F).ne_bot
            have hval_t : w.valuation K (algebraMap (k1y F) K (k39 F)) ≤ WithZero.exp (-1) := by
              rw [IsScalarTower.algebraMap_apply (k1y F) (RatFunc F) K,
                ← HeightOneSpectrum.valuation_liesOver (A := k1y F) (K := RatFunc F) (L := K)
                  (k2K F) w, k2L]
              change k2S F (RatFunc.X : RatFunc F)⁻¹ ^ w.asIdeal.ramificationIdx (k1y F) ≤ _
              rw [k2W, ← WithZero.exp_nsmul, WithZero.exp_le_exp]
              simp; omega
            calc w.valuation K (algebraMap (k1y F) K (k39 F)) * w.valuation K x
                ≤ WithZero.exp (-1) * WithZero.exp ((k17 F K (Sum.inr w) : ℤ) + 1) :=
                  mul_le_mul' hval_t (by simpa [k17] using hx0)
              _ = WithZero.exp (k17 F K (Sum.inr w) : ℤ) := by
                  rw [← WithZero.exp_add]; congr 1; ring
          · have htv : w.valuation K (algebraMap (k1y F) K (k39 F)) ≤ 1 := by
              rw [IsScalarTower.algebraMap_apply (k1y F) (k1A F K) K]
              exact w.valuation_le_one _
            exact (mul_le_mul' htv (hx_other w hw)).trans (by rw [one_mul])
        obtain ⟨u, hu⟩ := htInv_tr
        have hmul : (RatFunc.X : RatFunc F)⁻¹ * Algebra.trace (RatFunc F) K x = u.1 := by
          have : algebraMap (k1y F) K (k39 F) =
              algebraMap (RatFunc F) K (RatFunc.X : RatFunc F)⁻¹ := by
            rw [IsScalarTower.algebraMap_apply (k1y F) (RatFunc F) K]; rfl
          rw [this, ← Algebra.smul_def, LinearMap.map_smul, Algebra.smul_def] at hu
          exact hu.symm
        have h1 : k2S F ((RatFunc.X : RatFunc F)⁻¹ * Algebra.trace (RatFunc F) K x) ≤ 1 := by
          rw [hmul]; exact u.2
        rw [map_mul, k2W] at h1
        calc k2S F (Algebra.trace (RatFunc F) K x)
            = WithZero.exp 1 * (WithZero.exp (-1) * k2S F (Algebra.trace (RatFunc F) K x)) := by
              rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ ≤ WithZero.exp 1 * 1 := mul_le_mul' le_rfl h1
          _ = WithZero.exp 1 := mul_one _
      have htr_gt1 : 1 < k2S F (Algebra.trace (RatFunc F) K x) := by
        by_contra hle1
        push Not at hle1
        exact hx_not ⟨⟨Algebra.trace (RatFunc F) K x, hle1⟩, rfl⟩
      have htr_eq1 : k2S F (Algebra.trace (RatFunc F) K x) = WithZero.exp 1 := by
        have hne0 : k2S F (Algebra.trace (RatFunc F) K x) ≠ 0 :=
          ne_of_gt (lt_of_le_of_lt zero_le htr_gt1)
        rw [← WithZero.exp_log hne0] at htr_le1 htr_gt1 ⊢
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at htr_gt1
        rw [WithZero.exp_le_exp] at htr_le1
        congr 1; omega
      let x' : K := algebraMap (k1y F) K (k39 F ^ 2) * x
      have hval_t2 : ∀ w : HeightOneSpectrum (k1A F K),
          w.valuation K (algebraMap (k1y F) K (k39 F ^ 2)) =
            WithZero.exp (-(2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ))) := fun w => by
        have := k2M F K w
        rw [map_pow, map_pow, IsScalarTower.algebraMap_apply (k1y F) (RatFunc F) K,
          ← HeightOneSpectrum.valuation_liesOver (A := k1y F) (K := RatFunc F) (L := K)
            (k2K F) w, k2L]
        change (k2S F (RatFunc.X : RatFunc F)⁻¹ ^ w.asIdeal.ramificationIdx (k1y F)) ^ 2 = _
        rw [k2W, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
        simp [mul_comm]
      let α : k1x F K := k1x.single F K (Sum.inr w₀) x'
      have hαD : α ∈ k1x.ofDiv F K D := by
        intro Q
        by_cases hQ : Q = Sum.inr w₀
        · subst hQ
          rw [k1x.k35]
          change w₀.valuation K (algebraMap (k1y F) K (k39 F ^ 2) * x) ≤
            WithZero.exp (D (Sum.inr w₀))
          rw [map_mul, hval_t2 w₀]
          calc WithZero.exp (-(2 * (w₀.asIdeal.ramificationIdx (k1y F) : ℤ))) * w₀.valuation K x
              ≤ WithZero.exp (-(2 * (w₀.asIdeal.ramificationIdx (k1y F) : ℤ))) *
                  WithZero.exp ((k17 F K (Sum.inr w₀) : ℤ) + 1) :=
                mul_le_mul' le_rfl (by simpa [k17] using hx0)
            _ = WithZero.exp (k1G F K (Sum.inr w₀) + 1) := by
                rw [← WithZero.exp_add, k1I, k16]; congr 1; ring
            _ ≤ WithZero.exp (D (Sum.inr w₀)) := WithZero.exp_le_exp.mpr (by omega)
        · rw [k1x.k34 F K hQ]; simp
      have hω_eval : k1J F K α =
          k3L F (Algebra.trace (RatFunc F) K (x' - 0)) := by
        apply k1L F K α (z := 0) (y := x')
        · intro v; rw [k1x.k34 F K (by simp), sub_zero, map_zero]; exact zero_le
        · intro w
          by_cases hw : w = w₀
          · subst hw; rw [k1x.k35, sub_self, map_zero]; exact zero_le
          · rw [k1x.k34 F K (fun h => hw (Sum.inr.inj h)), zero_sub, Valuation.map_neg,
              map_mul, hval_t2 w]
            calc WithZero.exp (-(2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ))) * w.valuation K x
                ≤ WithZero.exp (-(2 * (w.asIdeal.ramificationIdx (k1y F) : ℤ))) *
                    WithZero.exp (k17 F K (Sum.inr w) : ℤ) :=
                  mul_le_mul' le_rfl (hx_other w hw)
              _ = WithZero.exp (k1G F K (Sum.inr w)) := by
                  rw [← WithZero.exp_add, k1I, k16]; congr 1; ring
      have hω0 := hvan α hαD
      rw [hω_eval, sub_zero] at hω0
      have htr_x' : Algebra.trace (RatFunc F) K x' =
          ((RatFunc.X : RatFunc F)⁻¹ ^ 2) * Algebra.trace (RatFunc F) K x := by
        have h1 : x' = ((RatFunc.X : RatFunc F)⁻¹ ^ 2) • x := by
          simp only [x', Algebra.smul_def, IsScalarTower.algebraMap_apply (k1y F) (RatFunc F) K,
            map_pow]
          rfl
        rw [h1, LinearMap.map_smul, smul_eq_mul]
      have hval_tr' : k2S F (Algebra.trace (RatFunc F) K x') = WithZero.exp (-1) := by
        rw [htr_x', map_mul, map_pow, k2W, htr_eq1, ← WithZero.exp_nsmul,
          ← WithZero.exp_add]
        simp
      exact k3O F hval_tr' hω0
  · intro hle α hα
    exact k1N F K (k1x.k3y F K hle hα)
lemma k1M : k1J F K ≠ 0 := by
  intro h0
  obtain ⟨w₀⟩ := k2g F K
  have hle : k1G F K + Finsupp.single (Sum.inr w₀) 1 ≤ k1G F K :=
    (k1P F K _).mp (fun α _ => by rw [h0]; rfl)
  have h1 := hle (Sum.inr w₀)
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
  omega
noncomputable def k1B (D : Divisor F K) : Submodule F (k1x F K →ₗ[F] F) where
  carrier := { ω | ∀ α ∈ k1x.k38 F K D, ω α = 0 }
  zero_mem' _ _ := rfl
  add_mem' ha hb α hα := by simp [ha α hα, hb α hα]
  smul_mem' c _ hω α hα := by simp [hω α hα]
noncomputable def k4l (D : Divisor F K) :
    k1B F K D ≃ₗ[F] Module.Dual F (k1x F K ⧸ k1x.k38 F K D) where
  toFun ω := (k1x.k38 F K D).liftQ ω.1 fun α hα => LinearMap.mem_ker.mpr (ω.2 α hα)
  invFun φ := ⟨φ.comp (k1x.k38 F K D).mkQ, fun α hα => by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hα, map_zero]⟩
  map_add' _ _ := LinearMap.ext fun q => by
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
  map_smul' _ _ := LinearMap.ext fun q => by
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
  left_inv ω := Subtype.ext (LinearMap.ext fun α => rfl)
  right_inv φ := LinearMap.ext fun q => by
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
lemma k2y (D : Divisor F K) :
    FiniteDimensional F (k1B F K D) ∧
      Module.finrank F (k1B F K D) = k36 F K D := by
  let e := k4l F K D
  have : FiniteDimensional F (Module.Dual F (k1x F K ⧸ k1x.k38 F K D)) := inferInstance
  have : FiniteDimensional F (k1B F K D) := Module.Finite.equiv e.symm
  exact ⟨inferInstance, by rw [e.finrank_eq, Subspace.dual_finrank_eq]; rfl⟩
noncomputable def k4n (x : K) (ω : k1x F K →ₗ[F] F) : k1x F K →ₗ[F] F where
  toFun α := ω (k1x.diag F K x * α)
  map_add' α β := by rw [mul_add, map_add]
  map_smul' c α := by rw [RingHom.id_apply, mul_smul_comm, map_smul]
lemma k4p {D₀ D : Divisor F K} {ω : k1x F K →ₗ[F] F} {x : K}
    (hω : ω ∈ k1B F K D₀) (hx : x ∈ k3Y F K (D₀ - D)) :
    k4n F K x ω ∈ k1B F K D := by
  intro α hα
  obtain ⟨β, hβ, γ, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hα
  change ω (k1x.diag F K x * (β + k1x.diag F K f)) = 0
  rw [mul_add, map_add, ← map_mul]
  have h1 : k1x.diag F K x * β ∈ k1x.ofDiv F K D₀ := fun P => by
    rw [k1x.val_mul, k1x.k14, map_mul]
    calc Place.val F K P x * Place.val F K P (β.val P)
        ≤ WithZero.exp ((D₀ - D) P) * WithZero.exp (D P) := mul_le_mul' (hx P) (hβ P)
      _ = WithZero.exp (D₀ P) := by rw [← WithZero.exp_add, Finsupp.sub_apply]; congr 1; omega
  have h2 : ω (k1x.diag F K (x * f)) = 0 :=
    hω _ (Submodule.mem_sup_right (LinearMap.mem_range.mpr ⟨x * f, rfl⟩))
  rw [hω _ (Submodule.mem_sup_left h1), h2, add_zero]
lemma k4o {x : K} {ω : k1x F K →ₗ[F] F} (hx : x ≠ 0) :
    k4n F K x ω = 0 ↔ ω = 0 := by
  constructor
  · intro h0
    ext α
    have h1 : α = k1x.diag F K x * (k1x.diag F K x⁻¹ * α) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hx, map_one, one_mul]
    rw [h1]
    exact LinearMap.congr_fun h0 (k1x.diag F K x⁻¹ * α)
  · intro h0; ext α; change ω _ = 0; rw [h0]; rfl
lemma k4m [k1z F K] {D₁ D₂ : Divisor F K}
    {ω₁ ω₂ : k1x F K →ₗ[F] F}
    (hω₁ : ω₁ ∈ k1B F K D₁) (hω₁_ne : ω₁ ≠ 0)
    (hω₂ : ω₂ ∈ k1B F K D₂) :
    ∃ x : K, ω₂ = k4n F K x ω₁ := by
  obtain ⟨w₀⟩ := k2g F K
  let N : ℕ := (3 * k2z F K + (|Divisor.deg F K D₁| + |Divisor.deg F K D₂|).toNat + 2)
  let D_A : Divisor F K := Finsupp.single (Sum.inr w₀) (N : ℤ)
  have hdeg_DA : (N : ℤ) ≤ Divisor.deg F K D_A := by
    rw [Divisor.k1Y]
    have hpos : (1 : ℤ) ≤ (Place.deg F K (Sum.inr w₀) : ℤ) :=
      by exact_mod_cast Place.deg_pos F K (Sum.inr w₀)
    nlinarith
  have hneg_lt : Divisor.deg F K (-D_A) < 0 := by
    rw [Divisor.deg_neg]; omega
  have hrr_neg : k3V F K (-D_A) = 0 := k3W F K hneg_lt
  have hspec_neg : (k36 F K (-D_A) : ℤ) = Divisor.deg F K D_A + (k2z F K : ℤ) - 1 := by
    have h := k3U F K (-D_A)
    rw [hrr_neg, Divisor.deg_neg] at h
    omega
  have hrr1 : Divisor.deg F K D_A + Divisor.deg F K D₁ + 1 - (k2z F K : ℤ) ≤
      (k3V F K (D₁ - (-D_A)) : ℤ) := by
    have h := k3U F K (D₁ - (-D_A))
    rw [sub_neg_eq_add, Divisor.deg_add] at h
    rw [sub_neg_eq_add]
    omega
  have hrr2 : Divisor.deg F K D_A + Divisor.deg F K D₂ + 1 - (k2z F K : ℤ) ≤
      (k3V F K (D₂ - (-D_A)) : ℤ) := by
    have h := k3U F K (D₂ - (-D_A))
    rw [sub_neg_eq_add, Divisor.deg_add] at h
    rw [sub_neg_eq_add]
    omega
  let Ψ : (k3Y F K (D₁ - (-D_A)) × k3Y F K (D₂ - (-D_A))) →ₗ[F]
      k1B F K (-D_A) :=
    { toFun := fun p => ⟨k4n F K p.1.1 ω₁ - k4n F K p.2.1 ω₂,
        sub_mem (k4p F K hω₁ p.1.2) (k4p F K hω₂ p.2.2)⟩
      map_add' := fun p q => Subtype.ext (LinearMap.ext fun α => by
        change ω₁ (k1x.diag F K (p.1.1 + q.1.1) * α) - ω₂ (k1x.diag F K (p.2.1 + q.2.1) * α) =
          (ω₁ (k1x.diag F K p.1.1 * α) - ω₂ (k1x.diag F K p.2.1 * α)) +
          (ω₁ (k1x.diag F K q.1.1 * α) - ω₂ (k1x.diag F K q.2.1 * α))
        rw [map_add, map_add, add_mul, add_mul, map_add, map_add]; ring)
      map_smul' := fun c p => Subtype.ext (LinearMap.ext fun α => by
        change ω₁ (k1x.diag F K (c • p.1.1) * α) - ω₂ (k1x.diag F K (c • p.2.1) * α) =
          c • (ω₁ (k1x.diag F K p.1.1 * α) - ω₂ (k1x.diag F K p.2.1 * α))
        rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_sub]) }
  have hfd_cod := (k2y F K (-D_A)).1
  have hdim_cod := (k2y F K (-D_A)).2
  have hlt_dim : Module.finrank F (k1B F K (-D_A)) <
      Module.finrank F (k3Y F K (D₁ - (-D_A)) × k3Y F K (D₂ - (-D_A))) := by
    rw [hdim_cod, Module.finrank_prod]
    change k36 F K (-D_A) < k3V F K (D₁ - (-D_A)) + k3V F K (D₂ - (-D_A))
    have habs1 : -( |Divisor.deg F K D₁| ) ≤ Divisor.deg F K D₁ := neg_abs_le _
    have habs2 : -( |Divisor.deg F K D₂| ) ≤ Divisor.deg F K D₂ := neg_abs_le _
    have habs_nonneg : 0 ≤ |Divisor.deg F K D₁| + |Divisor.deg F K D₂| :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hN_cast : (N : ℤ) = 3 * (k2z F K : ℤ) + (|Divisor.deg F K D₁| + |Divisor.deg F K D₂|) + 2 := by
      simp only [N, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg habs_nonneg]
    omega
  have hnot_inj : ¬ Function.Injective Ψ := fun hinj =>
    not_le_of_gt hlt_dim (LinearMap.finrank_le_finrank_of_injective hinj)
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨⟨⟨f, _⟩, ⟨g, _⟩⟩, hΨ0, hne0⟩ := hnot_inj
  have heq_mul : k4n F K f ω₁ = k4n F K g ω₂ :=
    sub_eq_zero.mp (congr_arg Subtype.val hΨ0)
  have hg0 : g ≠ 0 := by
    intro hg
    have hf0 : f ≠ 0 := by
      intro hf
      apply hne0
      ext <;> simp [hf, hg]
    have hzero : k4n F K f ω₁ = 0 := by
      rw [heq_mul, hg]
      ext α; change ω₂ (k1x.diag F K 0 * α) = 0; simp
    exact hω₁_ne ((k4o F K hf0).mp hzero)
  refine ⟨f / g, LinearMap.ext fun α => ?_⟩
  have h1 : α = k1x.diag F K g * (k1x.diag F K g⁻¹ * α) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]
  calc ω₂ α
      = (k4n F K g ω₂) (k1x.diag F K g⁻¹ * α) := congr_arg ω₂ h1
    _ = (k4n F K f ω₁) (k1x.diag F K g⁻¹ * α) := by rw [← heq_mul]
    _ = ω₁ (k1x.diag F K (f / g) * α) := by
        change ω₁ (k1x.diag F K f * (k1x.diag F K g⁻¹ * α)) = _
        rw [← mul_assoc, ← map_mul, div_eq_mul_inv]
noncomputable def k3Z [k1z F K] (D : Divisor F K) :
    k3Y F K (k1G F K - D) ≃ₗ[F] k1B F K D := by
  let hω₀ : k1J F K ∈ k1B F K (k1G F K) :=
    fun _ hα => k1O F K hα
  let Φ : k3Y F K (k1G F K - D) →ₗ[F] k1B F K D :=
    { toFun := fun f => ⟨k4n F K f.1 (k1J F K),
        k4p F K hω₀ f.2⟩
      map_add' := fun f g => Subtype.ext (LinearMap.ext fun α => by
        change k1J F K (k1x.diag F K (f.1 + g.1) * α) =
          k1J F K (k1x.diag F K f.1 * α) +
          k1J F K (k1x.diag F K g.1 * α)
        rw [map_add, add_mul, map_add])
      map_smul' := fun c f => Subtype.ext (LinearMap.ext fun α => by
        change k1J F K (k1x.diag F K (c • f.1) * α) =
          c • k1J F K (k1x.diag F K f.1 * α)
        rw [map_smul, smul_mul_assoc, map_smul]) }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, hf⟩ h0
    apply Subtype.ext
    change f = 0
    by_contra hf0
    have hmul0 : k4n F K f (k1J F K) = 0 := congr_arg Subtype.val h0
    exact k1M F K ((k4o F K hf0).mp hmul0)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨ω, hω⟩
    obtain ⟨f, hf_eq⟩ := k4m F K hω₀ (k1M F K) hω
    have hf_mem : f ∈ k3Y F K (k1G F K - D) := by
      rcases eq_or_ne f 0 with rfl | hf0
      · exact zero_mem _
      · have hvan : ∀ β ∈ k1x.ofDiv F K (D - k3D F K f),
            k1J F K β = 0 := by
          intro β hβ
          have hmemD : k1x.diag F K f⁻¹ * β ∈ k1x.ofDiv F K D := fun P => by
            rw [k1x.val_mul, k1x.k14, map_mul, map_inv₀,
              Place.ggk F K P hf0, ← WithZero.exp_neg, neg_neg]
            have hβP := hβ P
            rw [Finsupp.sub_apply, k3E F K hf0] at hβP
            calc WithZero.exp (Place.ord F K P f) * Place.val F K P (β.val P)
                ≤ WithZero.exp (Place.ord F K P f) * WithZero.exp (D P - Place.ord F K P f) :=
                  mul_le_mul' le_rfl hβP
              _ = WithZero.exp (D P) := by rw [← WithZero.exp_add]; congr 1; ring
          have h1 : β = k1x.diag F K f * (k1x.diag F K f⁻¹ * β) := by
            rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hf0, map_one, one_mul]
          calc k1J F K β
              = (k4n F K f (k1J F K)) (k1x.diag F K f⁻¹ * β) :=
                congr_arg (k1J F K) h1
            _ = ω (k1x.diag F K f⁻¹ * β) := by rw [← hf_eq]
            _ = 0 := hω _ (Submodule.mem_sup_left hmemD)
        have hle := (k1P F K (D - k3D F K f)).mp hvan
        intro P
        have hP := hle P
        rw [Finsupp.sub_apply, k3E F K hf0] at hP
        rw [Place.ggk F K P hf0, Finsupp.sub_apply, WithZero.exp_le_exp]
        omega
    exact ⟨⟨f, hf_mem⟩, Subtype.ext hf_eq.symm⟩
  exact LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
theorem k37 [k1z F K] (D : Divisor F K) :
    k36 F K D = k3V F K (k1G F K - D) := by
  rw [← (k2y F K D).2, ← (k3Z F K D).finrank_eq]
  rfl
theorem k3T [k1z F K] (D : Divisor F K) :
    (k3V F K D : ℤ) - (k3V F K (k1G F K - D) : ℤ) =
      Divisor.deg F K D + 1 - (k2z F K : ℤ) := by
  rw [← k37 F K D]
  exact k3U F K D
theorem k1S [k1z F K] :
    Divisor.deg F K (k1G F K) = 2 * (k2z F K : ℤ) - 2 := by
  have h1 := k3T F K (k1G F K)
  have h2 := k37 F K 0
  rw [sub_zero] at h2
  rw [sub_self, k3X F K, ← h2] at h1
  change (k2z F K : ℤ) - 1 = Divisor.deg F K (k1G F K) + 1 - (k2z F K : ℤ) at h1
  omega
theorem k3S [k1z F K] :
    Divisor.deg F K (gfz F K) =
      2 * (k2z F K : ℤ) - 2 + 2 * (Module.finrank (RatFunc F) K : ℤ) := by
  have h := k1S F K
  unfold k1G at h
  rw [Divisor.k1Z, Divisor.deg_smul, k1W F K] at h
  omega
lemma k2J {B : Type*} [CommRing B] [IsDedekindDomain B]
    (P : HeightOneSpectrum B) (k : ℕ) {π : B}
    (hπ_mem : π ∈ P.asIdeal ^ k) (hπ_not : π ∉ P.asIdeal ^ (k + 1)) :
    Ideal.span ({π} : Set B) ⊔ P.asIdeal ^ (k + 1) = P.asIdeal ^ k := by
  let I : Ideal B := Ideal.span ({π} : Set B) ⊔ P.asIdeal ^ (k + 1)
  have hI_le : I ≤ P.asIdeal ^ k :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hπ_mem) (Ideal.pow_le_pow_right (Nat.le_succ k))
  have hPk1_le : P.asIdeal ^ (k + 1) ≤ I := le_sup_right
  have hPk_ne : P.asIdeal ^ k ≠ ⊥ := pow_ne_zero k P.ne_bot
  have hPk1_ne : P.asIdeal ^ (k + 1) ≠ ⊥ := pow_ne_zero (k + 1) P.ne_bot
  have hI_ne : I ≠ ⊥ := fun h0 => hPk1_ne (le_bot_iff.mp (h0 ▸ hPk1_le))
  have hnf_pow : ∀ m : ℕ, UniqueFactorizationMonoid.normalizedFactors (P.asIdeal ^ m) =
      Multiset.replicate m P.asIdeal := fun m => by
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible P.prime.irreducible,
      normalize_eq, Multiset.nsmul_singleton]
  have hle1 : UniqueFactorizationMonoid.normalizedFactors (P.asIdeal ^ k) ≤
      UniqueFactorizationMonoid.normalizedFactors I :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hPk_ne hI_ne).mp
      (Ideal.dvd_iff_le.mpr hI_le)
  have hle2 : UniqueFactorizationMonoid.normalizedFactors I ≤
      UniqueFactorizationMonoid.normalizedFactors (P.asIdeal ^ (k + 1)) :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI_ne hPk1_ne).mp
      (Ideal.dvd_iff_le.mpr hPk1_le)
  rw [hnf_pow k] at hle1
  rw [hnf_pow (k + 1)] at hle2
  have hcnt_ge : k ≤ (UniqueFactorizationMonoid.normalizedFactors I).count P.asIdeal := by
    simpa using Multiset.le_iff_count.mp hle1 P.asIdeal
  have hcnt_le : (UniqueFactorizationMonoid.normalizedFactors I).count P.asIdeal ≤ k + 1 := by
    simpa using Multiset.le_iff_count.mp hle2 P.asIdeal
  have hcnt_ne : (UniqueFactorizationMonoid.normalizedFactors I).count P.asIdeal ≠ k + 1 := by
    intro heq
    have hdvd_k1 : P.asIdeal ^ (k + 1) ∣ I := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hPk1_ne hI_ne,
        hnf_pow (k + 1), Multiset.le_iff_count]
      intro q
      by_cases hq : q = P.asIdeal
      · subst hq; simp [heq]
      · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hq)]; exact Nat.zero_le _
    have hI_le_k1 : I ≤ P.asIdeal ^ (k + 1) := Ideal.dvd_iff_le.mp hdvd_k1
    exact hπ_not (hI_le_k1 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton π))))
  have hcnt_eq : (UniqueFactorizationMonoid.normalizedFactors I).count P.asIdeal = k := by omega
  have hle_Pk : UniqueFactorizationMonoid.normalizedFactors I ≤
      UniqueFactorizationMonoid.normalizedFactors (P.asIdeal ^ k) := by
    rw [hnf_pow k, Multiset.le_iff_count]
    intro q
    by_cases hq : q = P.asIdeal
    · subst hq; simp [hcnt_eq]
    · have hq0 := Multiset.le_iff_count.mp hle2 q
      rw [Multiset.count_replicate, ite_eq_right (Ne.symm hq)] at hq0 ⊢
      exact hq0
  have hdvd_k : I ∣ P.asIdeal ^ k :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI_ne hPk_ne).mpr hle_Pk
  exact le_antisymm hI_le (Ideal.dvd_iff_le.mp hdvd_k)
lemma k4g
    {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B]
    (p : Ideal A) [p.IsMaximal] (P : HeightOneSpectrum B) [P.asIdeal.LiesOver p]
    (b₀ : B) :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ [Algebra (A ⧸ p) (B ⧸ P.asIdeal ^ k)] [IsScalarTower A (A ⧸ p) (B ⧸ P.asIdeal ^ k)],
      Algebra.trace (A ⧸ p) (B ⧸ P.asIdeal ^ k) (Ideal.Quotient.mk (P.asIdeal ^ k) b₀) =
        (k : A ⧸ p) * Algebra.trace (A ⧸ p) (B ⧸ P.asIdeal) (Ideal.Quotient.mk P.asIdeal b₀) := by
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  have : P.asIdeal.IsMaximal := P.isMaximal
  let : Algebra (A ⧸ p) (B ⧸ P.asIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.LiesOver.over.le
  have : IsScalarTower A (A ⧸ p) (B ⧸ P.asIdeal) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro _ _
    rcases eq_or_ne k 0 with rfl | hk0
    · let e1 : (B ⧸ P.asIdeal ^ 1) ≃ₐ[A ⧸ p] (B ⧸ P.asIdeal) :=
        { __ := Ideal.quotEquivOfEq (pow_one P.asIdeal)
          commutes' := Quotient.ind fun a => by
            change Ideal.quotEquivOfEq (pow_one P.asIdeal)
              (algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ 1) (Ideal.Quotient.mk p a)) =
              algebraMap (A ⧸ p) (B ⧸ P.asIdeal) (Ideal.Quotient.mk p a)
            have h1 : algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ 1) (Ideal.Quotient.mk p a) =
                Ideal.Quotient.mk (P.asIdeal ^ 1) (algebraMap A B a) := by
              change algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ 1) (algebraMap A (A ⧸ p) a) =
                algebraMap B (B ⧸ P.asIdeal ^ 1) (algebraMap A B a)
              rw [← IsScalarTower.algebraMap_apply A (A ⧸ p) (B ⧸ P.asIdeal ^ 1),
                ← IsScalarTower.algebraMap_apply A B (B ⧸ P.asIdeal ^ 1)]
            have h2 : algebraMap (A ⧸ p) (B ⧸ P.asIdeal) (Ideal.Quotient.mk p a) =
                Ideal.Quotient.mk P.asIdeal (algebraMap A B a) := by
              change algebraMap (A ⧸ p) (B ⧸ P.asIdeal) (algebraMap A (A ⧸ p) a) =
                algebraMap B (B ⧸ P.asIdeal) (algebraMap A B a)
              rw [← IsScalarTower.algebraMap_apply A (A ⧸ p) (B ⧸ P.asIdeal),
                ← IsScalarTower.algebraMap_apply A B (B ⧸ P.asIdeal)]
            rw [h1, h2]
            rfl }
      have htr := Algebra.trace_eq_of_algEquiv e1 (Ideal.Quotient.mk (P.asIdeal ^ 1) b₀)
      have he1_b0 : e1 (Ideal.Quotient.mk (P.asIdeal ^ 1) b₀) = Ideal.Quotient.mk P.asIdeal b₀ := rfl
      rw [he1_b0] at htr
      simpa using htr.symm
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hp_le_k1 : p ≤ (P.asIdeal ^ (k + 1)).comap (algebraMap A B) := by
        intro a ha
        rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
        have h1 : Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (algebraMap A B a) =
            algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)) (Ideal.Quotient.mk p a) := by
          change algebraMap B (B ⧸ P.asIdeal ^ (k + 1)) (algebraMap A B a) =
            algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)) (algebraMap A (A ⧸ p) a)
          rw [← IsScalarTower.algebraMap_apply A B (B ⧸ P.asIdeal ^ (k + 1)),
            ← IsScalarTower.algebraMap_apply A (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1))]
        rw [h1, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      have hp_le_k : p ≤ (P.asIdeal ^ k).comap (algebraMap A B) :=
        hp_le_k1.trans (Ideal.comap_mono (Ideal.pow_le_pow_right (Nat.le_succ k)))
      let : Algebra (A ⧸ p) (B ⧸ P.asIdeal ^ k) :=
        Ideal.Quotient.algebraQuotientOfLEComap hp_le_k
      have : IsScalarTower A (A ⧸ p) (B ⧸ P.asIdeal ^ k) := .of_algebraMap_eq' rfl
      have : FiniteDimensional (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)) :=
        Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1))
      have : FiniteDimensional (A ⧸ p) (B ⧸ P.asIdeal ^ k) :=
        Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ P.asIdeal ^ k)
      have : FiniteDimensional (A ⧸ p) (B ⧸ P.asIdeal) :=
        Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ P.asIdeal)
      let π_k : (B ⧸ P.asIdeal ^ (k + 1)) →ₐ[A ⧸ p] (B ⧸ P.asIdeal ^ k) :=
        { __ := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k))
          commutes' := Quotient.ind fun a => by
            change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k))
              (algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)) (Ideal.Quotient.mk p a)) =
              algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ k) (Ideal.Quotient.mk p a)
            have h1 : algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)) (Ideal.Quotient.mk p a) =
                Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (algebraMap A B a) := by
              change algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)) (algebraMap A (A ⧸ p) a) =
                algebraMap B (B ⧸ P.asIdeal ^ (k + 1)) (algebraMap A B a)
              rw [← IsScalarTower.algebraMap_apply A (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)),
                ← IsScalarTower.algebraMap_apply A B (B ⧸ P.asIdeal ^ (k + 1))]
            have h2 : algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ k) (Ideal.Quotient.mk p a) =
                Ideal.Quotient.mk (P.asIdeal ^ k) (algebraMap A B a) := by
              change algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ k) (algebraMap A (A ⧸ p) a) =
                algebraMap B (B ⧸ P.asIdeal ^ k) (algebraMap A B a)
              rw [← IsScalarTower.algebraMap_apply A (A ⧸ p) (B ⧸ P.asIdeal ^ k),
                ← IsScalarTower.algebraMap_apply A B (B ⧸ P.asIdeal ^ k)]
            rw [h1, h2]
            rfl }
      have hπ_surj : Function.Surjective π_k := by
        intro q
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ⟨Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) b, rfl⟩
      let J : Submodule (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)) := LinearMap.ker π_k.toLinearMap
      let T : (B ⧸ P.asIdeal ^ (k + 1)) →ₗ[A ⧸ p] (B ⧸ P.asIdeal ^ (k + 1)) :=
        Algebra.lmul (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)) (Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) b₀)
      have hTJ : ∀ q ∈ J, T q ∈ J := by
        intro q hq
        rw [LinearMap.mem_ker] at hq ⊢
        change π_k q = 0 at hq
        change π_k (Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) b₀ * q) = 0
        rw [map_mul, hq, mul_zero]
      have hsplit := k4e J T hTJ
      have hquot_tr : LinearMap.trace (A ⧸ p) ((B ⧸ P.asIdeal ^ (k + 1)) ⧸ J)
          (J.mapQ J T (fun q hq => Submodule.mem_comap.mpr (hTJ q hq))) =
          Algebra.trace (A ⧸ p) (B ⧸ P.asIdeal ^ k) (Ideal.Quotient.mk (P.asIdeal ^ k) b₀) := by
        let eQ : ((B ⧸ P.asIdeal ^ (k + 1)) ⧸ J) ≃ₗ[A ⧸ p] (B ⧸ P.asIdeal ^ k) :=
          π_k.toLinearMap.quotKerEquivOfSurjective hπ_surj
        have hconj : eQ.conj (J.mapQ J T (fun q hq => Submodule.mem_comap.mpr (hTJ q hq))) =
            Algebra.lmul (A ⧸ p) (B ⧸ P.asIdeal ^ k) (Ideal.Quotient.mk (P.asIdeal ^ k) b₀) := by
          ext y
          obtain ⟨q, rfl⟩ := hπ_surj y
          have hsymm : eQ.symm (π_k q) = Submodule.Quotient.mk q := by
            apply eQ.injective
            rw [eQ.apply_symm_apply]
            rfl
          change eQ ((J.mapQ J T _) (eQ.symm (π_k q))) = Ideal.Quotient.mk (P.asIdeal ^ k) b₀ * π_k q
          rw [hsymm, Submodule.mapQ_apply]
          change π_k (Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) b₀ * q) = _
          rw [map_mul]; rfl
        rw [← LinearMap.trace_conj' _ eQ, hconj]
        rfl
      have hnotle : ¬ P.asIdeal ^ k ≤ P.asIdeal ^ (k + 1) := by
        intro hle
        have hdvd : P.asIdeal ^ (k + 1) ∣ P.asIdeal ^ k := Ideal.dvd_iff_le.mpr hle
        rw [pow_succ] at hdvd
        have hdvd_top : P.asIdeal ∣ (⊤ : Ideal B) := by
          have hmul : P.asIdeal ^ k * P.asIdeal ∣ P.asIdeal ^ k * ⊤ := by simpa using hdvd
          exact (mul_dvd_mul_iff_left (pow_ne_zero k P.ne_bot)).mp hmul
        exact P.isMaximal.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hdvd_top))
      rw [IsConcreteLE.le_iff] at hnotle
      push Not at hnotle
      obtain ⟨π, hπ_mem, hπ_not⟩ := hnotle
      have hπ_ne : π ≠ 0 := by
        rintro rfl; exact hπ_not (zero_mem _)
      have hπ_val : P.intValuation π = WithZero.exp (-(k : ℤ)) := by
        have hle : P.intValuation π ≤ WithZero.exp (-(k : ℤ)) :=
          (P.intValuation_le_pow_iff_mem π k).mpr hπ_mem
        have hgt : WithZero.exp (-((k + 1 : ℕ) : ℤ)) < P.intValuation π := by
          by_contra h
          push Not at h
          exact hπ_not ((P.intValuation_le_pow_iff_mem π (k + 1)).mp h)
        have hne0 : P.intValuation π ≠ 0 := P.intValuation_ne_zero' ⟨π, mem_nonZeroDivisors_of_ne_zero hπ_ne⟩
        rw [← WithZero.exp_log hne0] at hle hgt ⊢
        rw [WithZero.exp_le_exp] at hle
        rw [WithZero.exp_lt_exp] at hgt
        congr 1; omega
      let ψ : (B ⧸ P.asIdeal) →ₗ[A ⧸ p] J :=
        { toFun := fun q => Quotient.liftOn' q
            (fun b => ⟨Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * b), by
              rw [LinearMap.mem_ker]
              change Ideal.Quotient.mk (P.asIdeal ^ k) (π * b) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mul_mem_right b _ hπ_mem⟩)
            (fun b₁ b₂ h => by
              have hsub : b₁ - b₂ ∈ P.asIdeal := (Submodule.quotientRel_def P.asIdeal).mp h
              apply Subtype.ext
              change Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * b₁) =
                Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * b₂)
              rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← mul_sub, pow_succ]
              exact Ideal.mul_mem_mul hπ_mem hsub)
          map_add' := fun q₁ q₂ => Quotient.inductionOn' q₁ fun b₁ => Quotient.inductionOn' q₂ fun b₂ =>
            Subtype.ext (by
              change Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * (b₁ + b₂)) =
                Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * b₁) +
                Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * b₂)
              rw [mul_add, map_add])
          map_smul' := fun c q => Quotient.inductionOn' c fun a => Quotient.inductionOn' q fun b =>
            Subtype.ext (by
              have hsc1 : (Ideal.Quotient.mk p a : A ⧸ p) • Ideal.Quotient.mk P.asIdeal b =
                  Ideal.Quotient.mk P.asIdeal (algebraMap A B a * b) := by
                rw [Algebra.smul_def]
                change algebraMap (A ⧸ p) (B ⧸ P.asIdeal) (algebraMap A (A ⧸ p) a) *
                    algebraMap B (B ⧸ P.asIdeal) b =
                  algebraMap B (B ⧸ P.asIdeal) (algebraMap A B a * b)
                rw [← IsScalarTower.algebraMap_apply A (A ⧸ p) (B ⧸ P.asIdeal),
                  IsScalarTower.algebraMap_apply A B (B ⧸ P.asIdeal), map_mul]
              have hsc2 : ((Ideal.Quotient.mk p a : A ⧸ p) •
                  (⟨Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * b), by
                    rw [LinearMap.mem_ker]
                    change Ideal.Quotient.mk (P.asIdeal ^ k) (π * b) = 0
                    rw [Ideal.Quotient.eq_zero_iff_mem]
                    exact Ideal.mul_mem_right b _ hπ_mem⟩ : J)).1 =
                  Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (algebraMap A B a * (π * b)) := by
                change (Ideal.Quotient.mk p a : A ⧸ p) • Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * b) = _
                rw [Algebra.smul_def]
                change algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)) (algebraMap A (A ⧸ p) a) *
                    algebraMap B (B ⧸ P.asIdeal ^ (k + 1)) (π * b) =
                  algebraMap B (B ⧸ P.asIdeal ^ (k + 1)) (algebraMap A B a * (π * b))
                rw [← IsScalarTower.algebraMap_apply A (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)),
                  IsScalarTower.algebraMap_apply A B (B ⧸ P.asIdeal ^ (k + 1)), ← map_mul]
              have hmk_a : (Quotient.mk'' a : A ⧸ p) = Ideal.Quotient.mk p a := rfl
              have hmk_b : (Quotient.mk'' b : B ⧸ P.asIdeal) = Ideal.Quotient.mk P.asIdeal b := rfl
              dsimp only [RingHom.id_apply]
              rw [hmk_a, hmk_b, hsc1]
              change Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * (algebraMap A B a * b)) =
                ((Ideal.Quotient.mk p a : A ⧸ p) •
                  (⟨Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * b), by
                    rw [LinearMap.mem_ker]
                    change Ideal.Quotient.mk (P.asIdeal ^ k) (π * b) = 0
                    rw [Ideal.Quotient.eq_zero_iff_mem]
                    exact Ideal.mul_mem_right b _ hπ_mem⟩ : J)).1
              rw [hsc2, mul_left_comm]) }
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        intro q hq
        induction q using Quotient.inductionOn' with
        | h b =>
          have hmem : π * b ∈ P.asIdeal ^ (k + 1) := by
            have := congr_arg Subtype.val hq
            exact Ideal.Quotient.eq_zero_iff_mem.mp this
          change Ideal.Quotient.mk P.asIdeal b = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          by_contra hb_not
          have hb_val : P.intValuation b = 1 :=
            HeightOneSpectrum.intValuation_eq_one_iff.mpr hb_not
          have hle : P.intValuation (π * b) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) :=
            (P.intValuation_le_pow_iff_mem (π * b) (k + 1)).mpr hmem
          rw [map_mul, hπ_val, hb_val, mul_one, WithZero.exp_le_exp] at hle
          omega
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨q, hq⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hx_mem : x ∈ P.asIdeal ^ k := by
          rw [LinearMap.mem_ker] at hq
          exact Ideal.Quotient.eq_zero_iff_mem.mp hq
        rw [← k2J P k hπ_mem hπ_not] at hx_mem
        obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hx_mem
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
        refine ⟨Ideal.Quotient.mk P.asIdeal r, Subtype.ext ?_⟩
        change Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * r) =
          Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * r + y)
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hy, add_zero]
      let eJ : (B ⧸ P.asIdeal) ≃ₗ[A ⧸ p] J := LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
      have hsub_tr : LinearMap.trace (A ⧸ p) J (T.restrict hTJ) =
          Algebra.trace (A ⧸ p) (B ⧸ P.asIdeal) (Ideal.Quotient.mk P.asIdeal b₀) := by
        have hconj : eJ.conj (Algebra.lmul (A ⧸ p) (B ⧸ P.asIdeal) (Ideal.Quotient.mk P.asIdeal b₀)) =
            T.restrict hTJ := by
          apply LinearMap.ext
          intro z
          obtain ⟨q, rfl⟩ := eJ.surjective z
          dsimp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [eJ.symm_apply_apply]
          induction q using Quotient.inductionOn' with
          | h b =>
            apply Subtype.ext
            change Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * (b₀ * b)) =
              Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) b₀ * Ideal.Quotient.mk (P.asIdeal ^ (k + 1)) (π * b)
            rw [← map_mul, mul_left_comm]
        rw [← hconj, LinearMap.trace_conj']
        rfl
      change LinearMap.trace (A ⧸ p) (B ⧸ P.asIdeal ^ (k + 1)) T = _
      rw [hsplit, hsub_tr, hquot_tr, ih hk_pos, Nat.cast_add, Nat.cast_one]
      ring
theorem k4b
    {A E B L : Type*} [CommRing A] [IsDedekindDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
    [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra A B] [Algebra E L] [Algebra A L] [IsScalarTower A E L] [IsScalarTower A B L]
    [IsIntegralClosure B A L] [Module.Finite A B] [Module.IsTorsionFree A B]
    [FiniteDimensional E L] [Algebra.IsSeparable E L]
    (p : HeightOneSpectrum A) (P : HeightOneSpectrum B) [P.asIdeal.LiesOver p.asIdeal]
    [Algebra.IsSeparable (A ⧸ p.asIdeal) (B ⧸ P.asIdeal)]
    (htame : (P.asIdeal.ramificationIdx A : A ⧸ p.asIdeal) ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count P.asIdeal =
      P.asIdeal.ramificationIdx A - 1 := by
  let : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
  have : IsScalarTower A (FractionRing A) (FractionRing B) :=
    FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    k3n (A := A) (E := E) (B := B) (L := L)
  have : p.asIdeal.IsMaximal := p.isMaximal
  have : P.asIdeal.IsMaximal := P.isMaximal
  let : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  let : Field (B ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  have hp' : p.asIdeal.map (algebraMap A B) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr p.ne_bot
  obtain ⟨Q, hPQ_sup, hmap_eq⟩ := Ideal.eq_prime_pow_mul_coprime hp' P.asIdeal
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p.asIdeal P.asIdeal hp'] at hmap_eq
  let e : ℕ := P.asIdeal.ramificationIdx A
  have he_pos : 1 ≤ e := Ideal.ramificationIdx_pos_of_isDedekindDomain' P.asIdeal p.ne_bot
  have hdvd1 : P.asIdeal ^ (e - 1) ∣ differentIdeal A B :=
    pow_sub_one_dvd_differentIdeal A P.asIdeal e p.ne_bot ⟨Q, hmap_eq⟩
  have hndvd : ¬ P.asIdeal ^ e ∣ differentIdeal A B := by
    have hcop : IsCoprime (P.asIdeal ^ e) Q := (Ideal.isCoprime_iff_sup_eq.mpr hPQ_sup).pow_left
    let : Algebra (A ⧸ p.asIdeal) (B ⧸ P.asIdeal ^ e) :=
      Ideal.Quotient.algebraQuotientOfLEComap (by
        rw [← Ideal.map_le_iff_le_comap, hmap_eq]; exact Ideal.mul_le_left)
    have : IsScalarTower A (A ⧸ p.asIdeal) (B ⧸ P.asIdeal ^ e) := .of_algebraMap_eq' rfl
    let : Algebra (A ⧸ p.asIdeal) (B ⧸ Q) :=
      Ideal.Quotient.algebraQuotientOfLEComap (by
        rw [← Ideal.map_le_iff_le_comap, hmap_eq]; exact Ideal.mul_le_right)
    have : IsScalarTower A (A ⧸ p.asIdeal) (B ⧸ Q) := .of_algebraMap_eq' rfl
    have : Module.Finite (A ⧸ p.asIdeal) (B ⧸ P.asIdeal ^ e) :=
      Module.Finite.of_restrictScalars_finite A (A ⧸ p.asIdeal) (B ⧸ P.asIdeal ^ e)
    have : Module.Finite (A ⧸ p.asIdeal) (B ⧸ Q) :=
      Module.Finite.of_restrictScalars_finite A (A ⧸ p.asIdeal) (B ⧸ Q)
    let e_alg : (B ⧸ p.asIdeal.map (algebraMap A B)) ≃ₐ[A ⧸ p.asIdeal]
        ((B ⧸ P.asIdeal ^ e) × (B ⧸ Q)) :=
      { __ := (Ideal.quotEquivOfEq hmap_eq).trans (Ideal.quotientMulEquivQuotientProd (P.asIdeal ^ e) Q hcop)
        commutes' := Quotient.ind fun _ => rfl }
    obtain ⟨xbar, hxbar⟩ : ∃ x, Algebra.trace (A ⧸ p.asIdeal) (B ⧸ P.asIdeal) x ≠ 0 := by
      simpa [LinearMap.ext_iff] using Algebra.trace_ne_zero (A ⧸ p.asIdeal) (B ⧸ P.asIdeal)
    obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    let k4r : B ⧸ P.asIdeal ^ e := Ideal.Quotient.mk (P.asIdeal ^ e) b₀
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e_alg.symm (k4r, 0))
    refine not_dvd_differentIdeal_of_intTrace_notMem A (P.asIdeal ^ e) Q hmap_eq.symm y ?_ ?_
    · have h2 := congr_arg Prod.snd (congr_arg e_alg hy)
      simp only [AlgEquiv.apply_symm_apply] at h2
      change Ideal.Quotient.mk Q y = 0 at h2
      exact Ideal.Quotient.eq_zero_iff_mem.mp h2
    · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_eq_of_isDedekindDomain,
        hy, Algebra.trace_eq_of_algEquiv, Algebra.trace_prod_apply]
      simp only [map_zero, add_zero, k4r]
      rw [k4g p.asIdeal P b₀ e he_pos]
      exact mul_ne_zero htame hxbar
  have hdiff_ne : differentIdeal A B ≠ ⊥ := by
    intro hbot
    have h0 : ((differentIdeal A B : Ideal B) : FractionalIdeal B⁰ L) = 0 := by simp [hbot]
    rw [coeIdeal_differentIdeal A E L B, inv_eq_zero] at h0
    exact FractionalIdeal.dual_ne_zero A E (one_ne_zero : (1 : FractionalIdeal B⁰ L) ≠ 0) h0
  have hnf_pow : ∀ m : ℕ, UniqueFactorizationMonoid.normalizedFactors (P.asIdeal ^ m) =
      Multiset.replicate m P.asIdeal := fun m => by
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible P.prime.irreducible,
      normalize_eq, Multiset.nsmul_singleton]
  have hge : e - 1 ≤ (UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count P.asIdeal := by
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ P.ne_bot) hdiff_ne).mp hdvd1
    rw [hnf_pow] at hle
    simpa using Multiset.le_iff_count.mp hle P.asIdeal
  have hlt : (UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count P.asIdeal < e := by
    by_contra hnot
    push Not at hnot
    apply hndvd
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ P.ne_bot) hdiff_ne, hnf_pow, Multiset.le_iff_count]
    intro q
    by_cases hq : q = P.asIdeal
    · subst hq; simpa using hnot
    · simp [Multiset.count_replicate, Ne.symm hq]
  omega
noncomputable def Place.ramificationIdx (P : Place F K) : ℕ :=
  match P with
  | Sum.inl v => v.asIdeal.ramificationIdx F[X]
  | Sum.inr w => w.asIdeal.ramificationIdx (k1y F)
lemma Place.ramificationIdx_pos (P : Place F K) : 1 ≤ Place.ramificationIdx F K P := by
  cases P with
  | inl v =>
    have hunder_ne : v.asIdeal.under F[X] ≠ ⊥ := by
      intro hbot
      have : Algebra.IsIntegral F[X] (gfb F K) := IsIntegralClosure.isIntegral_algebra F[X] K
      exact v.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
    exact Ideal.ramificationIdx_pos_of_isDedekindDomain' v.asIdeal hunder_ne
  | inr w =>
    have := k2M F K w
    exact Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal (k2K F).ne_bot
lemma k4a
    (htame : ringChar F = 0 ∨ Module.finrank (RatFunc F) K < ringChar F)
    (P : Place F K) :
    gfz F K P = (Place.ramificationIdx F K P : ℤ) - 1 := by
  have he_pos : 1 ≤ Place.ramificationIdx F K P := Place.ramificationIdx_pos F K P
  have hord : k17 F K P = Place.ramificationIdx F K P - 1 := by
    cases P with
    | inl v =>
      have hunder_ne : v.asIdeal.under F[X] ≠ ⊥ := by
        intro hbot
        have : Algebra.IsIntegral F[X] (gfb F K) := IsIntegralClosure.isIntegral_algebra F[X] K
        exact v.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
      let p : HeightOneSpectrum F[X] := ⟨v.asIdeal.under F[X], inferInstance, hunder_ne⟩
      have : v.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
      have : p.asIdeal.IsMaximal := p.isMaximal
      have : v.asIdeal.IsMaximal := v.isMaximal
      let : Field (F[X] ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
      let : Field (gfb F K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
      have hchar_eq : ringChar (F[X] ⧸ p.asIdeal) = ringChar F := by
        have : CharP (F[X] ⧸ p.asIdeal) (ringChar F) :=
          (RingHom.charP_iff_charP (algebraMap F (F[X] ⧸ p.asIdeal)) (ringChar F)).mp
            (ringChar.charP F)
        exact ringChar.eq (F[X] ⧸ p.asIdeal) (ringChar F)
      have hef_le : v.asIdeal.ramificationIdx F[X] * v.asIdeal.inertiaDeg F[X] ≤
          Module.finrank (RatFunc F) K := by
        classical
        let : Fintype (p.asIdeal.primesOver (gfb F K)) := Fintype.ofFinite _
        rw [← k2t F K, ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (gfb F K)]
        exact Finset.single_le_sum (f := fun Q : p.asIdeal.primesOver (gfb F K) =>
            Q.1.ramificationIdx F[X] * Q.1.inertiaDeg F[X])
          (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ ⟨v.asIdeal, v.isPrime, inferInstance⟩)
      have hv_e_pos : 1 ≤ v.asIdeal.ramificationIdx F[X] := he_pos
      have hf_pos : 1 ≤ v.asIdeal.inertiaDeg F[X] := Ideal.inertiaDeg_pos v.asIdeal F[X]
      have he_le : v.asIdeal.ramificationIdx F[X] ≤ Module.finrank (RatFunc F) K :=
        (Nat.le_mul_of_pos_right _ hf_pos).trans hef_le
      have hf_le : v.asIdeal.inertiaDeg F[X] ≤ Module.finrank (RatFunc F) K :=
        (Nat.le_mul_of_pos_left _ hv_e_pos).trans hef_le
      have : FiniteDimensional (F[X] ⧸ p.asIdeal) (gfb F K ⧸ v.asIdeal) :=
        Module.Finite.of_restrictScalars_finite F[X] _ _
      have hfin_eq : Module.finrank (F[X] ⧸ p.asIdeal) (gfb F K ⧸ v.asIdeal) =
          v.asIdeal.inertiaDeg F[X] := (Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal v.asIdeal).symm
      have : Algebra.IsSeparable (F[X] ⧸ p.asIdeal) (gfb F K ⧸ v.asIdeal) := by
        apply k3o
        rw [hchar_eq, hfin_eq]
        rcases htame with h0 | hlt
        · exact Or.inl h0
        · exact Or.inr (lt_of_le_of_lt hf_le hlt)
      have htame_e : (v.asIdeal.ramificationIdx F[X] : F[X] ⧸ p.asIdeal) ≠ 0 := by
        rcases htame with h0 | hlt
        · have : CharP (F[X] ⧸ p.asIdeal) 0 := by rw [← h0, ← hchar_eq]; exact ringChar.charP _
          have : CharZero (F[X] ⧸ p.asIdeal) := CharP.charP_to_charZero _
          exact Nat.cast_ne_zero.mpr (by omega)
        · have : CharP (F[X] ⧸ p.asIdeal) (ringChar F) := by
            rw [← hchar_eq]; exact ringChar.charP _
          rw [ne_eq, CharP.cast_eq_zero_iff (F[X] ⧸ p.asIdeal) (ringChar F)]
          exact Nat.not_dvd_of_pos_of_lt hv_e_pos (lt_of_le_of_lt he_le hlt)
      exact k4b (A := F[X]) (E := RatFunc F) (B := gfb F K) (L := K) p v htame_e
    | inr w =>
      have : w.asIdeal.LiesOver (k2K F).asIdeal := k2M F K w
      have : (k2K F).asIdeal.IsMaximal := (k2K F).isMaximal
      have : w.asIdeal.IsMaximal := w.isMaximal
      let : Field (k1y F ⧸ (k2K F).asIdeal) := Ideal.Quotient.field _
      let : Field (k1A F K ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      have hchar_eq : ringChar (k1y F ⧸ (k2K F).asIdeal) = ringChar F := by
        have : CharP (k1y F ⧸ (k2K F).asIdeal) (ringChar F) :=
          (RingHom.charP_iff_charP (algebraMap F (k1y F ⧸ (k2K F).asIdeal))
            (ringChar F)).mp (ringChar.charP F)
        exact ringChar.eq (k1y F ⧸ (k2K F).asIdeal) (ringChar F)
      have hef_le : w.asIdeal.ramificationIdx (k1y F) * w.asIdeal.inertiaDeg (k1y F) ≤
          Module.finrank (RatFunc F) K := by
        classical
        let : Fintype ((k2K F).asIdeal.primesOver (k1A F K)) := Fintype.ofFinite _
        rw [← k2u F K, ← Ideal.sum_ramification_inertia_eq_finrank (k2K F).asIdeal (k1A F K)]
        exact Finset.single_le_sum (f := fun Q : (k2K F).asIdeal.primesOver (k1A F K) =>
            Q.1.ramificationIdx (k1y F) * Q.1.inertiaDeg (k1y F))
          (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ ⟨w.asIdeal, w.isPrime, inferInstance⟩)
      have hw_e_pos : 1 ≤ w.asIdeal.ramificationIdx (k1y F) := he_pos
      have hf_pos : 1 ≤ w.asIdeal.inertiaDeg (k1y F) := Ideal.inertiaDeg_pos w.asIdeal (k1y F)
      have he_le : w.asIdeal.ramificationIdx (k1y F) ≤ Module.finrank (RatFunc F) K :=
        (Nat.le_mul_of_pos_right _ hf_pos).trans hef_le
      have hf_le : w.asIdeal.inertiaDeg (k1y F) ≤ Module.finrank (RatFunc F) K :=
        (Nat.le_mul_of_pos_left _ hw_e_pos).trans hef_le
      have : FiniteDimensional (k1y F ⧸ (k2K F).asIdeal) (k1A F K ⧸ w.asIdeal) :=
        Module.Finite.of_restrictScalars_finite (k1y F) _ _
      have hfin_eq : Module.finrank (k1y F ⧸ (k2K F).asIdeal) (k1A F K ⧸ w.asIdeal) =
          w.asIdeal.inertiaDeg (k1y F) :=
        (Ideal.inertiaDeg_eq_of_isMaximal (k2K F).asIdeal w.asIdeal).symm
      have : Algebra.IsSeparable (k1y F ⧸ (k2K F).asIdeal) (k1A F K ⧸ w.asIdeal) := by
        apply k3o
        rw [hchar_eq, hfin_eq]
        rcases htame with h0 | hlt
        · exact Or.inl h0
        · exact Or.inr (lt_of_le_of_lt hf_le hlt)
      have htame_e : (w.asIdeal.ramificationIdx (k1y F) : k1y F ⧸ (k2K F).asIdeal) ≠ 0 := by
        rcases htame with h0 | hlt
        · have : CharP (k1y F ⧸ (k2K F).asIdeal) 0 := by
            rw [← h0, ← hchar_eq]; exact ringChar.charP _
          have : CharZero (k1y F ⧸ (k2K F).asIdeal) := CharP.charP_to_charZero _
          exact Nat.cast_ne_zero.mpr (by omega)
        · have : CharP (k1y F ⧸ (k2K F).asIdeal) (ringChar F) := by
            rw [← hchar_eq]; exact ringChar.charP _
          rw [ne_eq, CharP.cast_eq_zero_iff (k1y F ⧸ (k2K F).asIdeal) (ringChar F)]
          exact Nat.not_dvd_of_pos_of_lt hw_e_pos (lt_of_le_of_lt he_le hlt)
      exact k4b (A := k1y F) (E := RatFunc F) (B := k1A F K) (L := K)
        (k2K F) w htame_e
  rw [k16, hord, Nat.cast_sub he_pos, Nat.cast_one]
theorem k4c [k1z F K]
    (htame : ringChar F = 0 ∨ Module.finrank (RatFunc F) K < ringChar F) :
    (gfz F K).support.sum (fun P =>
        ((Place.ramificationIdx F K P : ℤ) - 1) * (Place.deg F K P : ℤ)) =
      2 * (k2z F K : ℤ) - 2 + 2 * (Module.finrank (RatFunc F) K : ℤ) := by
  rw [← k3S F K]
  unfold Divisor.deg
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [k4a F K htame P]
theorem k4d [IsAlgClosed F]
    (htame : ringChar F = 0 ∨ Module.finrank (RatFunc F) K < ringChar F) :
    (gfz F K).support.sum (fun P => ((Place.ramificationIdx F K P : ℤ) - 1)) =
      2 * (k2z F K : ℤ) - 2 + 2 * (Module.finrank (RatFunc F) K : ℤ) := by
  have h := k4c F K htame
  rw [← h]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Place.k1T F K P, Nat.cast_one, mul_one]
noncomputable def k3G {ι : Type*} (s : ι → K) : Submodule F[X] K :=
  Submodule.span F[X] (Set.range s)
noncomputable def k2p (Δ : Divisor F K) : Submodule F[X] K where
  carrier := { f : K | ∀ v : HeightOneSpectrum (gfb F K),
    v.valuation K f ≤ WithZero.exp (Δ (Sum.inl v)) }
  zero_mem' v := by simp
  add_mem' ha hb v := (Valuation.map_add (v.valuation K) _ _).trans (max_le (ha v) (hb v))
  smul_mem' p f hf v := by
    change v.valuation K (p • f) ≤ WithZero.exp (Δ (Sum.inl v))
    rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply F[X] (gfb F K) K]
    exact (mul_le_mul' (v.valuation_le_one (algebraMap F[X] (gfb F K) p)) (hf v)).trans
      (by rw [one_mul])
lemma k3H {ι : Type*} {Δ : Divisor F K} {s : ι → K}
    (hs : ∀ i, s i ∈ k3Y F K Δ) :
    k3G F K s ≤ k2p F K Δ := by
  rw [k3G, Submodule.span_le]
  rintro _ ⟨i, rfl⟩ v
  exact hs i (Sum.inl v)
abbrev k3F (Δ : Divisor F K) {ι : Type*} (s : ι → K) : Type _ :=
  k2p F K Δ ⧸ (k3G F K s).comap (k2p F K Δ).subtype
lemma k3m : IsScalarTower F F[X] K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F (RatFunc F) K,
      IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]
end FiniteSeparable
end PlacesAndProductFormula
end ge2
end
