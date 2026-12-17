import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Length
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.PointBlowup7000
import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.SurfaceCanonical7000
import ProximityPrize.SubmissionLower.SmoothAdjunction7000
import ProximityPrize.SubmissionLower.EmbeddedSNC7000
import ProximityPrize.SubmissionLower.CurveFiberDeg7000
import ProximityPrize.SubmissionLower.TameJung7000
import ProximityPrize.SubmissionLower.ProjNoetherP27000
import ProximityPrize.SubmissionLower.P2CechHodge7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Rational Lift Graphs, Vertical Contact & Separable Horizontal Contact (`BranchContactCore7000`)

Core building blocks for Theorem 22.J Case 1 (small different `0 < G / d ≤ p / 4`):
1. **Smooth rational lift graphs `IsRatLiftGraph S z_i C_i`**: pairwise disjointness, smoothness,
   regular parameters `(u, x)` at every point `P ∈ C_i`, genus `0` adjunction `ℓ_i = R · C_i = -C_i²`,
   positivity `1 ≤ ℓ_i` when `G > 0`, and local Jacobian equation `(derZ u)⁻¹ = g + u · D_u(g)` of
   `R` at every point of an unramified graph.
2. **Vertical contact bound (`sum_vertDifferent_inter_ratLiftGraph_le`)**: discrete maximum
   principle on `E V / F_x V` combined with `{A, B}^⊥` negative definiteness (`Z² < 0` for nonzero
   effective `Z ∈ {A, B}^⊥`) proving `∑_i E · C_i ≤ D · E`, plus the ramified-shift count bound `≤ H_v`.
3. **Wild/tame 1D different bound, blowup adjunction defect, separable horizontal contact, and
   inseparable-implies-`X`-separable dichotomy**.
-/

namespace BranchContactCore7000

noncomputable section

open scoped BigOperators Classical Polynomial
open IsLocalRing IsDedekindDomain
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000
open SurfaceInter7000 SurfaceCanonical7000 SmoothAdjunction7000 EmbeddedSNC7000
open CurveFiberDeg7000 TameJung7000 ProjNoetherP27000 P2CechHodge7000

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

/-- Pointwise evaluation of a finite sum of `Finsupp`s (e.g. divisors). -/
lemma div_finset_sum_apply {α M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

/-- A non-trivial `R`-linear combination of regular parameters `u, v` cannot lie in `m^2`. -/
lemma linear_combo_notMem_sq {R : Type*} [CommRing R] [IsSmoothLocal2D R]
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
lemma param_left_multAt_one {R : Type*} [CommRing R] [IsSmoothLocal2D R]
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

/-- If `R ⧸ I` is a simple `R`-module, then `I` is a maximal ideal of `R`. -/
lemma ideal_isMaximal_of_isSimpleModule_quot {R : Type*} [CommRing R] {I : Ideal R}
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

/-- Helper: if `x ∈ P` is not in `maximalIdeal P`, then `x.1⁻¹ ∈ P`. -/
lemma inv_mem_of_notMem_maximalIdeal_pt {P : Subalgebra C K} [IsLocalRing P]
    {x : P} (hnot : x ∉ maximalIdeal P) : x.1⁻¹ ∈ P := by
  have hu : IsUnit x := by by_contra hnu; exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain ⟨u, hu'⟩ := hu
  have h1 : x.1 * (u⁻¹ : Pˣ).1.1 = 1 :=
    congr_arg Subtype.val (show x * (u⁻¹ : Pˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)
  have hx0 : x.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have h2 : x.1⁻¹ = (u⁻¹ : Pˣ).1.1 := by apply mul_left_cancel₀ hx0; rw [mul_inv_cancel₀ hx0, h1]
  exact h2 ▸ (u⁻¹ : Pˣ).1.2

/-- Convenience shorthand for `X0` inside `K`. -/
abbrev Xk (C K : Type*) [Field C] [Field K] [Algebra (K0Field C) K] : K :=
  algebraMap (K0Field C) K (K0Field.X0 C)

/-- Convenience shorthand for `z0` inside `K`. -/
abbrev zk (C K : Type*) [Field C] [Field K] [Algebra (K0Field C) K] : K :=
  algebraMap (K0Field C) K (K0Field.z0 C)

omit [Algebra C K] in
lemma Xk_ne_zero [Algebra (K0Field C) K] : Xk C K ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.X0_ne_zero C)

omit [Algebra C K] in
lemma zk_ne_zero [Algebra (K0Field C) K] : zk C K ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.z0_ne_zero C)

lemma Xk_notMem_range [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] :
    Xk C K ∉ Set.range (algebraMap C K) := by
  rintro ⟨c, hc⟩
  have h1 : K0Field.X0 C = algebraMap C (K0Field C) c := by
    apply (algebraMap (K0Field C) K).injective
    rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]; exact hc.symm
  have hder := congr_arg (derX0 C) h1
  rw [derX0_X0, Derivation.map_algebraMap] at hder
  exact one_ne_zero hder

lemma zk_notMem_range [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] :
    zk C K ∉ Set.range (algebraMap C K) := by
  rintro ⟨c, hc⟩
  have h1 : K0Field.z0 C = algebraMap C (K0Field C) c := by
    apply (algebraMap (K0Field C) K).injective
    rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]; exact hc.symm
  have hder := congr_arg (derZ0 C) h1
  rw [derZ0_z0, Derivation.map_algebraMap] at hder
  exact one_ne_zero hder

lemma Xk_sub_const_ne_zero [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] (c : C) :
    Xk C K - algebraMap C K c ≠ 0 :=
  fun h => Xk_notMem_range ⟨c, (sub_eq_zero.mp h).symm⟩

lemma zk_sub_const_ne_zero [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] (c : C) :
    zk C K - algebraMap C K c ≠ 0 :=
  fun h => zk_notMem_range ⟨c, (sub_eq_zero.mp h).symm⟩

variable [IsAlgClosed C]

omit [IsAlgClosed C] in
/-- Pointwise nonnegativity for an effective divisor `0 ≤ D` as `0 ≤ D W`. -/
lemma div_nonneg_apply {S : SmoothProjSurface C K} {D : S.Div} (h : 0 ≤ D)
    (W : S.toProjModel.PrimeDiv) : 0 ≤ D W := by
  simpa using h W

/-- At a closed point `P ∈ E`, any nonzero `a ∈ P.1` with `ord_E(a) = 0` shares no
height-1 prime with `localEq S P E`. -/
lemma coprime_localEq_of_ordVal_zero (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    {P : S.toProjModel.ClosedPt} (hPE : P.onDiv E)
    {a : P.1} (ha0 : a ≠ 0) (ha_ordE : S.ordVal E a.1 = 0) :
    ∀ (p : Ideal P.1) [p.IsPrime], p.height = 1 → ¬ (a ∈ p ∧ localEq S P E ∈ p) := by
  intro p hp hht ⟨hap, heP⟩
  have hq := primeDiv_comap_height_one S P E hPE
  have hq_span := localEq_span_of_onDiv S P E hPE
  have hpr : (Ideal.span ({localEq S P E} : Set P.1)).IsPrime := hq_span ▸ hq.1
  have hne_bot : Ideal.span ({localEq S P E} : Set P.1) ≠ ⊥ := hq_span ▸ hq.2.1
  have hle : Ideal.span ({localEq S P E} : Set P.1) ≤ p := (Ideal.span_singleton_le_iff_mem p).mpr heP
  have hp_lt_max : p < maximalIdeal P.1 :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) ((IsSmoothLocal2D.height_eq_one_iff p).mp hht).2
  have hEq_p : p = Ideal.span ({localEq S P E} : Set P.1) :=
    (IsSmoothLocal2D.eq_of_prime_lt_prime hne_bot hp_lt_max hle).symm
  rw [hEq_p] at hap
  obtain ⟨q, hq_eq⟩ := Ideal.mem_span_singleton.mp hap
  have hq0 : q.1 ≠ 0 := fun h0 => ha0 (by
    have hq_zero : q = 0 := Subtype.ext h0
    rw [hq_zero, mul_zero] at hq_eq; exact hq_eq)
  have hval : a.1 = (localEq S P E).1 * q.1 := congr_arg Subtype.val hq_eq
  rw [hval, ordVal_mul S E (localEq_val_ne_zero S P E) hq0, ordVal_localEq_self S P E hPE] at ha_ordE
  have hq_nn : 0 ≤ S.ordVal E q.1 := (dvrOrd_nonneg_iff E.1 hq0).mpr (hPE q.2)
  omega

/-! ## Section 1: Smooth Rational Lift Graphs & Local Jacobian Equation of `R` -/

section RatLiftGraphs

variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

/-- A prime divisor `C_i` on `S` is a **rational lift graph** over `z_i ∈ C` if it lies in the
fiber `z0 = z_i` and has `A · C_i = 1`. -/
def IsRatLiftGraph (S : SmoothProjSurface C K) (z_i : C) (C_i : S.toProjModel.PrimeDiv) : Prop :=
  0 < S.ordVal C_i (zk C K - algebraMap C K z_i) ∧
    inter S (poleDivX S) (Finsupp.single C_i 1) = 1

/-- A shift `z_i ∈ C` is **unramified on all sheets** if every horizontal-over-`X` component of the
fiber `z0 = z_i` has coefficient `0` in `differentDiv S`. -/
def IsUnramifiedShift (S : SmoothProjSurface C K) (z_i : C) : Prop :=
  ∀ W : S.toProjModel.PrimeDiv,
    0 < S.ordVal W (zk C K - algebraMap C K z_i) →
    0 < inter S (poleDivX S) (Finsupp.single W 1) →
    differentDiv S W = 0

lemma isUnramifiedShift_differentDiv_zero {S : SmoothProjSurface C K} {z_i : C}
    {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) (hunr : IsUnramifiedShift S z_i) :
    differentDiv S C_i = 0 :=
  hunr C_i hG.1 (by rw [hG.2]; omega)

omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Any rational lift graph `C_i` is vertical over `ℙ¹_z`, so `B · C_i = 0`. -/
lemma ratLiftGraph_inter_B_eq_zero {S : SmoothProjSurface C K}
    (hnoZ : NoBasePt S (zk C K)) {z_i : C} {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) :
    inter S (poleDivZ S) (Finsupp.single C_i 1) = 0 := by
  rw [← poleDiv_z0_eq S]
  exact inter_poleDiv_single_vertical_eq_zero S (zk_notMem_range (C := C) (K := K)) hnoZ
    (Or.inr ⟨z_i, hG.1⟩)

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Two prime divisors in distinct finite `f`-fibers share no closed point and have intersection `0`. -/
lemma disjoint_of_distinct_fiber {S : SmoothProjSurface C K} {f : K}
    (hf_nc : f ∉ Set.range (algebraMap C K)) (hno : NoBasePt S f)
    {D₁ D₂ : S.toProjModel.PrimeDiv} {c₁ c₂ : C} (hne_c : c₁ ≠ c₂)
    (h₁ : 0 < S.ordVal D₁ (f - algebraMap C K c₁))
    (h₂ : 0 < S.ordVal D₂ (f - algebraMap C K c₂)) :
    D₁ ≠ D₂ ∧ (∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv D₁ ∧ P.onDiv D₂)) ∧
      inter S (Finsupp.single D₁ 1) (Finsupp.single D₂ 1) = 0 := by
  have hfc : ∀ c : C, f - algebraMap C K c ≠ 0 := fun c h => hf_nc ⟨c, (sub_eq_zero.mp h).symm⟩
  have hf0 : f ≠ 0 := fun h => hf_nc ⟨0, by rw [map_zero, h]⟩
  have hne : D₁ ≠ D₂ := by
    rintro rfl
    obtain ⟨h1_in, h1_m⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₁)).mp h₁
    obtain ⟨h2_in, h2_m⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₂)).mp h₂
    have hdiff_m : (⟨algebraMap C K (c₂ - c₁), D₁.1.algebraMap_mem _⟩ : D₁.1) ∈ maximalIdeal D₁.1 := by
      have heq : (⟨algebraMap C K (c₂ - c₁), D₁.1.algebraMap_mem _⟩ : D₁.1) =
          ⟨f - algebraMap C K c₁, h1_in⟩ - ⟨f - algebraMap C K c₂, h2_in⟩ :=
        Subtype.ext (by change algebraMap C K (c₂ - c₁) = (f - algebraMap C K c₁) - (f - algebraMap C K c₂)
                        rw [map_sub]; ring)
      rw [heq]; exact (maximalIdeal D₁.1).sub_mem h1_m h2_m
    have hu : IsUnit (⟨algebraMap C K (c₂ - c₁), D₁.1.algebraMap_mem _⟩ : D₁.1) :=
      isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (c₂ - c₁)⁻¹, D₁.1.algebraMap_mem _⟩,
        Subtype.ext (by change algebraMap C K (c₂ - c₁) * algebraMap C K (c₂ - c₁)⁻¹ = 1
                        rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne_c.symm), map_one])⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp hdiff_m hu
  have hdisj : ∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv D₁ ∧ P.onDiv D₂) := by
    intro P ⟨hP1, hP2⟩
    have hcontra_fP : f ∈ P.1 → False := fun hfP => by
      have hf1_P : (⟨f - algebraMap C K c₁, P.1.sub_mem hfP (P.1.algebraMap_mem c₁)⟩ : P.1) ∈ maximalIdeal P.1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        obtain ⟨_, hmD⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₁)).mp h₁
        exact (IsLocalRing.mem_maximalIdeal _).mp hmD (hu.map (Subalgebra.inclusion hP1).toRingHom)
      have hf2_P : (⟨f - algebraMap C K c₂, P.1.sub_mem hfP (P.1.algebraMap_mem c₂)⟩ : P.1) ∈ maximalIdeal P.1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        obtain ⟨_, hmD⟩ := (dvrOrd_pos_iff D₂.1 (hfc c₂)).mp h₂
        exact (IsLocalRing.mem_maximalIdeal _).mp hmD (hu.map (Subalgebra.inclusion hP2).toRingHom)
      have hdiff_m : (⟨algebraMap C K (c₂ - c₁), P.1.algebraMap_mem _⟩ : P.1) ∈ maximalIdeal P.1 := by
        have heq : (⟨algebraMap C K (c₂ - c₁), P.1.algebraMap_mem _⟩ : P.1) =
            ⟨f - algebraMap C K c₁, P.1.sub_mem hfP (P.1.algebraMap_mem c₁)⟩ -
            ⟨f - algebraMap C K c₂, P.1.sub_mem hfP (P.1.algebraMap_mem c₂)⟩ :=
          Subtype.ext (by change algebraMap C K (c₂ - c₁) = (f - algebraMap C K c₁) - (f - algebraMap C K c₂)
                          rw [map_sub]; ring)
        rw [heq]; exact (maximalIdeal P.1).sub_mem hf1_P hf2_P
      have hu : IsUnit (⟨algebraMap C K (c₂ - c₁), P.1.algebraMap_mem _⟩ : P.1) :=
        isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (c₂ - c₁)⁻¹, P.1.algebraMap_mem _⟩,
          Subtype.ext (by change algebraMap C K (c₂ - c₁) * algebraMap C K (c₂ - c₁)⁻¹ = 1
                          rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne_c.symm), map_one])⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hdiff_m hu
    rcases hno P with hfP | hfinvP
    · exact hcontra_fP hfP
    · have hfinv_m : (⟨f⁻¹, hfinvP⟩ : P.1) ∈ maximalIdeal P.1 := by
        by_contra hnot
        have h := inv_mem_of_notMem_maximalIdeal_pt (x := (⟨f⁻¹, hfinvP⟩ : P.1)) hnot
        rw [inv_inv] at h; exact hcontra_fP h
      let w : P.1 := ⟨1 - algebraMap C K c₁ * f⁻¹, P.1.sub_mem P.1.one_mem (P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP)⟩
      have hw_not_m : w ∉ maximalIdeal P.1 := by
        intro hwm
        have hcf : (⟨algebraMap C K c₁ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩ : P.1) ∈ maximalIdeal P.1 :=
          (maximalIdeal P.1).mul_mem_left (algebraMap C P.1 c₁) hfinv_m
        have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
          have heq : (1 : P.1) = w + ⟨algebraMap C K c₁ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩ :=
            Subtype.ext (by change (1 : K) = (1 - algebraMap C K c₁ * f⁻¹) + algebraMap C K c₁ * f⁻¹; ring)
          rw [heq]; exact (maximalIdeal P.1).add_mem hwm hcf
        exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      have hwinv : w.1⁻¹ ∈ P.1 := inv_mem_of_notMem_maximalIdeal_pt hw_not_m
      have hsub_inv_P : (f - algebraMap C K c₁)⁻¹ ∈ P.1 := by
        have heq : (f - algebraMap C K c₁)⁻¹ = f⁻¹ * w.1⁻¹ := by
          change (f - algebraMap C K c₁)⁻¹ = f⁻¹ * (1 - algebraMap C K c₁ * f⁻¹)⁻¹
          have h1 : f - algebraMap C K c₁ = f * (1 - algebraMap C K c₁ * f⁻¹) := by
            rw [mul_sub, mul_one, ← mul_assoc, mul_comm f, mul_assoc, mul_inv_cancel₀ hf0, mul_one]
          rw [h1, mul_inv, mul_comm]
        rw [heq]; exact P.1.mul_mem hfinvP hwinv
      have hnn : 0 ≤ S.ordVal D₁ (f - algebraMap C K c₁)⁻¹ :=
        (dvrOrd_nonneg_iff D₁.1 (inv_ne_zero (hfc c₁))).mpr (hP1 hsub_inv_P)
      rw [ordVal_inv S D₁ (hfc c₁)] at hnn; omega
  refine ⟨hne, hdisj, ?_⟩
  rw [inter_single_single S D₁ D₂, one_mul, one_mul, primeInter_of_ne S hne]
  suffices primeInterDistinct S D₁ D₂ = 0 by rw [this]; rfl
  rw [primeInterDistinct_eq_sum_of_subset S hne ∅ (fun P h1 h2 => (hdisj P ⟨h1, h2⟩).elim)]
  simp

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- A prime divisor in a finite `f`-fiber and a prime divisor in the `∞`-fiber share no closed point
and have intersection `0`. -/
lemma disjoint_of_fin_and_inf_fiber {S : SmoothProjSurface C K} {f : K}
    (hf_nc : f ∉ Set.range (algebraMap C K)) (hno : NoBasePt S f)
    {D₁ D₂ : S.toProjModel.PrimeDiv} {c₁ : C}
    (h₁ : 0 < S.ordVal D₁ (f - algebraMap C K c₁))
    (h₂ : S.ordVal D₂ f < 0) :
    D₁ ≠ D₂ ∧ (∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv D₁ ∧ P.onDiv D₂)) ∧
      inter S (Finsupp.single D₁ 1) (Finsupp.single D₂ 1) = 0 := by
  have hf0 : f ≠ 0 := fun h => hf_nc ⟨0, by rw [map_zero, h]⟩
  have hfc : f - algebraMap C K c₁ ≠ 0 := fun h => hf_nc ⟨c₁, (sub_eq_zero.mp h).symm⟩
  have hne : D₁ ≠ D₂ := by
    rintro rfl
    have h1_in : f - algebraMap C K c₁ ∈ D₁.1 := ((dvrOrd_pos_iff D₁.1 hfc).mp h₁).1
    have hf_in : f ∈ D₁.1 := by
      have : f = (f - algebraMap C K c₁) + algebraMap C K c₁ := by ring
      rw [this]; exact D₁.1.add_mem h1_in (D₁.1.algebraMap_mem c₁)
    have hnn : 0 ≤ S.ordVal D₁ f := (dvrOrd_nonneg_iff D₁.1 hf0).mpr hf_in
    omega
  have hdisj : ∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv D₁ ∧ P.onDiv D₂) := by
    intro P ⟨hP1, hP2⟩
    rcases hno P with hfP | hfinvP
    · have hnn : 0 ≤ S.ordVal D₂ f := (dvrOrd_nonneg_iff D₂.1 hf0).mpr (hP2 hfP)
      omega
    · have hfinv_m : (⟨f⁻¹, hfinvP⟩ : P.1) ∈ maximalIdeal P.1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        have hpos : 0 < S.ordVal D₂ f⁻¹ := by rw [ordVal_inv S D₂ hf0]; omega
        obtain ⟨_, hmD⟩ := (dvrOrd_pos_iff D₂.1 (inv_ne_zero hf0)).mp hpos
        exact (IsLocalRing.mem_maximalIdeal _).mp hmD (hu.map (Subalgebra.inclusion hP2).toRingHom)
      let w : P.1 := ⟨1 - algebraMap C K c₁ * f⁻¹, P.1.sub_mem P.1.one_mem (P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP)⟩
      have hw_not_m : w ∉ maximalIdeal P.1 := by
        intro hwm
        have hcf : (⟨algebraMap C K c₁ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩ : P.1) ∈ maximalIdeal P.1 :=
          (maximalIdeal P.1).mul_mem_left (algebraMap C P.1 c₁) hfinv_m
        have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
          have heq : (1 : P.1) = w + ⟨algebraMap C K c₁ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩ :=
            Subtype.ext (by change (1 : K) = (1 - algebraMap C K c₁ * f⁻¹) + algebraMap C K c₁ * f⁻¹; ring)
          rw [heq]; exact (maximalIdeal P.1).add_mem hwm hcf
        exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      have hwinv : w.1⁻¹ ∈ P.1 := inv_mem_of_notMem_maximalIdeal_pt hw_not_m
      have hsub_inv_P : (f - algebraMap C K c₁)⁻¹ ∈ P.1 := by
        have heq : (f - algebraMap C K c₁)⁻¹ = f⁻¹ * w.1⁻¹ := by
          change (f - algebraMap C K c₁)⁻¹ = f⁻¹ * (1 - algebraMap C K c₁ * f⁻¹)⁻¹
          have h1 : f - algebraMap C K c₁ = f * (1 - algebraMap C K c₁ * f⁻¹) := by
            rw [mul_sub, mul_one, ← mul_assoc, mul_comm f, mul_assoc, mul_inv_cancel₀ hf0, mul_one]
          rw [h1, mul_inv, mul_comm]
        rw [heq]; exact P.1.mul_mem hfinvP hwinv
      have hnn : 0 ≤ S.ordVal D₁ (f - algebraMap C K c₁)⁻¹ :=
        (dvrOrd_nonneg_iff D₁.1 (inv_ne_zero hfc)).mpr (hP1 hsub_inv_P)
      rw [ordVal_inv S D₁ hfc] at hnn; omega
  refine ⟨hne, hdisj, ?_⟩
  rw [inter_single_single S D₁ D₂, one_mul, one_mul, primeInter_of_ne S hne]
  suffices primeInterDistinct S D₁ D₂ = 0 by rw [this]; rfl
  rw [primeInterDistinct_eq_sum_of_subset S hne ∅ (fun P h1 h2 => (hdisj P ⟨h1, h2⟩).elim)]
  simp

omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Two rational lift graphs for distinct shifts `z₁ ≠ z₂` are distinct, share no closed point, and
have intersection `0`. -/
lemma ratLiftGraph_disjoint {S : SmoothProjSurface C K}
    (hnoZ : NoBasePt S (zk C K)) {z₁ z₂ : C} (hne : z₁ ≠ z₂)
    {C₁ C₂ : S.toProjModel.PrimeDiv}
    (h₁ : IsRatLiftGraph S z₁ C₁) (h₂ : IsRatLiftGraph S z₂ C₂) :
    C₁ ≠ C₂ ∧ (∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv C₁ ∧ P.onDiv C₂)) ∧
      inter S (Finsupp.single C₁ 1) (Finsupp.single C₂ 1) = 0 :=
  disjoint_of_distinct_fiber (zk_notMem_range (C := C) (K := K)) hnoZ hne h₁.1 h₂.1

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Verticality of a prime divisor `D` over a basepoint-free `f ∉ C` is equivalent to `poleDiv S f · D = 0`. -/
lemma vertical_iff_inter_poleDiv_eq_zero (S : SmoothProjSurface C K) {f : K}
    (hf_nc : f ∉ Set.range (algebraMap C K)) (hno : NoBasePt S f)
    (D : S.toProjModel.PrimeDiv) :
    (S.ordVal D f < 0 ∨ ∃ c₀ : C, 0 < S.ordVal D (f - algebraMap C K c₀)) ↔
      inter S (poleDiv S f) (Finsupp.single D 1) = 0 := by
  have hf0 : f ≠ 0 := fun h => hf_nc ⟨0, by rw [map_zero, h]⟩
  have hfc : ∀ c : C, f - algebraMap C K c ≠ 0 := fun c h => hf_nc ⟨c, (sub_eq_zero.mp h).symm⟩
  constructor
  · exact inter_poleDiv_single_vertical_eq_zero S hf_nc hno
  · intro hinter0
    by_contra hnot
    push Not at hnot
    obtain ⟨hge0, hle0⟩ := hnot
    have hfD0 : S.ordVal D f = 0 := by
      have hle := hle0 0; rw [map_zero, sub_zero] at hle; omega
    have hhoriz : ∀ c : C, S.ordVal D (f - algebraMap C K c) = 0 := fun c => by
      have hf_in : f ∈ D.1 := (dvrOrd_nonneg_iff D.1 hf0).mp (by unfold SmoothProjSurface.ordVal at hfD0; omega)
      have hge : 0 ≤ S.ordVal D (f - algebraMap C K c) :=
        (dvrOrd_nonneg_iff D.1 (hfc c)).mpr (D.1.sub_mem hf_in (D.1.algebraMap_mem c))
      have hle := hle0 c; omega
    obtain ⟨hfbar_nc, hfin, hEq⟩ := inter_poleDiv_single_horiz_eq_finrank S hf_nc hno hfD0 hhoriz
    have : FiniteDimensional (RatFunc C) (LxOf hfbar_nc) := hfin
    have hpos : 0 < Module.finrank (RatFunc C) (LxOf hfbar_nc) := Module.finrank_pos
    omega

omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- At every closed point `P` on a rational lift graph `C_i` (`A · C_i = 1`), the local coordinate
`x` of `ℙ¹_X` (`X0 - x_0` or `X0⁻¹`) together with `u = localEq S P C_i` generates `maximalIdeal P.1`! -/
theorem ratLiftGraph_local_x_param {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) {z_i : C} {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) (P : S.toProjModel.ClosedPt) (hPC : P.onDiv C_i) :
    ∃ (x : P.1),
      ((∃ x₀ : C, x.1 = Xk C K - algebraMap C K x₀) ∨ x.1 = (Xk C K)⁻¹) ∧
      maximalIdeal P.1 = Ideal.span ({localEq S P C_i, x} : Set P.1) := by
  have hX0_ne : Xk C K ≠ 0 := Xk_ne_zero
  have hX_nc : Xk C K ∉ Set.range (algebraMap C K) := Xk_notMem_range
  have hC_horiz : S.ordVal C_i (Xk C K) = 0 ∧ ∀ c : C, S.ordVal C_i (Xk C K - algebraMap C K c) = 0 := by
    have hnv : ¬ (S.ordVal C_i (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S.ordVal C_i (Xk C K - algebraMap C K c₀)) := by
      rw [vertical_iff_inter_poleDiv_eq_zero S hX_nc hnoX C_i, poleDiv_X0_eq S, hG.2]; omega
    push Not at hnv
    have h0 : S.ordVal C_i (Xk C K) = 0 := by have := hnv.2 0; rw [map_zero, sub_zero] at this; omega
    refine ⟨h0, fun c => ?_⟩
    have hin : Xk C K ∈ C_i.1 := (dvrOrd_nonneg_iff C_i.1 hX0_ne).mp (by unfold SmoothProjSurface.ordVal at h0; omega)
    have hge : 0 ≤ S.ordVal C_i (Xk C K - algebraMap C K c) :=
      (dvrOrd_nonneg_iff C_i.1 (Xk_sub_const_ne_zero c)).mpr (C_i.1.sub_mem hin (C_i.1.algebraMap_mem c))
    have := hnv.2 c; omega
  have hfinish : ∀ (x : P.1), x ∈ maximalIdeal P.1 → x ≠ 0 → S.ordVal C_i x.1 = 0 →
      inter S (zeroDiv S x.1) (Finsupp.single C_i 1) = 1 →
      maximalIdeal P.1 = Ideal.span ({localEq S P C_i, x} : Set P.1) := by
    intro x hxm hx0 hx_ord hinter1
    have hx1 : x.1 ≠ 0 := fun h => hx0 (Subtype.ext h)
    let T : Finset S.toProjModel.PrimeDiv := (zeroDiv S x.1).support
    have hT : ∀ D : S.toProjModel.PrimeDiv, P.onDiv D → S.ordVal D x.1 ≠ 0 → D ∈ T := fun D hPD hne => by
      have hnn : 0 ≤ S.ordVal D x.1 := (dvrOrd_nonneg_iff D.1 hx1).mpr (hPD x.2)
      exact Finsupp.mem_support_iff.mpr (by rw [zeroDiv_apply]; omega)
    have hlen_sum := localInterLength_eq_sum_ordVal S P C_i hPC hx0 hx_ord T hT
    have hsum_le : ∑ D ∈ T, S.ordVal D x.1 * (localInter S P D C_i : ℤ) ≤
        inter S (zeroDiv S x.1) (Finsupp.single C_i 1) := by
      rw [inter_single_one_right, Finsupp.sum]
      refine Finset.sum_le_sum fun D hD => ?_
      have hD_pos : 0 < S.ordVal D x.1 := by
        have := Finsupp.mem_support_iff.mp hD; rw [zeroDiv_apply] at this; omega
      have hDC : D ≠ C_i := fun hEq => by subst hEq; omega
      have hzd : zeroDiv S x.1 D = S.ordVal D x.1 := by rw [zeroDiv_apply]; omega
      rw [hzd, primeInter_of_ne S hDC]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hD_pos)
      by_cases hPD : P.onDiv D
      · exact_mod_cast (by
          unfold primeInterDistinct; rw [dite_eq_right hDC]
          exact Finset.single_le_sum (f := fun Q => localInter S Q D C_i) (fun _ _ => Nat.zero_le _)
            ((finite_common_closedPt S hDC).mem_toFinset.mpr ⟨hPD, hPC⟩) : localInter S P D C_i ≤ primeInterDistinct S D C_i)
      · rw [localInter_eq_zero_of_not_onDiv_left S P hPD C_i]; exact Nat.cast_nonneg _
    have hlen_le1 : LocalSurface2D7000.localInterLength P.1 x (localEq S P C_i) ≤ 1 := by omega
    have hcop : ∀ (p : Ideal P.1) [p.IsPrime], p.height = 1 → ¬ (x ∈ p ∧ localEq S P C_i ∈ p) :=
      coprime_localEq_of_ordVal_zero S C_i hPC hx0 hx_ord
    have hI_le : Ideal.span ({x, localEq S P C_i} : Set P.1) ≤ maximalIdeal P.1 := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hxm, IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P C_i hPC ▸ (primeDiv_comap_height_one S P C_i hPC).1).ne_top
        (Ideal.subset_span rfl)⟩
    have hI_ne_top : Ideal.span ({x, localEq S P C_i} : Set P.1) ≠ ⊤ := fun htop =>
      (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
    have hlen_ne : Module.length P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1)) ≠ ⊤ :=
      LocalSurface2D7000.length_quotient_span_pair_ne_top hx0 hcop
    have hlen_pos : 0 < LocalSurface2D7000.localInterLength P.1 x (localEq S P C_i) := by
      unfold LocalSurface2D7000.localInterLength
      have hnt : Nontrivial (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1)) :=
        Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
      have hne0 : Module.length P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1)) ≠ 0 :=
        ne_of_gt (Module.length_pos_iff.mpr hnt)
      have : (Module.length P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1))).toNat ≠ 0 :=
        fun h0 => hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
      omega
    have hlen1 : Module.length P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1)) = 1 := by
      unfold LocalSurface2D7000.localInterLength at hlen_le1 hlen_pos
      have htoNat : (Module.length P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1))).toNat = 1 := by omega
      rw [← ENat.natCast_toNat hlen_ne, htoNat]; rfl
    have hsimple : IsSimpleModule P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1)) :=
      Module.length_eq_one_iff.mp hlen1
    have hI_max : (Ideal.span ({x, localEq S P C_i} : Set P.1)).IsMaximal :=
      ideal_isMaximal_of_isSimpleModule_quot hsimple
    rw [Set.pair_comm]
    exact (IsLocalRing.eq_maximalIdeal hI_max).symm
  have hfin_X : Xk C K ∈ P.1 → ∃ (x : P.1),
      ((∃ x₀ : C, x.1 = Xk C K - algebraMap C K x₀) ∨ x.1 = (Xk C K)⁻¹) ∧
      maximalIdeal P.1 = Ideal.span ({localEq S P C_i, x} : Set P.1) := fun hXP => by
    let x₀ : C := P.ev ⟨Xk C K, hXP⟩
    let x : P.1 := ⟨Xk C K - algebraMap C K x₀, P.1.sub_mem hXP (P.1.algebraMap_mem x₀)⟩
    have hxm : x ∈ maximalIdeal P.1 := by
      rw [← ProjModel.ClosedPt.ev_eq_zero_iff P]
      change P.ev (⟨Xk C K, hXP⟩ - algebraMap C P.1 x₀) = 0
      rw [map_sub, P.ev.commutes]; exact sub_self _
    have hx0 : x ≠ 0 := fun h => Xk_sub_const_ne_zero x₀ (congr_arg Subtype.val h)
    have hlin : zeroDiv S x.1 = poleDivX S + S.principalDiv x.1 := by
      have h1 := principalDiv_eq_zeroDiv_sub_poleDiv S (Xk_sub_const_ne_zero x₀)
      have h2 : poleDiv S x.1 = poleDivX S := by
        change poleDiv S (Xk C K - algebraMap C K x₀) = poleDivX S
        rw [poleDiv_sub_const S x₀ (Xk_sub_const_ne_zero x₀), poleDiv_X0_eq S]
      change zeroDiv S (Xk C K - algebraMap C K x₀) = poleDivX S + S.principalDiv (Xk C K - algebraMap C K x₀)
      rw [← h2, h1]; abel
    have hinter1 : inter S (zeroDiv S x.1) (Finsupp.single C_i 1) = 1 := by
      rw [hlin, map_add, LinearMap.add_apply, hG.2, inter_principalDiv_left S x.1, add_zero]
    exact ⟨x, Or.inl ⟨x₀, rfl⟩, hfinish x hxm hx0 (hC_horiz.2 x₀) hinter1⟩
  rcases hnoX P with hXP | hXinvP
  · exact hfin_X hXP
  · by_cases hXinv_m : (⟨(Xk C K)⁻¹, hXinvP⟩ : P.1) ∈ maximalIdeal P.1
    · let x : P.1 := ⟨(Xk C K)⁻¹, hXinvP⟩
      have hx0 : x ≠ 0 := fun h => inv_ne_zero hX0_ne (congr_arg Subtype.val h)
      have hx_ord : S.ordVal C_i x.1 = 0 := by
        change S.ordVal C_i (Xk C K)⁻¹ = 0; rw [ordVal_inv S C_i hX0_ne, hC_horiz.1, neg_zero]
      have hzd_eq : zeroDiv S x.1 = poleDivX S := by
        ext D; rw [zeroDiv_apply, poleDivX_apply, ordVal_inv S D hX0_ne]
      have hinter1 : inter S (zeroDiv S x.1) (Finsupp.single C_i 1) = 1 := by rw [hzd_eq]; exact hG.2
      exact ⟨x, Or.inr rfl, hfinish x hXinv_m hx0 hx_ord hinter1⟩
    · have hXP : Xk C K ∈ P.1 := by
        have h := inv_mem_of_notMem_maximalIdeal_pt (x := (⟨(Xk C K)⁻¹, hXinvP⟩ : P.1)) hXinv_m
        rwa [inv_inv] at h
      exact hfin_X hXP

omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Every rational lift graph `C_i` is a smooth curve on `S`. -/
lemma ratLiftGraph_isSmoothCurve {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) {z_i : C} {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) :
    IsSmoothCurve S C_i := fun P hPC => by
  obtain ⟨x, _, hmax⟩ := ratLiftGraph_local_x_param hnoX hG P hPC
  exact (param_left_multAt_one hmax).2

/-- Every rational lift graph `C_i` has genus `0`, satisfies `(K_S + C_i) · C_i = -2`, and obeys
`R · C_i = - C_i²`. -/
theorem ratLiftGraph_adjunction {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    {z_i : C} {C_i : S.toProjModel.PrimeDiv} (hG : IsRatLiftGraph S z_i C_i) :
    inter S (canonicalDiv S + Finsupp.single C_i 1) (Finsupp.single C_i 1) = -2 ∧
      inter S (differentDiv S) (Finsupp.single C_i 1) =
        - inter S (Finsupp.single C_i 1) (Finsupp.single C_i 1) := by
  have hsm : IsSmoothCurve S C_i := ratLiftGraph_isSmoothCurve hnoX hG
  have hX0_ne : Xk C K ≠ 0 := Xk_ne_zero
  have hX_nc : Xk C K ∉ Set.range (algebraMap C K) := Xk_notMem_range
  have hC_horiz : S.ordVal C_i (Xk C K) = 0 ∧ ∀ c : C, S.ordVal C_i (Xk C K - algebraMap C K c) = 0 := by
    have hnv : ¬ (S.ordVal C_i (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S.ordVal C_i (Xk C K - algebraMap C K c₀)) := by
      rw [vertical_iff_inter_poleDiv_eq_zero S hX_nc hnoX C_i, poleDiv_X0_eq S, hG.2]; omega
    push Not at hnv
    have h0 : S.ordVal C_i (Xk C K) = 0 := by have := hnv.2 0; rw [map_zero, sub_zero] at this; omega
    refine ⟨h0, fun c => ?_⟩
    have hin : Xk C K ∈ C_i.1 := (dvrOrd_nonneg_iff C_i.1 hX0_ne).mp (by unfold SmoothProjSurface.ordVal at h0; omega)
    have hge : 0 ≤ S.ordVal C_i (Xk C K - algebraMap C K c) :=
      (dvrOrd_nonneg_iff C_i.1 (Xk_sub_const_ne_zero c)).mpr (C_i.1.sub_mem hin (C_i.1.algebraMap_mem c))
    have := hnv.2 c; omega
  obtain ⟨hxbar_nc, hfin_x, hdeg_x⟩ := inter_poleDiv_single_horiz_eq_finrank S hX_nc hnoX hC_horiz.1 hC_horiz.2
  rw [poleDiv_X0_eq S, hG.2] at hdeg_x
  have hfinrank1 : Module.finrank (RatFunc C) (LxOf hxbar_nc) = 1 := by omega
  let L := IsLocalRing.ResidueField C_i.1
  let e_rat : RatFunc C ≃ₐ[C] L := by
    have hbij : Function.Bijective (ratFuncHomOfTrans hxbar_nc) := by
      refine ⟨(ratFuncHomOfTrans hxbar_nc).injective, ?_⟩
      intro y
      let f : RatFunc C →ₗ[RatFunc C] LxOf hxbar_nc := Algebra.linearMap (RatFunc C) (LxOf hxbar_nc)
      have htop : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq (by
        rw [LinearMap.finrank_range_of_inj (algebraMap (RatFunc C) (LxOf hxbar_nc)).injective,
          Module.finrank_self, hfinrank1])
      obtain ⟨r, hr⟩ := (htop ▸ Submodule.mem_top : (show LxOf hxbar_nc from y) ∈ LinearMap.range f)
      exact ⟨r, hr⟩
    exact AlgEquiv.ofBijective (ratFuncHomOfTrans hxbar_nc) hbij
  let : Algebra (RatFunc C) L := e_rat.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower C (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun c => (e_rat.commutes c).symm
  let : Algebra C[X] L := ((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
  have : IsScalarTower C[X] (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C C[X] L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
    rw [← IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  let : Algebra (CurveRR7000.InftyRing C) L :=
    ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
  have : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C (CurveRR7000.InftyRing C) L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c =
      algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C)
        (algebraMap C (CurveRR7000.InftyRing C) c))
    rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
      ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  have : FiniteDimensional (RatFunc C) L := hfin_x
  have : Algebra.IsSeparable (RatFunc C) L := by
    refine ⟨fun y => ?_⟩
    obtain ⟨r, rfl⟩ := e_rat.surjective y
    show (minpoly (RatFunc C) (algebraMap (RatFunc C) L r)).Separable
    rw [minpoly.eq_X_sub_C]; exact Polynomial.separable_X_sub_C
  have hfin1_L : Module.finrank (RatFunc C) L = 1 := hfinrank1
  have htame1 : ringChar C = 0 ∨ Module.finrank (RatFunc C) L < ringChar C := by
    rw [hfin1_L]
    rcases CharP.char_is_prime_or_zero C (ringChar C) with hp | h0
    · exact Or.inr hp.one_lt
    · exact Or.inl h0
  have hram1 : ∀ v : CurveRR7000.Place C L, CurveRR7000.Place.ramificationIdx C L v = 1 := fun v => by
    have hpos : 0 < CurveRR7000.Place.ramificationIdx C L v := CurveRR7000.Place.ramificationIdx_pos C L v
    have hle : CurveRR7000.Place.ramificationIdx C L v ≤ 1 := by
      cases v with
      | inl w =>
        have hunder_ne : w.asIdeal.under C[X] ≠ ⊥ := by
          intro hbot
          have : Algebra.IsIntegral C[X] (CurveRR7000.O_fin C L) := IsIntegralClosure.isIntegral_algebra C[X] L
          exact w.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
        let p : HeightOneSpectrum C[X] := ⟨w.asIdeal.under C[X], inferInstance, hunder_ne⟩
        have : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
        let : Fintype (p.asIdeal.primesOver (CurveRR7000.O_fin C L)) := Fintype.ofFinite _
        have hsum := Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (CurveRR7000.O_fin C L)
        rw [CurveRR7000.finrank_O_fin C L, hfin1_L] at hsum
        have h1 : w.asIdeal.ramificationIdx C[X] * w.asIdeal.inertiaDeg C[X] ≤ 1 := by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun Q : p.asIdeal.primesOver (CurveRR7000.O_fin C L) =>
              Q.1.ramificationIdx C[X] * Q.1.inertiaDeg C[X]) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ ⟨w.asIdeal, w.isPrime, inferInstance⟩)
        have hfp : 0 < w.asIdeal.inertiaDeg C[X] := Ideal.inertiaDeg_pos w.asIdeal C[X]
        exact Nat.le_of_mul_le_mul_right (h1.trans (Nat.le_mul_of_pos_right 1 hfp)) hfp
      | inr w =>
        have := CurveRR7000.inftyPlace_liesOver C L w
        let : Fintype ((CurveRR7000.inftyMaxIdeal C).asIdeal.primesOver (CurveRR7000.O_inf C L)) := Fintype.ofFinite _
        have hsum := Ideal.sum_ramification_inertia_eq_finrank (CurveRR7000.inftyMaxIdeal C).asIdeal (CurveRR7000.O_inf C L)
        rw [CurveRR7000.finrank_O_inf C L, hfin1_L] at hsum
        have h1 : w.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) *
            w.asIdeal.inertiaDeg (CurveRR7000.InftyRing C) ≤ 1 := by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun Q : (CurveRR7000.inftyMaxIdeal C).asIdeal.primesOver (CurveRR7000.O_inf C L) =>
              Q.1.ramificationIdx (CurveRR7000.InftyRing C) * Q.1.inertiaDeg (CurveRR7000.InftyRing C))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨w.asIdeal, w.isPrime, inferInstance⟩)
        have hfp : 0 < w.asIdeal.inertiaDeg (CurveRR7000.InftyRing C) :=
          Ideal.inertiaDeg_pos w.asIdeal (CurveRR7000.InftyRing C)
        exact Nat.le_of_mul_le_mul_right (h1.trans (Nat.le_mul_of_pos_right 1 hfp)) hfp
    omega
  have hg0 : CurveRR7000.genus C L = 0 := by
    have hrh := CurveRR7000.tame_riemannHurwitz_isAlgClosed C L htame1
    rw [hfin1_L] at hrh
    have hsum0 : (CurveRR7000.diffDiv C L).support.sum
        (fun P => ((CurveRR7000.Place.ramificationIdx C L P : ℤ) - 1)) = 0 :=
      Finset.sum_eq_zero fun P _ => by rw [hram1 P]; norm_num
    rw [hsum0] at hrh
    omega
  have hadj := smooth_adjunction_eq_two_genus_sub_two S C_i hsm
  rw [hg0] at hadj
  have hKC : inter S (canonicalDiv S + Finsupp.single C_i 1) (Finsupp.single C_i 1) = -2 := by
    simpa using hadj
  have hBC : inter S (poleDivZ S) (Finsupp.single C_i 1) = 0 := ratLiftGraph_inter_B_eq_zero hnoZ hG
  have hRC : inter S (differentDiv S) (Finsupp.single C_i 1) =
      - inter S (Finsupp.single C_i 1) (Finsupp.single C_i 1) := by
    unfold differentDiv
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hG.2, hBC]
    simp only [map_add, LinearMap.add_apply] at hKC
    linarith
  exact ⟨hKC, hRC⟩

/-- On a minimal resolution (`R` nef) with `G = R · B > 0`, every rational lift graph `C_i`
satisfies `1 ≤ R · C_i` (even if `C_i` lies in `Supp(R)`!). -/
theorem ratLiftGraph_ell_pos_of_G_pos {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : inter S (poleDivX S) (poleDivZ S) = (Module.finrank (K0Field C) K : ℤ))
    (hnef : ∀ D : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single D 1))
    (hGpos : 0 < inter S (differentDiv S) (poleDivZ S))
    {z_i : C} {C_i : S.toProjModel.PrimeDiv} (hG : IsRatLiftGraph S z_i C_i) :
    1 ≤ inter S (differentDiv S) (Finsupp.single C_i 1) := by
  have hnn : 0 ≤ inter S (differentDiv S) (Finsupp.single C_i 1) := hnef C_i
  by_contra hlt
  have hRC0 : inter S (differentDiv S) (Finsupp.single C_i 1) = 0 := by omega
  have hC2 : inter S (Finsupp.single C_i 1) (Finsupp.single C_i 1) = 0 := by
    have h := (ratLiftGraph_adjunction hnoX hnoZ hG).2; omega
  have hBC : inter S (poleDivZ S) (Finsupp.single C_i 1) = 0 := ratLiftGraph_inter_B_eq_zero hnoZ hG
  let d : ℤ := (Module.finrank (K0Field C) K : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr Module.finrank_pos
  have hAB_pos : 0 < inter S (poleDivX S) (poleDivZ S) := by rw [hAB]; exact hd_pos
  have hBA : inter S (poleDivZ S) (poleDivX S) = d := by rw [inter_comm, hAB]
  let v : S.Div := d • Finsupp.single C_i 1 - poleDivZ S
  let Rperp : S.Div := d • differentDiv S - (inter S (differentDiv S) (poleDivZ S)) • poleDivX S -
      (inter S (differentDiv S) (poleDivX S)) • poleDivZ S
  have hvA : inter S v (poleDivX S) = 0 := by
    dsimp only [v]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_comm S (Finsupp.single C_i 1) (poleDivX S), hG.2, hBA]; ring
  have hvB : inter S v (poleDivZ S) = 0 := by
    dsimp only [v]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_comm S (Finsupp.single C_i 1) (poleDivZ S), hBC, hBB]; ring
  have hv2 : inter S v v = 0 := by
    dsimp only [v]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_comm S (Finsupp.single C_i 1) (poleDivZ S), hC2, hBC, hBB]; ring
  have hRA : inter S Rperp (poleDivX S) = 0 := by
    dsimp only [Rperp]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hAA, hBA]; ring
  have hRB : inter S Rperp (poleDivZ S) = 0 := by
    dsimp only [Rperp]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hAB, hBB]; ring
  have hvR : inter S v Rperp = - d * inter S (differentDiv S) (poleDivZ S) := by
    dsimp only [v, Rperp]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_comm S (Finsupp.single C_i 1) (differentDiv S), hRC0,
      inter_comm S (Finsupp.single C_i 1) (poleDivX S), hG.2,
      inter_comm S (Finsupp.single C_i 1) (poleDivZ S), hBC,
      inter_comm S (poleDivZ S) (differentDiv S), hBA, hBB]
    ring
  have hvR_neg : inter S v Rperp < 0 := by nlinarith
  let t : ℤ := - (|inter S Rperp Rperp| + 1)
  let W : S.Div := t • v + Rperp
  have hWA : inter S W (poleDivX S) = 0 := by
    dsimp only [W]; simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, hvA, hRA]; ring
  have hWB : inter S W (poleDivZ S) = 0 := by
    dsimp only [W]; simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, hvB, hRB]; ring
  have hW2_le : inter S W W ≤ 0 :=
    inter_self_nonpos_of_perp_AB S (poleDivX S) (poleDivZ S) W hAA hBB hAB_pos hWA hWB
  have hW2_eq : inter S W W = 2 * t * inter S v Rperp + inter S Rperp Rperp := by
    dsimp only [W]
    simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      hv2, inter_comm S Rperp v]; ring
  have hpos_W2 : 0 < inter S W W := by
    rw [hW2_eq]
    have h1 : -|inter S Rperp Rperp| ≤ inter S Rperp Rperp := neg_abs_le _
    dsimp only [t]; nlinarith [abs_nonneg (inter S Rperp Rperp)]
  linarith

/-- **Local Jacobian Equation of `R` on an Unramified Graph**:
At every closed point `P ∈ C_i` of a rational lift graph with `R C_i = 0`, using the regular
parameters `(u, x)` (`u = localEq S P C_i`, `x = Xk - x₀` or `Xk⁻¹`):
1. `S.ordVal C_i (zk - z_i) = 1`,
2. `∃ g : P.1, zk - z_i = u.1 * g.1`,
3. `derZ u ≠ 0`, `derZ g / derZ u ∈ P.1`, `(derZ u)⁻¹ ∈ P.1`, and
   `(derZ u)⁻¹ = g.1 + u.1 * (derZ g / derZ u)`,
4. For EVERY prime divisor `W` passing through `P`, `S.ordVal W (derZ u)⁻¹ = differentDiv S W`,
5. `localInterLength P.1 g u ≤ inter S (differentDiv S) (single C_i 1)`. -/
theorem ratLiftGraph_unramified_local_eq {S : SmoothProjSurface C K}
    (hnoZ : NoBasePt S (zk C K))
    {z_i : C} {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) (hRC0 : differentDiv S C_i = 0)
    (P : S.toProjModel.ClosedPt) (hPC : P.onDiv C_i)
    {x : P.1} (hx_form : (∃ x₀ : C, x.1 = Xk C K - algebraMap C K x₀) ∨ x.1 = (Xk C K)⁻¹)
    (hmax : maximalIdeal P.1 = Ideal.span ({localEq S P C_i, x} : Set P.1)) :
    let u := localEq S P C_i
    S.ordVal C_i (zk C K - algebraMap C K z_i) = 1 ∧
    derZ C K u.1 ≠ 0 ∧
    (derZ C K u.1)⁻¹ ∈ P.1 ∧
    (∀ W : S.toProjModel.PrimeDiv, P.onDiv W → S.ordVal W (derZ C K u.1)⁻¹ = differentDiv S W) ∧
    ∃ g : P.1,
      zk C K - algebraMap C K z_i = u.1 * g.1 ∧
      derZ C K g.1 / derZ C K u.1 ∈ P.1 ∧
      (derZ C K u.1)⁻¹ = g.1 + u.1 * (derZ C K g.1 / derZ C K u.1) ∧
      (LocalSurface2D7000.localInterLength P.1 g u : ℤ) ≤
        inter S (differentDiv S) (Finsupp.single C_i 1) := by
  dsimp only
  set u : P.1 := localEq S P C_i
  have hu0 : u.1 ≠ 0 := fun h => localEq_ne_zero S P C_i (Subtype.ext h)
  have hjac_spec := jac_params_ne_zero_and_div_mem S P hmax
  have hjac_ne0 : jac (C := C) u.1 x.1 ≠ 0 := hjac_spec.1
  have hderZ_x : derZ C K x.1 = 0 := by
    rcases hx_form with ⟨x₀, hxEq⟩ | hxEq
    · rw [hxEq, map_sub, derZ_X0, Derivation.map_algebraMap, sub_self]
    · rw [hxEq, Derivation.leibniz_inv, derZ_X0, smul_zero]
  have hderX_x : (∃ x₀ : C, x.1 = Xk C K - algebraMap C K x₀ ∧ derX C K x.1 = 1) ∨
      (x.1 = (Xk C K)⁻¹ ∧ derX C K x.1 = - x.1 ^ 2) := by
    rcases hx_form with ⟨x₀, hxEq⟩ | hxEq
    · left; refine ⟨x₀, hxEq, ?_⟩
      rw [hxEq, map_sub, derX_X0, Derivation.map_algebraMap, sub_zero]
    · right; refine ⟨hxEq, ?_⟩
      rw [hxEq, Derivation.leibniz_inv, derX_X0, smul_eq_mul, mul_one]
  have hjac_eq : jac (C := C) u.1 x.1 = - derZ C K u.1 * derX C K x.1 := by
    unfold jac; rw [hderZ_x]; ring
  have hderZ_u_ne0 : derZ C K u.1 ≠ 0 := fun h0 => by rw [h0, neg_zero, zero_mul] at hjac_eq; exact hjac_ne0 hjac_eq
  have hderX_x_ne0 : derX C K x.1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hjac_eq; exact hjac_ne0 hjac_eq
  have hDu_mem : ∀ h : P.1, derZ C K h.1 / derZ C K u.1 ∈ P.1 := fun h => by
    have heq : derZ C K h.1 / derZ C K u.1 = jac (C := C) h.1 x.1 / jac (C := C) u.1 x.1 := by
      have hjh : jac (C := C) h.1 x.1 = - derZ C K h.1 * derX C K x.1 := by unfold jac; rw [hderZ_x]; ring
      rw [hjh, hjac_eq]; field_simp [hderZ_u_ne0, hderX_x_ne0]
    rw [heq]; exact hjac_spec.2 h x
  -- Show `zk ∈ P.1` (using `hnoZ` and `0 < ord_{C_i}(zk - z_i)`)!
  have hzk_P : zk C K ∈ P.1 := by
    rcases hnoZ P with hzP | hzinvP
    · exact hzP
    · by_cases hzm : (⟨(zk C K)⁻¹, hzinvP⟩ : P.1) ∈ maximalIdeal P.1
      · exfalso
        let w : P.1 := ⟨1 - algebraMap C K z_i * (zk C K)⁻¹,
          P.1.sub_mem P.1.one_mem (P.1.mul_mem (P.1.algebraMap_mem z_i) hzinvP)⟩
        have hw_not_m : w ∉ maximalIdeal P.1 := fun hwm => by
          have hcf : (⟨algebraMap C K z_i * (zk C K)⁻¹, P.1.mul_mem (P.1.algebraMap_mem z_i) hzinvP⟩ : P.1) ∈ maximalIdeal P.1 :=
            (maximalIdeal P.1).mul_mem_left (algebraMap C P.1 z_i) hzm
          have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
            have heq : (1 : P.1) = w + ⟨algebraMap C K z_i * (zk C K)⁻¹, P.1.mul_mem (P.1.algebraMap_mem z_i) hzinvP⟩ :=
              Subtype.ext (by change (1 : K) = (1 - algebraMap C K z_i * (zk C K)⁻¹) + algebraMap C K z_i * (zk C K)⁻¹; ring)
            rw [heq]; exact (maximalIdeal P.1).add_mem hwm hcf
          exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
        have hwinv : w.1⁻¹ ∈ P.1 := inv_mem_of_notMem_maximalIdeal_pt hw_not_m
        have hsub_inv : (zk C K - algebraMap C K z_i)⁻¹ ∈ P.1 := by
          have heq : (zk C K - algebraMap C K z_i)⁻¹ = (zk C K)⁻¹ * w.1⁻¹ := by
            change (zk C K - algebraMap C K z_i)⁻¹ = (zk C K)⁻¹ * (1 - algebraMap C K z_i * (zk C K)⁻¹)⁻¹
            have h1 : zk C K - algebraMap C K z_i = zk C K * (1 - algebraMap C K z_i * (zk C K)⁻¹) := by
              rw [mul_sub, mul_one, ← mul_assoc, mul_comm (zk C K), mul_assoc, mul_inv_cancel₀ zk_ne_zero, mul_one]
            rw [h1, mul_inv, mul_comm]
          rw [heq]; exact P.1.mul_mem hzinvP hwinv
        have hnn : 0 ≤ S.ordVal C_i (zk C K - algebraMap C K z_i)⁻¹ :=
          (dvrOrd_nonneg_iff C_i.1 (inv_ne_zero (zk_sub_const_ne_zero z_i))).mpr (hPC hsub_inv)
        rw [ordVal_inv S C_i (zk_sub_const_ne_zero z_i)] at hnn; have := hG.1; omega
      · have h := inv_mem_of_notMem_maximalIdeal_pt (x := (⟨(zk C K)⁻¹, hzinvP⟩ : P.1)) hzm
        rwa [inv_inv] at h
  -- `(derZ u)⁻¹ = D_u(zk - z_i) ∈ P.1`!
  let zsub : P.1 := ⟨zk C K - algebraMap C K z_i, P.1.sub_mem hzk_P (P.1.algebraMap_mem z_i)⟩
  have hderZ_zsub : derZ C K zsub.1 = 1 := by
    change derZ C K (zk C K - algebraMap C K z_i) = 1
    rw [map_sub, derZ_z0, Derivation.map_algebraMap, sub_zero]
  have hinv_mem : (derZ C K u.1)⁻¹ ∈ P.1 := by
    have h := hDu_mem zsub
    rw [hderZ_zsub, one_div] at h; exact h
  -- For EVERY `W` passing through `P`, `S.ordVal W (derZ u)⁻¹ = differentDiv S W`!
  have hord_R : ∀ W : S.toProjModel.PrimeDiv, P.onDiv W → S.ordVal W (derZ C K u.1)⁻¹ = differentDiv S W := by
    intro W hPW
    rw [differentDiv_apply, canonicalDiv_eq_neg_ordVal_jac S hPW hmax, hjac_eq,
      ordVal_mul S W (neg_ne_zero.mpr hderZ_u_ne0) hderX_x_ne0, ordVal_neg,
      ordVal_inv S W hderZ_u_ne0]
    have hB0 : poleDivZ S W = 0 := by
      rw [poleDivZ_apply]
      have hnn : 0 ≤ S.ordVal W (algebraMap (K0Field C) K (K0Field.z0 C)) :=
        (dvrOrd_nonneg_iff W.1 zk_ne_zero).mpr (hPW hzk_P)
      omega
    rcases hderX_x with ⟨x₀, hxEq, hd1⟩ | ⟨hxEq, hdx2⟩
    · have hXP : Xk C K ∈ P.1 := by
        have : Xk C K = x.1 + algebraMap C K x₀ := by rw [hxEq]; ring
        rw [this]; exact P.1.add_mem x.2 (P.1.algebraMap_mem x₀)
      have hA0 : poleDivX S W = 0 := by
        rw [poleDivX_apply]
        have hnn : 0 ≤ S.ordVal W (algebraMap (K0Field C) K (K0Field.X0 C)) :=
          (dvrOrd_nonneg_iff W.1 Xk_ne_zero).mpr (hPW hXP)
        omega
      rw [hd1, ordVal_one, hA0, hB0]; ring
    · have hx_ne0 : x.1 ≠ 0 := by rw [hxEq]; exact inv_ne_zero Xk_ne_zero
      have hA_eq : poleDivX S W = S.ordVal W x.1 := by
        rw [poleDivX_apply, hxEq, ordVal_inv S W Xk_ne_zero]
        have hnn : 0 ≤ S.ordVal W (Xk C K)⁻¹ := (dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hPW (hxEq ▸ x.2))
        rw [ordVal_inv S W Xk_ne_zero] at hnn
        change max 0 (-S.ordVal W (Xk C K)) = -S.ordVal W (Xk C K)
        omega
      rw [hdx2, ordVal_neg, ordVal_pow S W hx_ne0 2, hA_eq, hB0]; ring
  -- Since `zsub ∈ maximalIdeal C_i.1` (`ord_{C_i}(zsub) ≥ 1`), `u ∣ zsub` in `P.1`: `zsub = u * g`!
  have hzsub_div : zsub ∈ Ideal.span ({u} : Set P.1) := by
    rw [← localEq_span_of_onDiv S P C_i hPC]
    exact ((dvrOrd_pos_iff C_i.1 (zk_sub_const_ne_zero z_i)).mp hG.1).2
  obtain ⟨g, hg_eq⟩ := Ideal.mem_span_singleton.mp hzsub_div
  have hg_val : zk C K - algebraMap C K z_i = u.1 * g.1 := congr_arg Subtype.val hg_eq
  have hDu_eq : (derZ C K u.1)⁻¹ = g.1 + u.1 * (derZ C K g.1 / derZ C K u.1) := by
    have h1 := congr_arg (derZ C K) hg_val
    rw [show derZ C K (zk C K - algebraMap C K z_i) = 1 from hderZ_zsub,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    field_simp [hderZ_u_ne0]
    linear_combination h1
  -- Show `S.ordVal C_i g.1 = 0` (hence `S.ordVal C_i (zk - z_i) = 1`)!
  have hg_ord0 : S.ordVal C_i g.1 = 0 := by
    have hR_C : S.ordVal C_i (derZ C K u.1)⁻¹ = 0 := by rw [hord_R C_i hPC, hRC0]
    have hg0 : g.1 ≠ 0 := fun h0 => zk_sub_const_ne_zero z_i (by rw [hg_val, h0, mul_zero])
    have hnn : 0 ≤ S.ordVal C_i g.1 := (dvrOrd_nonneg_iff C_i.1 hg0).mpr (hPC g.2)
    by_contra hne0
    have hpos : 0 < S.ordVal C_i g.1 := by omega
    have hg_m : (⟨g.1, hPC g.2⟩ : C_i.1) ∈ maximalIdeal C_i.1 := ((dvrOrd_pos_iff C_i.1 hg0).mp hpos).2
    have hu_m : (⟨u.1, hPC u.2⟩ : C_i.1) ∈ maximalIdeal C_i.1 :=
      ((dvrOrd_pos_iff C_i.1 hu0).mp (by change 0 < S.ordVal C_i (localEq S P C_i).1; rw [ordVal_localEq_self S P C_i hPC]; omega)).2
    have hinv_m : (⟨(derZ C K u.1)⁻¹, hPC hinv_mem⟩ : C_i.1) ∈ maximalIdeal C_i.1 := by
      have heq : (⟨(derZ C K u.1)⁻¹, hPC hinv_mem⟩ : C_i.1) =
          ⟨g.1, hPC g.2⟩ + ⟨u.1, hPC u.2⟩ * ⟨derZ C K g.1 / derZ C K u.1, hPC (hDu_mem g)⟩ :=
        Subtype.ext hDu_eq
      rw [heq]
      exact (maximalIdeal C_i.1).add_mem hg_m ((maximalIdeal C_i.1).mul_mem_right _ hu_m)
    have hpos_inv : 0 < S.ordVal C_i (derZ C K u.1)⁻¹ :=
      (dvrOrd_pos_iff C_i.1 (inv_ne_zero hderZ_u_ne0)).mpr ⟨hPC hinv_mem, hinv_m⟩
    omega
  have hord_zsub : S.ordVal C_i (zk C K - algebraMap C K z_i) = 1 := by
    have hg0 : g.1 ≠ 0 := fun h0 => zk_sub_const_ne_zero z_i (by rw [hg_val, h0, mul_zero])
    rw [hg_val, ordVal_mul S C_i hu0 hg0, ordVal_localEq_self S P C_i hPC, hg_ord0, add_zero]
  -- Bound `localInterLength P.1 g u = localInterLength P.1 (derZ u)⁻¹ u ≤ R · C_i`!
  have hlen_le : (LocalSurface2D7000.localInterLength P.1 g u : ℤ) ≤
      inter S (differentDiv S) (Finsupp.single C_i 1) := by
    let rP : P.1 := ⟨(derZ C K u.1)⁻¹, hinv_mem⟩
    have hrP_span : Ideal.span ({g, u} : Set P.1) = Ideal.span ({rP, u} : Set P.1) := by
      let q : P.1 := ⟨derZ C K g.1 / derZ C K u.1, hDu_mem g⟩
      have hrP_eq : rP = g + u * q := Subtype.ext hDu_eq
      apply le_antisymm
      · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
        have hg' : g = rP - q * u := by rw [hrP_eq]; ring
        rw [SetLike.mem_coe, hg']
        exact (Ideal.span ({rP, u} : Set P.1)).sub_mem (Ideal.subset_span (Set.mem_insert _ _))
          ((Ideal.span ({rP, u} : Set P.1)).mul_mem_left q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
        rw [SetLike.mem_coe, hrP_eq]
        exact (Ideal.span ({g, u} : Set P.1)).add_mem (Ideal.subset_span (Set.mem_insert _ _))
          ((Ideal.span ({g, u} : Set P.1)).mul_mem_right q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hlen_eq : LocalSurface2D7000.localInterLength P.1 g u =
        LocalSurface2D7000.localInterLength P.1 rP u := by
      unfold LocalSurface2D7000.localInterLength; rw [hrP_span]
    rw [hlen_eq]
    have hrP_ne0 : rP ≠ 0 := fun h => inv_ne_zero hderZ_u_ne0 (congr_arg Subtype.val h)
    have hrP_ord0 : S.ordVal C_i rP.1 = 0 := by rw [hord_R C_i hPC, hRC0]
    let T : Finset S.toProjModel.PrimeDiv := (differentDiv S).support
    have hT : ∀ W : S.toProjModel.PrimeDiv, P.onDiv W → S.ordVal W rP.1 ≠ 0 → W ∈ T := fun W hPW hne =>
      Finsupp.mem_support_iff.mpr (by rwa [← hord_R W hPW])
    rw [localInterLength_eq_sum_ordVal S P C_i hPC hrP_ne0 hrP_ord0 T hT, inter_single_one_right, Finsupp.sum]
    refine Finset.sum_le_sum fun W hW => ?_
    have hW_ne : W ≠ C_i := fun hEq => (Finsupp.mem_support_iff.mp hW) (hEq ▸ hRC0)
    have hRW_nn : 0 ≤ differentDiv S W := differentDiv_nonneg S W
    by_cases hPW : P.onDiv W
    · rw [hord_R W hPW, primeInter_of_ne S hW_ne]
      refine mul_le_mul_of_nonneg_left ?_ hRW_nn
      exact_mod_cast (by
        unfold primeInterDistinct; rw [dite_eq_right hW_ne]
        exact Finset.single_le_sum (f := fun Q => localInter S Q W C_i) (fun _ _ => Nat.zero_le _)
          ((finite_common_closedPt S hW_ne).mem_toFinset.mpr ⟨hPW, hPC⟩) :
          localInter S P W C_i ≤ primeInterDistinct S W C_i)
    · rw [localInter_eq_zero_of_not_onDiv_left S P hPW C_i, Nat.cast_zero, mul_zero]
      exact mul_nonneg hRW_nn (primeInter_nonneg_of_ne S hW_ne)
  exact ⟨hord_zsub, hderZ_u_ne0, hinv_mem, hord_R, g, hg_val, hDu_mem g, hDu_eq, hlen_le⟩

end RatLiftGraphs

/-! ## Section 2: Horizontal/Vertical Different Split, Ramified Shift Count, and Vertical Contact -/

section VerticalContact

variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

/-- Horizontal part `R_h` of `differentDiv S` over `ℙ¹_z`: prime divisors with `B · D > 0`. -/
def horizDifferent (S : SmoothProjSurface C K) : S.Div :=
  (differentDiv S).filter fun D => 0 < inter S (poleDivZ S) (Finsupp.single D 1)

/-- Vertical part `E` of `differentDiv S` over `ℙ¹_z`: prime divisors with `B · V ≤ 0` (equivalently `= 0`). -/
def vertDifferent (S : SmoothProjSurface C K) : S.Div :=
  (differentDiv S).filter fun D => ¬ (0 < inter S (poleDivZ S) (Finsupp.single D 1))

/-- Reduced horizontal part `D = ∑_{D_j ∈ R_h.support} D_j` of `differentDiv S`. -/
def redHorizDifferent (S : SmoothProjSurface C K) : S.Div :=
  ∑ D_j ∈ (horizDifferent S).support, Finsupp.single D_j 1

lemma horizDifferent_apply (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    horizDifferent S D = if 0 < inter S (poleDivZ S) (Finsupp.single D 1) then differentDiv S D else 0 :=
  Finsupp.filter_apply _ _ _

lemma vertDifferent_apply (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    vertDifferent S D = if ¬ (0 < inter S (poleDivZ S) (Finsupp.single D 1)) then differentDiv S D else 0 :=
  Finsupp.filter_apply _ _ _

lemma redHorizDifferent_apply (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    redHorizDifferent S D = if D ∈ (horizDifferent S).support then 1 else 0 := by
  unfold redHorizDifferent
  rw [div_finset_sum_apply]
  by_cases hD : D ∈ (horizDifferent S).support
  · rw [ite_eq_left hD, Finset.sum_eq_single D]
    · simp
    · intro D' _ hne; exact Finsupp.single_eq_of_ne hne.symm
    · intro hnot; exact absurd hD hnot
  · rw [ite_eq_right hD, Finset.sum_eq_zero]
    intro D' hD'
    have hne : D ≠ D' := fun hEq => hD (hEq.symm ▸ hD')
    exact Finsupp.single_eq_of_ne hne

lemma differentDiv_eq_horiz_add_vert (S : SmoothProjSurface C K) :
    differentDiv S = horizDifferent S + vertDifferent S := by
  ext D; rw [Finsupp.add_apply, horizDifferent_apply, vertDifferent_apply]
  split_ifs <;> simp

lemma horizDifferent_nonneg (S : SmoothProjSurface C K) : 0 ≤ horizDifferent S := fun D => by
  rw [Finsupp.zero_apply, horizDifferent_apply]
  by_cases h : 0 < inter S (poleDivZ S) (Finsupp.single D 1)
  · rw [ite_eq_left h]; exact div_nonneg_apply (differentDiv_nonneg S) D
  · rw [ite_eq_right h]

lemma vertDifferent_nonneg (S : SmoothProjSurface C K) : 0 ≤ vertDifferent S := fun D => by
  rw [Finsupp.zero_apply, vertDifferent_apply]
  by_cases h : ¬ (0 < inter S (poleDivZ S) (Finsupp.single D 1))
  · rw [ite_eq_left h]; exact div_nonneg_apply (differentDiv_nonneg S) D
  · rw [ite_eq_right h]

lemma redHorizDifferent_nonneg (S : SmoothProjSurface C K) : 0 ≤ redHorizDifferent S := fun D => by
  rw [Finsupp.zero_apply, redHorizDifferent_apply]; split_ifs <;> omega

lemma redHorizDifferent_le_horizDifferent (S : SmoothProjSurface C K) :
    redHorizDifferent S ≤ horizDifferent S := fun D => by
  rw [redHorizDifferent_apply]
  split_ifs with hD
  · have hne : horizDifferent S D ≠ 0 := Finsupp.mem_support_iff.mp hD
    have hnn : 0 ≤ horizDifferent S D := horizDifferent_nonneg S D
    omega
  · exact horizDifferent_nonneg S D

lemma redHorizDifferent_support (S : SmoothProjSurface C K) :
    (redHorizDifferent S).support = (horizDifferent S).support := by
  ext D; rw [Finsupp.mem_support_iff, redHorizDifferent_apply]; split_ifs with hD <;> simp [hD]

/-- The number of shifts in an injective finite family `z : I → C` that are NOT unramified on all
sheets is at most `H_v = E · A = inter S (vertDifferent S) (poleDivX S)`. -/
theorem ramified_shifts_card_le_Hv {S : SmoothProjSurface C K}
    (_hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    {ι : Type*} (I : Finset ι) (z : ι → C) (hz_inj : Set.InjOn z I) :
    ((I.filter fun i => ¬ IsUnramifiedShift S (z i)).card : ℤ) ≤
      inter S (vertDifferent S) (poleDivX S) := by
  let I_ram := I.filter fun i => ¬ IsUnramifiedShift S (z i)
  have hex_W : ∀ i ∈ I_ram, ∃ W : S.toProjModel.PrimeDiv,
      0 < S.ordVal W (zk C K - algebraMap C K (z i)) ∧
      0 < inter S (poleDivX S) (Finsupp.single W 1) ∧
      differentDiv S W ≠ 0 := fun i hi => by
    have hnr := (Finset.mem_filter.mp hi).2
    unfold IsUnramifiedShift at hnr; push Not at hnr; exact hnr
  let W_of : {i // i ∈ I_ram} → S.toProjModel.PrimeDiv := fun i => (hex_W i.1 i.2).choose
  have hW_spec : ∀ i : {i // i ∈ I_ram},
      0 < S.ordVal (W_of i) (zk C K - algebraMap C K (z i.1)) ∧
      0 < inter S (poleDivX S) (Finsupp.single (W_of i) 1) ∧
      differentDiv S (W_of i) ≠ 0 := fun i => (hex_W i.1 i.2).choose_spec
  have hW_inj : Function.Injective W_of := fun i j hEq => by
    apply Subtype.ext
    by_contra hne
    have hz_ne : z i.1 ≠ z j.1 := fun h => hne (hz_inj (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp j.2).1 h)
    have hdisj := disjoint_of_distinct_fiber (zk_notMem_range (C := C) (K := K)) hnoZ hz_ne
      (hW_spec i).1 (hW_spec j).1
    exact hdisj.1 hEq
  have hW_vert : ∀ i : {i // i ∈ I_ram}, W_of i ∈ (vertDifferent S).support := fun i => by
    rw [Finsupp.mem_support_iff, vertDifferent_apply]
    have hB0 : inter S (poleDivZ S) (Finsupp.single (W_of i) 1) = 0 := by
      rw [← poleDiv_z0_eq S]
      exact inter_poleDiv_single_vertical_eq_zero S (zk_notMem_range (C := C) (K := K)) hnoZ
        (Or.inr ⟨z i.1, (hW_spec i).1⟩)
    rw [ite_eq_left (by omega)]; exact (hW_spec i).2.2
  -- Expand `inter S (vertDifferent S) (poleDivX S)` as a sum of nonnegative terms over `(vertDifferent S).support`:
  have hexp : inter S (vertDifferent S) (poleDivX S) =
      ∑ W ∈ (vertDifferent S).support, vertDifferent S W * inter S (poleDivX S) (Finsupp.single W 1) := by
    rw [inter_comm]
    conv_lhs => arg 2; rw [← Finsupp.sum_single (vertDifferent S)]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [show Finsupp.single W (vertDifferent S W) = vertDifferent S W • Finsupp.single W 1 from by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
  rw [hexp]
  have hsub : I_ram.attach.image W_of ⊆ (vertDifferent S).support := by
    intro W hW; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW; exact hW_vert i
  have hterm_nn : ∀ W ∈ (vertDifferent S).support,
      0 ≤ vertDifferent S W * inter S (poleDivX S) (Finsupp.single W 1) := fun W _ => by
    refine mul_nonneg (div_nonneg_apply (vertDifferent_nonneg S) W) ?_
    rw [← poleDiv_X0_eq S]
    exact inter_poleDiv_single_nonneg S (Xk_notMem_range (C := C) (K := K)) W
  calc (I_ram.card : ℤ) = (I_ram.attach.card : ℤ) := by rw [Finset.card_attach]
    _ = ((I_ram.attach.image W_of).card : ℤ) := by rw [Finset.card_image_of_injective _ hW_inj]
    _ = ∑ _W ∈ I_ram.attach.image W_of, (1 : ℤ) := by simp
    _ ≤ ∑ W ∈ I_ram.attach.image W_of, vertDifferent S W * inter S (poleDivX S) (Finsupp.single W 1) := by
          refine Finset.sum_le_sum fun W hW => ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
          have h1 : 1 ≤ vertDifferent S (W_of i) := by
            have hne := Finsupp.mem_support_iff.mp (hW_vert i)
            have hnn := div_nonneg_apply (vertDifferent_nonneg S) (W_of i); omega
          have h2 : 1 ≤ inter S (poleDivX S) (Finsupp.single (W_of i) 1) := by have := (hW_spec i).2.1; omega
          exact one_le_mul_of_one_le_of_one_le h1 h2
    _ ≤ ∑ W ∈ (vertDifferent S).support, vertDifferent S W * inter S (poleDivX S) (Finsupp.single W 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun W hW _ => hterm_nn W hW

omit [Algebra.IsSeparable (K0Field C) K] in
/-- **Strict Negative Definiteness of Effective `{A, B}^⊥`-Divisors**:
Any nonzero effective divisor `Z ≥ 0` orthogonal to `A` and `B` has `Z · Z < 0`! -/
theorem inter_self_neg_of_perp_AB_of_effective_ne_zero {S : SmoothProjSurface C K}
    {A B Z : S.Div} (hAA : inter S A A = 0) (hBB : inter S B B = 0) (hAB : 0 < inter S A B)
    (hZ_eff : 0 ≤ Z) (hZ_ne : Z ≠ 0) (hZA : inter S Z A = 0) (hZB : inter S Z B = 0) :
    inter S Z Z < 0 := by
  have hle : inter S Z Z ≤ 0 := inter_self_nonpos_of_perp_AB S A B Z hAA hBB hAB hZA hZB
  by_contra hnot
  have hZ2 : inter S Z Z = 0 := by omega
  obtain ⟨π, _⟩ := exists_p2Projection S ∅
  let H₀ : S.Div := π.hyperplaneDiv 0
  have hZH_ne : inter S Z H₀ ≠ 0 := fun h0 =>
    hZ_ne (effective_eq_zero_of_inter_hyperplane_zero π (fun D => hZ_eff D) h0)
  let d : ℤ := inter S A B
  have hBA : inter S B A = d := inter_comm S B A
  let W : S.Div := d • H₀ - (inter S H₀ B) • A - (inter S H₀ A) • B
  have hWA : inter S W A = 0 := by
    dsimp only [W, d]; simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hAA, hBA]; ring
  have hWB : inter S W B = 0 := by
    dsimp only [W, d]; simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hBB]
    change d * inter S H₀ B - inter S H₀ B * d - inter S H₀ A * 0 = 0; ring
  have hZW : inter S Z W = d * inter S Z H₀ := by
    dsimp only [W]; simp only [map_sub, map_zsmul, smul_eq_mul, hZA, hZB]; ring
  have hZW_ne : inter S Z W ≠ 0 := by rw [hZW]; exact mul_ne_zero (ne_of_gt hAB) hZH_ne
  let t : ℤ := (inter S Z W) * (|inter S W W| + 1)
  let U : S.Div := t • Z + W
  have hUA : inter S U A = 0 := by
    dsimp only [U]; simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, hZA, hWA]; ring
  have hUB : inter S U B = 0 := by
    dsimp only [U]; simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, hZB, hWB]; ring
  have hU2_le : inter S U U ≤ 0 := inter_self_nonpos_of_perp_AB S A B U hAA hBB hAB hUA hUB
  have hU2_eq : inter S U U = 2 * (inter S Z W) ^ 2 * (|inter S W W| + 1) + inter S W W := by
    dsimp only [U, t]
    simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      hZ2, inter_comm S W Z]; ring
  have hZW2_pos : 1 ≤ (inter S Z W) ^ 2 := by
    have : 0 < (inter S Z W) ^ 2 := sq_pos_of_ne_zero hZW_ne; omega
  have hU2_pos : 0 < inter S U U := by
    rw [hU2_eq]
    have h1 : -|inter S W W| ≤ inter S W W := neg_abs_le _
    nlinarith [abs_nonneg (inter S W W)]
  linarith

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Helper: expand `inter S E₁ E₂` for effective divisors with disjoint supports is nonnegative. -/
lemma inter_nonneg_of_effective_disjoint {S : SmoothProjSurface C K} {E₁ E₂ : S.Div}
    (h1 : 0 ≤ E₁) (h2 : 0 ≤ E₂) (hdisj : Disjoint E₁.support E₂.support) :
    0 ≤ inter S E₁ E₂ := by
  have hexp : inter S E₁ E₂ = ∑ D₁ ∈ E₁.support, ∑ D₂ ∈ E₂.support, E₁ D₁ * E₂ D₂ * primeInter S D₁ D₂ := by
    have hstep1 : inter S E₁ E₂ = ∑ D₁ ∈ E₁.support, inter S (Finsupp.single D₁ (E₁ D₁)) E₂ := by
      rw [inter_comm]
      conv_lhs => arg 2; rw [← Finsupp.sum_single E₁]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun D₁ _ => inter_comm S E₂ _
    rw [hstep1]
    refine Finset.sum_congr rfl fun D₁ _ => ?_
    conv_lhs => arg 2; rw [← Finsupp.sum_single E₂]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun D₂ _ => ?_
    rw [inter_single_single S D₁ D₂]
  rw [hexp]
  refine Finset.sum_nonneg fun D₁ hD₁ => Finset.sum_nonneg fun D₂ hD₂ => ?_
  have hne : D₁ ≠ D₂ := fun hEq => Finset.disjoint_left.mp hdisj hD₁ (hEq ▸ hD₂)
  exact mul_nonneg (mul_nonneg (div_nonneg_apply h1 D₁) (div_nonneg_apply h2 D₂)) (primeInter_nonneg_of_ne S hne)

/-- Helper: local vertical contact bound at a single `(x_0, z_i)` block `S₀ ⊆ F.support`! -/
private lemma vert_block_inter_le_D_inter {S : SmoothProjSurface C K}
    (_hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hnef : ∀ D : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single D 1))
    {z_i : C} {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) (_hunr : IsUnramifiedShift S z_i)
    {F : S.Div} (hF_eff : 0 ≤ F)
    (hF_lin : ∀ D : S.toProjModel.PrimeDiv, inter S F (Finsupp.single D 1) = inter S (poleDivX S) (Finsupp.single D 1))
    (hF_vert : ∀ V ∈ F.support, inter S (poleDivX S) (Finsupp.single V 1) = 0)
    (S₀ : Finset S.toProjModel.PrimeDiv)
    (hS₀_sub : S₀ ⊆ F.support)
    (hS₀_z : ∀ V ∈ S₀, 0 < S.ordVal V (zk C K - algebraMap C K z_i))
    (hS₀_E_disj : ∀ V ∈ (vertDifferent S).support, V ∉ S₀ → ∀ W ∈ S₀,
      inter S (Finsupp.single V 1) (Finsupp.single W 1) = 0) :
    let E₀ : S.Div := (vertDifferent S).filter (· ∈ S₀)
    inter S E₀ (Finsupp.single C_i 1) ≤ inter S (redHorizDifferent S) E₀ := by
  dsimp only
  let E₀ : S.Div := (vertDifferent S).filter (· ∈ S₀)
  have hE₀_eff : 0 ≤ E₀ := fun V => by
    rw [Finsupp.zero_apply, Finsupp.filter_apply]; split_ifs
    · exact vertDifferent_nonneg S V
    · exact le_rfl
  have hE₀_sub : E₀.support ⊆ S₀ := fun V hV => by
    have hne := Finsupp.mem_support_iff.mp hV
    rw [Finsupp.filter_apply] at hne; by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
  have hS₀_B0 : ∀ V ∈ S₀, inter S (poleDivZ S) (Finsupp.single V 1) = 0 := fun V hV => by
    rw [← poleDiv_z0_eq S]
    exact inter_poleDiv_single_vertical_eq_zero S (zk_notMem_range (C := C) (K := K)) hnoZ
      (Or.inr ⟨z_i, hS₀_z V hV⟩)
  have hS₀_A0 : ∀ V ∈ S₀, inter S (poleDivX S) (Finsupp.single V 1) = 0 := fun V hV =>
    hF_vert V (hS₀_sub hV)
  have hC_not_F : C_i ∉ F.support := fun hmem => by
    have := hF_vert C_i hmem; rw [hG.2] at this; omega
  have hC_not_S₀ : C_i ∉ S₀ := fun hmem => hC_not_F (hS₀_sub hmem)
  have hD_disj_S₀ : Disjoint (redHorizDifferent S).support S₀ := by
    rw [Finset.disjoint_left]
    intro D hD hS
    rw [redHorizDifferent_support, Finsupp.mem_support_iff, horizDifferent_apply] at hD
    have hB0 := hS₀_B0 D hS
    rw [ite_eq_right (by omega)] at hD; exact hD rfl
  have hD_E₀_nn : 0 ≤ inter S (redHorizDifferent S) E₀ :=
    inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S) hE₀_eff
      (Finset.disjoint_of_subset_right hE₀_sub hD_disj_S₀)
  -- `1 = F · C_i = ∑_{V ∈ F.support} F V * (V · C_i)`!
  have hFC_eq : inter S F (Finsupp.single C_i 1) = 1 := by rw [hF_lin C_i, hG.2]
  have hsum_F : ∑ V ∈ F.support, F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) = 1 := by
    calc ∑ V ∈ F.support, F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1)
        = ∑ V ∈ F.support, F V * primeInter S V C_i := by
            refine Finset.sum_congr rfl fun V _ => ?_
            rw [inter_single_single S V C_i, one_mul, one_mul]
      _ = inter S F (Finsupp.single C_i 1) := by rw [inter_single_one_right, Finsupp.sum]
      _ = 1 := hFC_eq
  have hF_term_nn : ∀ V ∈ F.support, 0 ≤ F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) := fun V hV => by
    have hne : V ≠ C_i := fun hEq => hC_not_F (hEq ▸ hV)
    rw [inter_single_single S V C_i, one_mul, one_mul]
    exact mul_nonneg (div_nonneg_apply hF_eff V) (primeInter_nonneg_of_ne S hne)
  have hsum_S₀_le : ∑ V ∈ S₀, F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS₀_sub fun V hV _ => hF_term_nn V hV) (le_of_eq hsum_F)
  -- Check if any `V₀ ∈ S₀` meets `C_i`:
  by_cases hexV : ∃ V₀ ∈ S₀, 0 < inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1)
  · obtain ⟨V₀, hV₀_S₀, hV₀_pos⟩ := hexV
    have hFV₀_ge1 : 1 ≤ F V₀ := by
      have hne := Finsupp.mem_support_iff.mp (hS₀_sub hV₀_S₀)
      have hnn := div_nonneg_apply hF_eff V₀; omega
    have hterm_V₀_ge1 : 1 ≤ F V₀ * inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) :=
      one_le_mul_of_one_le_of_one_le hFV₀_ge1 hV₀_pos
    have hterm_V₀_le1 : F V₀ * inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) ≤ 1 :=
      le_trans (Finset.single_le_sum (fun V hV => hF_term_nn V (hS₀_sub hV)) hV₀_S₀) hsum_S₀_le
    have hFV₀_eq1 : F V₀ = 1 := by nlinarith
    have hV₀C_eq1 : inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) = 1 := by nlinarith
    have hother_zero : ∀ V ∈ S₀, V ≠ V₀ → inter S (Finsupp.single V 1) (Finsupp.single C_i 1) = 0 := by
      intro V hV hneV
      have hFV_pos : 1 ≤ F V := by
        have hne := Finsupp.mem_support_iff.mp (hS₀_sub hV)
        have hnn := div_nonneg_apply hF_eff V; omega
      have hV_nn : 0 ≤ inter S (Finsupp.single V 1) (Finsupp.single C_i 1) := by
        rw [inter_single_single S V C_i, one_mul, one_mul]
        exact primeInter_nonneg_of_ne S (fun hEq => hC_not_S₀ (hEq ▸ hV))
      have hpair_le : F V₀ * inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) +
          F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) ≤ 1 := by
        have hsub2 : ({V₀, V} : Finset S.toProjModel.PrimeDiv) ⊆ S₀ := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hV₀_S₀
          · exact (Finset.mem_singleton.mp hx') ▸ hV
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun x hx _ => hF_term_nn x (hS₀_sub hx))
        rw [Finset.sum_pair hneV.symm] at hsum2
        exact le_trans hsum2 hsum_S₀_le
      nlinarith
    have hE₀C_eq : inter S E₀ (Finsupp.single C_i 1) = vertDifferent S V₀ := by
      have hexp : inter S E₀ (Finsupp.single C_i 1) =
          ∑ V ∈ S₀, E₀ V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) := by
        rw [inter_single_one_right, Finsupp.sum, ← Finset.sum_subset hE₀_sub (fun V _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
        refine Finset.sum_congr rfl fun V _ => by rw [inter_single_single S V C_i, one_mul, one_mul]
      rw [hexp, Finset.sum_eq_single V₀]
      · rw [hV₀C_eq1, mul_one, Finsupp.filter_apply, ite_eq_left hV₀_S₀]
      · intro V hV hneV; rw [hother_zero V hV hneV, mul_zero]
      · intro hnot; exact absurd hV₀_S₀ hnot
    rw [hE₀C_eq]
    by_cases hEV₀_zero : vertDifferent S V₀ = 0
    · rw [hEV₀_zero]; exact hD_E₀_nn
    · have hEV₀_pos : 1 ≤ vertDifferent S V₀ := by have := div_nonneg_apply (vertDifferent_nonneg S) V₀; omega
      -- Maximize the rational ratio `r V = (vertDifferent S V : ℚ) / (F V : ℚ)` over `V ∈ S₀`!
      let r : S.toProjModel.PrimeDiv → ℚ := fun V => (vertDifferent S V : ℚ) / (F V : ℚ)
      obtain ⟨V_max, hVm_S₀, hVm_max⟩ := Finset.exists_max_image S₀ r ⟨V₀, hV₀_S₀⟩
      let p : ℤ := vertDifferent S V_max
      let q : ℤ := F V_max
      have hq_pos : 1 ≤ q := by
        have hne := Finsupp.mem_support_iff.mp (hS₀_sub hVm_S₀)
        have hnn := div_nonneg_apply hF_eff V_max; omega
      have hle_all : ∀ V ∈ S₀, q * vertDifferent S V ≤ p * F V := fun V hV => by
        have hFV_pos : (0 : ℚ) < (F V : ℚ) := by
          have hne := Finsupp.mem_support_iff.mp (hS₀_sub hV)
          have hnn := div_nonneg_apply hF_eff V
          exact_mod_cast (show (0 : ℤ) < F V by omega)
        have hq_pos_q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show (0 : ℤ) < q by omega)
        have hratio := hVm_max V hV
        dsimp only [r] at hratio
        rw [div_le_div_iff₀ hFV_pos hq_pos_q] at hratio
        have hqZ : (q : ℚ) * (vertDifferent S V : ℚ) ≤ (p : ℚ) * (F V : ℚ) := by
          dsimp only [p, q]; linarith
        exact_mod_cast hqZ
      have hp_pos : 1 ≤ p := by
        have h0 := hle_all V₀ hV₀_S₀; rw [hFV₀_eq1, mul_one] at h0; nlinarith
      let T : Finset S.toProjModel.PrimeDiv := S₀.filter fun V => q * vertDifferent S V = p * F V
      have hVm_T : V_max ∈ T := Finset.mem_filter.mpr ⟨hVm_S₀, by dsimp only [p, q]; ring⟩
      -- Subclaim: `∃ W ∈ T, 1 ≤ D · W`!
      have hex_W : ∃ W ∈ T, 1 ≤ inter S (redHorizDifferent S) (Finsupp.single W 1) := by
        by_contra hnone; push Not at hnone
        have hDW0 : ∀ W ∈ T, inter S (redHorizDifferent S) (Finsupp.single W 1) = 0 := fun W hW => by
          have hle := hnone W hW
          have hnn : 0 ≤ inter S (redHorizDifferent S) (Finsupp.single W 1) :=
            inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S)
              (Finsupp.single_nonneg.mpr (by omega))
              (Finset.disjoint_of_subset_right Finsupp.support_single_subset
                (Finset.disjoint_singleton_right.mpr
                  (Finset.disjoint_right.mp hD_disj_S₀ (Finset.mem_filter.mp hW).1)))
          omega
        have hRhW0 : ∀ W ∈ T, inter S (horizDifferent S) (Finsupp.single W 1) = 0 := fun W hW => by
          have hD0 := hDW0 W hW
          rw [inter_single_one_right, Finsupp.sum] at hD0 ⊢
          have hterm_nn : ∀ D' ∈ (horizDifferent S).support, 0 ≤ primeInter S D' W := fun D' hD' =>
            primeInter_nonneg_of_ne S (fun hEq => by
              subst hEq
              exact Finset.disjoint_left.mp hD_disj_S₀ (redHorizDifferent_support S ▸ hD')
                (Finset.mem_filter.mp hW).1)
          rw [redHorizDifferent_support] at hD0
          refine Finset.sum_eq_zero fun D' hD' => ?_
          have h1 : redHorizDifferent S D' * primeInter S D' W = 0 := by
            have hle_sum : redHorizDifferent S D' * primeInter S D' W ≤
                ∑ x ∈ (horizDifferent S).support, redHorizDifferent S x * primeInter S x W :=
              Finset.single_le_sum (fun x hx => mul_nonneg (div_nonneg_apply (redHorizDifferent_nonneg S) x) (hterm_nn x hx)) hD'
            have hge0 := mul_nonneg (div_nonneg_apply (redHorizDifferent_nonneg S) D') (hterm_nn D' hD')
            omega
          rw [redHorizDifferent_apply, ite_eq_left hD', one_mul] at h1
          rw [h1, mul_zero]
        let Z : S.Div := ∑ W ∈ T, F W • Finsupp.single W 1
        let K₀ : S.Div := ∑ V ∈ S₀, F V • Finsupp.single V 1
        let K' : S.Div := ∑ V ∈ S₀.filter (fun V => V ∉ T), F V • Finsupp.single V 1
        let H₀ : S.Div := F - K₀
        have hZ_apply : ∀ V, Z V = if V ∈ T then F V else 0 := fun V => by
          dsimp only [Z]; rw [div_finset_sum_apply]
          by_cases hV : V ∈ T
          · rw [ite_eq_left hV, Finset.sum_eq_single V]
            · simp
            · intro W _ hne; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
            · intro hnot; exact absurd hV hnot
          · rw [ite_eq_right hV, Finset.sum_eq_zero]
            intro W hW
            have hne : V ≠ W := fun h => hV (h.symm ▸ hW)
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        have hK₀_apply : ∀ V, K₀ V = if V ∈ S₀ then F V else 0 := fun V => by
          dsimp only [K₀]; rw [div_finset_sum_apply]
          by_cases hV : V ∈ S₀
          · rw [ite_eq_left hV, Finset.sum_eq_single V]
            · simp
            · intro W _ hne; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
            · intro hnot; exact absurd hV hnot
          · rw [ite_eq_right hV, Finset.sum_eq_zero]
            intro W hW
            have hne : V ≠ W := fun h => hV (h.symm ▸ hW)
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        have hK'_apply : ∀ V, K' V = if V ∈ S₀ ∧ V ∉ T then F V else 0 := fun V => by
          dsimp only [K']; rw [div_finset_sum_apply]
          by_cases hV : V ∈ S₀ ∧ V ∉ T
          · rw [ite_eq_left hV, Finset.sum_eq_single V]
            · simp
            · intro W _ hne; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
            · intro hnot; exact absurd (Finset.mem_filter.mpr hV) hnot
          · rw [ite_eq_right hV, Finset.sum_eq_zero]
            intro W hW
            have hne : V ≠ W := fun h => hV (Finset.mem_filter.mp (h.symm ▸ hW))
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        have hK₀_eq : K₀ = Z + K' := by
          ext V; rw [Finsupp.add_apply, hK₀_apply, hZ_apply, hK'_apply]
          by_cases hVS : V ∈ S₀ <;> by_cases hVT : V ∈ T
          · simp [hVS, hVT]
          · simp [hVS, hVT]
          · exfalso; exact hVS (Finset.mem_filter.mp hVT).1
          · simp [hVS, hVT]
        have hZ_eff : 0 ≤ Z := fun V => by rw [Finsupp.zero_apply, hZ_apply]; split_ifs; exact div_nonneg_apply hF_eff V; exact le_rfl
        have hZ_ne : Z ≠ 0 := fun h0 => by
          have h1 : Z V_max = 0 := by rw [h0]; rfl
          rw [hZ_apply, ite_eq_left hVm_T] at h1; omega
        have hZA : inter S Z (poleDivX S) = 0 := by
          rw [inter_comm]; dsimp only [Z]; rw [map_sum]
          refine Finset.sum_eq_zero fun W hW => ?_
          rw [map_zsmul, hS₀_A0 W (Finset.mem_filter.mp hW).1, smul_zero]
        have hZB : inter S Z (poleDivZ S) = 0 := by
          rw [inter_comm]; dsimp only [Z]; rw [map_sum]
          refine Finset.sum_eq_zero fun W hW => ?_
          rw [map_zsmul, hS₀_B0 W (Finset.mem_filter.mp hW).1, smul_zero]
        have hZ2_neg : inter S Z Z < 0 :=
          inter_self_neg_of_perp_AB_of_effective_ne_zero hAA hBB hAB hZ_eff hZ_ne hZA hZB
        -- Define `Δ := p • K₀ - q • E₀`: effective, supported on `S₀ \ T`, disjoint from `Z`!
        let Δ : S.Div := p • K₀ - q • E₀
        have hΔ_apply : ∀ V, Δ V = if V ∈ S₀ then p * F V - q * vertDifferent S V else 0 := fun V => by
          dsimp only [Δ, E₀]
          rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, hK₀_apply, Finsupp.filter_apply]
          split_ifs <;> simp
        have hΔ_eff : 0 ≤ Δ := fun V => by
          rw [Finsupp.zero_apply, hΔ_apply]; split_ifs with hV
          · have := hle_all V hV; omega
          · exact le_rfl
        have hΔ_disj_Z : Disjoint Δ.support Z.support := by
          rw [Finset.disjoint_left]; intro V hVΔ hVZ
          have hVT : V ∈ T := by
            have hne := Finsupp.mem_support_iff.mp hVZ
            rw [hZ_apply] at hne; by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
          have hne := Finsupp.mem_support_iff.mp hVΔ
          rw [hΔ_apply, ite_eq_left (Finset.mem_filter.mp hVT).1] at hne
          have heq := (Finset.mem_filter.mp hVT).2; omega
        have hΔZ_nn : 0 ≤ inter S Δ Z := inter_nonneg_of_effective_disjoint hΔ_eff hZ_eff hΔ_disj_Z
        have hH₀_eff : 0 ≤ H₀ := fun V => by
          dsimp only [H₀]; rw [Finsupp.zero_apply, Finsupp.sub_apply, hK₀_apply]
          split_ifs; exact le_of_eq (sub_self _).symm; rw [sub_zero]; exact div_nonneg_apply hF_eff V
        have hH₀_disj_Z : Disjoint H₀.support Z.support := by
          rw [Finset.disjoint_left]; intro V hVH hVZ
          have hVT : V ∈ T := by
            have hne := Finsupp.mem_support_iff.mp hVZ
            rw [hZ_apply] at hne; by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
          have hne := Finsupp.mem_support_iff.mp hVH
          dsimp only [H₀] at hne
          rw [Finsupp.sub_apply, hK₀_apply, ite_eq_left (Finset.mem_filter.mp hVT).1, sub_self] at hne
          exact hne rfl
        have hK₀Z_le : inter S K₀ Z ≤ 0 := by
          have hFZ : inter S F Z = 0 := by
            dsimp only [Z]; rw [map_sum]
            refine Finset.sum_eq_zero fun W hW => ?_
            rw [map_zsmul, hF_lin W, hS₀_A0 W (Finset.mem_filter.mp hW).1, smul_zero]
          have hH₀Z_nn : 0 ≤ inter S H₀ Z := inter_nonneg_of_effective_disjoint hH₀_eff hZ_eff hH₀_disj_Z
          have hsplit : F = H₀ + K₀ := by dsimp only [H₀]; abel
          rw [hsplit, map_add, LinearMap.add_apply] at hFZ
          linarith
        -- `E₀ · W = E · W = R · W - R_h · W = R · W ≥ 0` for every `W ∈ T`!
        have hE₀W_nn : ∀ W ∈ T, 0 ≤ inter S E₀ (Finsupp.single W 1) := fun W hW => by
          have hEW_eq : inter S (vertDifferent S) (Finsupp.single W 1) = inter S E₀ (Finsupp.single W 1) := by
            have hdiff_eq : vertDifferent S = E₀ + (vertDifferent S).filter (fun V => V ∉ S₀) := by
              ext V; dsimp only [E₀]; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
              split_ifs <;> simp
            rw [hdiff_eq, map_add, LinearMap.add_apply]
            have hrest0 : inter S ((vertDifferent S).filter (fun V => V ∉ S₀)) (Finsupp.single W 1) = 0 := by
              rw [inter_single_one_right, Finsupp.sum]
              refine Finset.sum_eq_zero fun V hV => ?_
              have hV_ne0 := Finsupp.mem_support_iff.mp hV
              rw [Finsupp.filter_apply] at hV_ne0
              have hV_notS : V ∉ S₀ := by by_contra h; rw [ite_eq_right (not_not.mpr h)] at hV_ne0; exact hV_ne0 rfl
              have hV_supp : V ∈ (vertDifferent S).support := by
                rw [Finsupp.mem_support_iff]; rwa [ite_eq_left hV_notS] at hV_ne0
              have h0 := hS₀_E_disj V hV_supp hV_notS W (Finset.mem_filter.mp hW).1
              rw [inter_single_single S V W, one_mul, one_mul] at h0
              rw [h0, mul_zero]
            rw [hrest0, add_zero]
          rw [← hEW_eq]
          have hR_split := differentDiv_eq_horiz_add_vert S
          have hRW_nn : 0 ≤ inter S (differentDiv S) (Finsupp.single W 1) := hnef W
          rw [hR_split, map_add, LinearMap.add_apply, hRhW0 W hW, zero_add] at hRW_nn
          exact hRW_nn
        have hE₀Z_nn : 0 ≤ inter S E₀ Z := by
          dsimp only [Z]; rw [map_sum]
          refine Finset.sum_nonneg fun W hW => ?_
          rw [map_zsmul, smul_eq_mul]; exact mul_nonneg (div_nonneg_apply hF_eff W) (hE₀W_nn W hW)
        have hΔZ_eq : inter S Δ Z = p * inter S K₀ Z - q * inter S E₀ Z := by
          dsimp only [Δ]; simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
        have hK₀Z_zero : inter S K₀ Z = 0 := by nlinarith
        have hΔZ_zero : inter S Δ Z = 0 := by nlinarith
        -- Since `Δ V ≥ 1` for every `V ∈ S₀ \ T`, `Δ · Z = 0` forces `V · Z = 0` for all `V ∈ S₀ \ T`, hence `K' · Z = 0`!
        have hK'Z_zero : inter S K' Z = 0 := by
          have hVZ_zero : ∀ V ∈ S₀.filter (fun V => V ∉ T), inter S (Finsupp.single V 1) Z = 0 := fun V hV => by
            obtain ⟨hVS, hVT⟩ := Finset.mem_filter.mp hV
            have hΔV_pos : 1 ≤ Δ V := by
              rw [hΔ_apply, ite_eq_left hVS]
              have hle := hle_all V hVS
              have hne : q * vertDifferent S V ≠ p * F V := fun heq => hVT (Finset.mem_filter.mpr ⟨hVS, heq⟩)
              omega
            have hVZ_nn : 0 ≤ inter S (Finsupp.single V 1) Z :=
              inter_nonneg_of_effective_disjoint (Finsupp.single_nonneg.mpr (by omega)) hZ_eff
                (Finset.disjoint_of_subset_left Finsupp.support_single_subset
                  (Finset.disjoint_singleton_left.mpr fun hVZ => by
                    have hne := Finsupp.mem_support_iff.mp hVZ
                    rw [hZ_apply, ite_eq_right hVT] at hne; exact hne rfl))
            have hexpΔ : inter S Δ Z = ∑ U ∈ Δ.support, Δ U * inter S (Finsupp.single U 1) Z := by
              rw [inter_comm]
              conv_lhs => arg 2; rw [← Finsupp.sum_single Δ]
              rw [Finsupp.sum, map_sum]
              refine Finset.sum_congr rfl fun U _ => ?_
              rw [show Finsupp.single U (Δ U) = Δ U • Finsupp.single U 1 from by
                rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul, inter_comm]
            have hV_mem : V ∈ Δ.support := Finsupp.mem_support_iff.mpr (by omega)
            have hterm_le : Δ V * inter S (Finsupp.single V 1) Z ≤ inter S Δ Z := by
              rw [hexpΔ]
              refine Finset.single_le_sum (fun U hU => mul_nonneg (div_nonneg_apply hΔ_eff U) ?_) hV_mem
              exact inter_nonneg_of_effective_disjoint (Finsupp.single_nonneg.mpr (by omega)) hZ_eff
                (Finset.disjoint_of_subset_left Finsupp.support_single_subset
                  (Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hΔ_disj_Z hU)))
            nlinarith
          rw [inter_comm]; dsimp only [K']; rw [map_sum]
          refine Finset.sum_eq_zero fun V hV => ?_
          rw [map_zsmul, inter_comm, hVZ_zero V hV, smul_zero]
        have hZ2_zero : inter S Z Z = 0 := by
          have h1 : inter S K₀ Z = inter S Z Z + inter S K' Z := by
            rw [hK₀_eq, map_add, LinearMap.add_apply]
          linarith
        linarith
      obtain ⟨W, hWT, hDW_pos⟩ := hex_W
      have hWS₀ : W ∈ S₀ := (Finset.mem_filter.mp hWT).1
      have hW_eq : q * vertDifferent S W = p * F W := (Finset.mem_filter.mp hWT).2
      have hFW_pos : 1 ≤ F W := by
        have hne := Finsupp.mem_support_iff.mp (hS₀_sub hWS₀)
        have hnn := div_nonneg_apply hF_eff W; omega
      have hEV₀_le_EW : vertDifferent S V₀ ≤ vertDifferent S W := by
        have h0 := hle_all V₀ hV₀_S₀
        rw [hFV₀_eq1, mul_one] at h0
        nlinarith
      -- Finally `vertDifferent S V₀ ≤ vertDifferent S W ≤ E₀ W * (D · W) ≤ D · E₀`!
      have hexpD : inter S (redHorizDifferent S) E₀ =
          ∑ V ∈ S₀, E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1) := by
        calc inter S (redHorizDifferent S) E₀
            = ∑ V ∈ E₀.support, inter S (redHorizDifferent S) (Finsupp.single V (E₀ V)) := by
                conv_lhs => arg 2; rw [← Finsupp.sum_single E₀]
                rw [Finsupp.sum, map_sum]
          _ = ∑ V ∈ E₀.support, E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1) := by
                refine Finset.sum_congr rfl fun V _ => ?_
                rw [show Finsupp.single V (E₀ V) = E₀ V • Finsupp.single V 1 from by
                  rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
          _ = ∑ V ∈ S₀, E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1) :=
                Finset.sum_subset hE₀_sub fun V _ hnot => by
                  rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
      rw [hexpD]
      have hterm_le := Finset.single_le_sum (f := fun V => E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1))
        (fun V hV => mul_nonneg (div_nonneg_apply hE₀_eff V) (inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S)
          (Finsupp.single_nonneg.mpr (by omega))
          (Finset.disjoint_of_subset_right Finsupp.support_single_subset
            (Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hD_disj_S₀ hV))))) hWS₀
      have hE₀W_eq : E₀ W = vertDifferent S W := by rw [Finsupp.filter_apply, ite_eq_left hWS₀]
      rw [hE₀W_eq] at hterm_le
      have hEW_nn : 0 ≤ vertDifferent S W := div_nonneg_apply (vertDifferent_nonneg S) W
      nlinarith
  · push Not at hexV
    have hE₀C0 : inter S E₀ (Finsupp.single C_i 1) = 0 := by
      rw [inter_single_one_right, Finsupp.sum]
      refine Finset.sum_eq_zero fun V hV => ?_
      have hVS := hE₀_sub hV
      have hle := hexV V hVS
      have hne : V ≠ C_i := fun hEq => hC_not_S₀ (hEq ▸ hVS)
      have hnn := primeInter_nonneg_of_ne S hne
      rw [inter_single_single S V C_i, one_mul, one_mul] at hle
      have h0 : primeInter S V C_i = 0 := by omega
      rw [h0, mul_zero]
    rw [hE₀C0]; exact hD_E₀_nn

/-- **Vertical Contact Bound (`∑_i E · C_i ≤ D · E`)**:
For any finite family of distinct unramified shifts `z : I → C` with rational lift graphs
`C_i : I → S.PrimeDiv` on a minimal resolution (`R` nef),
`∑ i ∈ I, E · C_i ≤ D · E`! -/
theorem sum_vertDifferent_inter_ratLiftGraph_le {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hnef : ∀ D : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single D 1))
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (hunr : ∀ i ∈ I, IsUnramifiedShift S (z i)) :
    ∑ i ∈ I, inter S (vertDifferent S) (Finsupp.single (C_i i) 1) ≤
      inter S (redHorizDifferent S) (vertDifferent S) := by
  -- For each `i ∈ I`, let `E_i` be the part of `E = vertDifferent S` lying in the fiber `z0 = z i`.
  let inFibZ : ι → S.toProjModel.PrimeDiv → Prop := fun i V => 0 < S.ordVal V (zk C K - algebraMap C K (z i))
  let E_i : ι → S.Div := fun i => (vertDifferent S).filter (inFibZ i)
  -- Step 1: For every `i ∈ I`, `E · C_i = E_i · C_i` (components of `E` outside `F_{z i}` miss `C_i`!).
  have hEC_eq : ∀ i ∈ I, inter S (vertDifferent S) (Finsupp.single (C_i i) 1) =
      inter S (E_i i) (Finsupp.single (C_i i) 1) := fun i hi => by
    have hsplit : vertDifferent S = E_i i + (vertDifferent S).filter (fun V => ¬ inFibZ i V) := by
      ext V; dsimp only [E_i]; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
      split_ifs <;> simp
    rw [hsplit, map_add, LinearMap.add_apply]
    suffices inter S ((vertDifferent S).filter (fun V => ¬ inFibZ i V)) (Finsupp.single (C_i i) 1) = 0 by
      rw [this, add_zero]
    rw [inter_single_one_right, Finsupp.sum]
    refine Finset.sum_eq_zero fun V hV => ?_
    have hne0 := Finsupp.mem_support_iff.mp hV
    rw [Finsupp.filter_apply] at hne0
    have hnotZ : ¬ inFibZ i V := by by_contra h; rw [ite_eq_right (not_not.mpr h)] at hne0; exact hne0 rfl
    have hV_E : V ∈ (vertDifferent S).support := by rw [Finsupp.mem_support_iff]; rwa [ite_eq_left hnotZ] at hne0
    have hB0 : inter S (poleDivZ S) (Finsupp.single V 1) = 0 := by
      have hneE := Finsupp.mem_support_iff.mp hV_E; rw [vertDifferent_apply] at hneE
      have hle : ¬ (0 < inter S (poleDivZ S) (Finsupp.single V 1)) := by
        by_contra h; rw [ite_eq_right (not_not.mpr h)] at hneE; exact hneE rfl
      have hnn : 0 ≤ inter S (poleDivZ S) (Finsupp.single V 1) := by
        rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S (zk_notMem_range (C := C) (K := K)) V
      omega
    have hvert := (vertical_iff_inter_poleDiv_eq_zero S (zk_notMem_range (C := C) (K := K)) hnoZ V).mpr
      (by rwa [poleDiv_z0_eq S])
    rcases hvert with hneg | ⟨c₀, hpos⟩
    · have h0 := (disjoint_of_fin_and_inf_fiber (zk_notMem_range (C := C) (K := K)) hnoZ (hG i hi).1 hneg).2.2
      rw [inter_comm, inter_single_single S V (C_i i), one_mul, one_mul] at h0
      rw [h0, mul_zero]
    · have hc_ne : c₀ ≠ z i := fun hEq => hnotZ (show 0 < S.ordVal V (zk C K - algebraMap C K (z i)) by rwa [← hEq])
      have h0 := (disjoint_of_distinct_fiber (zk_notMem_range (C := C) (K := K)) hnoZ hc_ne hpos (hG i hi).1).2.2
      rw [inter_single_single S V (C_i i), one_mul, one_mul] at h0
      rw [h0, mul_zero]
  -- Step 2: For every `i ∈ I`, `E_i · C_i ≤ D · E_i` by partitioning `(E_i i).support` over `x_0 ∈ Option C`!
  have hEi_le : ∀ i ∈ I, inter S (E_i i) (Finsupp.single (C_i i) 1) ≤ inter S (redHorizDifferent S) (E_i i) := by
    intro i hi
    -- Every `V ∈ (E_i i).support` has `A · V = 0` (since `z i` is unramified!), hence lies in a unique `X`-fiber `Option C`!
    have hV_A0 : ∀ V ∈ (E_i i).support, inter S (poleDivX S) (Finsupp.single V 1) = 0 := fun V hV => by
      have hne := Finsupp.mem_support_iff.mp hV
      dsimp only [E_i] at hne; rw [Finsupp.filter_apply] at hne
      have hZ : inFibZ i V := by by_contra h; rw [ite_eq_right h] at hne; exact hne rfl
      rw [ite_eq_left hZ, vertDifferent_apply] at hne
      have hRne : differentDiv S V ≠ 0 := by
        by_cases hB : ¬ (0 < inter S (poleDivZ S) (Finsupp.single V 1))
        · rwa [ite_eq_left hB] at hne
        · rw [ite_eq_right hB] at hne; exact (hne rfl).elim
      have hnn : 0 ≤ inter S (poleDivX S) (Finsupp.single V 1) := by
        rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_nonneg S (Xk_notMem_range (C := C) (K := K)) V
      by_contra hne0
      exact hRne (hunr i hi V hZ (by omega))
    have hV_xfib : ∀ V ∈ (E_i i).support, S.ordVal V (Xk C K) < 0 ∨ ∃ x₀ : C, 0 < S.ordVal V (Xk C K - algebraMap C K x₀) :=
      fun V hV => (vertical_iff_inter_poleDiv_eq_zero S (Xk_notMem_range (C := C) (K := K)) hnoX V).mpr
        (by rw [poleDiv_X0_eq S]; exact hV_A0 V hV)
    -- Map each `V ∈ (E_i i).support` to its `x`-fiber label `Option C` (`none` = `∞`, `some x₀` = `x₀`)!
    let xLabel : S.toProjModel.PrimeDiv → Option C := fun V =>
      if h : ∃ x₀ : C, 0 < S.ordVal V (Xk C K - algebraMap C K x₀) then some h.choose else none
    let L_x : Finset (Option C) := (E_i i).support.image xLabel
    have hEi_part : E_i i = ∑ lbl ∈ L_x, (vertDifferent S).filter (fun V => inFibZ i V ∧ xLabel V = lbl) := by
      ext V; rw [div_finset_sum_apply]
      by_cases hV : V ∈ (E_i i).support
      · have hlbl : xLabel V ∈ L_x := Finset.mem_image_of_mem xLabel hV
        rw [Finset.sum_eq_single (xLabel V)]
        · have hZ : inFibZ i V := by
            have hne := Finsupp.mem_support_iff.mp hV
            dsimp only [E_i] at hne; rw [Finsupp.filter_apply] at hne
            by_contra h; rw [ite_eq_right h] at hne; exact hne rfl
          dsimp only [E_i]; rw [Finsupp.filter_apply, Finsupp.filter_apply, ite_eq_left hZ, ite_eq_left ⟨hZ, rfl⟩]
        · intro lbl _ hne; rw [Finsupp.filter_apply, ite_eq_right (fun h => hne h.2.symm)]
        · intro hnot; exact absurd hlbl hnot
      · have h0 : E_i i V = 0 := Finsupp.notMem_support_iff.mp hV
        rw [h0, Finset.sum_eq_zero]
        intro lbl _
        rw [Finsupp.filter_apply]; split_ifs with hcond
        · dsimp only [E_i] at h0; rw [Finsupp.filter_apply, ite_eq_left hcond.1] at h0; exact h0
        · rfl
    rw [hEi_part, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_le_sum fun lbl hlbl => ?_
    -- Build the fiber divisor `F` of `X` at `lbl` (`poleDivX S` if `none`, `zeroDiv S (Xk - x₀)` if `some x₀`)!
    cases lbl with
    | none =>
      let F := poleDivX S
      let S₀ := F.support.filter (inFibZ i)
      have hfilt_eq : (vertDifferent S).filter (fun V => inFibZ i V ∧ xLabel V = none) =
          (vertDifferent S).filter (· ∈ S₀) := by
        ext V; rw [Finsupp.filter_apply, Finsupp.filter_apply]
        by_cases hE0 : vertDifferent S V = 0
        · split_ifs <;> simp [hE0]
        · have hiff : (inFibZ i V ∧ xLabel V = none) ↔ V ∈ S₀ := by
            constructor
            · rintro ⟨hZ, hnone⟩
              have hVEi : V ∈ (E_i i).support := Finsupp.mem_support_iff.mpr (by
                dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_left hZ]; exact hE0)
              have hneg : S.ordVal V (Xk C K) < 0 := by
                rcases hV_xfib V hVEi with hneg | hex
                · exact hneg
                · exfalso; dsimp only [xLabel] at hnone; rw [dite_eq_left hex] at hnone; simp at hnone
              exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by
                rw [poleDivX_apply]; change max 0 (-S.ordVal V (Xk C K)) ≠ 0; omega), hZ⟩
            · intro hVS
              obtain ⟨hVF, hZ⟩ := Finset.mem_filter.mp hVS
              have hneg : S.ordVal V (Xk C K) < 0 := by
                have hne := Finsupp.mem_support_iff.mp hVF
                rw [poleDivX_apply] at hne; change max 0 (-S.ordVal V (Xk C K)) ≠ 0 at hne; omega
              refine ⟨hZ, ?_⟩
              dsimp only [xLabel]; rw [dite_eq_right]
              rintro ⟨x₀, hpos⟩
              exact (disjoint_of_fin_and_inf_fiber (Xk_notMem_range (C := C) (K := K)) hnoX hpos hneg).1 rfl
          by_cases h : V ∈ S₀
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      rw [hfilt_eq]
      refine vert_block_inter_le_D_inter hnoX hnoZ hAA hBB hAB hnef (hG i hi) (hunr i hi)
        (poleDivX_nonneg S) (fun _ => rfl)
        (fun V hV => by
          have hneg : S.ordVal V (Xk C K) < 0 := by
            have hne := Finsupp.mem_support_iff.mp hV
            rw [poleDivX_apply] at hne; change max 0 (-S.ordVal V (Xk C K)) ≠ 0 at hne; omega
          rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_vertical_eq_zero S Xk_notMem_range hnoX (Or.inl hneg))
        S₀ (Finset.filter_subset _ _) (fun V hV => (Finset.mem_filter.mp hV).2) ?_
      intro V hVE hVnotS₀ W hWS₀
      have hWZ : 0 < S.ordVal W (zk C K - algebraMap C K (z i)) := (Finset.mem_filter.mp hWS₀).2
      have hWX : S.ordVal W (Xk C K) < 0 := by
        have hne := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hWS₀).1
        rw [poleDivX_apply] at hne; change max 0 (-S.ordVal W (Xk C K)) ≠ 0 at hne; omega
      by_cases hVZ : inFibZ i V
      · -- `V` is in `F_{z i}` and `V ∈ E.support`, so `A · V = 0`, and `V ∉ S₀` means `V` is in a finite `X`-fiber!
        have hVA0 : inter S (poleDivX S) (Finsupp.single V 1) = 0 := by
          have hVEi : V ∈ (E_i i).support := Finsupp.mem_support_iff.mpr (by
            dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_left hVZ]; exact Finsupp.mem_support_iff.mp hVE)
          exact hV_A0 V hVEi
        rcases (vertical_iff_inter_poleDiv_eq_zero S Xk_notMem_range hnoX V).mpr
            (by rw [poleDiv_X0_eq S]; exact hVA0) with hVneg | ⟨x₀, hVpos⟩
        · exfalso; exact hVnotS₀ (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by
            rw [poleDivX_apply]; change max 0 (-S.ordVal V (Xk C K)) ≠ 0; omega), hVZ⟩)
        · exact (disjoint_of_fin_and_inf_fiber Xk_notMem_range hnoX hVpos hWX).2.2
      · have hVB0 : inter S (poleDivZ S) (Finsupp.single V 1) = 0 := by
          have hneE := Finsupp.mem_support_iff.mp hVE; rw [vertDifferent_apply] at hneE
          have hle : ¬ (0 < inter S (poleDivZ S) (Finsupp.single V 1)) := by
            by_contra h; rw [ite_eq_right (not_not.mpr h)] at hneE; exact hneE rfl
          have hnn : 0 ≤ inter S (poleDivZ S) (Finsupp.single V 1) := by
            rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S zk_notMem_range V
          omega
        rcases (vertical_iff_inter_poleDiv_eq_zero S zk_notMem_range hnoZ V).mpr
            (by rw [poleDiv_z0_eq S]; exact hVB0) with hVneg | ⟨c₀, hVpos⟩
        · rw [inter_comm]; exact (disjoint_of_fin_and_inf_fiber zk_notMem_range hnoZ hWZ hVneg).2.2
        · have hc_ne : c₀ ≠ z i := fun hEq => hVZ (show 0 < S.ordVal V (zk C K - algebraMap C K (z i)) by rwa [← hEq])
          exact (disjoint_of_distinct_fiber zk_notMem_range hnoZ hc_ne hVpos hWZ).2.2
    | some x₀ =>
      let F := zeroDiv S (Xk C K - algebraMap C K x₀)
      let S₀ := F.support.filter (inFibZ i)
      have hfilt_eq : (vertDifferent S).filter (fun V => inFibZ i V ∧ xLabel V = some x₀) =
          (vertDifferent S).filter (· ∈ S₀) := by
        ext V; rw [Finsupp.filter_apply, Finsupp.filter_apply]
        by_cases hE0 : vertDifferent S V = 0
        · split_ifs <;> simp [hE0]
        · have hiff : (inFibZ i V ∧ xLabel V = some x₀) ↔ V ∈ S₀ := by
            constructor
            · rintro ⟨hZ, hsome⟩
              dsimp only [xLabel] at hsome
              by_cases hex : ∃ x₁ : C, 0 < S.ordVal V (Xk C K - algebraMap C K x₁)
              · rw [dite_eq_left hex] at hsome
                have hxEq : hex.choose = x₀ := Option.some.inj hsome
                have hpos : 0 < S.ordVal V (Xk C K - algebraMap C K x₀) := hxEq ▸ hex.choose_spec
                exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by rw [zeroDiv_apply]; omega), hZ⟩
              · rw [dite_eq_right hex] at hsome; simp at hsome
            · intro hVS
              obtain ⟨hVF, hZ⟩ := Finset.mem_filter.mp hVS
              have hpos : 0 < S.ordVal V (Xk C K - algebraMap C K x₀) := by
                have hne := Finsupp.mem_support_iff.mp hVF; rw [zeroDiv_apply] at hne; omega
              refine ⟨hZ, ?_⟩
              have hex : ∃ x₁ : C, 0 < S.ordVal V (Xk C K - algebraMap C K x₁) := ⟨x₀, hpos⟩
              dsimp only [xLabel]; rw [dite_eq_left hex]
              congr 1
              by_contra hne_x
              exact (disjoint_of_distinct_fiber Xk_notMem_range hnoX hne_x hex.choose_spec hpos).1 rfl
          by_cases h : V ∈ S₀
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      rw [hfilt_eq]
      have hF_lin : ∀ D : S.toProjModel.PrimeDiv, inter S F (Finsupp.single D 1) =
          inter S (poleDivX S) (Finsupp.single D 1) := fun D => by
        have h1 := principalDiv_eq_zeroDiv_sub_poleDiv S (Xk_sub_const_ne_zero x₀)
        have h2 : poleDiv S (Xk C K - algebraMap C K x₀) = poleDivX S := by
          rw [poleDiv_sub_const S x₀ (Xk_sub_const_ne_zero x₀), poleDiv_X0_eq S]
        have hFeq : F = poleDivX S + S.principalDiv (Xk C K - algebraMap C K x₀) := by
          dsimp only [F]; rw [← h2, h1]; abel
        rw [hFeq, map_add, LinearMap.add_apply, inter_principalDiv_left, add_zero]
      refine vert_block_inter_le_D_inter hnoX hnoZ hAA hBB hAB hnef (hG i hi) (hunr i hi)
        (zeroDiv_nonneg S _) hF_lin
        (fun V hV => by
          have hpos : 0 < S.ordVal V (Xk C K - algebraMap C K x₀) := by
            have hne := Finsupp.mem_support_iff.mp hV; rw [zeroDiv_apply] at hne; omega
          rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_vertical_eq_zero S Xk_notMem_range hnoX (Or.inr ⟨x₀, hpos⟩))
        S₀ (Finset.filter_subset _ _) (fun V hV => (Finset.mem_filter.mp hV).2) ?_
      intro V hVE hVnotS₀ W hWS₀
      have hWZ : 0 < S.ordVal W (zk C K - algebraMap C K (z i)) := (Finset.mem_filter.mp hWS₀).2
      have hWX : 0 < S.ordVal W (Xk C K - algebraMap C K x₀) := by
        have hne := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hWS₀).1; rw [zeroDiv_apply] at hne; omega
      by_cases hVZ : inFibZ i V
      · have hVA0 : inter S (poleDivX S) (Finsupp.single V 1) = 0 := by
          have hVEi : V ∈ (E_i i).support := Finsupp.mem_support_iff.mpr (by
            dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_left hVZ]; exact Finsupp.mem_support_iff.mp hVE)
          exact hV_A0 V hVEi
        rcases (vertical_iff_inter_poleDiv_eq_zero S Xk_notMem_range hnoX V).mpr
            (by rw [poleDiv_X0_eq S]; exact hVA0) with hVneg | ⟨x₁, hVpos⟩
        · rw [inter_comm]; exact (disjoint_of_fin_and_inf_fiber Xk_notMem_range hnoX hWX hVneg).2.2
        · have hx_ne : x₁ ≠ x₀ := fun hEq => hVnotS₀ (Finset.mem_filter.mpr
            ⟨Finsupp.mem_support_iff.mpr (by rw [zeroDiv_apply]; rw [← hEq]; omega), hVZ⟩)
          exact (disjoint_of_distinct_fiber Xk_notMem_range hnoX hx_ne hVpos hWX).2.2
      · have hVB0 : inter S (poleDivZ S) (Finsupp.single V 1) = 0 := by
          have hneE := Finsupp.mem_support_iff.mp hVE; rw [vertDifferent_apply] at hneE
          have hle : ¬ (0 < inter S (poleDivZ S) (Finsupp.single V 1)) := by
            by_contra h; rw [ite_eq_right (not_not.mpr h)] at hneE; exact hneE rfl
          have hnn : 0 ≤ inter S (poleDivZ S) (Finsupp.single V 1) := by
            rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S zk_notMem_range V
          omega
        rcases (vertical_iff_inter_poleDiv_eq_zero S zk_notMem_range hnoZ V).mpr
            (by rw [poleDiv_z0_eq S]; exact hVB0) with hVneg | ⟨c₀, hVpos⟩
        · rw [inter_comm]; exact (disjoint_of_fin_and_inf_fiber zk_notMem_range hnoZ hWZ hVneg).2.2
        · have hc_ne : c₀ ≠ z i := fun hEq => hVZ (show 0 < S.ordVal V (zk C K - algebraMap C K (z i)) by rwa [← hEq])
          exact (disjoint_of_distinct_fiber zk_notMem_range hnoZ hc_ne hVpos hWZ).2.2
  -- Step 3: Sum `E_i · C_i ≤ D · E_i` over `i ∈ I` (pairwise disjoint supports inside `E`)!
  calc ∑ i ∈ I, inter S (vertDifferent S) (Finsupp.single (C_i i) 1)
      = ∑ i ∈ I, inter S (E_i i) (Finsupp.single (C_i i) 1) := Finset.sum_congr rfl hEC_eq
    _ ≤ ∑ i ∈ I, inter S (redHorizDifferent S) (E_i i) := Finset.sum_le_sum hEi_le
    _ = inter S (redHorizDifferent S) (∑ i ∈ I, E_i i) := (map_sum _ _ _).symm
    _ ≤ inter S (redHorizDifferent S) (vertDifferent S) := by
        have hle_div : ∑ i ∈ I, E_i i ≤ vertDifferent S := fun V => by
          rw [div_finset_sum_apply]
          by_cases hex : ∃ i ∈ I, inFibZ i V
          · obtain ⟨i₀, hi₀, hZ₀⟩ := hex
            rw [Finset.sum_eq_single i₀]
            · dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_left hZ₀]
            · intro j hj hne
              have hz_ne : z j ≠ z i₀ := fun h => hne (hz_inj hj hi₀ h)
              dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_right]
              intro hZj
              exact (disjoint_of_distinct_fiber zk_notMem_range hnoZ hz_ne hZj hZ₀).1 rfl
            · intro hnot; exact absurd hi₀ hnot
          · push Not at hex
            rw [Finset.sum_eq_zero (fun j hj => by dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_right (hex j hj)])]
            exact div_nonneg_apply (vertDifferent_nonneg S) V
        have hrem_nn : 0 ≤ vertDifferent S - ∑ i ∈ I, E_i i := fun V => by
          rw [Finsupp.zero_apply, Finsupp.sub_apply]; have := hle_div V; omega
        have hdisj : Disjoint (redHorizDifferent S).support (vertDifferent S - ∑ i ∈ I, E_i i).support := by
          rw [Finset.disjoint_left]; intro D hD hV
          rw [redHorizDifferent_support, Finsupp.mem_support_iff, horizDifferent_apply] at hD
          have hDpos : 0 < inter S (poleDivZ S) (Finsupp.single D 1) := by
            by_contra h; rw [ite_eq_right h] at hD; exact hD rfl
          have hED0 : vertDifferent S D = 0 := by rw [vertDifferent_apply, ite_eq_right (not_not.mpr hDpos)]
          have hsum0 : (∑ i ∈ I, E_i i) D = 0 := by
            rw [div_finset_sum_apply]; refine Finset.sum_eq_zero fun i _ => ?_
            dsimp only [E_i]; rw [Finsupp.filter_apply, hED0]; split_ifs <;> rfl
          have hne := Finsupp.mem_support_iff.mp hV
          rw [Finsupp.sub_apply, hED0, hsum0, sub_zero] at hne; exact hne rfl
        have hpos := inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S) hrem_nn hdisj
        rw [map_sub] at hpos; linarith

end VerticalContact

end
end BranchContactCore7000
