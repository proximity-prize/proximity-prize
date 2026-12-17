import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.LocalRing.Basic
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.PointBlowup7000
import ProximityPrize.SubmissionLower.SurfaceCanonical7000
import ProximityPrize.SubmissionLower.SmoothAdjunction7000
import ProximityPrize.SubmissionLower.BranchContactCore7000
import ProximityPrize.SubmissionLower.BranchContactHoriz7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Blowup Chain Along an Unramified Rational Lift (`BranchContactChain7000`)

Provides the polynomial root lemma in characteristic `p`, derivation lifting along point blowups,
and the iterated blowup chain along an unramified rational lift graph `C_i` separating it from
an inseparable horizontal branch component `D_j`.
-/

namespace BranchContactChain7000

noncomputable section

open scoped BigOperators Classical Polynomial
open IsLocalRing
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open PointBlowup7000 SurfaceCanonical7000 SmoothAdjunction7000
open BranchContactCore7000 BranchContactHoriz7000

section PolyRoot

/-- **Polynomial Derivative Root Away from Roots (`char C = p > 0`)**:
In an algebraically closed field `C` of prime characteristic `p`, if `φ : C[X]` is nonzero of
degree `< p` with two distinct roots `0` and `w₀ ≠ 0`, then there exists `w₁ : C` such that
`φ.eval w₁ ≠ 0` and `φ.derivative.eval w₁ = 0`. -/
theorem poly_exists_deriv_root_not_root {C : Type*} [Field C] [IsAlgClosed C]
    {p : ℕ} (_ : p.Prime) [CharP C p]
    {φ : C[X]} (hφ_ne0 : φ ≠ 0) (hφ_deg : φ.natDegree < p)
    {w₀ : C} (hw₀_ne0 : w₀ ≠ 0) (hφ0 : φ.eval 0 = 0) (hφw₀ : φ.eval w₀ = 0) :
    ∃ w₁ : C, φ.eval w₁ ≠ 0 ∧ φ.derivative.eval w₁ = 0 := by
  have hsplit : φ.Splits := IsAlgClosed.splits φ
  have hfac : φ = Polynomial.C φ.leadingCoeff * (φ.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
    hsplit.eq_prod_roots
  let s : Finset C := φ.roots.toFinset
  let e : C → ℕ := fun a => φ.roots.count a
  have hs_mem : ∀ a : C, a ∈ s ↔ φ.eval a = 0 := fun a => by
    simp only [s, Multiset.mem_toFinset, Polynomial.mem_roots hφ_ne0, Polynomial.IsRoot.def]
  have he_pos : ∀ a ∈ s, 1 ≤ e a := fun a ha =>
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
  have h0_s : (0 : C) ∈ s := (hs_mem 0).mpr hφ0
  have hw₀_s : w₀ ∈ s := (hs_mem w₀).mpr hφw₀
  have hs_card : 2 ≤ s.card := by
    have hsub : ({0, w₀} : Finset C) ⊆ s := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact h0_s; exact hw₀_s
    calc 2 = ({0, w₀} : Finset C).card := (Finset.card_pair hw₀_ne0.symm).symm
      _ ≤ s.card := Finset.card_le_card hsub
  have hsum_e : ∑ a ∈ s, e a = φ.natDegree := by
    have hcard : φ.roots.card = φ.natDegree := hsplit.natDegree_eq_card_roots.symm
    rw [← hcard]; exact (Multiset.toFinset_sum_count_eq φ.roots)
  have hprod_eq : (φ.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod =
      ∏ a ∈ s, (Polynomial.X - Polynomial.C a) ^ (e a) :=
    Finset.prod_multiset_map_count φ.roots _
  have hφ_prod : φ = Polynomial.C φ.leadingCoeff * ∏ a ∈ s, (Polynomial.X - Polynomial.C a) ^ (e a) := by
    conv_lhs => rw [hfac, hprod_eq]
  -- Define `Q = ∑ a ∈ s, C (e a : C) * ∏ b ∈ s.erase a, (X - C b)`:
  let Q : C[X] := ∑ a ∈ s, Polynomial.C (e a : C) * ∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)
  -- Check `φ.derivative = C lc * (∏ a ∈ s, (X - C a)^(e a - 1)) * Q`:
  have hder_eq : φ.derivative =
      Polynomial.C φ.leadingCoeff * (∏ a ∈ s, (Polynomial.X - Polynomial.C a) ^ (e a - 1)) * Q := by
    have hder_prod : ∀ (t : Finset C) (f : C → C[X]),
        (∏ a ∈ t, f a).derivative = ∑ a ∈ t, (f a).derivative * ∏ b ∈ t.erase a, f b := by
      intro t f
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.prod_cons, Polynomial.derivative_mul, ih, Finset.sum_cons, Finset.erase_cons,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        have hba : b ≠ a := fun h => ha (h ▸ hb)
        rw [Finset.cons_eq_insert, Finset.erase_insert_of_ne hba.symm,
          Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
        ring
    conv_lhs => rw [hφ_prod]
    rw [Polynomial.derivative_C_mul, hder_prod s (fun a => (Polynomial.X - Polynomial.C a) ^ (e a)),
      mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hea : 1 ≤ e a := he_pos a ha
    rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one]
    have hsplit_s : ∏ b ∈ s, (Polynomial.X - Polynomial.C b) ^ (e b - 1) =
        (Polynomial.X - Polynomial.C a) ^ (e a - 1) * ∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b) ^ (e b - 1) :=
      (Finset.mul_prod_erase s _ ha).symm
    have hsplit_er : ∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b) ^ (e b) =
        (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b) ^ (e b - 1)) *
        (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b hb => ?_
      have heb : 1 ≤ e b := he_pos b (Finset.mem_of_mem_erase hb)
      rw [← pow_succ, Nat.sub_add_cancel heb]
    rw [hsplit_s, hsplit_er]; ring
  -- Compute `Q.coeff (s.card - 1) = ∑ a ∈ s, (e a : C) = (φ.natDegree : C) ≠ 0`, so `1 ≤ Q.natDegree`:
  have hQ_coeff : Q.coeff (s.card - 1) = (φ.natDegree : C) := by
    dsimp only [Q]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have hmon : ∀ a ∈ s, (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)).coeff (s.card - 1) = 1 := fun a ha => by
      have hcard_er : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
      have hmonic : (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C b
      have hdeg : (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)).natDegree = s.card - 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)]
        simp [hcard_er]
      rw [← hdeg, hmonic.coeff_natDegree]
    calc ∑ a ∈ s, (e a : C) * (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)).coeff (s.card - 1)
        = ∑ a ∈ s, (e a : C) * 1 := Finset.sum_congr rfl fun a ha => by rw [hmon a ha]
      _ = ((∑ a ∈ s, e a : ℕ) : C) := by simp
      _ = (φ.natDegree : C) := by rw [hsum_e]
  have hdeg_pos : 0 < φ.natDegree := by
    have : 2 ≤ ∑ a ∈ s, e a := by
      calc 2 ≤ s.card := hs_card
        _ = ∑ _ ∈ s, 1 := by simp
        _ ≤ ∑ a ∈ s, e a := Finset.sum_le_sum fun a ha => he_pos a ha
    omega
  have hdeg_ne0 : (φ.natDegree : C) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff C p φ.natDegree]
    exact Nat.not_dvd_of_pos_of_lt hdeg_pos hφ_deg
  have hQ_ne0 : Q ≠ 0 := fun h0 => hdeg_ne0 (by rw [← hQ_coeff, h0, Polynomial.coeff_zero])
  have hQ_deg : 1 ≤ Q.natDegree := by
    have hle : s.card - 1 ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero (by rwa [hQ_coeff])
    omega
  obtain ⟨w₁, hw₁⟩ := IsAlgClosed.exists_root Q (by
    rw [Polynomial.degree_eq_natDegree hQ_ne0]; exact Nat.cast_ne_zero.mpr (by omega))
  rw [Polynomial.IsRoot.def] at hw₁
  refine ⟨w₁, ?_, ?_⟩
  · intro hφw₁
    have hw₁_s : w₁ ∈ s := (hs_mem w₁).mpr hφw₁
    have hQ_eval : Q.eval w₁ = (e w₁ : C) * ∏ b ∈ s.erase w₁, (w₁ - b) := by
      dsimp only [Q]
      change (Polynomial.evalRingHom w₁) (∑ a ∈ s, _) = _
      rw [map_sum, Finset.sum_eq_single w₁]
      · simp [Polynomial.eval_prod]
      · intro a ha haw₁
        change (Polynomial.C (e a : C) * ∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)).eval w₁ = 0
        rw [Polynomial.eval_mul, Polynomial.eval_prod,
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨haw₁.symm, hw₁_s⟩) (by simp), mul_zero]
      · intro hnot; exact absurd hw₁_s hnot
    have he_lt : e w₁ < p := by
      have : e w₁ ≤ ∑ a ∈ s, e a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw₁_s
      omega
    have he_ne0 : (e w₁ : C) ≠ 0 := by
      rw [ne_eq, CharP.cast_eq_zero_iff C p (e w₁)]
      exact Nat.not_dvd_of_pos_of_lt (he_pos w₁ hw₁_s) he_lt
    have hprod_ne0 : ∏ b ∈ s.erase w₁, (w₁ - b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
    exact mul_ne_zero he_ne0 hprod_ne0 (hQ_eval.symm.trans hw₁)
  · rw [hder_eq, Polynomial.eval_mul, hw₁, mul_zero]

end PolyRoot

section DerivBlowup

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

omit [IsAlgClosed C] in
/-- If a `C`-derivation `D` on `K` preserves a subalgebra `B ⊆ K`, then `D` preserves
`locSubalgebra B q` for every prime ideal `q` of `B`. -/
lemma der_mem_locSubalgebra_of_mem {B : Subalgebra C K} {q : Ideal B} [q.IsPrime]
    (D : Derivation C K K) (hD : ∀ b : B, D b.1 ∈ B) :
    ∀ f : locSubalgebra B q, D f.1 ∈ locSubalgebra B q := by
  intro f
  obtain ⟨a, s, hs, hf⟩ := f.2
  have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q.zero_mem)
  have hdiv : D (a.1 / s.1) = (s.1 * D a.1 - a.1 * D s.1) / (s.1 * s.1) := by
    rw [div_eq_mul_inv, D.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hs0]; ring
  rw [hf, hdiv]
  refine ⟨s * ⟨D a.1, hD a⟩ - a * ⟨D s.1, hD s⟩, s * s,
    (inferInstance : q.IsPrime).mul_notMem hs hs, ?_⟩
  push_cast; rfl

/-- If `D : Derivation C K K` maps `P.1` into `x * P.1` and satisfies `D (u / x) = 1`, then
`D` preserves `blowupChartSubalg P x u` and induces `Polynomial.derivative` through
`blowupChartQuotHom S P hmax`. -/
lemma blowupChartQuotHom_der_eq_derivative (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {x u : P.1}
    (hmax : maximalIdeal P.1 = Ideal.span ({x, u} : Set P.1))
    (D : Derivation C K K)
    (hDP : ∀ a : P.1, ∃ b : P.1, D a.1 = x.1 * b.1)
    (hDw : D (u.1 / x.1) = 1) :
    (∀ f : blowupChartSubalg P x u, D f.1 ∈ blowupChartSubalg P x u) ∧
    (∀ (f : blowupChartSubalg P x u) (hfD : D f.1 ∈ blowupChartSubalg P x u),
      blowupChartQuotHom S P hmax ⟨D f.1, hfD⟩ = (blowupChartQuotHom S P hmax f).derivative) := by
  let B := blowupChartSubalg P x u
  let xB : B := ⟨x.1, le_blowupChartSubalg P x u x.2⟩
  let wB : B := ⟨u.1 / x.1, div_mem_blowupChartSubalg P x u⟩
  have hB_mem : ∀ F : P.1[X], D (blowupChartPolyHom P x u F).1 ∈ B ∧
      ∀ hD : D (blowupChartPolyHom P x u F).1 ∈ B,
        blowupChartQuotHom S P hmax ⟨D (blowupChartPolyHom P x u F).1, hD⟩ =
          (blowupChartQuotHom S P hmax (blowupChartPolyHom P x u F)).derivative := by
    intro F
    induction F using Polynomial.induction_on' with
    | add F₁ F₂ h₁ h₂ =>
      have hm : D (blowupChartPolyHom P x u (F₁ + F₂)).1 ∈ B := by
        rw [map_add, Subalgebra.coe_add, map_add]; exact B.add_mem h₁.1 h₂.1
      refine ⟨hm, fun hD => ?_⟩
      have hsum : (⟨D (blowupChartPolyHom P x u (F₁ + F₂)).1, hD⟩ : B) =
          ⟨D (blowupChartPolyHom P x u F₁).1, h₁.1⟩ + ⟨D (blowupChartPolyHom P x u F₂).1, h₂.1⟩ := by
        apply Subtype.ext; dsimp only; rw [map_add, Subalgebra.coe_add, map_add]; rfl
      rw [hsum, map_add, h₁.2 h₁.1, h₂.2 h₂.1, map_add, map_add, Polynomial.derivative_add]
    | monomial n a =>
      have hpoly_val : (blowupChartPolyHom P x u (Polynomial.monomial n a)).1 = a.1 * (u.1 / x.1) ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
        simp [blowupChartPolyHom]
      obtain ⟨b, hb⟩ := hDP a
      have hder_val : D (a.1 * (u.1 / x.1) ^ n) =
          x.1 * b.1 * (u.1 / x.1) ^ n + a.1 * (n : K) * (u.1 / x.1) ^ (n - 1) := by
        rw [D.leibniz, D.leibniz_pow, hDw, hb, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, mul_one]; ring
      have hm : D (blowupChartPolyHom P x u (Polynomial.monomial n a)).1 ∈ B := by
        rw [hpoly_val, hder_val]
        exact B.add_mem (B.mul_mem (B.mul_mem xB.2 (le_blowupChartSubalg P x u b.2)) (pow_mem wB.2 n))
          (B.mul_mem (B.mul_mem (le_blowupChartSubalg P x u a.2) (B.natCast_mem n)) (pow_mem wB.2 (n - 1)))
      refine ⟨hm, fun hD => ?_⟩
      have hterm1 : blowupChartQuotHom S P hmax (xB * ⟨b.1, le_blowupChartSubalg P x u b.2⟩ * wB ^ n) = 0 := by
        have hx0 : blowupChartQuotHom S P hmax xB = 0 := by
          rw [← RingHom.mem_ker, blowupChartQuotHom_ker S P hmax]
          exact Ideal.subset_span rfl
        rw [map_mul, map_mul, hx0, zero_mul, zero_mul]
      have hEqB : (⟨D (blowupChartPolyHom P x u (Polynomial.monomial n a)).1, hD⟩ : B) =
          xB * ⟨b.1, le_blowupChartSubalg P x u b.2⟩ * wB ^ n +
            ⟨a.1, le_blowupChartSubalg P x u a.2⟩ * (n : B) * wB ^ (n - 1) := by
        apply Subtype.ext; dsimp only; rw [hpoly_val, hder_val]; push_cast; rfl
      rw [hEqB, map_add, hterm1, zero_add, map_mul, map_mul, map_pow, map_natCast,
        blowupChartQuotHom_of_mem_P S P hmax a, blowupChartQuotHom_tB S P hmax]
      rw [blowupChartQuotHom_comp_polyHom S P hmax, Polynomial.map_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
      change Polynomial.C (P.ev a) * (n : C[X]) * Polynomial.X ^ (n - 1) =
        Polynomial.C (P.ev a * (n : C)) * Polynomial.X ^ (n - 1)
      rw [Polynomial.C_mul, map_natCast]
  refine ⟨fun f => ?_, fun f hfD => ?_⟩
  · obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P x u f
    exact (hB_mem F).1
  · obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P x u f
    exact (hB_mem F).2 hfD

end DerivBlowup

section BlowupChain

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

/-- Helper: `localInterLength` is invariant under replacing the first argument by an associate. -/
lemma localInterLength_of_associated {R : Type*} [CommRing R] {f₁ f₂ : R} (g : R)
    (h : Associated f₁ f₂) :
    LocalSurface2D7000.localInterLength R f₁ g = LocalSurface2D7000.localInterLength R f₂ g := by
  unfold LocalSurface2D7000.localInterLength
  obtain ⟨u, rfl⟩ := h
  have hsp1 : Ideal.span ({f₁} : Set R) = Ideal.span ({f₁ * (u : R)} : Set R) := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨(u⁻¹ : Rˣ).1, by rw [mul_assoc, Units.mul_inv, mul_one]⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨u, rfl⟩
  have hsp : Ideal.span ({f₁, g} : Set R) = Ideal.span ({f₁ * (u : R), g} : Set R) := by
    rw [span_pair_eq_sup, span_pair_eq_sup, hsp1]
  rw [hsp]

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Auxiliary lemma: if `P₀` is the chart point `(x = 0, w = 0)` of `blowupPoint S P`
(with `maximalIdeal P.1 = Ideal.span {x, u}` and `w = u / x`), then:
1. `P₀.onDiv (excDiv S P)` and `(maximalIdeal (excDiv S P).1).comap = Ideal.span {x}` in `P₀.1`,
2. `P₀.onDiv D_u'` and `(maximalIdeal D_u'.1).comap = Ideal.span {w}` in `P₀.1` whenever
   `(maximalIdeal D_u.1).comap = Ideal.span {u}` in `P.1`,
3. `P₀` is the UNIQUE point of `D_u' ∩ excDiv S P`. -/
lemma blowup_param_zero_pt_spec (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {x u : P.1}
    (hmax : maximalIdeal P.1 = Ideal.span ({x, u} : Set P.1))
    (D_u : S.toProjModel.PrimeDiv) (hPu : P.onDiv D_u)
    (hDu_eq : (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom = Ideal.span ({u} : Set P.1)) :
    let S' := blowupPoint S P
    let hdom := blowupPoint_dominates S P
    let Ds := strictTransform S' S hdom D_u
    let E := excDiv S P
    let B := blowupChartSubalg P x u
    ∃ (P₀ : S'.toProjModel.ClosedPt) (hB_le : B ≤ P₀.1)
      (_ : ∃ (hQ : (Ideal.span ({(⟨x.1, le_blowupChartSubalg P x u x.2⟩ : B),
          ⟨u.1 / x.1, div_mem_blowupChartSubalg P x u⟩} : Set B)).IsMaximal),
        P₀.1 = @locSubalgebra C K _ _ _ B _ hQ.isPrime)
      (hP₀_Ds : P₀.onDiv Ds) (hP₀_E : P₀.onDiv E),
      let x₀ : P₀.1 := ⟨x.1, hB_le (le_blowupChartSubalg P x u x.2)⟩
      let w₀ : P₀.1 := ⟨u.1 / x.1, hB_le (div_mem_blowupChartSubalg P x u)⟩
      mapClosedPt hdom P₀ = P ∧
      maximalIdeal P₀.1 = Ideal.span ({x₀, w₀} : Set P₀.1) ∧
      (∀ Q : S'.toProjModel.ClosedPt, (Q.onDiv Ds ∧ Q.onDiv E) ↔ Q = P₀) ∧
      ((maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom = Ideal.span ({x₀} : Set P₀.1)) ∧
      ((maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom = Ideal.span ({w₀} : Set P₀.1)) := by
  dsimp only
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let Ds := strictTransform S' S hdom D_u
  let E := excDiv S P
  let B := blowupChartSubalg P x u
  let xB : B := ⟨x.1, le_blowupChartSubalg P x u x.2⟩
  let wB : B := ⟨u.1 / x.1, div_mem_blowupChartSubalg P x u⟩
  have hQ_eq0 : Ideal.span ({xB, wB - algebraMap C B 0} : Set B) = Ideal.span ({xB, wB} : Set B) := by
    rw [map_zero, sub_zero]
  obtain ⟨hQ0, P₀, hP₀_eq, hP_le_P₀⟩ := blowupChart_closedPt_exists S P hmax 0
  have hQ : (Ideal.span ({xB, wB} : Set B)).IsMaximal := hQ_eq0 ▸ hQ0
  have hP₀_loc : P₀.1 = @locSubalgebra C K _ _ _ B (Ideal.span ({xB, wB} : Set B)) hQ.isPrime := by
    rw [hP₀_eq]; congr 1
  have hB_le : B ≤ P₀.1 := by
    rw [hP₀_loc]; exact @le_locSubalgebra C K _ _ _ B (Ideal.span ({xB, wB} : Set B)) hQ.isPrime
  let x₀ : P₀.1 := ⟨x.1, hB_le xB.2⟩
  let w₀ : P₀.1 := ⟨u.1 / x.1, hB_le wB.2⟩
  have hx0 : x ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax).1
  have hx1 : x.1 ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have hmax_swap : maximalIdeal P.1 = Ideal.span ({u, x} : Set P.1) := by rw [hmax, Set.pair_comm]
  have hu0 : u ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_swap).1
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  -- `maximalIdeal P₀.1 = Ideal.span {x₀, w₀}` directly from `hP₀_loc`:
  have hmax₀ : maximalIdeal P₀.1 = Ideal.span ({x₀, w₀} : Set P₀.1) := by
    have : (Ideal.span ({xB, wB} : Set B)).IsPrime := hQ.isPrime
    apply le_antisymm
    · intro f hf
      have hf_loc : f.1 ∈ @locSubalgebra C K _ _ _ B (Ideal.span ({xB, wB} : Set B)) hQ.isPrime :=
        hP₀_loc ▸ f.2
      obtain ⟨a, s, hs, hf_eq⟩ := hf_loc
      have ha_in : a ∈ Ideal.span ({xB, wB} : Set B) := by
        by_contra ha_not
        have hinv_mem : f.1⁻¹ ∈ P₀.1 :=
          (Set.ext_iff.mp (congr_arg SetLike.coe hP₀_loc) f.1⁻¹).mpr (by
            rw [hf_eq, inv_div]
            exact ⟨s, a, ha_not, rfl⟩)
        have hunit : IsUnit f := isUnit_iff_exists_inv.mpr ⟨⟨f.1⁻¹, hinv_mem⟩, Subtype.ext (by
          change f.1 * f.1⁻¹ = 1
          rw [hf_eq]
          have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by rw [show a = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
          exact mul_inv_cancel₀ (div_ne_zero ha0 hs0))⟩
        exact ((IsLocalRing.mem_maximalIdeal _).mp hf) hunit
      rw [Ideal.mem_span_pair] at ha_in
      obtain ⟨c₁, c₂, hc⟩ := ha_in
      have hc1_mem : c₁.1 / s.1 ∈ P₀.1 := hP₀_loc.symm ▸ ⟨c₁, s, hs, rfl⟩
      have hc2_mem : c₂.1 / s.1 ∈ P₀.1 := hP₀_loc.symm ▸ ⟨c₂, s, hs, rfl⟩
      rw [Ideal.mem_span_pair]
      refine ⟨⟨c₁.1 / s.1, hc1_mem⟩, ⟨c₂.1 / s.1, hc2_mem⟩, ?_⟩
      apply Subtype.ext
      have hcoe := congr_arg Subtype.val hc
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul] at hcoe
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, hf_eq, ← hcoe]
      change (c₁.1 / s.1) * x.1 + (c₂.1 / s.1) * (u.1 / x.1) = (c₁.1 * x.1 + c₂.1 * (u.1 / x.1)) / s.1
      ring
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      have hnot_unit : ∀ b : B, b ∈ Ideal.span ({xB, wB} : Set B) →
          (⟨b.1, hB_le b.2⟩ : P₀.1) ∈ maximalIdeal P₀.1 := fun b hb => by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        obtain ⟨inv, hinv⟩ := hu.exists_right_inv
        have hinv_loc : inv.1 ∈ @locSubalgebra C K _ _ _ B (Ideal.span ({xB, wB} : Set B)) hQ.isPrime :=
          hP₀_loc ▸ inv.2
        obtain ⟨a, s, hs, hinv_eq⟩ := hinv_loc
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
        have h1 : b.1 * (a.1 / s.1) = 1 := by
          have := congr_arg Subtype.val hinv; rwa [Subalgebra.coe_mul, hinv_eq] at this
        have hs_eq : s = b * a := Subtype.ext (by
          rw [Subalgebra.coe_mul]; field_simp [hs0] at h1; exact h1.symm)
        exact hs (hs_eq ▸ Ideal.mul_mem_right a _ hb)
      exact ⟨hnot_unit xB (Ideal.subset_span (Set.mem_insert _ _)),
        hnot_unit wB (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩
  -- `P₀.onDiv E`:
  have hP₀_E : P₀.onDiv E := by
    change P₀.1 ≤ E.1
    rw [excDiv_val_eq_excDVR S P hmax, hP₀_loc]
    rintro y ⟨a, s, hs, rfl⟩
    refine ⟨a, s, fun hmem => hs ?_, rfl⟩
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmem
  -- `mapClosedPt hdom P₀ = P`:
  have hmap₀ : mapClosedPt hdom P₀ = P := mapClosedPt_eq_of_onDiv_excDiv S P P₀ hP₀_E
  -- `P₀.onDiv Ds`: since `u ∈ m_{D_u}`, `x ∉ m_{D_u}`, `u / x ∈ m_{D_u} ≤ D_u.1 = Ds.1`,
  -- and every `s ∈ B \ (xB, wB)` has `s ∉ m_{D_u}`!
  have hDs_val : Ds.1 = D_u.1 := strictTransform_val S' S hdom D_u
  have hx_not_Du : x ∉ (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom := by
    rw [hDu_eq]
    exact (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_swap).2.2.1
  have hu_in_Du : u ∈ (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom := by
    rw [hDu_eq]; exact Ideal.subset_span rfl
  have hx_unit_Du : IsUnit (⟨x.1, hPu x.2⟩ : D_u.1) := by
    by_contra hnu; exact hx_not_Du ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hw_in_Du : u.1 / x.1 ∈ D_u.1 := by
    rw [div_eq_mul_inv]
    exact D_u.1.mul_mem (hPu u.2) (inv_mem_of_notMem_maximalIdeal_pt (x := (⟨x.1, hPu x.2⟩ : D_u.1)) hx_not_Du)
  have hB_poly_Du : ∀ F : P.1[X], (blowupChartPolyHom P x u F).1 ∈ D_u.1 := fun F => by
    induction F using Polynomial.induction_on' with
    | add F₁ F₂ h₁ h₂ => rw [map_add, Subalgebra.coe_add]; exact D_u.1.add_mem h₁ h₂
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
      have hc : (blowupChartPolyHom P x u (Polynomial.C a)).1 = a.1 := by simp [blowupChartPolyHom]
      have hx_ev : (blowupChartPolyHom P x u Polynomial.X).1 = u.1 / x.1 := by simp [blowupChartPolyHom]
      rw [hc, hx_ev]
      exact D_u.1.mul_mem (hPu a.2) (pow_mem hw_in_Du n)
  have hB_le_Du : B ≤ D_u.1 := by
    intro y hy
    obtain ⟨F, hF⟩ := blowupChartPolyHom_surjective P x u ⟨y, hy⟩
    have hyEq : y = (blowupChartPolyHom P x u F).1 := (congr_arg Subtype.val hF).symm
    rw [hyEq]; exact hB_poly_Du F
  have hw_mDu : (⟨u.1 / x.1, hw_in_Du⟩ : D_u.1) ∈ maximalIdeal D_u.1 := by
    have hmul : (⟨u.1 / x.1, hw_in_Du⟩ : D_u.1) * ⟨x.1, hPu x.2⟩ = ⟨u.1, hPu u.2⟩ :=
      Subtype.ext (by dsimp only; exact div_mul_cancel₀ u.1 hx1)
    by_contra hnm
    have h1 : (⟨u.1, hPu u.2⟩ : D_u.1) ∈ nonunits D_u.1 := (IsLocalRing.mem_maximalIdeal _).mp hu_in_Du
    rw [← hmul] at h1
    have hw_unit : IsUnit (⟨u.1 / x.1, hw_in_Du⟩ : D_u.1) := by
      by_contra hnu; exact hnm ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    exact h1 (hw_unit.mul hx_unit_Du)
  have hP₀_Ds : P₀.onDiv Ds := by
    change P₀.1 ≤ Ds.1; rw [hDs_val, hP₀_loc]
    rintro y ⟨a, s, hs, rfl⟩
    -- Show `s ∉ maximalIdeal D_u.1`, since if `s ∈ maximalIdeal D_u.1`, then `blowupChartQuotHom s` has root `0`!
    have hs_not_mDu : (⟨s.1, hB_le_Du s.2⟩ : D_u.1) ∉ maximalIdeal D_u.1 := by
      intro hsm
      apply hs
      -- Write `s = blowupChartPolyHom F` and evaluate mod `(xB, wB)`:
      obtain ⟨F, hF⟩ := blowupChartPolyHom_surjective P x u s
      have hs0 : P.ev (F.coeff 0) = 0 := by
        obtain ⟨G, hG⟩ : ∃ G : P.1[X], F = Polynomial.C (F.coeff 0) + Polynomial.X * G :=
          ⟨F.divX, (Polynomial.X_mul_divX_add F).symm.trans (add_comm _ _)⟩
        have hs_eq : (⟨s.1, hB_le_Du s.2⟩ : D_u.1) =
            ⟨(F.coeff 0).1, hPu (F.coeff 0).2⟩ + ⟨u.1 / x.1, hw_in_Du⟩ * ⟨(blowupChartPolyHom P x u G).1, hB_le_Du (blowupChartPolyHom P x u G).2⟩ := by
          apply Subtype.ext; dsimp only
          rw [← hF, hG, map_add, map_mul]; simp [blowupChartPolyHom]
        have hf0_mDu : (⟨(F.coeff 0).1, hPu (F.coeff 0).2⟩ : D_u.1) ∈ maximalIdeal D_u.1 := by
          have := (maximalIdeal D_u.1).sub_mem hsm
            ((maximalIdeal D_u.1).mul_mem_right
              ⟨(blowupChartPolyHom P x u G).1, hB_le_Du (blowupChartPolyHom P x u G).2⟩ hw_mDu)
          rwa [hs_eq, add_sub_cancel_right] at this
        have hf0_mP : F.coeff 0 ∈ maximalIdeal P.1 := by
          have : F.coeff 0 ∈ (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom := hf0_mDu
          rw [hDu_eq] at this
          exact (Ideal.span_singleton_le_iff_mem _).mpr (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) this
        exact (ProjModel.ClosedPt.ev_eq_zero_iff P (F.coeff 0)).mpr hf0_mP
      -- Now `blowupChartQuotHom s` has `eval 0 = P.ev (F.coeff 0) = 0`, so `s ∈ (xB, wB)`!
      have hq0 : (blowupChartQuotHom S P hmax s).eval 0 = 0 := by
        rw [← hF, blowupChartQuotHom_comp_polyHom S P hmax, ← Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.coeff_map]; exact hs0
      have hdvdX : Polynomial.X ∣ blowupChartQuotHom S P hmax s := by
        rw [← sub_zero Polynomial.X, ← Polynomial.C_0, Polynomial.dvd_iff_isRoot]; exact hq0
      obtain ⟨q, hq⟩ := hdvdX
      obtain ⟨b, hb⟩ := blowupChartQuotHom_surjective S P hmax q
      have hker : s - wB * b ∈ RingHom.ker (blowupChartQuotHom S P hmax) := by
        rw [RingHom.mem_ker, map_sub, map_mul, blowupChartQuotHom_tB S P hmax, hb, hq, sub_self]
      rw [blowupChartQuotHom_ker S P hmax, Ideal.mem_span_singleton] at hker
      obtain ⟨c, hc⟩ := hker
      have hs_rew : s = xB * c + wB * b := eq_add_of_sub_eq hc
      rw [hs_rew]
      exact (Ideal.span ({xB, wB} : Set B)).add_mem
        ((Ideal.span _).mul_mem_right c (Ideal.subset_span (Set.mem_insert _ _)))
        ((Ideal.span _).mul_mem_right b (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    rw [div_eq_mul_inv]
    exact D_u.1.mul_mem (hB_le_Du a.2) (inv_mem_of_notMem_maximalIdeal_pt (x := (⟨s.1, hB_le_Du s.2⟩ : D_u.1)) hs_not_mDu)
  -- Uniqueness of `P₀` in `Ds ∩ E`:
  have huniq : ∀ Q : S'.toProjModel.ClosedPt, (Q.onDiv Ds ∧ Q.onDiv E) ↔ Q = P₀ := by
    obtain ⟨_, P₁, hP₁_iff, _⟩ := strictTransform_param_meets_excDiv_unique S P hmax_swap D_u hPu hDu_eq
    have hEq : P₀ = P₁ := (hP₁_iff P₀).mp ⟨hP₀_Ds, hP₀_E⟩
    subst hEq; exact hP₁_iff
  -- Local equations of `E` and `Ds` at `P₀`:
  have hx₀_prime : Prime x₀ := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax₀).2.1
  have hw₀_prime : Prime w₀ :=
    (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (by rwa [Set.pair_comm] : maximalIdeal P₀.1 = Ideal.span ({w₀, x₀} : Set P₀.1))).2.1
  have hE_eq : (maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom = Ideal.span ({x₀} : Set P₀.1) := by
    have hht := primeDiv_comap_height_one S' P₀ E hP₀_E
    have hne0 : x₀ ≠ 0 := fun h0 => hx1 (congr_arg Subtype.val h0)
    have hx_in : x₀ ∈ (maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom := by
      have hord : 0 < S'.ordVal E x.1 := by
        rw [ordVal_excDiv_eq_multAt S P hx0]
        have : 1 ≤ multAt P.1 x := (multAt_pos_iff_mem_maximalIdeal hx0).mpr
          (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
        omega
      exact ((dvrOrd_pos_iff E.1 hx1).mp hord).2
    have hle : Ideal.span ({x₀} : Set P₀.1) ≤ (maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom :=
      (Ideal.span_singleton_le_iff_mem _).mpr hx_in
    have hsp_prime : (Ideal.span ({x₀} : Set P₀.1)).IsPrime := (Ideal.span_singleton_prime hne0).mpr hx₀_prime
    have hsp_ne_bot : Ideal.span ({x₀} : Set P₀.1) ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hne0
    have := hht.1
    exact (LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
      (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hht.1.ne_top) hht.2.2.1) hle).symm
  have hDs_eq : (maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom = Ideal.span ({w₀} : Set P₀.1) := by
    have hht := primeDiv_comap_height_one S' P₀ Ds hP₀_Ds
    have hne0 : w₀ ≠ 0 := fun h0 => div_ne_zero hu1 hx1 (congr_arg Subtype.val h0)
    have hw_in : w₀ ∈ (maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom := by
      have hord_Du : 0 < S.ordVal D_u (u.1 / x.1) :=
        (dvrOrd_pos_iff D_u.1 (div_ne_zero hu1 hx1)).mpr ⟨hw_in_Du, hw_mDu⟩
      have hord_Ds : 0 < S'.ordVal Ds (u.1 / x.1) := by
        rwa [ordVal_congr_subalg hDs_val]
      exact ((dvrOrd_pos_iff Ds.1 (div_ne_zero hu1 hx1)).mp hord_Ds).2
    have hle : Ideal.span ({w₀} : Set P₀.1) ≤ (maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom :=
      (Ideal.span_singleton_le_iff_mem _).mpr hw_in
    have hsp_prime : (Ideal.span ({w₀} : Set P₀.1)).IsPrime := (Ideal.span_singleton_prime hne0).mpr hw₀_prime
    have hsp_ne_bot : Ideal.span ({w₀} : Set P₀.1) ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hne0
    have := hht.1
    exact (LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
      (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hht.1.ne_top) hht.2.2.1) hle).symm
  exact ⟨P₀, hB_le, ⟨hQ, hP₀_loc⟩, hP₀_Ds, hP₀_E, hmap₀, hmax₀, huniq, hE_eq, hDs_eq⟩

/-- Result bundle for the iterated blowup chain along `C₀` starting at `P₀ ∈ D₀ ∩ C₀` until
the strict transforms of `D₀` and `C₀` separate over `P₀`. -/
structure BlowupChainData (S0 : SmoothProjSurface C K)
    (D0 C0 : S0.toProjModel.PrimeDiv) (P0 : S0.toProjModel.ClosedPt)
    (z_i : C) (x0 u0 g0 : P0.1) where
  r : ℕ
  hr_pos : 1 ≤ r
  S_prev : SmoothProjSurface C K
  hdom_prev : Dominates S_prev.toProjModel S0.toProjModel
  P_prev : S_prev.toProjModel.ClosedPt
  hP_prev_map : mapClosedPt hdom_prev P_prev = P0
  hP_prev_D : P_prev.onDiv (strictTransform S_prev S0 hdom_prev D0)
  hP_prev_C : P_prev.onDiv (strictTransform S_prev S0 hdom_prev C0)
  x_prev : P_prev.1
  u_prev : P_prev.1
  hx_prev : x_prev.1 = x0.1
  hu_prev : u_prev.1 = u0.1 / x0.1 ^ (r - 1)
  hmax_prev : maximalIdeal P_prev.1 = Ideal.span ({x_prev, u_prev} : Set P_prev.1)
  hC_prev_eq : (maximalIdeal (strictTransform S_prev S0 hdom_prev C0).1).comap
      (Subalgebra.inclusion hP_prev_C).toRingHom = Ideal.span ({u_prev} : Set P_prev.1)
  P_end : (blowupPoint S_prev P_prev).toProjModel.ClosedPt
  hP_end_C : P_end.onDiv (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
    (strictTransform S_prev S0 hdom_prev C0))
  hP_end_E : P_end.onDiv (excDiv S_prev P_prev)
  hP_end_not_D : ¬ P_end.onDiv (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
    (strictTransform S_prev S0 hdom_prev D0))
  hP_end_uniq : ∀ Q : (blowupPoint S_prev P_prev).toProjModel.ClosedPt,
    (Q.onDiv (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
      (strictTransform S_prev S0 hdom_prev C0)) ∧ Q.onDiv (excDiv S_prev P_prev)) ↔ Q = P_end
  hP_end_loc : ∃ (hQ : (Ideal.span ({(⟨x_prev.1, le_blowupChartSubalg P_prev x_prev u_prev x_prev.2⟩ : blowupChartSubalg P_prev x_prev u_prev),
      ⟨u_prev.1 / x_prev.1, div_mem_blowupChartSubalg P_prev x_prev u_prev⟩} : Set (blowupChartSubalg P_prev x_prev u_prev))).IsMaximal),
    P_end.1 = @locSubalgebra C K _ _ _ (blowupChartSubalg P_prev x_prev u_prev) _ hQ.isPrime
  hdrop_ge_all_of_m2 :
    2 ≤ multAt P_prev.1 (localEq S_prev P_prev (strictTransform S_prev S0 hdom_prev D0)) →
    (localInter S0 P0 D0 C0 : ℤ) ≤
      inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) -
      inter (blowupPoint S_prev P_prev)
        (canonicalDiv (blowupPoint S_prev P_prev) +
          Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
            (strictTransform S_prev S0 hdom_prev D0)) 1)
        (Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
          (strictTransform S_prev S0 hdom_prev D0)) 1)
  hdrop_ge_sub_one_of_tang :
    multAt P_prev.1 (localEq S_prev P_prev (strictTransform S_prev S0 hdom_prev D0)) = 1 →
    2 ≤ LocalSurface2D7000.localInterLength P_prev.1 x_prev
      (localEq S_prev P_prev (strictTransform S_prev S0 hdom_prev D0)) →
    (localInter S0 P0 D0 C0 : ℤ) ≤
      inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) -
      inter (blowupPoint S_prev P_prev)
        (canonicalDiv (blowupPoint S_prev P_prev) +
          Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
            (strictTransform S_prev S0 hdom_prev D0)) 1)
        (Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
          (strictTransform S_prev S0 hdom_prev D0)) 1) + 1
  n_r : ℕ
  hn_r_pos : 1 ≤ n_r
  hn_r_le : n_r ≤ localInter S0 P0 D0 C0 + LocalSurface2D7000.localInterLength P0.1 g0 u0
  Φ_r : blowupChartSubalg P_prev x_prev u_prev
  hΦ_val : zk C K - algebraMap C K z_i = x0.1 ^ n_r * Φ_r.1
  hordE_Φ : (blowupPoint S_prev P_prev).ordVal (excDiv S_prev P_prev) Φ_r.1 = 0
  hφ_ne0 : blowupChartQuotHom S_prev P_prev hmax_prev Φ_r ≠ 0
  hφ_deg : (blowupChartQuotHom S_prev P_prev hmax_prev Φ_r).natDegree ≤ n_r
  hφ_zero : (blowupChartQuotHom S_prev P_prev hmax_prev Φ_r).eval 0 = 0
  hDw_Φ_mem : x0.1 ^ r * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r ∈ blowupChartSubalg P_prev x_prev u_prev
  hDw_Φ_quot : blowupChartQuotHom S_prev P_prev hmax_prev ⟨x0.1 ^ r * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r, hDw_Φ_mem⟩ =
    (blowupChartQuotHom S_prev P_prev hmax_prev Φ_r).derivative
  hW_inter_ge : ∀ W0 : S0.toProjModel.PrimeDiv, W0 ≠ D0 →
    (∃ Q : (blowupPoint S_prev P_prev).toProjModel.ClosedPt, Q.onDiv (excDiv S_prev P_prev) ∧
      Q.onDiv (strictTransform (blowupPoint S_prev P_prev) S0
        ((blowupPoint_dominates S_prev P_prev).trans hdom_prev) W0)) →
    localInter S0 P0 D0 C0 ≤ localInter S0 P0 W0 D0
  hiso_off_P0 : ∀ Q : S0.toProjModel.ClosedPt, Q ≠ P0 →
    ∃ Q' : (blowupPoint S_prev P_prev).toProjModel.ClosedPt,
      Q'.1 = Q.1 ∧ mapClosedPt ((blowupPoint_dominates S_prev P_prev).trans hdom_prev) Q' = Q

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Helper: `strictTransform` composes cleanly across dominating surfaces. -/
lemma strictTransform_trans (S₂ S₁ S0 : SmoothProjSurface C K)
    (h21 : Dominates S₂.toProjModel S₁.toProjModel)
    (h10 : Dominates S₁.toProjModel S0.toProjModel)
    (D : S0.toProjModel.PrimeDiv) :
    strictTransform S₂ S₁ h21 (strictTransform S₁ S0 h10 D) =
      strictTransform S₂ S0 (h21.trans h10) D := by
  apply Subtype.ext
  rw [strictTransform_val S₂ S₁ h21, strictTransform_val S₁ S0 h10, strictTransform_val S₂ S0]

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Helper: `mapClosedPt` composes cleanly across dominating surfaces. -/
lemma mapClosedPt_trans {S₂ S₁ S0 : ProjModel C K}
    (h21 : Dominates S₂ S₁) (h10 : Dominates S₁ S0) (Q : S₂.ClosedPt) :
    mapClosedPt (h21.trans h10) Q = mapClosedPt h10 (mapClosedPt h21 Q) := by
  have hle : (mapClosedPt h10 (mapClosedPt h21 Q)).1 ≤ Q.1 :=
    (mapClosedPt_le h10 (mapClosedPt h21 Q)).trans (mapClosedPt_le h21 Q)
  exact mapClosedPt_unique (mapClosedPt_le (h21.trans h10) Q) hle

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Helper 1 for the blowup chain: divides `g_k` by `x_k ^ (multAt P_k.1 g_k)` on the blowup chart
`B = blowupChartSubalg P_k x_k u_k`, tracking `ordVal` along `E'` and `C'`, `localInterLength` drop
along `u' = u_k / x_k`, and the `blowupChartQuotHom` polynomial degree bound. -/
private lemma blowup_step_g_factor (S_k : SmoothProjSurface C K)
    (P_k : S_k.toProjModel.ClosedPt) (C_k : S_k.toProjModel.PrimeDiv) (hPk_C : P_k.onDiv C_k)
    {x_k u_k g_k : P_k.1}
    (hmax_k : maximalIdeal P_k.1 = Ideal.span ({x_k, u_k} : Set P_k.1))
    (hCk_eq : (maximalIdeal C_k.1).comap (Subalgebra.inclusion hPk_C).toRingHom = Ideal.span ({u_k} : Set P_k.1))
    (hg_k_ne0 : g_k ≠ 0) (hg_k_ord : S_k.ordVal C_k g_k.1 = 0)
    (P' : (blowupPoint S_k P_k).toProjModel.ClosedPt)
    (hB_le : blowupChartSubalg P_k x_k u_k ≤ P'.1)
    (hP'_C : P'.onDiv (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) C_k))
    (hP'_E : P'.onDiv (excDiv S_k P_k))
    (hmax' : maximalIdeal P'.1 = Ideal.span ({(⟨x_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k x_k.2)⟩ : P'.1),
      ⟨u_k.1 / x_k.1, hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩} : Set P'.1))
    (hP'_uniq : ∀ Q : (blowupPoint S_k P_k).toProjModel.ClosedPt,
      (Q.onDiv (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) C_k) ∧
        Q.onDiv (excDiv S_k P_k)) ↔ Q = P')
    (hC'_eq : (maximalIdeal (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) C_k).1).comap
      (Subalgebra.inclusion hP'_C).toRingHom =
        Ideal.span ({(⟨u_k.1 / x_k.1, hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩ : P'.1)} : Set P'.1)) :
    let S' := blowupPoint S_k P_k
    let hdom_step := blowupPoint_dominates S_k P_k
    let C' := strictTransform S' S_k hdom_step C_k
    let E' := excDiv S_k P_k
    let B := blowupChartSubalg P_k x_k u_k
    let c_k := multAt P_k.1 g_k
    ∃ hg'_mem_B : g_k.1 / x_k.1 ^ c_k ∈ B,
      S'.ordVal E' (g_k.1 / x_k.1 ^ c_k) = 0 ∧
      S'.ordVal C' (g_k.1 / x_k.1 ^ c_k) = 0 ∧
      c_k + LocalSurface2D7000.localInterLength P'.1
          ⟨g_k.1 / x_k.1 ^ c_k, hB_le hg'_mem_B⟩
          ⟨u_k.1 / x_k.1, hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩ =
        LocalSurface2D7000.localInterLength P_k.1 g_k u_k ∧
      (blowupChartQuotHom S_k P_k hmax_k ⟨g_k.1 / x_k.1 ^ c_k, hg'_mem_B⟩).natDegree ≤ c_k := by
  dsimp only
  let S' := blowupPoint S_k P_k
  let hdom_step := blowupPoint_dominates S_k P_k
  let C' := strictTransform S' S_k hdom_step C_k
  let E' := excDiv S_k P_k
  let B := blowupChartSubalg P_k x_k u_k
  let c_k := multAt P_k.1 g_k
  let x' : P'.1 := ⟨x_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k x_k.2)⟩
  let u' : P'.1 := ⟨u_k.1 / x_k.1, hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩
  have hx_k0 : x_k ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_k).1
  have hx_k1 : x_k.1 ≠ 0 := fun h => hx_k0 (Subtype.ext h)
  have hu_k0 : u_k ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
    (by rw [hmax_k, Set.pair_comm])).1
  have hu_k1 : u_k.1 ≠ 0 := fun h => hu_k0 (Subtype.ext h)
  have hg_k1 : g_k.1 ≠ 0 := fun h => hg_k_ne0 (Subtype.ext h)
  have hgk_in_span : g_k ∈ Ideal.span ({x_k, u_k} : Set P_k.1) ^ c_k := hmax_k ▸ mem_pow_multAt hg_k_ne0
  obtain ⟨a_hom, ha_hom⟩ := (mem_pow_span_pair_iff_exists_homog x_k u_k c_k g_k).mp hgk_in_span
  have hdiv_eq : g_k.1 / x_k.1 ^ c_k = ∑ j : Fin (c_k + 1), (a_hom j).1 * (u_k.1 / x_k.1) ^ (j : ℕ) := by
    have hcoe : g_k.1 = ∑ j : Fin (c_k + 1), (a_hom j).1 * x_k.1 ^ (c_k - (j : ℕ)) * u_k.1 ^ (j : ℕ) := by
      have h1 := congr_arg (Subalgebra.val P_k.1) ha_hom
      rw [map_sum] at h1
      exact h1.trans (Finset.sum_congr rfl fun j _ => rfl)
    rw [hcoe, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← div_eq_mul_inv]
    have hj : (j : ℕ) ≤ c_k := Nat.lt_succ_iff.mp j.2
    have hpow_sp : x_k.1 ^ c_k = x_k.1 ^ (c_k - (j : ℕ)) * x_k.1 ^ (j : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [div_pow, hpow_sp]; field_simp [pow_ne_zero _ hx_k1]
  have hg'_mem_B : g_k.1 / x_k.1 ^ c_k ∈ B := by
    rw [hdiv_eq]
    exact B.sum_mem fun j _ => B.mul_mem (le_blowupChartSubalg P_k x_k u_k (a_hom j).2)
      (pow_mem (div_mem_blowupChartSubalg P_k x_k u_k) (j : ℕ))
  let g'B : B := ⟨g_k.1 / x_k.1 ^ c_k, hg'_mem_B⟩
  let g' : P'.1 := ⟨g_k.1 / x_k.1 ^ c_k, hB_le hg'_mem_B⟩
  have hg'_ord_E : S'.ordVal E' g'.1 = 0 := by
    have hord_x : S'.ordVal E' x_k.1 = 1 := by
      rw [ordVal_excDiv_eq_multAt S_k P_k hx_k0]
      exact_mod_cast (param_left_multAt_one hmax_k).2
    have hord_g : S'.ordVal E' g_k.1 = (c_k : ℤ) := ordVal_excDiv_eq_multAt S_k P_k hg_k_ne0
    change S'.ordVal E' (g_k.1 / x_k.1 ^ c_k) = 0
    rw [ordVal_div S' E' hg_k1 (pow_ne_zero c_k hx_k1),
      ordVal_pow S' E' hx_k1, hord_g, hord_x, mul_one, sub_self]
  have hg'_ord_C : S'.ordVal C' g'.1 = 0 := by
    have hx_ordC : S_k.ordVal C_k x_k.1 = 0 := by
      have hx_nn : 0 ≤ S_k.ordVal C_k x_k.1 := (dvrOrd_nonneg_iff C_k.1 hx_k1).mpr (hPk_C x_k.2)
      by_contra hne0
      have hpos : 0 < S_k.ordVal C_k x_k.1 := by omega
      have hm : x_k ∈ (maximalIdeal C_k.1).comap (Subalgebra.inclusion hPk_C).toRingHom :=
        ((dvrOrd_pos_iff C_k.1 hx_k1).mp hpos).2
      rw [hCk_eq] at hm
      exact (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
        (by rw [hmax_k, Set.pair_comm])).2.2.1 hm
    rw [ordVal_congr_subalg (strictTransform_val S' S_k hdom_step C_k)]
    change S_k.ordVal C_k (g_k.1 / x_k.1 ^ c_k) = 0
    rw [ordVal_div S_k C_k hg_k1 (pow_ne_zero c_k hx_k1),
      ordVal_pow S_k C_k hx_k1, hg_k_ord, hx_ordC, mul_zero, sub_zero]
  have hlen_eq : c_k + LocalSurface2D7000.localInterLength P'.1 g' u' =
      LocalSurface2D7000.localInterLength P_k.1 g_k u_k := by
    have hblow := sum_localInterLength_blowupPoint S_k P_k C_k hPk_C hg_k_ne0 hg_k_ord
    dsimp only at hblow
    let overC := (finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).toFinset
    have hP'_mem : P' ∈ overC :=
      (finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).mem_toFinset.mpr ⟨hP'_C, hP'_E⟩
    have hsum_one : ∑ Q ∈ overC.attach,
        (LocalSurface2D7000.localInterLength Q.1.1
          ⟨g_k.1, (mapClosedPt_eq_of_onDiv_excDiv S_k P_k Q.1
            ((finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).mem_toFinset.mp Q.2).2 ▸
              mapClosedPt_le hdom_step Q.1) g_k.2⟩
          (localEq S' Q.1 C') : ℤ) =
        (LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩
          (localEq S' P' C') : ℤ) := by
      rw [Finset.sum_eq_single ⟨P', hP'_mem⟩]
      · intro Q _ hQP
        exfalso; apply hQP; apply Subtype.ext
        exact (hP'_uniq Q.1).mp ((finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).mem_toFinset.mp Q.2)
      · intro hnot; exact absurd (Finset.mem_attach overC ⟨P', hP'_mem⟩) hnot
    rw [hsum_one] at hblow
    have hass_k : Associated (localEq S_k P_k C_k) u_k :=
      Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S_k P_k C_k hPk_C).symm.trans hCk_eq)
    have hass' : Associated (localEq S' P' C') u' :=
      Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S' P' C' hP'_C).symm.trans hC'_eq)
    have hlen_k : LocalSurface2D7000.localInterLength P_k.1 g_k (localEq S_k P_k C_k) =
        LocalSurface2D7000.localInterLength P_k.1 g_k u_k := by
      rw [LocalSurface2D7000.localInterLength_comm, localInterLength_of_associated g_k hass_k,
        LocalSurface2D7000.localInterLength_comm]
    have hlen' : LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩
        (localEq S' P' C') =
        LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩ u' := by
      rw [LocalSurface2D7000.localInterLength_comm, localInterLength_of_associated _ hass',
        LocalSurface2D7000.localInterLength_comm]
    rw [hlen_k, hlen'] at hblow
    have hx'_ne0 : x' ≠ 0 := fun h => hx_k1 (congr_arg Subtype.val h)
    have hu'_ne0 : u' ≠ 0 := fun h => div_ne_zero hu_k1 hx_k1 (congr_arg Subtype.val h)
    have hg'_ne0 : g' ≠ 0 := fun h =>
      hg_k1 ((div_eq_zero_iff.mp (congr_arg Subtype.val h : g_k.1 / x_k.1 ^ c_k = 0)).resolve_right
        (pow_ne_zero c_k hx_k1))
    have hmul_P' : (⟨g_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩ : P'.1) = x' ^ c_k * g' := by
      apply Subtype.ext; push_cast
      change g_k.1 = x_k.1 ^ c_k * (g_k.1 / x_k.1 ^ c_k)
      rw [mul_div_cancel₀ _ (pow_ne_zero c_k hx_k1)]
    have hcop_x' : ∀ (p : Ideal P'.1) [p.IsPrime], p.height = 1 → ¬ (x' ∈ p ∧ u' ∈ p) := by
      intro p hp hht ⟨hx_p, hu_p⟩
      have hle : maximalIdeal P'.1 ≤ p := by
        rw [hmax', Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨hx_p, hu_p⟩
      have heq : p = maximalIdeal P'.1 := le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top) hle
      exact ((IsSmoothLocal2D.height_eq_one_iff p).mp hht).2 heq
    have hcop_g' : ∀ (p : Ideal P'.1) [p.IsPrime], p.height = 1 → ¬ (g' ∈ p ∧ u' ∈ p) := by
      intro p hp hht ⟨hg_p, hu_p⟩
      have hu'_p : localEq S' P' C' ∈ p := by
        obtain ⟨v, hv⟩ := hass'.symm
        rw [← hv]; exact p.mul_mem_right _ hu_p
      exact coprime_localEq_of_ordVal_zero S' C' hP'_C hg'_ne0 hg'_ord_C p hht ⟨hg_p, hu'_p⟩
    have hlen_xu : LocalSurface2D7000.localInterLength P'.1 x' u' = 1 :=
      LocalSurface2D7000.localInterLength_params hmax'
    have hlen_xpow : ∀ m : ℕ, LocalSurface2D7000.localInterLength P'.1 (x' ^ m) u' = m := by
      intro m
      induction m with
      | zero => rw [pow_zero]; exact LocalSurface2D7000.localInterLength_unit_left P'.1 isUnit_one u'
      | succ m ihm =>
        rw [pow_succ, LocalSurface2D7000.localInterLength_mul_left
          (pow_ne_zero m hx'_ne0) hx'_ne0 hu'_ne0
          (fun p hp hht ⟨hxm, hu_p⟩ => hcop_x' p hht ⟨hp.mem_of_pow_mem m hxm, hu_p⟩) hcop_x',
          ihm, hlen_xu]
    have hmul_len : LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩ u' =
        c_k + LocalSurface2D7000.localInterLength P'.1 g' u' := by
      rw [hmul_P', LocalSurface2D7000.localInterLength_mul_left
        (pow_ne_zero c_k hx'_ne0) hg'_ne0 hu'_ne0
        (fun p hp hht ⟨hxm, hu_p⟩ => hcop_x' p hht ⟨hp.mem_of_pow_mem c_k hxm, hu_p⟩) hcop_g',
        hlen_xpow c_k]
    rw [hmul_len] at hblow; omega
  have hdeg_g' : (blowupChartQuotHom S_k P_k hmax_k g'B).natDegree ≤ c_k := by
    have hg'B_sum : g'B = ∑ j : Fin (c_k + 1),
        (⟨(a_hom j).1, le_blowupChartSubalg P_k x_k u_k (a_hom j).2⟩ : B) *
        (⟨u_k.1 / x_k.1, div_mem_blowupChartSubalg P_k x_k u_k⟩ : B) ^ (j : ℕ) := by
      apply Subtype.ext
      change g_k.1 / x_k.1 ^ c_k = (Subalgebra.val B) (∑ j : Fin (c_k + 1), _)
      rw [map_sum, hdiv_eq]
      exact Finset.sum_congr rfl fun j _ => rfl
    rw [hg'B_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    rw [map_mul, map_pow, blowupChartQuotHom_of_mem_P S_k P_k hmax_k (a_hom j),
      blowupChartQuotHom_tB S_k P_k hmax_k]
    exact (Polynomial.natDegree_C_mul_X_pow_le (P_k.ev (a_hom j)) (j : ℕ)).trans (Nat.lt_succ_iff.mp j.2)
  exact ⟨hg'_mem_B, hg'_ord_E, hg'_ord_C, hlen_eq, hdeg_g'⟩

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Helper 2 for the blowup chain: on the blowup `S' = blowupPoint S_k P_k`, at a point `P' ∈ E' ∩ D'`
where `E'` has local equation `x'` in regular parameters `(x', u')`, both `multAt P' (localEq D')`
and `localInterLength P' x' (localEq D')` are bounded by `multAt P_k (localEq D_k)`. -/
private lemma blowup_step_mult_and_tang_le (S_k : SmoothProjSurface C K)
    (P_k : S_k.toProjModel.ClosedPt) (D_k : S_k.toProjModel.PrimeDiv)
    (P' : (blowupPoint S_k P_k).toProjModel.ClosedPt)
    (hP'_E : P'.onDiv (excDiv S_k P_k))
    (hP'_D : P'.onDiv (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) D_k))
    {x' u' : P'.1} (hmax' : maximalIdeal P'.1 = Ideal.span ({x', u'} : Set P'.1))
    (hE'_eq : (maximalIdeal (excDiv S_k P_k).1).comap (Subalgebra.inclusion hP'_E).toRingHom =
      Ideal.span ({x'} : Set P'.1)) :
    let S' := blowupPoint S_k P_k
    let D' := strictTransform S' S_k (blowupPoint_dominates S_k P_k) D_k
    let m_k := multAt P_k.1 (localEq S_k P_k D_k)
    multAt P'.1 (localEq S' P' D') ≤ m_k ∧
      LocalSurface2D7000.localInterLength P'.1 x' (localEq S' P' D') ≤ m_k := by
  dsimp only
  let S' := blowupPoint S_k P_k
  let D' := strictTransform S' S_k (blowupPoint_dominates S_k P_k) D_k
  let E' := excDiv S_k P_k
  let m_k := multAt P_k.1 (localEq S_k P_k D_k)
  have hE'D'_inter : inter S' (Finsupp.single E' 1) (Finsupp.single D' 1) = (m_k : ℤ) := by
    have hpb := blowupPoint_pullback_prime S_k P_k D_k
    have hD'eq : Finsupp.single D' 1 =
        pullbackDiv S' S_k (Finsupp.single D_k 1) - (m_k : ℤ) • Finsupp.single E' 1 := by
      rw [hpb]; abel
    rw [hD'eq, map_sub, map_smul, inter_comm S' (Finsupp.single E' 1),
      inter_pullback_excDiv S_k P_k, inter_excDiv_self S_k P_k]
    simp
  have hloc_le : (localInter S' P' E' D' : ℤ) ≤ inter S' (Finsupp.single E' 1) (Finsupp.single D' 1) := by
    rw [inter_single_single, one_mul, one_mul, primeInter_of_ne S' (strictTransform_ne_excDiv S_k P_k D_k).symm]
    unfold primeInterDistinct
    rw [dite_eq_right (strictTransform_ne_excDiv S_k P_k D_k).symm, Nat.cast_sum]
    have hle_nat := Finset.single_le_sum (f := fun Q => localInter S' Q E' D')
      (fun _ _ => Nat.zero_le _)
      ((finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k D_k).symm).mem_toFinset.mpr ⟨hP'_E, hP'_D⟩)
    exact_mod_cast hle_nat
  have hlen_ge : multAt P'.1 (localEq S' P' D') ≤ localInter S' P' E' D' := by
    have hmultE' : multAt P'.1 (localEq S' P' E') = 1 :=
      (strictTransform_param_meets_excDiv_unique S' P' hmax' E' hP'_E hE'_eq).1
    have hdropED := sum_localInter_strictTransform_over_pt S' P'
      (strictTransform_ne_excDiv S_k P_k D_k).symm
    dsimp only [E', D', S'] at hdropED hmultE' ⊢
    rw [hmultE', one_mul] at hdropED; omega
  have hassE : Associated (localEq S' P' E') x' :=
    Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S' P' E' hP'_E).symm.trans hE'_eq)
  have hlen_eq : LocalSurface2D7000.localInterLength P'.1 x' (localEq S' P' D') = localInter S' P' E' D' := by
    unfold localInter; rw [localInterLength_of_associated _ hassE]
  exact ⟨by dsimp only [S', D', m_k] at hlen_ge hloc_le hE'D'_inter ⊢; omega,
    by dsimp only [S', D', m_k] at hlen_eq hloc_le hE'D'_inter ⊢; omega⟩

/-- **Iterated Blowup Chain Along an Unramified Rational Lift**:
Starting at `P₀ ∈ D₀ ∩ C₀` (`D₀ ≠ C₀`), repeatedly blows up the unique point of `C_k ∩ E_k`
until `D_r` separates from `C_r` above `P₀`, producing `BlowupChainData`. -/
theorem exists_blowup_chain_along_ratLiftGraph (S0 : SmoothProjSurface C K)
    {D0 C0 : S0.toProjModel.PrimeDiv} (hDC0 : D0 ≠ C0)
    (P0 : S0.toProjModel.ClosedPt) (hPD0 : P0.onDiv D0) (hPC0 : P0.onDiv C0)
    {z_i : C} {x0 u0 g0 : P0.1}
    (hmax0 : maximalIdeal P0.1 = Ideal.span ({x0, u0} : Set P0.1))
    (hC0_eq : (maximalIdeal C0.1).comap (Subalgebra.inclusion hPC0).toRingHom = Ideal.span ({u0} : Set P0.1))
    (hzk_eq : zk C K - algebraMap C K z_i = u0.1 * g0.1)
    (hg0_ord : S0.ordVal C0 g0.1 = 0)
    (hderZ_x0 : derZ C K x0.1 = 0) (hderZ_u0 : derZ C K u0.1 ≠ 0)
    (hDu0_mem : ∀ a : P0.1, derZ C K a.1 / derZ C K u0.1 ∈ P0.1) :
    Nonempty (BlowupChainData S0 D0 C0 P0 z_i x0 u0 g0) := by
  have hx0_ne0 : x0 ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax0).1
  have hx01 : x0.1 ≠ 0 := fun h => hx0_ne0 (Subtype.ext h)
  have hmax0_swap : maximalIdeal P0.1 = Ideal.span ({u0, x0} : Set P0.1) := by rw [hmax0, Set.pair_comm]
  have hu0_ne0 : u0 ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax0_swap).1
  have hu01 : u0.1 ≠ 0 := fun h => hu0_ne0 (Subtype.ext h)
  have hg0_ne0 : g0 ≠ 0 := fun h0 =>
    zk_sub_const_ne_zero z_i (by rw [hzk_eq, show g0.1 = 0 from congr_arg Subtype.val h0, mul_zero])
  have hg01 : g0.1 ≠ 0 := fun h => hg0_ne0 (Subtype.ext h)
  -- `localInterLength P0.1 g0 u0 = localInterLength P0.1 g0 (localEq S0 P0 C0)`:
  have hlen_g0_u0 : LocalSurface2D7000.localInterLength P0.1 g0 (localEq S0 P0 C0) =
      LocalSurface2D7000.localInterLength P0.1 g0 u0 := by
    have hass : Associated (localEq S0 P0 C0) u0 :=
      Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S0 P0 C0 hPC0).symm.trans hC0_eq)
    rw [LocalSurface2D7000.localInterLength_comm, localInterLength_of_associated g0 hass,
      LocalSurface2D7000.localInterLength_comm]
  -- Define `Du := (derZ u0)⁻¹ • derZ C K`:
  let Du : Derivation C K K := (derZ C K u0.1)⁻¹ • derZ C K
  have hDu_apply : ∀ y : K, Du y = derZ C K y / derZ C K u0.1 := fun y => by
    dsimp only [Du]; rw [smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hDu_x0 : Du x0.1 = 0 := by rw [hDu_apply, hderZ_x0, zero_div]
  have hDu_u0 : Du u0.1 = 1 := by rw [hDu_apply, div_self hderZ_u0]
  have hDu_P0 : ∀ a : P0.1, Du a.1 ∈ P0.1 := fun a => by rw [hDu_apply]; exact hDu0_mem a
  -- Strong induction on `N := localInter S_k P_k D_k C_k`!
  suffices ∀ (N : ℕ) (k : ℕ) (S_k : SmoothProjSurface C K) (hdom_k : Dominates S_k.toProjModel S0.toProjModel)
      (P_k : S_k.toProjModel.ClosedPt) (hPk_map : mapClosedPt hdom_k P_k = P0)
      (hPk_D : P_k.onDiv (strictTransform S_k S0 hdom_k D0))
      (hPk_C : P_k.onDiv (strictTransform S_k S0 hdom_k C0))
      (x_k u_k g_k : P_k.1) (hx_k : x_k.1 = x0.1) (hu_k : u_k.1 = u0.1 / x0.1 ^ k)
      (hmax_k : maximalIdeal P_k.1 = Ideal.span ({x_k, u_k} : Set P_k.1))
      (hCk_eq : (maximalIdeal (strictTransform S_k S0 hdom_k C0).1).comap
        (Subalgebra.inclusion hPk_C).toRingHom = Ideal.span ({u_k} : Set P_k.1))
      (c_sum : ℕ) (hzk_k : zk C K - algebraMap C K z_i = x0.1 ^ (k + c_sum) * (u_k.1 * g_k.1))
      (hg_k_ord : S_k.ordVal (strictTransform S_k S0 hdom_k C0) g_k.1 = 0)
      (hcsum_le : c_sum + LocalSurface2D7000.localInterLength P_k.1 g_k u_k =
        LocalSurface2D7000.localInterLength P0.1 g0 u0)
      (hDu_k : ∀ a : P_k.1, x0.1 ^ k * Du a.1 ∈ P_k.1)
      (I_k : ℕ) (hI_eq : I_k + localInter S_k P_k (strictTransform S_k S0 hdom_k D0)
        (strictTransform S_k S0 hdom_k C0) = localInter S0 P0 D0 C0)
      (hI_le_k : k ≤ I_k)
      (hprev_inv : (k = 0 ∧ I_k = 0 ∧
          inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) =
            inter S_k (canonicalDiv S_k + Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)
              (Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)) ∨
        ∃ m_last : ℕ, 1 ≤ m_last ∧
          multAt P_k.1 (localEq S_k P_k (strictTransform S_k S0 hdom_k D0)) ≤ m_last ∧
          LocalSurface2D7000.localInterLength P_k.1 x_k
            (localEq S_k P_k (strictTransform S_k S0 hdom_k D0)) ≤ m_last ∧
          (2 ≤ m_last → (I_k : ℤ) ≤
            inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) -
            inter S_k (canonicalDiv S_k + Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)
              (Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)))
      (hW_ge : ∀ W0 : S0.toProjModel.PrimeDiv, W0 ≠ D0 →
        P_k.onDiv (strictTransform S_k S0 hdom_k W0) →
        I_k + localInter S_k P_k (strictTransform S_k S0 hdom_k W0)
          (strictTransform S_k S0 hdom_k D0) ≤ localInter S0 P0 W0 D0)
      (hiso_k : ∀ Q : S0.toProjModel.ClosedPt, Q ≠ P0 →
        ∃ Q' : S_k.toProjModel.ClosedPt, Q'.1 = Q.1 ∧ mapClosedPt hdom_k Q' = Q)
      (hN : localInter S_k P_k (strictTransform S_k S0 hdom_k D0) (strictTransform S_k S0 hdom_k C0) ≤ N),
      Nonempty (BlowupChainData S0 D0 C0 P0 z_i x0 u0 g0) by
    have hdom0 : Dominates S0.toProjModel S0.toProjModel := Dominates.refl _
    have hD0_st : strictTransform S0 S0 hdom0 D0 = D0 := Subtype.ext (strictTransform_val S0 S0 hdom0 D0)
    have hC0_st : strictTransform S0 S0 hdom0 C0 = C0 := Subtype.ext (strictTransform_val S0 S0 hdom0 C0)
    have hmap_refl : ∀ Q : S0.toProjModel.ClosedPt, mapClosedPt hdom0 Q = Q := fun Q =>
      mapClosedPt_unique (mapClosedPt_le hdom0 Q) le_rfl
    have hC0_eq_st : (maximalIdeal (strictTransform S0 S0 hdom0 C0).1).comap
        (Subalgebra.inclusion (hC0_st.symm ▸ hPC0)).toRingHom = Ideal.span ({u0} : Set P0.1) := by
      have hgen : ∀ (C' : S0.toProjModel.PrimeDiv) (hEq : C' = C0) (hP' : P0.onDiv C'),
          (maximalIdeal C'.1).comap (Subalgebra.inclusion hP').toRingHom = Ideal.span ({u0} : Set P0.1) := by
        rintro _ rfl _; exact hC0_eq
      exact hgen _ hC0_st _
    exact this (localInter S0 P0 D0 C0) 0 S0 hdom0 P0 (hmap_refl P0)
      (hD0_st.symm ▸ hPD0) (hC0_st.symm ▸ hPC0) x0 u0 g0 rfl (by simp) hmax0
      hC0_eq_st 0 (by simp [hzk_eq])
      (by rw [hC0_st]; exact hg0_ord) (by simp) (fun a => by simp [hDu_P0 a])
      0 (by rw [hD0_st, hC0_st, zero_add]) le_rfl
      (Or.inl ⟨rfl, rfl, by rw [hD0_st]⟩)
      (fun W0 _ _ => by
        have hW0_st : strictTransform S0 S0 hdom0 W0 = W0 := Subtype.ext (strictTransform_val S0 S0 hdom0 W0)
        rw [zero_add, hW0_st, hD0_st])
      (fun Q _ => ⟨Q, rfl, hmap_refl Q⟩) (by rw [hD0_st, hC0_st])
  intro N
  induction N with
  | zero =>
    intro k S_k hdom_k P_k _ hPk_D hPk_C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN0
    -- Impossible since `P_k ∈ D_k ∩ C_k` forces `1 ≤ localInter S_k P_k D_k C_k`!
    exfalso
    have hDC_k : strictTransform S_k S0 hdom_k D0 ≠ strictTransform S_k S0 hdom_k C0 :=
      fun h => hDC0 (strictTransform_injective S_k S0 hdom_k h)
    have hpos : 0 < localInter S_k P_k (strictTransform S_k S0 hdom_k D0) (strictTransform S_k S0 hdom_k C0) :=
      (localInter_pos_iff S_k P_k hDC_k).mpr ⟨hPk_D, hPk_C⟩
    omega
  | succ N ih =>
    intro k S_k hdom_k P_k hPk_map hPk_D hPk_C x_k u_k g_k hx_k hu_k hmax_k hCk_eq
      c_sum hzk_k hg_k_ord hcsum_le hDu_k I_k hI_eq hI_le_k hprev_inv hW_ge hiso_k hN
    let D_k := strictTransform S_k S0 hdom_k D0
    let C_k := strictTransform S_k S0 hdom_k C0
    have hDC_k : D_k ≠ C_k := fun h => hDC0 (strictTransform_injective S_k S0 hdom_k h)
    let S' := blowupPoint S_k P_k
    let hdom_step := blowupPoint_dominates S_k P_k
    let hdom' := hdom_step.trans hdom_k
    let D' := strictTransform S' S_k hdom_step D_k
    let C' := strictTransform S' S_k hdom_step C_k
    let E' := excDiv S_k P_k
    have hD'_tr : D' = strictTransform S' S0 hdom' D0 := strictTransform_trans S' S_k S0 hdom_step hdom_k D0
    have hC'_tr : C' = strictTransform S' S0 hdom' C0 := strictTransform_trans S' S_k S0 hdom_step hdom_k C0
    -- Construct `P'` = `(x = 0, u_k / x = 0)` on `S'`:
    obtain ⟨P', hB_le, hP'_loc, hP'_C, hP'_E, hP'_map_k, hmax', hP'_uniq, hE'_eq, hC'_eq⟩ :=
      blowup_param_zero_pt_spec S_k P_k hmax_k C_k hPk_C hCk_eq
    let B := blowupChartSubalg P_k x_k u_k
    let x' : P'.1 := ⟨x_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k x_k.2)⟩
    let u' : P'.1 := ⟨u_k.1 / x_k.1, hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩
    have hx'_eq : x'.1 = x0.1 := hx_k
    have hu'_eq : u'.1 = u0.1 / x0.1 ^ (k + 1) := by
      change u_k.1 / x_k.1 = u0.1 / x0.1 ^ (k + 1)
      rw [hu_k, hx_k, div_div, pow_succ]
    have hP'_map : mapClosedPt hdom' P' = P0 := by
      rw [mapClosedPt_trans hdom_step hdom_k P', hP'_map_k, hPk_map]
    -- Compute `m_k = multAt P_k.1 (localEq S_k P_k D_k)` and `localInter` drop along `C_k`:
    let m_k : ℕ := multAt P_k.1 (localEq S_k P_k D_k)
    have hm_k_pos : 1 ≤ m_k := (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_k P_k D_k)).mpr
      (IsLocalRing.le_maximalIdeal
        (localEq_span_of_onDiv S_k P_k D_k hPk_D ▸ (primeDiv_comap_height_one S_k P_k D_k hPk_D).1).ne_top
        (Ideal.subset_span rfl))
    have hmult_Ck : multAt P_k.1 (localEq S_k P_k C_k) = 1 :=
      (strictTransform_param_meets_excDiv_unique S_k P_k (by rw [hmax_k, Set.pair_comm]) C_k hPk_C hCk_eq).1
    have hDC_drop : localInter S_k P_k D_k C_k = m_k + localInter S' P' D' C' := by
      have hsum := sum_localInter_strictTransform_over_pt S_k P_k hDC_k
      dsimp only at hsum
      rw [hmult_Ck, mul_one] at hsum
      have hterm : ∑ Q ∈ ((finite_common_closedPt S' (fun h => hDC_k (strictTransform_injective S' S_k hdom_step h))).toFinset).filter
          (fun Q => Q.onDiv E'), localInter S' Q D' C' = localInter S' P' D' C' := by
        by_cases hP'D : P'.onDiv D'
        · rw [Finset.sum_eq_single P']
          · intro Q hQ hQP'
            obtain ⟨hQDC, hQE⟩ := Finset.mem_filter.mp hQ
            obtain ⟨_, hQC⟩ :=
              (finite_common_closedPt S' (fun h => hDC_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mp hQDC
            exact absurd ((hP'_uniq Q).mp ⟨hQC, hQE⟩) hQP'
          · intro hnot
            exfalso; apply hnot
            exact Finset.mem_filter.mpr
              ⟨(finite_common_closedPt S' (fun h => hDC_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mpr
                ⟨hP'D, hP'_C⟩, hP'_E⟩
        · rw [localInter_eq_zero_of_not_onDiv_left S' P' hP'D, Finset.sum_eq_zero]
          intro Q hQ
          obtain ⟨hQDC, hQE⟩ := Finset.mem_filter.mp hQ
          obtain ⟨hQD, hQC⟩ :=
            (finite_common_closedPt S' (fun h => hDC_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mp hQDC
          have hQP' : Q = P' := (hP'_uniq Q).mp ⟨hQC, hQE⟩
          exact absurd (hQP' ▸ hQD) hP'D
      rw [hterm] at hsum; omega
    -- Compute `adjunction` drop:
    have hadj_drop :
        inter S_k (canonicalDiv S_k + Finsupp.single D_k 1) (Finsupp.single D_k 1) =
          inter S' (canonicalDiv S' + Finsupp.single D' 1) (Finsupp.single D' 1) +
            (m_k : ℤ) * ((m_k : ℤ) - 1) :=
      blowup_adjunction_drop S_k P_k D_k
    -- Compute `g' = g_k / x_k^{c_k} ∈ B ≤ P'.1` via `blowup_step_g_factor`:
    have hg_k_ne0 : g_k ≠ 0 := fun h0 =>
      zk_sub_const_ne_zero z_i (by rw [hzk_k, show g_k.1 = 0 from congr_arg Subtype.val h0, mul_zero, mul_zero])
    have hg_k1 : g_k.1 ≠ 0 := fun h => hg_k_ne0 (Subtype.ext h)
    let c_k : ℕ := multAt P_k.1 g_k
    obtain ⟨hg'_mem_B, hg'_ord_E, hg'_ord_C, hlen_step, hdeg_g'⟩ :=
      blowup_step_g_factor S_k P_k C_k hPk_C hmax_k hCk_eq hg_k_ne0 hg_k_ord P' hB_le hP'_C hP'_E hmax' hP'_uniq hC'_eq
    let g'B : B := ⟨g_k.1 / x_k.1 ^ c_k, hg'_mem_B⟩
    let g' : P'.1 := ⟨g_k.1 / x_k.1 ^ c_k, hB_le hg'_mem_B⟩
    have hzk' : zk C K - algebraMap C K z_i = x0.1 ^ (k + 1 + (c_sum + c_k)) * (u'.1 * g'.1) := by
      rw [hzk_k]; change _ = x0.1 ^ (k + 1 + (c_sum + c_k)) * ((u_k.1 / x_k.1) * (g_k.1 / x_k.1 ^ c_k))
      rw [hx_k]
      have hexp : k + 1 + (c_sum + c_k) = (k + c_sum) + (1 + c_k) := by omega
      have hpow : x0.1 ^ (k + 1 + (c_sum + c_k)) = x0.1 ^ (k + c_sum) * (x0.1 * x0.1 ^ c_k) := by
        rw [hexp, pow_add, pow_add x0.1 1 c_k, pow_one]
      rw [hpow]
      field_simp [hx01, pow_ne_zero c_k hx01]
    have hcsum'_le : (c_sum + c_k) + LocalSurface2D7000.localInterLength P'.1 g' u' =
        LocalSurface2D7000.localInterLength P0.1 g0 u0 := by
      dsimp only [g', u', c_k] at hlen_step ⊢; omega
    -- Show `D_{k+1} := x0^(k+1) • Du` maps `P_k.1` into `x_k * P_k.1` and sends `u_k / x_k ↦ 1`!
    let D_next : Derivation C K K := (x0.1 ^ (k + 1)) • Du
    have hDnext_P : ∀ a : P_k.1, ∃ b : P_k.1, D_next a.1 = x_k.1 * b.1 := fun a => by
      refine ⟨⟨x0.1 ^ k * Du a.1, hDu_k a⟩, ?_⟩
      dsimp only [D_next]; rw [smul_apply, smul_eq_mul, hx_k, pow_succ']; ring
    have hDnext_w : D_next (u_k.1 / x_k.1) = 1 := by
      dsimp only [D_next]; rw [smul_apply, smul_eq_mul, hu_k, hx_k, div_div, ← pow_succ]
      rw [div_eq_mul_inv, Du.leibniz, Derivation.leibniz_inv, Du.leibniz_pow, hDu_x0, hDu_u0]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_zero]
      field_simp [pow_ne_zero (k + 1) hx01]; simp
    have hDnext_B_and_quot := blowupChartQuotHom_der_eq_derivative S_k P_k hmax_k D_next hDnext_P hDnext_w
    have hDu_next : ∀ a : P'.1, x0.1 ^ (k + 1) * Du a.1 ∈ P'.1 := fun a => by
      obtain ⟨hQ, hloc⟩ := hP'_loc
      have := hQ.isPrime
      have ha_loc : a.1 ∈ @locSubalgebra C K _ _ _ (blowupChartSubalg P_k x_k u_k) _ hQ.isPrime :=
        (Set.ext_iff.mp (congr_arg SetLike.coe hloc) a.1).mp a.2
      have hmem := der_mem_locSubalgebra_of_mem D_next hDnext_B_and_quot.1 ⟨a.1, ha_loc⟩
      have heq : D_next a.1 = x0.1 ^ (k + 1) * Du a.1 := by
        dsimp only [D_next]; rw [smul_apply, smul_eq_mul]
      exact (Set.ext_iff.mp (congr_arg SetLike.coe hloc) (x0.1 ^ (k + 1) * Du a.1)).mpr (heq ▸ hmem)
    -- Show `hiso'` off `P0`:
    have hiso' : ∀ Q : S0.toProjModel.ClosedPt, Q ≠ P0 →
        ∃ Q' : S'.toProjModel.ClosedPt, Q'.1 = Q.1 ∧ mapClosedPt hdom' Q' = Q := by
      intro Q hQne
      obtain ⟨Qk, hQk_eq, hQk_map⟩ := hiso_k Q hQne
      have hQk_ne : Qk ≠ P_k := fun h => hQne (hQk_map.symm.trans (h ▸ hPk_map))
      obtain ⟨Q', hQ'_eq⟩ := (blowupPoint_iso_off_pt S_k P_k Qk hQk_ne).2
      refine ⟨Q', hQ'_eq.trans hQk_eq, ?_⟩
      rw [mapClosedPt_trans hdom_step hdom_k Q',
        mapClosedPt_unique (mapClosedPt_le hdom_step Q') (le_of_eq hQ'_eq.symm), hQk_map]
    -- Case split: does `P'` still lie on `D'`?
    by_cases hP'D : P'.onDiv D'
    · -- Continue the chain (`localInter S' P' D' C' = localInter S_k P_k D_k C_k - m_k ≤ N`)!
      have hN' : localInter S' P' D' C' ≤ N := by dsimp only [D_k, C_k] at hDC_drop; omega
      -- Establish `hprev_inv'` with `m_last' = m_k`:
      have hprev_inv' : ∃ m_last : ℕ, 1 ≤ m_last ∧
          multAt P'.1 (localEq S' P' D') ≤ m_last ∧
          LocalSurface2D7000.localInterLength P'.1 x' (localEq S' P' D') ≤ m_last ∧
          (2 ≤ m_last → ((I_k + m_k : ℕ) : ℤ) ≤
            inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) -
            inter S' (canonicalDiv S' + Finsupp.single D' 1) (Finsupp.single D' 1)) := by
        have hmt := blowup_step_mult_and_tang_le S_k P_k D_k P' hP'_E hP'D hmax' hE'_eq
        refine ⟨m_k, hm_k_pos, hmt.1, hmt.2, ?_⟩
        intro hm2
        have hmk_sq : (m_k : ℤ) ≤ (m_k : ℤ) * ((m_k : ℤ) - 1) := by
          have : (2 : ℤ) ≤ (m_k : ℤ) := by exact_mod_cast hm2
          nlinarith
        rcases hprev_inv with ⟨_, hIk0, hadj0⟩ | ⟨m_last, _, hm_le, _, himp⟩
        · push_cast; rw [hIk0, Nat.cast_zero, zero_add]; linarith
        · have hIk_le := himp (le_trans hm2 hm_le)
          push_cast; linarith
      -- Establish `hW_ge'` for `P'`:
      have hW_ge' : ∀ W0 : S0.toProjModel.PrimeDiv, W0 ≠ D0 →
          P'.onDiv (strictTransform S' S0 hdom' W0) →
          (I_k + m_k) + localInter S' P' (strictTransform S' S0 hdom' W0) (strictTransform S' S0 hdom' D0) ≤
            localInter S0 P0 W0 D0 := by
        intro W0 hWD0 hP'W
        let W_k := strictTransform S_k S0 hdom_k W0
        let W' := strictTransform S' S_k hdom_step W_k
        have hW'_tr : W' = strictTransform S' S0 hdom' W0 := strictTransform_trans S' S_k S0 hdom_step hdom_k W0
        rw [← hW'_tr] at hP'W
        rw [← hW'_tr, ← hD'_tr]
        have hPk_W : P_k.onDiv W_k := by
          change P_k.1 ≤ W_k.1
          rw [← strictTransform_val S' S_k hdom_step W_k]
          exact (hP'_map_k ▸ mapClosedPt_le hdom_step P').trans hP'W
        have hWD_k : W_k ≠ D_k := fun h => hWD0 (strictTransform_injective S_k S0 hdom_k h)
        have hW_mult : 1 ≤ multAt P_k.1 (localEq S_k P_k W_k) :=
          (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_k P_k W_k)).mpr
            (IsLocalRing.le_maximalIdeal
              (localEq_span_of_onDiv S_k P_k W_k hPk_W ▸ (primeDiv_comap_height_one S_k P_k W_k hPk_W).1).ne_top
              (Ideal.subset_span rfl))
        have hdropW := sum_localInter_strictTransform_over_pt S_k P_k hWD_k
        dsimp only at hdropW
        have hP'_le_sum : localInter S' P' W' D' ≤
            ∑ Q ∈ ((finite_common_closedPt S' (fun h => hWD_k (strictTransform_injective S' S_k hdom_step h))).toFinset).filter
              (fun Q => Q.onDiv E'), localInter S' Q W' D' :=
          Finset.single_le_sum (f := fun Q => localInter S' Q W' D') (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr
              ⟨(finite_common_closedPt S' (fun h => hWD_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mpr
                ⟨hP'W, hP'D⟩, hP'_E⟩)
        have hmul_ge : m_k ≤ multAt P_k.1 (localEq S_k P_k W_k) * m_k := Nat.le_mul_of_pos_left m_k hW_mult
        have hle_WD : m_k + localInter S' P' W' D' ≤ localInter S_k P_k W_k D_k := by
          dsimp only [m_k, S', hdom_step, W', D', E'] at hdropW hP'_le_sum hmul_ge ⊢
          omega
        have hihW := hW_ge W0 hWD0 hPk_W
        dsimp only [W_k, D_k] at hle_WD
        omega
      have hC'_eq_st : (maximalIdeal (strictTransform S' S0 hdom' C0).1).comap
          (Subalgebra.inclusion (hC'_tr ▸ hP'_C)).toRingHom = Ideal.span ({u'} : Set P'.1) := by
        have hgen : ∀ (C'' : S'.toProjModel.PrimeDiv) (hEq : C' = C'') (hP'' : P'.onDiv C''),
            (maximalIdeal C''.1).comap (Subalgebra.inclusion hP'').toRingHom = Ideal.span ({u'} : Set P'.1) := by
          rintro _ rfl _; exact hC'_eq
        exact hgen _ hC'_tr _
      exact ih (k + 1) S' hdom' P' hP'_map (hD'_tr ▸ hP'D) (hC'_tr ▸ hP'_C)
        x' u' g' hx'_eq hu'_eq hmax' hC'_eq_st
        (c_sum + c_k) hzk' (by rw [← hC'_tr]; exact hg'_ord_C) hcsum'_le hDu_next
        (I_k + m_k) (by rw [← hD'_tr, ← hC'_tr]; dsimp only [D_k, C_k] at hDC_drop; omega) (by omega)
        (Or.inr (by rwa [← hD'_tr])) hW_ge' hiso' (by rw [← hD'_tr, ← hC'_tr]; exact hN')
    · -- Terminate! `P' ∉ D'`, so `r = k + 1`, `S_prev = S_k`, `S_end = S'`, `P_prev = P_k`, `P_end = P'`!
      have hloc_end : localInter S' P' D' C' = 0 := localInter_eq_zero_of_not_onDiv_left S' P' hP'D C'
      have hI_final : I_k + m_k = localInter S0 P0 D0 C0 := by dsimp only [D_k, C_k] at hDC_drop; omega
      -- Define `n_r = k + 1 + c_sum + c_k` and `Φ_r = (u_k / x_k) * g'B ∈ B`:
      let n_r : ℕ := k + 1 + (c_sum + c_k)
      let Φ_r : B := ⟨u_k.1 / x_k.1, div_mem_blowupChartSubalg P_k x_k u_k⟩ * g'B
      have hΦ_val : zk C K - algebraMap C K z_i = x0.1 ^ n_r * Φ_r.1 := hzk'
      have hn_r_pos : 1 ≤ n_r := by omega
      have hn_r_le : n_r ≤ localInter S0 P0 D0 C0 + LocalSurface2D7000.localInterLength P0.1 g0 u0 := by omega
      have hu'_ord_E : S'.ordVal E' (u_k.1 / x_k.1) = 0 := by
        have hu_k0 : u_k ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
          (by rw [hmax_k, Set.pair_comm])).1
        have hx_k0 : x_k ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_k).1
        rw [ordVal_div S' E' (fun h => hu_k0 (Subtype.ext h)) (fun h => hx_k0 (Subtype.ext h)),
          ordVal_excDiv_eq_multAt S_k P_k hu_k0, ordVal_excDiv_eq_multAt S_k P_k hx_k0,
          (param_left_multAt_one (by rw [hmax_k, Set.pair_comm])).2, (param_left_multAt_one hmax_k).2, sub_self]
      have hordE_Φ : S'.ordVal E' Φ_r.1 = 0 := by
        have hu'_ne0 : u_k.1 / x_k.1 ≠ 0 :=
          div_ne_zero (fun h => (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
            (by rw [hmax_k, Set.pair_comm])).1 (Subtype.ext h)) (hx_k.symm ▸ hx01)
        have hg'_ne0 : g'B.1 ≠ 0 := div_ne_zero hg_k1 (pow_ne_zero c_k (hx_k.symm ▸ hx01))
        change S'.ordVal E' ((u_k.1 / x_k.1) * g'B.1) = 0
        rw [ordVal_mul S' E' hu'_ne0 hg'_ne0, hu'_ord_E, hg'_ord_E, add_zero]
      have hφ_ne0 : blowupChartQuotHom S_k P_k hmax_k Φ_r ≠ 0 := by
        intro h0
        have hker : Φ_r ∈ RingHom.ker (blowupChartQuotHom S_k P_k hmax_k) := h0
        rw [blowupChartQuotHom_ker S_k P_k hmax_k, Ideal.mem_span_singleton] at hker
        obtain ⟨c, hc⟩ := hker
        have hΦ_ne0 : Φ_r.1 ≠ 0 := fun h => zk_sub_const_ne_zero z_i (by rw [hΦ_val, h, mul_zero])
        have hΦ_eq_xc : Φ_r.1 = x_k.1 * c.1 := by
          have h1 := congr_arg Subtype.val hc; exact h1
        have hc_ne0 : c.1 ≠ 0 := fun h => hΦ_ne0 (by rw [hΦ_eq_xc, h, mul_zero])
        have hord_c : 0 ≤ S'.ordVal E' c.1 := (dvrOrd_nonneg_iff E'.1 hc_ne0).mpr (by
          rw [excDiv_val_eq_excDVR S_k P_k hmax_k]
          exact @le_locSubalgebra C K _ _ _ B _ (blowupChart_excIdeal_prime S_k P_k hmax_k).1 c.1 c.2)
        have hord_x : S'.ordVal E' x_k.1 = 1 := by
          rw [ordVal_excDiv_eq_multAt S_k P_k (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_k).1]
          exact_mod_cast (param_left_multAt_one hmax_k).2
        have hord_mul : S'.ordVal E' Φ_r.1 = S'.ordVal E' x_k.1 + S'.ordVal E' c.1 := by
          rw [hΦ_eq_xc]
          exact ordVal_mul S' E' (hx_k.symm ▸ hx01) hc_ne0
        omega
      have hφ_zero : (blowupChartQuotHom S_k P_k hmax_k Φ_r).eval 0 = 0 := by
        dsimp only [Φ_r]
        rw [map_mul, blowupChartQuotHom_tB S_k P_k hmax_k, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
      have hφ_deg : (blowupChartQuotHom S_k P_k hmax_k Φ_r).natDegree ≤ n_r := by
        have hdeg_Φ : (blowupChartQuotHom S_k P_k hmax_k Φ_r).natDegree ≤ 1 + c_k := by
          dsimp only [Φ_r]; rw [map_mul, blowupChartQuotHom_tB S_k P_k hmax_k]
          calc (Polynomial.X * blowupChartQuotHom S_k P_k hmax_k g'B).natDegree
              ≤ Polynomial.X.natDegree + (blowupChartQuotHom S_k P_k hmax_k g'B).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 1 + c_k := by rw [Polynomial.natDegree_X]; dsimp only [g'B, c_k] at hdeg_g' ⊢; omega
        omega
      -- Compute `D_next Φ_r = x0^(k+1) * (derZ u0)⁻¹ / x0^n_r`:
      have hDnext_Φ : D_next Φ_r.1 = x0.1 ^ (k + 1) * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r := by
        have hΦ_div : Φ_r.1 = (zk C K - algebraMap C K z_i) * (x0.1 ^ n_r)⁻¹ := by
          rw [← div_eq_mul_inv]; exact eq_div_of_mul_eq (pow_ne_zero n_r hx01) (by rw [mul_comm, ← hΦ_val])
        rw [hΦ_div]
        dsimp only [D_next]; rw [smul_apply, smul_eq_mul, hDu_apply]
        rw [(derZ C K).leibniz, Derivation.leibniz_inv, (derZ C K).leibniz_pow, hderZ_x0,
          map_sub, derZ_z0, Derivation.map_algebraMap, sub_zero]
        simp only [smul_eq_mul, nsmul_eq_mul, mul_zero]
        field_simp [hderZ_u0, pow_ne_zero n_r hx01]; simp
      have hDw_Φ_mem : x0.1 ^ (k + 1) * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r ∈ B :=
        hDnext_Φ ▸ hDnext_B_and_quot.1 Φ_r
      have hDw_Φ_quot : blowupChartQuotHom S_k P_k hmax_k
          ⟨x0.1 ^ (k + 1) * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r, hDw_Φ_mem⟩ =
          (blowupChartQuotHom S_k P_k hmax_k Φ_r).derivative := by
        have hsub : (⟨x0.1 ^ (k + 1) * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r, hDw_Φ_mem⟩ : B) =
            ⟨D_next Φ_r.1, hDnext_B_and_quot.1 Φ_r⟩ := Subtype.ext hDnext_Φ.symm
        rw [hsub]; exact hDnext_B_and_quot.2 Φ_r (hDnext_B_and_quot.1 Φ_r)
      refine ⟨{
        r := k + 1
        hr_pos := Nat.succ_pos k
        S_prev := S_k
        hdom_prev := hdom_k
        P_prev := P_k
        hP_prev_map := hPk_map
        hP_prev_D := hPk_D
        hP_prev_C := hPk_C
        x_prev := x_k
        u_prev := u_k
        hx_prev := hx_k
        hu_prev := by simpa using hu_k
        hmax_prev := hmax_k
        hC_prev_eq := hCk_eq
        P_end := P'
        hP_end_C := hP'_C
        hP_end_E := hP'_E
        hP_end_not_D := hP'D
        hP_end_uniq := hP'_uniq
        hP_end_loc := hP'_loc
        hdrop_ge_all_of_m2 := fun hm2 => by
          have hmk_sq : (m_k : ℤ) ≤ (m_k : ℤ) * ((m_k : ℤ) - 1) := by
            have : (2 : ℤ) ≤ (m_k : ℤ) := by exact_mod_cast hm2
            nlinarith
          rcases hprev_inv with ⟨_, hIk0, hadj0⟩ | ⟨m_last, _, hm_le, _, himp⟩
          · have hloc_eq : (localInter S0 P0 D0 C0 : ℤ) = (m_k : ℤ) := by omega
            linarith
          · have hIk_le := himp (le_trans hm2 hm_le)
            have hloc_eq : (localInter S0 P0 D0 C0 : ℤ) = (I_k : ℤ) + (m_k : ℤ) := by exact_mod_cast hI_final.symm
            linarith
        hdrop_ge_sub_one_of_tang := fun hm1 htang => by
          have hmk1 : m_k = 1 := hm1
          have hmk0 : (m_k : ℤ) * ((m_k : ℤ) - 1) = 0 := by rw [hmk1]; ring
          rcases hprev_inv with ⟨_, hIk0, hadj0⟩ | ⟨m_last, _, _, hlen_le, himp⟩
          · have hloc_eq : (localInter S0 P0 D0 C0 : ℤ) = 1 := by omega
            linarith
          · have hIk_le := himp (le_trans htang hlen_le)
            have hloc_eq : (localInter S0 P0 D0 C0 : ℤ) = (I_k : ℤ) + 1 := by
              have : localInter S0 P0 D0 C0 = I_k + 1 := by omega
              exact_mod_cast this
            linarith
        n_r := n_r
        hn_r_pos := hn_r_pos
        hn_r_le := hn_r_le
        Φ_r := Φ_r
        hΦ_val := hΦ_val
        hordE_Φ := hordE_Φ
        hφ_ne0 := hφ_ne0
        hφ_deg := hφ_deg
        hφ_zero := hφ_zero
        hDw_Φ_mem := hDw_Φ_mem
        hDw_Φ_quot := hDw_Φ_quot
        hW_inter_ge := fun W0 hWD0 ⟨Q, hQE, hQW⟩ => by
          let W_k := strictTransform S_k S0 hdom_k W0
          let W' := strictTransform S' S_k hdom_step W_k
          have hW'_tr : W' = strictTransform S' S0 hdom' W0 := strictTransform_trans S' S_k S0 hdom_step hdom_k W0
          rw [← hW'_tr] at hQW
          have hQ_map : mapClosedPt hdom_step Q = P_k := mapClosedPt_eq_of_onDiv_excDiv S_k P_k Q hQE
          have hPk_W : P_k.onDiv W_k := by
            change P_k.1 ≤ W_k.1
            rw [← strictTransform_val S' S_k hdom_step W_k]
            exact (hQ_map ▸ mapClosedPt_le hdom_step Q).trans hQW
          have hWD_k : W_k ≠ D_k := fun h => hWD0 (strictTransform_injective S_k S0 hdom_k h)
          have hW_mult : 1 ≤ multAt P_k.1 (localEq S_k P_k W_k) :=
            (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_k P_k W_k)).mpr
              (IsLocalRing.le_maximalIdeal
                (localEq_span_of_onDiv S_k P_k W_k hPk_W ▸ (primeDiv_comap_height_one S_k P_k W_k hPk_W).1).ne_top
                (Ideal.subset_span rfl))
          have hdropW := sum_localInter_strictTransform_over_pt S_k P_k hWD_k
          dsimp only at hdropW
          have hmul_ge : m_k ≤ multAt P_k.1 (localEq S_k P_k W_k) * m_k := Nat.le_mul_of_pos_left m_k hW_mult
          have hle_WD : m_k ≤ localInter S_k P_k W_k D_k := by
            dsimp only [m_k] at hmul_ge ⊢
            omega
          have hihW := hW_ge W0 hWD0 hPk_W
          dsimp only [W_k, D_k] at hle_WD
          omega
        hiso_off_P0 := hiso'
      }⟩

end BlowupChain

end
end BranchContactChain7000
