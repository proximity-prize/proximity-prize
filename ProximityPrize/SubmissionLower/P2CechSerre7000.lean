import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.ProjNoetherP27000
import ProximityPrize.SubmissionLower.P2CechCore7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Pushforward Coherent Sheaves `π_* O_S(E)` & Direct Laurent-Series Duality (`P2CechSerre7000.lean`)

Given a smooth projective surface `S : SmoothProjSurface C K` and a finite projective morphism
`π : P2Projection S` (`S → ℙ²_C`):
1. Embeds `Laur2 C = C[u^{±1}, v^{±1}]` injectively into `K` via `u ↦ π.y 1 / π.y 0`,
   `v ↦ π.y 2 / π.y 0`, identifying the three chart subalgebras `A0, A1, A2` with `π.P 0, π.P 1, π.P 2`.
2. Constructs the pushforward coherent sheaf `OSheaf π E : P2Coh C` for any Weil divisor `E : S.Div`,
   proves `H⁰(OSheaf π E) ≃ₗ[C] divSpace S E`, `FiniteDimensional C (divSpace S E)`, and linear
   equivalence invariance `chi (OSheaf π (E + S.principalDiv g)) = chi (OSheaf π E)`.
3. Proves **Direct Laurent-Series Duality** (`exists_dual_bound_H2`) in arbitrary characteristic:
   `∃ M : S.Div, ∀ E : S.Div, Module.finrank C (P2Coh.H2 (OSheaf π E)) ≤ Module.finrank C (divSpace S (M - E))`.
-/

namespace P2CechSerre7000

noncomputable section

open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceInter7000 ProjNoetherP27000 P2CechCore7000

section LaurEmbed

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

/-- Monoid homomorphism `Multiplicative (ℤ × ℤ) →* K` sending `(i, j) ↦ π.u ^ i * π.v ^ j`. -/
private def laurMonHom {S : SmoothProjSurface C K} (π : P2Projection S) :
    Multiplicative (ℤ × ℤ) →* K where
  toFun p := π.u ^ (Multiplicative.toAdd p).1 * π.v ^ (Multiplicative.toAdd p).2
  map_one' := by simp
  map_mul' p q := by
    change π.u ^ ((Multiplicative.toAdd p).1 + (Multiplicative.toAdd q).1) *
        π.v ^ ((Multiplicative.toAdd p).2 + (Multiplicative.toAdd q).2) = _
    rw [zpow_add₀ π.u_ne0, zpow_add₀ π.v_ne0]; ring

/-- The `C`-algebra embedding `Laur2 C →ₐ[C] K` sending `mon C i j ↦ π.u ^ i * π.v ^ j`. -/
def laurEmbed {S : SmoothProjSurface C K} (π : P2Projection S) : Laur2 C →ₐ[C] K :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId C K) (laurMonHom π) fun _ _ => Algebra.commutes _ _

lemma laurEmbed_single {S : SmoothProjSurface C K} (π : P2Projection S) (p : ℤ × ℤ) (c : C) :
    laurEmbed π (AddMonoidAlgebra.single p c) = algebraMap C K c * (π.u ^ p.1 * π.v ^ p.2) := by
  change AddMonoidAlgebra.liftNC (Algebra.ofId C K).toRingHom (laurMonHom π) (AddMonoidAlgebra.single p c) = _
  rw [AddMonoidAlgebra.liftNC_single]; rfl

lemma laurEmbed_mon {S : SmoothProjSurface C K} (π : P2Projection S) (i j : ℤ) :
    laurEmbed π (mon C i j) = π.u ^ i * π.v ^ j := by
  unfold mon; rw [laurEmbed_single, map_one, one_mul]

lemma laurEmbed_apply {S : SmoothProjSurface C K} (π : P2Projection S) (f : Laur2 C) :
    laurEmbed π f = ∑ p ∈ f.coeff.support, algebraMap C K (f.coeff p) * (π.u ^ p.1 * π.v ^ p.2) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => laurEmbed_single π p (f.coeff p)

lemma laurEmbed_injective {S : SmoothProjSurface C K} (π : P2Projection S) :
    Function.Injective (laurEmbed π) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  classical
  let N : ℕ := f.coeff.support.sup fun p => max (-p.1).toNat (-p.2).toNat
  let g : Laur2 C := mon C (N : ℤ) (N : ℤ) * f
  have hg_nonneg : ∀ p ∈ g.coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2 := fun p hp => by
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [mul_mon_coeff] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : max (-(p.1 - (N : ℤ))).toNat (-(p.2 - (N : ℤ))).toNat ≤ N :=
      Finset.le_sup (f := fun q : ℤ × ℤ => max (-q.1).toNat (-q.2).toNat) hmem
    omega
  have hg_ev0 : laurEmbed π g = 0 := by
    rw [map_mul, hf, mul_zero]
  let P : MvPolynomial (Fin 2) C :=
    ∑ p ∈ g.coeff.support,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![p.1.toNat, p.2.toNat]) (g.coeff p)
  have hP_ev : MvPolynomial.aeval (![π.u, π.v] : Fin 2 → K) P = 0 := by
    rw [← hg_ev0, laurEmbed_apply, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := hg_nonneg p hp
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    have h0 : (Finsupp.equivFunOnFinite.symm ![p.1.toNat, p.2.toNat]) 0 = p.1.toNat := rfl
    have h1 : (Finsupp.equivFunOnFinite.symm ![p.1.toNat, p.2.toNat]) 1 = p.2.toNat := rfl
    rw [h0, h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← zpow_natCast π.u, ← zpow_natCast π.v, Int.toNat_of_nonneg hp1, Int.toNat_of_nonneg hp2]
  have hP0 : P = 0 := (algebraicIndependent_iff.mp π.algIndep) P hP_ev
  have hg0 : g = 0 := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hp : p ∈ g.coeff.support
    · obtain ⟨hp1, hp2⟩ := hg_nonneg p hp
      let e : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![p.1.toNat, p.2.toNat]
      have hce : P.coeff e = 0 := by rw [hP0]; simp
      rw [MvPolynomial.coeff_sum] at hce
      rw [Finset.sum_eq_single p
        (fun q hq hne => by
          rw [MvPolynomial.coeff_monomial]
          have hne' : Finsupp.equivFunOnFinite.symm ![q.1.toNat, q.2.toNat] ≠ e := by
            intro heq; apply hne
            obtain ⟨hq1, hq2⟩ := hg_nonneg q hq
            have h0 : q.1.toNat = p.1.toNat := congr_arg (fun v => v 0) heq
            have h1 : q.2.toNat = p.2.toNat := congr_arg (fun v => v 1) heq
            ext <;> omega
          simp [hne'])
        (fun h => absurd hp h), MvPolynomial.coeff_monomial] at hce
      simpa [e] using hce
    · exact Finsupp.notMem_support_iff.mp hp
  have hf_eq : f = mon C (-(N : ℤ)) (-(N : ℤ)) * g := by
    dsimp only [g]; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero]
  rw [hf_eq, hg0, mul_zero]

lemma laurEmbed_A0_le_P0 {S : SmoothProjSurface C K} (π : P2Projection S) {a : Laur2 C} (ha : a ∈ A0 C) :
    laurEmbed π a ∈ π.P 0 := by
  rw [A0_eq_adjoin] at ha
  refine Algebra.adjoin_induction ?_ (fun c => by rw [AlgHom.commutes]; exact (π.P 0).algebraMap_mem c)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact (π.P 0).add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact (π.P 0).mul_mem h1 h2) ha
  rintro _ (rfl | rfl)
  · rw [laurEmbed_mon, zpow_one, zpow_zero, mul_one]; exact π.ratio_y_mem_P 0 1
  · rw [laurEmbed_mon, zpow_zero, zpow_one, one_mul]; exact π.ratio_y_mem_P 0 2

lemma laurEmbed_A1_le_P1 {S : SmoothProjSurface C K} (π : P2Projection S) {a : Laur2 C} (ha : a ∈ A1 C) :
    laurEmbed π a ∈ π.P 1 := by
  rw [A1_eq_adjoin] at ha
  refine Algebra.adjoin_induction ?_ (fun c => by rw [AlgHom.commutes]; exact (π.P 1).algebraMap_mem c)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact (π.P 1).add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact (π.P 1).mul_mem h1 h2) ha
  rintro _ (rfl | rfl)
  · rw [laurEmbed_mon, zpow_neg_one, zpow_zero, mul_one]
    change (π.y 1 / π.y 0)⁻¹ ∈ π.P 1; rw [inv_div]; exact π.ratio_y_mem_P 1 0
  · rw [laurEmbed_mon, zpow_neg_one, zpow_one]
    have hvu : π.u⁻¹ * π.v = π.y 2 / π.y 1 := by
      change (π.y 1 / π.y 0)⁻¹ * (π.y 2 / π.y 0) = π.y 2 / π.y 1
      field_simp [π.y_ne0 0, π.y_ne0 1]
    rw [hvu]; exact π.ratio_y_mem_P 1 2

lemma laurEmbed_A2_le_P2 {S : SmoothProjSurface C K} (π : P2Projection S) {a : Laur2 C} (ha : a ∈ A2 C) :
    laurEmbed π a ∈ π.P 2 := by
  rw [A2_eq_adjoin] at ha
  refine Algebra.adjoin_induction ?_ (fun c => by rw [AlgHom.commutes]; exact (π.P 2).algebraMap_mem c)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact (π.P 2).add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact (π.P 2).mul_mem h1 h2) ha
  rintro _ (rfl | rfl)
  · rw [laurEmbed_mon, zpow_zero, zpow_neg_one, one_mul]
    change (π.y 2 / π.y 0)⁻¹ ∈ π.P 2; rw [inv_div]; exact π.ratio_y_mem_P 2 0
  · rw [laurEmbed_mon, zpow_one, zpow_neg_one]
    have huv : π.u * π.v⁻¹ = π.y 1 / π.y 2 := by
      change (π.y 1 / π.y 0) * (π.y 2 / π.y 0)⁻¹ = π.y 1 / π.y 2
      field_simp [π.y_ne0 0, π.y_ne0 2]
    rw [huv]; exact π.ratio_y_mem_P 2 1

lemma mem_P0_exists_A0 {S : SmoothProjSurface C K} (π : P2Projection S) {x : K} (hx : x ∈ π.P 0) :
    ∃ a : A0 C, laurEmbed π a.1 = x := by
  refine Algebra.adjoin_induction ?_
    (fun c => ⟨algebraMap C (A0 C) c, by rw [Subalgebra.coe_algebraMap, AlgHom.commutes]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [Subalgebra.coe_add, map_add, ha, hb]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [Subalgebra.coe_mul, map_mul, ha, hb]⟩) hx
  rintro _ ⟨b, rfl⟩
  fin_cases b
  · exact ⟨1, by rw [OneMemClass.coe_one, map_one]; exact (div_self (π.y_ne0 0)).symm⟩
  · exact ⟨uA0, by change laurEmbed π (mon C 1 0) = π.y 1 / π.y 0; rw [laurEmbed_mon, zpow_one, zpow_zero, mul_one]; rfl⟩
  · exact ⟨vA0, by change laurEmbed π (mon C 0 1) = π.y 2 / π.y 0; rw [laurEmbed_mon, zpow_zero, zpow_one, one_mul]; rfl⟩

lemma mem_P1_exists_A1 {S : SmoothProjSurface C K} (π : P2Projection S) {x : K} (hx : x ∈ π.P 1) :
    ∃ a : A1 C, laurEmbed π a.1 = x := by
  refine Algebra.adjoin_induction ?_
    (fun c => ⟨algebraMap C (A1 C) c, by rw [Subalgebra.coe_algebraMap, AlgHom.commutes]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [Subalgebra.coe_add, map_add, ha, hb]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [Subalgebra.coe_mul, map_mul, ha, hb]⟩) hx
  rintro _ ⟨b, rfl⟩
  fin_cases b
  · refine ⟨uInvA1, ?_⟩
    change laurEmbed π (mon C (-1) 0) = π.y 0 / π.y 1
    rw [laurEmbed_mon, zpow_neg_one, zpow_zero, mul_one]; change (π.y 1 / π.y 0)⁻¹ = _; rw [inv_div]
  · exact ⟨1, by rw [OneMemClass.coe_one, map_one]; exact (div_self (π.y_ne0 1)).symm⟩
  · refine ⟨vuA1, ?_⟩
    change laurEmbed π (mon C (-1) 1) = π.y 2 / π.y 1
    rw [laurEmbed_mon, zpow_neg_one, zpow_one]
    change (π.y 1 / π.y 0)⁻¹ * (π.y 2 / π.y 0) = π.y 2 / π.y 1
    field_simp [π.y_ne0 0, π.y_ne0 1]

lemma mem_P2_exists_A2 {S : SmoothProjSurface C K} (π : P2Projection S) {x : K} (hx : x ∈ π.P 2) :
    ∃ a : A2 C, laurEmbed π a.1 = x := by
  refine Algebra.adjoin_induction ?_
    (fun c => ⟨algebraMap C (A2 C) c, by rw [Subalgebra.coe_algebraMap, AlgHom.commutes]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [Subalgebra.coe_add, map_add, ha, hb]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [Subalgebra.coe_mul, map_mul, ha, hb]⟩) hx
  rintro _ ⟨b, rfl⟩
  fin_cases b
  · refine ⟨vInvA2, ?_⟩
    change laurEmbed π (mon C 0 (-1)) = π.y 0 / π.y 2
    rw [laurEmbed_mon, zpow_zero, zpow_neg_one, one_mul]; change (π.y 2 / π.y 0)⁻¹ = _; rw [inv_div]
  · refine ⟨uvA2, ?_⟩
    change laurEmbed π (mon C 1 (-1)) = π.y 1 / π.y 2
    rw [laurEmbed_mon, zpow_one, zpow_neg_one]
    change (π.y 1 / π.y 0) * (π.y 2 / π.y 0)⁻¹ = π.y 1 / π.y 2
    field_simp [π.y_ne0 0, π.y_ne0 2]
  · exact ⟨1, by rw [OneMemClass.coe_one, map_one]; exact (div_self (π.y_ne0 2)).symm⟩

/-- Algebra isomorphism `A0 C ≃ₐ[C] π.P 0`. -/
def equivP0 {S : SmoothProjSurface C K} (π : P2Projection S) : A0 C ≃ₐ[C] π.P 0 :=
  AlgEquiv.ofBijective
    ((laurEmbed π).comp (A0 C).val |>.codRestrict (π.P 0) fun a => laurEmbed_A0_le_P0 π a.2)
    ⟨fun _ _ h => Subtype.ext (laurEmbed_injective π (congr_arg Subtype.val h)),
     fun y => let ⟨a, ha⟩ := mem_P0_exists_A0 π y.2; ⟨a, Subtype.ext ha⟩⟩

/-- Algebra isomorphism `A1 C ≃ₐ[C] π.P 1`. -/
def equivP1 {S : SmoothProjSurface C K} (π : P2Projection S) : A1 C ≃ₐ[C] π.P 1 :=
  AlgEquiv.ofBijective
    ((laurEmbed π).comp (A1 C).val |>.codRestrict (π.P 1) fun a => laurEmbed_A1_le_P1 π a.2)
    ⟨fun _ _ h => Subtype.ext (laurEmbed_injective π (congr_arg Subtype.val h)),
     fun y => let ⟨a, ha⟩ := mem_P1_exists_A1 π y.2; ⟨a, Subtype.ext ha⟩⟩

/-- Algebra isomorphism `A2 C ≃ₐ[C] π.P 2`. -/
def equivP2 {S : SmoothProjSurface C K} (π : P2Projection S) : A2 C ≃ₐ[C] π.P 2 :=
  AlgEquiv.ofBijective
    ((laurEmbed π).comp (A2 C).val |>.codRestrict (π.P 2) fun a => laurEmbed_A2_le_P2 π a.2)
    ⟨fun _ _ h => Subtype.ext (laurEmbed_injective π (congr_arg Subtype.val h)),
     fun y => let ⟨a, ha⟩ := mem_P2_exists_A2 π y.2; ⟨a, Subtype.ext ha⟩⟩

lemma laurEmbed_A01_mem_D {S : SmoothProjSurface C K} (π : P2Projection S) {D : S.toProjModel.PrimeDiv}
    (h0 : π.B 0 ≤ D.1) (h1 : π.B 1 ≤ D.1) {a : Laur2 C} (ha : a ∈ A01 C) :
    laurEmbed π a ∈ D.1 := by
  rw [laurEmbed_apply]
  refine D.1.sum_mem fun p hp => D.1.mul_mem (D.1.algebraMap_mem _) ?_
  have hp2 : 0 ≤ p.2 := ha p hp
  have hu : π.u ∈ D.1 := h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))
  have huinv : π.u⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 1 ∈ D.1 := h1 (π.P_le_B 1 (π.ratio_y_mem_P 1 0))
    change (π.y 1 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hv : π.v ∈ D.1 := h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))
  have hupow : π.u ^ p.1 ∈ D.1 := by
    cases p.1 with
    | ofNat n => change π.u ^ (n : ℤ) ∈ D.1; rw [zpow_natCast]; exact D.1.toSubring.pow_mem hu n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact D.1.toSubring.pow_mem huinv (n + 1)
  have hvpow : π.v ^ p.2 ∈ D.1 := by
    rw [← Int.toNat_of_nonneg hp2, zpow_natCast]; exact D.1.toSubring.pow_mem hv p.2.toNat
  exact D.1.mul_mem hupow hvpow

lemma laurEmbed_A02_mem_D {S : SmoothProjSurface C K} (π : P2Projection S) {D : S.toProjModel.PrimeDiv}
    (h0 : π.B 0 ≤ D.1) (h2 : π.B 2 ≤ D.1) {a : Laur2 C} (ha : a ∈ A02 C) :
    laurEmbed π a ∈ D.1 := by
  rw [laurEmbed_apply]
  refine D.1.sum_mem fun p hp => D.1.mul_mem (D.1.algebraMap_mem _) ?_
  have hp1 : 0 ≤ p.1 := ha p hp
  have hu : π.u ∈ D.1 := h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))
  have hv : π.v ∈ D.1 := h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))
  have hvinv : π.v⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 2 ∈ D.1 := h2 (π.P_le_B 2 (π.ratio_y_mem_P 2 0))
    change (π.y 2 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hupow : π.u ^ p.1 ∈ D.1 := by
    rw [← Int.toNat_of_nonneg hp1, zpow_natCast]; exact D.1.toSubring.pow_mem hu p.1.toNat
  have hvpow : π.v ^ p.2 ∈ D.1 := by
    cases p.2 with
    | ofNat n => change π.v ^ (n : ℤ) ∈ D.1; rw [zpow_natCast]; exact D.1.toSubring.pow_mem hv n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact D.1.toSubring.pow_mem hvinv (n + 1)
  exact D.1.mul_mem hupow hvpow

lemma laurEmbed_A12_mem_D {S : SmoothProjSurface C K} (π : P2Projection S) {D : S.toProjModel.PrimeDiv}
    (h1 : π.B 1 ≤ D.1) (h2 : π.B 2 ≤ D.1) {a : Laur2 C} (ha : a ∈ A12 C) :
    laurEmbed π a ∈ D.1 := by
  rw [laurEmbed_apply]
  refine D.1.sum_mem fun p hp => D.1.mul_mem (D.1.algebraMap_mem _) ?_
  have hsum : p.1 + p.2 ≤ 0 := ha p hp
  have huinv : π.u⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 1 ∈ D.1 := h1 (π.P_le_B 1 (π.ratio_y_mem_P 1 0))
    change (π.y 1 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hvinv : π.v⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 2 ∈ D.1 := h2 (π.P_le_B 2 (π.ratio_y_mem_P 2 0))
    change (π.y 2 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hvu : π.u⁻¹ * π.v ∈ D.1 := by
    have : π.y 2 / π.y 1 ∈ D.1 := h1 (π.P_le_B 1 (π.ratio_y_mem_P 1 2))
    rwa [show π.y 2 / π.y 1 = π.u⁻¹ * π.v from by
      change π.y 2 / π.y 1 = (π.y 1 / π.y 0)⁻¹ * (π.y 2 / π.y 0); field_simp [π.y_ne0 0, π.y_ne0 1]] at this
  have huv : π.u * π.v⁻¹ ∈ D.1 := by
    have : π.y 1 / π.y 2 ∈ D.1 := h2 (π.P_le_B 2 (π.ratio_y_mem_P 2 1))
    rwa [show π.y 1 / π.y 2 = π.u * π.v⁻¹ from by
      change π.y 1 / π.y 2 = (π.y 1 / π.y 0) * (π.y 2 / π.y 0)⁻¹; field_simp [π.y_ne0 0, π.y_ne0 2]] at this
  by_cases hp2 : 0 ≤ p.2
  · let a' := (-(p.1 + p.2)).toNat
    let b' := p.2.toNat
    have hEq : π.u ^ p.1 * π.v ^ p.2 = (π.u⁻¹) ^ a' * (π.u⁻¹ * π.v) ^ b' := by
      rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, inv_zpow, inv_zpow,
        ← zpow_neg, ← zpow_neg, ← mul_assoc, ← zpow_add₀ π.u_ne0]
      congr 1
      · congr 1; simp only [a', b', Int.toNat_of_nonneg (show 0 ≤ -(p.1 + p.2) by omega),
          Int.toNat_of_nonneg hp2]; omega
      · congr 1; exact (Int.toNat_of_nonneg hp2).symm
    rw [hEq]; exact D.1.mul_mem (D.1.toSubring.pow_mem huinv a') (D.1.toSubring.pow_mem hvu b')
  · by_cases hp1 : 0 ≤ p.1
    · let a' := (-(p.1 + p.2)).toNat
      let b' := p.1.toNat
      have hEq : π.u ^ p.1 * π.v ^ p.2 = (π.v⁻¹) ^ a' * (π.u * π.v⁻¹) ^ b' := by
        rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, inv_zpow, inv_zpow,
          ← zpow_neg, ← zpow_neg, mul_comm (π.v ^ (-(a' : ℤ))), mul_assoc, mul_comm (π.v ^ (-(b' : ℤ))),
          ← zpow_add₀ π.v_ne0]
        congr 1
        · congr 1; exact (Int.toNat_of_nonneg hp1).symm
        · congr 1; simp only [a', b', Int.toNat_of_nonneg (show 0 ≤ -(p.1 + p.2) by omega),
            Int.toNat_of_nonneg hp1]; omega
      rw [hEq]; exact D.1.mul_mem (D.1.toSubring.pow_mem hvinv a') (D.1.toSubring.pow_mem huv b')
    · have hp1' : 0 ≤ -p.1 := by omega
      have hp2' : 0 ≤ -p.2 := by omega
      have hEq : π.u ^ p.1 * π.v ^ p.2 = (π.u⁻¹) ^ (-p.1).toNat * (π.v⁻¹) ^ (-p.2).toNat := by
        rw [← zpow_natCast, ← zpow_natCast, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg,
          Int.toNat_of_nonneg hp1', Int.toNat_of_nonneg hp2', neg_neg, neg_neg]
      rw [hEq]; exact D.1.mul_mem (D.1.toSubring.pow_mem huinv _) (D.1.toSubring.pow_mem hvinv _)

lemma laurEmbed_Laur2_mem_D {S : SmoothProjSurface C K} (π : P2Projection S) {D : S.toProjModel.PrimeDiv}
    (h0 : π.B 0 ≤ D.1) (h1 : π.B 1 ≤ D.1) (h2 : π.B 2 ≤ D.1) (a : Laur2 C) :
    laurEmbed π a ∈ D.1 := by
  rw [laurEmbed_apply]
  refine D.1.sum_mem fun p _ => D.1.mul_mem (D.1.algebraMap_mem _) ?_
  have hu : π.u ∈ D.1 := h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))
  have huinv : π.u⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 1 ∈ D.1 := h1 (π.P_le_B 1 (π.ratio_y_mem_P 1 0))
    change (π.y 1 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hv : π.v ∈ D.1 := h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))
  have hvinv : π.v⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 2 ∈ D.1 := h2 (π.P_le_B 2 (π.ratio_y_mem_P 2 0))
    change (π.y 2 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hupow : π.u ^ p.1 ∈ D.1 := by
    cases p.1 with
    | ofNat n => change π.u ^ (n : ℤ) ∈ D.1; rw [zpow_natCast]; exact D.1.toSubring.pow_mem hu n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact D.1.toSubring.pow_mem huinv (n + 1)
  have hvpow : π.v ^ p.2 ∈ D.1 := by
    cases p.2 with
    | ofNat n => change π.v ^ (n : ℤ) ∈ D.1; rw [zpow_natCast]; exact D.1.toSubring.pow_mem hv n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact D.1.toSubring.pow_mem hvinv (n + 1)
  exact D.1.mul_mem hupow hvpow

/-- Wrapper around `K` carrying the `Laur2 C`-module structure induced by `laurEmbed π`,
avoiding any `Module`/`Algebra` diamond on `K`. -/
structure KOver {S : SmoothProjSurface C K} (π : P2Projection S) where
  val : K

namespace KOver

variable {S : SmoothProjSurface C K} {π : P2Projection S}

@[ext] lemma ext {x y : KOver π} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (KOver π) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul ℕ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul ℤ _)
  zsmul_succ' n x := ext (by change ((n : ℤ) + 1) • x.val = (n : ℤ) • x.val + x.val; rw [add_smul, one_smul])
  zsmul_neg' n x := ext (by change (Int.negSucc n) • x.val = -((n + 1 : ℤ) • x.val); rw [Int.negSucc_eq, neg_smul])

instance : Module C (KOver π) where
  smul c x := ⟨algebraMap C K c * x.val⟩
  one_smul x := ext (by change algebraMap C K 1 * x.val = x.val; rw [map_one, one_mul])
  mul_smul c d x := ext (by change algebraMap C K (c * d) * x.val = algebraMap C K c * (algebraMap C K d * x.val); rw [map_mul, mul_assoc])
  smul_zero c := ext (mul_zero _)
  smul_add c x y := ext (mul_add _ _ _)
  add_smul c d x := ext (by change algebraMap C K (c + d) * x.val = algebraMap C K c * x.val + algebraMap C K d * x.val; rw [map_add, add_mul])
  zero_smul x := ext (by change algebraMap C K 0 * x.val = 0; rw [map_zero, zero_mul])

instance : Module (Laur2 C) (KOver π) where
  smul f x := ⟨laurEmbed π f * x.val⟩
  one_smul x := ext (by change laurEmbed π 1 * x.val = x.val; rw [map_one, one_mul])
  mul_smul f g x := ext (by change laurEmbed π (f * g) * x.val = laurEmbed π f * (laurEmbed π g * x.val); rw [map_mul, mul_assoc])
  smul_zero f := ext (mul_zero _)
  smul_add f x y := ext (mul_add _ _ _)
  add_smul f g x := ext (by change laurEmbed π (f + g) * x.val = laurEmbed π f * x.val + laurEmbed π g * x.val; rw [map_add, add_mul])
  zero_smul x := ext (by change laurEmbed π 0 * x.val = 0; rw [map_zero, zero_mul])

instance : IsScalarTower C (Laur2 C) (KOver π) where
  smul_assoc c f x := ext (by
    change laurEmbed π (c • f) * x.val = algebraMap C K c * (laurEmbed π f * x.val)
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc])

@[simp] lemma val_zero : (0 : KOver π).val = 0 := rfl
@[simp] lemma val_add (x y : KOver π) : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_sub (x y : KOver π) : (x - y).val = x.val - y.val := rfl
@[simp] lemma val_neg (x : KOver π) : (-x).val = -x.val := rfl
@[simp] lemma val_smul_C (c : C) (x : KOver π) : (c • x).val = algebraMap C K c * x.val := rfl
@[simp] lemma val_smul_laur (f : Laur2 C) (x : KOver π) : (f • x).val = laurEmbed π f * x.val := rfl
@[simp] lemma val_smul_subalg {A : Subalgebra C (Laur2 C)} (a : A) (x : KOver π) :
    (a • x).val = laurEmbed π a.1 * x.val := rfl

end KOver

end LaurEmbed

/-! ## Section 2: `ordVal` Helpers, `divSpace S E`, & Pushforward Coherent Sheaf `OSheaf π E` -/

section OrdValHelpers

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

lemma ordVal_one (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) : S.ordVal D 1 = 0 :=
  dvrOrd_one D.1

lemma ordVal_mul (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    S.ordVal D (f * g) = S.ordVal D f + S.ordVal D g :=
  dvrOrd_mul D.1 hf hg

lemma ordVal_inv (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) (f : K) :
    S.ordVal D f⁻¹ = -S.ordVal D f :=
  dvrOrd_inv D.1 f

lemma ordVal_pow (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) {f : K} (hf : f ≠ 0) (n : ℕ) :
    S.ordVal D (f ^ n) = (n : ℤ) * S.ordVal D f := by
  induction n with
  | zero => simp [ordVal_one]
  | succ n ih =>
    rw [pow_succ, ordVal_mul S D (pow_ne_zero n hf) hf, ih]; push_cast; ring

lemma ordVal_zpow (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) {f : K} (hf : f ≠ 0) (n : ℤ) :
    S.ordVal D (f ^ n) = n * S.ordVal D f := by
  cases n with
  | ofNat m => change S.ordVal D (f ^ (m : ℤ)) = (m : ℤ) * S.ordVal D f; rw [zpow_natCast, ordVal_pow S D hf m]
  | negSucc m =>
    rw [zpow_negSucc, ordVal_inv, ordVal_pow S D hf (m + 1), Int.negSucc_eq]; push_cast; ring

lemma ordVal_add_ge_min (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv)
    {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (S.ordVal D f) (S.ordVal D g) ≤ S.ordVal D (f + g) :=
  dvrOrd_add_ge_min D.1 hf hg hfg

lemma ordVal_nonneg_iff (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) {f : K} (hf : f ≠ 0) :
    0 ≤ S.ordVal D f ↔ f ∈ D.1 :=
  dvrOrd_nonneg_iff D.1 hf

lemma ordVal_eq_zero_iff_unit (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) {f : K} (hf : f ≠ 0) :
    S.ordVal D f = 0 ↔ ∃ h : f ∈ D.1, IsUnit (⟨f, h⟩ : D.1) :=
  dvrOrd_eq_zero_iff_unit D.1 hf

lemma ordVal_irreducible (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv)
    {ϖ : D.1} (hϖ : Irreducible ϖ) : S.ordVal D ϖ.1 = 1 := by
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  change dvrOrd D.1 ϖ.1 = 1
  rw [dvrOrd_of_mem D.1 hϖ0]
  have hnat : dvrOrdNat ϖ = 1 := by
    set ϖ₀ := (IsDiscreteValuationRing.exists_irreducible D.1).choose
    have hϖ₀ : Irreducible ϖ₀ := (IsDiscreteValuationRing.exists_irreducible D.1).choose_spec
    obtain ⟨u, hu⟩ := dvrOrdNat_spec hϖ0
    have hpos : 1 ≤ dvrOrdNat ϖ := (dvrOrdNat_pos_iff_mem_maximalIdeal hϖ0).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
    have hle1 : dvrOrdNat ϖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hsplit : ϖ = ((u : D.1) * ϖ₀) * ϖ₀ ^ (dvrOrdNat ϖ - 1) := by
        conv_lhs => rw [hu]
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]
      rcases hϖ.isUnit_or_isUnit hsplit with hu1 | hu2
      · exact hϖ₀.not_isUnit (isUnit_of_mul_isUnit_right hu1)
      · exact hϖ₀.not_isUnit ((isUnit_pow_iff (by omega : dvrOrdNat ϖ - 1 ≠ 0)).mp hu2)
    omega
  exact_mod_cast hnat

end OrdValHelpers

section OSheafDef

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- Global Riemann-Roch space `L(S, E) = {x ∈ K | x = 0 ∨ ∀ D, -E D ≤ ord_D(x)}` as a `C`-subspace of `K`. -/
def divSpace (S : SmoothProjSurface C K) (E : S.Div) : Submodule C K where
  carrier := {x : K | x = 0 ∨ ∀ D : S.toProjModel.PrimeDiv, -E D ≤ S.ordVal D x}
  zero_mem' := Or.inl rfl
  add_mem' := fun {x y} hx hy => by
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    · right; intro D
      by_cases hx0 : x = 0
      · have hy0 : y ≠ 0 := fun h0 => hxy (by rw [hx0, h0, add_zero])
        rw [hx0, zero_add]; exact hy.resolve_left hy0 D
      · by_cases hy0 : y = 0
        · rw [hy0, add_zero]; exact hx.resolve_left hx0 D
        · exact le_trans (le_min (hx.resolve_left hx0 D) (hy.resolve_left hy0 D))
            (ordVal_add_ge_min S D hx0 hy0 hxy)
  smul_mem' := fun c {x} hx => by
    by_cases hc : c = 0
    · left; rw [hc, zero_smul]
    · by_cases hx0 : x = 0
      · left; rw [hx0, smul_zero]
      · right; intro D
        have hcK : algebraMap C K c ≠ 0 := (map_ne_zero _).mpr hc
        have hord_c : S.ordVal D (algebraMap C K c) = 0 := by
          refine (ordVal_eq_zero_iff_unit S D hcK).mpr ⟨D.1.algebraMap_mem c, ?_⟩
          exact isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K c⁻¹, D.1.algebraMap_mem c⁻¹⟩,
            Subtype.ext (by change algebraMap C K c * algebraMap C K c⁻¹ = 1; rw [← map_mul, mul_inv_cancel₀ hc, map_one])⟩
        rw [Algebra.smul_def, ordVal_mul S D hcK hx0, hord_c, zero_add]
        exact hx.resolve_left hx0 D

omit [IsAlgClosed C] in
lemma mem_divSpace_iff {S : SmoothProjSurface C K} {E : S.Div} {x : K} :
    x ∈ divSpace S E ↔ x = 0 ∨ ∀ D : S.toProjModel.PrimeDiv, -E D ≤ S.ordVal D x := Iff.rfl

/-- Helper: section submodule of `KOver π` over a chart subalgebra `A ≤ Laur2 C` cut out by `U : PrimeDiv → Prop`. -/
def sectSubmod {S : SmoothProjSurface C K} (π : P2Projection S) (A : Subalgebra C (Laur2 C))
    (U : S.toProjModel.PrimeDiv → Prop)
    (hAU : ∀ D : S.toProjModel.PrimeDiv, U D → ∀ a ∈ A, laurEmbed π a ∈ D.1)
    (E : S.Div) : Submodule A (KOver π) where
  carrier := {x : KOver π | x.val = 0 ∨ ∀ D : S.toProjModel.PrimeDiv, U D → -E D ≤ S.ordVal D x.val}
  zero_mem' := Or.inl rfl
  add_mem' := fun {x y} hx hy => by
    by_cases hxy : (x + y).val = 0
    · exact Or.inl hxy
    · right; intro D hUD
      by_cases hx0 : x.val = 0
      · have hy0 : y.val ≠ 0 := fun h0 => hxy (by simp [hx0, h0])
        rw [KOver.val_add, hx0, zero_add]; exact hy.resolve_left hy0 D hUD
      · by_cases hy0 : y.val = 0
        · rw [KOver.val_add, hy0, add_zero]; exact hx.resolve_left hx0 D hUD
        · exact le_trans (le_min (hx.resolve_left hx0 D hUD) (hy.resolve_left hy0 D hUD))
            (ordVal_add_ge_min S D hx0 hy0 hxy)
  smul_mem' := fun a {x} hx => by
    by_cases hax : (a • x).val = 0
    · exact Or.inl hax
    · right; intro D hUD
      have hax' : laurEmbed π a.1 * x.val ≠ 0 := hax
      have ha0 : laurEmbed π a.1 ≠ 0 := left_ne_zero_of_mul hax'
      have hx0 : x.val ≠ 0 := right_ne_zero_of_mul hax'
      have ha_nn : 0 ≤ S.ordVal D (laurEmbed π a.1) :=
        (ordVal_nonneg_iff S D ha0).mpr (hAU D hUD a.1 a.2)
      change -E D ≤ S.ordVal D (laurEmbed π a.1 * x.val)
      rw [ordVal_mul S D ha0 hx0]
      have hx_ge := hx.resolve_left hx0 D hUD
      omega

/-- Helper: section submodule of `KOver π` over `Laur2 C` on the triple overlap `U₀₁₂`. -/
def sectSubmodTop {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) :
    Submodule (Laur2 C) (KOver π) where
  carrier := {x : KOver π | x.val = 0 ∨ ∀ D : S.toProjModel.PrimeDiv,
    π.B 0 ≤ D.1 → π.B 1 ≤ D.1 → π.B 2 ≤ D.1 → -E D ≤ S.ordVal D x.val}
  zero_mem' := Or.inl rfl
  add_mem' := fun {x y} hx hy => by
    by_cases hxy : (x + y).val = 0
    · exact Or.inl hxy
    · right; intro D h0 h1 h2
      by_cases hx0 : x.val = 0
      · have hy0 : y.val ≠ 0 := fun h => hxy (by simp [hx0, h])
        rw [KOver.val_add, hx0, zero_add]; exact hy.resolve_left hy0 D h0 h1 h2
      · by_cases hy0 : y.val = 0
        · rw [KOver.val_add, hy0, add_zero]; exact hx.resolve_left hx0 D h0 h1 h2
        · exact le_trans (le_min (hx.resolve_left hx0 D h0 h1 h2) (hy.resolve_left hy0 D h0 h1 h2))
            (ordVal_add_ge_min S D hx0 hy0 hxy)
  smul_mem' := fun a {x} hx => by
    by_cases hax : (a • x).val = 0
    · exact Or.inl hax
    · right; intro D h0 h1 h2
      have hax' : laurEmbed π a * x.val ≠ 0 := hax
      have ha0 : laurEmbed π a ≠ 0 := left_ne_zero_of_mul hax'
      have hx0 : x.val ≠ 0 := right_ne_zero_of_mul hax'
      have ha_nn : 0 ≤ S.ordVal D (laurEmbed π a) :=
        (ordVal_nonneg_iff S D ha0).mpr (laurEmbed_Laur2_mem_D π h0 h1 h2 a)
      change -E D ≤ S.ordVal D (laurEmbed π a * x.val)
      rw [ordVal_mul S D ha0 hx0]
      have hx_ge := hx.resolve_left hx0 D h0 h1 h2
      omega

/-- Unified away-localization lemma for ALL 9 overlap restrictions of `OSheaf π E`:
if `U D → (V D ↔ π.B b ≤ D.1)` and `laurEmbed π s.1 = π.y b / π.y a` with `U D → π.B a ≤ D.1`,
then `s` has `ord_D ≥ 1` on `U \ V` (by `hyperplaneDiv b = hyperplaneDiv a + div(y_b / y_a)`),
so every section on `V` clears into `U` by a power of `s`! -/
private lemma sect_awayLoc {S : SmoothProjSurface C K} (π : P2Projection S)
    {A B : Subalgebra C (Laur2 C)} (hAB : A ≤ B)
    {U V : S.toProjModel.PrimeDiv → Prop}
    {hAU : ∀ D, U D → ∀ f ∈ A, laurEmbed π f ∈ D.1}
    {hBV : ∀ D, V D → ∀ f ∈ B, laurEmbed π f ∈ D.1}
    (hVU : ∀ D, V D → U D) (E : S.Div)
    (a b : Fin 3) (hUa : ∀ D, U D → π.B a ≤ D.1)
    (hVb : ∀ D, U D → π.B b ≤ D.1 → V D)
    (s : A) (hs : laurEmbed π s.1 = π.y b / π.y a) :
    IsAwayLoc (Subalgebra.inclusion hAB).toRingHom s
      (fun x : sectSubmod π A U hAU E =>
        (⟨x.1, x.2.imp id fun h D hV => h D (hVU D hV)⟩ : sectSubmod π B V hBV E)) := by
  classical
  refine ⟨fun _ _ => rfl, fun y => ?_, fun x hx => ⟨0, by
    rw [pow_zero, one_smul]
    exact Subtype.ext (congr_arg (Subtype.val : sectSubmod π B V hBV E → KOver π) hx)⟩⟩
  by_cases hy0 : y.1.val = 0
  · refine ⟨0, 0, Subtype.ext (KOver.ext ?_)⟩
    rw [pow_zero, one_smul]; exact hy0.symm
  · have hs0 : laurEmbed π s.1 ≠ 0 := by rw [hs]; exact div_ne_zero (π.y_ne0 b) (π.y_ne0 a)
    let F : Finset S.toProjModel.PrimeDiv := (S.principalDiv y.1.val).support ∪ E.support
    let n : ℕ := F.sup fun D => (-E D - S.ordVal D y.1.val).toNat
    have hmem : ((s : A).1 ^ n • y.1 : KOver π) ∈ sectSubmod π A U hAU E := by
      right; intro D hUD
      rw [KOver.val_smul_laur, map_pow]
      rw [ordVal_mul S D (pow_ne_zero n hs0) hy0, ordVal_pow S D hs0 n]
      have hs_nn : 0 ≤ S.ordVal D (laurEmbed π s.1) :=
        (ordVal_nonneg_iff S D hs0).mpr (hAU D hUD s.1 s.2)
      by_cases hDb : π.B b ≤ D.1
      · have hyD := y.2.resolve_left hy0 D (hVb D hUD hDb)
        have hmul_nn : 0 ≤ (n : ℤ) * S.ordVal D (laurEmbed π s.1) := mul_nonneg (Nat.cast_nonneg n) hs_nn
        omega
      · have hHa : π.hyperplaneDiv a D = 0 := (π.hyperplaneDiv_eq_zero_iff a D).mpr (hUa D hUD)
        have hHb_ne : π.hyperplaneDiv b D ≠ 0 := fun h0 => hDb ((π.hyperplaneDiv_eq_zero_iff b D).mp h0)
        have hHb_nn : 0 ≤ π.hyperplaneDiv b D := π.hyperplaneDiv_nonneg b D
        have hs_pos : 1 ≤ S.ordVal D (laurEmbed π s.1) := by
          have hlin := congr_arg (fun div : S.Div => div D) (π.hyperplaneDiv_eq_add_principalDiv a b)
          rw [Finsupp.add_apply, hHa, zero_add, S.principalDiv_apply (div_ne_zero (π.y_ne0 b) (π.y_ne0 a))] at hlin
          rw [hs, ← hlin]; omega
        by_cases hDF : D ∈ F
        · have hle : (-E D - S.ordVal D y.1.val).toNat ≤ n :=
            Finset.le_sup (f := fun D' => (-E D' - S.ordVal D' y.1.val).toNat) hDF
          have h1 : (n : ℤ) ≤ (n : ℤ) * S.ordVal D (laurEmbed π s.1) := by
            calc (n : ℤ) = (n : ℤ) * 1 := (mul_one _).symm
              _ ≤ (n : ℤ) * S.ordVal D (laurEmbed π s.1) := mul_le_mul_of_nonneg_left hs_pos (Nat.cast_nonneg n)
          omega
        · have hD1 : S.ordVal D y.1.val = 0 := by
            have hnot : D ∉ (S.principalDiv y.1.val).support := fun h => hDF (Finset.mem_union_left _ h)
            have h0 := Finsupp.notMem_support_iff.mp hnot
            rwa [S.principalDiv_apply hy0] at h0
          have hD2 : E D = 0 := Finsupp.notMem_support_iff.mp (fun h => hDF (Finset.mem_union_right _ h))
          have hmul_nn : 0 ≤ (n : ℤ) * S.ordVal D (laurEmbed π s.1) := mul_nonneg (Nat.cast_nonneg n) hs_nn
          omega
    refine ⟨n, ⟨(s : A).1 ^ n • y.1, hmem⟩, Subtype.ext (KOver.ext ?_)⟩
    change laurEmbed π (s.1 ^ n) * y.1.val = laurEmbed π (s.1 ^ n) * y.1.val
    rfl

private lemma sect_awayLoc_top {S : SmoothProjSurface C K} (π : P2Projection S)
    {A : Subalgebra C (Laur2 C)}
    {U : S.toProjModel.PrimeDiv → Prop}
    {hAU : ∀ D, U D → ∀ f ∈ A, laurEmbed π f ∈ D.1}
    (hVU : ∀ D, π.B 0 ≤ D.1 → π.B 1 ≤ D.1 → π.B 2 ≤ D.1 → U D) (E : S.Div)
    (a b : Fin 3) (hUa : ∀ D, U D → π.B a ≤ D.1)
    (hVb : ∀ D, U D → π.B b ≤ D.1 → π.B 0 ≤ D.1 ∧ π.B 1 ≤ D.1 ∧ π.B 2 ≤ D.1)
    (s : A) (hs : laurEmbed π s.1 = π.y b / π.y a) :
    IsAwayLoc A.val.toRingHom s
      (fun x : sectSubmod π A U hAU E =>
        (⟨x.1, x.2.imp id fun h D h0 h1 h2 => h D (hVU D h0 h1 h2)⟩ : sectSubmodTop π E)) := by
  classical
  refine ⟨fun _ _ => rfl, fun y => ?_, fun x hx => ⟨0, by
    rw [pow_zero, one_smul]
    exact Subtype.ext (congr_arg (Subtype.val : sectSubmodTop π E → KOver π) hx)⟩⟩
  by_cases hy0 : y.1.val = 0
  · refine ⟨0, 0, Subtype.ext (KOver.ext ?_)⟩
    rw [pow_zero, one_smul]; exact hy0.symm
  · have hs0 : laurEmbed π s.1 ≠ 0 := by rw [hs]; exact div_ne_zero (π.y_ne0 b) (π.y_ne0 a)
    let F : Finset S.toProjModel.PrimeDiv := (S.principalDiv y.1.val).support ∪ E.support
    let n : ℕ := F.sup fun D => (-E D - S.ordVal D y.1.val).toNat
    have hmem : (s.1 ^ n • y.1 : KOver π) ∈ sectSubmod π A U hAU E := by
      right; intro D hUD
      rw [KOver.val_smul_laur, map_pow]
      rw [ordVal_mul S D (pow_ne_zero n hs0) hy0, ordVal_pow S D hs0 n]
      have hs_nn : 0 ≤ S.ordVal D (laurEmbed π s.1) :=
        (ordVal_nonneg_iff S D hs0).mpr (hAU D hUD s.1 s.2)
      by_cases hDb : π.B b ≤ D.1
      · obtain ⟨h0, h1, h2⟩ := hVb D hUD hDb
        have hyD := y.2.resolve_left hy0 D h0 h1 h2
        have hmul_nn : 0 ≤ (n : ℤ) * S.ordVal D (laurEmbed π s.1) := mul_nonneg (Nat.cast_nonneg n) hs_nn
        omega
      · have hHa : π.hyperplaneDiv a D = 0 := (π.hyperplaneDiv_eq_zero_iff a D).mpr (hUa D hUD)
        have hHb_ne : π.hyperplaneDiv b D ≠ 0 := fun h0 => hDb ((π.hyperplaneDiv_eq_zero_iff b D).mp h0)
        have hHb_nn : 0 ≤ π.hyperplaneDiv b D := π.hyperplaneDiv_nonneg b D
        have hs_pos : 1 ≤ S.ordVal D (laurEmbed π s.1) := by
          have hlin := congr_arg (fun div : S.Div => div D) (π.hyperplaneDiv_eq_add_principalDiv a b)
          rw [Finsupp.add_apply, hHa, zero_add, S.principalDiv_apply (div_ne_zero (π.y_ne0 b) (π.y_ne0 a))] at hlin
          rw [hs, ← hlin]; omega
        by_cases hDF : D ∈ F
        · have hle : (-E D - S.ordVal D y.1.val).toNat ≤ n :=
            Finset.le_sup (f := fun D' => (-E D' - S.ordVal D' y.1.val).toNat) hDF
          have h1 : (n : ℤ) ≤ (n : ℤ) * S.ordVal D (laurEmbed π s.1) := by
            calc (n : ℤ) = (n : ℤ) * 1 := (mul_one _).symm
              _ ≤ (n : ℤ) * S.ordVal D (laurEmbed π s.1) := mul_le_mul_of_nonneg_left hs_pos (Nat.cast_nonneg n)
          omega
        · have hD1 : S.ordVal D y.1.val = 0 := by
            have hnot : D ∉ (S.principalDiv y.1.val).support := fun h => hDF (Finset.mem_union_left _ h)
            have h0 := Finsupp.notMem_support_iff.mp hnot
            rwa [S.principalDiv_apply hy0] at h0
          have hD2 : E D = 0 := Finsupp.notMem_support_iff.mp (fun h => hDF (Finset.mem_union_right _ h))
          have hmul_nn : 0 ≤ (n : ℤ) * S.ordVal D (laurEmbed π s.1) := mul_nonneg (Nat.cast_nonneg n) hs_nn
          omega
    refine ⟨n, ⟨s.1 ^ n • y.1, hmem⟩, Subtype.ext (KOver.ext ?_)⟩
    change laurEmbed π (s.1 ^ n) * y.1.val = laurEmbed π (s.1 ^ n) * y.1.val
    rfl

omit [IsAlgClosed C] in
/-- Clearing denominator in `π.B a`: for any divisor `E : S.Div`, there exists `t ∈ π.B a`, `t ≠ 0`,
such that `E D ≤ S.ordVal D t` for every `D` with `π.B a ≤ D.1`. -/
lemma exists_clearing_denom_B {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3) (E : S.Div) :
    ∃ t : π.B a, t.1 ≠ 0 ∧ ∀ D : S.toProjModel.PrimeDiv, π.B a ≤ D.1 → E D ≤ S.ordVal D t.1 := by
  classical
  have : IsFractionRing (π.B a) K := π.B_isFractionRing a
  have hex_r : ∀ D : S.toProjModel.PrimeDiv, π.B a ≤ D.1 → ∃ r : π.B a, r.1 ≠ 0 ∧ 1 ≤ S.ordVal D r.1 := by
    intro D hBa
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D.1
    have hϖ0 : ϖ.1 ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    obtain ⟨r, s, hs, hEq⟩ := IsFractionRing.div_surjective (A := π.B a) ϖ.1
    have hs0 : s.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
    have hr_eq : r.1 = ϖ.1 * s.1 := by
      have h1 : r.1 / s.1 = ϖ.1 := hEq
      rw [div_eq_iff hs0] at h1; exact h1
    have hr0 : r.1 ≠ 0 := by rw [hr_eq]; exact mul_ne_zero hϖ0 hs0
    have hϖ_ord : S.ordVal D ϖ.1 = 1 := ordVal_irreducible S D hϖ
    have hs_nn : 0 ≤ S.ordVal D s.1 := (ordVal_nonneg_iff S D hs0).mpr (hBa s.2)
    refine ⟨r, hr0, ?_⟩
    rw [hr_eq, ordVal_mul S D hϖ0 hs0, hϖ_ord]; omega
  let S_pos : Finset S.toProjModel.PrimeDiv := E.support.filter fun D => π.B a ≤ D.1
  let r_of : S.toProjModel.PrimeDiv → π.B a := fun D =>
    if h : π.B a ≤ D.1 then (hex_r D h).choose else 1
  have hr_ne0 : ∀ D, (r_of D).1 ≠ 0 := fun D => by
    dsimp only [r_of]; split_ifs with h
    · exact (hex_r D h).choose_spec.1
    · exact one_ne_zero
  let t : π.B a := ∏ D ∈ S_pos, (r_of D) ^ (E D).toNat
  have ht_val : t.1 = ∏ D ∈ S_pos, (r_of D).1 ^ (E D).toNat := by
    change (π.B a).val (∏ D ∈ S_pos, (r_of D) ^ (E D).toNat) = _
    rw [map_prod (π.B a).val]; exact Finset.prod_congr rfl fun D _ => map_pow (π.B a).val _ _
  have ht0 : t.1 ≠ 0 := by
    rw [ht_val]; exact Finset.prod_ne_zero_iff.mpr fun D _ => pow_ne_zero _ (hr_ne0 D)
  refine ⟨t, ht0, fun D hBa => ?_⟩
  by_cases hED : E D ≤ 0
  · exact le_trans hED ((ordVal_nonneg_iff S D ht0).mpr (hBa t.2))
  · have hD_mem : D ∈ S_pos := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), hBa⟩
    have hprod_ord : ∀ s : Finset S.toProjModel.PrimeDiv,
        S.ordVal D (∏ D' ∈ s, (r_of D').1 ^ (E D').toNat) =
          ∑ D' ∈ s, ((E D').toNat : ℤ) * S.ordVal D (r_of D').1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [ordVal_one]
      | insert D' s hD' ih =>
        rw [Finset.prod_insert hD', Finset.sum_insert hD']
        have h1 : (r_of D').1 ^ (E D').toNat ≠ 0 := pow_ne_zero _ (hr_ne0 D')
        have h2 : (∏ D'' ∈ s, (r_of D'').1 ^ (E D'').toNat) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun D'' _ => pow_ne_zero _ (hr_ne0 D'')
        rw [ordVal_mul S D h1 h2, ordVal_pow S D (hr_ne0 D')]; exact congr_arg (_ + ·) ih
    rw [ht_val, hprod_ord S_pos]
    have hnn_all : ∀ D' ∈ S_pos, 0 ≤ ((E D').toNat : ℤ) * S.ordVal D (r_of D').1 := fun D' _ =>
      mul_nonneg (Nat.cast_nonneg _) ((ordVal_nonneg_iff S D (hr_ne0 D')).mpr (hBa (r_of D').2))
    have hterm : E D ≤ ((E D).toNat : ℤ) * S.ordVal D (r_of D).1 := by
      have h1 : 1 ≤ S.ordVal D (r_of D).1 := by
        simp only [r_of, hBa, ↓reduceDIte]; exact (hex_r D hBa).choose_spec.2
      have h2 : ((E D).toNat : ℤ) = E D := Int.toNat_of_nonneg (by omega)
      rw [h2]; calc E D = E D * 1 := (mul_one _).symm
        _ ≤ E D * S.ordVal D (r_of D).1 := mul_le_mul_of_nonneg_left h1 (by omega)
    exact le_trans hterm (Finset.single_le_sum hnn_all hD_mem)

/-- Finiteness of `sectSubmod` on chart `a ∈ Fin 3` over `A_a C` via `π.B_finite_over_P a`. -/
private lemma sect_finite {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (A : Subalgebra C (Laur2 C)) [IsNoetherianRing A]
    (hAU : ∀ D : S.toProjModel.PrimeDiv, π.B a ≤ D.1 → ∀ f ∈ A, laurEmbed π f ∈ D.1)
    (eP : A ≃ₐ[C] π.P a) (heP : ∀ r : A, (eP r).1 = laurEmbed π r.1) (E : S.Div) :
    Module.Finite A (sectSubmod π A (fun D => π.B a ≤ D.1) hAU E) := by
  obtain ⟨t, ht0, ht_ord⟩ := exists_clearing_denom_B π a E
  let _ : Algebra (π.P a) (π.B a) := π.instAlgebraPB a
  let _ : Module A (π.B a) := Module.compHom (π.B a) eP.toRingHom
  have hfinB : Module.Finite A (π.B a) := by
    have hfinP : Module.Finite (π.P a) (π.B a) := π.B_finite_over_P a
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := π.P a) (M := π.B a)
    refine Module.Finite.of_surjective
      ({ toFun := fun (c : Fin n → A) => ∑ i, c i • g i
         map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
         map_smul' := fun r c => by
           dsimp only [RingHom.id_apply]; rw [Finset.smul_sum]
           refine Finset.sum_congr rfl fun i _ => ?_
           change (r * c i) • g i = r • (c i • g i); exact mul_smul _ _ _ } :
        (Fin n → A) →ₗ[A] π.B a) ?_
    intro b
    have hb : b ∈ Submodule.span (π.P a) (Set.range g) := by rw [hg]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hb
    obtain ⟨c, hc⟩ := hb
    refine ⟨fun i => eP.symm (c i), ?_⟩
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hc, Finsupp.sum_fintype c (fun i a => a • g i) (fun _ => zero_smul _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change eP (eP.symm (c i)) • g i = c i • g i
    rw [AlgEquiv.apply_symm_apply]
  have hnoethB : IsNoetherian A (π.B a) := isNoetherian_of_isNoetherianRing_of_finite A (π.B a)
  let φ : sectSubmod π A (fun D => π.B a ≤ D.1) hAU E →ₗ[A] π.B a :=
    { toFun := fun x => ⟨t.1 * x.1.val, (π.mem_B_iff_forall_primeDiv a _).mpr fun D hBa => by
        by_cases hx0 : x.1.val = 0
        · rw [hx0, mul_zero]; exact D.1.zero_mem
        · refine (ordVal_nonneg_iff S D (mul_ne_zero ht0 hx0)).mp ?_
          rw [ordVal_mul S D ht0 hx0]
          have h1 := ht_ord D hBa
          have h2 := x.2.resolve_left hx0 D hBa
          omega⟩
      map_add' := fun x y => Subtype.ext (mul_add _ _ _)
      map_smul' := fun r x => Subtype.ext (by
        change t.1 * (laurEmbed π r.1 * x.1.val) = (eP r).1 * (t.1 * x.1.val)
        rw [heP]; ring) }
  have hφ_inj : Function.Injective φ := fun x y h =>
    Subtype.ext (KOver.ext (mul_left_cancel₀ ht0 (congr_arg Subtype.val h)))
  have hfin_rg : Module.Finite A (LinearMap.range φ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range φ))
  exact Module.Finite.of_injective (LinearMap.rangeRestrict φ) fun x y h =>
    hφ_inj (congr_arg Subtype.val h)

private abbrev OSh_M0 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) :=
  sectSubmod π (A0 C) (fun D => π.B 0 ≤ D.1) (fun _ h0 _ ha => h0 (π.P_le_B 0 (laurEmbed_A0_le_P0 π ha))) E
private abbrev OSh_M1 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) :=
  sectSubmod π (A1 C) (fun D => π.B 1 ≤ D.1) (fun _ h1 _ ha => h1 (π.P_le_B 1 (laurEmbed_A1_le_P1 π ha))) E
private abbrev OSh_M2 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) :=
  sectSubmod π (A2 C) (fun D => π.B 2 ≤ D.1) (fun _ h2 _ ha => h2 (π.P_le_B 2 (laurEmbed_A2_le_P2 π ha))) E
private abbrev OSh_M01 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) :=
  sectSubmod π (A01 C) (fun D => π.B 0 ≤ D.1 ∧ π.B 1 ≤ D.1)
    (fun _ h _ ha => laurEmbed_A01_mem_D π h.1 h.2 ha) E
private abbrev OSh_M02 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) :=
  sectSubmod π (A02 C) (fun D => π.B 0 ≤ D.1 ∧ π.B 2 ≤ D.1)
    (fun _ h _ ha => laurEmbed_A02_mem_D π h.1 h.2 ha) E
private abbrev OSh_M12 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) :=
  sectSubmod π (A12 C) (fun D => π.B 1 ≤ D.1 ∧ π.B 2 ≤ D.1)
    (fun _ h _ ha => laurEmbed_A12_mem_D π h.1 h.2 ha) E

/-- Pushforward coherent sheaf `π_* O_S(E)` on `ℙ²_C` as a `P2Coh C`! -/
def OSheaf {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) : P2Coh C where
  M0 := OSh_M0 π E
  M1 := OSh_M1 π E
  M2 := OSh_M2 π E
  M01 := OSh_M01 π E
  M02 := OSh_M02 π E
  M12 := OSh_M12 π E
  M012 := sectSubmodTop π E
  fin0 := sect_finite π 0 (A0 C) _ (equivP0 π) (fun _ => rfl) E
  fin1 := sect_finite π 1 (A1 C) _ (equivP1 π) (fun _ => rfl) E
  fin2 := sect_finite π 2 (A2 C) _ (equivP2 π) (fun _ => rfl) E
  r0_01 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r1_01 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r0_02 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r2_02 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r1_12 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r2_12 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r01_012 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D h0 h1 _ => h D ⟨h0, h1⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r02_012 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D h0 _ h2 => h D ⟨h0, h2⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r12_012 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D _ h1 h2 => h D ⟨h1, h2⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  loc0_01 := sect_awayLoc π A0_le_A01 (fun _ h => h.1) E 0 1 (fun _ h => h) (fun _ h0 h1 => ⟨h0, h1⟩) uA0 (by
    change laurEmbed π (mon C 1 0) = π.y 1 / π.y 0; rw [laurEmbed_mon, zpow_one, zpow_zero, mul_one]; rfl)
  loc1_01 := sect_awayLoc π A1_le_A01 (fun _ h => h.2) E 1 0 (fun _ h => h) (fun _ h1 h0 => ⟨h0, h1⟩) uInvA1 (by
    change laurEmbed π (mon C (-1) 0) = π.y 0 / π.y 1
    rw [laurEmbed_mon, zpow_neg_one, zpow_zero, mul_one]; change (π.y 1 / π.y 0)⁻¹ = _; rw [inv_div])
  loc0_02 := sect_awayLoc π A0_le_A02 (fun _ h => h.1) E 0 2 (fun _ h => h) (fun _ h0 h2 => ⟨h0, h2⟩) vA0 (by
    change laurEmbed π (mon C 0 1) = π.y 2 / π.y 0; rw [laurEmbed_mon, zpow_zero, zpow_one, one_mul]; rfl)
  loc2_02 := sect_awayLoc π A2_le_A02 (fun _ h => h.2) E 2 0 (fun _ h => h) (fun _ h2 h0 => ⟨h0, h2⟩) vInvA2 (by
    change laurEmbed π (mon C 0 (-1)) = π.y 0 / π.y 2
    rw [laurEmbed_mon, zpow_zero, zpow_neg_one, one_mul]; change (π.y 2 / π.y 0)⁻¹ = _; rw [inv_div])
  loc1_12 := sect_awayLoc π A1_le_A12 (fun _ h => h.1) E 1 2 (fun _ h => h) (fun _ h1 h2 => ⟨h1, h2⟩) vuA1 (by
    change laurEmbed π (mon C (-1) 1) = π.y 2 / π.y 1
    rw [laurEmbed_mon, zpow_neg_one, zpow_one]
    change (π.y 1 / π.y 0)⁻¹ * (π.y 2 / π.y 0) = π.y 2 / π.y 1; field_simp [π.y_ne0 0, π.y_ne0 1])
  loc2_12 := sect_awayLoc π A2_le_A12 (fun _ h => h.2) E 2 1 (fun _ h => h) (fun _ h2 h1 => ⟨h1, h2⟩) uvA2 (by
    change laurEmbed π (mon C 1 (-1)) = π.y 1 / π.y 2
    rw [laurEmbed_mon, zpow_one, zpow_neg_one]
    change (π.y 1 / π.y 0) * (π.y 2 / π.y 0)⁻¹ = π.y 1 / π.y 2; field_simp [π.y_ne0 0, π.y_ne0 2])
  loc01_012 := sect_awayLoc_top π (fun _ h0 h1 _ => ⟨h0, h1⟩) E 0 2 (fun _ h => h.1) (fun _ h h2 => ⟨h.1, h.2, h2⟩) vA01 (by
    change laurEmbed π (mon C 0 1) = π.y 2 / π.y 0; rw [laurEmbed_mon, zpow_zero, zpow_one, one_mul]; rfl)
  loc02_012 := sect_awayLoc_top π (fun _ h0 _ h2 => ⟨h0, h2⟩) E 0 1 (fun _ h => h.1) (fun _ h h1 => ⟨h.1, h1, h.2⟩) uA02 (by
    change laurEmbed π (mon C 1 0) = π.y 1 / π.y 0; rw [laurEmbed_mon, zpow_one, zpow_zero, mul_one]; rfl)
  loc12_012 := sect_awayLoc_top π (fun _ _ h1 h2 => ⟨h1, h2⟩) E 1 0 (fun _ h => h.1) (fun _ h h0 => ⟨h0, h.1, h.2⟩) uInvA12 (by
    change laurEmbed π (mon C (-1) 0) = π.y 0 / π.y 1
    rw [laurEmbed_mon, zpow_neg_one, zpow_zero, mul_one]; change (π.y 1 / π.y 0)⁻¹ = _; rw [inv_div])
  comm0 := fun _ => rfl
  comm1 := fun _ => rfl
  comm2 := fun _ => rfl

/-- `H⁰(OSheaf π E) ≃ₗ[C] divSpace S E` (global Cech sections = Riemann-Roch space `L(S, E)`!). -/
def H0_OSheaf_equiv_divSpace {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) :
    P2Coh.H0 (OSheaf π E) ≃ₗ[C] divSpace S E where
  toFun s := ⟨(s.1.1 : OSh_M0 π E).1.val, by
    have hker := LinearMap.mem_ker.mp s.2
    have h01 : (s.1.2.1 : OSh_M1 π E).1.val = (s.1.1 : OSh_M0 π E).1.val :=
      sub_eq_zero.mp (congr_arg (fun z : OSh_M01 π E => z.1.val) (congr_arg Prod.fst hker))
    have h02 : (s.1.2.2 : OSh_M2 π E).1.val = (s.1.1 : OSh_M0 π E).1.val :=
      sub_eq_zero.mp (congr_arg (fun z : OSh_M02 π E => z.1.val) (congr_arg (fun p => p.2.1) hker))
    by_cases hx0 : (s.1.1 : OSh_M0 π E).1.val = 0
    · exact Or.inl hx0
    · right; intro D
      obtain ⟨a, ha⟩ := π.cover_primeDiv D
      fin_cases a
      · exact (s.1.1 : OSh_M0 π E).2.resolve_left hx0 D ha
      · rw [← h01]; exact (s.1.2.1 : OSh_M1 π E).2.resolve_left (by rwa [h01]) D ha
      · rw [← h02]; exact (s.1.2.2 : OSh_M2 π E).2.resolve_left (by rwa [h02]) D ha⟩
  invFun f := ⟨(⟨⟨f.1⟩, f.2.imp id fun h D _ => h D⟩,
                ⟨⟨f.1⟩, f.2.imp id fun h D _ => h D⟩,
                ⟨⟨f.1⟩, f.2.imp id fun h D _ => h D⟩),
    LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
  map_add' _ _ := rfl
  map_smul' c s := Subtype.ext (by
    change algebraMap C K c * (s.1.1 : OSh_M0 π E).1.val = c • (s.1.1 : OSh_M0 π E).1.val
    exact (Algebra.smul_def c _).symm)
  left_inv s := by
    have hker := LinearMap.mem_ker.mp s.2
    have h01 : (s.1.2.1 : OSh_M1 π E).1.val = (s.1.1 : OSh_M0 π E).1.val :=
      sub_eq_zero.mp (congr_arg (fun z : OSh_M01 π E => z.1.val) (congr_arg Prod.fst hker))
    have h02 : (s.1.2.2 : OSh_M2 π E).1.val = (s.1.1 : OSh_M0 π E).1.val :=
      sub_eq_zero.mp (congr_arg (fun z : OSh_M02 π E => z.1.val) (congr_arg (fun p => p.2.1) hker))
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (KOver.ext rfl))
      (Prod.ext (Subtype.ext (KOver.ext h01.symm)) (Subtype.ext (KOver.ext h02.symm)))
  right_inv _ := rfl

/-- `L(S, E)` is finite-dimensional over `C` for every divisor `E : S.Div`! -/
theorem finiteDimensional_divSpace {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) :
    FiniteDimensional C (divSpace S E) := by
  have := P2CechCore7000.finiteDimensional_H0 (OSheaf π E)
  exact Module.Finite.of_surjective (H0_OSheaf_equiv_divSpace π E).toLinearMap
    (H0_OSheaf_equiv_divSpace π E).surjective

lemma finrank_H0_OSheaf {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) :
    Module.finrank C (P2Coh.H0 (OSheaf π E)) = Module.finrank C (divSpace S E) :=
  LinearEquiv.finrank_eq (H0_OSheaf_equiv_divSpace π E)

/-- Multiplication by `g` gives an isomorphism of sheaves `OSheaf π (E + div(g)) ≅ OSheaf π E`,
hence `χ(OSheaf π (E + div(g))) = χ(OSheaf π E)`! -/
private def mulHom {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    {g : K} (hg : g ≠ 0) :
    P2Coh.Hom (OSheaf π (E + S.principalDiv g)) (OSheaf π E) := by
  have hord_shift : ∀ {U : S.toProjModel.PrimeDiv → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -(E + S.principalDiv g) D ≤ S.ordVal D x) →
      (g * x = 0 ∨ ∀ D, U D → -E D ≤ S.ordVal D (g * x)) := fun {U x} hx => by
    by_cases hx0 : x = 0
    · left; rw [hx0, mul_zero]
    · right; intro D hUD
      have h1 := hx.resolve_left hx0 D hUD
      rw [Finsupp.add_apply, S.principalDiv_apply hg] at h1
      rw [ordVal_mul S D hg hx0]
      omega
  refine
    { f0 := { toFun := fun x => (⟨⟨g * (x : OSh_M0 π _).1.val⟩, hord_shift (x : OSh_M0 π _).2⟩ : OSh_M0 π E)
              map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
              map_smul' := fun r x => Subtype.ext (KOver.ext (by
                change g * (laurEmbed π r.1 * (x : OSh_M0 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M0 π _).1.val); ring)) }
      f1 := { toFun := fun x => (⟨⟨g * (x : OSh_M1 π _).1.val⟩, hord_shift (x : OSh_M1 π _).2⟩ : OSh_M1 π E)
              map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
              map_smul' := fun r x => Subtype.ext (KOver.ext (by
                change g * (laurEmbed π r.1 * (x : OSh_M1 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M1 π _).1.val); ring)) }
      f2 := { toFun := fun x => (⟨⟨g * (x : OSh_M2 π _).1.val⟩, hord_shift (x : OSh_M2 π _).2⟩ : OSh_M2 π E)
              map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
              map_smul' := fun r x => Subtype.ext (KOver.ext (by
                change g * (laurEmbed π r.1 * (x : OSh_M2 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M2 π _).1.val); ring)) }
      f01 := { toFun := fun x => (⟨⟨g * (x : OSh_M01 π _).1.val⟩, hord_shift (x : OSh_M01 π _).2⟩ : OSh_M01 π E)
               map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
               map_smul' := fun r x => Subtype.ext (KOver.ext (by
                 change g * (laurEmbed π r.1 * (x : OSh_M01 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M01 π _).1.val); ring)) }
      f02 := { toFun := fun x => (⟨⟨g * (x : OSh_M02 π _).1.val⟩, hord_shift (x : OSh_M02 π _).2⟩ : OSh_M02 π E)
               map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
               map_smul' := fun r x => Subtype.ext (KOver.ext (by
                 change g * (laurEmbed π r.1 * (x : OSh_M02 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M02 π _).1.val); ring)) }
      f12 := { toFun := fun x => (⟨⟨g * (x : OSh_M12 π _).1.val⟩, hord_shift (x : OSh_M12 π _).2⟩ : OSh_M12 π E)
               map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
               map_smul' := fun r x => Subtype.ext (KOver.ext (by
                 change g * (laurEmbed π r.1 * (x : OSh_M12 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M12 π _).1.val); ring)) }
      f012 := { toFun := fun x => (⟨⟨g * (x : sectSubmodTop π _).1.val⟩, by
                  have hx := (x : sectSubmodTop π _).2
                  by_cases hx0 : (x : sectSubmodTop π _).1.val = 0
                  · left; rw [hx0, mul_zero]
                  · right; intro D h0 h1 h2
                    have h := hx.resolve_left hx0 D h0 h1 h2
                    rw [Finsupp.add_apply, S.principalDiv_apply hg] at h
                    rw [ordVal_mul S D hg hx0]
                    omega⟩ : sectSubmodTop π E)
                map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
                map_smul' := fun r x => Subtype.ext (KOver.ext (by
                  change g * (laurEmbed π r * (x : sectSubmodTop π _).1.val) = laurEmbed π r * (g * (x : sectSubmodTop π _).1.val); ring)) }
      comm0_01 := fun _ => rfl
      comm1_01 := fun _ => rfl
      comm0_02 := fun _ => rfl
      comm2_02 := fun _ => rfl
      comm1_12 := fun _ => rfl
      comm2_12 := fun _ => rfl
      comm01_012 := fun _ => rfl
      comm02_012 := fun _ => rfl
      comm12_012 := fun _ => rfl }

/-- Linear equivalence invariance of Euler characteristic: `χ(OSheaf π (E + div(g))) = χ(OSheaf π E)`. -/
theorem chi_OSheaf_add_principalDiv {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    {g : K} (hg : g ≠ 0) :
    P2Coh.chi (OSheaf π (E + S.principalDiv g)) = P2Coh.chi (OSheaf π E) := by
  let φ := mulHom π E hg
  have hsurj : φ.Surjective := by
    refine φ.surjective_of_charts ?_ ?_ ?_
    · intro y
      have hmem : (⟨g⁻¹ * (y : OSh_M0 π E).1.val⟩ : KOver π) ∈ OSh_M0 π (E + S.principalDiv g) := by
        by_cases hy0 : (y : OSh_M0 π E).1.val = 0
        · left; rw [hy0, mul_zero]
        · right; intro D hD
          rw [Finsupp.add_apply, S.principalDiv_apply hg, ordVal_mul S D (inv_ne_zero hg) hy0, ordVal_inv S D g]
          have h := (y : OSh_M0 π E).2.resolve_left hy0 D hD; omega
      exact ⟨(⟨⟨g⁻¹ * (y : OSh_M0 π E).1.val⟩, hmem⟩ : OSh_M0 π _), Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))⟩
    · intro y
      have hmem : (⟨g⁻¹ * (y : OSh_M1 π E).1.val⟩ : KOver π) ∈ OSh_M1 π (E + S.principalDiv g) := by
        by_cases hy0 : (y : OSh_M1 π E).1.val = 0
        · left; rw [hy0, mul_zero]
        · right; intro D hD
          rw [Finsupp.add_apply, S.principalDiv_apply hg, ordVal_mul S D (inv_ne_zero hg) hy0, ordVal_inv S D g]
          have h := (y : OSh_M1 π E).2.resolve_left hy0 D hD; omega
      exact ⟨(⟨⟨g⁻¹ * (y : OSh_M1 π E).1.val⟩, hmem⟩ : OSh_M1 π _), Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))⟩
    · intro y
      have hmem : (⟨g⁻¹ * (y : OSh_M2 π E).1.val⟩ : KOver π) ∈ OSh_M2 π (E + S.principalDiv g) := by
        by_cases hy0 : (y : OSh_M2 π E).1.val = 0
        · left; rw [hy0, mul_zero]
        · right; intro D hD
          rw [Finsupp.add_apply, S.principalDiv_apply hg, ordVal_mul S D (inv_ne_zero hg) hy0, ordVal_inv S D g]
          have h := (y : OSh_M2 π E).2.resolve_left hy0 D hD; omega
      exact ⟨(⟨⟨g⁻¹ * (y : OSh_M2 π E).1.val⟩, hmem⟩ : OSh_M2 π _), Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))⟩
  let E_ses := P2Coh.sesOfSurj φ hsurj
  have hchi := P2CechCore7000.chi_add_of_ses E_ses
  have hker0 : P2Coh.chi (P2Coh.kerCoh φ) = 0 := by
    have hker_m0 : ∀ z : (P2Coh.kerCoh φ).M0, z = 0 := fun z => by
      have h0 : φ.f0 z.1 = 0 := z.2
      have hv : g * (z.1 : OSh_M0 π _).1.val = 0 := congr_arg (fun w : OSh_M0 π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m1 : ∀ z : (P2Coh.kerCoh φ).M1, z = 0 := fun z => by
      have h0 : φ.f1 z.1 = 0 := z.2
      have hv : g * (z.1 : OSh_M1 π _).1.val = 0 := congr_arg (fun w : OSh_M1 π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m2 : ∀ z : (P2Coh.kerCoh φ).M2, z = 0 := fun z => by
      have h0 : φ.f2 z.1 = 0 := z.2
      have hv : g * (z.1 : OSh_M2 π _).1.val = 0 := congr_arg (fun w : OSh_M2 π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m01 : ∀ z : (P2Coh.kerCoh φ).M01, z = 0 := fun z => by
      have h0 : φ.f01 z.1 = 0 := z.2
      have hv : g * (z.1 : OSh_M01 π _).1.val = 0 := congr_arg (fun w : OSh_M01 π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m02 : ∀ z : (P2Coh.kerCoh φ).M02, z = 0 := fun z => by
      have h0 : φ.f02 z.1 = 0 := z.2
      have hv : g * (z.1 : OSh_M02 π _).1.val = 0 := congr_arg (fun w : OSh_M02 π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m12 : ∀ z : (P2Coh.kerCoh φ).M12, z = 0 := fun z => by
      have h0 : φ.f12 z.1 = 0 := z.2
      have hv : g * (z.1 : OSh_M12 π _).1.val = 0 := congr_arg (fun w : OSh_M12 π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m012 : ∀ z : (P2Coh.kerCoh φ).M012, z = 0 := fun z => by
      have h0 : φ.f012 z.1 = 0 := z.2
      have hv : g * (z.1 : sectSubmodTop π _).1.val = 0 := congr_arg (fun w : sectSubmodTop π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hs0 : Subsingleton (P2Coh.H0 (P2Coh.kerCoh φ)) := ⟨fun a b => Subtype.ext (by
      have hzero : ∀ z : P2Coh.H0 (P2Coh.kerCoh φ), z.1 = 0 := fun z =>
        Prod.ext (hker_m0 z.1.1) (Prod.ext (hker_m1 z.1.2.1) (hker_m2 z.1.2.2))
      rw [hzero a, hzero b])⟩
    have hs1 : Subsingleton (P2Coh.H1 (P2Coh.kerCoh φ)) := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      congr 1; apply Subtype.ext
      have hzero : ∀ z : P2Coh.C1 (P2Coh.kerCoh φ), z = 0 := fun z =>
        Prod.ext (hker_m01 z.1) (Prod.ext (hker_m02 z.2.1) (hker_m12 z.2.2))
      rw [hzero x.1, hzero y.1]⟩
    have hs2 : Subsingleton (P2Coh.H2 (P2Coh.kerCoh φ)) := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      congr 1; rw [hker_m012 x, hker_m012 y]⟩
    unfold P2Coh.chi
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton,
      Module.finrank_zero_of_subsingleton]; simp
  rw [hker0, zero_add] at hchi
  exact hchi

end OSheafDef

/-! ## Section 3: Chart Prime Localization & Exact-Order Local Sections -/

section ChartPrimeLoc

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- Every prime divisor `D` with `π.B a ≤ D.1` equals the localization `locSubalgebra (π.B a) q_D`
at its center `q_D = m_D ∩ π.B a`, and `q_D` has height 1! -/
lemma locSubalgebra_B_eq_primeDiv {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (D : S.toProjModel.PrimeDiv) (hBa : π.B a ≤ D.1) :
    let q_D : Ideal (π.B a) := (maximalIdeal D.1).comap (Subalgebra.inclusion hBa).toRingHom
    q_D.IsPrime ∧ q_D.height = 1 ∧ D.1 = locSubalgebra (π.B a) q_D := by
  intro q_D
  have hq_prime : q_D.IsPrime := Ideal.IsPrime.comap _
  have : IsFractionRing (π.B a) K := π.B_isFractionRing a
  have hq_ne_bot : q_D ≠ ⊥ := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D.1
    have hϖ0 : ϖ.1 ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    obtain ⟨r, s, hs, hEq⟩ := IsFractionRing.div_surjective (A := π.B a) ϖ.1
    have hs0 : s.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
    have hr_eq : r.1 = ϖ.1 * s.1 := by
      have h1 : r.1 / s.1 = ϖ.1 := hEq; rw [div_eq_iff hs0] at h1; exact h1
    have hr0 : r ≠ 0 := fun h0 => mul_ne_zero hϖ0 hs0 (by rw [← hr_eq, h0]; rfl)
    have hr_in : r ∈ q_D := by
      change (⟨r.1, hBa r.2⟩ : D.1) ∈ maximalIdeal D.1
      have : (⟨r.1, hBa r.2⟩ : D.1) = ϖ * ⟨s.1, hBa s.2⟩ := Subtype.ext hr_eq
      rw [this]
      exact (maximalIdeal D.1).mul_mem_right _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
    intro hbot; rw [hbot] at hr_in; exact hr0 hr_in
  have hq_nmax : ¬ q_D.IsMaximal := by
    intro hmax
    have : Algebra.FiniteType C (π.B a) := π.B_finiteType a
    have : IsLocalRing (locSubalgebra (π.B a) q_D) := locSubalgebra_isLocalRing (π.B a) q_D
    have hsurjC : Function.Surjective (algebraMap C (IsLocalRing.ResidueField (locSubalgebra (π.B a) q_D))) :=
      (ProjModel.isMaximal_iff_residueField_surjective (π.B a) q_D).mp hmax
    have hB_res : ∀ b : π.B a, ∃ c : C,
        IsLocalRing.residue D.1 ⟨b.1, hBa b.2⟩ = algebraMap C (IsLocalRing.ResidueField D.1) c := by
      intro b
      obtain ⟨c, hc⟩ := hsurjC (IsLocalRing.residue (locSubalgebra (π.B a) q_D)
        ⟨b.1, ⟨b, 1, hq_prime.one_notMem, by simp⟩⟩)
      refine ⟨c, ?_⟩
      have hdiff : (⟨b.1 - algebraMap C K c, (locSubalgebra (π.B a) q_D).sub_mem
          ⟨b, 1, hq_prime.one_notMem, by simp⟩ ((locSubalgebra (π.B a) q_D).algebraMap_mem c)⟩ :
          locSubalgebra (π.B a) q_D) ∈ maximalIdeal (locSubalgebra (π.B a) q_D) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change IsLocalRing.residue _ _ = 0
        rw [show (⟨b.1 - algebraMap C K c, _⟩ : locSubalgebra (π.B a) q_D) =
          ⟨b.1, ⟨b, 1, hq_prime.one_notMem, by simp⟩⟩ - algebraMap C _ c from Subtype.ext rfl,
          map_sub, ← hc]
        exact sub_self _
      have hbc_qD : b - algebraMap C (π.B a) c ∈ q_D := by
        by_contra hnot
        have hunit : IsUnit (⟨b.1 - algebraMap C K c, (locSubalgebra (π.B a) q_D).sub_mem
            ⟨b, 1, hq_prime.one_notMem, by simp⟩ ((locSubalgebra (π.B a) q_D).algebraMap_mem c)⟩ :
            locSubalgebra (π.B a) q_D) := isUnit_iff_exists_inv.mpr
          ⟨⟨(b.1 - algebraMap C K c)⁻¹, ⟨1, b - algebraMap C (π.B a) c, hnot, by simp⟩⟩,
            Subtype.ext (mul_inv_cancel₀ fun h0 => hnot (by
              have : b - algebraMap C (π.B a) c = 0 := Subtype.ext h0
              rw [this]; exact q_D.zero_mem))⟩
        exact (IsLocalRing.mem_maximalIdeal _).mp hdiff hunit
      have hbc_mD : (⟨b.1, hBa b.2⟩ : D.1) - algebraMap C D.1 c ∈ maximalIdeal D.1 := hbc_qD
      have h0 : IsLocalRing.residue D.1 ((⟨b.1, hBa b.2⟩ : D.1) - algebraMap C D.1 c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hbc_mD
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨j₀, q₀, hq₀_p, _, hq₀_nmax, hD_eq⟩ := D.2
    have hAj₀_le : S.affineChart j₀ ≤ D.1 := by
      rw [hD_eq]; exact fun x hx => ⟨⟨x, hx⟩, 1, hq₀_p.one_notMem, by simp⟩
    have hA_res : ∀ x : S.affineChart j₀, ∃ c : C,
        IsLocalRing.residue D.1 ⟨x.1, hAj₀_le x.2⟩ = algebraMap C (IsLocalRing.ResidueField D.1) c := by
      obtain ⟨c₀, hc₀⟩ := hB_res ⟨S.coords j₀ / π.y a, π.ratio_g_mem_B a j₀⟩
      have hc₀_ne : c₀ ≠ 0 := by
        intro h0; rw [h0, map_zero] at hc₀
        have hmem : (⟨S.coords j₀ / π.y a, hBa (π.ratio_g_mem_B a j₀)⟩ : D.1) ∈ maximalIdeal D.1 :=
          Ideal.Quotient.eq_zero_iff_mem.mp hc₀
        have hy_in : π.y a / S.coords j₀ ∈ D.1 := hAj₀_le (linFormK_div_mem_affineChart S.toProjModel (π.coeff a) j₀)
        have h1 : (1 : D.1) = ⟨S.coords j₀ / π.y a, hBa (π.ratio_g_mem_B a j₀)⟩ * ⟨π.y a / S.coords j₀, hy_in⟩ :=
          Subtype.ext (by change 1 = (S.coords j₀ / π.y a) * (π.y a / S.coords j₀); field_simp [S.coords_ne_zero j₀, π.y_ne0 a])
        have h1m : (1 : D.1) ∈ maximalIdeal D.1 := by rw [h1]; exact (maximalIdeal D.1).mul_mem_right _ hmem
        exact (maximalIdeal.isMaximal D.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      have hall : ∀ y (hy : y ∈ S.affineChart j₀), ∃ c : C,
          IsLocalRing.residue D.1 ⟨y, hAj₀_le hy⟩ = algebraMap C (IsLocalRing.ResidueField D.1) c := by
        intro y hy
        refine Algebra.adjoin_induction
          (p := fun z hz => ∃ c : C, IsLocalRing.residue D.1 ⟨z, hAj₀_le hz⟩ = algebraMap C _ c)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨i, rfl⟩
          obtain ⟨ci, hci⟩ := hB_res ⟨S.coords i / π.y a, π.ratio_g_mem_B a i⟩
          refine ⟨ci / c₀, ?_⟩
          have hmul : (⟨S.coords i / S.coords j₀, hAj₀_le (S.toProjModel.ratio_mem_affineChart i j₀)⟩ : D.1) *
              ⟨S.coords j₀ / π.y a, hBa (π.ratio_g_mem_B a j₀)⟩ =
              ⟨S.coords i / π.y a, hBa (π.ratio_g_mem_B a i)⟩ := Subtype.ext (by
            change (S.coords i / S.coords j₀) * (S.coords j₀ / π.y a) = S.coords i / π.y a
            field_simp [S.coords_ne_zero j₀, π.y_ne0 a])
          have hres_mul := congr_arg (IsLocalRing.residue D.1) hmul
          rw [map_mul, hc₀, hci] at hres_mul
          have hc₀_L : algebraMap C (IsLocalRing.ResidueField D.1) c₀ ≠ 0 := (map_ne_zero _).mpr hc₀_ne
          apply mul_right_cancel₀ hc₀_L
          rw [hres_mul, ← map_mul, div_mul_cancel₀ _ hc₀_ne]
        · intro c; exact ⟨c, rfl⟩
        · rintro u v hu hv ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
          refine ⟨c₁ + c₂, ?_⟩
          have : (⟨u + v, hAj₀_le ((S.affineChart j₀).add_mem hu hv)⟩ : D.1) = ⟨u, hAj₀_le hu⟩ + ⟨v, hAj₀_le hv⟩ := rfl
          rw [this, map_add, h₁, h₂, map_add]
        · rintro u v hu hv ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
          refine ⟨c₁ * c₂, ?_⟩
          have : (⟨u * v, hAj₀_le ((S.affineChart j₀).mul_mem hu hv)⟩ : D.1) = ⟨u, hAj₀_le hu⟩ * ⟨v, hAj₀_le hv⟩ := rfl
          rw [this, map_mul, h₁, h₂, map_mul]
      intro x; exact hall x.1 x.2
    have hsurj_D : Function.Surjective (algebraMap C (IsLocalRing.ResidueField D.1)) := by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy_mem : y.1 ∈ locSubalgebra (S.affineChart j₀) q₀ := hD_eq ▸ y.2
      obtain ⟨r, s, hs, hy_eq⟩ := hy_mem
      obtain ⟨cr, hcr⟩ := hA_res r
      obtain ⟨cs, hcs⟩ := hA_res s
      have hcs_ne : cs ≠ 0 := by
        intro h0; rw [h0, map_zero] at hcs
        have hs_m : (⟨s.1, hAj₀_le s.2⟩ : D.1) ∈ maximalIdeal D.1 := Ideal.Quotient.eq_zero_iff_mem.mp hcs
        have hsinv : s.1⁻¹ ∈ D.1 := by rw [hD_eq]; exact ⟨1, s, hs, by simp⟩
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q₀.zero_mem)
        have h1 : (1 : D.1) = ⟨s.1, hAj₀_le s.2⟩ * ⟨s.1⁻¹, hsinv⟩ := Subtype.ext (mul_inv_cancel₀ hs0).symm
        exact (maximalIdeal.isMaximal D.1).ne_top (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ (maximalIdeal D.1).mul_mem_right _ hs_m) isUnit_one)
      refine ⟨cr / cs, ?_⟩
      have hys : y * ⟨s.1, hAj₀_le s.2⟩ = ⟨r.1, hAj₀_le r.2⟩ := Subtype.ext (by
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q₀.zero_mem)
        change y.1 * s.1 = r.1; rw [hy_eq, div_mul_cancel₀ _ hs0])
      have hres := congr_arg (IsLocalRing.residue D.1) hys
      rw [map_mul, hcs, hcr] at hres
      have hcs_L : algebraMap C (IsLocalRing.ResidueField D.1) cs ≠ 0 := (map_ne_zero _).mpr hcs_ne
      apply mul_right_cancel₀ hcs_L
      rw [← map_mul, div_mul_cancel₀ _ hcs_ne, ← hres]; rfl
    exact hq₀_nmax (by
      have : Algebra.FiniteType C (S.affineChart j₀) := S.toProjModel.affineChart_finiteType j₀
      rw [ProjModel.isMaximal_iff_residueField_surjective (S.affineChart j₀) q₀]
      have : IsLocalRing (locSubalgebra (S.affineChart j₀) q₀) := locSubalgebra_isLocalRing (S.affineChart j₀) q₀
      let e : D.1 ≃ₐ[C] locSubalgebra (S.affineChart j₀) q₀ := Subalgebra.equivOfEq _ _ hD_eq
      intro z
      obtain ⟨c, hc⟩ := hsurj_D ((IsLocalRing.ResidueField.mapEquiv e.toRingEquiv).symm z)
      refine ⟨c, ?_⟩
      have h1 := congr_arg (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv) hc
      rw [RingEquiv.apply_symm_apply] at h1
      rw [← h1]
      exact (SurfaceAtlas7000.residueField_mapEquiv_algebraMap e c).symm)
  obtain ⟨m, hm_max, hq_le_m⟩ := Ideal.exists_le_maximal q_D hq_prime.ne_top
  have hq_lt_m : q_D < m := lt_of_le_of_ne hq_le_m fun h => hq_nmax (h ▸ hm_max)
  have hq_ht : q_D.height = 1 := by
    obtain ⟨P, hP⟩ := π.closedPt_of_maximal_B a m hm_max
    have : IsSmoothLocal2D P.1 := S.smooth_at P
    have hdim2 : ringKrullDim (locSubalgebra (π.B a) m) = 2 := by
      rw [← hP]; exact IsSmoothLocal2D.ringKrullDim_eq_two (R := P.1)
    let _ : Algebra (π.B a) (locSubalgebra (π.B a) m) :=
      (Subalgebra.inclusion (show π.B a ≤ locSubalgebra (π.B a) m from
        fun x hx => ⟨⟨x, hx⟩, 1, hm_max.isPrime.one_notMem, by simp⟩)).toAlgebra
    have : IsLocalization.AtPrime (locSubalgebra (π.B a) m) m := locSubalgebra_isLocalization (π.B a) m
    let eM : Localization.AtPrime m ≃+* locSubalgebra (π.B a) m :=
      (IsLocalization.algEquiv m.primeCompl (Localization.AtPrime m) (locSubalgebra (π.B a) m)).toRingEquiv
    have hm_ht : m.height = 2 := by
      have h := IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
      rw [ringKrullDim_eq_of_ringEquiv eM, hdim2] at h
      exact WithBot.coe_injective h.symm
    have hq_ge1 : 1 ≤ q_D.height := by
      have : (⊥ : Ideal (π.B a)).IsPrime := Ideal.isPrime_bot
      have hlt : (⊥ : Ideal (π.B a)) < q_D := lt_of_le_of_ne bot_le hq_ne_bot.symm
      calc (1 : ℕ∞) = 0 + 1 := (zero_add 1).symm
        _ ≤ (⊥ : Ideal (π.B a)).height + 1 := add_le_add zero_le le_rfl
        _ ≤ q_D.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have hq_le1 : q_D.height ≤ 1 := by
      have : m.IsPrime := hm_max.isPrime
      have hlt2 : q_D.height + 1 ≤ m.height := Ideal.height_add_one_le_of_lt_of_isPrime hq_lt_m
      rw [hm_ht] at hlt2
      cases hq : q_D.height with
      | top => rw [hq] at hlt2; simp at hlt2
      | coe k =>
        rw [hq] at hlt2
        have hk : k + 1 ≤ 2 := by exact_mod_cast hlt2
        exact_mod_cast (show k ≤ 1 by omega)
    exact le_antisymm hq_le1 hq_ge1
  obtain ⟨D₀, hD₀⟩ := π.primeDiv_of_height_one_B a q_D hq_ht
  have hD₀_le : D₀.1 ≤ D.1 := by
    rw [hD₀]
    rintro x ⟨r, s, hs, rfl⟩
    have hs_u : IsUnit (⟨s.1, hBa s.2⟩ : D.1) := by
      by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨u, hu⟩ := hs_u
    have hsinv : s.1⁻¹ ∈ D.1 := by
      have h1 : s.1 * (u⁻¹ : (D.1)ˣ).1.1 = 1 := by
        have := congr_arg Subtype.val u.mul_inv
        change u.1.1 * (u⁻¹ : (D.1)ˣ).1.1 = 1 at this
        rwa [← congr_arg Subtype.val hu]
      rw [inv_eq_of_mul_eq_one_right h1]; exact (u⁻¹ : (D.1)ˣ).1.2
    rw [div_eq_mul_inv]; exact D.1.mul_mem (hBa r.2) hsinv
  have hD₀_m : ∀ x : D₀.1, x ∈ maximalIdeal D₀.1 → (⟨x.1, hD₀_le x.2⟩ : D.1) ∈ maximalIdeal D.1 := by
    intro x hx
    have hx_mem : x.1 ∈ locSubalgebra (π.B a) q_D := hD₀ ▸ x.2
    obtain ⟨r, s, hs, hEq⟩ := hx_mem
    have hr_qD : r ∈ q_D := by
      by_contra hr_not
      have hxu : IsUnit x := isUnit_iff_exists_inv.mpr ⟨⟨s.1 / r.1, hD₀.symm ▸ ⟨s, r, hr_not, rfl⟩⟩, Subtype.ext (by
        have hr0 : r.1 ≠ 0 := fun h0 => hr_not (by rw [show r = 0 from Subtype.ext h0]; exact q_D.zero_mem)
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q_D.zero_mem)
        change x.1 * (s.1 / r.1) = 1; rw [hEq]; field_simp [hr0, hs0])⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
    have hs_u : IsUnit (⟨s.1, hBa s.2⟩ : D.1) := by
      by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨u, hu⟩ := hs_u
    have hsinv : s.1⁻¹ ∈ D.1 := by
      have h1 : s.1 * (u⁻¹ : (D.1)ˣ).1.1 = 1 := by
        have := congr_arg Subtype.val u.mul_inv
        change u.1.1 * (u⁻¹ : (D.1)ˣ).1.1 = 1 at this
        rwa [← congr_arg Subtype.val hu]
      rw [inv_eq_of_mul_eq_one_right h1]; exact (u⁻¹ : (D.1)ˣ).1.2
    have hmul : (⟨x.1, hD₀_le x.2⟩ : D.1) = ⟨r.1, hBa r.2⟩ * ⟨s.1⁻¹, hsinv⟩ := Subtype.ext (by
      change x.1 = r.1 * s.1⁻¹; rw [hEq, div_eq_mul_inv])
    rw [hmul]; exact (maximalIdeal D.1).mul_mem_right _ hr_qD
  have hD_eq_D₀ : D.1 = D₀.1 := by
    refine le_antisymm (fun x hx => ?_) hD₀_le
    by_contra hx_not
    have hxinv : x⁻¹ ∈ dvrValuationSubring D₀.1 := (dvrValuationSubring D₀.1).mem_or_inv_mem x |>.resolve_left hx_not
    have hxm0 : (⟨x⁻¹, hxinv⟩ : D₀.1) ∈ maximalIdeal D₀.1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨u, hu'⟩ := hu
      have hx_in : x ∈ D₀.1 := by
        have h1 : x⁻¹ * (u⁻¹ : (D₀.1)ˣ).1.1 = 1 := by
          have := congr_arg Subtype.val u.mul_inv
          change u.1.1 * (u⁻¹ : (D₀.1)ˣ).1.1 = 1 at this
          have hu_val : u.1.1 = x⁻¹ := congr_arg Subtype.val hu'
          rwa [← hu_val]
        have hx0 : x ≠ 0 := fun h0 => hx_not (h0 ▸ D₀.1.zero_mem)
        have heq : (u⁻¹ : (D₀.1)ˣ).1.1 = x := by
          have := congr_arg (x * ·) h1
          rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul, mul_one] at this; exact this
        exact heq ▸ (u⁻¹ : (D₀.1)ˣ).1.2
      exact hx_not hx_in
    have hxmD := hD₀_m ⟨x⁻¹, hxinv⟩ hxm0
    have hx0 : x ≠ 0 := fun h0 => hx_not (h0 ▸ D₀.1.zero_mem)
    have h1 : (1 : D.1) = ⟨x, hx⟩ * ⟨x⁻¹, hD₀_le hxinv⟩ := Subtype.ext (mul_inv_cancel₀ hx0).symm
    exact (maximalIdeal.isMaximal D.1).ne_top (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ (maximalIdeal D.1).mul_mem_left _ hxmD) isUnit_one)
  exact ⟨hq_prime, hq_ht, hD_eq_D₀.trans hD₀⟩

/-- Exact-order chart section: given `D` with `π.B a ≤ D.1` and any divisor `E`, there exists
`x ∈ Kˣ` such that `S.ordVal D x = -E D` and `∀ D', π.B a ≤ D'.1 → -E D' ≤ S.ordVal D' x`! -/
lemma exists_chart_section_exact_ord {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (E : S.Div) (D : S.toProjModel.PrimeDiv) (hBa : π.B a ≤ D.1) :
    ∃ x : K, x ≠ 0 ∧ S.ordVal D x = -E D ∧
      ∀ D' : S.toProjModel.PrimeDiv, π.B a ≤ D'.1 → -E D' ≤ S.ordVal D' x := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D.1
  have hϖ0 : ϖ.1 ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hϖ_ord : S.ordVal D ϖ.1 = 1 := ordVal_irreducible S D hϖ
  let x₀ : K := ϖ.1 ^ (-E D)
  have hx₀0 : x₀ ≠ 0 := zpow_ne_zero _ hϖ0
  have hx₀_ordD : S.ordVal D x₀ = -E D := by
    rw [ordVal_zpow S D hϖ0 (-E D), hϖ_ord, mul_one]
  let q_D : Ideal (π.B a) := (maximalIdeal D.1).comap (Subalgebra.inclusion hBa).toRingHom
  obtain ⟨hqD_prime, _, hD_loc⟩ := locSubalgebra_B_eq_primeDiv π a D hBa
  have hex_sep : ∀ D' : S.toProjModel.PrimeDiv, D' ≠ D → π.B a ≤ D'.1 →
      ∃ s : π.B a, s ∉ q_D ∧ 1 ≤ S.ordVal D' s.1 := by
    intro D' hne hBa'
    let q_D' : Ideal (π.B a) := (maximalIdeal D'.1).comap (Subalgebra.inclusion hBa').toRingHom
    obtain ⟨hqD'_p, hqD'_ht, hD'_loc⟩ := locSubalgebra_B_eq_primeDiv π a D' hBa'
    have hnot_le : ¬ q_D' ≤ q_D := by
      intro hle
      have hq_eq : q_D' = q_D := by
        by_contra hqne
        have hlt : q_D' < q_D := lt_of_le_of_ne hle hqne
        have hht_le : q_D'.height + 1 ≤ q_D.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
        have hqD_ht : q_D.height = 1 := (locSubalgebra_B_eq_primeDiv π a D hBa).2.1
        rw [hqD'_ht, hqD_ht] at hht_le
        have h21 : (2 : ℕ) ≤ 1 := by exact_mod_cast hht_le
        omega
      have hD_eq : D'.1 = D.1 := by
        rw [hD'_loc, hD_loc]
        ext x
        change (∃ r s : π.B a, s ∉ q_D' ∧ x = r.1 / s.1) ↔ (∃ r s : π.B a, s ∉ q_D ∧ x = r.1 / s.1)
        rw [hq_eq]
      exact hne (Subtype.ext hD_eq)
    have ⟨s, hs_in, hs_not⟩ : ∃ s, s ∈ q_D' ∧ s ∉ q_D := by
      by_contra hall; push Not at hall; exact hnot_le hall
    have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by rw [show s = 0 from Subtype.ext h0]; exact q_D.zero_mem)
    have hord_pos : 1 ≤ S.ordVal D' s.1 := by
      have hnn := (ordVal_nonneg_iff S D' hs0).mpr (hBa' s.2)
      have hne0 : S.ordVal D' s.1 ≠ 0 := fun h0 => by
        obtain ⟨_, hu⟩ := (ordVal_eq_zero_iff_unit S D' hs0).mp h0
        exact (IsLocalRing.mem_maximalIdeal _).mp hs_in hu
      omega
    exact ⟨s, hs_not, hord_pos⟩
  let S_bad : Finset S.toProjModel.PrimeDiv :=
    (((S.principalDiv x₀).support ∪ E.support).erase D).filter fun D' => π.B a ≤ D'.1
  let s_of : S.toProjModel.PrimeDiv → π.B a := fun D' =>
    if h : D' ≠ D ∧ π.B a ≤ D'.1 then (hex_sep D' h.1 h.2).choose else 1
  have hs_not_qD : ∀ D', s_of D' ∉ q_D := fun D' => by
    dsimp only [s_of]; split_ifs with h
    · exact (hex_sep D' h.1 h.2).choose_spec.1
    · exact hqD_prime.one_notMem
  have hs_ne0 : ∀ D', (s_of D').1 ≠ 0 := fun D' h0 =>
    hs_not_qD D' (by rw [show s_of D' = 0 from Subtype.ext h0]; exact q_D.zero_mem)
  let s_prod : π.B a := ∏ D' ∈ S_bad, (s_of D') ^ (-E D' - S.ordVal D' x₀).toNat
  have hs_prod_not_qD : s_prod ∉ q_D := by
    have hprod_not : ∀ T : Finset S.toProjModel.PrimeDiv,
        (∏ D' ∈ T, (s_of D') ^ (-E D' - S.ordVal D' x₀).toNat) ∉ q_D := fun T => by
      induction T using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact hqD_prime.one_notMem
      | insert D' T hD' ih =>
        rw [Finset.prod_insert hD']
        exact fun hmem => (hqD_prime.mem_or_mem hmem).elim
          (fun hp => hs_not_qD D' (hqD_prime.mem_of_pow_mem _ hp)) ih
    exact hprod_not S_bad
  have hs_prod_val : s_prod.1 = ∏ D' ∈ S_bad, (s_of D').1 ^ (-E D' - S.ordVal D' x₀).toNat := by
    change (π.B a).val _ = _
    rw [map_prod (π.B a).val]; exact Finset.prod_congr rfl fun D' _ => map_pow (π.B a).val _ _
  have hs_prod_ne0 : s_prod.1 ≠ 0 := fun h0 =>
    hs_prod_not_qD (by rw [show s_prod = 0 from Subtype.ext h0]; exact q_D.zero_mem)
  have hs_prod_ordD : S.ordVal D s_prod.1 = 0 := by
    refine (ordVal_eq_zero_iff_unit S D hs_prod_ne0).mpr ⟨hBa s_prod.2, ?_⟩
    by_contra hnu; exact hs_prod_not_qD ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  refine ⟨s_prod.1 * x₀, mul_ne_zero hs_prod_ne0 hx₀0, ?_, fun D' hBa' => ?_⟩
  · rw [ordVal_mul S D hs_prod_ne0 hx₀0, hs_prod_ordD, hx₀_ordD, zero_add]
  · rw [ordVal_mul S D' hs_prod_ne0 hx₀0]
    by_cases hEqD : D' = D
    · subst hEqD; rw [hs_prod_ordD, hx₀_ordD, zero_add]
    · by_cases hmem : D' ∈ S_bad
      · have hprod_ord : ∀ T : Finset S.toProjModel.PrimeDiv,
            S.ordVal D' (∏ D'' ∈ T, (s_of D'').1 ^ (-E D'' - S.ordVal D'' x₀).toNat) =
              ∑ D'' ∈ T, ((-E D'' - S.ordVal D'' x₀).toNat : ℤ) * S.ordVal D' (s_of D'').1 := fun T => by
          induction T using Finset.induction_on with
          | empty => simp [ordVal_one]
          | insert D'' T hD'' ih =>
            rw [Finset.prod_insert hD'', Finset.sum_insert hD'']
            have h1 := pow_ne_zero (-E D'' - S.ordVal D'' x₀).toNat (hs_ne0 D'')
            have h2 : (∏ D₃ ∈ T, (s_of D₃).1 ^ (-E D₃ - S.ordVal D₃ x₀).toNat) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun D₃ _ => pow_ne_zero (-E D₃ - S.ordVal D₃ x₀).toNat (hs_ne0 D₃)
            rw [ordVal_mul S D' h1 h2, ordVal_pow S D' (hs_ne0 D'')]; exact congr_arg (_ + ·) ih
        have hnn : ∀ D'' ∈ S_bad, 0 ≤ ((-E D'' - S.ordVal D'' x₀).toNat : ℤ) * S.ordVal D' (s_of D'').1 := fun D'' _ =>
          mul_nonneg (Nat.cast_nonneg _) ((ordVal_nonneg_iff S D' (hs_ne0 D'')).mpr (hBa' (s_of D'').2))
        have hsD'_pos : 1 ≤ S.ordVal D' (s_of D').1 := by
          dsimp only [s_of]; split_ifs with h
          · exact (hex_sep D' hEqD hBa').choose_spec.2
          · exact absurd ⟨hEqD, hBa'⟩ h
        have hterm : -E D' - S.ordVal D' x₀ ≤ ((-E D' - S.ordVal D' x₀).toNat : ℤ) * S.ordVal D' (s_of D').1 := by
          calc -E D' - S.ordVal D' x₀ ≤ ((-E D' - S.ordVal D' x₀).toNat : ℤ) := Int.self_le_toNat _
            _ = ((-E D' - S.ordVal D' x₀).toNat : ℤ) * 1 := (mul_one _).symm
            _ ≤ ((-E D' - S.ordVal D' x₀).toNat : ℤ) * S.ordVal D' (s_of D').1 :=
              mul_le_mul_of_nonneg_left hsD'_pos (Nat.cast_nonneg _)
        have hge : -E D' - S.ordVal D' x₀ ≤ S.ordVal D' s_prod.1 := by
          rw [hs_prod_val, hprod_ord S_bad]; exact le_trans hterm (Finset.single_le_sum hnn hmem)
        omega
      · have hnot_in : D' ∉ (S.principalDiv x₀).support ∪ E.support := fun hu =>
          hmem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hEqD, hu⟩, hBa'⟩)
        have hord0 : S.ordVal D' x₀ = 0 := by
          have h0 := Finsupp.notMem_support_iff.mp (fun h => hnot_in (Finset.mem_union_left _ h))
          rwa [S.principalDiv_apply hx₀0] at h0
        have hE0 : E D' = 0 := Finsupp.notMem_support_iff.mp (fun h => hnot_in (Finset.mem_union_right _ h))
        have hsnn : 0 ≤ S.ordVal D' s_prod.1 := (ordVal_nonneg_iff S D' hs_prod_ne0).mpr (hBa' s_prod.2)
        omega

end ChartPrimeLoc

/-! ## Section 4: Direct Laurent-Series Duality (`h²(E) ≤ h⁰(M - E)`) -/

section LaurentDualityBase

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

/-- Rational function field `F₀ = C(u, v) ⊆ K` of `ℙ²_C`. -/
def F0 {S : SmoothProjSurface C K} (π : P2Projection S) : IntermediateField C K :=
  IntermediateField.adjoin C ({π.u, π.v} : Set K)

lemma laurEmbed_mem_F0 {S : SmoothProjSurface C K} (π : P2Projection S) (f : Laur2 C) :
    laurEmbed π f ∈ F0 π := by
  rw [laurEmbed_apply]
  refine (F0 π).sum_mem fun p _ => (F0 π).mul_mem ((F0 π).algebraMap_mem _) ?_
  have hu : π.u ∈ F0 π := IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hv : π.v ∈ F0 π := IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
  exact (F0 π).mul_mem ((F0 π).toSubfield.zpow_mem hu p.1) ((F0 π).toSubfield.zpow_mem hv p.2)

lemma P_le_F0 {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3) :
    π.P a ≤ (F0 π).toSubalgebra := by
  intro x hx
  fin_cases a
  · obtain ⟨f, rfl⟩ := mem_P0_exists_A0 π hx; exact laurEmbed_mem_F0 π f.1
  · obtain ⟨f, rfl⟩ := mem_P1_exists_A1 π hx; exact laurEmbed_mem_F0 π f.1
  · obtain ⟨f, rfl⟩ := mem_P2_exists_A2 π hx; exact laurEmbed_mem_F0 π f.1

/-- Every nonzero element `q ∈ π.B a` divides a nonzero element `c ∈ π.P a` inside `π.B a`
(from integrality of `π.B a` over `π.P a`!). -/
private lemma exists_nonzero_multiple_in_P {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (q : π.B a) (hq : q ≠ 0) :
    ∃ (c : π.P a) (d : π.B a), c ≠ 0 ∧ q.1 * d.1 = c.1 := by
  let _ : Algebra (π.P a) (π.B a) := π.instAlgebraPB a
  have hfin : Module.Finite (π.P a) (π.B a) := π.B_finite_over_P a
  have hint : IsIntegral (π.P a) q := (Algebra.IsIntegral.of_finite (π.P a) (π.B a)).1 q
  -- Take a minimal-degree nonzero polynomial `p ∈ (π.P a)[X]` annihilating `q` (using `Nat.find`).
  have hex : ∃ n : ℕ, ∃ p : Polynomial (π.P a), p ≠ 0 ∧ p.natDegree = n ∧
      Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p = 0 := by
    obtain ⟨p, hp_mon, hp_ev⟩ := hint
    exact ⟨p.natDegree, p, hp_mon.ne_zero, rfl, hp_ev⟩
  classical
  let n := Nat.find hex
  obtain ⟨p, hp0, hp_deg, hp_ev⟩ := Nat.find_spec hex
  have hc0_ne : p.coeff 0 ≠ 0 := by
    intro hc0
    -- Write `p = X * p₁`; since `q ≠ 0` and `π.B a` is a domain, `p₁(q) = 0` with smaller `natDegree`, contradicting minimality!
    have hX_dvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨p₁, hp₁⟩ := hX_dvd
    have hp₁_ne : p₁ ≠ 0 := fun h0 => hp0 (by rw [hp₁, h0, mul_zero])
    have hp₁_ev : Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p₁ = 0 := by
      have hmul : q * Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p₁ = 0 := by
        have h1 := Polynomial.eval₂_mul (algebraMap (π.P a) (π.B a)) q (p := Polynomial.X) (q := p₁)
        rw [Polynomial.eval₂_X, ← hp₁, hp_ev] at h1
        exact h1.symm
      exact (mul_eq_zero.mp hmul).resolve_left hq
    have hdeg_lt : p₁.natDegree < n := by
      change p₁.natDegree < Nat.find hex
      rw [← hp_deg, hp₁, Polynomial.natDegree_X_mul hp₁_ne]; omega
    exact Nat.find_min hex hdeg_lt ⟨p₁, hp₁_ne, rfl, hp₁_ev⟩
  -- Write `p = C (p.coeff 0) + X * p₁` (`p₁ = p.divX`), so `q * (-p₁(q)) = p.coeff 0`!
  have hdecomp : p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
    ext k; cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul]
  have hev' : algebraMap (π.P a) (π.B a) (p.coeff 0) + q * Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p.divX = 0 := by
    have h := hp_ev
    conv_lhs at h => rw [hdecomp]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X] at h
    exact h
  refine ⟨p.coeff 0, -(Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p.divX), hc0_ne, ?_⟩
  have h1 : q * -(Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p.divX) = algebraMap (π.P a) (π.B a) (p.coeff 0) := by
    rw [mul_neg]; exact eq_neg_of_add_eq_zero_right (by rw [add_comm]; exact hev') |>.symm
  exact congr_arg Subtype.val h1

/-- `K` is finite-dimensional over `F₀ = C(u, v)`! -/
theorem finiteDimensional_F0_K {S : SmoothProjSurface C K} (π : P2Projection S) :
    FiniteDimensional (F0 π) K := by
  let _ : Algebra (π.P 0) (π.B 0) := π.instAlgebraPB 0
  have hfin : Module.Finite (π.P 0) (π.B 0) := π.B_finite_over_P 0
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := π.P 0) (M := π.B 0)
  have hspan_B : ∀ b : π.B 0, b.1 ∈ Submodule.span (F0 π) (Set.range fun i => (g i).1) := fun b => by
    have hb : b ∈ Submodule.span (π.P 0) (Set.range g) := by rw [hg]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hb
    obtain ⟨c, hc⟩ := hb
    have hval : b.1 = ∑ i : Fin n, (c i).1 * (g i).1 := by
      rw [← hc, Finsupp.sum_fintype c (fun i a => a • g i) (fun _ => zero_smul _ _)]
      change (π.B 0).val (∑ i, _) = _
      rw [map_sum (π.B 0).val]; rfl
    rw [hval]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hci : (c i).1 ∈ F0 π := P_le_F0 π 0 (c i).2
    change (⟨(c i).1, hci⟩ : F0 π) • (g i).1 ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have htop : Submodule.span (F0 π) (Set.range fun i => (g i).1) = ⊤ := top_unique fun z _ => by
    have : IsFractionRing (π.B 0) K := π.B_isFractionRing 0
    obtain ⟨r, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := π.B 0) z
    obtain ⟨c, d, hc0, hqd⟩ := exists_nonzero_multiple_in_P π 0 q (nonZeroDivisors.ne_zero hq)
    have hqK : q.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hq (Subtype.ext h0)
    have hcK : c.1 ≠ 0 := fun h0 => hc0 (Subtype.ext h0)
    have hdK : d.1 ≠ 0 := fun h0 => hcK (by rw [← hqd, h0, mul_zero])
    have hz_eq : r.1 / q.1 = c.1⁻¹ * (r * d).1 := by
      change r.1 / q.1 = c.1⁻¹ * (r.1 * d.1)
      rw [← hqd]; field_simp [hqK, hdK]
    change r.1 / q.1 ∈ _
    rw [hz_eq]
    have hcinv : c.1⁻¹ ∈ F0 π := (F0 π).inv_mem (P_le_F0 π 0 c.2)
    exact Submodule.smul_mem _ (⟨c.1⁻¹, hcinv⟩ : F0 π) (hspan_B (r * d))
  change Module.Finite (F0 π) K
  rw [Module.finite_def, ← htop]
  exact Submodule.fg_span (Set.finite_range _)

end LaurentDualityBase

section LaurentDuality

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- Auxiliary `F₀`-basis + `τ`-dual basis + fixed pole-bounding divisor `M` for `π : P2Projection S`. -/
private structure DualBasisData {S : SmoothProjSurface C K} (π : P2Projection S) where
  τ : K →ₗ[F0 π] F0 π
  pairEquiv : K ≃ₗ[F0 π] Module.Dual (F0 π) K
  pairEquiv_apply : ∀ w z : K, pairEquiv w z = τ (w * z)
  r : ℕ
  eBasis : Fin 3 → Module.Basis (Fin r) (F0 π) K
  he_mem_B : ∀ (a : Fin 3) (t : Fin r), eBasis a t ∈ π.B a
  eStar : Fin 3 → Fin r → K
  heStar_exp : ∀ (a : Fin 3) (z : K), z = ∑ t : Fin r, (τ (z * eBasis a t)).1 * eStar a t
  M : S.Div
  hM_bound : ∀ (a : Fin 3) (t : Fin r) (D : S.toProjModel.PrimeDiv),
    eStar a t ≠ 0 → -M D ≤ S.ordVal D (eStar a t)

/-- Build a fixed effective divisor `M : S.Div` bounding the poles of any finite family `f : ι → K`. -/
private def poleBoundDiv {S : SmoothProjSurface C K} {ι : Type*} [Fintype ι] (f : ι → K) :
    { M : S.Div // ∀ (i : ι) (D : S.toProjModel.PrimeDiv), f i ≠ 0 → -M D ≤ S.ordVal D (f i) } := by
  classical
  let suppM : Finset S.toProjModel.PrimeDiv :=
    Finset.univ.biUnion fun i => (S.principalDiv (f i)).support
  let supVal (D : S.toProjModel.PrimeDiv) : ℕ :=
    Finset.univ.sup fun i => (-S.ordVal D (f i)).toNat
  let M : S.Div := Finsupp.onFinset suppM (fun D => (supVal D : ℤ)) (fun D hD => by
    by_contra hnot
    have hall0 : ∀ i : ι, (-S.ordVal D (f i)).toNat = 0 := fun i => by
      by_cases hf0 : f i = 0
      · simp [hf0, SmoothProjSurface.ordVal, dvrOrd]
      · have hnot' : D ∉ (S.principalDiv (f i)).support := fun hm =>
          hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)
        have h0 := Finsupp.notMem_support_iff.mp hnot'
        rw [S.principalDiv_apply hf0] at h0; simp [h0]
    have hsup0 : supVal D = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => le_of_eq (hall0 i))
    rw [hsup0, Nat.cast_zero] at hD; exact hD rfl)
  refine ⟨M, fun i D _ => ?_⟩
  have hM_val : M D = (supVal D : ℤ) := Finsupp.onFinset_apply
  have hle : (-S.ordVal D (f i)).toNat ≤ supVal D :=
    Finset.le_sup (f := fun j : ι => (-S.ordVal D (f j)).toNat) (Finset.mem_univ i)
  calc -M D = -(supVal D : ℤ) := by rw [hM_val]
    _ ≤ -((-S.ordVal D (f i)).toNat : ℤ) := neg_le_neg (Int.ofNat_le.mpr hle)
    _ ≤ -(-S.ordVal D (f i)) := neg_le_neg (Int.self_le_toNat _)
    _ = S.ordVal D (f i) := neg_neg _

private def mkDualBasisData {S : SmoothProjSurface C K} (π : P2Projection S) : DualBasisData π := by
  classical
  have : FiniteDimensional (F0 π) K := finiteDimensional_F0_K π
  have hτ_ex := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (F0 π) K)
    (LinearMap.ker_eq_bot.mpr (algebraMap (F0 π) K).injective)
  let τ : K →ₗ[F0 π] F0 π := hτ_ex.choose
  have hτ1 : τ 1 = 1 := by
    have h := LinearMap.congr_fun hτ_ex.choose_spec 1
    simpa using h
  let pair : K →ₗ[F0 π] Module.Dual (F0 π) K :=
    { toFun := fun w =>
        { toFun := fun z => τ (w * z)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun c x => by
            change τ (w * (c.1 * x)) = c * τ (w * x)
            rw [show w * (c.1 * x) = c • (w * x) from by change w * (c.1 * x) = c.1 * (w * x); ring, map_smul]; rfl }
      map_add' := fun w₁ w₂ => LinearMap.ext fun z => by
        change τ ((w₁ + w₂) * z) = τ (w₁ * z) + τ (w₂ * z); rw [add_mul, map_add]
      map_smul' := fun c w => LinearMap.ext fun z => by
        change τ ((c.1 * w) * z) = c * τ (w * z)
        rw [show (c.1 * w) * z = c • (w * z) from by change (c.1 * w) * z = c.1 * (w * z); ring, map_smul]; rfl }
  have hpair_inj : Function.Injective pair := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hw0
    have h1 := LinearMap.congr_fun hw w⁻¹
    change τ (w * w⁻¹) = 0 at h1
    rw [mul_inv_cancel₀ hw0, hτ1] at h1
    exact one_ne_zero h1
  have hpair_bij : Function.Bijective pair :=
    ⟨hpair_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := F0 π) (V := K)).symm).mp hpair_inj⟩
  let pairEquiv : K ≃ₗ[F0 π] Module.Dual (F0 π) K := LinearEquiv.ofBijective pair hpair_bij
  let r := Module.finrank (F0 π) K
  let b0 : Module.Basis (Fin r) (F0 π) K := Module.finBasis (F0 π) K
  have hscale : ∀ (a : Fin 3) (t : Fin r), ∃ c : π.P a, c ≠ 0 ∧ c.1 * b0 t ∈ π.B a := by
    intro a t
    have : IsFractionRing (π.B a) K := π.B_isFractionRing a
    obtain ⟨p, q, hq, hb_eq⟩ := IsFractionRing.div_surjective (A := π.B a) (b0 t)
    obtain ⟨c, d, hc0, hqd⟩ := exists_nonzero_multiple_in_P π a q (nonZeroDivisors.ne_zero hq)
    refine ⟨c, hc0, ?_⟩
    have hqK : q.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hq (Subtype.ext h0)
    have heq : c.1 * b0 t = (p * d).1 := by
      rw [← hb_eq]; change c.1 * (p.1 / q.1) = p.1 * d.1
      rw [← hqd]; field_simp [hqK]
    rw [heq]; exact (p * d).2
  let cScale (a : Fin 3) (t : Fin r) : (F0 π)ˣ :=
    Units.mk0 ⟨(hscale a t).choose.1, P_le_F0 π a (hscale a t).choose.2⟩
      (fun h0 => (hscale a t).choose_spec.1 (Subtype.ext (congr_arg (fun x : F0 π => x.1) h0)))
  let eBasis (a : Fin 3) : Module.Basis (Fin r) (F0 π) K := b0.unitsSMul (cScale a)
  have he_mem_B : ∀ (a : Fin 3) (t : Fin r), eBasis a t ∈ π.B a := fun a t => by
    dsimp only [eBasis]; rw [Module.Basis.unitsSMul_apply]
    change (cScale a t : F0 π).1 * b0 t ∈ π.B a
    exact (hscale a t).choose_spec.2
  let eStar (a : Fin 3) (t : Fin r) : K := pairEquiv.symm ((eBasis a).dualBasis t)
  have heStar_exp : ∀ (a : Fin 3) (z : K),
      z = ∑ t : Fin r, (τ (z * eBasis a t)).1 * eStar a t := fun a z => by
    apply hpair_inj
    apply (eBasis a).ext; intro s
    change τ (z * eBasis a s) = τ ((∑ t : Fin r, (τ (z * eBasis a t)).1 * eStar a t) * eBasis a s)
    rw [Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single s
      (fun t _ hne => by
        have hsm : ((τ (z * eBasis a t)).1 * eStar a t) * eBasis a s =
            (τ (z * eBasis a t)) • (eStar a t * eBasis a s) := by
          change ((τ (z * eBasis a t)).1 * eStar a t) * eBasis a s = (τ (z * eBasis a t)).1 * (eStar a t * eBasis a s); ring
        rw [hsm, map_smul]
        have hpair_st : τ (eStar a t * eBasis a s) = 0 := by
          have h := LinearMap.congr_fun (pairEquiv.apply_symm_apply ((eBasis a).dualBasis t)) (eBasis a s)
          change τ (eStar a t * eBasis a s) = (eBasis a).dualBasis t (eBasis a s) at h
          rw [h, (eBasis a).dualBasis_apply_self]; simp [hne.symm]
        rw [hpair_st, smul_zero])
      (fun h => absurd (Finset.mem_univ s) h)]
    have hsm : ((τ (z * eBasis a s)).1 * eStar a s) * eBasis a s =
        (τ (z * eBasis a s)) • (eStar a s * eBasis a s) := by
      change ((τ (z * eBasis a s)).1 * eStar a s) * eBasis a s = (τ (z * eBasis a s)).1 * (eStar a s * eBasis a s); ring
    rw [hsm, map_smul]
    have hpair_ss : τ (eStar a s * eBasis a s) = 1 := by
      have h := LinearMap.congr_fun (pairEquiv.apply_symm_apply ((eBasis a).dualBasis s)) (eBasis a s)
      change τ (eStar a s * eBasis a s) = (eBasis a).dualBasis s (eBasis a s) at h
      rw [h, (eBasis a).dualBasis_apply_self]; simp
    rw [hpair_ss, smul_eq_mul, mul_one]
  let pb := poleBoundDiv (S := S) (fun p : Fin 3 × Fin r => eStar p.1 p.2)
  exact ⟨τ, pairEquiv, fun _ _ => rfl, r, eBasis, he_mem_B, eStar, heStar_exp,
    pb.1, fun a t D hne => pb.2 (a, t) D hne⟩

private def dualLamTilde {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) : (OSheaf π E).M012 →ₗ[C] C :=
  lam.comp (Submodule.mkQ (LinearMap.range (P2Coh.d1 (OSheaf π E))))

private lemma dualLamTilde_M01 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (y : (OSheaf π E).M01) :
    dualLamTilde π E lam ((OSheaf π E).r01_012 y) = 0 := by
  change lam (Submodule.Quotient.mk ((OSheaf π E).r01_012 y)) = 0
  have hmem : (OSheaf π E).r01_012 y ∈ LinearMap.range (P2Coh.d1 (OSheaf π E)) :=
    ⟨(y, 0, 0), by change (OSheaf π E).r12_012 0 - (OSheaf π E).r02_012 0 + (OSheaf π E).r01_012 y = _; simp⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]

private lemma dualLamTilde_M02 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (y : (OSheaf π E).M02) :
    dualLamTilde π E lam ((OSheaf π E).r02_012 y) = 0 := by
  change lam (Submodule.Quotient.mk ((OSheaf π E).r02_012 y)) = 0
  have hmem : (OSheaf π E).r02_012 y ∈ LinearMap.range (P2Coh.d1 (OSheaf π E)) :=
    ⟨(0, -y, 0), by change (OSheaf π E).r12_012 0 - (OSheaf π E).r02_012 (-y) + (OSheaf π E).r01_012 0 = _; simp⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]

private lemma dualLamTilde_M12 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (y : (OSheaf π E).M12) :
    dualLamTilde π E lam ((OSheaf π E).r12_012 y) = 0 := by
  change lam (Submodule.Quotient.mk ((OSheaf π E).r12_012 y)) = 0
  have hmem : (OSheaf π E).r12_012 y ∈ LinearMap.range (P2Coh.d1 (OSheaf π E)) :=
    ⟨(0, 0, y), by change (OSheaf π E).r12_012 y - (OSheaf π E).r02_012 0 + (OSheaf π E).r01_012 0 = _; simp⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]

private def dualTo012 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) :
    (OSheaf π E).M0 →ₗ[C] (OSheaf π E).M012 :=
  (OSheaf π E).r01_012.comp (OSheaf π E).r0_01

private lemma dual_vanish_M0 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (x : (OSheaf π E).M0) :
    ∃ N : ℕ, ∀ lam (i j : ℕ), N ≤ i + j + 2 →
      dualLamTilde π E lam (mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • dualTo012 π E x) = 0 := by
  obtain ⟨N, y12, hy12⟩ := (OSheaf π E).loc12_012.surj (dualTo012 π E x)
  refine ⟨N, fun lam i j hij => ?_⟩
  have hcoeff_mem : mon C ((N : ℤ) - 1 - (i : ℤ)) (-1 - (j : ℤ)) ∈ A12 C := fun p hp => by
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; dsimp; omega
  have hEq : mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • dualTo012 π E x =
      (OSheaf π E).r12_012 ((⟨mon C ((N : ℤ) - 1 - (i : ℤ)) (-1 - (j : ℤ)), hcoeff_mem⟩ : A12 C) • y12) := by
    rw [(OSheaf π E).loc12_012.map_smul, hy12, smul_smul]
    congr 1
    change mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) =
      mon C ((N : ℤ) - 1 - (i : ℤ)) (-1 - (j : ℤ)) * (mon C (-1) 0) ^ N
    rw [mon_pow, mon_mul]; congr 1 <;> ring
  rw [hEq]; exact dualLamTilde_M12 π E lam _

private def dualPhiA0 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (x : (OSheaf π E).M0) : A0 C :=
  let N := (dual_vanish_M0 π E x).choose
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    ⟨AddMonoidAlgebra.single ((i : ℤ), (j : ℤ))
      (dualLamTilde π E lam (mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • dualTo012 π E x)), fun p hp => by
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]
      exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩⟩

private lemma dualPhiA0_coeff {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (x : (OSheaf π E).M0) (p : ℤ × ℤ) :
    (dualPhiA0 π E lam x).1.coeff p =
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then dualLamTilde π E lam (mon C (-1 - p.1) (-1 - p.2) • dualTo012 π E x) else 0 := by
  let N := (dual_vanish_M0 π E x).choose
  have hval : (dualPhiA0 π E lam x).1 = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      AddMonoidAlgebra.single ((i : ℤ), (j : ℤ)) (dualLamTilde π E lam (mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • dualTo012 π E x)) := by
    dsimp only [dualPhiA0]
    change (A0 C).val _ = _
    rw [map_sum (A0 C).val]; refine Finset.sum_congr rfl fun i _ => map_sum (A0 C).val _ _
  rw [hval, AddMonoidAlgebra.coeff_sum]
  have hsum1 : (∑ i ∈ Finset.range N, (∑ j ∈ Finset.range N,
      AddMonoidAlgebra.single ((i : ℤ), (j : ℤ)) (dualLamTilde π E lam (mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • dualTo012 π E x))).coeff) p =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (AddMonoidAlgebra.single ((i : ℤ), (j : ℤ)) (dualLamTilde π E lam (mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • dualTo012 π E x))).coeff p := by
    let ev : (ℤ × ℤ →₀ C) →+ C := Finsupp.applyAddHom p
    change ev _ = _
    rw [map_sum ev]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_sum]
    exact map_sum ev _ _
  rw [hsum1]
  split_ifs with hp
  · by_cases hlt : p.1.toNat < N ∧ p.2.toNat < N
    · rw [Finset.sum_eq_single p.1.toNat
        (fun i _ hne => Finset.sum_eq_zero fun j _ => by
          change (Finsupp.single ((i : ℤ), (j : ℤ)) _) p = 0
          have hne' : ((i : ℤ), (j : ℤ)) ≠ p := fun h => hne (by
            have := congr_arg Prod.fst h; omega)
          rw [Finsupp.single_apply]; simp only [hne', ↓reduceIte])
        (fun h => absurd (Finset.mem_range.mpr hlt.1) h)]
      rw [Finset.sum_eq_single p.2.toNat
        (fun j _ hne => by
          change (Finsupp.single ((p.1.toNat : ℤ), (j : ℤ)) _) p = 0
          have hne' : ((p.1.toNat : ℤ), (j : ℤ)) ≠ p := fun h => hne (by
            have := congr_arg Prod.snd h; omega)
          rw [Finsupp.single_apply]; simp only [hne', ↓reduceIte])
        (fun h => absurd (Finset.mem_range.mpr hlt.2) h)]
      have hp_eq : ((p.1.toNat : ℤ), (p.2.toNat : ℤ)) = p :=
        Prod.ext (Int.toNat_of_nonneg hp.1) (Int.toNat_of_nonneg hp.2)
      change (Finsupp.single ((p.1.toNat : ℤ), (p.2.toNat : ℤ)) _) p = _
      rw [hp_eq, Finsupp.single_eq_same, Int.toNat_of_nonneg hp.1, Int.toNat_of_nonneg hp.2]
    · have hge : N ≤ p.1.toNat + p.2.toNat + 2 := by omega
      have hv0 := (dual_vanish_M0 π E x).choose_spec lam p.1.toNat p.2.toNat hge
      rw [Int.toNat_of_nonneg hp.1, Int.toNat_of_nonneg hp.2] at hv0
      rw [hv0]
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      change (Finsupp.single ((i : ℤ), (j : ℤ)) _) p = 0
      rw [Finsupp.single_apply]
      have hne : ((i : ℤ), (j : ℤ)) ≠ p := fun h => hlt ⟨by
        have := congr_arg Prod.fst h; have := Finset.mem_range.mp hi; omega, by
        have := congr_arg Prod.snd h; have := Finset.mem_range.mp hj; omega⟩
      simp [hne]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    change (Finsupp.single ((i : ℤ), (j : ℤ)) _) p = 0
    rw [Finsupp.single_apply]
    have hne : ((i : ℤ), (j : ℤ)) ≠ p := fun h => hp ⟨by rw [← congr_arg Prod.fst h]; exact Nat.cast_nonneg _,
      by rw [← congr_arg Prod.snd h]; exact Nat.cast_nonneg _⟩
    simp [hne]

private lemma dualPhiA0_add {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (x y : (OSheaf π E).M0) :
    dualPhiA0 π E lam (x + y) = dualPhiA0 π E lam x + dualPhiA0 π E lam y := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change (dualPhiA0 π E lam (x + y)).1.coeff p = (dualPhiA0 π E lam x).1.coeff p + (dualPhiA0 π E lam y).1.coeff p
  rw [dualPhiA0_coeff, dualPhiA0_coeff, dualPhiA0_coeff]
  split_ifs
  · rw [map_add, smul_add, map_add]
  · rw [add_zero]

private lemma dualPhiA0_smul_C {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (c : C) (x : (OSheaf π E).M0) :
    dualPhiA0 π E lam (c • x) = c • dualPhiA0 π E lam x := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change (dualPhiA0 π E lam (c • x)).1.coeff p = c * (dualPhiA0 π E lam x).1.coeff p
  rw [dualPhiA0_coeff, dualPhiA0_coeff]
  split_ifs
  · rw [LinearMap.map_smul (dualTo012 π E), smul_comm, LinearMap.map_smul (dualLamTilde π E lam), smul_eq_mul]
  · rw [mul_zero]

private lemma dualPhiA0_smul_u {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (x : (OSheaf π E).M0) :
    dualPhiA0 π E lam ((uA0 (C := C)) • x) = (uA0 (C := C)) * dualPhiA0 π E lam x := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change (dualPhiA0 π E lam ((uA0 (C := C)) • x)).1.coeff p = (mon C 1 0 * (dualPhiA0 π E lam x).1).coeff p
  rw [dualPhiA0_coeff, mul_mon_coeff, dualPhiA0_coeff]
  have hto012 : dualTo012 π E ((uA0 (C := C)) • x) = mon C 1 0 • dualTo012 π E x := by
    dsimp only [dualTo012]; rw [LinearMap.comp_apply, (OSheaf π E).loc0_01.map_smul, (OSheaf π E).loc01_012.map_smul]; rfl
  by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
  · by_cases hp1 : p.1 = 0
    · have hnot : ¬ (0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 0) := by omega
      simp only [hp, and_self, ↓reduceIte, hnot]
      rw [hto012, smul_smul, mon_mul, show -1 - p.1 + 1 = 0 by omega, show -1 - p.2 + 0 = -1 - p.2 by omega]
      have hm02 : mon C 0 (-1 - p.2) ∈ A02 C := fun q hq => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq); rw [this]
      have hEq : mon C 0 (-1 - p.2) • dualTo012 π E x =
          (OSheaf π E).r02_012 ((⟨mon C 0 (-1 - p.2), hm02⟩ : A02 C) • (OSheaf π E).r0_02 x) := by
        rw [(OSheaf π E).loc02_012.map_smul, ← (OSheaf π E).comm0]; rfl
      rw [hEq]; exact dualLamTilde_M02 π E lam _
    · have hpos : 0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 0 := ⟨by omega, by omega⟩
      simp only [hp, hpos, and_self, ↓reduceIte]
      rw [hto012, smul_smul, mon_mul, show -1 - p.1 + 1 = -1 - (p.1 - 1) by omega,
        show -1 - p.2 + 0 = -1 - (p.2 - 0) by omega]
  · have hnot : ¬ (0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 0) := by omega
    simp only [hp, hnot, ↓reduceIte]

private lemma dualPhiA0_smul_v {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (x : (OSheaf π E).M0) :
    dualPhiA0 π E lam ((vA0 (C := C)) • x) = (vA0 (C := C)) * dualPhiA0 π E lam x := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change (dualPhiA0 π E lam ((vA0 (C := C)) • x)).1.coeff p = (mon C 0 1 * (dualPhiA0 π E lam x).1).coeff p
  rw [dualPhiA0_coeff, mul_mon_coeff, dualPhiA0_coeff]
  have hto012 : dualTo012 π E ((vA0 (C := C)) • x) = mon C 0 1 • dualTo012 π E x := by
    dsimp only [dualTo012]; rw [LinearMap.comp_apply, (OSheaf π E).loc0_01.map_smul, (OSheaf π E).loc01_012.map_smul]; rfl
  by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
  · by_cases hp2 : p.2 = 0
    · have hnot : ¬ (0 ≤ p.1 - 0 ∧ 0 ≤ p.2 - 1) := by omega
      simp only [hp, and_self, ↓reduceIte, hnot]
      rw [hto012, smul_smul, mon_mul, show -1 - p.1 + 0 = -1 - p.1 by omega, show -1 - p.2 + 1 = 0 by omega]
      have hm01 : mon C (-1 - p.1) 0 ∈ A01 C := fun q hq => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq); rw [this]
      have hEq : mon C (-1 - p.1) 0 • dualTo012 π E x =
          (OSheaf π E).r01_012 ((⟨mon C (-1 - p.1) 0, hm01⟩ : A01 C) • (OSheaf π E).r0_01 x) := by
        rw [(OSheaf π E).loc01_012.map_smul]; rfl
      rw [hEq]; exact dualLamTilde_M01 π E lam _
    · have hpos : 0 ≤ p.1 - 0 ∧ 0 ≤ p.2 - 1 := ⟨by omega, by omega⟩
      simp only [hp, hpos, and_self, ↓reduceIte]
      rw [hto012, smul_smul, mon_mul, show -1 - p.1 + 0 = -1 - (p.1 - 0) by omega,
        show -1 - p.2 + 1 = -1 - (p.2 - 1) by omega]
  · have hnot : ¬ (0 ≤ p.1 - 0 ∧ 0 ≤ p.2 - 1) := by omega
    simp only [hp, hnot, ↓reduceIte]

private lemma dualPhiA0_smul_A0 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (a : A0 C) (x : (OSheaf π E).M0) :
    dualPhiA0 π E lam (a • x) = a * dualPhiA0 π E lam x := by
  have ha_mem : a.1 ∈ Algebra.adjoin C ({mon C 1 0, mon C 0 1} : Set (Laur2 C)) := A0_eq_adjoin (C := C) ▸ a.2
  refine Algebra.adjoin_induction
    (p := fun f hf => ∀ y : (OSheaf π E).M0,
      dualPhiA0 π E lam ((⟨f, A0_eq_adjoin (C := C) ▸ hf⟩ : A0 C) • y) =
        ⟨f, A0_eq_adjoin (C := C) ▸ hf⟩ * dualPhiA0 π E lam y)
    ?_ ?_ ?_ ?_ ha_mem x
  · rintro _ (rfl | rfl) y
    · exact dualPhiA0_smul_u π E lam y
    · exact dualPhiA0_smul_v π E lam y
  · intro c y
    have h1 : (⟨algebraMap C (Laur2 C) c, (A0 C).algebraMap_mem c⟩ : A0 C) • y = c • y := by
      apply Subtype.ext; apply KOver.ext; change laurEmbed π (algebraMap C (Laur2 C) c) * _ = algebraMap C K c * _
      rw [AlgHom.commutes]
    have h2 : (⟨algebraMap C (Laur2 C) c, (A0 C).algebraMap_mem c⟩ : A0 C) * dualPhiA0 π E lam y = c • dualPhiA0 π E lam y := by
      apply Subtype.ext; exact (Algebra.smul_def c _).symm
    rw [h1, h2]; exact dualPhiA0_smul_C π E lam c y
  · intro f g hf hg hMf hMg y
    let fa : A0 C := ⟨f, A0_eq_adjoin (C := C) ▸ hf⟩
    let ga : A0 C := ⟨g, A0_eq_adjoin (C := C) ▸ hg⟩
    have hfg_eq : (⟨f + g, A0_eq_adjoin (C := C) ▸ (Algebra.adjoin C _).add_mem hf hg⟩ : A0 C) = fa + ga := rfl
    rw [hfg_eq, add_smul, dualPhiA0_add, hMf y, hMg y, add_mul]
  · intro f g hf hg hMf hMg y
    let fa : A0 C := ⟨f, A0_eq_adjoin (C := C) ▸ hf⟩
    let ga : A0 C := ⟨g, A0_eq_adjoin (C := C) ▸ hg⟩
    have hfg_eq : (⟨f * g, A0_eq_adjoin (C := C) ▸ (Algebra.adjoin C _).mul_mem hf hg⟩ : A0 C) = fa * ga := rfl
    rw [hfg_eq, mul_smul, hMf, hMg, mul_assoc]

private lemma dual_clear_M0 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) (z : K) :
    ∃ (a : A0 C) (x : (OSheaf π E).M0), a ≠ 0 ∧ (x : OSh_M0 π E).1.val = laurEmbed π a.1 * z := by
  obtain ⟨tE, htE0, htE_ord⟩ := exists_clearing_denom_B π 0 (-E)
  have : IsFractionRing (π.B 0) K := π.B_isFractionRing 0
  obtain ⟨p, q, hq, hz_eq⟩ := IsFractionRing.div_surjective (A := π.B 0) z
  obtain ⟨c1, d1, hc1, hqd⟩ := exists_nonzero_multiple_in_P π 0 q (nonZeroDivisors.ne_zero hq)
  obtain ⟨c2, d2, hc2, htd⟩ := exists_nonzero_multiple_in_P π 0 tE (fun h0 => htE0 (congr_arg Subtype.val h0))
  have hc12_mem : c1.1 * c2.1 ∈ π.P 0 := (π.P 0).mul_mem c1.2 c2.2
  obtain ⟨a, ha_eq⟩ := mem_P0_exists_A0 π hc12_mem
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0, ZeroMemClass.coe_zero, map_zero] at ha_eq
    have h1 : c1.1 ≠ 0 := fun h => hc1 (Subtype.ext h)
    have h2 : c2.1 ≠ 0 := fun h => hc2 (Subtype.ext h)
    exact mul_ne_zero h1 h2 ha_eq.symm
  have hqK : q.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hq (Subtype.ext h0)
  have hval_eq : laurEmbed π a.1 * z = tE.1 * (p * d1 * d2).1 := by
    rw [ha_eq, ← hz_eq, ← hqd, ← htd]
    change (q.1 * d1.1) * (tE.1 * d2.1) * (p.1 / q.1) = tE.1 * (p.1 * d1.1 * d2.1)
    field_simp [hqK]
  have hmem : (⟨laurEmbed π a.1 * z⟩ : KOver π) ∈ OSh_M0 π E := by
    rw [hval_eq]
    by_cases hpd0 : (p * d1 * d2).1 = 0
    · left; rw [hpd0, mul_zero]
    · right; intro D hD
      rw [ordVal_mul S D htE0 hpd0]
      have h1 := htE_ord D hD; rw [Finsupp.neg_apply] at h1
      have h2 : 0 ≤ S.ordVal D (p * d1 * d2).1 := (ordVal_nonneg_iff S D hpd0).mpr (hD (p * d1 * d2).2)
      omega
  exact ⟨a, ⟨⟨laurEmbed π a.1 * z⟩, hmem⟩, ha0, rfl⟩

private def dualPhiExtFun {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (z : K) : F0 π :=
  let a := (dual_clear_M0 π E z).choose
  let x := (dual_clear_M0 π E z).choose_spec.choose
  ⟨laurEmbed π (dualPhiA0 π E lam x).1 / laurEmbed π a.1,
    (F0 π).div_mem (laurEmbed_mem_F0 π _) (laurEmbed_mem_F0 π _)⟩

private lemma dualPhiExtFun_eq {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (z : K) (a : A0 C) (x : (OSheaf π E).M0)
    (ha0 : a ≠ 0) (hxz : (x : OSh_M0 π E).1.val = laurEmbed π a.1 * z) :
    (dualPhiExtFun π E lam z).1 = laurEmbed π (dualPhiA0 π E lam x).1 / laurEmbed π a.1 := by
  let a₀ := (dual_clear_M0 π E z).choose
  let x₀ := (dual_clear_M0 π E z).choose_spec.choose
  have ha₀0 : a₀ ≠ 0 := (dual_clear_M0 π E z).choose_spec.choose_spec.1
  have hx₀z : (x₀ : OSh_M0 π E).1.val = laurEmbed π a₀.1 * z := (dual_clear_M0 π E z).choose_spec.choose_spec.2
  have hax : a • x₀ = a₀ • x := Subtype.ext (KOver.ext (by
    change laurEmbed π a.1 * (x₀ : OSh_M0 π E).1.val = laurEmbed π a₀.1 * (x : OSh_M0 π E).1.val
    rw [hx₀z, hxz]; ring))
  have hPhi_eq : a * dualPhiA0 π E lam x₀ = a₀ * dualPhiA0 π E lam x := by
    rw [← dualPhiA0_smul_A0, ← dualPhiA0_smul_A0, hax]
  have hK_eq : laurEmbed π a.1 * laurEmbed π (dualPhiA0 π E lam x₀).1 =
      laurEmbed π a₀.1 * laurEmbed π (dualPhiA0 π E lam x).1 := by
    rw [← map_mul, ← map_mul]; exact congr_arg (fun u : A0 C => laurEmbed π u.1) hPhi_eq
  have haK : laurEmbed π a.1 ≠ 0 := fun h0 => ha0 (Subtype.ext (laurEmbed_injective π (by simpa using h0)))
  have ha₀K : laurEmbed π a₀.1 ≠ 0 := fun h0 => ha₀0 (Subtype.ext (laurEmbed_injective π (by simpa using h0)))
  change laurEmbed π (dualPhiA0 π E lam x₀).1 / laurEmbed π a₀.1 = laurEmbed π (dualPhiA0 π E lam x).1 / laurEmbed π a.1
  rw [div_eq_div_iff ha₀K haK]; linear_combination hK_eq

omit [IsAlgClosed C] in
private lemma F0_mem_frac_A0 {S : SmoothProjSurface C K} (π : P2Projection S) (c : F0 π) :
    ∃ p q : A0 C, q ≠ 0 ∧ c.1 = laurEmbed π p.1 / laurEmbed π q.1 := by
  let R : Subfield K :=
    { carrier := {y : K | ∃ p q : A0 C, q ≠ 0 ∧ y = laurEmbed π p.1 / laurEmbed π q.1}
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by
          rw [Subalgebra.coe_mul, Subalgebra.coe_mul, map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        have h1 : laurEmbed π q₁.1 ≠ 0 := fun h => hq₁ (Subtype.ext (laurEmbed_injective π (by simpa using h)))
        have h2 : laurEmbed π q₂.1 ≠ 0 := fun h => hq₂ (Subtype.ext (laurEmbed_injective π (by simpa using h)))
        exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, by
          rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
            map_add, map_mul, map_mul, map_mul]; field_simp [h1, h2]⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        exact ⟨-p, q, hq, by rw [Subalgebra.coe_neg, map_neg, neg_div]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp0 : p = 0
        · exact ⟨0, 1, one_ne_zero, by simp [hp0]⟩
        · exact ⟨q, p, hp0, by rw [inv_div]⟩ }
  have hmemC : ∀ k : C, algebraMap C K k ∈ R := fun k =>
    ⟨algebraMap C (A0 C) k, 1, one_ne_zero, by rw [OneMemClass.coe_one, map_one, div_one, Subalgebra.coe_algebraMap, AlgHom.commutes]⟩
  let Ralg : Subalgebra C K := { R.toSubring with algebraMap_mem' := hmemC }
  have hle : F0 π ≤ IntermediateField.mk Ralg (fun x hx => R.inv_mem hx) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ (rfl | rfl)
    · exact ⟨uA0, 1, one_ne_zero, by
        change π.u = laurEmbed π (mon C 1 0) / laurEmbed π 1; rw [laurEmbed_mon, map_one]; simp⟩
    · exact ⟨vA0, 1, one_ne_zero, by
        change π.v = laurEmbed π (mon C 0 1) / laurEmbed π 1; rw [laurEmbed_mon, map_one]; simp⟩
  exact hle c.2

private def dualPhiExt {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) : Module.Dual (F0 π) K where
  toFun := dualPhiExtFun π E lam
  map_add' z₁ z₂ := Subtype.ext (by
    obtain ⟨a₁, x₁, ha₁, hx₁⟩ := dual_clear_M0 π E z₁
    obtain ⟨a₂, x₂, ha₂, hx₂⟩ := dual_clear_M0 π E z₂
    have ha₁₂ : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁ ha₂
    have hx₁₂ : (a₂ • x₁ + a₁ • x₂ : OSh_M0 π E).1.val = laurEmbed π (a₁ * a₂).1 * (z₁ + z₂) := by
      change laurEmbed π a₂.1 * (x₁ : OSh_M0 π E).1.val + laurEmbed π a₁.1 * (x₂ : OSh_M0 π E).1.val = _
      rw [hx₁, hx₂, Subalgebra.coe_mul, map_mul]; ring
    change (dualPhiExtFun π E lam (z₁ + z₂)).1 = (dualPhiExtFun π E lam z₁).1 + (dualPhiExtFun π E lam z₂).1
    rw [dualPhiExtFun_eq π E lam (z₁ + z₂) (a₁ * a₂) (a₂ • x₁ + a₁ • x₂) ha₁₂ hx₁₂,
      dualPhiExtFun_eq π E lam z₁ a₁ x₁ ha₁ hx₁, dualPhiExtFun_eq π E lam z₂ a₂ x₂ ha₂ hx₂,
      dualPhiA0_add, dualPhiA0_smul_A0, dualPhiA0_smul_A0]
    have h1 : laurEmbed π a₁.1 ≠ 0 := fun h => ha₁ (Subtype.ext (laurEmbed_injective π (by simpa using h)))
    have h2 : laurEmbed π a₂.1 ≠ 0 := fun h => ha₂ (Subtype.ext (laurEmbed_injective π (by simpa using h)))
    change (laurEmbed π (a₂.1 * (dualPhiA0 π E lam x₁).1 + a₁.1 * (dualPhiA0 π E lam x₂).1)) / laurEmbed π (a₁.1 * a₂.1) = _
    rw [map_add, map_mul, map_mul, map_mul]; field_simp [h1, h2])
  map_smul' c z := Subtype.ext (by
    obtain ⟨p, q, hq0, hc_eq⟩ := F0_mem_frac_A0 π c
    obtain ⟨a, x, ha0, hx⟩ := dual_clear_M0 π E z
    have hqa0 : q * a ≠ 0 := mul_ne_zero hq0 ha0
    have hqK : laurEmbed π q.1 ≠ 0 := fun h => hq0 (Subtype.ext (laurEmbed_injective π (by simpa using h)))
    have haK : laurEmbed π a.1 ≠ 0 := fun h => ha0 (Subtype.ext (laurEmbed_injective π (by simpa using h)))
    have hpx : (p • x : OSh_M0 π E).1.val = laurEmbed π (q * a).1 * (c.1 * z) := by
      change laurEmbed π p.1 * (x : OSh_M0 π E).1.val = laurEmbed π (q.1 * a.1) * (c.1 * z)
      rw [hx, hc_eq, map_mul]; field_simp [hqK]
    change (dualPhiExtFun π E lam (c.1 * z)).1 = c.1 * (dualPhiExtFun π E lam z).1
    rw [dualPhiExtFun_eq π E lam (c.1 * z) (q * a) (p • x) hqa0 hpx,
      dualPhiExtFun_eq π E lam z a x ha0 hx, dualPhiA0_smul_A0]
    change laurEmbed π (p.1 * (dualPhiA0 π E lam x).1) / laurEmbed π (q.1 * a.1) =
      c.1 * (laurEmbed π (dualPhiA0 π E lam x).1 / laurEmbed π a.1)
    rw [hc_eq, map_mul, map_mul]; field_simp [haK, hqK])

private lemma dualPhiExt_P0 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (x : (OSheaf π E).M0) :
    (dualPhiExt π E lam (x : OSh_M0 π E).1.val).1 ∈ π.P 0 := by
  have h1 := dualPhiExtFun_eq π E lam (x : OSh_M0 π E).1.val 1 x one_ne_zero (by simp)
  change (dualPhiExtFun π E lam (x : OSh_M0 π E).1.val).1 ∈ π.P 0
  rw [h1, OneMemClass.coe_one, map_one, div_one]
  exact laurEmbed_A0_le_P0 π (dualPhiA0 π E lam x).2

private lemma dualPhiExt_P1 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (x : (OSheaf π E).M1) :
    (dualPhiExt π E lam (x : OSh_M1 π E).1.val).1 ∈ π.P 1 := by
  obtain ⟨k, y0, hy0⟩ := (OSheaf π E).loc0_01.surj ((OSheaf π E).r1_01 x)
  have ha0 : (uA0 (C := C)) ^ k ≠ 0 := pow_ne_zero k (fun h0 => by
    have := congr_arg (fun f : A0 C => f.1.coeff (1, 0)) h0
    simp [uA0, mon] at this)
  have hy0_val : (y0 : OSh_M0 π E).1.val = laurEmbed π ((uA0 (C := C)) ^ k).1 * (x : OSh_M1 π E).1.val := by
    have h := congr_arg (fun z : OSh_M01 π E => z.1.val) hy0
    change (y0 : OSh_M0 π E).1.val = laurEmbed π ((mon C 1 0) ^ k) * (x : OSh_M1 π E).1.val at h
    rw [Subalgebra.coe_pow]; exact h
  have hPhi_eq : (dualPhiExt π E lam (x : OSh_M1 π E).1.val).1 =
      laurEmbed π (mon C (-(k : ℤ)) 0 * (dualPhiA0 π E lam y0).1) := by
    have h1 := dualPhiExtFun_eq π E lam (x : OSh_M1 π E).1.val ((uA0 (C := C)) ^ k) y0 ha0 hy0_val
    change (dualPhiExtFun π E lam _).1 = _
    rw [h1, map_mul, laurEmbed_mon, zpow_neg, zpow_natCast, zpow_zero, mul_one]
    have huK : laurEmbed π ((uA0 (C := C)) ^ k).1 = π.u ^ k := by
      rw [Subalgebra.coe_pow, map_pow]; change (laurEmbed π (mon C 1 0)) ^ k = _
      rw [laurEmbed_mon, zpow_one, zpow_zero, mul_one]
    rw [huK, div_eq_inv_mul]
  rw [hPhi_eq]
  refine laurEmbed_A1_le_P1 π fun p hp => ?_
  have h1 := Finsupp.mem_support_iff.mp hp
  rw [mul_mon_coeff, dualPhiA0_coeff] at h1
  split_ifs at h1 with hpos
  · have hp2 : 0 ≤ p.2 := by omega
    have hsum : p.1 + p.2 ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hto : dualTo012 π E y0 = mon C (k : ℤ) 0 • (OSheaf π E).r12_012 ((OSheaf π E).r1_12 x) :=
        Subtype.ext (KOver.ext (by
          change (y0 : OSh_M0 π E).1.val = laurEmbed π (mon C (k : ℤ) 0) * (x : OSh_M1 π E).1.val
          rw [hy0_val, Subalgebra.coe_pow, map_pow, laurEmbed_mon, zpow_natCast, zpow_zero, mul_one]
          change (laurEmbed π (mon C 1 0)) ^ k * _ = _
          rw [laurEmbed_mon, zpow_one, zpow_zero, mul_one]))
      have hm12 : mon C (-1 - p.1) (-1 - p.2) ∈ A12 C := fun q hq => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq); rw [this]; dsimp; omega
      have hEq : mon C (-1 - (p.1 - (-(k : ℤ)))) (-1 - (p.2 - 0)) • dualTo012 π E y0 =
          (OSheaf π E).r12_012 ((⟨mon C (-1 - p.1) (-1 - p.2), hm12⟩ : A12 C) • (OSheaf π E).r1_12 x) := by
        rw [hto, smul_smul, mon_mul, (OSheaf π E).loc12_012.map_smul]
        congr 1; change mon C _ _ = mon C (-1 - p.1) (-1 - p.2); congr 1 <;> omega
      rw [hEq] at h1
      exact h1 (dualLamTilde_M12 π E lam _)
    exact ⟨hsum, hp2⟩
  · exact absurd rfl h1

private lemma dualPhiExt_P2 {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) (x : (OSheaf π E).M2) :
    (dualPhiExt π E lam (x : OSh_M2 π E).1.val).1 ∈ π.P 2 := by
  obtain ⟨k, y0, hy0⟩ := (OSheaf π E).loc0_02.surj ((OSheaf π E).r2_02 x)
  have ha0 : (vA0 (C := C)) ^ k ≠ 0 := pow_ne_zero k (fun h0 => by
    have := congr_arg (fun f : A0 C => f.1.coeff (0, 1)) h0
    simp [vA0, mon] at this)
  have hy0_val : (y0 : OSh_M0 π E).1.val = laurEmbed π ((vA0 (C := C)) ^ k).1 * (x : OSh_M2 π E).1.val := by
    have h := congr_arg (fun z : OSh_M02 π E => z.1.val) hy0
    change (y0 : OSh_M0 π E).1.val = laurEmbed π ((mon C 0 1) ^ k) * (x : OSh_M2 π E).1.val at h
    rw [Subalgebra.coe_pow]; exact h
  have hPhi_eq : (dualPhiExt π E lam (x : OSh_M2 π E).1.val).1 =
      laurEmbed π (mon C 0 (-(k : ℤ)) * (dualPhiA0 π E lam y0).1) := by
    have h1 := dualPhiExtFun_eq π E lam (x : OSh_M2 π E).1.val ((vA0 (C := C)) ^ k) y0 ha0 hy0_val
    change (dualPhiExtFun π E lam _).1 = _
    rw [h1, map_mul, laurEmbed_mon, zpow_neg, zpow_natCast, zpow_zero, one_mul]
    have hvK : laurEmbed π ((vA0 (C := C)) ^ k).1 = π.v ^ k := by
      rw [Subalgebra.coe_pow, map_pow]; change (laurEmbed π (mon C 0 1)) ^ k = _
      rw [laurEmbed_mon, zpow_zero, zpow_one, one_mul]
    rw [hvK, div_eq_inv_mul]
  rw [hPhi_eq]
  refine laurEmbed_A2_le_P2 π fun p hp => ?_
  have h1 := Finsupp.mem_support_iff.mp hp
  rw [mul_mon_coeff, dualPhiA0_coeff] at h1
  split_ifs at h1 with hpos
  · have hp1 : 0 ≤ p.1 := by omega
    have hsum : p.1 + p.2 ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hto : dualTo012 π E y0 = mon C 0 (k : ℤ) • (OSheaf π E).r12_012 ((OSheaf π E).r2_12 x) :=
        Subtype.ext (KOver.ext (by
          change (y0 : OSh_M0 π E).1.val = laurEmbed π (mon C 0 (k : ℤ)) * (x : OSh_M2 π E).1.val
          rw [hy0_val, Subalgebra.coe_pow, map_pow, laurEmbed_mon, zpow_natCast, zpow_zero, one_mul]
          change (laurEmbed π (mon C 0 1)) ^ k * _ = _
          rw [laurEmbed_mon, zpow_zero, zpow_one, one_mul]))
      have hm12 : mon C (-1 - p.1) (-1 - p.2) ∈ A12 C := fun q hq => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq); rw [this]; dsimp; omega
      have hEq : mon C (-1 - (p.1 - 0)) (-1 - (p.2 - (-(k : ℤ)))) • dualTo012 π E y0 =
          (OSheaf π E).r12_012 ((⟨mon C (-1 - p.1) (-1 - p.2), hm12⟩ : A12 C) • (OSheaf π E).r2_12 x) := by
        rw [hto, smul_smul, mon_mul, (OSheaf π E).loc12_012.map_smul]
        congr 1; change mon C _ _ = mon C (-1 - p.1) (-1 - p.2); congr 1 <;> omega
      rw [hEq] at h1
      exact h1 (dualLamTilde_M12 π E lam _)
    exact ⟨hsum, hp1⟩
  · exact absurd rfl h1

/-- **Direct Laurent-Series Duality**: for ANY smooth projective surface `S` and `π : P2Projection S`,
there exists a fixed divisor `M : S.Div` (independent of `E`!) such that
`Module.finrank C (P2Coh.H2 (OSheaf π E)) ≤ Module.finrank C (divSpace S (M - E))` for ALL `E : S.Div`! -/
theorem exists_dual_bound_H2 {S : SmoothProjSurface C K} (π : P2Projection S) :
    ∃ M : S.Div, ∀ E : S.Div,
      Module.finrank C (P2Coh.H2 (OSheaf π E)) ≤ Module.finrank C (divSpace S (M - E)) := by
  classical
  let DB := mkDualBasisData π
  refine ⟨DB.M, fun E => ?_⟩
  have : FiniteDimensional C (P2Coh.H2 (OSheaf π E)) := P2CechCore7000.finiteDimensional_H2 (OSheaf π E)
  have : FiniteDimensional C (divSpace S (DB.M - E)) := finiteDimensional_divSpace π (DB.M - E)
  let wOf (lam : Module.Dual C (P2Coh.H2 (OSheaf π E))) : K := DB.pairEquiv.symm (dualPhiExt π E lam)
  have hw_pair : ∀ lam (z : K), DB.τ (wOf lam * z) = dualPhiExt π E lam z := fun lam z => by
    rw [← DB.pairEquiv_apply]
    exact LinearMap.congr_fun (DB.pairEquiv.apply_symm_apply (dualPhiExt π E lam)) z
  have hw_mem : ∀ lam, wOf lam ∈ divSpace S (DB.M - E) := fun lam => by
    by_cases hw0 : wOf lam = 0
    · exact Or.inl hw0
    · right; intro D
      obtain ⟨a, ha⟩ := π.cover_primeDiv D
      obtain ⟨x, hx0, hx_ordD, hx_all⟩ := exists_chart_section_exact_ord π a E D ha
      have hexp : wOf lam * x = ∑ t : Fin DB.r, (dualPhiExt π E lam (DB.eBasis a t * x)).1 * DB.eStar a t := by
        conv_lhs => rw [DB.heStar_exp a (wOf lam * x)]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show (wOf lam * x) * DB.eBasis a t = wOf lam * (DB.eBasis a t * x) by ring, hw_pair]
      have hterm_mem : ∀ t : Fin DB.r, (dualPhiExt π E lam (DB.eBasis a t * x)).1 ∈ D.1 := fun t => by
        have het_x : ∀ D' : S.toProjModel.PrimeDiv, π.B a ≤ D'.1 →
            DB.eBasis a t * x = 0 ∨ -E D' ≤ S.ordVal D' (DB.eBasis a t * x) := fun D' hD' => by
          by_cases h0 : DB.eBasis a t * x = 0
          · exact Or.inl h0
          · right
            have he0 : DB.eBasis a t ≠ 0 := left_ne_zero_of_mul h0
            rw [ordVal_mul S D' he0 hx0]
            have h1 : 0 ≤ S.ordVal D' (DB.eBasis a t) := (ordVal_nonneg_iff S D' he0).mpr (hD' (DB.he_mem_B a t))
            have h2 := hx_all D' hD'; omega
        have hP : (dualPhiExt π E lam (DB.eBasis a t * x)).1 ∈ π.P a := by
          fin_cases a
          · exact dualPhiExt_P0 π E lam ⟨⟨DB.eBasis 0 t * x⟩, by
              by_cases h0 : DB.eBasis 0 t * x = 0; · exact Or.inl h0
              · right; intro D' hD'; exact (het_x D' hD').resolve_left h0⟩
          · exact dualPhiExt_P1 π E lam ⟨⟨DB.eBasis 1 t * x⟩, by
              by_cases h0 : DB.eBasis 1 t * x = 0; · exact Or.inl h0
              · right; intro D' hD'; exact (het_x D' hD').resolve_left h0⟩
          · exact dualPhiExt_P2 π E lam ⟨⟨DB.eBasis 2 t * x⟩, by
              by_cases h0 : DB.eBasis 2 t * x = 0; · exact Or.inl h0
              · right; intro D' hD'; exact (het_x D' hD').resolve_left h0⟩
        exact ha (π.P_le_B a hP)
      have hsum_ord : ∀ (T : Finset (Fin DB.r)) (f : Fin DB.r → K),
          (∀ t ∈ T, f t = 0 ∨ -DB.M D ≤ S.ordVal D (f t)) →
          (∑ t ∈ T, f t) = 0 ∨ -DB.M D ≤ S.ordVal D (∑ t ∈ T, f t) := fun T f hf => by
        induction T using Finset.induction_on with
        | empty => left; simp
        | insert t T ht ih =>
          rw [Finset.sum_insert ht]
          have h1 := hf t (Finset.mem_insert_self t T)
          have h2 := ih fun t' ht' => hf t' (Finset.mem_insert_of_mem ht')
          by_cases hsum0 : f t + ∑ t' ∈ T, f t' = 0
          · exact Or.inl hsum0
          · right
            rcases h1 with h10 | h1ge
            · rw [h10, zero_add]; exact h2.resolve_left (by simpa [h10] using hsum0)
            · rcases h2 with h20 | h2ge
              · rw [h20, add_zero]; exact h1ge
              · by_cases hft0 : f t = 0
                · rw [hft0, zero_add]; exact h2ge
                · by_cases hT0 : ∑ t' ∈ T, f t' = 0
                  · rw [hT0, add_zero]; exact h1ge
                  · exact le_trans (le_min h1ge h2ge) (ordVal_add_ge_min S D hft0 hT0 hsum0)
      have hwx_ord : -DB.M D ≤ S.ordVal D (wOf lam * x) := by
        have h := hsum_ord Finset.univ (fun t => (dualPhiExt π E lam (DB.eBasis a t * x)).1 * DB.eStar a t) fun t _ => by
          by_cases h0 : (dualPhiExt π E lam (DB.eBasis a t * x)).1 * DB.eStar a t = 0
          · exact Or.inl h0
          · right
            have h1 : (dualPhiExt π E lam (DB.eBasis a t * x)).1 ≠ 0 := left_ne_zero_of_mul h0
            have h2 : DB.eStar a t ≠ 0 := right_ne_zero_of_mul h0
            rw [ordVal_mul S D h1 h2]
            have ho1 : 0 ≤ S.ordVal D (dualPhiExt π E lam (DB.eBasis a t * x)).1 :=
              (ordVal_nonneg_iff S D h1).mpr (hterm_mem t)
            have ho2 := DB.hM_bound a t D h2; omega
        rw [← hexp] at h
        exact h.resolve_left (mul_ne_zero hw0 hx0)
      have hwx_split : S.ordVal D (wOf lam * x) = S.ordVal D (wOf lam) - E D := by
        rw [ordVal_mul S D hw0 hx0, hx_ordD]; ring
      rw [Finsupp.sub_apply]; omega
  let embedDual : Module.Dual C (P2Coh.H2 (OSheaf π E)) →ₗ[C] divSpace S (DB.M - E) :=
    { toFun := fun lam => ⟨wOf lam, hw_mem lam⟩
      map_add' := fun l₁ l₂ => Subtype.ext (by
        apply DB.pairEquiv.injective; apply LinearMap.ext; intro z
        rw [DB.pairEquiv_apply, DB.pairEquiv_apply]
        change DB.τ (wOf (l₁ + l₂) * z) = DB.τ ((wOf l₁ + wOf l₂) * z)
        rw [add_mul, map_add, hw_pair, hw_pair, hw_pair]
        apply Subtype.ext
        obtain ⟨a, x, ha0, hx⟩ := dual_clear_M0 π E z
        change (dualPhiExtFun π E (l₁ + l₂) z).1 = (dualPhiExtFun π E l₁ z).1 + (dualPhiExtFun π E l₂ z).1
        rw [dualPhiExtFun_eq π E (l₁ + l₂) z a x ha0 hx, dualPhiExtFun_eq π E l₁ z a x ha0 hx,
          dualPhiExtFun_eq π E l₂ z a x ha0 hx, ← add_div]
        congr 1; rw [← map_add]; congr 1
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
        change (dualPhiA0 π E (l₁ + l₂) x).1.coeff p = (dualPhiA0 π E l₁ x).1.coeff p + (dualPhiA0 π E l₂ x).1.coeff p
        rw [dualPhiA0_coeff, dualPhiA0_coeff, dualPhiA0_coeff]
        split_ifs
        · rfl
        · rw [add_zero])
      map_smul' := fun c lam => Subtype.ext (by
        apply DB.pairEquiv.injective; apply LinearMap.ext; intro z
        rw [DB.pairEquiv_apply, DB.pairEquiv_apply]
        simp only [RingHom.id_apply, Submodule.coe_smul, Algebra.smul_def]
        have hsm : (algebraMap C K c * wOf lam) * z = algebraMap C (F0 π) c • (wOf lam * z) := by
          change (algebraMap C K c * wOf lam) * z = algebraMap C K c * (wOf lam * z); ring
        rw [hsm, map_smul, hw_pair, hw_pair]
        apply Subtype.ext
        obtain ⟨a, x, ha0, hx⟩ := dual_clear_M0 π E z
        change (dualPhiExtFun π E (c • lam) z).1 = algebraMap C K c * (dualPhiExtFun π E lam z).1
        rw [dualPhiExtFun_eq π E (c • lam) z a x ha0 hx, dualPhiExtFun_eq π E lam z a x ha0 hx, ← mul_div_assoc]
        congr 1
        rw [← AlgHom.commutes (laurEmbed π) c, ← map_mul]; congr 1
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
        change (dualPhiA0 π E (c • lam) x).1.coeff p = (algebraMap C (Laur2 C) c * (dualPhiA0 π E lam x).1).coeff p
        rw [← Algebra.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
          dualPhiA0_coeff, dualPhiA0_coeff]
        split_ifs
        · rfl
        · rw [mul_zero]) }
  have hembed_inj : Function.Injective embedDual := by
    rw [injective_iff_map_eq_zero]
    intro lam hlam
    have hw0 : wOf lam = 0 := congr_arg Subtype.val hlam
    have hPhi0 : ∀ x : (OSheaf π E).M0, dualPhiA0 π E lam x = 0 := fun x => by
      have h1 : (dualPhiExt π E lam (x : OSh_M0 π E).1.val).1 = 0 := by
        rw [← hw_pair, hw0, zero_mul, map_zero]; rfl
      have h2 := dualPhiExtFun_eq π E lam (x : OSh_M0 π E).1.val 1 x one_ne_zero (by simp)
      rw [OneMemClass.coe_one, map_one, div_one] at h2
      have h3 : laurEmbed π (dualPhiA0 π E lam x).1 = 0 := h2.symm.trans h1
      exact Subtype.ext (laurEmbed_injective π (by simpa using h3))
    apply LinearMap.ext; intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change dualLamTilde π E lam y = 0
    obtain ⟨n1, y01, hy01⟩ := (OSheaf π E).loc01_012.surj y
    obtain ⟨n2, x0, hx0⟩ := (OSheaf π E).loc0_01.surj y01
    let N := max (n1 + 1) (n2 + 1)
    let x : (OSheaf π E).M0 := ((uA0 (C := C)) ^ (N - n2) * (vA0 (C := C)) ^ (N - n1)) • x0
    have hy_eq : y = mon C (-(N : ℤ)) (-(N : ℤ)) • dualTo012 π E x := by
      apply Subtype.ext; apply KOver.ext
      have h1 : (y01 : OSh_M01 π E).1.val = π.v ^ n1 * (y : sectSubmodTop π E).1.val := by
        have h := congr_arg (fun z : sectSubmodTop π E => z.1.val) hy01
        change (y01 : OSh_M01 π E).1.val = laurEmbed π ((mon C 0 1) ^ n1) * _ at h
        rw [map_pow, laurEmbed_mon, zpow_zero, zpow_one, one_mul] at h; exact h
      have h2 : (x0 : OSh_M0 π E).1.val = π.u ^ n2 * (y01 : OSh_M01 π E).1.val := by
        have h := congr_arg (fun z : OSh_M01 π E => z.1.val) hx0
        change (x0 : OSh_M0 π E).1.val = laurEmbed π ((mon C 1 0) ^ n2) * _ at h
        rw [map_pow, laurEmbed_mon, zpow_one, zpow_zero, mul_one] at h; exact h
      change (y : sectSubmodTop π E).1.val =
        laurEmbed π (mon C (-(N : ℤ)) (-(N : ℤ))) *
        (laurEmbed π ((mon C 1 0) ^ (N - n2) * (mon C 0 1) ^ (N - n1)) * (x0 : OSh_M0 π E).1.val)
      rw [h2, h1, map_mul, map_pow, map_pow, laurEmbed_mon, laurEmbed_mon, laurEmbed_mon,
        zpow_one, zpow_zero, mul_one, zpow_zero, zpow_one, one_mul, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hN1 : (N - n1) + n1 = N := Nat.sub_add_cancel (le_trans (Nat.le_succ n1) (le_max_left _ _))
      have hN2 : (N - n2) + n2 = N := Nat.sub_add_cancel (le_trans (Nat.le_succ n2) (le_max_right _ _))
      calc (y : sectSubmodTop π E).1.val
          = ((π.u ^ N)⁻¹ * (π.v ^ N)⁻¹) * (π.u ^ N * π.v ^ N * (y : sectSubmodTop π E).1.val) := by
            have huN : π.u ^ N ≠ 0 := pow_ne_zero N π.u_ne0
            have hvN : π.v ^ N ≠ 0 := pow_ne_zero N π.v_ne0
            field_simp [huN, hvN]
        _ = (π.u ^ N)⁻¹ * (π.v ^ N)⁻¹ * ((π.u ^ (N - n2) * π.v ^ (N - n1)) * (π.u ^ n2 * (π.v ^ n1 * (y : sectSubmodTop π E).1.val))) := by
            have hu : π.u ^ N = π.u ^ (N - n2) * π.u ^ n2 := by rw [← pow_add, hN2]
            have hv : π.v ^ N = π.v ^ (N - n1) * π.v ^ n1 := by rw [← pow_add, hN1]
            rw [hu, hv]; ring
    have hcoeff := congr_arg (fun f : A0 C => f.1.coeff ((N - 1 : ℕ), (N - 1 : ℕ))) (hPhi0 x)
    rw [dualPhiA0_coeff] at hcoeff; simp only [Nat.cast_nonneg, and_self, ↓reduceIte] at hcoeff
    have hN_pos : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le n1)) (le_max_left _ _)
    have hsub1 : -1 - ((N - 1 : ℕ) : ℤ) = -(N : ℤ) := by omega
    rw [hsub1, ← hy_eq] at hcoeff
    exact hcoeff
  rw [← Subspace.dual_finrank_eq (K := C) (V := P2Coh.H2 (OSheaf π E))]
  exact LinearMap.finrank_le_finrank_of_injective hembed_inj

end LaurentDuality

end

end P2CechSerre7000
