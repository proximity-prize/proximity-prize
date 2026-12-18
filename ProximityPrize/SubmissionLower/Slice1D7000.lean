import ProximityPrize.SubmissionLower.Fast052
import ProximityPrize.SubmissionLower.Fast067
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ArkLib.ToMathlib.Polynomial.HasseTaylor.Shift

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Abstract 1D Function-Field Valuation Toolkit (`Slice1D7000.lean`)

Provides the self-contained 1D function-field valuation machinery consumed by `FloorBeforeFrob7000`
across all four linear-system slices (`U`, `Y_0`, `Z_0`, `J_0`) of a residual 2D prime surface:

1. **Exact 1D Product Formula (`exact_product_formula`):** Derived directly from the cached
   1D function-field theorems `c7` (`Fast052`) and `c8` (`Fast067`), together with positivity of
   `residueDegree w` for every place `w : Place F K` and finite support of every nonzero `g : K`.
2. **DVR Gauss's Lemma & Primitive Scaling (`polyMaxVal_mul`, `exists_primitive_scale`):**
   Exact multiplicativity of `polyMaxVal w P = max_j w.val (P.coeff j)` over `K`.
3. **Sylvester Resultant & Discriminant Valuation over `w.val` (`val_resultant_le_of_root_order`,
   `val_discr_le_of_root_order`):** Direct row-divisibility lower bounds `min(e_f, e_g)` and
   `e_f - 1` on `Polynomial.sylvester` and `Polynomial.sylvesterDeriv` even when leading
   coefficients drop modulo the maximal ideal, plus the layer-cake inequality for Proposition `25.V`.
4. **Abstract 1D Frobenius Bounds (`slice1D_proper`, `slice1D_25V`, `slice1D_26F`,
   `slice1D_cycle_mult`):** Properness, exceptional-full bound `β = max(1, (2B - 2) / g)`,
   Floor-Before-Frobenius `(26.F)`, and multiplicity bound `Γ_non + r Γ_good ≤ div(F(z^q))`.
-/

namespace Koala7000.Slice1D

open Polynomial
open K1_14_2_2_7_4_4 (Place Separating residueDegree poleOrder zeroOrder poleDegree zeroDegree)
open scoped WithZero

noncomputable section

/-! ### Section 1: Exact 1D Product Formula & Positivity of Residue Degrees -/

private lemma c7_proof : K1_14_2_2_7_4_4.c7 :=
  K1_14_2_2_7_4_4_7.of_children K1_14_2_2_7_4_4_7_1.proof K1_14_2_2_7_4_4_7_2.proof

private lemma c8_proof : K1_14_2_2_7_4_4.c8 :=
  K1_14_2_2_7_4_4_8.proof

private lemma log_le_log_iff {a b : ℤᵐ⁰} (ha : a ≠ 0) (hb : b ≠ 0) :
    WithZero.log a ≤ WithZero.log b ↔ a ≤ b := by
  rw [← WithZero.exp_le_exp, WithZero.exp_log ha, WithZero.exp_log hb]

private lemma log_lt_log_iff {a b : ℤᵐ⁰} (ha : a ≠ 0) (hb : b ≠ 0) :
    WithZero.log a < WithZero.log b ↔ a < b := by
  rw [← WithZero.exp_lt_exp, WithZero.exp_log ha, WithZero.exp_log hb]

private lemma associated_of_irreducible_dvd {α : Type*} [CommMonoid α] {p r : α}
    (hp : Irreducible p) (hr : Irreducible r) (hdvd : p ∣ r) : Associated p r := by
  obtain ⟨c, hc⟩ := hdvd
  rcases hr.isUnit_or_isUnit hc with hpu | hcu
  · exact (hp.not_isUnit hpu).elim
  · exact ⟨hcu.unit, hc.symm⟩

private lemma associated_C_mul_self {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (Q : Polynomial K) :
    Associated (Polynomial.C c * Q) Q :=
  ⟨(isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))).unit, by
    change Polynomial.C c * Q * Polynomial.C c⁻¹ = Q
    rw [mul_comm _ (Polynomial.C c⁻¹), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]⟩

private lemma associated_pow {α : Type*} [CommMonoid α] {p q : α} (h : Associated p q) (n : ℕ) :
    Associated (p ^ n) (q ^ n) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ^ n, by rw [mul_pow, Units.val_pow_eq_pow_val]⟩

private lemma coeff_comp_X_add_C_eq_eval_hasseDeriv {K : Type*} [Field K]
    (p : Polynomial K) (z : K) (j : ℕ) :
    (p.comp (Polynomial.X + Polynomial.C z)).coeff j = (Polynomial.hasseDeriv j p).eval z := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, map_add, Polynomial.eval_add, h1, h2]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul, add_pow]
    have hcoeff_sum : (∑ m ∈ Finset.range (n + 1), Polynomial.X ^ m * Polynomial.C z ^ (n - m) *
        ((n.choose m : ℕ) : Polynomial K)).coeff j =
        ∑ m ∈ Finset.range (n + 1), (Polynomial.X ^ m * Polynomial.C z ^ (n - m) *
          ((n.choose m : ℕ) : Polynomial K)).coeff j :=
      map_sum (Polynomial.lcoeff K j) _ _
    rw [hcoeff_sum, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.hasseDeriv_monomial,
      Polynomial.eval_monomial]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (Polynomial.X ^ k * Polynomial.C z ^ (n - k) * ((n.choose k : ℕ) : Polynomial K)).coeff j =
          if k = j then z ^ (n - j) * (n.choose j : K) else 0 := fun k _ => by
      rw [mul_assoc, ← map_pow, ← map_natCast Polynomial.C, ← map_mul, mul_comm (Polynomial.X ^ k),
        Polynomial.coeff_C_mul_X_pow]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hjn : j ∈ Finset.range (n + 1)
    · rw [ite_eq_left hjn, mul_comm (z ^ (n - j)), ← mul_assoc, mul_comm a]
    · rw [ite_eq_right hjn, mul_zero]
      have hlt : n < j := by simp only [Finset.mem_range] at hjn; omega
      have hch : n.choose j = 0 := Nat.choose_eq_zero_of_lt hlt
      simp [hch]

lemma val_aeval_poly_le {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {u : K} (hwu : w.val u ≤ 1) (p : Polynomial F) :
    w.val (Polynomial.aeval u p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 =>
    rw [map_add]; exact (w.val.map_add _ _).trans (max_le h1 h2)
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow]
    by_cases ha : a = 0
    · simp [ha]
    · rw [w.trivial a ha, one_mul]
      exact pow_le_one' hwu n

lemma val_aeval_poly_le_exp {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (t : K) (p : Polynomial F) :
    w.val (Polynomial.aeval t p) ≤ WithZero.exp ((p.natDegree * poleOrder w t : ℕ) : ℤ) := by
  have hwt : w.val t ≤ WithZero.exp (poleOrder w t : ℤ) := by
    by_cases ht : w.val t = 0
    · rw [ht]; exact zero_le
    · rw [← WithZero.log_le_iff_le_exp ht, poleOrder]
      exact Int.self_le_toNat _
  have h1 : (1 : ℤᵐ⁰) ≤ WithZero.exp (poleOrder w t : ℤ) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact Nat.cast_nonneg _
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p, map_sum]
  refine w.val.map_sum_le fun i hi => ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow]
  have hci : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  rw [w.trivial _ hci, one_mul]
  have hid : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  calc w.val t ^ i
      ≤ WithZero.exp (poleOrder w t : ℤ) ^ i := pow_le_pow_left' hwt i
    _ ≤ WithZero.exp (poleOrder w t : ℤ) ^ p.natDegree := pow_le_pow_right₀ h1 hid
    _ = WithZero.exp ((p.natDegree * poleOrder w t : ℕ) : ℤ) := by
        rw [← WithZero.exp_nsmul, nsmul_eq_mul]; push_cast; rfl

/-- Every place `w` of a 1D function field `K / F` (`∃ t, Separating F K t`) has
`1 ≤ residueDegree w`. -/
theorem one_le_residueDegree {F K : Type} [Field F] [Field K] [Algebra F K]
    (hsep : ∃ t : K, Separating F K t) (w : Place F K) :
    1 ≤ residueDegree w := by
  classical
  obtain ⟨t, ht_trans, ht_fin, ht_sep⟩ := hsep
  have ht_ne : t ≠ 0 := fun h0 => ht_trans (h0 ▸ isAlgebraic_zero)
  have hex_u : ∃ u : K, Transcendental F u ∧ Module.Finite (IntermediateField.adjoin F ({u} : Set K)) K ∧
      w.val u ≤ 1 := by
    rcases le_or_gt (w.val t) 1 with hle | hlt
    · exact ⟨t, ht_trans, ht_fin, hle⟩
    · have hadj : IntermediateField.adjoin F ({t⁻¹} : Set K) = IntermediateField.adjoin F ({t} : Set K) := by
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]; intro x hx
          rw [Set.mem_singleton_iff.mp hx]
          exact inv_mem (IntermediateField.subset_adjoin F {t} (Set.mem_singleton t))
        · rw [IntermediateField.adjoin_le_iff]; intro x hx
          rw [Set.mem_singleton_iff.mp hx]
          simpa using inv_mem (IntermediateField.subset_adjoin F {t⁻¹} (Set.mem_singleton t⁻¹))
      have hu_trans : Transcendental F t⁻¹ := fun halg => ht_trans (by simpa using halg.inv)
      have hu_fin : Module.Finite (IntermediateField.adjoin F ({t⁻¹} : Set K)) K := by
        rw [hadj]; exact ht_fin
      have hwu : w.val t⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_iff₀.mpr (Or.inr (le_of_lt hlt))
      exact ⟨t⁻¹, hu_trans, hu_fin, hwu⟩
  obtain ⟨u, hu_trans, hu_fin, hwu⟩ := hex_u
  let E := IntermediateField.adjoin F ({u} : Set K)
  let O := w.val.valuationSubring
  let kRes := IsLocalRing.ResidueField O
  let φ : Polynomial F →+* O :=
    (Polynomial.aeval u).toRingHom.codRestrict O.toSubring fun p =>
      (Valuation.mem_valuationSubring_iff _ _).mpr (val_aeval_poly_le w hwu p)
  let 𝔪 := IsLocalRing.maximalIdeal O
  let 𝔭 : Ideal (Polynomial F) := 𝔪.comap φ
  have h𝔭_prime : 𝔭.IsPrime := Ideal.IsPrime.comap φ
  -- Show `𝔭 ≠ ⊥`: otherwise `w.val` is trivial on `E = F(u)`, contradicting `Module.Finite E K`.
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    intro hbot
    have htriv_poly : ∀ p : Polynomial F, p ≠ 0 → w.val (Polynomial.aeval u p) = 1 := by
      intro p hp
      have hnot : p ∉ 𝔭 := by rw [hbot, Ideal.mem_bot]; exact hp
      have hlt_not : ¬ w.val (Polynomial.aeval u p) < 1 := by
        intro hlt
        exact hnot ((Valuation.mem_maximalIdeal_iff K w.val (a := φ p)).mpr hlt)
      exact le_antisymm (val_aeval_poly_le w hwu p) (le_of_not_gt hlt_not)
    have htriv_E : w.val.IsTrivialOn E := ⟨fun a ha => by
      let eR : RatFunc F ≃ₐ[F] E := RatFunc.algEquivOfTranscendental u hu_trans
      have hsub : ∀ q : RatFunc F, q ≠ 0 → w.val (eR q : K) = 1 := by
        intro q hq
        obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (Polynomial F) q
        have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
        have hn0 : n ≠ 0 := fun h0 => hq (by rw [h0, map_zero, zero_div])
        have hval_eq : ∀ p : Polynomial F, (eR (algebraMap (Polynomial F) (RatFunc F) p) : K) = Polynomial.aeval u p := by
          intro p
          rw [RatFunc.algEquivOfTranscendental_algebraMap]
          change E.val (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F u) p) = Polynomial.aeval u p
          rw [← Polynomial.aeval_algHom_apply E.val]
          rfl
        rw [map_div₀, IntermediateField.coe_div, map_div₀, hval_eq n, hval_eq d,
          htriv_poly n hn0, htriv_poly d hd0, div_one]
      have hne : eR.symm a ≠ 0 := fun h0 => ha (by rw [← eR.apply_symm_apply a, h0, map_zero])
      simpa [eR.apply_symm_apply a] using hsub (eR.symm a) hne⟩
    obtain ⟨b, hb⟩ := w.surj (WithZero.exp 1)
    have hb0 : b ≠ 0 := fun h0 => WithZero.exp_ne_zero (by rw [← hb, h0, map_zero])
    have hb1 : w.val b ≠ 1 := by rw [hb, ← WithZero.exp_zero, ne_eq, WithZero.exp_inj]; decide
    exact (w.val.transcendental_of_ne_one E b hb0 hb1) (Algebra.IsAlgebraic.isAlgebraic b)
  -- Since `Polynomial F` is a PID and `𝔭 ≠ ⊥`, pick nonzero `π0` generating `𝔭`.
  obtain ⟨π0, hπ0_span⟩ := IsPrincipalIdealRing.principal 𝔭
  have hπ0_ne : π0 ≠ 0 := fun h0 => h𝔭_ne_bot (by rw [hπ0_span, h0, Ideal.span_singleton_eq_bot])
  have hπ0_irr : Irreducible π0 := by
    have hprime : Prime π0 := by
      have hspan : 𝔭 = Ideal.span {π0} := hπ0_span
      rw [← Ideal.span_singleton_prime hπ0_ne, ← hspan]; exact h𝔭_prime
    exact hprime.irreducible
  -- `k0 := Polynomial F ⧸ 𝔭` is a field, finite over `F`, embedding into `kRes`.
  have h𝔭_max : 𝔭.IsMaximal := h𝔭_prime.isMaximal h𝔭_ne_bot
  let k0 := Polynomial F ⧸ 𝔭
  let : Field k0 := Ideal.Quotient.field 𝔭
  have hk0_fin : Module.Finite F k0 := by
    let πM : Polynomial F := π0 * Polynomial.C π0.leadingCoeff⁻¹
    have hπM_mon : πM.Monic := Polynomial.monic_mul_leadingCoeff_inv hπ0_ne
    have hπM_mem : πM ∈ 𝔭 := by
      rw [hπ0_span, Ideal.mem_span_singleton]; exact dvd_mul_right π0 _
    let φM : (Polynomial.degreeLT F πM.natDegree) →ₗ[F] k0 :=
      (Ideal.Quotient.mkₐ F 𝔭).toLinearMap.comp (Polynomial.degreeLT F πM.natDegree).subtype
    refine Module.Finite.of_surjective φM fun y => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨⟨p %ₘ πM, Polynomial.mem_degreeLT.mpr ?_⟩, ?_⟩
    · rw [← Polynomial.degree_eq_natDegree hπM_mon.ne_zero]
      exact Polynomial.degree_modByMonic_lt p hπM_mon
    · change Ideal.Quotient.mk 𝔭 (p %ₘ πM) = Ideal.Quotient.mk 𝔭 p
      rw [Ideal.Quotient.eq]
      have hdiv := Polynomial.modByMonic_add_div p πM
      have hsub : p %ₘ πM - p = -(πM * (p /ₘ πM)) := by
        have := congrArg (fun z => z - p - πM * (p /ₘ πM)) hdiv
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      rw [hsub]; exact Submodule.neg_mem 𝔭 (Ideal.mul_mem_right _ 𝔭 hπM_mem)
  -- Show `Module.Finite k0 kRes` (`dim_{k0} kRes ≤ finrank E K`), hence `Module.Finite F kRes`!
  let ψ0 : k0 →+* kRes :=
    Ideal.Quotient.lift 𝔭 ((IsLocalRing.residue O).comp φ) fun p hp =>
      Ideal.Quotient.eq_zero_iff_mem.mpr hp
  let : Algebra k0 kRes := ψ0.toAlgebra
  have : IsScalarTower F k0 kRes := IsScalarTower.of_algebraMap_eq fun c => by
    change IsLocalRing.residue O (algebraMap F O c) =
      IsLocalRing.residue O (φ (Polynomial.C c))
    congr 1; apply Subtype.ext
    change (algebraMap F O c : K) = Polynomial.aeval u (Polynomial.C c)
    rw [Polynomial.aeval_C]; rfl
  have hkRes_fin_k0 : Module.Finite k0 kRes := by
    set d := Module.finrank E K
    -- Every family `v : Fin (d + 1) → kRes` is `k0`-linearly dependent!
    have hdep : ∀ v : Fin (d + 1) → kRes, ¬ LinearIndependent k0 v := by
      intro v hli
      choose x hx using fun i => IsLocalRing.residue_surjective (v i)
      -- `x : Fin (d + 1) → O` viewed in `K` are `E`-linearly dependent since `finrank E K = d < d + 1`.
      have hnot_li : ¬ LinearIndependent E (fun i : Fin (d + 1) => (x i : K)) := by
        intro hliE
        have hle := hliE.fintype_card_le_finrank
        rw [Fintype.card_fin] at hle; omega
      rw [Fintype.not_linearIndependent_iff] at hnot_li
      obtain ⟨gE, hgE_sum, i0, hi0⟩ := hnot_li
      -- Clear denominators in `Polynomial F` via `eR : RatFunc F ≃ₐ[F] E`.
      let eR : RatFunc F ≃ₐ[F] E := RatFunc.algEquivOfTranscendental u hu_trans
      have hrat : ∀ i : Fin (d + 1), ∃ num den : Polynomial F, den ≠ 0 ∧
          (eR (algebraMap (Polynomial F) (RatFunc F) den) : K) * (gE i : K) =
            (eR (algebraMap (Polynomial F) (RatFunc F) num) : K) := fun i => by
        obtain ⟨n, d, hd, heq⟩ := IsFractionRing.div_surjective (Polynomial F) (eR.symm (gE i))
        refine ⟨n, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
        have h1 : (eR.symm (gE i)) * algebraMap (Polynomial F) (RatFunc F) d =
            algebraMap (Polynomial F) (RatFunc F) n := by
          rw [← heq, div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp hd))]
        have h2 := congrArg (fun z => (eR z : K)) h1
        simp only [map_mul, IntermediateField.coe_mul, eR.apply_symm_apply] at h2
        rw [mul_comm]; exact h2
      choose num den hden_ne hden_eq using hrat
      have heval_eq : ∀ p : Polynomial F, (eR (algebraMap (Polynomial F) (RatFunc F) p) : K) = Polynomial.aeval u p := by
        intro p
        rw [RatFunc.algEquivOfTranscendental_algebraMap]
        change E.val (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F u) p) = Polynomial.aeval u p
        rw [← Polynomial.aeval_algHom_apply E.val]
        rfl
      let D : Polynomial F := ∏ i : Fin (d + 1), den i
      let a : Fin (d + 1) → Polynomial F := fun i => (∏ j ∈ Finset.univ.erase i, den j) * num i
      have ha_eq : ∀ i, Polynomial.aeval u (a i) = Polynomial.aeval u D * (gE i : K) := fun i => by
        have hD : D = (∏ j ∈ Finset.univ.erase i, den j) * den i :=
          (Finset.prod_erase_mul Finset.univ den (Finset.mem_univ i)).symm
        dsimp only [a]
        rw [hD, map_mul, map_mul, mul_assoc, ← heval_eq (den i), hden_eq i, heval_eq (num i)]
      have ha_sum : ∑ i : Fin (d + 1), Polynomial.aeval u (a i) * (x i : K) = 0 := by
        simp_rw [ha_eq, mul_assoc, ← Finset.mul_sum]
        have hsum0 : ∑ i : Fin (d + 1), (gE i : K) * (x i : K) = 0 := by
          simpa [Algebra.smul_def] using hgE_sum
        rw [hsum0, mul_zero]
      have ha_ne : ∃ i, a i ≠ 0 := by
        refine ⟨i0, ?_⟩
        intro h0
        have h1 := ha_eq i0
        rw [h0, map_zero] at h1
        have hDne : Polynomial.aeval u D ≠ 0 := by
          rw [← heval_eq D]
          have hDn : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i
          have h1 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hDn
          exact fun h => h1 (eR.injective (Subtype.ext (by simpa using h)))
        exact hi0 (Subtype.ext ((mul_eq_zero.mp h1.symm).resolve_left hDne))
      -- Divide `a` by the minimum `π0`-multiplicity `m` among nonzero `a i`.
      let S_nz : Finset (Fin (d + 1)) := Finset.univ.filter fun i => a i ≠ 0
      have hS_ne : S_nz.Nonempty := by
        obtain ⟨i, hi⟩ := ha_ne; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let mult : Fin (d + 1) → ℕ := fun i => emultiplicity π0 (a i) |>.toNat
      obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image S_nz mult hS_ne
      set m := mult j0
      have hpow_dvd : ∀ i : Fin (d + 1), π0 ^ m ∣ a i := fun i => by
        by_cases hi : a i = 0
        · rw [hi]; exact dvd_zero _
        · have hiS : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have hle : m ≤ mult i := hmin i hiS
          have hfin : emultiplicity π0 (a i) ≠ ⊤ := by
            intro htop
            obtain ⟨n, hn⟩ := FiniteMultiplicity.of_prime_left hπ0_irr.prime hi
            exact hn (pow_dvd_of_le_emultiplicity (by rw [htop]; exact le_top))
          have hle_e : (m : ℕ∞) ≤ emultiplicity π0 (a i) := by
            have : (mult i : ℕ∞) = emultiplicity π0 (a i) := ENat.natCast_toNat hfin
            rw [← this]; exact_mod_cast hle
          exact pow_dvd_of_le_emultiplicity hle_e
      choose b hb using hpow_dvd
      have hbj0_ndvd : ¬ π0 ∣ b j0 := by
        intro hdvd
        have h1 : π0 ^ (m + 1) ∣ a j0 := by
          rw [hb j0, pow_succ]; exact mul_dvd_mul_left (π0 ^ m) hdvd
        have hj0_ne : a j0 ≠ 0 := (Finset.mem_filter.mp hj0).2
        have hfin : emultiplicity π0 (a j0) ≠ ⊤ := by
          intro htop
          obtain ⟨n, hn⟩ := FiniteMultiplicity.of_prime_left hπ0_irr.prime hj0_ne
          exact hn (pow_dvd_of_le_emultiplicity (by rw [htop]; exact le_top))
        have hle := le_emultiplicity_of_pow_dvd h1
        have heq : (m : ℕ∞) = emultiplicity π0 (a j0) := ENat.natCast_toNat hfin
        rw [← heq] at hle
        have : m + 1 ≤ m := by exact_mod_cast hle
        omega
      have hb_sum : ∑ i : Fin (d + 1), Polynomial.aeval u (b i) * (x i : K) = 0 := by
        have hπ_aeval_ne : Polynomial.aeval u π0 ^ m ≠ 0 := by
          refine pow_ne_zero m fun h0 => ?_
          have hπe := heval_eq π0; rw [h0] at hπe
          have h1 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hπ0_ne
          have h2 : eR (algebraMap (Polynomial F) (RatFunc F) π0) = eR 0 := Subtype.ext (by simpa using hπe)
          exact h1 (eR.injective h2)
        apply mul_left_cancel₀ hπ_aeval_ne
        rw [mul_zero, Finset.mul_sum]
        calc ∑ i : Fin (d + 1), Polynomial.aeval u π0 ^ m * (Polynomial.aeval u (b i) * (x i : K))
            = ∑ i : Fin (d + 1), Polynomial.aeval u (a i) * (x i : K) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hb i, map_mul, map_pow, mul_assoc]
          _ = 0 := ha_sum
      have hb_sum_O : ∑ i : Fin (d + 1), φ (b i) * x i = 0 := by
        apply Subtype.ext
        simpa [φ] using hb_sum
      have hb_sum_res : ∑ i : Fin (d + 1), (Ideal.Quotient.mk 𝔭 (b i)) • v i = 0 := by
        have h1 := congrArg (IsLocalRing.residue O) hb_sum_O
        rw [map_sum, map_zero] at h1
        change ∑ i : Fin (d + 1), ψ0 (Ideal.Quotient.mk 𝔭 (b i)) * v i = 0
        have hlift_b : ∀ i, ψ0 (Ideal.Quotient.mk 𝔭 (b i)) = IsLocalRing.residue O (φ (b i)) :=
          fun _ => rfl
        simp_rw [hlift_b]
        simpa [hx] using h1
      have hbj0_ne : Ideal.Quotient.mk 𝔭 (b j0) ≠ 0 := by
        rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, hπ0_span, Ideal.mem_span_singleton]
        exact hbj0_ndvd
      exact hbj0_ne (Fintype.linearIndependent_iff.mp hli (fun i => Ideal.Quotient.mk 𝔭 (b i)) hb_sum_res j0)
    -- If `kRes` were not finite over `k0`, we could pick `d + 1` linearly independent elements.
    by_contra hnot
    -- Construct a `k0`-basis of `kRes` and extract `d + 1` distinct basis vectors.
    let B := Module.Basis.ofVectorSpace k0 kRes
    have hinf : Infinite (Module.Basis.ofVectorSpaceIndex k0 kRes) := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      exact hnot (Module.Finite.of_basis B)
    let f := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex k0 kRes)
    let g : Fin (d + 1) → Module.Basis.ofVectorSpaceIndex k0 kRes := fun i => f i.1
    have hg_inj : Function.Injective g := fun i j hij => Fin.ext (f.injective hij)
    exact hdep (B ∘ g) (B.linearIndependent.comp g hg_inj)
  have : Module.Finite F kRes := Module.Finite.trans k0 kRes
  exact Module.finrank_pos

/-- Uniform upper bound on `poleDegree T g` over all finite sets of places `T`,
derived directly from `c7` and `c8`. -/
theorem poleDegree_uniform_bound {F K : Type} [Field F] [Field K] [Algebra F K]
    (hsep : ∃ t : K, Separating F K t) (g : K) (hg : g ≠ 0) :
    ∃ M : ℕ, ∀ T : Finset (Place F K), poleDegree T g ≤ M := by
  classical
  obtain ⟨t, ht_trans, ht_fin, ht_sep⟩ := hsep
  let E := IntermediateField.adjoin F ({t} : Set K)
  have hg_alg : IsAlgebraic E g := Algebra.IsAlgebraic.isAlgebraic g
  let μ := minpoly E g
  have hμ_mon : μ.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral g)
  have hμ_pos : 0 < μ.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral g)
  have hμ_ev : Polynomial.aeval g μ = 0 := minpoly.aeval E g
  let m := μ.natDegree
  -- Clear denominators of `μ.coeff j ∈ E` into `Polynomial F`.
  let eR : RatFunc F ≃ₐ[F] E := RatFunc.algEquivOfTranscendental t ht_trans
  have heval_eq : ∀ p : Polynomial F,
      (eR (algebraMap (Polynomial F) (RatFunc F) p) : K) = Polynomial.aeval t p := by
    intro p
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    change E.val (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F t) p) = Polynomial.aeval t p
    rw [← Polynomial.aeval_algHom_apply E.val]
    rfl
  have hrat : ∀ j : Fin (m + 1), ∃ num den : Polynomial F, den ≠ 0 ∧
      Polynomial.aeval t den * (μ.coeff j.1 : K) = Polynomial.aeval t num := fun j => by
    obtain ⟨n, d, hd, heq⟩ := IsFractionRing.div_surjective (Polynomial F) (eR.symm (μ.coeff j.1))
    refine ⟨n, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
    have h1 : (eR.symm (μ.coeff j.1)) * algebraMap (Polynomial F) (RatFunc F) d =
        algebraMap (Polynomial F) (RatFunc F) n := by
      rw [← heq, div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hd))]
    have h2 := congrArg (fun z => (eR z : K)) h1
    simp only [map_mul, IntermediateField.coe_mul, eR.apply_symm_apply, heval_eq] at h2
    rw [mul_comm]; exact h2
  choose num den hden_ne hden_eq using hrat
  let D : Polynomial F := ∏ j : Fin (m + 1), den j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
  let a : Fin (m + 1) → Polynomial F := fun j => (∏ i ∈ Finset.univ.erase j, den i) * num j
  have ha_eq : ∀ j : Fin (m + 1), Polynomial.aeval t (a j) = Polynomial.aeval t D * (μ.coeff j.1 : K) := fun j => by
    have hD : D = (∏ i ∈ Finset.univ.erase j, den i) * den j :=
      (Finset.prod_erase_mul Finset.univ den (Finset.mem_univ j)).symm
    dsimp only [a]; rw [hD, map_mul, map_mul, mul_assoc, hden_eq j]
  have ham_eq : Polynomial.aeval t (a ⟨m, Nat.lt_succ_self m⟩) = Polynomial.aeval t D := by
    rw [ha_eq ⟨m, Nat.lt_succ_self m⟩]
    have : μ.coeff m = 1 := hμ_mon.coeff_natDegree
    rw [this]; simp
  have hD_aeval_ne : Polynomial.aeval t D ≠ 0 := by
    rw [← heval_eq D]
    have h1 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hD_ne
    exact fun h => h1 (eR.injective (Subtype.ext (by simpa using h)))
  have hrel : Polynomial.aeval t D * g ^ m =
      -(∑ j : Fin m, Polynomial.aeval t (a ⟨j.1, Nat.lt_succ_of_lt j.2⟩) * g ^ j.1) := by
    have hsum : ∑ j : Fin (m + 1), (μ.coeff j.1 : K) * g ^ j.1 = 0 := by
      rw [← hμ_ev, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      rw [Fin.sum_univ_eq_sum_range (fun i => (μ.coeff i : K) * g ^ i) (m + 1)]
      rfl
    have hmul := congrArg (Polynomial.aeval t D * ·) hsum
    rw [mul_zero, Finset.mul_sum] at hmul
    have hsplit := Fin.sum_univ_castSucc (fun j : Fin (m + 1) =>
      Polynomial.aeval t D * ((μ.coeff j.1 : K) * g ^ j.1))
    rw [hsplit] at hmul
    simp only [Fin.val_last, Fin.val_castSucc] at hmul
    have hlast : Polynomial.aeval t D * ((μ.coeff m : K) * g ^ m) = Polynomial.aeval t D * g ^ m := by
      have : μ.coeff m = 1 := hμ_mon.coeff_natDegree
      rw [this]; simp
    have hinit : ∑ j : Fin m, Polynomial.aeval t D * ((μ.coeff j.1 : K) * g ^ j.1) =
        ∑ j : Fin m, Polynomial.aeval t (a ⟨j.1, Nat.lt_succ_of_lt j.2⟩) * g ^ j.1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← ha_eq ⟨j.1, Nat.lt_succ_of_lt j.2⟩]
    rw [hlast, hinit] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  let Dmax : ℕ := Finset.univ.sup fun j : Fin m => (a ⟨j.1, Nat.lt_succ_of_lt j.2⟩).natDegree
  have hpt : ∀ w : Place F K, poleOrder w g ≤ Dmax * poleOrder w t + zeroOrder w (Polynomial.aeval t D) := by
    intro w
    by_cases hgt : 1 < w.val g
    · have hg_pos : 0 < WithZero.log (w.val g) :=
        (WithZero.lt_log_iff_exp_lt ((map_ne_zero w.val).mpr hg)).mpr (by simpa using hgt)
      have hLHS : w.val (Polynomial.aeval t D * g ^ m) =
          w.val (Polynomial.aeval t D) * w.val g ^ m := by rw [map_mul, map_pow]
      have hRHS_le : w.val (Polynomial.aeval t D) * w.val g ^ m ≤
          WithZero.exp ((Dmax * poleOrder w t : ℕ) : ℤ) * w.val g ^ (m - 1) := by
        rw [← hLHS, hrel, Valuation.map_neg]
        refine w.val.map_sum_le fun j _ => ?_
        rw [map_mul, map_pow]
        have hd_le : (a ⟨j.1, Nat.lt_succ_of_lt j.2⟩).natDegree ≤ Dmax :=
          Finset.le_sup (f := fun i : Fin m => (a ⟨i.1, Nat.lt_succ_of_lt i.2⟩).natDegree) (Finset.mem_univ j)
        have ha_val : w.val (Polynomial.aeval t (a ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) ≤
            WithZero.exp ((Dmax * poleOrder w t : ℕ) : ℤ) :=
          (val_aeval_poly_le_exp w t _).trans (WithZero.exp_le_exp.mpr (by
            exact_mod_cast Nat.mul_le_mul_right (poleOrder w t) hd_le))
        have hg_pow : w.val g ^ j.1 ≤ w.val g ^ (m - 1) :=
          pow_le_pow_right₀ (le_of_lt hgt) (by omega)
        exact mul_le_mul' ha_val hg_pow
      have hm1 : w.val g ^ m = w.val g * w.val g ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hm1, ← mul_assoc] at hRHS_le
      have hgm1_pos : (0 : ℤᵐ⁰) < w.val g ^ (m - 1) :=
        pow_pos (zero_lt_one.trans hgt) (m - 1)
      have hcancel : w.val (Polynomial.aeval t D) * w.val g ≤
          WithZero.exp ((Dmax * poleOrder w t : ℕ) : ℤ) :=
        le_of_mul_le_mul_right hRHS_le hgm1_pos
      have hne_mul : w.val (Polynomial.aeval t D) * w.val g ≠ 0 :=
        mul_ne_zero ((map_ne_zero w.val).mpr hD_aeval_ne) ((map_ne_zero w.val).mpr hg)
      have hlog_le := (WithZero.log_le_iff_le_exp hne_mul).mpr hcancel
      rw [WithZero.log_mul ((map_ne_zero w.val).mpr hD_aeval_ne) ((map_ne_zero w.val).mpr hg)] at hlog_le
      have hpo : (poleOrder w g : ℤ) = WithZero.log (w.val g) := Int.toNat_of_nonneg (le_of_lt hg_pos)
      have hzo : -WithZero.log (w.val (Polynomial.aeval t D)) ≤ (zeroOrder w (Polynomial.aeval t D) : ℤ) :=
        Int.self_le_toNat _
      have : (poleOrder w g : ℤ) ≤ ((Dmax * poleOrder w t + zeroOrder w (Polynomial.aeval t D) : ℕ) : ℤ) := by
        push_cast at hlog_le ⊢; linarith
      exact_mod_cast this
    · have hle1 : w.val g ≤ 1 := le_of_not_gt hgt
      have hlog0 : WithZero.log (w.val g) ≤ 0 :=
        (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hg)).mpr (by simpa using hle1)
      have hpo0 : poleOrder w g = 0 := by unfold poleOrder; omega
      rw [hpo0]; exact Nat.zero_le _
  refine ⟨(Dmax + D.natDegree) * Module.finrank E K, fun T => ?_⟩
  have hsum_le : poleDegree T g ≤ Dmax * poleDegree T t + zeroDegree T (Polynomial.aeval t D) := by
    unfold poleDegree zeroDegree
    calc ∑ w ∈ T, residueDegree w * poleOrder w g
        ≤ ∑ w ∈ T, residueDegree w * (Dmax * poleOrder w t + zeroOrder w (Polynomial.aeval t D)) :=
          Finset.sum_le_sum fun w _ => Nat.mul_le_mul_left _ (hpt w)
      _ = Dmax * ∑ w ∈ T, residueDegree w * poleOrder w t +
            ∑ w ∈ T, residueDegree w * zeroOrder w (Polynomial.aeval t D) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun w _ => by ring
  obtain ⟨T', hT'⟩ := c7_proof F K ⟨t, ht_trans, ht_fin, ht_sep⟩ (Polynomial.aeval t D) hD_aeval_ne T
  have hD_pole : poleDegree T' (Polynomial.aeval t D) ≤ D.natDegree * poleDegree T' t := by
    unfold poleDegree
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hle_exp := val_aeval_poly_le_exp w t D
    have hpo_le : poleOrder w (Polynomial.aeval t D) ≤ D.natDegree * poleOrder w t := by
      have hne := (map_ne_zero w.val).mpr hD_aeval_ne
      have hlog := (WithZero.log_le_iff_le_exp hne).mpr hle_exp
      exact Int.toNat_le.mpr hlog
    calc residueDegree w * poleOrder w (Polynomial.aeval t D)
        ≤ residueDegree w * (D.natDegree * poleOrder w t) := Nat.mul_le_mul_left _ hpo_le
      _ = D.natDegree * (residueDegree w * poleOrder w t) := by ring
  have ht1 : poleDegree T t ≤ Module.finrank E K := c8_proof F K t T ⟨ht_trans, ht_fin, ht_sep⟩
  have ht2 : poleDegree T' t ≤ Module.finrank E K := c8_proof F K t T' ⟨ht_trans, ht_fin, ht_sep⟩
  calc poleDegree T g
      ≤ Dmax * poleDegree T t + zeroDegree T (Polynomial.aeval t D) := hsum_le
    _ ≤ Dmax * Module.finrank E K + D.natDegree * Module.finrank E K :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ht1) (hT'.trans (hD_pole.trans (Nat.mul_le_mul_left _ ht2)))
    _ = (Dmax + D.natDegree) * Module.finrank E K := by ring

lemma poleOrder_inv {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {g : K} (_hg : g ≠ 0) :
    poleOrder w g⁻¹ = zeroOrder w g := by
  unfold poleOrder zeroOrder
  rw [map_inv₀, WithZero.log_inv]

lemma zeroOrder_inv {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {g : K} (_hg : g ≠ 0) :
    zeroOrder w g⁻¹ = poleOrder w g := by
  unfold poleOrder zeroOrder
  rw [map_inv₀, WithZero.log_inv, neg_neg]

lemma zeroOrder_sub_poleOrder {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {g : K} :
    (poleOrder w g : ℤ) - (zeroOrder w g : ℤ) = WithZero.log (w.val g) := by
  unfold poleOrder zeroOrder
  rcases le_or_gt 0 (WithZero.log (w.val g)) with h | h <;> omega

/-- Every nonzero `g : K` has only finitely many places `w : Place F K` with `w.val g ≠ 1`. -/
theorem finite_places_val_ne_one {F K : Type} [Field F] [Field K] [Algebra F K]
    (hsep : ∃ t : K, Separating F K t) (g : K) (hg : g ≠ 0) :
    {w : Place F K | w.val g ≠ 1}.Finite := by
  classical
  have hfin_gt : ∀ x : K, x ≠ 0 → {w : Place F K | 1 < w.val x}.Finite := by
    intro x hx
    obtain ⟨M, hM⟩ := poleDegree_uniform_bound hsep x hx
    by_contra hinf
    rw [Set.not_finite] at hinf
    obtain ⟨T, hT_sub, hT_card⟩ := hinf.exists_subset_card_eq (M + 1)
    have hge : T.card ≤ poleDegree T x := by
      unfold poleDegree
      calc T.card = ∑ _w ∈ T, 1 := by simp
        _ ≤ ∑ w ∈ T, residueDegree w * poleOrder w x := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hw1 : 1 ≤ residueDegree w := one_le_residueDegree hsep w
            have hgt : 1 < w.val x := hT_sub hw
            have hpo : 1 ≤ poleOrder w x := by
              have hlog : 0 < WithZero.log (w.val x) :=
                (WithZero.lt_log_iff_exp_lt ((map_ne_zero w.val).mpr hx)).mpr (by simpa using hgt)
              unfold poleOrder; omega
            exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have := hM T; omega
  have hsub : {w : Place F K | w.val g ≠ 1} ⊆ {w | 1 < w.val g} ∪ {w | 1 < w.val g⁻¹} := by
    intro w hw
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · right
      change 1 < w.val g⁻¹
      rw [map_inv₀]
      have hpos : (0 : ℤᵐ⁰) < w.val g := zero_lt_iff.mpr ((map_ne_zero w.val).mpr hg)
      exact one_lt_inv₀ hpos |>.mpr hlt
    · left; exact hgt
  exact ((hfin_gt g hg).union (hfin_gt g⁻¹ (inv_ne_zero hg))).subset hsub

/-- **Exact 1D Product Formula (`exact_product_formula`):**
For any finite set `G` of nonzero elements of a 1D separable function field `K / F`, there is a
finite set of places `U` containing all zeros and poles of every `g ∈ G`, such that
`zeroDegree U g = poleDegree U g` (equivalently `∑ w ∈ U, deg(w) * log(w.val g) = 0`) for all `g ∈ G`. -/
theorem exact_product_formula {F K : Type} [Field F] [Field K] [Algebra F K]
    (hsep : ∃ t : K, Separating F K t) (G : Finset K) (hG : ∀ g ∈ G, g ≠ 0) :
    ∃ U : Finset (Place F K),
      (∀ g ∈ G, ∀ w : Place F K, w.val g ≠ 1 → w ∈ U) ∧
      (∀ g ∈ G, zeroDegree U g = poleDegree U g) ∧
      (∀ g ∈ G, ∑ w ∈ U, (residueDegree w : ℤ) * WithZero.log (w.val g) = 0) := by
  classical
  let supp : ∀ g ∈ G, Finset (Place F K) := fun g hg =>
    (finite_places_val_ne_one hsep g (hG g hg)).toFinset
  let U : Finset (Place F K) := G.attach.biUnion fun g => supp g.1 g.2
  have hcov : ∀ g ∈ G, ∀ w : Place F K, w.val g ≠ 1 → w ∈ U := by
    intro g hg w hw
    exact Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _,
      (Set.Finite.mem_toFinset _).mpr hw⟩
  have hzero_le_pole : ∀ g ∈ G, ∀ S : Finset (Place F K), zeroDegree S g ≤ zeroDegree U g := by
    intro g hg S
    unfold zeroDegree
    calc ∑ w ∈ S, residueDegree w * zeroOrder w g
        = ∑ w ∈ S ∩ U, residueDegree w * zeroOrder w g := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun w hw hnot => ?_
          have hw1 : w.val g = 1 := by
            by_contra hne; exact hnot (Finset.mem_inter.mpr ⟨hw, hcov g hg w hne⟩)
          simp [zeroOrder, hw1]
      _ ≤ ∑ w ∈ U, residueDegree w * zeroOrder w g :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => Nat.zero_le _)
  have hpole_le_U : ∀ g ∈ G, ∀ S : Finset (Place F K), poleDegree S g ≤ poleDegree U g := by
    intro g hg S
    unfold poleDegree
    calc ∑ w ∈ S, residueDegree w * poleOrder w g
        = ∑ w ∈ S ∩ U, residueDegree w * poleOrder w g := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun w hw hnot => ?_
          have hw1 : w.val g = 1 := by
            by_contra hne; exact hnot (Finset.mem_inter.mpr ⟨hw, hcov g hg w hne⟩)
          simp [poleOrder, hw1]
      _ ≤ ∑ w ∈ U, residueDegree w * poleOrder w g :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => Nat.zero_le _)
  have heq : ∀ g ∈ G, zeroDegree U g = poleDegree U g := by
    intro g hg
    have hg0 : g ≠ 0 := hG g hg
    obtain ⟨T1, hT1⟩ := c7_proof F K hsep g hg0 U
    have hle1 : zeroDegree U g ≤ poleDegree U g := hT1.trans (hpole_le_U g hg T1)
    obtain ⟨T2, hT2⟩ := c7_proof F K hsep g⁻¹ (inv_ne_zero hg0) U
    have hzd_inv : zeroDegree U g⁻¹ = poleDegree U g := by
      unfold zeroDegree poleDegree; refine Finset.sum_congr rfl fun w _ => by rw [zeroOrder_inv w hg0]
    have hpd_inv : poleDegree T2 g⁻¹ = zeroDegree T2 g := by
      unfold poleDegree zeroDegree; refine Finset.sum_congr rfl fun w _ => by rw [poleOrder_inv w hg0]
    rw [hzd_inv, hpd_inv] at hT2
    have hle2 : poleDegree U g ≤ zeroDegree U g := hT2.trans (hzero_le_pole g hg T2)
    exact le_antisymm hle1 hle2
  refine ⟨U, hcov, heq, fun g hg => ?_⟩
  have h1 : (poleDegree U g : ℤ) - (zeroDegree U g : ℤ) = 0 := by rw [heq g hg, sub_self]
  rw [← h1]
  unfold poleDegree zeroDegree
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_sub, zeroOrder_sub_poleOrder]

/-! ### Section 2: Polynomial Valuation, Gauss's Lemma, and Primitive Scaling -/

/-- Maximum coefficient valuation `max_j w.val (P.coeff j)` of a polynomial `P : Polynomial K`. -/
def polyMaxVal {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (P : Polynomial K) : ℤᵐ⁰ :=
  P.support.sup fun i => w.val (P.coeff i)

/-- Signed integer log of `polyMaxVal w P` (`0` for `P = 0`). -/
def polyLogMax {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (P : Polynomial K) : ℤ :=
  WithZero.log (polyMaxVal w P)

lemma val_coeff_le_polyMaxVal {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (P : Polynomial K) (i : ℕ) :
    w.val (P.coeff i) ≤ polyMaxVal w P := by
  by_cases hi : i ∈ P.support
  · exact Finset.le_sup (f := fun j => w.val (P.coeff j)) hi
  · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le

lemma polyMaxVal_le_iff {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (P : Polynomial K) (c : ℤᵐ⁰) :
    polyMaxVal w P ≤ c ↔ ∀ i, w.val (P.coeff i) ≤ c := by
  constructor
  · intro h i; exact (val_coeff_le_polyMaxVal w P i).trans h
  · intro h; exact Finset.sup_le fun i _ => h i

lemma polyMaxVal_ne_zero {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {P : Polynomial K} (hP : P ≠ 0) :
    polyMaxVal w P ≠ 0 := by
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  obtain ⟨i, hi⟩ := hne
  have hci : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hpos : (0 : ℤᵐ⁰) < w.val (P.coeff i) := zero_lt_iff.mpr ((map_ne_zero w.val).mpr hci)
  exact (hpos.trans_le (val_coeff_le_polyMaxVal w P i)).ne'

lemma polyMaxVal_C {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (c : K) :
    polyMaxVal w (Polynomial.C c) = w.val c := by
  apply le_antisymm
  · rw [polyMaxVal_le_iff]; intro i
    rw [Polynomial.coeff_C]; split_ifs
    · exact le_rfl
    · rw [map_zero]; exact zero_le
  · simpa using val_coeff_le_polyMaxVal w (Polynomial.C c) 0

lemma polyMaxVal_C_mul {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (c : K) (P : Polynomial K) :
    polyMaxVal w (Polynomial.C c * P) = w.val c * polyMaxVal w P := by
  apply le_antisymm
  · rw [polyMaxVal_le_iff]; intro i
    rw [Polynomial.coeff_C_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (val_coeff_le_polyMaxVal w P i) zero_le
  · by_cases hP : P = 0
    · simp [hP, polyMaxVal]
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (Polynomial.support_nonempty.mpr hP)
        (fun j => w.val (P.coeff j))
      rw [Finset.sup'_eq_sup] at hmax
      change polyMaxVal w P = w.val (P.coeff i) at hmax
      rw [hmax, ← map_mul, ← Polynomial.coeff_C_mul]
      exact val_coeff_le_polyMaxVal w (Polynomial.C c * P) i

/-- **Gauss's Lemma for `polyMaxVal`:** `polyMaxVal w (P * Q) = polyMaxVal w P * polyMaxVal w Q`. -/
theorem polyMaxVal_mul {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (P Q : Polynomial K) :
    polyMaxVal w (P * Q) = polyMaxVal w P * polyMaxVal w Q := by
  classical
  by_cases hP : P = 0
  · simp [hP, polyMaxVal]
  by_cases hQ : Q = 0
  · simp [hQ, polyMaxVal]
  apply le_antisymm
  · rw [polyMaxVal_le_iff]; intro k
    rw [Polynomial.coeff_mul]
    refine w.val.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_mul' (val_coeff_le_polyMaxVal w P x.1) (val_coeff_le_polyMaxVal w Q x.2)
  · -- Pick the smallest indices `i0`, `j0` attaining `polyMaxVal w P` and `polyMaxVal w Q`.
    have hexP : ∃ i, w.val (P.coeff i) = polyMaxVal w P := by
      obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup' (Polynomial.support_nonempty.mpr hP)
        (fun j => w.val (P.coeff j))
      rw [Finset.sup'_eq_sup] at hmax; exact ⟨i, hmax.symm⟩
    have hexQ : ∃ j, w.val (Q.coeff j) = polyMaxVal w Q := by
      obtain ⟨j, _, hmax⟩ := Finset.exists_mem_eq_sup' (Polynomial.support_nonempty.mpr hQ)
        (fun l => w.val (Q.coeff l))
      rw [Finset.sup'_eq_sup] at hmax; exact ⟨j, hmax.symm⟩
    let i0 := Nat.find hexP
    let j0 := Nat.find hexQ
    have hi0 : w.val (P.coeff i0) = polyMaxVal w P := Nat.find_spec hexP
    have hj0 : w.val (Q.coeff j0) = polyMaxVal w Q := Nat.find_spec hexQ
    have hi0_lt : ∀ i < i0, w.val (P.coeff i) < polyMaxVal w P := fun i hi =>
      lt_of_le_of_ne (val_coeff_le_polyMaxVal w P i) (Nat.find_min hexP hi)
    have hj0_lt : ∀ j < j0, w.val (Q.coeff j) < polyMaxVal w Q := fun j hj =>
      lt_of_le_of_ne (val_coeff_le_polyMaxVal w Q j) (Nat.find_min hexQ hj)
    have hmem : (i0, j0) ∈ Finset.antidiagonal (i0 + j0) := Finset.mem_antidiagonal.mpr rfl
    have hsplit : (P * Q).coeff (i0 + j0) =
        P.coeff i0 * Q.coeff j0 +
          ∑ x ∈ (Finset.antidiagonal (i0 + j0)).erase (i0, j0), P.coeff x.1 * Q.coeff x.2 := by
      rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hposP : (0 : ℤᵐ⁰) < polyMaxVal w P := zero_lt_iff.mpr (polyMaxVal_ne_zero w hP)
    have hposQ : (0 : ℤᵐ⁰) < polyMaxVal w Q := zero_lt_iff.mpr (polyMaxVal_ne_zero w hQ)
    have hrest_lt : w.val (∑ x ∈ (Finset.antidiagonal (i0 + j0)).erase (i0, j0),
        P.coeff x.1 * Q.coeff x.2) < polyMaxVal w P * polyMaxVal w Q := by
      have hsup : w.val (∑ x ∈ (Finset.antidiagonal (i0 + j0)).erase (i0, j0),
          P.coeff x.1 * Q.coeff x.2) ≤
          ((Finset.antidiagonal (i0 + j0)).erase (i0, j0)).sup
            (fun x => w.val (P.coeff x.1 * Q.coeff x.2)) :=
        w.val.map_sum_le fun x hx =>
          Finset.le_sup (f := fun x => w.val (P.coeff x.1 * Q.coeff x.2)) hx
      refine hsup.trans_lt ?_
      rw [Finset.sup_lt_iff (mul_pos hposP hposQ)]
      intro x hx
      have hne : x ≠ (i0, j0) := (Finset.mem_erase.mp hx).1
      have hsum : x.1 + x.2 = i0 + j0 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rw [map_mul]
      by_cases hlt1 : x.1 < i0
      · exact (mul_le_mul_of_nonneg_left (val_coeff_le_polyMaxVal w Q x.2) zero_le).trans_lt
          (mul_lt_mul_of_pos_right (hi0_lt x.1 hlt1) hposQ)
      · have hlt2 : x.2 < j0 := by
          rcases x with ⟨a, b⟩
          have : a ≠ i0 ∨ b ≠ j0 := by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
          dsimp at hsum hlt1 ⊢; omega
        exact (mul_le_mul_of_nonneg_right (val_coeff_le_polyMaxVal w P x.1) zero_le).trans_lt
          (mul_lt_mul_of_pos_left (hj0_lt x.2 hlt2) hposP)
    have hmain : w.val (P.coeff i0 * Q.coeff j0) = polyMaxVal w P * polyMaxVal w Q := by
      rw [map_mul, hi0, hj0]
    have heq_val : w.val ((P * Q).coeff (i0 + j0)) = polyMaxVal w P * polyMaxVal w Q := by
      rw [hsplit, w.val.map_add_eq_of_lt_left (hmain ▸ hrest_lt), hmain]
    rw [← heq_val]
    exact val_coeff_le_polyMaxVal w (P * Q) (i0 + j0)

lemma polyLogMax_mul {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {P Q : Polynomial K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    polyLogMax w (P * Q) = polyLogMax w P + polyLogMax w Q := by
  unfold polyLogMax
  rw [polyMaxVal_mul, WithZero.log_mul (polyMaxVal_ne_zero w hP) (polyMaxVal_ne_zero w hQ)]

lemma polyLogMax_C_mul {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {c : K} (hc : c ≠ 0) {P : Polynomial K} (hP : P ≠ 0) :
    polyLogMax w (Polynomial.C c * P) = WithZero.log (w.val c) + polyLogMax w P := by
  unfold polyLogMax
  rw [polyMaxVal_C_mul, WithZero.log_mul ((map_ne_zero w.val).mpr hc) (polyMaxVal_ne_zero w hP)]

lemma polyLogMax_pow {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {P : Polynomial K} (hP : P ≠ 0) (n : ℕ) :
    polyLogMax w (P ^ n) = (n : ℤ) * polyLogMax w P := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : Polynomial K) = Polynomial.C 1 from Polynomial.C_1.symm,
      polyLogMax, polyMaxVal_C, map_one, WithZero.log_one]; simp
  | succ k ih =>
    rw [pow_succ, polyLogMax_mul w (pow_ne_zero k hP) hP, ih]
    push_cast; ring

lemma polyLogMax_prod {F K ι : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (s : Finset ι) (P : ι → Polynomial K) (hP : ∀ i ∈ s, P i ≠ 0) :
    polyLogMax w (∏ i ∈ s, P i) = ∑ i ∈ s, polyLogMax w (P i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty,
      show (1 : Polynomial K) = Polynomial.C 1 from Polynomial.C_1.symm,
      polyLogMax, polyMaxVal_C, map_one, WithZero.log_one]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      polyLogMax_mul w (hP a (Finset.mem_insert_self a t))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hP i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))]

lemma exists_primitive_scale {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {P : Polynomial K} (hP : P ≠ 0) :
    ∃ u : K, u ≠ 0 ∧ w.val u = (polyMaxVal w P)⁻¹ ∧
      WithZero.log (w.val u) = -polyLogMax w P ∧
      polyMaxVal w (Polynomial.C u * P) = 1 ∧
      ∀ i, w.val ((Polynomial.C u * P).coeff i) ≤ 1 := by
  have hne : polyMaxVal w P ≠ 0 := polyMaxVal_ne_zero w hP
  obtain ⟨u, hu⟩ := w.surj (polyMaxVal w P)⁻¹
  have hu_ne : u ≠ 0 := fun h0 => inv_ne_zero hne (by rw [← hu, h0, map_zero])
  have hlog : WithZero.log (w.val u) = -polyLogMax w P := by
    rw [hu, WithZero.log_inv]; rfl
  have hpm : polyMaxVal w (Polynomial.C u * P) = 1 := by
    rw [polyMaxVal_C_mul, hu, inv_mul_cancel₀ hne]
  exact ⟨u, hu_ne, hu, hlog, hpm, (polyMaxVal_le_iff w _ 1).mp (le_of_eq hpm)⟩

lemma val_eval_le_polyMaxVal {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (P : Polynomial K) (a : K) :
    w.val (P.eval a) ≤ polyMaxVal w P * max 1 (w.val a) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine w.val.map_sum_le fun i hi => ?_
  rw [map_mul, map_pow]
  have hid : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (1 : ℤᵐ⁰) ≤ max 1 (w.val a) := le_max_left _ _
  exact mul_le_mul' (val_coeff_le_polyMaxVal w P i)
    ((pow_le_pow_left' (le_max_right 1 (w.val a)) i).trans (pow_le_pow_right₀ h1 hid))

lemma log_val_eval_le {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {P : Polynomial K} (hP : P ≠ 0) {a : K} (heva : P.eval a ≠ 0) :
    WithZero.log (w.val (P.eval a)) ≤ polyLogMax w P + (P.natDegree : ℤ) * (poleOrder w a : ℤ) := by
  have hle := val_eval_le_polyMaxVal w P a
  have hmax_le : max (1 : ℤᵐ⁰) (w.val a) ≤ WithZero.exp (poleOrder w a : ℤ) := by
    refine max_le (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact Nat.cast_nonneg _) ?_
    by_cases ha : w.val a = 0
    · rw [ha]; exact zero_le
    · rw [← WithZero.log_le_iff_le_exp ha, poleOrder]; exact Int.self_le_toNat _
  have hpm_eq : polyMaxVal w P = WithZero.exp (polyLogMax w P) :=
    (WithZero.exp_log (polyMaxVal_ne_zero w hP)).symm
  have hle2 : w.val (P.eval a) ≤
      WithZero.exp (polyLogMax w P + (P.natDegree : ℤ) * (poleOrder w a : ℤ)) := by
    calc w.val (P.eval a)
        ≤ polyMaxVal w P * max 1 (w.val a) ^ P.natDegree := hle
      _ ≤ WithZero.exp (polyLogMax w P) * WithZero.exp (poleOrder w a : ℤ) ^ P.natDegree := by
          rw [hpm_eq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left' hmax_le _) zero_le
      _ = WithZero.exp (polyLogMax w P + (P.natDegree : ℤ) * (poleOrder w a : ℤ)) := by
          rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]
  exact (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr heva)).mpr hle2

/-! ### Section 3: Sylvester Resultant & Discriminant Valuation over a DVR -/

lemma natDegree_comp_X_add_C {K : Type*} [Field K] (f : Polynomial K) (r : K) :
    (f.comp (Polynomial.X + Polynomial.C r)).natDegree = f.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

lemma leadingCoeff_comp_X_add_C {K : Type*} [Field K] (f : Polynomial K) (r : K) :
    (f.comp (Polynomial.X + Polynomial.C r)).leadingCoeff = f.leadingCoeff := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega),
      (Polynomial.monic_X_add_C r).leadingCoeff, one_pow, mul_one]

lemma roots_comp_X_add_C {K : Type*} [Field K] (f : Polynomial K) (r : K) :
    (f.comp (Polynomial.X + Polynomial.C r)).roots = f.roots.map (fun α => α - r) := by
  classical
  by_cases hf : f = 0
  · simp [hf]
  · have hfc : f.comp (Polynomial.X + Polynomial.C r) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C r)) h0
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at h1
      exact hf h1
    refine Multiset.ext.mpr fun x => ?_
    rw [Polynomial.count_roots, Multiset.count_map]
    have hcard : (Multiset.filter (fun α => x = α - r) f.roots).card = f.rootMultiplicity (x + r) := by
      have heq : Multiset.filter (fun α => x = α - r) f.roots =
          Multiset.filter (fun α => x + r = α) f.roots := by
        congr 1; ext α; constructor <;> intro h <;> [exact (eq_add_of_sub_eq h.symm).symm; exact eq_sub_of_add_eq h]
      rw [heq, ← Multiset.count_eq_card_filter_eq, Polynomial.count_roots]
    rw [hcard]
    -- Show `rootMultiplicity x (f.comp (X + C r)) = rootMultiplicity (x + r) f`.
    have hdvd_iff : ∀ k : ℕ, (Polynomial.X - Polynomial.C x) ^ k ∣ f.comp (Polynomial.X + Polynomial.C r) ↔
        (Polynomial.X - Polynomial.C (x + r)) ^ k ∣ f := fun k => by
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨q.comp (Polynomial.X - Polynomial.C r), ?_⟩
        have h1 := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C r)) hq
        rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, sub_sub, ← map_add, add_comm r x] at h1
        exact h1
      · rintro ⟨q, hq⟩
        refine ⟨q.comp (Polynomial.X + Polynomial.C r), ?_⟩
        have h1 := congrArg (fun p => p.comp (Polynomial.X + Polynomial.C r)) hq
        rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
          Polynomial.C_comp, map_add, add_sub_add_right_eq_sub] at h1
        exact h1
    exact le_antisymm
      ((Polynomial.le_rootMultiplicity_iff hf).mpr ((hdvd_iff _).mp (Polynomial.pow_rootMultiplicity_dvd _ _)))
      ((Polynomial.le_rootMultiplicity_iff hfc).mpr ((hdvd_iff _).mpr (Polynomial.pow_rootMultiplicity_dvd _ _)))

/-- Translation invariance of the Sylvester resultant over any field `K`. -/
theorem resultant_comp_X_add_C {K : Type*} [Field K] (f g : Polynomial K) (r : K) :
    Polynomial.resultant (f.comp (Polynomial.X + Polynomial.C r))
      (g.comp (Polynomial.X + Polynomial.C r)) f.natDegree g.natDegree =
    Polynomial.resultant f g f.natDegree g.natDegree := by
  by_cases hf : f = 0
  · subst hf; simp
  by_cases hg : g = 0
  · subst hg; simp
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  apply ι.injective
  rw [← Polynomial.resultant_map_map, ← Polynomial.resultant_map_map]
  set fL := f.map ι
  set gL := g.map ι
  set rL := ι r
  have hfL_ne : fL ≠ 0 := Polynomial.map_ne_zero hf
  have hgL_ne : gL ≠ 0 := Polynomial.map_ne_zero hg
  have hfL_deg : fL.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective _
  have hgL_deg : gL.natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective _
  have hcomp_map : ∀ p : Polynomial K,
      (p.comp (Polynomial.X + Polynomial.C r)).map ι = (p.map ι).comp (Polynomial.X + Polynomial.C rL) := fun p => by
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  rw [hcomp_map f, hcomp_map g, ← hfL_deg, ← hgL_deg]
  -- Factor out leading coefficients to reduce to monic split polynomials!
  let cf := fL.leadingCoeff
  let cg := gL.leadingCoeff
  have hcf : cf ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfL_ne
  have hcg : cg ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgL_ne
  let fm := fL * Polynomial.C cf⁻¹
  let gm := gL * Polynomial.C cg⁻¹
  have hfm_mon : fm.Monic := Polynomial.monic_mul_leadingCoeff_inv hfL_ne
  have hgm_mon : gm.Monic := Polynomial.monic_mul_leadingCoeff_inv hgL_ne
  have hfm_deg : fm.natDegree = fL.natDegree := by
    dsimp only [fm]; rw [mul_comm]; exact Polynomial.natDegree_C_mul (inv_ne_zero hcf)
  have hgm_deg : gm.natDegree = gL.natDegree := by
    dsimp only [gm]; rw [mul_comm]; exact Polynomial.natDegree_C_mul (inv_ne_zero hcg)
  have hfL_eq : fL = Polynomial.C cf * fm := by
    dsimp only [fm]; rw [mul_comm fL, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcf, map_one, one_mul]
  have hgL_eq : gL = Polynomial.C cg * gm := by
    dsimp only [gm]; rw [mul_comm gL, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcg, map_one, one_mul]
  have hf_comp_eq : fL.comp (Polynomial.X + Polynomial.C rL) =
      Polynomial.C cf * (fm.comp (Polynomial.X + Polynomial.C rL)) := by
    conv_lhs => rw [hfL_eq]
    rw [Polynomial.mul_comp, Polynomial.C_comp]
  have hg_comp_eq : gL.comp (Polynomial.X + Polynomial.C rL) =
      Polynomial.C cg * (gm.comp (Polynomial.X + Polynomial.C rL)) := by
    conv_lhs => rw [hgL_eq]
    rw [Polynomial.mul_comp, Polynomial.C_comp]
  rw [← hfm_deg, ← hgm_deg]
  rw [hf_comp_eq, hg_comp_eq, Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right]
  conv_rhs => rw [hfL_eq, hgL_eq, Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right]
  congr 1; congr 1
  have hfm_c_mon : (fm.comp (Polynomial.X + Polynomial.C rL)).Monic := by
    rw [Polynomial.Monic, leadingCoeff_comp_X_add_C]; exact hfm_mon
  have hgm_c_mon : (gm.comp (Polynomial.X + Polynomial.C rL)).Monic := by
    rw [Polynomial.Monic, leadingCoeff_comp_X_add_C]; exact hgm_mon
  have hfm_c_deg : (fm.comp (Polynomial.X + Polynomial.C rL)).natDegree = fm.natDegree :=
    natDegree_comp_X_add_C fm rL
  have hgm_c_deg : (gm.comp (Polynomial.X + Polynomial.C rL)).natDegree = gm.natDegree :=
    natDegree_comp_X_add_C gm rL
  conv_lhs => rw [← hfm_c_deg, ← hgm_c_deg]
  rw [Polynomial.resultant_eq_prod_roots_sub _ _ hfm_c_mon hgm_c_mon (IsAlgClosed.splits _) (IsAlgClosed.splits _),
    Polynomial.resultant_eq_prod_roots_sub _ _ hfm_mon hgm_mon (IsAlgClosed.splits _) (IsAlgClosed.splits _),
    roots_comp_X_add_C fm rL, roots_comp_X_add_C gm rL]
  have hmp : ∀ s t : Multiset L,
      Multiset.map (fun ij : L × L => ij.1 - ij.2)
        (Multiset.map (fun α => α - rL) s ×ˢ Multiset.map (fun α => α - rL) t) =
      Multiset.map (fun ij : L × L => ij.1 - ij.2) (s ×ˢ t) := by
    intro s t
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.cons_product, Multiset.cons_product,
        Multiset.map_add, Multiset.map_add, ih, Multiset.map_map, Multiset.map_map,
        Multiset.map_map]
      congr 1; refine Multiset.map_congr rfl fun b _ => by dsimp; ring
  rw [hmp]

/-- Translation invariance of the discriminant over any field `K`. -/
theorem discr_comp_X_add_C {K : Type*} [Field K] {f : Polynomial K} (hf : 0 < f.natDegree) (r : K) :
    Polynomial.discr (f.comp (Polynomial.X + Polynomial.C r)) = Polynomial.discr f := by
  have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at hf
  have hdeg_pos : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hf
  have hfc_deg : (f.comp (Polynomial.X + Polynomial.C r)).natDegree = f.natDegree :=
    natDegree_comp_X_add_C f r
  have hfc_pos : 0 < (f.comp (Polynomial.X + Polynomial.C r)).degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (hfc_deg ▸ hf)
  have h1 := Polynomial.resultant_deriv hfc_pos
  have h2 := Polynomial.resultant_deriv hdeg_pos
  have hder : (f.comp (Polynomial.X + Polynomial.C r)).derivative =
      f.derivative.comp (Polynomial.X + Polynomial.C r) := by
    rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul]
  rw [hfc_deg, hder, leadingCoeff_comp_X_add_C] at h1
  -- Compare `resultant (f.comp ...) (f.derivative.comp ...) f.natDegree (f.natDegree - 1)`.
  have hres_eq : Polynomial.resultant (f.comp (Polynomial.X + Polynomial.C r))
      (f.derivative.comp (Polynomial.X + Polynomial.C r)) f.natDegree (f.natDegree - 1) =
      Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1) := by
    by_cases hfd : f.derivative = 0
    · rw [hfd, Polynomial.zero_comp, Polynomial.resultant_zero_right, Polynomial.resultant_zero_right,
        zero_pow (by omega : f.natDegree ≠ 0), zero_mul, zero_mul]
    · have hle : f.derivative.natDegree ≤ f.natDegree - 1 := Polynomial.natDegree_derivative_le f
      have hd_eq : f.natDegree - 1 = f.derivative.natDegree + (f.natDegree - 1 - f.derivative.natDegree) := by omega
      have hcf : (f.comp (Polynomial.X + Polynomial.C r)).coeff f.natDegree = f.coeff f.natDegree := by
        conv_lhs => rw [← hfc_deg]
        exact leadingCoeff_comp_X_add_C f r
      rw [hd_eq,
        Polynomial.resultant_add_right_deg _ _ _ _ _ (by rw [natDegree_comp_X_add_C]),
        Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl,
        hcf, resultant_comp_X_add_C]
  rw [hres_eq, h2] at h1
  have hlc : (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simp)) (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
  exact mul_left_cancel₀ hlc h1.symm

lemma discr_C_mul {K : Type*} [Field K] {f : Polynomial K} (hf : 0 < f.natDegree) {c : K} (hc : c ≠ 0) :
    Polynomial.discr (Polynomial.C c * f) = c ^ (2 * f.natDegree - 2) * Polynomial.discr f := by
  have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at hf
  have hcf_deg : (Polynomial.C c * f).natDegree = f.natDegree := Polynomial.natDegree_C_mul hc
  have h1 := Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp (hcf_deg ▸ hf))
  have h2 := Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp hf)
  rw [hcf_deg, Polynomial.derivative_C_mul, Polynomial.resultant_C_mul_left,
    Polynomial.resultant_C_mul_right, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h1
  rw [h2] at h1
  have hlc : (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)) hc
  apply mul_left_cancel₀ hlc
  have hpow : c ^ (f.natDegree - 1) * c ^ f.natDegree = c * c ^ (2 * f.natDegree - 2) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  calc (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * c * Polynomial.discr (Polynomial.C c * f)
      = (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) * (c * f.leadingCoeff) * Polynomial.discr (Polynomial.C c * f) := by ring
    _ = c ^ (f.natDegree - 1) * (c ^ f.natDegree * ((-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr)) := h1.symm
    _ = (c ^ (f.natDegree - 1) * c ^ f.natDegree) * ((-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr) := by ring
    _ = (c * c ^ (2 * f.natDegree - 2)) * ((-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr) := by rw [hpow]
    _ = (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * c * (c ^ (2 * f.natDegree - 2) * f.discr) := by ring

/-- Row-divisibility valuation bound on a matrix determinant over `K`: if every entry has `w.val ≤ 1`
and every entry in the first `e` rows has `w.val < 1` (hence `≤ exp (-1)`), then `w.val M.det ≤ exp (-e)`. -/
lemma val_det_le_of_first_rows_lt_one {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {N : ℕ} (M : Matrix (Fin N) (Fin N) K) {e : ℕ} (he : e ≤ N)
    (hle1 : ∀ i j, w.val (M i j) ≤ 1)
    (hlt1 : ∀ i : Fin N, i.1 < e → ∀ j, w.val (M i j) < 1) :
    w.val M.det ≤ WithZero.exp (-(e : ℤ)) := by
  have hlt_exp : ∀ i : Fin N, i.1 < e → ∀ j, w.val (M i j) ≤ WithZero.exp (-1 : ℤ) := by
    intro i hi j
    by_cases h0 : w.val (M i j) = 0
    · rw [h0]; exact zero_le
    · have hlog_neg : WithZero.log (w.val (M i j)) < 0 :=
        (WithZero.log_lt_iff_lt_exp h0).mpr (by simpa using hlt1 i hi j)
      exact (WithZero.log_le_iff_le_exp h0).mp (by omega)
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine w.val.map_sum_le fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul]
  have hsign : w.val ((Equiv.Perm.sign σ : ℤ) : K) ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · simp [h1]
    · simp [h1, Valuation.map_neg]
  have hprod : w.val (∏ i : Fin N, M.transpose (σ i) i) ≤ WithZero.exp (-(e : ℤ)) := by
    rw [map_prod]
    let S_lo : Finset (Fin N) := Finset.univ.filter fun i => i.1 < e
    let S_hi : Finset (Fin N) := Finset.univ.filter fun i => ¬ (i.1 < e)
    have hcard_lo : S_lo.card = e := by
      have hbij : S_lo = Finset.univ.map ⟨fun k : Fin e => ⟨k.1, lt_of_lt_of_le k.2 he⟩,
          fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext ⟨i, hi⟩
        simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨⟨k, hk⟩, hki⟩ => by
          have hk' : k = i := congrArg Fin.val hki
          omega⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    have hsplit : ∏ i : Fin N, w.val (M.transpose (σ i) i) =
        (∏ i ∈ S_lo, w.val (M i (σ i))) * (∏ i ∈ S_hi, w.val (M i (σ i))) := by
      simpa [S_lo, S_hi, Matrix.transpose_apply] using
        (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i.1 < e)
          (fun i => w.val (M i (σ i)))).symm
    rw [hsplit]
    have hlo : ∏ i ∈ S_lo, w.val (M i (σ i)) ≤ WithZero.exp (-(e : ℤ)) := by
      calc ∏ i ∈ S_lo, w.val (M i (σ i))
          ≤ ∏ _i ∈ S_lo, WithZero.exp (-1 : ℤ) :=
            Finset.prod_le_prod fun i hi => hlt_exp i (Finset.mem_filter.mp hi).2 (σ i)
        _ = WithZero.exp (-1 : ℤ) ^ S_lo.card := Finset.prod_const _
        _ = WithZero.exp (-(e : ℤ)) := by
            rw [hcard_lo, ← WithZero.exp_nsmul, nsmul_eq_mul]; simp
    have hhi : ∏ i ∈ S_hi, w.val (M i (σ i)) ≤ 1 :=
      Finset.prod_le_one fun i _ => hle1 i (σ i)
    calc (∏ i ∈ S_lo, w.val (M i (σ i))) * (∏ i ∈ S_hi, w.val (M i (σ i)))
        ≤ WithZero.exp (-(e : ℤ)) * 1 := mul_le_mul' hlo hhi
      _ = WithZero.exp (-(e : ℤ)) := mul_one _
  calc w.val ((Equiv.Perm.sign σ : ℤ) : K) * w.val (∏ i : Fin N, M.transpose (σ i) i)
      ≤ 1 * WithZero.exp (-(e : ℤ)) := mul_le_mul' hsign hprod
    _ = WithZero.exp (-(e : ℤ)) := one_mul _

/-- **Resultant valuation bound:** If `f, g ∈ K[X]` have `w.val ≤ 1` on all coefficients, `w.val z ≤ 1`,
and `(hasseDeriv j f).eval z`, `(hasseDeriv k g).eval z` have `w.val < 1` for `j < e_f`, `k < e_g`,
then `w.val (resultant f g) ≤ exp (- min e_f e_g)`. -/
theorem val_resultant_le_of_root_order {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {f g : Polynomial K} (_hf : f ≠ 0) (_hg : g ≠ 0)
    (hf1 : ∀ i, w.val (f.coeff i) ≤ 1) (hg1 : ∀ i, w.val (g.coeff i) ≤ 1)
    {z : K} (hz1 : w.val z ≤ 1) {ef eg : ℕ}
    (_hef_le : ef ≤ f.natDegree) (heg_le : eg ≤ g.natDegree)
    (hef : ∀ j < ef, w.val ((Polynomial.hasseDeriv j f).eval z) < 1)
    (heg : ∀ k < eg, w.val ((Polynomial.hasseDeriv k g).eval z) < 1) :
    w.val (Polynomial.resultant f g f.natDegree g.natDegree) ≤ WithZero.exp (-(min ef eg : ℤ)) := by
  let f' := f.comp (Polynomial.X + Polynomial.C z)
  let g' := g.comp (Polynomial.X + Polynomial.C z)
  rw [← resultant_comp_X_add_C f g z]
  have hcoeff_shift : ∀ (p : Polynomial K) (j : ℕ),
      (p.comp (Polynomial.X + Polynomial.C z)).coeff j = (Polynomial.hasseDeriv j p).eval z :=
    fun p j => coeff_comp_X_add_C_eq_eval_hasseDeriv p z j
  have hf'1 : ∀ i, w.val (f'.coeff i) ≤ 1 := fun i => by
    rw [hcoeff_shift f i, Polynomial.eval_eq_sum_range]
    refine w.val.map_sum_le fun k _ => ?_
    rw [map_mul, map_pow, Polynomial.hasseDeriv_coeff, map_mul]
    have hch : w.val (((k + i).choose i : ℕ) : K) ≤ 1 := by
      by_cases h0 : (((k + i).choose i : ℕ) : K) = 0
      · rw [h0, map_zero]; exact zero_le
      · have : (((k + i).choose i : ℕ) : K) = algebraMap F K (((k + i).choose i : ℕ) : F) := by simp
        rw [this, w.trivial _ (by intro h; apply h0; rw [this, h, map_zero])]
    calc w.val (((k + i).choose i : ℕ) : K) * w.val (f.coeff (k + i)) * w.val z ^ k
        ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' hch (hf1 _)) (pow_le_one' hz1 k)
      _ = 1 := by simp
  have hg'1 : ∀ i, w.val (g'.coeff i) ≤ 1 := fun i => by
    rw [hcoeff_shift g i, Polynomial.eval_eq_sum_range]
    refine w.val.map_sum_le fun k _ => ?_
    rw [map_mul, map_pow, Polynomial.hasseDeriv_coeff, map_mul]
    have hch : w.val (((k + i).choose i : ℕ) : K) ≤ 1 := by
      by_cases h0 : (((k + i).choose i : ℕ) : K) = 0
      · rw [h0, map_zero]; exact zero_le
      · have : (((k + i).choose i : ℕ) : K) = algebraMap F K (((k + i).choose i : ℕ) : F) := by simp
        rw [this, w.trivial _ (by intro h; apply h0; rw [this, h, map_zero])]
    calc w.val (((k + i).choose i : ℕ) : K) * w.val (g.coeff (k + i)) * w.val z ^ k
        ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' hch (hg1 _)) (pow_le_one' hz1 k)
      _ = 1 := by simp
  unfold Polynomial.resultant
  rw [← Nat.cast_min]
  refine val_det_le_of_first_rows_lt_one w (Polynomial.sylvester f' g' f.natDegree g.natDegree)
    (e := min ef eg) (by omega) ?_ ?_
  · intro i j
    unfold Polynomial.sylvester; simp only [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j1 =>
      rw [Fin.addCases_left]; split_ifs
      · exact hg'1 _
      · rw [map_zero]; exact zero_le
    | right j1 =>
      rw [Fin.addCases_right]; split_ifs
      · exact hf'1 _
      · rw [map_zero]; exact zero_le
  · intro i hi j
    unfold Polynomial.sylvester; simp only [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j1 =>
      rw [Fin.addCases_left]; split_ifs
      · rw [hcoeff_shift g]; exact heg _ (by omega)
      · rw [map_zero]; exact zero_lt_one
    | right j1 =>
      rw [Fin.addCases_right]; split_ifs
      · rw [hcoeff_shift f]; exact hef _ (by omega)
      · rw [map_zero]; exact zero_lt_one

/-- **Discriminant valuation bound:** If `f ∈ K[X]` (`0 < f.natDegree`) has `w.val ≤ 1` on all
coefficients, `w.val z ≤ 1`, and `(hasseDeriv j f).eval z` has `w.val < 1` for `j < e_f`, then
`w.val (discr f) ≤ exp (-(e_f - 1))`. -/
theorem val_discr_le_of_root_order {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {f : Polynomial K} (hf : 0 < f.natDegree)
    (hf1 : ∀ i, w.val (f.coeff i) ≤ 1)
    {z : K} (hz1 : w.val z ≤ 1) {ef : ℕ} (hef_le : ef ≤ f.natDegree)
    (hef : ∀ j < ef, w.val ((Polynomial.hasseDeriv j f).eval z) < 1) :
    w.val (Polynomial.discr f) ≤ WithZero.exp (-((ef - 1 : ℕ) : ℤ)) := by
  let f' := f.comp (Polynomial.X + Polynomial.C z)
  rw [← discr_comp_X_add_C hf z]
  have hf'_deg : f'.natDegree = f.natDegree := natDegree_comp_X_add_C f z
  have hcoeff_shift : ∀ j : ℕ, f'.coeff j = (Polynomial.hasseDeriv j f).eval z :=
    fun j => coeff_comp_X_add_C_eq_eval_hasseDeriv f z j
  have hnat_val : ∀ n : ℕ, w.val (n : K) ≤ 1 := fun n => by
    by_cases h0 : (n : K) = 0
    · rw [h0, map_zero]; exact zero_le
    · have : (n : K) = algebraMap F K (n : F) := by simp
      rw [this, w.trivial _ (fun h => h0 (by rw [this, h, map_zero]))]
  have hf'1 : ∀ i, w.val (f'.coeff i) ≤ 1 := fun i => by
    rw [hcoeff_shift i, Polynomial.eval_eq_sum_range]
    refine w.val.map_sum_le fun k _ => ?_
    rw [map_mul, map_pow, Polynomial.hasseDeriv_coeff, map_mul]
    calc w.val (((k + i).choose i : ℕ) : K) * w.val (f.coeff (k + i)) * w.val z ^ k
        ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' (hnat_val _) (hf1 _)) (pow_le_one' hz1 k)
      _ = 1 := by simp
  unfold Polynomial.discr
  rw [map_mul]
  have hsign : w.val ((-1 : K) ^ (f'.natDegree * (f'.natDegree - 1) / 2)) = 1 := by
    rw [map_pow, Valuation.map_neg, map_one, one_pow]
  rw [hsign, mul_one]
  have hf'_ne0 : f'.natDegree ≠ 0 := by omega
  refine val_det_le_of_first_rows_lt_one w (Polynomial.sylvesterDeriv f') (by omega) ?_ ?_
  · intro i j
    unfold Polynomial.sylvesterDeriv
    rw [dite_eq_right hf'_ne0]
    by_cases hbot : i.1 = 2 * f'.natDegree - 2
    · have hi_eq : i = ⟨2 * f'.natDegree - 2, by omega⟩ := Fin.ext hbot
      rw [hi_eq, Matrix.updateRow_self]
      split_ifs
      · rw [map_one]
      · exact hnat_val _
      · rw [map_zero]; exact zero_le
    · rw [Matrix.updateRow_ne (Fin.ne_of_val_ne hbot)]
      unfold Polynomial.sylvester; simp only [Matrix.of_apply]
      induction j using Fin.addCases with
      | left j1 =>
        rw [Fin.addCases_left]; split_ifs
        · exact hf'1 _
        · rw [map_zero]; exact zero_le
      | right j1 =>
        rw [Fin.addCases_right]; split_ifs
        · rw [Polynomial.coeff_derivative, map_mul, ← Nat.cast_add_one]
          calc w.val (f'.coeff _) * w.val (_ : K) ≤ 1 * 1 := mul_le_mul' (hf'1 _) (hnat_val _)
            _ = 1 := mul_one _
        · rw [map_zero]; exact zero_le
  · intro i hi j
    unfold Polynomial.sylvesterDeriv
    rw [dite_eq_right hf'_ne0]
    have hbot : i.1 ≠ 2 * f'.natDegree - 2 := by omega
    rw [Matrix.updateRow_ne (Fin.ne_of_val_ne hbot)]
    unfold Polynomial.sylvester; simp only [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j1 =>
      rw [Fin.addCases_left]; split_ifs
      · rw [hcoeff_shift]; exact hef _ (by omega)
      · rw [map_zero]; exact zero_lt_one
    | right j1 =>
      rw [Fin.addCases_right]; split_ifs
      · rw [Polynomial.coeff_derivative, hcoeff_shift, map_mul, ← Nat.cast_add_one]
        calc w.val ((Polynomial.hasseDeriv (i.1 - j1.1 + 1) f).eval z) * w.val ((i.1 - j1.1 + 1 : ℕ) : K)
            ≤ w.val ((Polynomial.hasseDeriv (i.1 - j1.1 + 1) f).eval z) * 1 :=
              mul_le_mul_of_nonneg_left (hnat_val (i.1 - j1.1 + 1)) zero_le
          _ = w.val ((Polynomial.hasseDeriv (i.1 - j1.1 + 1) f).eval z) := mul_one _
          _ < 1 := hef (i.1 - j1.1 + 1) (by omega)
      · rw [map_zero]; exact zero_lt_one

/-- **Layer-Cake Combinatorial Inequality for Proposition `25.V`:**
Whenever `1 ≤ m_i ≤ g`, `1 ≤ e_i`, and `g + 1 ≤ ∑ m_i e_i`, we have
`g ≤ ∑ m_i^2 (e_i - 1) + ∑_{i ≠ j} m_i m_j min(e_i, e_j)`. -/
theorem layer_cake_ineq {ι : Type*} [DecidableEq ι] (s : Finset ι) (m e : ι → ℕ) (g : ℕ)
    (hg : 1 ≤ g) (hm : ∀ i ∈ s, 1 ≤ m i ∧ m i ≤ g) (he : ∀ i ∈ s, 1 ≤ e i)
    (hsum : g + 1 ≤ ∑ i ∈ s, m i * e i) :
    g ≤ ∑ i ∈ s, m i ^ 2 * (e i - 1) +
        ∑ i ∈ s, ∑ j ∈ s.erase i, m i * m j * min (e i) (e j) := by
  let E := s.sup e
  let M : ℕ → ℕ := fun t => ∑ i ∈ s.filter (fun i => t < e i), m i
  have hsum_M : ∑ t ∈ Finset.range E, M t = ∑ i ∈ s, m i * e i := by
    dsimp only [M]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : e i ≤ E := Finset.le_sup hi
    have hfilt : (Finset.range E).filter (fun t => t < e i) = Finset.range (e i) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hsq_M : ∑ t ∈ Finset.range E, M t ^ 2 =
      ∑ i ∈ s, m i ^ 2 * e i + ∑ i ∈ s, ∑ j ∈ s.erase i, m i * m j * min (e i) (e j) := by
    have hsq_at : ∀ t, M t ^ 2 =
        ∑ i ∈ s, (if t < e i then m i ^ 2 else 0) +
        ∑ i ∈ s, ∑ j ∈ s.erase i, (if t < min (e i) (e j) then m i * m j else 0) := fun t => by
      dsimp only [M]
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hsplit : ∀ i ∈ s,
          (∑ j ∈ s, (if t < e i then m i else 0) * (if t < e j then m j else 0)) =
            (if t < e i then m i ^ 2 else 0) +
            ∑ j ∈ s.erase i, (if t < min (e i) (e j) then m i * m j else 0) := fun i hi => by
        rw [← Finset.add_sum_erase _ _ hi]
        congr 1
        · split_ifs <;> simp [sq]
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h1 : t < e i <;> by_cases h2 : t < e j <;> simp [h1, h2, lt_min_iff]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp_rw [hsq_at]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : e i ≤ E := Finset.le_sup hi
      have hfilt : (Finset.range E).filter (fun t => t < e i) = Finset.range (e i) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : min (e i) (e j) ≤ E := (min_le_left _ _).trans (Finset.le_sup hi)
      have hfilt : (Finset.range E).filter (fun t => t < min (e i) (e j)) =
          Finset.range (min (e i) (e j)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum; omega
  have hE_pos : 1 ≤ E := by
    obtain ⟨i0, hi0⟩ := hs_ne
    exact (he i0 hi0).trans (Finset.le_sup hi0)
  have hM0 : M 0 = ∑ i ∈ s, m i := by
    dsimp only [M]
    have hfilt : s.filter (fun i => 0 < e i) = s := by
      ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hi; exact he i hi
    rw [hfilt]
  have hRHS_eq : ∑ i ∈ s, m i ^ 2 * (e i - 1) +
      ∑ i ∈ s, ∑ j ∈ s.erase i, m i * m j * min (e i) (e j) + ∑ i ∈ s, m i ^ 2 =
      ∑ t ∈ Finset.range E, M t ^ 2 := by
    rw [hsq_M]
    have h1 : ∑ i ∈ s, m i ^ 2 * (e i - 1) + ∑ i ∈ s, m i ^ 2 = ∑ i ∈ s, m i ^ 2 * e i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h2 := he i hi
      calc m i ^ 2 * (e i - 1) + m i ^ 2 = m i ^ 2 * (e i - 1 + 1) := by ring
        _ = m i ^ 2 * e i := by rw [Nat.sub_add_cancel h2]
    omega
  by_cases hcard1 : s.card = 1
  · obtain ⟨i0, rfl⟩ := Finset.card_eq_one.mp hcard1
    simp only [Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty, add_zero] at hsum ⊢
    have ⟨hm1, hmg⟩ := hm i0 (Finset.mem_singleton_self i0)
    have he1 := he i0 (Finset.mem_singleton_self i0)
    have hquad : g ≤ m i0 * (g + 1 - m i0) := by
      zify [show m i0 ≤ g + 1 by omega]; nlinarith
    have hstep : m i0 * (g + 1 - m i0) ≤ m i0 ^ 2 * (e i0 - 1) := by
      have : g + 1 - m i0 ≤ m i0 * (e i0 - 1) := by
        have hmul_sub : m i0 * (e i0 - 1) + m i0 = m i0 * e i0 := by
          calc m i0 * (e i0 - 1) + m i0 = m i0 * (e i0 - 1 + 1) := by ring
            _ = m i0 * e i0 := by rw [Nat.sub_add_cancel he1]
        omega
      calc m i0 * (g + 1 - m i0) ≤ m i0 * (m i0 * (e i0 - 1)) := Nat.mul_le_mul_left _ this
        _ = m i0 ^ 2 * (e i0 - 1) := by ring
    exact hquad.trans hstep
  · -- At least 2 distinct elements in `s`: `M 0 ^ 2 - ∑ m_i^2 ≥ M 0`, and `M t ^ 2 ≥ M t` for `t ≥ 1`!
    obtain ⟨i0, hi0, hmax_m⟩ := Finset.exists_max_image s m hs_ne
    have h2 : ∃ j0 ∈ s, j0 ≠ i0 := by
      by_contra hall; push Not at hall
      have : s = {i0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi0, hall⟩
      exact hcard1 (by rw [this, Finset.card_singleton])
    obtain ⟨j0, hj0, hji⟩ := h2
    have hM0_gt : m i0 + 1 ≤ M 0 := by
      rw [hM0, ← Finset.add_sum_erase _ _ hi0]
      have hj_er : j0 ∈ s.erase i0 := Finset.mem_erase.mpr ⟨hji, hj0⟩
      have hge1 : 1 ≤ ∑ i ∈ s.erase i0, m i :=
        (hm j0 hj0).1.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_er)
      omega
    have hsum_sq_le : ∑ i ∈ s, m i ^ 2 ≤ m i0 * M 0 := by
      rw [hM0, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [sq]; exact Nat.mul_le_mul_right (m i) (hmax_m i hi)
    have hM0_diff : M 0 + ∑ i ∈ s, m i ^ 2 ≤ M 0 ^ 2 := by
      calc M 0 + ∑ i ∈ s, m i ^ 2 ≤ M 0 + m i0 * M 0 := Nat.add_le_add_left hsum_sq_le _
        _ = (m i0 + 1) * M 0 := by ring
        _ ≤ M 0 * M 0 := Nat.mul_le_mul_right _ hM0_gt
        _ = M 0 ^ 2 := (sq _).symm
    have hrest_ge : ∑ t ∈ (Finset.range E).erase 0, M t ≤ ∑ t ∈ (Finset.range E).erase 0, M t ^ 2 :=
      Finset.sum_le_sum fun t _ => by rw [sq]; exact Nat.le_mul_self (M t)
    have h0_mem : 0 ∈ Finset.range E := Finset.mem_range.mpr hE_pos
    have hsum_tot : ∑ t ∈ Finset.range E, M t + ∑ i ∈ s, m i ^ 2 ≤ ∑ t ∈ Finset.range E, M t ^ 2 := by
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h0_mem]
      omega
    omega

/-! ### Section 4: Intrinsic Factorization and Abstract 1D Frobenius Bounds -/

/-- A place `w` is **full** for `(F_poly, a, g)` if `w.val ((hasseDeriv j F_poly).eval a) < 1`
for all `0 ≤ j ≤ g`. -/
def IsFullAt {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (a : K) (F_poly : Polynomial K) (g : ℕ) : Prop :=
  ∀ j ≤ g, w.val ((Polynomial.hasseDeriv j F_poly).eval a) < 1

/-- A place `w` is **good** for `(F_poly, a, g)` if some irreducible factor `P` of `F_poly` in `K[X]`
of multiplicity `≥ g + 1` satisfies `w.val (P.eval a) < polyMaxVal w P`. -/
def IsGoodAt {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) (a : K) (F_poly : Polynomial K) (g : ℕ) : Prop :=
  ∃ P : Polynomial K, Irreducible P ∧ P ^ (g + 1) ∣ F_poly ∧ w.val (P.eval a) < polyMaxVal w P

/-- Every good place where `w.val a ≤ 1` and `polyMaxVal w F_poly ≤ 1` has
`g + 1 ≤ zeroOrder w (F_poly.eval a)`. -/
theorem good_implies_zeroOrder_ge {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {a : K} (ha1 : w.val a ≤ 1) {F_poly : Polynomial K} (hF : F_poly ≠ 0)
    (hF1 : ∀ i, w.val (F_poly.coeff i) ≤ 1) {g : ℕ}
    (heva : F_poly.eval a ≠ 0) (hgood : IsGoodAt w a F_poly g) :
    g + 1 ≤ zeroOrder w (F_poly.eval a) := by
  obtain ⟨P, hPirr, ⟨Q, hFQ⟩, hPlt⟩ := hgood
  have hPne : P ≠ 0 := hPirr.ne_zero
  have hQne : Q ≠ 0 := fun h0 => hF (by rw [hFQ, h0, mul_zero])
  have hP_eval_ne : P.eval a ≠ 0 := fun h0 => heva (by rw [hFQ, Polynomial.eval_mul, Polynomial.eval_pow, h0, zero_pow (by omega), zero_mul])
  have hP_log_lt : WithZero.log (w.val (P.eval a)) ≤ polyLogMax w P - 1 := by
    have hlt := (log_lt_log_iff ((map_ne_zero w.val).mpr hP_eval_ne) (polyMaxVal_ne_zero w hPne)).mpr hPlt
    unfold polyLogMax; omega
  have hQ_le : w.val (Q.eval a) ≤ polyMaxVal w Q := by
    simpa [max_eq_left ha1] using val_eval_le_polyMaxVal w Q a
  have hP_le : w.val (P.eval a) ≤ WithZero.exp (polyLogMax w P - 1) :=
    (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hP_eval_ne)).mp hP_log_lt
  have hF_pm : polyMaxVal w F_poly ≤ 1 := (polyMaxVal_le_iff w F_poly 1).mpr hF1
  have hF_log_le : polyLogMax w F_poly ≤ 0 :=
    (WithZero.log_le_iff_le_exp (polyMaxVal_ne_zero w hF)).mpr (by simpa using hF_pm)
  have hF_log_eq : polyLogMax w F_poly = (g + 1 : ℤ) * polyLogMax w P + polyLogMax w Q := by
    rw [hFQ, polyLogMax_mul w (pow_ne_zero _ hPne) hQne, polyLogMax_pow w hPne (g + 1)]
    push_cast; rfl
  have hQ_eval_ne : Q.eval a ≠ 0 := fun h0 => heva (by rw [hFQ, Polynomial.eval_mul, h0, mul_zero])
  have hQ_log_le : WithZero.log (w.val (Q.eval a)) ≤ polyLogMax w Q :=
    (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hQ_eval_ne)).mpr
      (hQ_le.trans (le_of_eq (WithZero.exp_log (polyMaxVal_ne_zero w hQne)).symm))
  have hev_log : WithZero.log (w.val (F_poly.eval a)) =
      (g + 1 : ℤ) * WithZero.log (w.val (P.eval a)) + WithZero.log (w.val (Q.eval a)) := by
    rw [hFQ, Polynomial.eval_mul, Polynomial.eval_pow, map_mul, map_pow,
      WithZero.log_mul (pow_ne_zero _ ((map_ne_zero w.val).mpr hP_eval_ne)) ((map_ne_zero w.val).mpr hQ_eval_ne),
      WithZero.log_pow, nsmul_eq_mul]
    push_cast; rfl
  have hle_neg : WithZero.log (w.val (F_poly.eval a)) ≤ -((g + 1 : ℕ) : ℤ) := by
    push_cast; nlinarith
  unfold zeroOrder; omega

/-- **Cycle Multiplicity Bound (`slice1D_cycle_mult`):**
For disjoint sets `W_non` (`w.val (F(a)) < 1`) and `W_good` (good places with `w.val a ≤ 1`),
`∑_{W_non} deg(w) + (g + 1) ∑_{W_good} deg(w) ≤ zeroDegree (W_non ∪ W_good) (F(a))`. -/
theorem slice1D_cycle_mult {F K : Type} [Field F] [Field K] [Algebra F K]
    [DecidableEq (Place F K)]
    {a : K} {F_poly : Polynomial K} (hF : F_poly ≠ 0) (heva : F_poly.eval a ≠ 0) {g : ℕ}
    {W_non W_good : Finset (Place F K)} (hdisj : Disjoint W_non W_good)
    (hnon : ∀ w ∈ W_non, w.val (F_poly.eval a) < 1)
    (hgood : ∀ w ∈ W_good, w.val a ≤ 1 ∧ (∀ i, w.val (F_poly.coeff i) ≤ 1) ∧ IsGoodAt w a F_poly g) :
    ∑ w ∈ W_non, residueDegree w + (g + 1) * ∑ w ∈ W_good, residueDegree w ≤
      zeroDegree (W_non ∪ W_good) (F_poly.eval a) := by
  unfold zeroDegree
  rw [Finset.sum_union hdisj, Finset.mul_sum]
  refine Nat.add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun w hw => ?_
    have hlog : WithZero.log (w.val (F_poly.eval a)) < 0 :=
      (WithZero.log_lt_iff_lt_exp ((map_ne_zero w.val).mpr heva)).mpr (by simpa using hnon w hw)
    have hzo : 1 ≤ zeroOrder w (F_poly.eval a) := by unfold zeroOrder; omega
    calc residueDegree w = residueDegree w * 1 := (mul_one _).symm
      _ ≤ residueDegree w * zeroOrder w (F_poly.eval a) := Nat.mul_le_mul_left _ hzo
  · refine Finset.sum_le_sum fun w hw => ?_
    obtain ⟨ha1, hF1, hg1⟩ := hgood w hw
    have hzo := good_implies_zeroOrder_ge w ha1 hF hF1 heva hg1
    calc (g + 1) * residueDegree w = residueDegree w * (g + 1) := mul_comm _ _
      _ ≤ residueDegree w * zeroOrder w (F_poly.eval a) := Nat.mul_le_mul_left _ hzo

/-- **Properness (`slice1D_proper`):**
If `F_poly.eval (z ^ q) = 0` and `z` is nonconstant (`∃ w, 1 < w.val z`), then `q ≤ γ_inf`
whenever `∑_{w ∈ T} deg(w) * max 0 (polyLogMax w F_poly) ≤ γ_inf` for all finite `T`. -/
theorem slice1D_proper {F K : Type} [Field F] [Field K] [Algebra F K]
    (hsep : ∃ t : K, Separating F K t) {q : ℕ} {z : K} (hz_nonconst : ∃ w : Place F K, 1 < w.val z)
    {F_poly : Polynomial K} (hF : F_poly ≠ 0) (hF0 : F_poly.eval (z ^ q) = 0)
    {γ_inf : ℤ}
    (hγ : ∀ T : Finset (Place F K), ∑ w ∈ T, (residueDegree w : ℤ) * max 0 (polyLogMax w F_poly) ≤ γ_inf) :
    (q : ℤ) ≤ γ_inf := by
  classical
  have hdvd : Polynomial.X - Polynomial.C (z ^ q) ∣ F_poly := Polynomial.dvd_iff_isRoot.mpr hF0
  obtain ⟨Q, hFQ⟩ := hdvd
  have hQne : Q ≠ 0 := fun h0 => hF (by rw [hFQ, h0, mul_zero])
  have hXne : Polynomial.X - Polynomial.C (z ^ q) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  -- Collect a nonzero coefficient `cQ` of `Q` and `z` into `exact_product_formula`.
  have hQsupp : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQne
  obtain ⟨jQ, hjQ⟩ := hQsupp
  let cQ := Q.coeff jQ
  have hcQ : cQ ≠ 0 := Polynomial.mem_support_iff.mp hjQ
  obtain ⟨w0, hw0⟩ := hz_nonconst
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, map_zero] at hw0; exact (not_lt_of_ge zero_le) hw0
  let G : Finset K := {cQ, z}
  obtain ⟨U, hcov, _, hprod⟩ := exact_product_formula hsep G (by
    intro g hg; simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> assumption)
  have hw0U : w0 ∈ U := hcov z (by simp [G]) w0 (ne_of_gt hw0)
  have hQ_lower : ∀ w : Place F K, WithZero.log (w.val cQ) ≤ polyLogMax w Q := fun w =>
    (log_le_log_iff ((map_ne_zero w.val).mpr hcQ) (polyMaxVal_ne_zero w hQne)).mpr
      (val_coeff_le_polyMaxVal w Q jQ)
  have hX_log : ∀ w : Place F K, polyLogMax w (Polynomial.X - Polynomial.C (z ^ q)) =
      (q : ℤ) * (poleOrder w z : ℤ) := fun w => by
    have hpm : polyMaxVal w (Polynomial.X - Polynomial.C (z ^ q)) = max 1 (w.val (z ^ q)) := by
      apply le_antisymm
      · rw [polyMaxVal_le_iff]; intro i
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        rcases i with _ | _ | i
        · simp [Valuation.map_neg]
        · simp
        · simp
      · refine max_le ?_ ?_
        · have h1 := val_coeff_le_polyMaxVal w (Polynomial.X - Polynomial.C (z ^ q)) 1
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C] at h1
          simpa using h1
        · have h0 := val_coeff_le_polyMaxVal w (Polynomial.X - Polynomial.C (z ^ q)) 0
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C] at h0
          simpa [Valuation.map_neg] using h0
    unfold polyLogMax
    rw [hpm, map_pow]
    rcases le_or_gt (w.val z) 1 with hle | hgt
    · have hpow1 : w.val z ^ q ≤ 1 := pow_le_one' hle q
      rw [max_eq_left hpow1, WithZero.log_one]
      have hlog0 : WithZero.log (w.val z) ≤ 0 :=
        (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hz_ne)).mpr (by simpa using hle)
      have hpo0 : poleOrder w z = 0 := by unfold poleOrder; omega
      simp [hpo0]
    · have hpow1 : 1 ≤ w.val z ^ q := one_le_pow₀ (le_of_lt hgt)
      rw [max_eq_right hpow1, WithZero.log_pow, nsmul_eq_mul]
      have hlog_pos : 0 < WithZero.log (w.val z) :=
        (WithZero.lt_log_iff_exp_lt ((map_ne_zero w.val).mpr hz_ne)).mpr (by simpa using hgt)
      have hpo : (poleOrder w z : ℤ) = WithZero.log (w.val z) := Int.toNat_of_nonneg (le_of_lt hlog_pos)
      rw [hpo]
  have hsum_Q : 0 ≤ ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w Q := by
    have h0 := hprod cQ (by simp [G])
    rw [← h0]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hQ_lower w) (Nat.cast_nonneg _)
  have hsum_F : ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w F_poly =
      (q : ℤ) * (poleDegree U z : ℤ) + ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w Q := by
    unfold poleDegree; push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hFQ, polyLogMax_mul w hXne hQne, hX_log w]; ring
  have hpole_ge1 : 1 ≤ poleDegree U z := by
    unfold poleDegree
    have h1 : 1 ≤ residueDegree w0 := one_le_residueDegree hsep w0
    have h2 : 1 ≤ poleOrder w0 z := by
      have hlog : 0 < WithZero.log (w0.val z) :=
        (WithZero.lt_log_iff_exp_lt ((map_ne_zero w0.val).mpr hz_ne)).mpr (by simpa using hw0)
      unfold poleOrder; omega
    have hprod1 : 1 ≤ residueDegree w0 * poleOrder w0 z :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact hprod1.trans (Finset.single_le_sum (f := fun w => residueDegree w * poleOrder w z)
      (fun _ _ => Nat.zero_le _) hw0U)
  have hle_γ : ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w F_poly ≤ γ_inf := by
    calc ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w F_poly
        ≤ ∑ w ∈ U, (residueDegree w : ℤ) * max 0 (polyLogMax w F_poly) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (le_max_right 0 _) (Nat.cast_nonneg _)
      _ ≤ γ_inf := hγ U
  have hpole_Z : (1 : ℤ) ≤ (poleDegree U z : ℤ) := by exact_mod_cast hpole_ge1
  nlinarith

/-- Helper: factor any nonzero `F_poly : Polynomial K` as `C c * ∏ P ∈ facs, P ^ (mult P)` where
`facs` is a finset of distinct monic irreducible polynomials of degree `≥ 1` and `mult P ≥ 1`. -/
lemma factor_poly_monic_irred {K : Type*} [Field K] {F_poly : Polynomial K} (hF : F_poly ≠ 0) :
    ∃ (c : K) (facs : Finset (Polynomial K)) (mult : Polynomial K → ℕ),
      c ≠ 0 ∧
      (∀ P ∈ facs, P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ 1 ≤ mult P) ∧
      F_poly = Polynomial.C c * ∏ P ∈ facs, P ^ (mult P) ∧
      (∑ P ∈ facs, mult P * P.natDegree) = F_poly.natDegree := by
  classical
  let nf := UniqueFactorizationMonoid.normalizedFactors F_poly
  let facs : Finset (Polynomial K) := nf.toFinset
  let mult : Polynomial K → ℕ := fun P => nf.count P
  have hprod_assoc : Associated nf.prod F_poly :=
    UniqueFactorizationMonoid.prod_normalizedFactors hF
  obtain ⟨u, hu⟩ := hprod_assoc
  have hu_deg0 : (u : Polynomial K).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  let c : K := (u : Polynomial K).coeff 0
  have hu_eq : (u : Polynomial K) = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
  have hc_ne : c ≠ 0 := by
    intro h0; exact u.ne_zero (by rw [hu_eq, h0, map_zero])
  have hfac_props : ∀ P ∈ facs, P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ 1 ≤ mult P := by
    intro P hP
    have hPnf : P ∈ nf := Multiset.mem_toFinset.mp hP
    have hPirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPnf
    have hPnorm : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hPnf
    have hPmon : P.Monic := hPnorm ▸ Polynomial.monic_normalize hPirr.ne_zero
    have hPdeg : 1 ≤ P.natDegree := by
      by_contra h0; have hz : P.natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hz
      have hlc : P.coeff 0 = 1 := by rw [← hz]; exact hPmon.coeff_natDegree
      rw [hlc, map_one] at hC
      exact hPirr.not_isUnit (hC ▸ isUnit_one)
    have hm1 : 1 ≤ mult P := Multiset.count_pos.mpr hPnf
    exact ⟨hPmon, hPirr, hPdeg, hm1⟩
  have hprod_eq : nf.prod = ∏ P ∈ facs, P ^ (mult P) := by
    simpa [facs, mult] using Finset.prod_multiset_count nf
  have hF_eq : F_poly = Polynomial.C c * ∏ P ∈ facs, P ^ (mult P) := by
    rw [← hprod_eq, ← hu, hu_eq, mul_comm]
  have hdeg_eq : (∑ P ∈ facs, mult P * P.natDegree) = F_poly.natDegree := by
    rw [hF_eq, Polynomial.natDegree_C_mul hc_ne]
    have hmon_pow : ∀ P ∈ facs, (P ^ mult P).Monic := fun P hP => (hfac_props P hP).1.pow _
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon_pow]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Polynomial.natDegree_pow' (by rw [(hfac_props P hP).1.leadingCoeff, one_pow]; exact one_ne_zero)]
  exact ⟨c, facs, mult, hc_ne, hfac_props, hF_eq, hdeg_eq⟩

/-- **Theorem `26.F` (Abstract 1D Floor-Before-Frobenius):**
For `F_poly ≠ 0` (`deg F_poly ≤ B`, `F_poly.eval (z^q) ≠ 0`, `r = g + 1`),
`∑_{w ∈ W_good} deg(w) ≤ γ_inf / (g + 1) + ⌊B / (g + 1)⌋ * q * d_z`. -/
theorem slice1D_26F {F K : Type} [Field F] [Field K] [Algebra F K]
    (hsep : ∃ t : K, Separating F K t) {q B g : ℕ}
    {z : K} {F_poly : Polynomial K} (hF : F_poly ≠ 0) (hFdeg : F_poly.natDegree ≤ B)
    (heva : F_poly.eval (z ^ q) ≠ 0)
    {γ_inf : ℤ} (_hγ_nn : 0 ≤ γ_inf)
    (hγ : ∀ T : Finset (Place F K), ∑ w ∈ T, (residueDegree w : ℤ) * max 0 (polyLogMax w F_poly) ≤ γ_inf)
    {d_z : ℕ} (hdz : ∀ T : Finset (Place F K), poleDegree T z ≤ d_z)
    {W_good : Finset (Place F K)}
    (hgood : ∀ w ∈ W_good, w.val z ≤ 1 ∧ IsGoodAt w (z ^ q) F_poly g) :
    ((∑ w ∈ W_good, residueDegree w : ℕ) : ℚ) ≤
      (γ_inf : ℚ) / (g + 1 : ℚ) + ((B / (g + 1) * q * d_z : ℕ) : ℚ) := by
  classical
  obtain ⟨c, facs, mult, hc_ne, hfac_props, hF_eq, hdeg_eq⟩ := factor_poly_monic_irred hF
  let hiFacs : Finset (Polynomial K) := facs.filter fun P => g + 1 ≤ mult P
  -- Collect all nonzero elements needed for `exact_product_formula`: `c`, `P.eval (z^q)`, and `1` (since `P` is monic).
  have hPeval_ne : ∀ P ∈ facs, P.eval (z ^ q) ≠ 0 := by
    intro P hP h0
    apply heva
    rw [hF_eq, Polynomial.eval_mul, Polynomial.eval_prod]
    have hterm : (P ^ mult P).eval (z ^ q) = 0 := by
      rw [Polynomial.eval_pow, h0, zero_pow (by have := (hfac_props P hP).2.2.2; omega)]
    rw [Finset.prod_eq_zero hP hterm, mul_zero]
  let G : Finset K := insert c (facs.image fun P => P.eval (z ^ q))
  have hG_ne : ∀ x ∈ G, x ≠ 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hc_ne
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx'
      exact hPeval_ne P hP
  obtain ⟨U0, hcov, _, hprod⟩ := exact_product_formula hsep G hG_ne
  let U := U0 ∪ W_good
  have hprod_U : ∀ x ∈ G, ∑ w ∈ U, (residueDegree w : ℤ) * WithZero.log (w.val x) = 0 := by
    intro x hx
    rw [← hprod x hx]
    symm; refine Finset.sum_subset Finset.subset_union_left fun w _ hnot => ?_
    have hw1 : w.val x = 1 := by
      by_contra hne; exact hnot (hcov x hx w hne)
    simp [hw1]
  -- For EVERY `P ∈ facs`, `polyLogMax w P ≥ 0` because `P` is monic (`P.coeff P.natDegree = 1`)!
  have hP_nonneg : ∀ P ∈ facs, ∀ w : Place F K, 0 ≤ polyLogMax w P := by
    intro P hP w
    have hmon := (hfac_props P hP).1
    have h1 : (1 : ℤᵐ⁰) ≤ polyMaxVal w P := by
      have := val_coeff_le_polyMaxVal w P P.natDegree
      rw [show P.coeff P.natDegree = 1 from hmon.coeff_natDegree, map_one] at this
      exact this
    exact (WithZero.le_log_iff_exp_le (polyMaxVal_ne_zero w (hfac_props P hP).2.1.ne_zero)).mpr (by simpa using h1)
  -- For every `w ∈ W_good`, some `P ∈ hiFacs` witnesses `1 ≤ polyLogMax w P - log (w.val (P.eval (z^q)))`.
  have hw_wit : ∀ w ∈ W_good, ∃ P ∈ hiFacs,
      1 ≤ polyLogMax w P - WithZero.log (w.val (P.eval (z ^ q))) := by
    intro w hw
    obtain ⟨Q, hQirr, hQdvd, hQlt⟩ := (hgood w hw).2
    -- `Q` is associated to some `P ∈ facs` (`P = C Q.leadingCoeff⁻¹ * Q`).
    let P := Q * Polynomial.C Q.leadingCoeff⁻¹
    have hQne : Q ≠ 0 := hQirr.ne_zero
    have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hP_assoc : Associated P Q := by
      dsimp only [P]; rw [mul_comm]; exact associated_C_mul_self (inv_ne_zero hlc_ne) Q
    have hP_mon : P.Monic := Polynomial.monic_mul_leadingCoeff_inv hQne
    have hP_irr : Irreducible P := hP_assoc.irreducible_iff.mpr hQirr
    have hP_dvd : P ^ (g + 1) ∣ F_poly := (associated_pow hP_assoc (g + 1)).dvd_iff_dvd_left.mpr hQdvd
    -- Show `P ∈ facs` and `g + 1 ≤ mult P` using UFD primality!
    have hP_mem : P ∈ facs := by
      have hP_dvd_prod : P ∣ ∏ R ∈ facs, R ^ mult R := by
        have h1 : P ∣ F_poly := (dvd_pow_self P (by omega : g + 1 ≠ 0)).trans hP_dvd
        rw [hF_eq] at h1
        exact (hP_irr.prime.dvd_or_dvd h1).resolve_left fun hC =>
          hP_irr.not_isUnit (isUnit_of_dvd_unit hC (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne)))
      obtain ⟨R, hR, hPR⟩ := hP_irr.prime.exists_mem_finset_dvd hP_dvd_prod
      have hPR1 : P ∣ R := hP_irr.prime.dvd_of_dvd_pow hPR
      have hR_irr := (hfac_props R hR).2.1
      have hR_mon := (hfac_props R hR).1
      have hPR_assoc : Associated P R := associated_of_irreducible_dvd hP_irr hR_irr hPR1
      have hPR_eq : P = R := Polynomial.eq_of_monic_of_associated hP_mon hR_mon hPR_assoc
      exact hPR_eq ▸ hR
    have hP_mult : g + 1 ≤ mult P := by
      -- Since `P` is coprime to all other `R ∈ facs.erase P`, `P^(g+1) ∣ P^(mult P)`!
      have hcop : IsCoprime (P ^ (g + 1)) (Polynomial.C c * ∏ R ∈ facs.erase P, R ^ mult R) := by
        refine IsCoprime.pow_left (IsCoprime.mul_right ?_ (IsCoprime.prod_right fun R hR => IsCoprime.pow_right ?_))
        · exact ⟨0, Polynomial.C c⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]⟩
        · have hR_mem : R ∈ facs := (Finset.mem_erase.mp hR).2
          have hne : R ≠ P := (Finset.mem_erase.mp hR).1
          exact (hP_irr.coprime_iff_not_dvd).mpr fun hdvd => hne <|
            Polynomial.eq_of_monic_of_associated (hfac_props R hR_mem).1 hP_mon
              (associated_of_irreducible_dvd hP_irr (hfac_props R hR_mem).2.1 hdvd).symm
      have hrew : F_poly = (Polynomial.C c * ∏ R ∈ facs.erase P, R ^ mult R) * P ^ mult P := by
        rw [hF_eq, ← Finset.mul_prod_erase facs _ hP_mem]; ring
      rw [hrew] at hP_dvd
      have hpow_dvd : P ^ (g + 1) ∣ P ^ mult P := hcop.dvd_of_dvd_mul_left hP_dvd
      by_contra hlt
      have hlt' : mult P < g + 1 := by omega
      obtain ⟨t, ht⟩ := hpow_dvd
      have hdeg := congrArg Polynomial.natDegree ht
      have hPne := hP_irr.ne_zero
      have htne : t ≠ 0 := fun h0 => pow_ne_zero (mult P) hPne (by rw [ht, h0, mul_zero])
      rw [Polynomial.natDegree_mul (pow_ne_zero _ hPne) htne,
        Polynomial.natDegree_pow' (by rw [hP_mon.leadingCoeff, one_pow]; exact one_ne_zero),
        Polynomial.natDegree_pow' (by rw [hP_mon.leadingCoeff, one_pow]; exact one_ne_zero)] at hdeg
      have hPdeg := (hfac_props P hP_mem).2.2.1
      nlinarith
    have hPlt : w.val (P.eval (z ^ q)) < polyMaxVal w P := by
      dsimp only [P]
      rw [mul_comm Q, Polynomial.eval_mul, Polynomial.eval_C, map_mul, polyMaxVal_C_mul]
      exact mul_lt_mul_of_pos_left hQlt (zero_lt_iff.mpr ((map_ne_zero w.val).mpr (inv_ne_zero hlc_ne)))
    have hlog_lt := (log_lt_log_iff ((map_ne_zero w.val).mpr (hPeval_ne P hP_mem))
      (polyMaxVal_ne_zero w hP_irr.ne_zero)).mpr hPlt
    exact ⟨P, Finset.mem_filter.mpr ⟨hP_mem, hP_mult⟩, by unfold polyLogMax; omega⟩
  -- For EVERY `P ∈ hiFacs` and EVERY `w ∈ U`, `0 ≤ polyLogMax w P - log(w.val(P(z^q))) + P.natDegree * q * poleOrder w z`!
  have hterm_nn : ∀ P ∈ hiFacs, ∀ w : Place F K,
      0 ≤ polyLogMax w P - WithZero.log (w.val (P.eval (z ^ q))) +
          (P.natDegree : ℤ) * (q : ℤ) * (poleOrder w z : ℤ) := by
    intro P hP w
    have hPmem : P ∈ facs := (Finset.mem_filter.mp hP).1
    have hle := log_val_eval_le w (hfac_props P hPmem).2.1.ne_zero (hPeval_ne P hPmem)
    have hpo_pow : poleOrder w (z ^ q) = q * poleOrder w z := by
      unfold poleOrder
      by_cases hz : z = 0
      · rcases eq_or_ne q 0 with rfl | hq0
        · simp [hz]
        · simp [hz, zero_pow hq0]
      · rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
        rcases le_or_gt 0 (WithZero.log (w.val z)) with h | h
        · have h1 : (0 : ℤ) ≤ (q : ℤ) * WithZero.log (w.val z) := mul_nonneg (Nat.cast_nonneg _) h
          have h2 : (((q * (WithZero.log (w.val z)).toNat : ℕ) : ℤ)) =
              (((q : ℤ) * WithZero.log (w.val z)).toNat : ℤ) := by
            rw [Nat.cast_mul, Int.toNat_of_nonneg h, Int.toNat_of_nonneg h1]
          exact_mod_cast h2.symm
        · have h1 : (q : ℤ) * WithZero.log (w.val z) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_lt h)
          rw [Int.toNat_of_nonpos (le_of_lt h), Int.toNat_of_nonpos h1, mul_zero]
    rw [hpo_pow] at hle; push_cast at hle; linarith
  -- Sum over `w ∈ W_good` and `P ∈ hiFacs`!
  have hsum_good : ((∑ w ∈ W_good, residueDegree w : ℕ) : ℤ) ≤
      ∑ P ∈ hiFacs, ((∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P) +
        (P.natDegree : ℤ) * (q : ℤ) * (poleDegree U z : ℤ)) := by
    have hstep1 : ((∑ w ∈ W_good, residueDegree w : ℕ) : ℤ) ≤
        ∑ w ∈ W_good, ∑ P ∈ hiFacs, (residueDegree w : ℤ) *
          (polyLogMax w P - WithZero.log (w.val (P.eval (z ^ q))) +
            (P.natDegree : ℤ) * (q : ℤ) * (poleOrder w z : ℤ)) := by
      push_cast
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨P0, hP0, hge1⟩ := hw_wit w hw
      have hterm_ge : (residueDegree w : ℤ) ≤ (residueDegree w : ℤ) *
          (polyLogMax w P0 - WithZero.log (w.val (P0.eval (z ^ q))) +
            (P0.natDegree : ℤ) * (q : ℤ) * (poleOrder w z : ℤ)) := by
        have hpo_nn : (0 : ℤ) ≤ (P0.natDegree : ℤ) * (q : ℤ) * (poleOrder w z : ℤ) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℤ) (residueDegree w)]
      exact hterm_ge.trans (Finset.single_le_sum
        (fun P hP => mul_nonneg (Nat.cast_nonneg _) (hterm_nn P hP w)) hP0)
    calc ((∑ w ∈ W_good, residueDegree w : ℕ) : ℤ)
        ≤ ∑ w ∈ U, ∑ P ∈ hiFacs, (residueDegree w : ℤ) *
            (polyLogMax w P - WithZero.log (w.val (P.eval (z ^ q))) +
              (P.natDegree : ℤ) * (q : ℤ) * (poleOrder w z : ℤ)) :=
          hstep1.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
            (fun w _ _ => Finset.sum_nonneg fun P hP => mul_nonneg (Nat.cast_nonneg _) (hterm_nn P hP w)))
      _ = ∑ P ∈ hiFacs, ∑ w ∈ U, (residueDegree w : ℤ) *
            (polyLogMax w P - WithZero.log (w.val (P.eval (z ^ q))) +
              (P.natDegree : ℤ) * (q : ℤ) * (poleOrder w z : ℤ)) := Finset.sum_comm
      _ = ∑ P ∈ hiFacs, ((∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P) +
            (P.natDegree : ℤ) * (q : ℤ) * (poleDegree U z : ℤ)) := by
          refine Finset.sum_congr rfl fun P hP => ?_
          have hPmem : P ∈ facs := (Finset.mem_filter.mp hP).1
          have h0 := hprod_U (P.eval (z ^ q)) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hPmem))
          unfold poleDegree; push_cast
          have hexp : ∑ w ∈ U, (residueDegree w : ℤ) *
              (polyLogMax w P - WithZero.log (w.val (P.eval (z ^ q))) +
                (P.natDegree : ℤ) * (q : ℤ) * (poleOrder w z : ℤ)) =
              (∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P) -
              (∑ w ∈ U, (residueDegree w : ℤ) * WithZero.log (w.val (P.eval (z ^ q)))) +
              (P.natDegree : ℤ) * (q : ℤ) * ∑ w ∈ U, (residueDegree w : ℤ) * (poleOrder w z : ℤ) := by
            simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun w _ => by ring
          rw [hexp, h0, sub_zero]
  -- Bound the two sums: `(g + 1) * ∑_{hiFacs} ∑_U deg*polyLogMax ≤ γ_inf` and `∑_{hiFacs} deg P ≤ B / (g + 1)`!
  have hsum_deg : ∑ P ∈ hiFacs, P.natDegree ≤ B / (g + 1) := by
    have hmul_le : (g + 1) * ∑ P ∈ hiFacs, P.natDegree ≤ B := by
      rw [Finset.mul_sum]
      calc ∑ P ∈ hiFacs, (g + 1) * P.natDegree
          ≤ ∑ P ∈ hiFacs, mult P * P.natDegree :=
            Finset.sum_le_sum fun P hP => Nat.mul_le_mul_right _ (Finset.mem_filter.mp hP).2
        _ ≤ ∑ P ∈ facs, mult P * P.natDegree :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
        _ = F_poly.natDegree := hdeg_eq
        _ ≤ B := hFdeg
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos g)).mpr (by rw [mul_comm]; exact hmul_le)
  have hsum_log : ((g + 1 : ℕ) : ℤ) * ∑ P ∈ hiFacs, ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P ≤ γ_inf := by
    rw [Finset.mul_sum]
    calc ∑ P ∈ hiFacs, ((g + 1 : ℕ) : ℤ) * ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P
        ≤ ∑ P ∈ hiFacs, (mult P : ℤ) * ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P := by
          refine Finset.sum_le_sum fun P hP => ?_
          have hnn : 0 ≤ ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P :=
            Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hP_nonneg P (Finset.mem_filter.mp hP).1 w)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_filter.mp hP).2) hnn
      _ ≤ ∑ P ∈ facs, (mult P : ℤ) * ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hP_nonneg P hP w))
      _ = ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w F_poly := by
          have hc0 := hprod_U c (Finset.mem_insert_self c _)
          have heq_w : ∀ w ∈ U, polyLogMax w F_poly =
              WithZero.log (w.val c) + ∑ P ∈ facs, (mult P : ℤ) * polyLogMax w P := fun w _ => by
            rw [hF_eq, polyLogMax_C_mul w hc_ne
              (Finset.prod_ne_zero_iff.mpr fun P hP => pow_ne_zero _ (hfac_props P hP).2.1.ne_zero),
              polyLogMax_prod w facs _ (fun P hP => pow_ne_zero _ (hfac_props P hP).2.1.ne_zero)]
            congr 1; refine Finset.sum_congr rfl fun P hP => polyLogMax_pow w (hfac_props P hP).2.1.ne_zero (mult P)
          calc ∑ P ∈ facs, (mult P : ℤ) * ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P
              = ∑ w ∈ U, (residueDegree w : ℤ) * ∑ P ∈ facs, (mult P : ℤ) * polyLogMax w P := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun P _ => by ring
            _ = (∑ w ∈ U, (residueDegree w : ℤ) * WithZero.log (w.val c)) +
                ∑ w ∈ U, (residueDegree w : ℤ) * ∑ P ∈ facs, (mult P : ℤ) * polyLogMax w P := by rw [hc0, zero_add]
            _ = ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w F_poly := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun w hw => by rw [heq_w w hw, mul_add]
      _ ≤ ∑ w ∈ U, (residueDegree w : ℤ) * max 0 (polyLogMax w F_poly) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (le_max_right 0 _) (Nat.cast_nonneg _)
      _ ≤ γ_inf := hγ U
  -- Combine in `ℚ`!
  rw [Finset.sum_add_distrib] at hsum_good
  have hQ_good : ((∑ w ∈ W_good, residueDegree w : ℕ) : ℚ) ≤
      ((∑ P ∈ hiFacs, ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P : ℤ) : ℚ) +
      ((∑ P ∈ hiFacs, (P.natDegree : ℤ) * (q : ℤ) * (poleDegree U z : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast hsum_good
  have hQ_part1 : ((∑ P ∈ hiFacs, ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P : ℤ) : ℚ) ≤
      (γ_inf : ℚ) / (g + 1 : ℚ) := by
    have hpos : (0 : ℚ) < (g + 1 : ℚ) := by positivity
    rw [le_div_iff₀ hpos, mul_comm]
    have hZ : (((g + 1 : ℕ) : ℤ) * ∑ P ∈ hiFacs, ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P : ℤ) ≤ γ_inf := hsum_log
    have hQ : (((g + 1 : ℕ) : ℤ) : ℚ) * ((∑ P ∈ hiFacs, ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P : ℤ) : ℚ) ≤ (γ_inf : ℚ) := by
      exact_mod_cast hZ
    simpa using hQ
  have hQ_part2 : ((∑ P ∈ hiFacs, (P.natDegree : ℤ) * (q : ℤ) * (poleDegree U z : ℤ) : ℤ) : ℚ) ≤
      ((B / (g + 1) * q * d_z : ℕ) : ℚ) := by
    have hN : ∑ P ∈ hiFacs, P.natDegree * q * poleDegree U z ≤ B / (g + 1) * q * d_z := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right q hsum_deg) (hdz U)
    have hZ : ∑ P ∈ hiFacs, (P.natDegree : ℤ) * (q : ℤ) * (poleDegree U z : ℤ) =
        ((∑ P ∈ hiFacs, P.natDegree * q * poleDegree U z : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hZ, Int.cast_natCast]
    exact_mod_cast hN
  linarith

/-- **Proposition `25.V` (Abstract 1D Exceptional-Full Bound):**
For `F_poly ≠ 0` of degree `≤ B < char F` (`CharP F q`, `q.Prime`, `1 ≤ g`), every finite set
`W_exc` of places that are full (`IsFullAt w (z^q) F_poly g`) and NOT good (`¬ IsGoodAt w (z^q) F_poly g`)
with `w.val z ≤ 1` and `∀ i, w.val (F_poly.coeff i) ≤ 1` satisfies
`∑_{w ∈ W_exc} deg(w) ≤ max(1, (2 B - 2) / g) * γ_inf`. -/
theorem slice1D_25V {F K : Type} [Field F] [Field K] [Algebra F K]
    (hsep : ∃ t : K, Separating F K t) {q B g : ℕ} (_hq : Nat.Prime q) [CharP F q]
    (hBq : B < q) (hg : 1 ≤ g)
    {z : K} {F_poly : Polynomial K} (hF : F_poly ≠ 0) (hFdeg : F_poly.natDegree ≤ B)
    {γ_inf : ℤ} (_hγ_nn : 0 ≤ γ_inf)
    (hγ : ∀ T : Finset (Place F K), ∑ w ∈ T, (residueDegree w : ℤ) * max 0 (polyLogMax w F_poly) ≤ γ_inf)
    {W_exc : Finset (Place F K)}
    (hexc : ∀ w ∈ W_exc, w.val z ≤ 1 ∧ (∀ i, w.val (F_poly.coeff i) ≤ 1) ∧
      IsFullAt w (z ^ q) F_poly g ∧ ¬ IsGoodAt w (z ^ q) F_poly g) :
    ((∑ w ∈ W_exc, residueDegree w : ℕ) : ℚ) ≤
      max (1 : ℚ) (((2 * B : ℚ) - 2) / (g : ℚ)) * (γ_inf : ℚ) := by
  classical
  have : CharP K q := charP_of_injective_algebraMap (algebraMap F K).injective q
  obtain ⟨c, facs, mult, hc_ne, hfac_props, hF_eq, hdeg_eq⟩ := factor_poly_monic_irred hF
  -- Every `P ∈ facs` is separable because `P` is irreducible and `P.natDegree ≤ B < q = char K`.
  have hP_discr_ne : ∀ P ∈ facs, Polynomial.discr P ≠ 0 := by
    intro P hP
    have ⟨hPmon, hPirr, hPdeg1, hm1⟩ := hfac_props P hP
    have hPdeg_lt : P.natDegree < q := by
      have hle : P.natDegree ≤ F_poly.natDegree := by
        calc P.natDegree = 1 * P.natDegree := (one_mul _).symm
          _ ≤ mult P * P.natDegree := Nat.mul_le_mul_right _ hm1
          _ ≤ ∑ R ∈ facs, mult R * R.natDegree :=
              Finset.single_le_sum (f := fun R => mult R * R.natDegree) (fun _ _ => Nat.zero_le _) hP
          _ = F_poly.natDegree := hdeg_eq
      omega
    have hPder_ne : P.derivative ≠ 0 := by
      intro h0
      have hc_der : P.derivative.coeff (P.natDegree - 1) = 0 := by rw [h0]; simp
      rw [Polynomial.coeff_derivative, show P.natDegree - 1 + 1 = P.natDegree by omega,
        hPmon.coeff_natDegree, one_mul, ← Nat.cast_add_one,
        show P.natDegree - 1 + 1 = P.natDegree by omega] at hc_der
      have hdvd : q ∣ P.natDegree := (CharP.cast_eq_zero_iff K q P.natDegree).mp hc_der
      exact Nat.not_dvd_of_pos_of_lt hPdeg1 hPdeg_lt hdvd
    have hcop : IsCoprime P P.derivative := (hPirr.coprime_iff_not_dvd).mpr fun hdvd => by
      have hle := Polynomial.natDegree_le_of_dvd hdvd hPder_ne
      have hlt := Polynomial.natDegree_derivative_lt (by omega : P.natDegree ≠ 0)
      omega
    have hres_ne : Polynomial.resultant P P.derivative P.natDegree (P.natDegree - 1) ≠ 0 := by
      have hle := Polynomial.natDegree_derivative_le P
      have hd : P.natDegree - 1 = P.derivative.natDegree + (P.natDegree - 1 - P.derivative.natDegree) := by omega
      rw [hd, Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl]
      exact mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hPirr.ne_zero))
        (Polynomial.resultant_ne_zero P P.derivative hcop)
    have hrel := Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp hPdeg1)
    intro hd0; rw [hd0, mul_zero] at hrel; exact hres_ne hrel
  have hPQ_res_ne : ∀ P ∈ facs, ∀ Q ∈ facs.erase P,
      Polynomial.resultant P Q P.natDegree Q.natDegree ≠ 0 := by
    intro P hP Q hQ
    have hQmem : Q ∈ facs := (Finset.mem_erase.mp hQ).2
    have hQP : Q ≠ P := (Finset.mem_erase.mp hQ).1
    have hcop : IsCoprime P Q := ((hfac_props P hP).2.1.coprime_iff_not_dvd).mpr fun hdvd => hQP <|
      Polynomial.eq_of_monic_of_associated (hfac_props Q hQmem).1 (hfac_props P hP).1
        (associated_of_irreducible_dvd (hfac_props P hP).2.1 (hfac_props Q hQmem).2.1 hdvd).symm
    exact Polynomial.resultant_ne_zero P Q hcop
  -- Define `Δ := (∏ P, discr P ^ (m_P^2)) * (∏ P, ∏ Q ≠ P, Res(P, Q) ^ (m_P * m_Q)) ≠ 0`.
  let Δ : K :=
    (∏ P ∈ facs, Polynomial.discr P ^ (mult P ^ 2)) *
    (∏ P ∈ facs, ∏ Q ∈ facs.erase P, Polynomial.resultant P Q P.natDegree Q.natDegree ^ (mult P * mult Q))
  have hΔ_ne : Δ ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun P hP => pow_ne_zero _ (hP_discr_ne P hP))
    (Finset.prod_ne_zero_iff.mpr fun P hP => Finset.prod_ne_zero_iff.mpr fun Q hQ =>
      pow_ne_zero _ (hPQ_res_ne P hP Q hQ))
  -- Apply `exact_product_formula` to `{c, Δ}`.
  obtain ⟨U0, hcov, _, hprod⟩ := exact_product_formula hsep {c, Δ} (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption)
  let U := U0 ∪ W_exc
  have hprod_U : ∀ x ∈ ({c, Δ} : Finset K), ∑ w ∈ U, (residueDegree w : ℤ) * WithZero.log (w.val x) = 0 := by
    intro x hx; rw [← hprod x hx]
    symm; refine Finset.sum_subset Finset.subset_union_left fun w _ hnot => ?_
    have hw1 : w.val x = 1 := by by_contra hne; exact hnot (hcov x hx w hne)
    simp [hw1]
  have hP_nonneg : ∀ P ∈ facs, ∀ w : Place F K, 0 ≤ polyLogMax w P := by
    intro P hP w
    have h1 : (1 : ℤᵐ⁰) ≤ polyMaxVal w P := by
      have := val_coeff_le_polyMaxVal w P P.natDegree
      rw [show P.coeff P.natDegree = 1 from (hfac_props P hP).1.coeff_natDegree, map_one] at this
      exact this
    exact (WithZero.le_log_iff_exp_le (polyMaxVal_ne_zero w (hfac_props P hP).2.1.ne_zero)).mpr (by simpa using h1)
  -- Define `W_fix := {w ∈ W_exc | polyLogMax w F_poly < 0}` (divisorial coefficient zeros)
  -- and `W_col := W_exc \ W_fix` (primitive `F_poly` with root collision!).
  let W_fix : Finset (Place F K) := W_exc.filter fun w => polyLogMax w F_poly < 0
  let W_col : Finset (Place F K) := W_exc.filter fun w => ¬ (polyLogMax w F_poly < 0)
  have hW_disj : Disjoint W_fix W_col := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hW_union : W_fix ∪ W_col = W_exc := Finset.filter_union_filter_not_eq _ _
  -- Step A: For EVERY `w : Place F K`, scaling each `P ∈ facs` to primitive `P_prim` gives:
  -- `log (w.val Δ) + ∑ P ∈ facs, (2 * m_P * (F.natDegree - m_P)) * polyLogMax w P ≤ 0`!
  -- Moreover, for `w ∈ W_col`, it is `≤ -(g : ℤ)`!
  let wtP : Polynomial K → ℤ := fun P =>
    ((mult P ^ 2 * (2 * P.natDegree - 2) + ∑ Q ∈ facs.erase P, 2 * mult P * mult Q * Q.natDegree : ℕ) : ℤ)
  have hwtP_le : ∀ P ∈ facs, wtP P ≤ ((2 * B - 2 : ℕ) : ℤ) * (mult P : ℤ) := by
    intro P hP
    have hm1 := (hfac_props P hP).2.2.2
    have hd1 := (hfac_props P hP).2.2.1
    have hnat : mult P ^ 2 * (2 * P.natDegree - 2) +
        ∑ Q ∈ facs.erase P, 2 * mult P * mult Q * Q.natDegree ≤ (2 * B - 2) * mult P := by
      have h1 : ∑ Q ∈ facs.erase P, 2 * mult P * mult Q * Q.natDegree =
          2 * mult P * (∑ Q ∈ facs.erase P, mult Q * Q.natDegree) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ => by ring
      have h2 : ∑ Q ∈ facs.erase P, mult Q * Q.natDegree + mult P * P.natDegree = F_poly.natDegree := by
        rw [add_comm, Finset.add_sum_erase facs (fun Q => mult Q * Q.natDegree) hP, hdeg_eq]
      have hB1 : 1 ≤ B := by
        have : P.natDegree ≤ F_poly.natDegree := by
          calc P.natDegree = 1 * P.natDegree := (one_mul _).symm
            _ ≤ mult P * P.natDegree := Nat.mul_le_mul_right _ hm1
            _ ≤ F_poly.natDegree := by omega
        omega
      have hcalc : mult P ^ 2 * (2 * P.natDegree - 2) + 2 * mult P * (F_poly.natDegree - mult P * P.natDegree) ≤
          (2 * B - 2) * mult P := by
        -- `2 * m_P^2 * (b_P - 1) + 2 * m_P * (deg F - m_P * b_P) = 2 * m_P * (deg F - m_P) ≤ 2 * m_P * (B - 1)`!
        have hstep1 : mult P ^ 2 * (2 * P.natDegree - 2) = 2 * mult P * (mult P * P.natDegree) - 2 * mult P ^ 2 := by
          have : 2 * P.natDegree - 2 + 2 = 2 * P.natDegree := by omega
          zify [show 2 ≤ 2 * P.natDegree by omega, show 2 * mult P ^ 2 ≤ 2 * mult P * (mult P * P.natDegree) by nlinarith]
          ring
        zify [show 2 ≤ 2 * B by omega, show 2 ≤ 2 * P.natDegree by omega,
          show mult P * P.natDegree ≤ F_poly.natDegree by omega]
        nlinarith
      rw [h1, show ∑ Q ∈ facs.erase P, mult Q * Q.natDegree = F_poly.natDegree - mult P * P.natDegree by omega]
      exact hcalc
    dsimp only [wtP]; exact_mod_cast hnat
  -- Compute `log(w.val Δ) - ∑ P, wtP P * polyLogMax w P` via primitive scaling at any place `w`:
  have hΔ_at_w : ∀ w : Place F K,
      WithZero.log (w.val Δ) - ∑ P ∈ facs, wtP P * polyLogMax w P ≤
        if w ∈ W_col then -(g : ℤ) else 0 := by
    intro w
    choose u hu_ne hu_val hu_log hu_pm hu_c1 using fun P : facs =>
      exists_primitive_scale w (hfac_props P.1 P.2).2.1.ne_zero
    let P_prim : ∀ P ∈ facs, Polynomial K := fun P hP => Polynomial.C (u ⟨P, hP⟩) * P
    have hP_prim_ne : ∀ P (hP : P ∈ facs), P_prim P hP ≠ 0 := fun P hP =>
      mul_ne_zero (Polynomial.C_ne_zero.mpr (hu_ne ⟨P, hP⟩)) (hfac_props P hP).2.1.ne_zero
    have hP_prim_deg : ∀ P (hP : P ∈ facs), (P_prim P hP).natDegree = P.natDegree := fun P hP =>
      Polynomial.natDegree_C_mul (hu_ne ⟨P, hP⟩)
    have hdiscr_scale : ∀ P (hP : P ∈ facs),
        Polynomial.discr (P_prim P hP) = u ⟨P, hP⟩ ^ (2 * P.natDegree - 2) * Polynomial.discr P := fun P hP =>
      discr_C_mul (hfac_props P hP).2.2.1 (hu_ne ⟨P, hP⟩)
    have hres_scale : ∀ P (hP : P ∈ facs), ∀ Q (hQ : Q ∈ facs),
        Polynomial.resultant (P_prim P hP) (P_prim Q hQ) P.natDegree Q.natDegree =
          u ⟨P, hP⟩ ^ Q.natDegree * u ⟨Q, hQ⟩ ^ P.natDegree *
            Polynomial.resultant P Q P.natDegree Q.natDegree := fun P hP Q hQ => by
      dsimp only [P_prim]
      rw [Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right]; ring
    have hdiscr_log : ∀ P (hP : P ∈ facs),
        WithZero.log (w.val (Polynomial.discr (P_prim P hP))) =
          WithZero.log (w.val (Polynomial.discr P)) - ((2 * P.natDegree - 2 : ℕ) : ℤ) * polyLogMax w P := fun P hP => by
      rw [hdiscr_scale P hP, map_mul, map_pow,
        WithZero.log_mul (pow_ne_zero _ ((map_ne_zero w.val).mpr (hu_ne ⟨P, hP⟩)))
          ((map_ne_zero w.val).mpr (hP_discr_ne P hP)),
        WithZero.log_pow, nsmul_eq_mul, hu_log ⟨P, hP⟩]
      ring
    have hres_log : ∀ P (hP : P ∈ facs), ∀ Q (hQ : Q ∈ facs.erase P),
        WithZero.log (w.val (Polynomial.resultant (P_prim P hP) (P_prim Q (Finset.mem_erase.mp hQ).2) P.natDegree Q.natDegree)) =
          WithZero.log (w.val (Polynomial.resultant P Q P.natDegree Q.natDegree)) -
            (Q.natDegree : ℤ) * polyLogMax w P - (P.natDegree : ℤ) * polyLogMax w Q := fun P hP Q hQ => by
      have hQmem := (Finset.mem_erase.mp hQ).2
      rw [hres_scale P hP Q hQmem, map_mul, map_mul, map_pow, map_pow,
        WithZero.log_mul (mul_ne_zero (pow_ne_zero _ ((map_ne_zero w.val).mpr (hu_ne ⟨P, hP⟩)))
            (pow_ne_zero _ ((map_ne_zero w.val).mpr (hu_ne ⟨Q, hQmem⟩))))
          ((map_ne_zero w.val).mpr (hPQ_res_ne P hP Q hQ)),
        WithZero.log_mul (pow_ne_zero _ ((map_ne_zero w.val).mpr (hu_ne ⟨P, hP⟩)))
          (pow_ne_zero _ ((map_ne_zero w.val).mpr (hu_ne ⟨Q, hQmem⟩))),
        WithZero.log_pow, WithZero.log_pow, nsmul_eq_mul, nsmul_eq_mul, hu_log ⟨P, hP⟩, hu_log ⟨Q, hQmem⟩]
      ring
    -- Helper: log of a finite product of nonzero values equals sum of logs.
    have hlog_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → K), (∀ i ∈ s, f i ≠ 0) →
        WithZero.log (w.val (∏ i ∈ s, f i)) = ∑ i ∈ s, WithZero.log (w.val (f i)) := by
      intro ι s f hf
      induction s using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, map_mul,
          WithZero.log_mul ((map_ne_zero w.val).mpr (hf a (Finset.mem_insert_self a t)))
            ((map_ne_zero w.val).mpr (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi))),
          ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    -- Expand `log (w.val Δ)` into `∑_P m_P^2 log(discr P) + ∑_P ∑_{Q ≠ P} m_P m_Q log(Res(P, Q))`.
    have hlog_Δ : WithZero.log (w.val Δ) =
        (∑ P ∈ facs, (mult P ^ 2 : ℤ) * WithZero.log (w.val (Polynomial.discr P))) +
        (∑ P ∈ facs, ∑ Q ∈ facs.erase P,
          ((mult P * mult Q : ℕ) : ℤ) * WithZero.log (w.val (Polynomial.resultant P Q P.natDegree Q.natDegree))) := by
      dsimp only [Δ]
      rw [map_mul, WithZero.log_mul
        ((map_ne_zero w.val).mpr (Finset.prod_ne_zero_iff.mpr fun P hP => pow_ne_zero _ (hP_discr_ne P hP)))
        ((map_ne_zero w.val).mpr (Finset.prod_ne_zero_iff.mpr fun P hP => Finset.prod_ne_zero_iff.mpr fun Q hQ =>
          pow_ne_zero _ (hPQ_res_ne P hP Q hQ)))]
      congr 1
      · rw [hlog_prod facs _ (fun P hP => pow_ne_zero _ (hP_discr_ne P hP))]
        refine Finset.sum_congr rfl fun P hP => ?_
        rw [map_pow, WithZero.log_pow, nsmul_eq_mul]; push_cast; rfl
      · rw [hlog_prod facs _ (fun P hP => Finset.prod_ne_zero_iff.mpr fun Q hQ =>
            pow_ne_zero _ (hPQ_res_ne P hP Q hQ))]
        refine Finset.sum_congr rfl fun P hP => ?_
        rw [hlog_prod (facs.erase P) _ (fun Q hQ => pow_ne_zero _ (hPQ_res_ne P hP Q hQ))]
        refine Finset.sum_congr rfl fun Q hQ => ?_
        rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
    -- Rewrite `log(w.val Δ) - ∑ P, wtP P * polyLogMax w P` as the exact primitive sum!
    have hprim_sum : WithZero.log (w.val Δ) - ∑ P ∈ facs, wtP P * polyLogMax w P =
        (∑ P ∈ facs.attach, (mult P.1 ^ 2 : ℤ) * WithZero.log (w.val (Polynomial.discr (P_prim P.1 P.2)))) +
        (∑ P ∈ facs.attach, ∑ Q ∈ (facs.erase P.1).attach,
          ((mult P.1 * mult Q.1 : ℕ) : ℤ) *
            WithZero.log (w.val (Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 (Finset.mem_erase.mp Q.2).2)
              P.1.natDegree Q.1.natDegree))) := by
      have h1 : ∑ P ∈ facs.attach, (mult P.1 ^ 2 : ℤ) * WithZero.log (w.val (Polynomial.discr (P_prim P.1 P.2))) =
          (∑ P ∈ facs, (mult P ^ 2 : ℤ) * WithZero.log (w.val (Polynomial.discr P))) -
          (∑ P ∈ facs, ((mult P ^ 2 * (2 * P.natDegree - 2) : ℕ) : ℤ) * polyLogMax w P) := by
        have hstep : ∀ P : facs,
            (mult P.1 ^ 2 : ℤ) * WithZero.log (w.val (Polynomial.discr (P_prim P.1 P.2))) =
              (mult P.1 ^ 2 : ℤ) * WithZero.log (w.val (Polynomial.discr P.1)) -
              ((mult P.1 ^ 2 * (2 * P.1.natDegree - 2) : ℕ) : ℤ) * polyLogMax w P.1 := fun P => by
          rw [hdiscr_log P.1 P.2]; push_cast; ring
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, Finset.sum_attach facs (fun P => (mult P ^ 2 : ℤ) * WithZero.log (w.val (Polynomial.discr P))),
          Finset.sum_attach facs (fun P => ((mult P ^ 2 * (2 * P.natDegree - 2) : ℕ) : ℤ) * polyLogMax w P)]
      have h2 : ∑ P ∈ facs.attach, ∑ Q ∈ (facs.erase P.1).attach,
          ((mult P.1 * mult Q.1 : ℕ) : ℤ) *
            WithZero.log (w.val (Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 (Finset.mem_erase.mp Q.2).2)
              P.1.natDegree Q.1.natDegree)) =
          (∑ P ∈ facs, ∑ Q ∈ facs.erase P,
            ((mult P * mult Q : ℕ) : ℤ) * WithZero.log (w.val (Polynomial.resultant P Q P.natDegree Q.natDegree))) -
          (∑ P ∈ facs, ((∑ Q ∈ facs.erase P, 2 * mult P * mult Q * Q.natDegree : ℕ) : ℤ) * polyLogMax w P) := by
        have hinner : ∀ P : facs, ∑ Q ∈ (facs.erase P.1).attach,
            ((mult P.1 * mult Q.1 : ℕ) : ℤ) *
              WithZero.log (w.val (Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 (Finset.mem_erase.mp Q.2).2)
                P.1.natDegree Q.1.natDegree)) =
            (∑ Q ∈ facs.erase P.1, ((mult P.1 * mult Q : ℕ) : ℤ) *
              WithZero.log (w.val (Polynomial.resultant P.1 Q P.1.natDegree Q.natDegree))) -
            (∑ Q ∈ facs.erase P.1, ((mult P.1 * mult Q * Q.natDegree : ℕ) : ℤ) * polyLogMax w P.1) -
            (∑ Q ∈ facs.erase P.1, ((mult P.1 * mult Q * P.1.natDegree : ℕ) : ℤ) * polyLogMax w Q) := fun P => by
          have hs : ∀ Q : facs.erase P.1,
              ((mult P.1 * mult Q.1 : ℕ) : ℤ) *
                WithZero.log (w.val (Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 (Finset.mem_erase.mp Q.2).2)
                  P.1.natDegree Q.1.natDegree)) =
              ((mult P.1 * mult Q.1 : ℕ) : ℤ) *
                WithZero.log (w.val (Polynomial.resultant P.1 Q.1 P.1.natDegree Q.1.natDegree)) -
              ((mult P.1 * mult Q.1 * Q.1.natDegree : ℕ) : ℤ) * polyLogMax w P.1 -
              ((mult P.1 * mult Q.1 * P.1.natDegree : ℕ) : ℤ) * polyLogMax w Q.1 := fun Q => by
            rw [hres_log P.1 P.2 Q.1 Q.2]; push_cast; ring
          simp_rw [hs]
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            Finset.sum_attach (facs.erase P.1) (fun Q => ((mult P.1 * mult Q : ℕ) : ℤ) *
              WithZero.log (w.val (Polynomial.resultant P.1 Q P.1.natDegree Q.natDegree))),
            Finset.sum_attach (facs.erase P.1) (fun Q => ((mult P.1 * mult Q * Q.natDegree : ℕ) : ℤ) * polyLogMax w P.1),
            Finset.sum_attach (facs.erase P.1) (fun Q => ((mult P.1 * mult Q * P.1.natDegree : ℕ) : ℤ) * polyLogMax w Q)]
        simp_rw [hinner]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_attach facs (fun P => ∑ Q ∈ facs.erase P, ((mult P * mult Q : ℕ) : ℤ) *
            WithZero.log (w.val (Polynomial.resultant P Q P.natDegree Q.natDegree))),
          Finset.sum_attach facs (fun P => ∑ Q ∈ facs.erase P, ((mult P * mult Q * Q.natDegree : ℕ) : ℤ) * polyLogMax w P),
          Finset.sum_attach facs (fun P => ∑ Q ∈ facs.erase P, ((mult P * mult Q * P.natDegree : ℕ) : ℤ) * polyLogMax w Q)]
        -- Swap `(P, Q)` in the third double sum!
        have hswap : ∑ P ∈ facs, ∑ Q ∈ facs.erase P, ((mult P * mult Q * P.natDegree : ℕ) : ℤ) * polyLogMax w Q =
            ∑ P ∈ facs, ∑ Q ∈ facs.erase P, ((mult P * mult Q * Q.natDegree : ℕ) : ℤ) * polyLogMax w P := by
          have hrew : ∀ f : Polynomial K → Polynomial K → ℤ,
              ∑ P ∈ facs, ∑ Q ∈ facs.erase P, f P Q =
              ∑ P ∈ facs, ∑ Q ∈ facs, if Q = P then 0 else f P Q := fun f => by
            refine Finset.sum_congr rfl fun P hP => ?_
            have : ∑ Q ∈ facs, (if Q = P then (0 : ℤ) else f P Q) =
                (if P = P then (0 : ℤ) else f P P) + ∑ Q ∈ facs.erase P, (if Q = P then (0 : ℤ) else f P Q) :=
              (Finset.add_sum_erase facs _ hP).symm
            rw [this, ite_eq_left rfl, zero_add]
            refine Finset.sum_congr rfl fun Q hQ => (ite_eq_right (Finset.mem_erase.mp hQ).1).symm
          rw [hrew, hrew, Finset.sum_comm]
          refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun P _ => ?_
          by_cases h : P = Q
          · simp [h]
          · simp only [h, Ne.symm h, ↓reduceIte]; push_cast; ring
        rw [hswap]
        have hcomb : (∑ P ∈ facs, ∑ Q ∈ facs.erase P, ((mult P * mult Q * Q.natDegree : ℕ) : ℤ) * polyLogMax w P) +
            (∑ P ∈ facs, ∑ Q ∈ facs.erase P, ((mult P * mult Q * Q.natDegree : ℕ) : ℤ) * polyLogMax w P) =
            ∑ P ∈ facs, ((∑ Q ∈ facs.erase P, 2 * mult P * mult Q * Q.natDegree : ℕ) : ℤ) * polyLogMax w P := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [← Finset.sum_add_distrib, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun Q _ => by push_cast; ring
        linarith
      rw [h1, h2, hlog_Δ]
      have hwt_split : ∑ P ∈ facs, wtP P * polyLogMax w P =
          (∑ P ∈ facs, ((mult P ^ 2 * (2 * P.natDegree - 2) : ℕ) : ℤ) * polyLogMax w P) +
          (∑ P ∈ facs, ((∑ Q ∈ facs.erase P, 2 * mult P * mult Q * Q.natDegree : ℕ) : ℤ) * polyLogMax w P) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun P _ => by dsimp only [wtP]; push_cast; ring
      linarith
    rw [hprim_sum]
    -- Every term in the primitive sum is `≤ 0` universally!
    have hterm_discr_le0 : ∀ P : facs,
        WithZero.log (w.val (Polynomial.discr (P_prim P.1 P.2))) ≤ 0 := fun P => by
      have hval := val_discr_le_of_root_order w (hP_prim_deg P.1 P.2 ▸ (hfac_props P.1 P.2).2.2.1)
        (hu_c1 P) (z := 0) (by simp) (ef := 0) (Nat.zero_le _) (fun j hj => (Nat.not_lt_zero j hj).elim)
      have hne : Polynomial.discr (P_prim P.1 P.2) ≠ 0 := by
        rw [hdiscr_scale P.1 P.2]
        exact mul_ne_zero (pow_ne_zero _ (hu_ne P)) (hP_discr_ne P.1 P.2)
      exact (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hne)).mpr (by simpa using hval)
    have hterm_res_le0 : ∀ P : facs, ∀ Q : facs.erase P.1,
        WithZero.log (w.val (Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 (Finset.mem_erase.mp Q.2).2)
          P.1.natDegree Q.1.natDegree)) ≤ 0 := fun P Q => by
      have hQmem := (Finset.mem_erase.mp Q.2).2
      have hval := val_resultant_le_of_root_order w (hP_prim_ne P.1 P.2) (hP_prim_ne Q.1 hQmem)
        (hu_c1 P) (hu_c1 ⟨Q.1, hQmem⟩) (z := 0) (by simp) (ef := 0) (eg := 0)
        (Nat.zero_le _) (Nat.zero_le _) (fun j hj => (Nat.not_lt_zero j hj).elim)
        (fun k hk => (Nat.not_lt_zero k hk).elim)
      rw [hP_prim_deg P.1 P.2, hP_prim_deg Q.1 hQmem] at hval
      have hne : Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 hQmem) P.1.natDegree Q.1.natDegree ≠ 0 := by
        rw [hres_scale P.1 P.2 Q.1 hQmem]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hu_ne P)) (pow_ne_zero _ (hu_ne ⟨Q.1, hQmem⟩)))
          (hPQ_res_ne P.1 P.2 Q.1 Q.2)
      exact (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hne)).mpr (by simpa using hval)
    split_ifs with hwcol
    · -- `w ∈ W_col`: primitive `F_poly` with full Hasse depth `g` and NOT good -> root collision!
      have hw_exc : w ∈ W_exc := (Finset.mem_filter.mp hwcol).1
      have hw_nfix : ¬ (polyLogMax w F_poly < 0) := (Finset.mem_filter.mp hwcol).2
      obtain ⟨hz1, hF1, hfull, hngood⟩ := hexc w hw_exc
      have hzq1 : w.val (z ^ q) ≤ 1 := by rw [map_pow]; exact pow_le_one' hz1 q
      have hF_pm1 : polyMaxVal w F_poly = 1 := by
        have hle1 : polyMaxVal w F_poly ≤ 1 := (polyMaxVal_le_iff w F_poly 1).mpr hF1
        have hge1 : 1 ≤ polyMaxVal w F_poly :=
          (WithZero.le_log_iff_exp_le (polyMaxVal_ne_zero w hF)).mp (by unfold polyLogMax at hw_nfix; omega)
        exact le_antisymm hle1 hge1
      -- Lift to `O = w.val.valuationSubring` and reduce to `kRes = ResidueField O`.
      let O := w.val.valuationSubring
      let kRes := IsLocalRing.ResidueField O
      let red : O →+* kRes := IsLocalRing.residue O
      have hred_zero : ∀ x : O, red x = 0 ↔ w.val (x : K) < 1 := fun x => by
        dsimp only [red]
        exact (IsLocalRing.residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff K w.val (a := x))
      let liftPolyO : ∀ (p : Polynomial K), (∀ i, w.val (p.coeff i) ≤ 1) → Polynomial O := fun p hp =>
        ∑ i ∈ p.support, Polynomial.monomial i ⟨p.coeff i, (Valuation.mem_valuationSubring_iff _ _).mpr (hp i)⟩
      have hlift_coeff : ∀ (p : Polynomial K) (hp : ∀ i, w.val (p.coeff i) ≤ 1) (i : ℕ),
          ((liftPolyO p hp).coeff i : K) = p.coeff i := fun p hp i => by
        have hsum_c : (liftPolyO p hp).coeff i =
            ∑ j ∈ p.support, (Polynomial.monomial j (⟨p.coeff j,
              (Valuation.mem_valuationSubring_iff _ _).mpr (hp j)⟩ : O)).coeff i := by
          dsimp only [liftPolyO]
          exact map_sum (Polynomial.lcoeff O i) _ _
        rw [hsum_c]
        by_cases hi : i ∈ p.support
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
          · intro h; exact (h hi).elim
        · rw [Finset.sum_eq_zero (fun j hj => by
              have hji : j ≠ i := fun h => hi (h ▸ hj)
              simp [Polynomial.coeff_monomial, hji]),
            ZeroMemClass.coe_zero, Polynomial.notMem_support_iff.mp hi]
      have hlift_map : ∀ (p : Polynomial K) (hp : ∀ i, w.val (p.coeff i) ≤ 1),
          (liftPolyO p hp).map O.subtype = p := fun p hp => by
        ext i; rw [Polynomial.coeff_map]; exact hlift_coeff p hp i
      let redPoly : ∀ (p : Polynomial K), (∀ i, w.val (p.coeff i) ≤ 1) → Polynomial kRes := fun p hp =>
        (liftPolyO p hp).map red
      have hredPoly_ne : ∀ (p : Polynomial K) (hp : ∀ i, w.val (p.coeff i) ≤ 1),
          polyMaxVal w p = 1 → redPoly p hp ≠ 0 := by
        intro p hp hpm h0
        have hpne : p ≠ 0 := fun hz => by rw [hz] at hpm; simp [polyMaxVal] at hpm
        obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup' (Polynomial.support_nonempty.mpr hpne)
          (fun j => w.val (p.coeff j))
        rw [Finset.sup'_eq_sup] at hmax
        have hi1 : w.val (p.coeff i) = 1 := hmax.symm.trans hpm
        have hc0 : (redPoly p hp).coeff i = 0 := by rw [h0]; simp
        rw [Polynomial.coeff_map, hred_zero, hlift_coeff p hp i, hi1] at hc0
        exact lt_irrefl 1 hc0
      have hredPoly_hasse : ∀ (p : Polynomial K) (hp : ∀ i, w.val (p.coeff i) ≤ 1) (j : ℕ),
          (Polynomial.hasseDeriv j (redPoly p hp)).eval (red ⟨z ^ q, (Valuation.mem_valuationSubring_iff _ _).mpr hzq1⟩) = 0 ↔
            w.val ((Polynomial.hasseDeriv j p).eval (z ^ q)) < 1 := by
        intro p hp j
        let zO : O := ⟨z ^ q, (Valuation.mem_valuationSubring_iff _ _).mpr hzq1⟩
        have h1 : Polynomial.hasseDeriv j (redPoly p hp) = (Polynomial.hasseDeriv j (liftPolyO p hp)).map red := by
          dsimp only [redPoly]; rw [Polynomial.hasseDeriv_map]
        have h2 : ((Polynomial.hasseDeriv j (liftPolyO p hp)).map red).eval (red zO) =
            red ((Polynomial.hasseDeriv j (liftPolyO p hp)).eval zO) := by
          rw [Polynomial.eval_map, Polynomial.eval₂_hom]
        rw [h1, h2, hred_zero]
        have h3 : O.subtype ((Polynomial.hasseDeriv j (liftPolyO p hp)).eval zO) =
            (Polynomial.hasseDeriv j p).eval (z ^ q) := by
          have hev := Polynomial.eval_map_apply (f := O.subtype) (x := zO)
            (p := Polynomial.hasseDeriv j (liftPolyO p hp))
          rw [← Polynomial.hasseDeriv_map, hlift_map p hp] at hev
          exact hev.symm
        change w.val (O.subtype ((Polynomial.hasseDeriv j (liftPolyO p hp)).eval zO)) < 1 ↔ _
        rw [h3]
      let zBar : kRes := red ⟨z ^ q, (Valuation.mem_valuationSubring_iff _ _).mpr hzq1⟩
      -- Scale constant `c` by `∏ u_P^{-m_P}` to get `cPrim ∈ Oˣ` with `F_poly = C cPrim * ∏ P_prim^{m_P}`!
      let uProd : K := ∏ P ∈ facs.attach, u P ^ mult P.1
      have huProd_ne : uProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P _ => pow_ne_zero _ (hu_ne P)
      let cPrim : K := c * uProd⁻¹
      have hF_tilde : F_poly = Polynomial.C cPrim * ∏ P ∈ facs.attach, P_prim P.1 P.2 ^ mult P.1 := by
        have hprod_tilde : ∏ P ∈ facs.attach, P_prim P.1 P.2 ^ mult P.1 =
            Polynomial.C uProd * ∏ P ∈ facs, P ^ mult P := by
          dsimp only [P_prim, uProd]
          simp_rw [mul_pow, ← map_pow]
          rw [Finset.prod_mul_distrib, map_prod, Finset.prod_attach facs (fun P => P ^ mult P)]
        rw [hprod_tilde, ← mul_assoc, ← map_mul]
        have hcPrim_eq : cPrim * uProd = c := inv_mul_cancel_right₀ huProd_ne c
        rw [hcPrim_eq, ← hF_eq]
      have hcPrim_val : w.val cPrim = 1 := by
        have h1 := congrArg (polyMaxVal w) hF_tilde
        have hpm_prod : polyMaxVal w (∏ P ∈ facs.attach, P_prim P.1 P.2 ^ mult P.1) = 1 := by
          have hgen : ∀ s : Finset facs, polyMaxVal w (∏ P ∈ s, P_prim P.1 P.2 ^ mult P.1) = 1 := by
            intro s; induction s using Finset.induction with
            | empty =>
              rw [Finset.prod_empty, show (1 : Polynomial K) = Polynomial.C 1 from Polynomial.C_1.symm,
                polyMaxVal_C, map_one]
            | @insert a t ha ih =>
              rw [Finset.prod_insert ha, polyMaxVal_mul, ih, mul_one]
              clear ih
              induction mult a.1 with
              | zero =>
                rw [pow_zero, show (1 : Polynomial K) = Polynomial.C 1 from Polynomial.C_1.symm,
                  polyMaxVal_C, map_one]
              | succ k ihk => rw [pow_succ, polyMaxVal_mul, ihk, hu_pm a, mul_one]
          exact hgen facs.attach
        rw [hF_pm1, polyMaxVal_C_mul, hpm_prod, mul_one] at h1
        exact h1.symm
      let cPrimO : O := ⟨cPrim, (Valuation.mem_valuationSubring_iff _ _).mpr (le_of_eq hcPrim_val)⟩
      have hcPrim_res_ne : red cPrimO ≠ 0 := by
        rw [ne_eq, hred_zero]; change ¬ w.val cPrim < 1; rw [hcPrim_val]; exact lt_irrefl 1
      have hF_red_eq : redPoly F_poly hF1 =
          Polynomial.C (red cPrimO) * ∏ P ∈ facs.attach, redPoly (P_prim P.1 P.2) (hu_c1 P) ^ mult P.1 := by
        -- Compare via `liftPolyO` equality in `O[X]`, which follows by injectivity of `O.subtype`!
        have hO_eq : liftPolyO F_poly hF1 =
            Polynomial.C cPrimO * ∏ P ∈ facs.attach, liftPolyO (P_prim P.1 P.2) (hu_c1 P) ^ mult P.1 := by
          apply Polynomial.map_injective O.subtype Subtype.val_injective
          rw [hlift_map F_poly hF1, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
          simp_rw [Polynomial.map_pow, hlift_map]
          exact hF_tilde
        dsimp only [redPoly]
        rw [hO_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
        simp_rw [Polynomial.map_pow]
      have hF_red_ne : redPoly F_poly hF1 ≠ 0 := hredPoly_ne F_poly hF1 hF_pm1
      have hP_red_ne : ∀ P : facs, redPoly (P_prim P.1 P.2) (hu_c1 P) ≠ 0 := fun P =>
        hredPoly_ne _ (hu_c1 P) (hu_pm P)
      let eP : facs → ℕ := fun P => (redPoly (P_prim P.1 P.2) (hu_c1 P)).rootMultiplicity zBar
      have hF_rm_ge : g + 1 ≤ (redPoly F_poly hF1).rootMultiplicity zBar := by
        rw [← Polynomial.hasseDeriv_eval_eq_zero_iff_le_rootMultiplicity hF_red_ne]
        intro j hj
        exact (hredPoly_hasse F_poly hF1 j).mpr (hfull j (by omega))
      have hF_rm_eq : (redPoly F_poly hF1).rootMultiplicity zBar = ∑ P ∈ facs.attach, mult P.1 * eP P := by
        rw [hF_red_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hcPrim_res_ne)
          (Finset.prod_ne_zero_iff.mpr fun P _ => pow_ne_zero _ (hP_red_ne P))),
          Polynomial.rootMultiplicity_C, zero_add]
        have hrm_pow : ∀ (f : Polynomial kRes) (n : ℕ), f ≠ 0 →
            (f ^ n).rootMultiplicity zBar = n * f.rootMultiplicity zBar := by
          intro f n hf0
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hf0) hf0), ihm]
            ring
        have hprod_rm : ∀ s : Finset facs,
            (∏ P ∈ s, redPoly (P_prim P.1 P.2) (hu_c1 P) ^ mult P.1).rootMultiplicity zBar =
              ∑ P ∈ s, mult P.1 * eP P := by
          intro s; induction s using Finset.induction with
          | empty => simp
          | @insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha,
              Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (hP_red_ne a))
                (Finset.prod_ne_zero_iff.mpr fun P _ => pow_ne_zero _ (hP_red_ne P))),
              hrm_pow _ _ (hP_red_ne a), ih]
        exact hprod_rm facs.attach
      -- Define active factors `s := {P : facs | 1 ≤ eP P}`: each has `mult P ≤ g` (since `¬ IsGoodAt`)!
      let s : Finset facs := facs.attach.filter fun P => 1 ≤ eP P
      have hs_sum : g + 1 ≤ ∑ P ∈ s, mult P.1 * eP P := by
        have hsub : ∑ P ∈ s, mult P.1 * eP P = ∑ P ∈ facs.attach, mult P.1 * eP P := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun P _ hnot => ?_
          have h0 : eP P = 0 := by simp only [s, Finset.mem_filter, Finset.mem_attach, true_and] at hnot; omega
          simp [h0]
        omega
      have hs_m : ∀ P ∈ s, 1 ≤ mult P.1 ∧ mult P.1 ≤ g := fun P hP => by
        refine ⟨(hfac_props P.1 P.2).2.2.2, ?_⟩
        by_contra hgt; have hm_ge : g + 1 ≤ mult P.1 := by omega
        apply hngood
        refine ⟨P.1, (hfac_props P.1 P.2).2.1, ?_, ?_⟩
        · rw [hF_eq]
          have hdvd1 : P.1 ^ (g + 1) ∣ P.1 ^ mult P.1 := pow_dvd_pow P.1 hm_ge
          have hdvd2 : P.1 ^ mult P.1 ∣ ∏ R ∈ facs, R ^ mult R := Finset.dvd_prod_of_mem _ P.2
          exact (hdvd1.trans hdvd2).mul_left _
        · have he1 : 1 ≤ eP P := (Finset.mem_filter.mp hP).2
          have h0_lt := (hredPoly_hasse (P_prim P.1 P.2) (hu_c1 P) 0).mp
            (((Polynomial.hasseDeriv_eval_eq_zero_iff_le_rootMultiplicity (hP_red_ne P) zBar (eP P)).mpr le_rfl) 0 (by omega))
          rw [Polynomial.hasseDeriv_zero'] at h0_lt
          dsimp only [P_prim] at h0_lt
          rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, hu_val P] at h0_lt
          have hpos : (0 : ℤᵐ⁰) < polyMaxVal w P.1 := zero_lt_iff.mpr (polyMaxVal_ne_zero w (hfac_props P.1 P.2).2.1.ne_zero)
          have hmul := mul_lt_mul_of_pos_left h0_lt hpos
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at hmul
          exact hmul
      have hs_e : ∀ P ∈ s, 1 ≤ eP P := fun P hP => (Finset.mem_filter.mp hP).2
      have he_le_deg : ∀ P : facs, eP P ≤ P.1.natDegree := fun P => by
        have hrm_le : eP P ≤ (redPoly (P_prim P.1 P.2) (hu_c1 P)).natDegree := by
          have hd := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd _ zBar) (hP_red_ne P)
          rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hd
        calc eP P ≤ (redPoly (P_prim P.1 P.2) (hu_c1 P)).natDegree := hrm_le
          _ ≤ (liftPolyO (P_prim P.1 P.2) (hu_c1 P)).natDegree := Polynomial.natDegree_map_le
          _ ≤ (P_prim P.1 P.2).natDegree := by
              rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
              intro n hn; apply Subtype.ext; rw [hlift_coeff _ (hu_c1 P)]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt hn
          _ = P.1.natDegree := hP_prim_deg P.1 P.2
      have hdiscr_e : ∀ P : facs, WithZero.log (w.val (Polynomial.discr (P_prim P.1 P.2))) ≤ -((eP P - 1 : ℕ) : ℤ) := fun P => by
        have hval := val_discr_le_of_root_order w (hP_prim_deg P.1 P.2 ▸ (hfac_props P.1 P.2).2.2.1)
          (hu_c1 P) hzq1 (ef := eP P) (hP_prim_deg P.1 P.2 ▸ he_le_deg P) fun j hj =>
            (hredPoly_hasse (P_prim P.1 P.2) (hu_c1 P) j).mp
              (((Polynomial.hasseDeriv_eval_eq_zero_iff_le_rootMultiplicity (hP_red_ne P) zBar (eP P)).mpr le_rfl) j hj)
        have hne : Polynomial.discr (P_prim P.1 P.2) ≠ 0 := by
          rw [hdiscr_scale P.1 P.2]; exact mul_ne_zero (pow_ne_zero _ (hu_ne P)) (hP_discr_ne P.1 P.2)
        exact (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hne)).mpr hval
      have hres_e : ∀ P : facs, ∀ Q : facs.erase P.1,
          WithZero.log (w.val (Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 (Finset.mem_erase.mp Q.2).2)
            P.1.natDegree Q.1.natDegree)) ≤ -((min (eP P) (eP ⟨Q.1, (Finset.mem_erase.mp Q.2).2⟩) : ℕ) : ℤ) := fun P Q => by
        have hQmem := (Finset.mem_erase.mp Q.2).2
        have hval := val_resultant_le_of_root_order w (hP_prim_ne P.1 P.2) (hP_prim_ne Q.1 hQmem)
          (hu_c1 P) (hu_c1 ⟨Q.1, hQmem⟩) hzq1 (ef := eP P) (eg := eP ⟨Q.1, hQmem⟩)
          (hP_prim_deg P.1 P.2 ▸ he_le_deg P) (hP_prim_deg Q.1 hQmem ▸ he_le_deg ⟨Q.1, hQmem⟩)
          (fun j hj => (hredPoly_hasse (P_prim P.1 P.2) (hu_c1 P) j).mp
            (((Polynomial.hasseDeriv_eval_eq_zero_iff_le_rootMultiplicity (hP_red_ne P) zBar (eP P)).mpr le_rfl) j hj))
          (fun k hk => (hredPoly_hasse (P_prim Q.1 hQmem) (hu_c1 ⟨Q.1, hQmem⟩) k).mp
            (((Polynomial.hasseDeriv_eval_eq_zero_iff_le_rootMultiplicity (hP_red_ne ⟨Q.1, hQmem⟩) zBar (eP ⟨Q.1, hQmem⟩)).mpr le_rfl) k hk))
        rw [hP_prim_deg P.1 P.2, hP_prim_deg Q.1 hQmem] at hval
        have hne : Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 hQmem) P.1.natDegree Q.1.natDegree ≠ 0 := by
          rw [hres_scale P.1 P.2 Q.1 hQmem]
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hu_ne P)) (pow_ne_zero _ (hu_ne ⟨Q.1, hQmem⟩)))
            (hPQ_res_ne P.1 P.2 Q.1 Q.2)
        have hle := (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hne)).mpr hval
        simpa [Nat.cast_min] using hle
      have hlc := layer_cake_ineq s (fun P => mult P.1) eP g hg hs_m hs_e hs_sum
      -- Sum `hdiscr_e` and `hres_e` over `facs.attach` (bounding off-`s` terms by `≤ 0`)!
      have hpart1 : ∑ P ∈ facs.attach, (mult P.1 ^ 2 : ℤ) * WithZero.log (w.val (Polynomial.discr (P_prim P.1 P.2))) ≤
          -((∑ P ∈ s, mult P.1 ^ 2 * (eP P - 1) : ℕ) : ℤ) := by
        have h1 : ∑ P ∈ facs.attach, (mult P.1 ^ 2 : ℤ) * WithZero.log (w.val (Polynomial.discr (P_prim P.1 P.2))) ≤
            ∑ P ∈ s, (mult P.1 ^ 2 : ℤ) * WithZero.log (w.val (Polynomial.discr (P_prim P.1 P.2))) :=
          Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _) fun P _ _ =>
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (hterm_discr_le0 P)
        refine h1.trans ?_
        rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun P _ => ?_
        have := mul_le_mul_of_nonneg_left (hdiscr_e P) (by positivity : (0 : ℤ) ≤ (mult P.1 ^ 2 : ℤ))
        simpa [Nat.cast_mul, mul_neg] using this
      have hpart2 : ∑ P ∈ facs.attach, ∑ Q ∈ (facs.erase P.1).attach,
          ((mult P.1 * mult Q.1 : ℕ) : ℤ) *
            WithZero.log (w.val (Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 (Finset.mem_erase.mp Q.2).2)
              P.1.natDegree Q.1.natDegree)) ≤
          -((∑ P ∈ s, ∑ Q ∈ s.erase P, mult P.1 * mult Q.1 * min (eP P) (eP Q) : ℕ) : ℤ) := by
        have h1 : ∑ P ∈ facs.attach, ∑ Q ∈ (facs.erase P.1).attach,
            ((mult P.1 * mult Q.1 : ℕ) : ℤ) *
              WithZero.log (w.val (Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 (Finset.mem_erase.mp Q.2).2)
                P.1.natDegree Q.1.natDegree)) ≤
            ∑ P ∈ s, ∑ Q ∈ (facs.erase P.1).attach,
              ((mult P.1 * mult Q.1 : ℕ) : ℤ) *
                WithZero.log (w.val (Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 (Finset.mem_erase.mp Q.2).2)
                  P.1.natDegree Q.1.natDegree)) :=
          Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _) fun P _ _ =>
            Finset.sum_nonpos fun Q _ => mul_nonpos_of_nonneg_of_nonpos (by positivity) (hterm_res_le0 P Q)
        refine h1.trans ?_
        rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun P hP => ?_
        -- Reindex `s.erase P` into `(facs.erase P.1).attach`!
        let emb : facs → Option (facs.erase P.1) := fun Q =>
          if hne : Q.1 ≠ P.1 then some ⟨Q.1, Finset.mem_erase.mpr ⟨hne, Q.2⟩⟩ else none
        let subQ : Finset (facs.erase P.1) := (facs.erase P.1).attach.filter fun Q =>
          ⟨Q.1, (Finset.mem_erase.mp Q.2).2⟩ ∈ s
        have hsub_le : ∑ Q ∈ (facs.erase P.1).attach,
            ((mult P.1 * mult Q.1 : ℕ) : ℤ) *
              WithZero.log (w.val (Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 (Finset.mem_erase.mp Q.2).2)
                P.1.natDegree Q.1.natDegree)) ≤
            ∑ Q ∈ subQ,
              ((mult P.1 * mult Q.1 : ℕ) : ℤ) *
                WithZero.log (w.val (Polynomial.resultant (P_prim P.1 P.2) (P_prim Q.1 (Finset.mem_erase.mp Q.2).2)
                  P.1.natDegree Q.1.natDegree)) :=
          Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _) fun Q _ _ =>
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (hterm_res_le0 P Q)
        refine hsub_le.trans ?_
        have hbij : ∑ Q ∈ subQ, -((mult P.1 * mult Q.1 * min (eP P) (eP ⟨Q.1, (Finset.mem_erase.mp Q.2).2⟩) : ℕ) : ℤ) =
            -((∑ Q ∈ s.erase P, mult P.1 * mult Q.1 * min (eP P) (eP Q) : ℕ) : ℤ) := by
          rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun Q _ => ⟨Q.1, (Finset.mem_erase.mp Q.2).2⟩) ?_ ?_ ?_ ?_
          · intro Q hQ
            have hQs : ⟨Q.1, (Finset.mem_erase.mp Q.2).2⟩ ∈ s := (Finset.mem_filter.mp hQ).2
            have hne : (⟨Q.1, (Finset.mem_erase.mp Q.2).2⟩ : facs) ≠ P :=
              fun heq => (Finset.mem_erase.mp Q.2).1 (congrArg Subtype.val heq)
            exact Finset.mem_erase.mpr ⟨hne, hQs⟩
          · intro Q1 _ Q2 _ heq; exact Subtype.ext (by simpa using congrArg Subtype.val heq)
          · intro R hR
            have hne : R.1 ≠ P.1 := fun h => (Finset.mem_erase.mp hR).1 (Subtype.ext h)
            refine ⟨⟨R.1, Finset.mem_erase.mpr ⟨hne, R.2⟩⟩, ?_, Subtype.ext rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_erase.mp hR).2⟩
          · intro Q _; rfl
        rw [← hbij]
        refine Finset.sum_le_sum fun Q _ => ?_
        have := mul_le_mul_of_nonneg_left (hres_e P Q) (by positivity : (0 : ℤ) ≤ ((mult P.1 * mult Q.1 : ℕ) : ℤ))
        simpa [Nat.cast_mul, mul_neg] using this
      have hlcZ : (g : ℤ) ≤ ((∑ P ∈ s, mult P.1 ^ 2 * (eP P - 1) : ℕ) : ℤ) +
          ((∑ P ∈ s, ∑ Q ∈ s.erase P, mult P.1 * mult Q.1 * min (eP P) (eP Q) : ℕ) : ℤ) := by
        exact_mod_cast hlc
      linarith
    · -- `w ∉ W_col`: every term is `≤ 0`.
      exact add_nonpos
        (Finset.sum_nonpos fun P _ => mul_nonpos_of_nonneg_of_nonpos (by positivity) (hterm_discr_le0 P))
        (Finset.sum_nonpos fun P _ => Finset.sum_nonpos fun Q _ =>
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (hterm_res_le0 P Q))
  -- Step B: Combine `W_fix` and `W_col` via `D_inf` and `D_fix`!
  let D_inf : ℤ := ∑ w ∈ U, (residueDegree w : ℤ) * max 0 (polyLogMax w F_poly)
  let D_fix : ℤ := ∑ w ∈ U, (residueDegree w : ℤ) * max 0 (-polyLogMax w F_poly)
  have hD_inf_le : D_inf ≤ γ_inf := hγ U
  have hD_diff : D_inf - D_fix = ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w F_poly := by
    dsimp only [D_inf, D_fix]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_sub]
    congr 1
    rcases le_or_gt 0 (polyLogMax w F_poly) with h | h
    · rw [max_eq_right h, max_eq_left (by omega : -polyLogMax w F_poly ≤ 0), sub_zero]
    · rw [max_eq_left (le_of_lt h), max_eq_right (by omega : 0 ≤ -polyLogMax w F_poly), zero_sub, neg_neg]
  have hF_sum_eq : ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w F_poly =
      ∑ P ∈ facs, (mult P : ℤ) * ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P := by
    have hc0 := hprod_U c (Finset.mem_insert_self c _)
    have heq_w : ∀ w ∈ U, polyLogMax w F_poly =
        WithZero.log (w.val c) + ∑ P ∈ facs, (mult P : ℤ) * polyLogMax w P := fun w _ => by
      rw [hF_eq, polyLogMax_C_mul w hc_ne
        (Finset.prod_ne_zero_iff.mpr fun P hP => pow_ne_zero _ (hfac_props P hP).2.1.ne_zero),
        polyLogMax_prod w facs _ (fun P hP => pow_ne_zero _ (hfac_props P hP).2.1.ne_zero)]
      congr 1; refine Finset.sum_congr rfl fun P hP => polyLogMax_pow w (hfac_props P hP).2.1.ne_zero (mult P)
    calc ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w F_poly
        = (∑ w ∈ U, (residueDegree w : ℤ) * WithZero.log (w.val c)) +
          ∑ w ∈ U, (residueDegree w : ℤ) * ∑ P ∈ facs, (mult P : ℤ) * polyLogMax w P := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w hw => by rw [heq_w w hw, mul_add]
      _ = ∑ w ∈ U, (residueDegree w : ℤ) * ∑ P ∈ facs, (mult P : ℤ) * polyLogMax w P := by rw [hc0, zero_add]
      _ = ∑ P ∈ facs, (mult P : ℤ) * ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun w _ => by ring
  have hD_diff_nn : 0 ≤ D_inf - D_fix := by
    rw [hD_diff, hF_sum_eq]
    exact Finset.sum_nonneg fun P hP => mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hP_nonneg P hP w))
  have hD_fix_nn : 0 ≤ D_fix :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  have hW_fix_le : ((∑ w ∈ W_fix, residueDegree w : ℕ) : ℤ) ≤ D_fix := by
    push_cast
    have hsub : W_fix ⊆ U := (Finset.filter_subset _ _).trans Finset.subset_union_right
    calc ∑ w ∈ W_fix, (residueDegree w : ℤ)
        ≤ ∑ w ∈ W_fix, (residueDegree w : ℤ) * max 0 (-polyLogMax w F_poly) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hlt : polyLogMax w F_poly < 0 := (Finset.mem_filter.mp hw).2
          have hge1 : (1 : ℤ) ≤ max 0 (-polyLogMax w F_poly) := by
            exact le_trans (by omega) (le_max_right 0 _)
          nlinarith [Nat.cast_nonneg (α := ℤ) (residueDegree w)]
      _ ≤ D_fix := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  have hW_col_le : (g : ℤ) * ((∑ w ∈ W_col, residueDegree w : ℕ) : ℤ) ≤
      ((2 * B - 2 : ℕ) : ℤ) * (D_inf - D_fix) := by
    have hΔ0 := hprod_U Δ (by simp)
    have hsub : W_col ⊆ U := (Finset.filter_subset _ _).trans Finset.subset_union_right
    have h1 : (g : ℤ) * ((∑ w ∈ W_col, residueDegree w : ℕ) : ℤ) ≤
        ∑ w ∈ U, (residueDegree w : ℤ) * (∑ P ∈ facs, wtP P * polyLogMax w P - WithZero.log (w.val Δ)) := by
      push_cast; rw [Finset.mul_sum]
      calc ∑ w ∈ W_col, (g : ℤ) * (residueDegree w : ℤ)
          ≤ ∑ w ∈ W_col, (residueDegree w : ℤ) * (∑ P ∈ facs, wtP P * polyLogMax w P - WithZero.log (w.val Δ)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hle := hΔ_at_w w; rw [ite_eq_left hw] at hle
            nlinarith [Nat.cast_nonneg (α := ℤ) (residueDegree w)]
        _ ≤ ∑ w ∈ U, (residueDegree w : ℤ) * (∑ P ∈ facs, wtP P * polyLogMax w P - WithZero.log (w.val Δ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => ?_
            have hle := hΔ_at_w w
            have hnn : 0 ≤ ∑ P ∈ facs, wtP P * polyLogMax w P - WithZero.log (w.val Δ) := by
              by_cases hw : w ∈ W_col
              · rw [ite_eq_left hw] at hle; omega
              · rw [ite_eq_right hw] at hle; omega
            exact mul_nonneg (Nat.cast_nonneg _) hnn
    refine h1.trans ?_
    have h2 : ∑ w ∈ U, (residueDegree w : ℤ) * (∑ P ∈ facs, wtP P * polyLogMax w P - WithZero.log (w.val Δ)) =
        ∑ P ∈ facs, wtP P * ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hΔ0, sub_zero, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun w _ => by ring
    rw [h2, hD_diff, hF_sum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have hnn : 0 ≤ ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P :=
      Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hP_nonneg P hP w)
    calc wtP P * ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P
        ≤ (((2 * B - 2 : ℕ) : ℤ) * (mult P : ℤ)) * ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P :=
          mul_le_mul_of_nonneg_right (hwtP_le P hP) hnn
      _ = ((2 * B - 2 : ℕ) : ℤ) * ((mult P : ℤ) * ∑ w ∈ U, (residueDegree w : ℤ) * polyLogMax w P) := by ring
  -- Combine `hW_fix_le` and `hW_col_le` in `ℚ`!
  set β : ℚ := max (1 : ℚ) (((2 * B : ℚ) - 2) / (g : ℚ))
  have hβ1 : (1 : ℚ) ≤ β := le_max_left _ _
  have hβ2 : (((2 * B : ℚ) - 2) / (g : ℚ)) ≤ β := le_max_right _ _
  have hsplit : ∑ w ∈ W_exc, residueDegree w = ∑ w ∈ W_fix, residueDegree w + ∑ w ∈ W_col, residueDegree w := by
    rw [← hW_union, Finset.sum_union hW_disj]
  rw [hsplit, Nat.cast_add]
  have hQ_fix : ((∑ w ∈ W_fix, residueDegree w : ℕ) : ℚ) ≤ (D_fix : ℚ) := by exact_mod_cast hW_fix_le
  have hQ_col : ((∑ w ∈ W_col, residueDegree w : ℕ) : ℚ) ≤ β * ((D_inf : ℚ) - (D_fix : ℚ)) := by
    by_cases hB0 : B = 0
    · -- If `B = 0`, `facs` is empty, so `D_inf - D_fix = 0` and `W_col` has `∑ deg = 0`!
      have h0 : ((2 * B - 2 : ℕ) : ℤ) = 0 := by simp [hB0]
      rw [h0, zero_mul] at hW_col_le
      have hcol0 : ∑ w ∈ W_col, residueDegree w = 0 := by
        have hle0 : (g : ℤ) * ((∑ w ∈ W_col, residueDegree w : ℕ) : ℤ) ≤ 0 := hW_col_le
        have hg_pos : (0 : ℤ) < g := by exact_mod_cast hg
        have hnn : (0 : ℤ) ≤ ((∑ w ∈ W_col, residueDegree w : ℕ) : ℤ) := Nat.cast_nonneg _
        have heq0 : ((∑ w ∈ W_col, residueDegree w : ℕ) : ℤ) = 0 := by nlinarith
        exact_mod_cast heq0
      rw [hcol0, Nat.cast_zero]
      exact mul_nonneg (by linarith) (by exact_mod_cast hD_diff_nn)
    · have hg_pos : (0 : ℚ) < (g : ℚ) := by exact_mod_cast (show 0 < g by omega)
      have h2B : ((2 * B - 2 : ℕ) : ℚ) = (2 * B : ℚ) - 2 := by
        have : 2 ≤ 2 * B := by omega
        rw [Nat.cast_sub this]; push_cast; rfl
      have hcol_Q : (g : ℚ) * ((∑ w ∈ W_col, residueDegree w : ℕ) : ℚ) ≤
          ((2 * B : ℚ) - 2) * ((D_inf : ℚ) - (D_fix : ℚ)) := by
        have hcast : ((g : ℤ) : ℚ) * (((∑ w ∈ W_col, residueDegree w : ℕ) : ℤ) : ℚ) ≤
            (((2 * B - 2 : ℕ) : ℤ) : ℚ) * ((D_inf - D_fix : ℤ) : ℚ) := by exact_mod_cast hW_col_le
        simpa [h2B] using hcast
      have hdiv : ((∑ w ∈ W_col, residueDegree w : ℕ) : ℚ) ≤
          (((2 * B : ℚ) - 2) / (g : ℚ)) * ((D_inf : ℚ) - (D_fix : ℚ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hg_pos, mul_comm]; exact hcol_Q
      exact hdiv.trans (mul_le_mul_of_nonneg_right hβ2 (by exact_mod_cast hD_diff_nn))
  have hQ_fix_nn : (0 : ℚ) ≤ (D_fix : ℚ) := by exact_mod_cast hD_fix_nn
  have hQ_inf_le : (D_inf : ℚ) ≤ (γ_inf : ℚ) := by exact_mod_cast hD_inf_le
  nlinarith

/-! ### Section 5: Affine Normalization Bridge & Gauss Valuation Extension -/

/-- For any finite-type `F`-domain `A` with separating `K = Frac(A)` and any nonzero prime ideal `𝔭`
of `A`, there exists a place `w : Place F K` centered on `A` whose center in `A` is `𝔭`. -/
theorem exists_place_centered_on_prime {F A : Type} [Field F] [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A]
    (hsep : ∃ t : FractionRing A, Separating F (FractionRing A) t)
    {𝔭 : Ideal A} (hprime : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    ∃ w : Place F (FractionRing A),
      (∀ x : A, w.val (algebraMap A (FractionRing A) x) ≤ 1) ∧
      (∀ x : A, w.val (algebraMap A (FractionRing A) x) < 1 ↔ x ∈ 𝔭) := by
  classical
  let K := FractionRing A
  let B := integralClosure A K
  obtain ⟨hfinB, hdedB⟩ := K1_14_2_2_7_4_4_5.proof F A hsep
  let : Module.Finite A B := hfinB
  let : IsDedekindDomain B := hdedB
  let : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension K K
  have hker : RingHom.ker (algebraMap A B) ≤ 𝔭 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hK : algebraMap A K x = 0 := by rw [IsScalarTower.algebraMap_apply A B K, hx, map_zero]
    have hx0 : x = 0 := IsFractionRing.injective A K (hK.trans (map_zero _).symm)
    rw [hx0]; exact 𝔭.zero_mem
  obtain ⟨𝔓, h𝔓_prime, h𝔓_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔭 hker
  have h𝔓_ne : 𝔓 ≠ ⊥ := by
    intro h0; apply hne
    rw [← h𝔓_over, h0]
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    constructor
    · intro hx
      have hK : algebraMap A K x = 0 := by
        rw [IsScalarTower.algebraMap_apply A B K, hx, map_zero]
      exact IsFractionRing.injective A K (hK.trans (map_zero _).symm)
    · rintro rfl; simp
  let p : IsDedekindDomain.HeightOneSpectrum B := ⟨𝔓, h𝔓_prime, h𝔓_ne⟩
  let w : Place F K := K1_14_2_2_7_4_4_7.chartPlace p
  refine ⟨w, fun x => ?_, fun x => ?_⟩
  · change p.valuation K (algebraMap A K x) ≤ 1
    rw [IsScalarTower.algebraMap_apply A B K]
    exact p.valuation_le_one (algebraMap A B x)
  · change p.valuation K (algebraMap A K x) < 1 ↔ x ∈ 𝔭
    rw [IsScalarTower.algebraMap_apply A B K, ← h𝔓_over, Ideal.mem_comap]
    exact p.valuation_lt_one_iff_mem (algebraMap A B x)

/-- If a place `w : Place F (FractionRing A)` is centered on `A`, then it is centered on the
integral closure `integralClosure A (FractionRing A)`. -/
lemma centered_integralClosure_of_centered {F A : Type} [Field F] [CommRing A] [IsDomain A]
    [Algebra F A] (w : Place F (FractionRing A))
    (hA : ∀ x : A, w.val (algebraMap A (FractionRing A) x) ≤ 1) :
    K1_14_2_2_7_4_4_7.centered (integralClosure A (FractionRing A)) w := by
  intro b
  obtain ⟨p, hp_mon, hp_ev⟩ := b.2
  by_contra hgt
  push Not at hgt
  have hdeg_pos : 0 < p.natDegree := by
    by_contra h0; have hz : p.natDegree = 0 := by omega
    have h1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon hz
    rw [h1, Polynomial.eval₂_one] at hp_ev
    exact one_ne_zero hp_ev
  set m := p.natDegree
  have hb_pow : (b : FractionRing A) ^ m =
      -(∑ i ∈ Finset.range m, algebraMap A (FractionRing A) (p.coeff i) * (b : FractionRing A) ^ i) := by
    have hsum : ∑ i ∈ Finset.range (m + 1), algebraMap A (FractionRing A) (p.coeff i) * (b : FractionRing A) ^ i = 0 := by
      rw [← hp_ev, Polynomial.eval₂_eq_sum_range]
    rw [Finset.sum_range_succ, hp_mon.coeff_natDegree, map_one, one_mul] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  have hRHS_le : w.val ((b : FractionRing A) ^ m) ≤ w.val (b : FractionRing A) ^ (m - 1) := by
    rw [hb_pow, Valuation.map_neg]
    refine w.val.map_sum_le fun i hi => ?_
    rw [map_mul, map_pow]
    have hi_lt : i < m := Finset.mem_range.mp hi
    calc w.val (algebraMap A (FractionRing A) (p.coeff i)) * w.val (b : FractionRing A) ^ i
        ≤ 1 * w.val (b : FractionRing A) ^ (m - 1) :=
          mul_le_mul' (hA (p.coeff i)) (pow_le_pow_right₀ (le_of_lt hgt) (by omega))
      _ = w.val (b : FractionRing A) ^ (m - 1) := one_mul _
  rw [map_pow] at hRHS_le
  have hlt_pow : w.val (b : FractionRing A) ^ (m - 1) < w.val (b : FractionRing A) ^ m := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    have hpos : (0 : ℤᵐ⁰) < w.val (b : FractionRing A) ^ (m - 1) := pow_pos (zero_lt_one.trans hgt) (m - 1)
    simpa using mul_lt_mul_of_pos_left hgt hpos
  exact not_lt_of_ge hRHS_le hlt_pow

set_option backward.isDefEq.respectTransparency false in
/-- For any finite-type `F`-domain `A` with separating `K = Frac(A)` and any nonzero `a : A`,
for ANY finite set `T` of places centered on `A`,
`zeroDegree T (algebraMap A K a) ≤ Module.finrank F (A ⧸ Ideal.span {a})`. -/
theorem zeroDegree_centered_le_finrank {F A : Type} [Field F] [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A]
    (hsep : ∃ t : FractionRing A, Separating F (FractionRing A) t)
    {a : A} (ha : a ≠ 0) (T : Finset (Place F (FractionRing A)))
    (hT : ∀ w ∈ T, ∀ x : A, w.val (algebraMap A (FractionRing A) x) ≤ 1) :
    zeroDegree T (algebraMap A (FractionRing A) a) ≤ Module.finrank F (A ⧸ Ideal.span {a}) := by
  classical
  let K := FractionRing A
  let B := integralClosure A K
  obtain ⟨hfinB, hdedB⟩ := K1_14_2_2_7_4_4_5.proof F A hsep
  let : Module.Finite A B := hfinB
  let : IsDedekindDomain B := hdedB
  let : Algebra.FiniteType F B := Algebra.FiniteType.trans ‹Algebra.FiniteType F A› inferInstance
  let : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension K K
  -- Every `w ∈ T` is `chartPlace p` for a unique `p : HeightOneSpectrum B`, and `w ∈ T_pos` maps
  -- injectively into the prime factors `facs := (normalizedFactors I_b).toFinset`!
  obtain ⟨hfA, hcmp⟩ := K1_14_2_2_7_4_4_6.compare_normalization (F := F) a ha
  have hb : algebraMap A B a ≠ 0 := by
    intro h0
    have hK : algebraMap A K a = 0 := by rw [IsScalarTower.algebraMap_apply A B K, h0, map_zero]
    exact ha (IsFractionRing.injective A K (hK.trans (map_zero _).symm))
  rw [hcmp]
  let I_b : Ideal B := Ideal.span {algebraMap A B a}
  have hIb_ne : I_b ≠ ⊥ := by simpa [I_b, Ideal.span_singleton_eq_bot] using hb
  have hchar := K1_14_2_2_7_4_4_7.chartPlace_enumerates F B K
  have hT_sub : ∀ w ∈ T, ∃ p : IsDedekindDomain.HeightOneSpectrum B, K1_14_2_2_7_4_4_7.chartPlace p = w :=
    fun w hw => hchar.2 w (centered_integralClosure_of_centered w (hT w hw))
  choose pOf hpOf using hT_sub
  let T_pos := T.filter fun w => 0 < zeroOrder w (algebraMap A K a)
  have hT_eq : zeroDegree T (algebraMap A K a) = zeroDegree T_pos (algebraMap A K a) := by
    unfold zeroDegree; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => ?_
    have h0 : zeroOrder w (algebraMap A K a) = 0 := by
      simp only [T_pos, Finset.mem_filter, hw, true_and] at hnot; omega
    simp [h0]
  rw [hT_eq]
  let nf := UniqueFactorizationMonoid.normalizedFactors I_b
  let facs := nf.toFinset
  have hfac_mem : ∀ w (hw : w ∈ T_pos), (pOf w (Finset.mem_filter.mp hw).1).asIdeal ∈ facs := by
    intro w hw
    have hwT := (Finset.mem_filter.mp hw).1
    have hzo_pos : 0 < zeroOrder w (algebraMap A K a) := (Finset.mem_filter.mp hw).2
    have hlt1 : w.val (algebraMap A K a) < 1 := by
      have haK : algebraMap A K a ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply A B K]
        exact (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hb
      have hlog_neg : WithZero.log (w.val (algebraMap A K a)) < 0 := by
        unfold zeroOrder at hzo_pos; omega
      exact (WithZero.log_lt_iff_lt_exp ((map_ne_zero w.val).mpr haK)).mp hlog_neg
    have hmem_p : algebraMap A B a ∈ (pOf w hwT).asIdeal := by
      rw [← (pOf w hwT).valuation_lt_one_iff_mem (K := K)]
      change (K1_14_2_2_7_4_4_7.chartPlace (F := F) (K := K) (pOf w hwT)).val (algebraMap A K a) < 1
      rw [hpOf w hwT]; exact hlt1
    have hdvd : (pOf w hwT).asIdeal ∣ I_b :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem_p))
    have hirr : Irreducible (pOf w hwT).asIdeal :=
      (Ideal.prime_of_isPrime (pOf w hwT).ne_bot (pOf w hwT).isPrime).irreducible
    obtain ⟨q, hq_nf, hq_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hIb_ne hirr hdvd
    have hq_eq : q = (pOf w hwT).asIdeal := associated_iff_eq.mp hq_assoc.symm
    exact Multiset.mem_toFinset.mpr (hq_eq ▸ hq_nf)
  -- Decompose `B ⧸ I_b ≃ₐ[F] ∀ q : facs, B ⧸ q.1 ^ nf.count q.1` using `quotientEquivPiFactors`.
  let eFac := IsDedekindDomain.quotientEquivPiFactors hIb_ne
  let eF : (B ⧸ I_b) ≃ₐ[F] ∀ q : (UniqueFactorizationMonoid.factors I_b).toFinset,
      B ⧸ q.1 ^ (UniqueFactorizationMonoid.factors I_b).count q.1 :=
    { eFac with
      commutes' := fun c => by
        funext q
        change eFac (Ideal.Quotient.mk _ (algebraMap F B c)) q = Ideal.Quotient.mk _ (algebraMap F B c)
        rw [IsDedekindDomain.quotientEquivPiFactors_mk] }
  let : Module.Finite F (B ⧸ I_b) := by
    let : Module.Finite F (A ⧸ Ideal.span {a}) := hfA
    obtain ⟨nA, vA, hvA⟩ := Module.Finite.exists_fin (R := F) (M := A ⧸ Ideal.span {a})
    choose liftA hliftA using fun i : Fin nA => Ideal.Quotient.mk_surjective (vA i)
    obtain ⟨nB, vB, hvB⟩ := Module.Finite.exists_fin (R := A) (M := B)
    let gen : Fin nA × Fin nB → (B ⧸ I_b) := fun ij =>
      Ideal.Quotient.mk I_b (algebraMap A B (liftA ij.1) * vB ij.2)
    refine Module.Finite.of_surjective (Fintype.linearCombination F gen) fun y => ?_
    obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hb0 : b0 ∈ Submodule.span A (Set.range vB) := hvB ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hb0
    obtain ⟨cA, hcA⟩ := hb0
    have hcoeff : ∀ j : Fin nB, ∃ f : Fin nA → F, ∃ r : A,
        cA j = (∑ i : Fin nA, algebraMap F A (f i) * liftA i) + a * r := fun j => by
      have hm : Ideal.Quotient.mk (Ideal.span {a}) (cA j) ∈ Submodule.span F (Set.range vA) :=
        hvA ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hm
      obtain ⟨f, hf⟩ := hm
      have hdiff : cA j - ∑ i : Fin nA, algebraMap F A (f i) * liftA i ∈ Ideal.span {a} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, ← hf]
        rw [sub_eq_zero]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, ← hliftA i, map_mul]; rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hdiff
      exact ⟨f, r, by rw [← hr]; ring⟩
    choose f r hfr using hcoeff
    refine ⟨fun ij => f ij.2 ij.1, ?_⟩
    change ∑ ij : Fin nA × Fin nB, f ij.2 ij.1 • gen ij = Ideal.Quotient.mk I_b b0
    rw [← hcA, map_sum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, hfr j, map_add, map_sum, map_mul, map_add, map_sum, add_mul, Finset.sum_mul]
    have hzero : Ideal.Quotient.mk I_b (algebraMap A B (a * r j)) * Ideal.Quotient.mk I_b (vB j) = 0 := by
      rw [map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_assoc]
      exact Ideal.mul_mem_right _ I_b (Ideal.subset_span (Set.mem_singleton _))
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [gen]
    rw [show f j i • Ideal.Quotient.mk I_b (algebraMap A B (liftA i) * vB j) =
        Ideal.Quotient.mk I_b (f j i • (algebraMap A B (liftA i) * vB j)) from rfl]
    rw [Algebra.smul_def, ← map_mul]
    congr 1
    rw [map_mul, IsScalarTower.algebraMap_apply F A B, mul_assoc]
  let hfin_comp (q : (UniqueFactorizationMonoid.factors I_b).toFinset) :
      Module.Finite F (B ⧸ q.1 ^ (UniqueFactorizationMonoid.factors I_b).count q.1) := by
    let proj : (B ⧸ I_b) →ₗ[F] (B ⧸ q.1 ^ (UniqueFactorizationMonoid.factors I_b).count q.1) :=
      (LinearMap.proj q).comp eF.toLinearMap
    refine Module.Finite.of_surjective proj fun y => ?_
    refine ⟨eF.symm (Function.update 0 q y), ?_⟩
    simp [proj]
  let : ∀ q : (UniqueFactorizationMonoid.factors I_b).toFinset,
      Module.Free F (B ⧸ q.1 ^ (UniqueFactorizationMonoid.factors I_b).count q.1) :=
    fun _ => Module.Free.of_divisionRing F _
  have hfinrank_sum : Module.finrank F (B ⧸ I_b) =
      ∑ q : (UniqueFactorizationMonoid.factors I_b).toFinset,
        Module.finrank F (B ⧸ q.1 ^ (UniqueFactorizationMonoid.factors I_b).count q.1) := by
    rw [eF.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  -- Now compare `zeroDegree T_pos a` term-by-term with `hfinrank_sum`!
  have hfac_eq : UniqueFactorizationMonoid.factors I_b = nf :=
    UniqueFactorizationMonoid.factors_eq_normalizedFactors I_b
  have hweight : ∀ w (hw : w ∈ T_pos),
      residueDegree w * zeroOrder w (algebraMap A K a) =
        Module.finrank F (B ⧸ (pOf w (Finset.mem_filter.mp hw).1).asIdeal ^
          nf.count (pOf w (Finset.mem_filter.mp hw).1).asIdeal) := by
    intro w hw
    have hwT := (Finset.mem_filter.mp hw).1
    let p := pOf w hwT
    have hp_eq : K1_14_2_2_7_4_4_7.chartPlace (F := F) (K := K) p = w := hpOf w hwT
    have hzo : zeroOrder w (algebraMap A K a) = nf.count p.asIdeal := by
      rw [← hp_eq, IsScalarTower.algebraMap_apply A B K]
      change (-WithZero.log (p.valuation K (algebraMap B K (algebraMap A B a)))).toNat = _
      simp only [p.valuation_of_algebraMap, p.intValuation_eq_exp_neg_multiplicity hb,
        WithZero.log_exp, neg_neg, Int.toNat_natCast]
      exact (p.count_normalizedFactors_eq_multiplicity hIb_ne).symm
    let : Module.Finite F (B ⧸ p.asIdeal ^ nf.count p.asIdeal) := by
      have hp_mem : p.asIdeal ∈ (UniqueFactorizationMonoid.factors I_b).toFinset := by
        rw [hfac_eq]; exact hfac_mem w hw
      rw [← hfac_eq]
      exact hfin_comp ⟨p.asIdeal, hp_mem⟩
    let : Module.Finite F (B ⧸ p.asIdeal) := by
      have hpos : 1 ≤ nf.count p.asIdeal := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hfac_mem w hw))
      have hle : p.asIdeal ^ nf.count p.asIdeal ≤ p.asIdeal := Ideal.pow_le_self (by omega)
      let flin : (B ⧸ p.asIdeal ^ nf.count p.asIdeal) →ₗ[F] (B ⧸ p.asIdeal) :=
        { toFun := Ideal.Quotient.factor hle
          map_add' := map_add _
          map_smul' := fun c x => by
            induction x using Quotient.inductionOn' with
            | _ y => rfl }
      exact Module.Finite.of_surjective flin (Ideal.Quotient.factor_surjective hle)
    let V := w.val.valuationSubring
    have hV_eq : V = (p.valuation K).valuationSubring := by
      dsimp only [V]; rw [← hp_eq]; rfl
    let : Algebra B V := ((algebraMap B K).codRestrict V.toSubring fun x => by
      rw [hV_eq]; exact p.valuation_le_one x).toAlgebra
    let : IsScalarTower F B V := IsScalarTower.of_algebraMap_eq fun c => by
      apply Subtype.ext; exact IsScalarTower.algebraMap_apply F B K c
    have hsub_eq : (p.valuationSubringAtPrime K).toSubring = V.toSubring := by
      rw [hV_eq]
      exact congrArg ValuationSubring.toSubring (p.valuationSubringAtPrime_eq_valuationSubring (K := K))
    let eV : p.valuationSubringAtPrime K ≃ₐ[B] V :=
      { RingEquiv.subringCongr hsub_eq with
        commutes' := fun _ => Subtype.ext rfl }
    let : IsLocalization p.asIdeal.primeCompl V :=
      IsLocalization.isLocalization_of_algEquiv p.asIdeal.primeCompl eV
    let : IsDiscreteValuationRing V :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B p.ne_bot V
    let : p.asIdeal.IsMaximal := p.isMaximal
    let qj (j : ℕ) := (IsLocalization.AtPrime.equivQuotMaximalIdealPow p.asIdeal V j).restrictScalars F
    let qres : (B ⧸ p.asIdeal) ≃ₐ[F] IsLocalRing.ResidueField V :=
      (Ideal.quotientEquivAlgOfEq F (pow_one p.asIdeal).symm).trans
        ((qj 1).trans (Ideal.quotientEquivAlgOfEq F (pow_one (IsLocalRing.maximalIdeal V))))
    let : Module.Finite F (IsLocalRing.ResidueField V) := Module.Finite.equiv qres.toLinearEquiv
    let : Module.Finite F (V ⧸ IsLocalRing.maximalIdeal V ^ nf.count p.asIdeal) :=
      Module.Finite.equiv (qj (nf.count p.asIdeal)).toLinearEquiv
    have hres : Module.length (IsLocalRing.ResidueField F) (IsLocalRing.ResidueField V) =
        Module.finrank F (IsLocalRing.ResidueField V) := by
      rw [← Module.length_eq_of_surjective (R := IsLocalRing.ResidueField F)
        (IsLocalRing.residue_surjective (R := F)), Module.length_eq_finrank]
    have hlen := IsLocalRing.length_restrictScalars F V (V ⧸ IsLocalRing.maximalIdeal V ^ nf.count p.asIdeal)
    rw [Module.length_eq_finrank, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, hres] at hlen
    have hfin_eq : Module.finrank F (B ⧸ p.asIdeal ^ nf.count p.asIdeal) =
        nf.count p.asIdeal * residueDegree w := by
      rw [(qj (nf.count p.asIdeal)).toLinearEquiv.finrank_eq]
      exact_mod_cast hlen
    rw [hfin_eq, hzo, mul_comm]
  rw [hfinrank_sum]
  unfold zeroDegree
  -- Map `T_pos.attach` injectively into `(factors I_b).toFinset`!
  let emb : T_pos → (UniqueFactorizationMonoid.factors I_b).toFinset := fun w =>
    ⟨(pOf w.1 (Finset.mem_filter.mp w.2).1).asIdeal, by rw [hfac_eq]; exact hfac_mem w.1 w.2⟩
  have hemb_inj : Function.Injective emb := by
    intro w1 w2 heq
    have hid : (pOf w1.1 (Finset.mem_filter.mp w1.2).1).asIdeal =
        (pOf w2.1 (Finset.mem_filter.mp w2.2).1).asIdeal := congrArg Subtype.val heq
    have hp_eq : pOf w1.1 (Finset.mem_filter.mp w1.2).1 = pOf w2.1 (Finset.mem_filter.mp w2.2).1 :=
      IsDedekindDomain.HeightOneSpectrum.ext hid
    have hw_eq : w1.1 = w2.1 := by
      rw [← hpOf w1.1 (Finset.mem_filter.mp w1.2).1, ← hpOf w2.1 (Finset.mem_filter.mp w2.2).1, hp_eq]
    exact Subtype.ext hw_eq
  calc ∑ w ∈ T_pos, residueDegree w * zeroOrder w (algebraMap A K a)
      = ∑ w ∈ T_pos.attach, residueDegree w.1 * zeroOrder w.1 (algebraMap A K a) :=
        (Finset.sum_attach T_pos (fun w => residueDegree w * zeroOrder w (algebraMap A K a))).symm
    _ = ∑ w ∈ T_pos.attach, Module.finrank F (B ⧸ (emb w).1 ^ (UniqueFactorizationMonoid.factors I_b).count (emb w).1) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        change residueDegree w.1 * zeroOrder w.1 (algebraMap A K a) =
          Module.finrank F (B ⧸ (pOf w.1 (Finset.mem_filter.mp w.2).1).asIdeal ^
            (UniqueFactorizationMonoid.factors I_b).count (pOf w.1 (Finset.mem_filter.mp w.2).1).asIdeal)
        rw [hfac_eq]; exact hweight w.1 w.2
    _ = ∑ q ∈ T_pos.attach.image emb, Module.finrank F (B ⧸ q.1 ^ (UniqueFactorizationMonoid.factors I_b).count q.1) := by
        rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
    _ ≤ ∑ q : (UniqueFactorizationMonoid.factors I_b).toFinset,
          Module.finrank F (B ⧸ q.1 ^ (UniqueFactorizationMonoid.factors I_b).count q.1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

/-- **Pole-Degree Bound via Avoiding Infinity:** If `a : A` (`a ≠ 0`) has NO zeros at infinity
(every place `w : Place F (FractionRing A)` with `w.val (algebraMap A K a) < 1` is centered on `A`),
then `poleDegree T (algebraMap A K a) ≤ Module.finrank F (A ⧸ Ideal.span {a})` for every finite `T`. -/
theorem poleDegree_le_finrank_of_no_inf_zero {F A : Type} [Field F] [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A]
    (hsep : ∃ t : FractionRing A, Separating F (FractionRing A) t)
    {a : A} (ha : a ≠ 0)
    (hno_inf : ∀ w : Place F (FractionRing A), w.val (algebraMap A (FractionRing A) a) < 1 →
      ∀ x : A, w.val (algebraMap A (FractionRing A) x) ≤ 1)
    (T : Finset (Place F (FractionRing A))) :
    poleDegree T (algebraMap A (FractionRing A) a) ≤ Module.finrank F (A ⧸ Ideal.span {a}) := by
  classical
  let K := FractionRing A
  have haK : algebraMap A K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha
  obtain ⟨U, hcov, hzp, _⟩ := exact_product_formula hsep {algebraMap A K a} (by simp [haK])
  have hle_U : poleDegree T (algebraMap A K a) ≤ poleDegree U (algebraMap A K a) := by
    unfold poleDegree
    calc ∑ w ∈ T, residueDegree w * poleOrder w (algebraMap A K a)
        = ∑ w ∈ T ∩ U, residueDegree w * poleOrder w (algebraMap A K a) := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun w hw hnot => ?_
          have hw1 : w.val (algebraMap A K a) = 1 := by
            by_contra hne; exact hnot (Finset.mem_inter.mpr ⟨hw, hcov _ (by simp) w hne⟩)
          simp [poleOrder, hw1]
      _ ≤ ∑ w ∈ U, residueDegree w * poleOrder w (algebraMap A K a) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => Nat.zero_le _
  have heq_U := hzp (algebraMap A K a) (by simp)
  let U_z := U.filter fun w => w.val (algebraMap A K a) < 1
  have hzd_eq : zeroDegree U (algebraMap A K a) = zeroDegree U_z (algebraMap A K a) := by
    unfold zeroDegree; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hnot => ?_
    have hge1 : 1 ≤ w.val (algebraMap A K a) := le_of_not_gt fun hlt =>
      hnot (Finset.mem_filter.mpr ⟨by assumption, hlt⟩)
    have hlog0 : 0 ≤ WithZero.log (w.val (algebraMap A K a)) :=
      (WithZero.le_log_iff_exp_le ((map_ne_zero w.val).mpr haK)).mpr (by simpa using hge1)
    have hzo0 : zeroOrder w (algebraMap A K a) = 0 := by unfold zeroOrder; omega
    simp [hzo0]
  calc poleDegree T (algebraMap A K a)
      ≤ poleDegree U (algebraMap A K a) := hle_U
    _ = zeroDegree U (algebraMap A K a) := heq_U.symm
    _ = zeroDegree U_z (algebraMap A K a) := hzd_eq
    _ ≤ Module.finrank F (A ⧸ Ideal.span {a}) :=
        zeroDegree_centered_le_finrank hsep ha U_z fun w hw => hno_inf w (Finset.mem_filter.mp hw).2

/-! #### Gauss Valuation Extension to `RatFunc K` and Polynomial Irreducibility Stability -/

/-- Maximum coefficient valuation `max_i v (p.coeff i)` for any `ℤᵐ⁰`-valued valuation `v` on a field `K`. -/
def valPolyMax {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (p : Polynomial K) : ℤᵐ⁰ :=
  p.support.sup fun i => v (p.coeff i)

lemma val_coeff_le_valPolyMax {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (p : Polynomial K) (i : ℕ) :
    v (p.coeff i) ≤ valPolyMax v p := by
  by_cases hi : i ∈ p.support
  · exact Finset.le_sup (f := fun j => v (p.coeff j)) hi
  · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le

lemma valPolyMax_le_iff {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (p : Polynomial K) (c : ℤᵐ⁰) :
    valPolyMax v p ≤ c ↔ ∀ i, v (p.coeff i) ≤ c :=
  ⟨fun h i => (val_coeff_le_valPolyMax v p i).trans h, fun h => Finset.sup_le fun i _ => h i⟩

lemma valPolyMax_ne_zero {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {p : Polynomial K} (hp : p ≠ 0) :
    valPolyMax v p ≠ 0 := by
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hp
  have hpos : (0 : ℤᵐ⁰) < v (p.coeff i) := zero_lt_iff.mpr ((map_ne_zero v).mpr (Polynomial.mem_support_iff.mp hi))
  exact (hpos.trans_le (val_coeff_le_valPolyMax v p i)).ne'

lemma valPolyMax_C {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (c : K) :
    valPolyMax v (Polynomial.C c) = v c := by
  apply le_antisymm
  · rw [valPolyMax_le_iff]; intro i
    rw [Polynomial.coeff_C]; split_ifs
    · exact le_rfl
    · rw [map_zero]; exact zero_le
  · simpa using val_coeff_le_valPolyMax v (Polynomial.C c) 0

lemma valPolyMax_add_le {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (p q : Polynomial K) :
    valPolyMax v (p + q) ≤ max (valPolyMax v p) (valPolyMax v q) := by
  rw [valPolyMax_le_iff]; intro i
  rw [Polynomial.coeff_add]
  exact (v.map_add _ _).trans (max_le ((val_coeff_le_valPolyMax v p i).trans (le_max_left _ _))
    ((val_coeff_le_valPolyMax v q i).trans (le_max_right _ _)))

lemma valPolyMax_mul {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (p q : Polynomial K) :
    valPolyMax v (p * q) = valPolyMax v p * valPolyMax v q := by
  classical
  by_cases hp : p = 0
  · simp [hp, valPolyMax]
  by_cases hq : q = 0
  · simp [hq, valPolyMax]
  apply le_antisymm
  · rw [valPolyMax_le_iff]; intro k
    rw [Polynomial.coeff_mul]
    refine v.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_mul' (val_coeff_le_valPolyMax v p x.1) (val_coeff_le_valPolyMax v q x.2)
  · have hexP : ∃ i, v (p.coeff i) = valPolyMax v p := by
      obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup' (Polynomial.support_nonempty.mpr hp) (fun j => v (p.coeff j))
      rw [Finset.sup'_eq_sup] at hmax; exact ⟨i, hmax.symm⟩
    have hexQ : ∃ j, v (q.coeff j) = valPolyMax v q := by
      obtain ⟨j, _, hmax⟩ := Finset.exists_mem_eq_sup' (Polynomial.support_nonempty.mpr hq) (fun l => v (q.coeff l))
      rw [Finset.sup'_eq_sup] at hmax; exact ⟨j, hmax.symm⟩
    let i0 := Nat.find hexP
    let j0 := Nat.find hexQ
    have hi0 : v (p.coeff i0) = valPolyMax v p := Nat.find_spec hexP
    have hj0 : v (q.coeff j0) = valPolyMax v q := Nat.find_spec hexQ
    have hi0_lt : ∀ i < i0, v (p.coeff i) < valPolyMax v p := fun i hi =>
      lt_of_le_of_ne (val_coeff_le_valPolyMax v p i) (Nat.find_min hexP hi)
    have hj0_lt : ∀ j < j0, v (q.coeff j) < valPolyMax v q := fun j hj =>
      lt_of_le_of_ne (val_coeff_le_valPolyMax v q j) (Nat.find_min hexQ hj)
    have hmem : (i0, j0) ∈ Finset.antidiagonal (i0 + j0) := Finset.mem_antidiagonal.mpr rfl
    have hsplit : (p * q).coeff (i0 + j0) =
        p.coeff i0 * q.coeff j0 +
          ∑ x ∈ (Finset.antidiagonal (i0 + j0)).erase (i0, j0), p.coeff x.1 * q.coeff x.2 := by
      rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hposP : (0 : ℤᵐ⁰) < valPolyMax v p := zero_lt_iff.mpr (valPolyMax_ne_zero v hp)
    have hposQ : (0 : ℤᵐ⁰) < valPolyMax v q := zero_lt_iff.mpr (valPolyMax_ne_zero v hq)
    have hrest_lt : v (∑ x ∈ (Finset.antidiagonal (i0 + j0)).erase (i0, j0),
        p.coeff x.1 * q.coeff x.2) < valPolyMax v p * valPolyMax v q := by
      have hsup : v (∑ x ∈ (Finset.antidiagonal (i0 + j0)).erase (i0, j0), p.coeff x.1 * q.coeff x.2) ≤
          ((Finset.antidiagonal (i0 + j0)).erase (i0, j0)).sup (fun x => v (p.coeff x.1 * q.coeff x.2)) :=
        v.map_sum_le fun x hx => Finset.le_sup (f := fun x => v (p.coeff x.1 * q.coeff x.2)) hx
      refine hsup.trans_lt ?_
      rw [Finset.sup_lt_iff (mul_pos hposP hposQ)]
      intro x hx
      have hne : x ≠ (i0, j0) := (Finset.mem_erase.mp hx).1
      have hsum : x.1 + x.2 = i0 + j0 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rw [map_mul]
      by_cases hlt1 : x.1 < i0
      · exact (mul_le_mul_of_nonneg_left (val_coeff_le_valPolyMax v q x.2) zero_le).trans_lt
          (mul_lt_mul_of_pos_right (hi0_lt x.1 hlt1) hposQ)
      · have hlt2 : x.2 < j0 := by
          rcases x with ⟨a, b⟩
          have : a ≠ i0 ∨ b ≠ j0 := by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
          dsimp at hsum hlt1 ⊢; omega
        exact (mul_le_mul_of_nonneg_right (val_coeff_le_valPolyMax v p x.1) zero_le).trans_lt
          (mul_lt_mul_of_pos_left (hj0_lt x.2 hlt2) hposP)
    have hmain : v (p.coeff i0 * q.coeff j0) = valPolyMax v p * valPolyMax v q := by rw [map_mul, hi0, hj0]
    have heq : v ((p * q).coeff (i0 + j0)) = valPolyMax v p * valPolyMax v q := by
      rw [hsplit, v.map_add_eq_of_lt_left (hmain ▸ hrest_lt), hmain]
    rw [← heq]; exact val_coeff_le_valPolyMax v (p * q) (i0 + j0)

/-- The Gauss valuation on `Polynomial K` extending `v : Valuation K ℤᵐ⁰`. -/
def gaussPolyVal {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) : Valuation (Polynomial K) ℤᵐ⁰ where
  toFun := valPolyMax v
  map_zero' := by simp [valPolyMax]
  map_one' := by rw [show (1 : Polynomial K) = Polynomial.C 1 from Polynomial.C_1.symm, valPolyMax_C, map_one]
  map_mul' := valPolyMax_mul v
  map_add_le_max' := valPolyMax_add_le v

/-- The Gauss valuation on `RatFunc K` extending `v : Valuation K ℤᵐ⁰`. -/
def gaussVal {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) : Valuation (RatFunc K) ℤᵐ⁰ :=
  (gaussPolyVal v).extendToLocalization
    (fun s hs => by
      change valPolyMax v s ≠ 0
      exact valPolyMax_ne_zero v (mem_nonZeroDivisors_iff_ne_zero.mp hs))
    (RatFunc K)

lemma gaussVal_algebraMap {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (p : Polynomial K) :
    gaussVal v (algebraMap (Polynomial K) (RatFunc K) p) = valPolyMax v p := by
  exact Valuation.extendToLocalization_apply_map_apply _ _ _ p

lemma gaussVal_C {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (c : K) :
    gaussVal v (RatFunc.C c) = v c := by
  rw [← RatFunc.algebraMap_C, gaussVal_algebraMap, valPolyMax_C]

lemma gaussVal_surj {K : Type*} [Field K] {v : Valuation K ℤᵐ⁰} (hsurj : Function.Surjective v) :
    Function.Surjective (gaussVal v) := fun γ => by
  obtain ⟨c, rfl⟩ := hsurj γ
  exact ⟨RatFunc.C c, gaussVal_C v c⟩

/-- An irreducible polynomial `P : Polynomial K` remains irreducible after base change along
`RatFunc.C : K →+* RatFunc K`. -/
theorem irreducible_map_ratFunc {K : Type*} [Field K] {P : Polynomial K} (hP : Irreducible P) :
    Irreducible (P.map (algebraMap K (RatFunc K))) := by
  let c := P.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP.ne_zero
  let Pm : Polynomial K := P * Polynomial.C c⁻¹
  have hPm_mon : Pm.Monic := Polynomial.monic_mul_leadingCoeff_inv hP.ne_zero
  have hPm_assoc : Associated Pm P := by
    dsimp only [Pm]; rw [mul_comm]; exact associated_C_mul_self (inv_ne_zero hc) P
  have hPm_irr : Irreducible Pm := hPm_assoc.irreducible_iff.mpr hP
  -- Show `Pm.map Polynomial.C : Polynomial (Polynomial K)` is monic and irreducible in `(Polynomial K)[X]`!
  let Q : Polynomial (Polynomial K) := Pm.map Polynomial.C
  have hQ_mon : Q.Monic := hPm_mon.map Polynomial.C
  have hQ_irr : Irreducible Q := by
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective] at h0
      have h1 : Pm = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm_mon h0
      exact hPm_irr.not_isUnit (h1 ▸ isUnit_one)
    · -- Compare `T`-degree (`sup_i (coeff i).natDegree`): since `Q` has `T`-degree `0`, both `a` and `b`
      -- have all coefficients of degree `0` in `T`, i.e., `a, b` come from `Polynomial K`!
      have ha_ne : a ≠ 0 := fun h0 => hQ_mon.ne_zero (by rw [hab, h0, zero_mul])
      have hb_ne : b ≠ 0 := fun h0 => hQ_mon.ne_zero (by rw [hab, h0, mul_zero])
      have hdegT_zero : ∀ f g : Polynomial (Polynomial K), f ≠ 0 → g ≠ 0 →
          (∀ i, ((f * g).coeff i).natDegree = 0) →
          (∀ i, (f.coeff i).natDegree = 0) ∧ (∀ i, (g.coeff i).natDegree = 0) := by
        intro f g hf hg hfg
        -- Use `tDeg p = p.support.sup (fun i => (p.coeff i).natDegree)`, additive under multiplication!
        -- Wait: simpler! Let `v_inf := RatFunc.inftyValuation K` or just compare the largest index `i0, j0`
        -- attaining `max_i (f.coeff i).natDegree` and `max_j (g.coeff j).natDegree`!
        obtain ⟨i0, _, hi0_max⟩ := Finset.exists_mem_eq_sup' (Polynomial.support_nonempty.mpr hf)
          (fun i => (f.coeff i).natDegree)
        obtain ⟨j0, _, hj0_max⟩ := Finset.exists_mem_eq_sup' (Polynomial.support_nonempty.mpr hg)
          (fun j => (g.coeff j).natDegree)
        set df := f.support.sup (fun i => (f.coeff i).natDegree)
        set dg := g.support.sup (fun j => (g.coeff j).natDegree)
        have hexF : ∃ i, f.coeff i ≠ 0 ∧ (f.coeff i).natDegree = df := by
          refine ⟨i0, Polynomial.mem_support_iff.mp (by assumption), ?_⟩
          dsimp only [df]
          rw [← Finset.sup'_eq_sup (Polynomial.support_nonempty.mpr hf)]; exact hi0_max.symm
        have hexG : ∃ j, g.coeff j ≠ 0 ∧ (g.coeff j).natDegree = dg := by
          refine ⟨j0, Polynomial.mem_support_iff.mp (by assumption), ?_⟩
          dsimp only [dg]
          rw [← Finset.sup'_eq_sup (Polynomial.support_nonempty.mpr hg)]; exact hj0_max.symm
        classical
        let i1 := Nat.find hexF
        let j1 := Nat.find hexG
        have ⟨hi1_ne, hi1_d⟩ := Nat.find_spec hexF
        have ⟨hj1_ne, hj1_d⟩ := Nat.find_spec hexG
        have hcoeff_le_F : ∀ i, (f.coeff i).natDegree ≤ df := fun i => by
          by_cases hi : i ∈ f.support
          · exact Finset.le_sup (f := fun k => (f.coeff k).natDegree) hi
          · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.natDegree_zero]; exact Nat.zero_le _
        have hcoeff_le_G : ∀ j, (g.coeff j).natDegree ≤ dg := fun j => by
          by_cases hj : j ∈ g.support
          · exact Finset.le_sup (f := fun k => (g.coeff k).natDegree) hj
          · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.natDegree_zero]; exact Nat.zero_le _
        have hlt_F : ∀ i < i1, (f.coeff i).natDegree < df ∨ f.coeff i = 0 := fun i hi => by
          by_cases h0 : f.coeff i = 0
          · exact Or.inr h0
          · left; exact lt_of_le_of_ne (hcoeff_le_F i) fun heq => Nat.find_min hexF hi ⟨h0, heq⟩
        have hlt_G : ∀ j < j1, (g.coeff j).natDegree < dg ∨ g.coeff j = 0 := fun j hj => by
          by_cases h0 : g.coeff j = 0
          · exact Or.inr h0
          · left; exact lt_of_le_of_ne (hcoeff_le_G j) fun heq => Nat.find_min hexG hj ⟨h0, heq⟩
        have hsum_deg : ((f * g).coeff (i1 + j1)).natDegree = df + dg := by
          have hmem : (i1, j1) ∈ Finset.antidiagonal (i1 + j1) := Finset.mem_antidiagonal.mpr rfl
          have hsp : (f * g).coeff (i1 + j1) =
              f.coeff i1 * g.coeff j1 +
                ∑ x ∈ (Finset.antidiagonal (i1 + j1)).erase (i1, j1), f.coeff x.1 * g.coeff x.2 := by
            rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
          have hmain_deg : (f.coeff i1 * g.coeff j1).natDegree = df + dg := by
            rw [Polynomial.natDegree_mul hi1_ne hj1_ne, hi1_d, hj1_d]
          have hmain_ne : f.coeff i1 * g.coeff j1 ≠ 0 := mul_ne_zero hi1_ne hj1_ne
          have hrest_lt : ∀ x ∈ (Finset.antidiagonal (i1 + j1)).erase (i1, j1),
              (f.coeff x.1 * g.coeff x.2).degree < (f.coeff i1 * g.coeff j1).degree := by
            intro x hx
            rw [Polynomial.degree_eq_natDegree hmain_ne, hmain_deg]
            by_cases h0 : f.coeff x.1 * g.coeff x.2 = 0
            · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt,
                Polynomial.natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
              have hne : x ≠ (i1, j1) := (Finset.mem_erase.mp hx).1
              have hadd : x.1 + x.2 = i1 + j1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
              by_cases hx1 : x.1 < i1
              · have h1 := (hlt_F x.1 hx1).resolve_right (left_ne_zero_of_mul h0)
                have h2 := hcoeff_le_G x.2; omega
              · have hx2 : x.2 < j1 := by
                  rcases x with ⟨u, w⟩
                  have : u ≠ i1 ∨ w ≠ j1 := by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
                  dsimp at hadd hx1 ⊢; omega
                have h1 := hcoeff_le_F x.1
                have h2 := (hlt_G x.2 hx2).resolve_right (right_ne_zero_of_mul h0); omega
          have hsum_lt : (∑ x ∈ (Finset.antidiagonal (i1 + j1)).erase (i1, j1), f.coeff x.1 * g.coeff x.2).degree <
              (f.coeff i1 * g.coeff j1).degree := by
            refine (Polynomial.degree_sum_le _ _).trans_lt ?_
            rw [Finset.sup_lt_iff (by rw [Polynomial.degree_eq_natDegree hmain_ne]; exact WithBot.bot_lt_coe _)]
            exact hrest_lt
          have hdeg_eq := Polynomial.degree_add_eq_left_of_degree_lt hsum_lt
          rw [← hsp] at hdeg_eq
          have hne_lhs : (f * g).coeff (i1 + j1) ≠ 0 := fun h0 => by
            rw [h0, Polynomial.degree_zero] at hdeg_eq
            rw [Polynomial.degree_eq_natDegree hmain_ne] at hdeg_eq
            exact WithBot.bot_ne_coe hdeg_eq
          rw [Polynomial.degree_eq_natDegree hne_lhs, Polynomial.degree_eq_natDegree hmain_ne] at hdeg_eq
          exact (WithBot.coe_inj.mp hdeg_eq).trans hmain_deg
        have hfg0 := hfg (i1 + j1)
        have hdf0 : df = 0 := by omega
        have hdg0 : dg = 0 := by omega
        exact ⟨fun i => Nat.eq_zero_of_le_zero (hdf0 ▸ hcoeff_le_F i),
          fun j => Nat.eq_zero_of_le_zero (hdg0 ▸ hcoeff_le_G j)⟩
      have hQ_deg0 : ∀ i, ((a * b).coeff i).natDegree = 0 := fun i => by
        rw [← hab]; dsimp only [Q]; rw [Polynomial.coeff_map, Polynomial.natDegree_C]
      obtain ⟨ha0, hb0⟩ := hdegT_zero a b ha_ne hb_ne hQ_deg0
      let aK : Polynomial K := a.map (Polynomial.evalRingHom 0)
      let bK : Polynomial K := b.map (Polynomial.evalRingHom 0)
      have ha_eq : a = aK.map Polynomial.C := by
        ext i; rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
        have hc := Polynomial.eq_C_of_natDegree_eq_zero (ha0 i)
        conv_lhs => rw [hc]
        conv_rhs => rw [hc]
        rw [Polynomial.eval_C]
      have hb_eq : b = bK.map Polynomial.C := by
        ext i; rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
        have hc := Polynomial.eq_C_of_natDegree_eq_zero (hb0 i)
        conv_lhs => rw [hc]
        conv_rhs => rw [hc]
        rw [Polynomial.eval_C]
      have hPm_eq : Pm = aK * bK := by
        apply Polynomial.map_injective Polynomial.C Polynomial.C_injective
        conv_rhs => rw [Polynomial.map_mul, ← ha_eq, ← hb_eq]
        exact hab
      rcases hPm_irr.isUnit_or_isUnit hPm_eq with hua | hub
      · left; rw [ha_eq]; exact hua.map (Polynomial.mapRingHom Polynomial.C)
      · right; rw [hb_eq]; exact hub.map (Polynomial.mapRingHom Polynomial.C)
  have hPm_rf : Irreducible (Pm.map (algebraMap K (RatFunc K))) := by
    have h1 := (hQ_mon.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hQ_irr
    have hcomp : Q.map (algebraMap (Polynomial K) (RatFunc K)) = Pm.map (algebraMap K (RatFunc K)) := by
      dsimp only [Q]; rw [Polynomial.map_map]
      rfl
    exact hcomp ▸ h1
  have hassoc_map : Associated (Pm.map (algebraMap K (RatFunc K))) (P.map (algebraMap K (RatFunc K))) := by
    obtain ⟨u, hu⟩ := hPm_assoc
    exact ⟨Units.map (Polynomial.mapRingHom (algebraMap K (RatFunc K))).toMonoidHom u, by
      simpa using congrArg (Polynomial.map (algebraMap K (RatFunc K))) hu⟩
  exact hassoc_map.irreducible_iff.mp hPm_rf

/-- Exact invariance of `IsGoodAt` under passing from `(K, w)` to `(RatFunc K, w_ext)` whenever
`w_ext.val (RatFunc.C x) = w.val x` for all `x : K`. -/
theorem isGoodAt_iff_map_ratFunc {F K F' : Type} [Field F] [Field K] [Field F']
    [Algebra F K] [Algebra F' (RatFunc K)]
    (w : Place F K) (w' : Place F' (RatFunc K))
    (hagree : ∀ x : K, w'.val (algebraMap K (RatFunc K) x) = w.val x)
    (a : K) {F_poly : Polynomial K} (hF : F_poly ≠ 0) (g : ℕ) :
    IsGoodAt w a F_poly g ↔
      IsGoodAt w' (algebraMap K (RatFunc K) a) (F_poly.map (algebraMap K (RatFunc K))) g := by
  classical
  let ι : K →+* RatFunc K := algebraMap K (RatFunc K)
  have hpm_eq : ∀ P : Polynomial K, polyMaxVal w' (P.map ι) = polyMaxVal w P := fun P => by
    apply le_antisymm
    · rw [polyMaxVal_le_iff]; intro i
      rw [Polynomial.coeff_map, hagree]; exact val_coeff_le_polyMaxVal w P i
    · rw [polyMaxVal_le_iff]; intro i
      rw [← hagree, ← Polynomial.coeff_map (f := ι)]; exact val_coeff_le_polyMaxVal w' (P.map ι) i
  constructor
  · rintro ⟨P, hPirr, hPdvd, hPlt⟩
    refine ⟨P.map ι, irreducible_map_ratFunc hPirr, ?_, ?_⟩
    · obtain ⟨Q, hQ⟩ := hPdvd
      exact ⟨Q.map ι, by rw [hQ, Polynomial.map_mul, Polynomial.map_pow]⟩
    · rw [hpm_eq P, Polynomial.eval_map_apply, hagree]; exact hPlt
  · rintro ⟨P', hP'irr, hP'dvd, hP'lt⟩
    -- Factor `F_poly = C c * ∏ R^{m_R}` in `K[X]`: since each `R.map ι` is irreducible in `(RatFunc K)[X]`,
    -- `P'` must be associated to `R.map ι` for some `R ∈ facs` with `g + 1 ≤ mult R`!
    obtain ⟨c, facs, mult, hc_ne, hfac_props, hF_eq, _⟩ := factor_poly_monic_irred hF
    have hFmap : F_poly.map ι = Polynomial.C (ι c) * ∏ R ∈ facs, (R.map ι) ^ mult R := by
      rw [hF_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
      congr 1; refine Finset.prod_congr rfl fun R _ => Polynomial.map_pow ι (mult R)
    have hP'_dvd_prod : P' ∣ ∏ R ∈ facs, (R.map ι) ^ mult R := by
      have h1 : P' ∣ F_poly.map ι := (dvd_pow_self P' (by omega : g + 1 ≠ 0)).trans hP'dvd
      rw [hFmap] at h1
      exact (hP'irr.prime.dvd_or_dvd h1).resolve_left fun hC =>
        hP'irr.not_isUnit (isUnit_of_dvd_unit hC (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ((map_ne_zero ι).mpr hc_ne))))
    obtain ⟨R, hR, hPR⟩ := hP'irr.prime.exists_mem_finset_dvd hP'_dvd_prod
    have hPR1 : P' ∣ R.map ι := hP'irr.prime.dvd_of_dvd_pow hPR
    have hRmap_irr : Irreducible (R.map ι) := irreducible_map_ratFunc (hfac_props R hR).2.1
    have hassoc : Associated P' (R.map ι) := associated_of_irreducible_dvd hP'irr hRmap_irr hPR1
    have hRmap_dvd : (R.map ι) ^ (g + 1) ∣ F_poly.map ι :=
      (associated_pow hassoc (g + 1)).dvd_iff_dvd_left.mp hP'dvd
    -- Since `R.map ι` is coprime to every other `Q.map ι` (`Q ∈ facs.erase R`), `g + 1 ≤ mult R`!
    have hmult_ge : g + 1 ≤ mult R := by
      have hcop : IsCoprime ((R.map ι) ^ (g + 1))
          (Polynomial.C (ι c) * ∏ Q ∈ facs.erase R, (Q.map ι) ^ mult Q) := by
        refine IsCoprime.pow_left (IsCoprime.mul_right ?_ (IsCoprime.prod_right fun Q hQ => IsCoprime.pow_right ?_))
        · exact ⟨0, Polynomial.C (ι c)⁻¹, by
            rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ ((map_ne_zero ι).mpr hc_ne), map_one]⟩
        · have hQmem := (Finset.mem_erase.mp hQ).2
          have hne := (Finset.mem_erase.mp hQ).1
          exact hRmap_irr.coprime_iff_not_dvd.mpr fun hdvd => hne <| by
            have hQmap_irr := irreducible_map_ratFunc (hfac_props Q hQmem).2.1
            have hass := associated_of_irreducible_dvd hRmap_irr hQmap_irr hdvd
            have heq_map := Polynomial.eq_of_monic_of_associated ((hfac_props R hR).1.map ι)
              ((hfac_props Q hQmem).1.map ι) hass
            exact (Polynomial.map_injective ι ι.injective heq_map).symm
      have hrew : F_poly.map ι = (Polynomial.C (ι c) * ∏ Q ∈ facs.erase R, (Q.map ι) ^ mult Q) *
          (R.map ι) ^ mult R := by
        rw [hFmap, ← Finset.mul_prod_erase facs _ hR]; ring
      rw [hrew] at hRmap_dvd
      have hpow_dvd : (R.map ι) ^ (g + 1) ∣ (R.map ι) ^ mult R := hcop.dvd_of_dvd_mul_left hRmap_dvd
      by_contra hlt
      obtain ⟨t, ht⟩ := hpow_dvd
      have hRne := hRmap_irr.ne_zero
      have htne : t ≠ 0 := fun h0 => pow_ne_zero (mult R) hRne (by rw [ht, h0, mul_zero])
      have hdeg := congrArg Polynomial.natDegree ht
      rw [Polynomial.natDegree_mul (pow_ne_zero _ hRne) htne,
        Polynomial.natDegree_pow' (by rw [((hfac_props R hR).1.map ι).leadingCoeff, one_pow]; exact one_ne_zero),
        Polynomial.natDegree_pow' (by rw [((hfac_props R hR).1.map ι).leadingCoeff, one_pow]; exact one_ne_zero),
        Polynomial.natDegree_map_eq_of_injective ι.injective] at hdeg
      have hRdeg := (hfac_props R hR).2.2.1
      nlinarith
    -- Transport `w'.val (P'.eval (ι a)) < polyMaxVal w' P'` across unit `u` to `R`!
    obtain ⟨u, hu⟩ := hassoc
    have hu_deg0 : (u : Polynomial (RatFunc K)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    let uc : RatFunc K := (u : Polynomial (RatFunc K)).coeff 0
    have hu_eq : (u : Polynomial (RatFunc K)) = Polynomial.C uc := Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
    have huc_ne : uc ≠ 0 := fun h0 => u.ne_zero (by rw [hu_eq, h0, map_zero])
    have hRmap_lt : w'.val ((R.map ι).eval (ι a)) < polyMaxVal w' (R.map ι) := by
      rw [← hu, hu_eq, mul_comm, Polynomial.eval_mul, Polynomial.eval_C, map_mul, polyMaxVal_C_mul]
      exact mul_lt_mul_of_pos_left hP'lt (zero_lt_iff.mpr ((map_ne_zero w'.val).mpr huc_ne))
    rw [hpm_eq R, Polynomial.eval_map_apply, hagree] at hRmap_lt
    refine ⟨R, (hfac_props R hR).2.1, ?_, hRmap_lt⟩
    rw [hF_eq]
    exact ((pow_dvd_pow R hmult_ge).trans (Finset.dvd_prod_of_mem (fun Q => Q ^ mult Q) hR)).mul_left _

end

end Koala7000.Slice1D

