import ProximityPrize.SubmissionBinaryLower.P64Charging
import ArkLib.Data.Polynomial.ResultantDegree
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement

-- Source unit P64Incidence.lean
section UnitOfP64Incidence
set_option Elab.async false

-- merged module P64Resultant
section Merged_P64Resultant
set_option Elab.async false

/-!
# Lemma R (resultant) and the pair case of Lemma 3.1 (PROOF.md 2.5, 3.1)

Lemma R: if `R` is irreducible with `deg_Y R ≥ 1` and `G ≠ 0` is not divisible by `R`, the
slopes whose bad curves lie on both are roots of one nonzero polynomial of degree at most
`deg_Y G · d_R + deg_Y R · d_G`. The proof follows `dead_factor_card_le`
(`BCHKSInseparable.lean`, 63.99 submission) with `∂_X R` replaced by `G`: the `Y`-resultant is
nonzero by Gauss's lemma, a base point `X = x₁` keeps it nonzero, and every such slope is a root of
the specialised resultant. The helpers are copied from `BCHKSFactorPigeon.lean`,
`BCHKSConcreteGoodSpecialization.lean` and `BCHKSInseparable.lean`.

The pair case: `|(P)| ≤ (Σ h)(Σ d)`, by double counting over ordered pairs of distinct factors.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64Resultant

open Polynomial BCHKSSubstitutionVanish P64Charging

section Helpers

variable {F : Type} [Field F]

/-- Substitute `X = x₀` in `F[Z][X][Y]`, leaving `F[Z][Y]`. -/
noncomputable def triSpecializeX (Q : Polynomial (Polynomial (Polynomial F))) (x₀ : F) :
    Polynomial (Polynomial F) :=
  Polynomial.map (Polynomial.evalRingHom (Polynomial.C x₀)) Q

/-- Evaluate an `F[Z][Y]` polynomial at `(Y, Z) = (y, z)`. -/
noncomputable def biEval (H : Polynomial (Polynomial F)) (y z : F) : F :=
  Polynomial.eval y (Polynomial.map (Polynomial.evalRingHom z) H)

lemma eval_map_eval_eq_eval_eval_C (A : Polynomial (Polynomial F)) (x z : F) :
    Polynomial.eval x (Polynomial.map (Polynomial.evalRingHom z) A) =
      Polynomial.eval z (Polynomial.eval (Polynomial.C x) A) := by
  induction A using Polynomial.induction_on' with
  | add A B hA hB => simp [hA, hB]
  | monomial n a => simp [Polynomial.map_monomial, Polynomial.eval_monomial]

lemma eval_triEval_eq_biEval_triSpecializeX (Q : Polynomial (Polynomial (Polynomial F)))
    (P : Polynomial F) (x₀ z : F) :
    Polynomial.eval x₀ (triEval Q z P) =
      biEval (triSpecializeX Q x₀) (Polynomial.eval x₀ P) z := by
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR =>
      calc
        Polynomial.eval x₀ (triEval (Q + R) z P) =
            Polynomial.eval x₀ (triEval Q z P) +
              Polynomial.eval x₀ (triEval R z P) := by simp [triEval, specializeZ]
        _ = biEval (triSpecializeX Q x₀) (Polynomial.eval x₀ P) z +
              biEval (triSpecializeX R x₀) (Polynomial.eval x₀ P) z := by rw [hQ, hR]
        _ = biEval (triSpecializeX (Q + R) x₀) (Polynomial.eval x₀ P) z := by
              simp [triSpecializeX, biEval]
  | monomial n A =>
      simp [triEval, specializeZ, triSpecializeX, biEval, Polynomial.map_monomial,
        Polynomial.eval_monomial, eval_map_eval_eq_eval_eval_C]

/-- Evaluating the middle variable at a constant does not raise the `Z`-degree. -/
theorem natDegree_eval_C_le_of_coeff (c : Polynomial (Polynomial F)) (x : F) (D : ℕ)
    (h : ∀ a, (c.coeff a).natDegree ≤ D) : (c.eval (Polynomial.C x)).natDegree ≤ D := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a _
  rw [← Polynomial.C_pow]
  exact (Polynomial.natDegree_mul_le).trans (by simpa using h a)

/-- Root counting restricted to the embedded constants. -/
theorem exists_base_point_avoiding [Fintype F] (p : Polynomial (RatFunc F)) (hne : p ≠ 0)
    (hdeg : p.natDegree < Fintype.card F) :
    ∃ x₀ : F, Polynomial.eval (algebraMap F (RatFunc F) x₀) p ≠ 0 := by
  by_contra hgood
  push Not at hgood
  exact hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    p (FaithfulSMul.algebraMap_injective F (RatFunc F)) hgood hdeg)

/-- Fixed-degree common-root vanishing of a padded resultant. -/
theorem fixed_resultant_eq_zero_of_common_root {P H : F[X]} {m n : ℕ} {y : F}
    (hPdeg : P.natDegree ≤ m) (hHdeg : H.natDegree ≤ n)
    (hsize : 0 < m + n) (hP : P.eval y = 0) (hH : H.eval y = 0) :
    Polynomial.resultant P H m n = 0 := by
  by_cases hne : P ≠ 0 ∨ H ≠ 0
  · have hstd : Polynomial.resultant P H = 0 := by
      rw [Polynomial.resultant_eq_zero_iff]
      refine ⟨hne, ?_⟩
      rintro ⟨a, b, hab⟩
      have heval := congrArg (fun q : F[X] => q.eval y) hab
      simp [Polynomial.eval_add, Polynomial.eval_mul, hP, hH] at heval
    have hm : P.natDegree + (m - P.natDegree) = m := Nat.add_sub_of_le hPdeg
    have hn : H.natDegree + (n - H.natDegree) = n := Nat.add_sub_of_le hHdeg
    rw [← hm, ← hn, Polynomial.resultant_add_left_deg]
    · rw [Polynomial.resultant_add_right_deg]
      · simp [hstd]
      · exact le_rfl
    · exact le_rfl
  · push Not at hne
    rcases hne with ⟨rfl, rfl⟩
    rcases m with _ | m <;> rcases n with _ | n <;> simp_all

end Helpers

section LemmaR

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **Lemma R.** -/
theorem card_common_le (R G : Polynomial (Polynomial (Polynomial F)))
    (hirr : Irreducible R) (hpos : 0 < R.natDegree) (hndvd : ¬ R ∣ G)
    (DZR DZG DX : ℕ)
    (hZR : ∀ j a, ((R.coeff j).coeff a).natDegree ≤ DZR)
    (hZG : ∀ j a, ((G.coeff j).coeff a).natDegree ≤ DZG)
    (hXR : ∀ j, (R.coeff j).natDegree ≤ DX) (hXG : ∀ j, (G.coeff j).natDegree ≤ DX)
    (hF : (G.natDegree + R.natDegree) * DX < Fintype.card F)
    (S : Finset F) (P : F → Polynomial F)
    (hvan : ∀ z ∈ S, triEval R z (P z) = 0 ∧ triEval G z (P z) = 0) :
    S.card ≤ G.natDegree * DZR + R.natDegree * DZG := by
  classical
  let m := R.natDegree
  let n := G.natDegree
  have hprim : R.IsPrimitive := hirr.isPrimitive (by omega)
  let A := Polynomial (Polynomial F)
  let K := FractionRing A
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  let RK : K[X] := R.map (algebraMap A K)
  let GK : K[X] := G.map (algebraMap A K)
  have hirrK : Irreducible RK := hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
  have hnotK : ¬ RK ∣ GK := fun h => hndvd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop : IsCoprime RK GK := by
    by_contra hnot
    exact hnotK ((hirrK.dvd_iff_not_isCoprime).2 hnot)
  have hresK : RK.resultant GK ≠ 0 := Polynomial.resultant_ne_zero RK GK hcop
  have hRKdeg : RK.natDegree = m := Polynomial.natDegree_map_eq_of_injective hinj R
  have hGKdeg : GK.natDegree = n := Polynomial.natDegree_map_eq_of_injective hinj G
  have hRes : Polynomial.resultant R G m n ≠ 0 := by
    intro hz
    apply hresK
    have hmap := Polynomial.resultant_map_map R G m n (algebraMap A K)
    rw [hz, map_zero] at hmap
    change RK.resultant GK RK.natDegree GK.natDegree = 0
    rw [hRKdeg, hGKdeg]
    exact hmap
  have hResdeg : (Polynomial.resultant R G m n).natDegree ≤ n * DX + m * DX :=
    Polynomial.natDegree_resultant_le_of_coeff_natDegree_le R G m n DX DX hXR hXG
  let g : Polynomial F →+* RatFunc F := algebraMap _ _
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have hpne : (Polynomial.resultant R G m n).map g ≠ 0 := (Polynomial.map_ne_zero_iff hg).mpr hRes
  have hpdeg : ((Polynomial.resultant R G m n).map g).natDegree < Fintype.card F := by
    rw [Polynomial.natDegree_map_eq_of_injective hg]
    calc _ ≤ n * DX + m * DX := hResdeg
      _ = (n + m) * DX := by ring
      _ < _ := hF
  obtain ⟨x₁, hx₁⟩ := exists_base_point_avoiding _ hpne hpdeg
  let Res₁ : Polynomial F := (Polynomial.resultant R G m n).eval (Polynomial.C x₁)
  have hRes₁ : Res₁ ≠ 0 := by
    intro hz
    apply hx₁
    rw [← Polynomial.eval₂_eq_eval_map]
    have heq : g (Polynomial.C x₁) = algebraMap F (RatFunc F) x₁ := by simp [g]
    rw [← heq, Polynomial.eval₂_hom]
    change g Res₁ = 0
    rw [hz, map_zero]
  have hRes₁eq : Res₁ = Polynomial.resultant (triSpecializeX R x₁) (triSpecializeX G x₁) m n := by
    simp only [Res₁, triSpecializeX]
    rw [← Polynomial.coe_evalRingHom, ← Polynomial.resultant_map_map]
  have hZR' : ∀ j, ((triSpecializeX R x₁).coeff j).natDegree ≤ DZR := by
    intro j
    simp only [triSpecializeX, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact natDegree_eval_C_le_of_coeff _ x₁ DZR (hZR j)
  have hZG' : ∀ j, ((triSpecializeX G x₁).coeff j).natDegree ≤ DZG := by
    intro j
    simp only [triSpecializeX, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact natDegree_eval_C_le_of_coeff _ x₁ DZG (hZG j)
  have hRes₁deg : Res₁.natDegree ≤ n * DZR + m * DZG := by
    rw [hRes₁eq]
    exact Polynomial.natDegree_resultant_le_of_coeff_natDegree_le _ _ m n DZR DZG hZR' hZG'
  have hroot : ∀ z ∈ S, Res₁.eval z = 0 := by
    intro z hz
    rw [hRes₁eq, ← Polynomial.coe_evalRingHom, ← Polynomial.resultant_map_map]
    apply fixed_resultant_eq_zero_of_common_root (y := (P z).eval x₁)
    · exact Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
    · exact Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
    · omega
    · have h := eval_triEval_eq_biEval_triSpecializeX R (P z) x₁ z
      rw [(hvan z hz).1] at h
      simpa [biEval] using h.symm
    · have h := eval_triEval_eq_biEval_triSpecializeX G (P z) x₁ z
      rw [(hvan z hz).2] at h
      simpa [biEval] using h.symm
  calc S.card ≤ Res₁.roots.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hRes₁]
        exact hroot z hz
    _ ≤ Res₁.roots.card := Multiset.toFinset_card_le _
    _ ≤ Res₁.natDegree := Polynomial.card_roots' _
    _ ≤ n * DZR + m * DZG := hRes₁deg

end LemmaR

section Pairs

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [NormalizationMonoid F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

omit [Fintype F] in
/-- A `Y`-free factor through a bad curve puts the slope in `(Y0)`. -/
theorem specializeZ_eq_zero_of_natDegree_eq_zero (Q R : Tri) (hR : R ∈ factors Q)
    (h0 : R.natDegree = 0) (z : F) (P : F[X]) (hRz : triEval R z P = 0) :
    specializeZ Q z = 0 := by
  have hRC : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero h0
  have hspec : specializeZ R z = 0 := by
    have : triEval R z P = Polynomial.map (Polynomial.evalRingHom z) (R.coeff 0) := by
      rw [hRC]
      simp [triEval, specializeZ]
    rw [this] at hRz
    rw [hRC]
    simp [specializeZ, hRz]
  obtain ⟨c, hc⟩ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α := Tri)
    (Multiset.mem_toFinset.mp hR)
  rw [hc, ← specializeZHom_apply, map_mul, specializeZHom_apply, hspec, zero_mul]

omit [Fintype F] in
/-- Distinct normalized factors do not divide each other. -/
theorem not_dvd_of_ne (Q R G : Tri) (hR : R ∈ factors Q) (hG : G ∈ factors Q) (hne : R ≠ G) :
    ¬ R ∣ G := by
  intro hdvd
  have hR' := Multiset.mem_toFinset.mp hR
  have hG' := Multiset.mem_toFinset.mp hG
  have hRi := (UniqueFactorizationMonoid.prime_of_normalized_factor (α := Tri) R hR').irreducible
  have hGi := (UniqueFactorizationMonoid.prime_of_normalized_factor (α := Tri) G hG').irreducible
  have h := normalize_eq_normalize hdvd (hRi.dvd_symm hGi hdvd)
  rw [UniqueFactorizationMonoid.normalize_normalized_factor (α := Tri) R hR',
    UniqueFactorizationMonoid.normalize_normalized_factor (α := Tri) G hG'] at h
  exact hne h

omit [Fintype F] [DecidableEq F] [NormalizationMonoid F] in
lemma coeff_natDegree_le_yz (R : Tri) (j a : ℕ) :
    ((R.coeff j).coeff a).natDegree ≤ P64Caps.YZ.yzSupportDegree R 1 := by
  by_cases hj : R.coeff j = 0
  · simp [hj]
  · have h1 := P64Caps.YZ.coeffWeight_le_of_ne R 1 j hj
    have h2 := Polynomial.Bivariate.coeff_natDegree_le_degreeX (R.coeff j) a
    omega

omit [Fintype F] [DecidableEq F] [NormalizationMonoid F] in
lemma coeff_natDegree_le_weighted (R : Tri) (k j : ℕ) :
    (R.coeff j).natDegree ≤ P64Caps.Weighted.weightedSupportDegree R k := by
  by_cases hj : R.coeff j = 0
  · simp [hj]
  · have := P64Caps.Weighted.coeffWeight_le_of_ne R k j hj
    omega

/-- Slopes of `(P)` through the ordered pair `(R, G)`. -/
noncomputable def pairSet (Q : Tri) (S : Finset F) (P : F → F[X]) (e : Tri × Tri) : Finset F :=
  (casePair Q S P).filter fun z => triEval e.1 z (P z) = 0 ∧ triEval e.2 z (P z) = 0

/-- **Lemma 3.1, case (P).** `|(P)| ≤ (Σ h)(Σ d) ≤ deg_Y Q · d_Q`. -/
theorem card_casePair_le (Q : Tri) (hQ : Q ≠ 0) (k : ℕ)
    (hF : 2 * Q.natDegree * P64Caps.Weighted.weightedSupportDegree Q k < Fintype.card F)
    (S : Finset F) (P : F → F[X]) :
    (casePair Q S P).card ≤ Q.natDegree * P64Caps.YZ.yzSupportDegree Q 1 := by
  classical
  set s := factors Q
  set hR : Tri → ℕ := fun R => R.natDegree
  set dR : Tri → ℕ := fun R => P64Caps.YZ.yzSupportDegree R 1
  set wQ := P64Caps.Weighted.weightedSupportDegree Q k
  have hhle : ∀ R ∈ s, hR R ≤ Q.natDegree := fun R hR' =>
    (Finset.single_le_sum (f := hR) (fun _ _ => Nat.zero_le _) hR').trans (sum_natDegree_le Q hQ)
  have hwle : ∀ R ∈ s, P64Caps.Weighted.weightedSupportDegree R k ≤ wQ := fun R hR' =>
    (Finset.single_le_sum (f := fun R => P64Caps.Weighted.weightedSupportDegree R k)
      (fun _ _ => Nat.zero_le _) hR').trans (sum_weighted_le Q hQ k)
  -- each ordered pair
  have hpair : ∀ e ∈ s.offDiag, (pairSet Q S P e).card ≤ hR e.2 * dR e.1 + hR e.1 * dR e.2 := by
    rintro ⟨R, G⟩ he
    rw [Finset.mem_offDiag] at he
    obtain ⟨hRs, hGs, hne⟩ := he
    by_cases h0 : R.natDegree = 0
    · have : pairSet Q S P (R, G) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro z hz
        simp only [pairSet, casePair, Finset.mem_filter] at hz
        exact hz.1.2.1 (specializeZ_eq_zero_of_natDegree_eq_zero Q R hRs h0 z (P z) hz.2.1)
      simp [this]
    have hirr := (UniqueFactorizationMonoid.prime_of_normalized_factor (α := Tri) R
      (Multiset.mem_toFinset.mp hRs)).irreducible
    apply card_common_le R G hirr (by omega) (not_dvd_of_ne Q R G hRs hGs hne) _ _ wQ
      (coeff_natDegree_le_yz R) (coeff_natDegree_le_yz G)
      (fun j => (coeff_natDegree_le_weighted R k j).trans (hwle R hRs))
      (fun j => (coeff_natDegree_le_weighted G k j).trans (hwle G hGs))
    · have h1 := hhle R hRs
      have h2 := hhle G hGs
      calc (G.natDegree + R.natDegree) * wQ ≤ (2 * Q.natDegree) * wQ :=
            Nat.mul_le_mul_right _ (by simp only [hR] at h1 h2; omega)
        _ < _ := hF
    · intro z hz
      simp only [pairSet, Finset.mem_filter] at hz
      exact hz.2
  -- double counting
  have hdouble : 2 * (casePair Q S P).card ≤ ∑ e ∈ s.offDiag, (pairSet Q S P e).card := by
    have hcount : ∀ e ∈ s.offDiag, (pairSet Q S P e).card =
        ∑ z ∈ casePair Q S P,
          if triEval e.1 z (P z) = 0 ∧ triEval e.2 z (P z) = 0 then 1 else 0 := by
      intro e _
      rw [pairSet, Finset.card_filter]
    rw [Finset.sum_congr rfl hcount, Finset.sum_comm,
      show 2 * (casePair Q S P).card = ∑ z ∈ casePair Q S P, 2 by simp [mul_comm]]
    apply Finset.sum_le_sum
    intro z hz
    rw [← Finset.card_filter]
    have hz' := hz
    simp only [casePair, Finset.mem_filter] at hz'
    obtain ⟨_, _, R, hRs, G, hGs, hne, hR0, hG0⟩ := hz'
    have hsub : ({(R, G), (G, R)} : Finset (Tri × Tri)) ⊆
        s.offDiag.filter fun e => triEval e.1 z (P z) = 0 ∧ triEval e.2 z (P z) = 0 := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simp only [Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨hRs, hGs, hne⟩, hR0, hG0⟩
      · simp only [Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨hGs, hRs, Ne.symm hne⟩, hG0, hR0⟩
    have hcard : ({(R, G), (G, R)} : Finset (Tri × Tri)).card = 2 := by
      rw [Finset.card_pair]
      intro h
      exact hne (Prod.ext_iff.mp h).1
    rw [← hcard]
    exact Finset.card_le_card hsub
  -- symmetric sum
  have hsym : ∑ e ∈ s.offDiag, (hR e.2 * dR e.1 + hR e.1 * dR e.2) =
      2 * ∑ e ∈ s.offDiag, hR e.2 * dR e.1 := by
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    apply Finset.sum_nbij' Prod.swap Prod.swap
    · intro e he
      simp only [Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap] at he ⊢
      exact ⟨he.2.1, he.1, fun h => he.2.2 h.symm⟩
    · intro e he
      simp only [Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap] at he ⊢
      exact ⟨he.2.1, he.1, fun h => he.2.2 h.symm⟩
    · intro e _; rfl
    · intro e _; rfl
    · intro e _; rfl
  have hoff : ∑ e ∈ s.offDiag, hR e.2 * dR e.1 ≤ (∑ R ∈ s, hR R) * ∑ R ∈ s, dR R := by
    calc ∑ e ∈ s.offDiag, hR e.2 * dR e.1 ≤ ∑ e ∈ s ×ˢ s, hR e.2 * dR e.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
            rw [Finset.mem_offDiag] at he
            exact Finset.mem_product.mpr ⟨he.1, he.2.1⟩) (by simp)
      _ = (∑ R ∈ s, hR R) * ∑ R ∈ s, dR R := by
          rw [Finset.sum_product]
          simp only [← Finset.sum_mul, ← Finset.mul_sum]
  have hb := Finset.sum_le_sum hpair
  have hmul : (∑ R ∈ s, hR R) * ∑ R ∈ s, dR R ≤ Q.natDegree * P64Caps.YZ.yzSupportDegree Q 1 :=
    Nat.mul_le_mul (sum_natDegree_le Q hQ) (sum_yz_le Q hQ 1)
  rw [hsym] at hb
  omega

end Pairs

end P64Resultant
end ProximityPrize.SubmissionBinaryLower

end Merged_P64Resultant

-- merged module P64Incidence
section Merged_P64Incidence
set_option Elab.async false

/-!
# Incidences: Lemma O, Lemma U, Lemma AF(2) and inseparable factors (PROOF.md 2.5, 4.10)

Generic over a field `F`, points `ω : ι ↪ F` and lines `y i ∈ F[Z]` of degree at most one.
For a factor `R`, `g_i(Z) = R(x_i, y_i(Z), Z)` is `lineEval R (ω i) (y i)`; it vanishes exactly on
the lines on `R` (`0 < lineOrd`). Degrees in `Z` are bounded by `d = yzSupportDegree R 1`
(formal-plan.md section 5 item 4).

- Lemma O: `Σ_z |A_z \ Λ| ≤ (n - λ)·d`.
- Lemma AF(2): if `λ ≤ 208983`, at most `2d` bad slopes lie on `R`.
- Lemma U: a full line misses at most `d` agreement sets (with `A_z` the full agreement set).
- Section 4.10.2: if `∂_Y R = 0 ≠ ∂_X R`, at most `2h·d` bad slopes lie on `R`. The `X`-derivative
  helpers are copied from `BCHKSInseparable.lean` (63.99 submission).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64Incidence

open Polynomial BCHKSSubstitutionVanish P64LineOrder P64Resultant

section Line

variable {F : Type} [Field F]

/-- `R(x, y(Z), Z)`. -/
noncomputable def lineEval (G : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X]) :
    F[X] :=
  (triSpecializeX G x).eval y

lemma eval_lineEval (G : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X]) (z : F) :
    (lineEval G x y).eval z = biEval (triSpecializeX G x) (y.eval z) z := by
  unfold lineEval biEval
  rw [eval_map, ← coe_evalRingHom, ← Polynomial.eval₂_hom]

/-- A bad curve through the point `(x, y(z))` makes `g(z) = 0`. -/
lemma lineEval_eval_eq_zero (G : Polynomial (Polynomial (Polynomial F))) (x z : F) (y P : F[X])
    (h0 : triEval G z P = 0) (hmatch : P.eval x = y.eval z) : (lineEval G x y).eval z = 0 := by
  rw [eval_lineEval, ← hmatch, ← eval_triEval_eq_biEval_triSpecializeX, h0, eval_zero]

lemma lineEval_eq_coeff (G : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X]) :
    lineEval G x y = ((lineShift G x y).coeff 0).coeff 0 := by
  rw [lineShift_coeff_zero, coeff_zero_eq_eval_zero, eval_comp]
  simp [lineEval, evalXAt, triSpecializeX]

/-- `g_i = 0` exactly on the lines on `G`. -/
lemma lineEval_eq_zero_iff {G : Polynomial (Polynomial (Polynomial F))} (hG : G ≠ 0) (x : F)
    (y : F[X]) : lineEval G x y = 0 ↔ 0 < lineOrd G x y := by
  rw [lineEval_eq_coeff, ← Nat.one_le_iff_ne_zero.trans (Nat.pos_iff_ne_zero.symm),
    ← ordGE_iff hG]
  constructor
  · intro h a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    exact h
  · intro h
    exact h 0 0 (by omega)


end Line

section Counts

variable {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- The lines on `R`. -/
noncomputable def lam (ω : ι ↪ F) (y : ι → F[X]) (R : Polynomial (Polynomial (Polynomial F))) :
    Finset ι :=
  Finset.univ.filter fun i => 0 < lineOrd R (ω i) (y i)

/-- Incidence count from a bound on the parameter degree of each line evaluation. -/
theorem sum_card_sdiff_le_of_degree (ω : ι ↪ F) (y : ι → F[X])
    (R : Polynomial (Polynomial (Polynomial F))) (hR : R ≠ 0) (d : ℕ)
    (hdeg : ∀ i, (lineEval R (ω i) (y i)).natDegree ≤ d) (Vs : Finset F) (P : F → F[X])
    (Az : F → Finset ι) (h0 : ∀ z ∈ Vs, triEval R z (P z) = 0)
    (hmatch : ∀ z ∈ Vs, ∀ i ∈ Az z, (P z).eval (ω i) = (y i).eval z) :
    ∑ z ∈ Vs, (Az z \ lam ω y R).card ≤
      (Finset.univ \ lam ω y R).card * d := by
  classical
  have hdc : ∑ z ∈ Vs, (Az z \ lam ω y R).card =
      ∑ i ∈ Finset.univ \ lam ω y R, (Vs.filter fun z => i ∈ Az z).card := by
    have h1 : ∀ z, (Az z \ lam ω y R).card =
        ∑ i ∈ Finset.univ \ lam ω y R, if i ∈ Az z then 1 else 0 := by
      intro z
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp [and_comm]
    have h2 : ∀ i, (Vs.filter fun z => i ∈ Az z).card =
        ∑ z ∈ Vs, if i ∈ Az z then 1 else 0 := fun i => Finset.card_filter _ _
    simp only [h1, h2]
    exact Finset.sum_comm
  rw [hdc, ← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i hi
  have hg : lineEval R (ω i) (y i) ≠ 0 := by
    rw [Ne, lineEval_eq_zero_iff hR]
    simpa [lam] using hi
  calc (Vs.filter fun z => i ∈ Az z).card ≤ (lineEval R (ω i) (y i)).roots.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        rw [Finset.mem_filter] at hz
        rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
        exact lineEval_eval_eq_zero R (ω i) z (y i) (P z) (h0 z hz.1) (hmatch z hz.1 i hz.2)
    _ ≤ (lineEval R (ω i) (y i)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (lineEval R (ω i) (y i)).natDegree := card_roots' _
    _ ≤ _ := hdeg i



end Counts

section FullLine

variable {F : Type} [Field F] [DecidableEq F]

/-- A full line: `R(x, Y, Z) = r(Z)·(Y - y(Z))^h` with `r ≠ 0` of `Z`-degree at most `d`. -/
theorem evalXAt_eq_of_full {R : Polynomial (Polynomial (Polynomial F))} (hirr : Irreducible R)
    (hpos : 1 ≤ R.natDegree) (x : F) (y : F[X]) (hfull : lineOrd R x y = R.natDegree) :
    ∃ c : F[X], c ≠ 0 ∧ c.natDegree ≤ P64Caps.YZ.yzSupportDegree R 1 ∧
      evalXAt R x = C c * ((Polynomial.X : Polynomial (Polynomial F)) - C y) ^ R.natDegree := by
  have hR0 : R ≠ 0 := hirr.ne_zero
  have hE : evalXAt R x ≠ 0 := evalXAt_ne_zero_of_irreducible hirr hpos x
  set h := R.natDegree
  set E' := (evalXAt R x).comp ((Polynomial.X : Polynomial (Polynomial F)) + C y)
  have hord := (ordGE_iff hR0 x y h).mpr hfull.ge
  have hE'deg : E'.natDegree ≤ h := by
    simp only [E', natDegree_comp, natDegree_X_add_C, mul_one]
    exact natDegree_map_le
  have hE' : E' = C (E'.coeff h) * (Polynomial.X : Polynomial (Polynomial F)) ^ h := by
    refine Polynomial.ext_iff.2 fun b => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs with hb
    · rw [hb]
    · rcases Nat.lt_or_gt_of_ne hb with hlt | hgt
      · have := hord 0 b (by omega)
        rwa [lineShift_coeff_zero] at this
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hEeq : evalXAt R x = C (E'.coeff h) * ((Polynomial.X : Polynomial (Polynomial F)) - C y) ^ h := by
    have hinv : evalXAt R x = E'.comp ((Polynomial.X : Polynomial (Polynomial F)) - C y) := by
      simp only [E', comp_assoc]
      simp
    rw [hinv, hE']
    simp [mul_comp]
  refine ⟨E'.coeff h, ?_, ?_, hEeq⟩
  · intro h0
    apply hE
    rw [hEeq, h0]
    simp
  · have hc : E'.coeff h = (evalXAt R x).coeff h := by
      rw [hEeq, coeff_C_mul]
      have : (((Polynomial.X : Polynomial (Polynomial F)) - C y) ^ h).coeff h = 1 := by
        have hm : (((Polynomial.X : Polynomial (Polynomial F)) - C y) ^ h).Monic := (monic_X_sub_C y).pow h
        have hd : (((Polynomial.X : Polynomial (Polynomial F)) - C y) ^ h).natDegree = h := by
          rw [natDegree_pow, natDegree_X_sub_C, mul_one]
        have := hm.coeff_natDegree
        rwa [hd] at this
      rw [this, mul_one]
    rw [hc]
    simp only [evalXAt, coeff_map, coe_evalRingHom]
    calc ((R.coeff h).eval (C x)).natDegree ≤ Polynomial.Bivariate.degreeX (R.coeff h) :=
          natDegree_eval_C_le_of_coeff _ x _
            (fun a => Polynomial.Bivariate.coeff_natDegree_le_degreeX _ a)
      _ ≤ P64Caps.YZ.yzSupportDegree R 1 := by
          by_cases hj : R.coeff h = 0
          · simp [hj, Polynomial.Bivariate.degreeX]
          · have := P64Caps.YZ.coeffWeight_le_of_ne R 1 h hj
            omega

/-- **Lemma U.** A full line lies in every agreement set of a bad curve on `R`, except where
`r(z) = 0`: so it is missing from at most `d` full agreement sets. -/
theorem card_filter_not_mem_le_of_full {ι : Type} [DecidableEq ι] (ω : ι ↪ F) (y : ι → F[X])
    {R : Polynomial (Polynomial (Polynomial F))} (hirr : Irreducible R) (hpos : 1 ≤ R.natDegree)
    (i : ι) (hfull : lineOrd R (ω i) (y i) = R.natDegree) (Vs : Finset F) (P : F → F[X])
    (Az : F → Finset ι) (h0 : ∀ z ∈ Vs, triEval R z (P z) = 0)
    (hAz : ∀ z ∈ Vs, (P z).eval (ω i) = (y i).eval z → i ∈ Az z) :
    (Vs.filter fun z => i ∉ Az z).card ≤ P64Caps.YZ.yzSupportDegree R 1 := by
  classical
  obtain ⟨c, hc0, hcdeg, hEeq⟩ := evalXAt_eq_of_full hirr hpos (ω i) (y i) hfull
  calc (Vs.filter fun z => i ∉ Az z).card ≤ c.roots.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        rw [Finset.mem_filter] at hz
        rw [Multiset.mem_toFinset, mem_roots hc0, IsRoot.def]
        by_contra hcz
        apply hz.2
        apply hAz z hz.1
        have h1 := eval_triEval_eq_biEval_triSpecializeX R (P z) (ω i) z
        rw [h0 z hz.1, eval_zero] at h1
        have h2 : triSpecializeX R (ω i) = evalXAt R (ω i) := rfl
        rw [h2, hEeq] at h1
        simp only [biEval, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
          map_C, coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_sub, eval_X] at h1
        have := (mul_eq_zero.mp h1.symm).resolve_left hcz
        exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega)).mp this)
    _ ≤ c.roots.card := Multiset.toFinset_card_le _
    _ ≤ c.natDegree := card_roots' _
    _ ≤ _ := hcdeg

end FullLine

section DerivX

variable {A : Type*} [CommRing A]

/-- Differentiate every `Y`-coefficient in its own variable (the middle `X`). -/
noncomputable def dXPoly (f : Polynomial (Polynomial A)) : Polynomial (Polynomial A) :=
  ∑ j ∈ f.support, Polynomial.monomial j (Polynomial.derivative (f.coeff j))

@[simp] theorem coeff_dXPoly (f : Polynomial (Polynomial A)) (j : ℕ) :
    (dXPoly f).coeff j = Polynomial.derivative (f.coeff j) := by
  classical
  simp only [dXPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hj : j ∈ f.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd hj h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.derivative_zero]
    · intro b hb
      have : b ≠ j := fun h => hj (h ▸ hb)
      simp [this]

theorem natDegree_dXPoly_le (f : Polynomial (Polynomial A)) :
    (dXPoly f).natDegree ≤ f.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_dXPoly, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hj),
    Polynomial.derivative_zero]

theorem dXPoly_map {B : Type*} [CommRing B] (φ : A →+* B) (f : Polynomial (Polynomial A)) :
    (dXPoly f).map (Polynomial.mapRingHom φ) =
      dXPoly (f.map (Polynomial.mapRingHom φ)) := by
  refine Polynomial.ext_iff.2 fun j => ?_
  simp [Polynomial.coeff_map, Polynomial.derivative_map]

/-- Chain rule along an inseparable polynomial: if `∂f/∂Y = 0` then
`d/dX f(X, P(X)) = (∂f/∂X)(X, P(X))`. -/
theorem derivative_eval_of_derivative_eq_zero
    (f : Polynomial (Polynomial A)) (P : Polynomial A) (hf : f.derivative = 0) :
    Polynomial.derivative (f.eval P) = (dXPoly f).eval P := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self f.natDegree),
    Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (natDegree_dXPoly_le f)
      (Nat.lt_succ_self f.natDegree)),
    Polynomial.derivative_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.derivative_mul, coeff_dXPoly]
  have hzero : f.coeff j * Polynomial.derivative (P ^ j) = 0 := by
    cases j with
    | zero => simp
    | succ i =>
      have h := congrArg (fun g => g.coeff i) hf
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h
      rw [Polynomial.derivative_pow]
      calc f.coeff (i + 1) *
            (Polynomial.C ((↑(i + 1) : A)) * P ^ (i + 1 - 1) * Polynomial.derivative P) =
          (f.coeff (i + 1) * (↑i + 1)) * (P ^ (i + 1 - 1) * Polynomial.derivative P) := by
            rw [Polynomial.C_eq_natCast]
            push_cast
            ring
        _ = 0 := by rw [h, zero_mul]
  rw [hzero, add_zero]

end DerivX

section Dead

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem degreeX_dXPoly_lt (R : Polynomial (Polynomial (Polynomial F)))
    (hX : dXPoly R ≠ 0) :
    Polynomial.Bivariate.degreeX (dXPoly R) < Polynomial.Bivariate.degreeX R := by
  classical
  obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr hX
  have hlt : ∀ j ∈ (dXPoly R).support,
      ((dXPoly R).coeff j).natDegree < Polynomial.Bivariate.degreeX R := by
    intro j hj
    have hne : (dXPoly R).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    rw [coeff_dXPoly] at hne ⊢
    have hc : R.coeff j ≠ 0 := by
      intro hz
      rw [hz, Polynomial.derivative_zero] at hne
      exact hne rfl
    have hdeg : (R.coeff j).natDegree ≠ 0 := by
      intro hz
      apply hne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.derivative_C]
    have h1 := Polynomial.natDegree_derivative_lt hdeg
    have h2 : (R.coeff j).natDegree ≤ Polynomial.Bivariate.degreeX R := by
      unfold Polynomial.Bivariate.degreeX
      exact Finset.le_sup (f := fun n => (R.coeff n).natDegree)
        (Polynomial.mem_support_iff.mpr hc)
    omega
  have hpos : 0 < Polynomial.Bivariate.degreeX R := by
    have := hlt j₀ hj₀
    omega
  unfold Polynomial.Bivariate.degreeX
  exact (Finset.sup_lt_iff (by exact hpos)).mpr hlt

/-- An irreducible `R` does not divide its nonzero `X`-derivative. -/
theorem not_dvd_dXPoly (R : Polynomial (Polynomial (Polynomial F)))
    (hX : dXPoly R ≠ 0) : ¬ R ∣ dXPoly R := by
  rintro ⟨M, hM⟩
  have hR : R ≠ 0 := by
    rintro rfl
    simp at hM
    exact hX hM
  have hM0 : M ≠ 0 := by
    rintro rfl
    simp at hM
    exact hX hM
  have hdeg := Polynomial.Bivariate.degreeX_mul R M hR hM0
  rw [← hM] at hdeg
  have := degreeX_dXPoly_lt R hX
  omega


/-- **Section 4.10.2.** A factor with `∂_Y R = 0 ≠ ∂_X R` carries at most `2h·d` bad slopes. -/
theorem card_le_of_inseparable (R : Polynomial (Polynomial (Polynomial F)))
    (hirr : Irreducible R) (hpos : 0 < R.natDegree) (hY : R.derivative = 0)
    (hX : dXPoly R ≠ 0) (DX : ℕ) (hXcap : ∀ j, (R.coeff j).natDegree ≤ DX)
    (hF : 2 * R.natDegree * DX < Fintype.card F) (S : Finset F) (P : F → Polynomial F)
    (hvan : ∀ z ∈ S, triEval R z (P z) = 0) :
    S.card ≤ 2 * R.natDegree * P64Caps.YZ.yzSupportDegree R 1 := by
  classical
  have hvanD : ∀ z ∈ S, triEval (dXPoly R) z (P z) = 0 := by
    intro z hz
    have h0 := hvan z hz
    have hRz : (R.map (Polynomial.mapRingHom (Polynomial.evalRingHom z))).derivative = 0 := by
      rw [Polynomial.derivative_map, hY, Polynomial.map_zero]
    have hchain := derivative_eval_of_derivative_eq_zero
      (R.map (Polynomial.mapRingHom (Polynomial.evalRingHom z))) (P z) hRz
    rw [← dXPoly_map] at hchain
    unfold triEval specializeZ at h0 ⊢
    rw [← hchain, h0, Polynomial.derivative_zero]
  have hZR : ∀ j a, ((R.coeff j).coeff a).natDegree ≤ P64Caps.YZ.yzSupportDegree R 1 :=
    coeff_natDegree_le_yz R
  have hZD : ∀ j a, (((dXPoly R).coeff j).coeff a).natDegree ≤
      P64Caps.YZ.yzSupportDegree R 1 := by
    intro j a
    rw [coeff_dXPoly, Polynomial.coeff_derivative]
    calc ((R.coeff j).coeff (a + 1) * (↑a + 1)).natDegree ≤
          ((R.coeff j).coeff (a + 1)).natDegree + ((↑a + 1 : Polynomial F)).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ P64Caps.YZ.yzSupportDegree R 1 + 0 := by
        apply Nat.add_le_add (hZR j (a + 1))
        rw [show ((↑a + 1 : Polynomial F)) = Polynomial.C ((↑a + 1 : F)) by simp]
        simp
      _ = _ := by simp
  have hXD : ∀ j, ((dXPoly R).coeff j).natDegree ≤ DX := by
    intro j
    rw [coeff_dXPoly]
    exact (Polynomial.natDegree_derivative_le _).trans (by have := hXcap j; omega)
  have hnm := natDegree_dXPoly_le R
  have hcard := card_common_le R (dXPoly R) hirr hpos (not_dvd_dXPoly R hX) _ _ DX hZR hZD
    hXcap hXD (by nlinarith) S P (fun z hz => ⟨hvan z hz, hvanD z hz⟩)
  have := Nat.mul_le_mul_right (P64Caps.YZ.yzSupportDegree R 1) hnm
  nlinarith

end Dead

end P64Incidence
end ProximityPrize.SubmissionBinaryLower

end Merged_P64Incidence
end UnitOfP64Incidence

-- Source unit P64Light.lean
section UnitOfP64Light
set_option Elab.async false

-- merged module P64Shorten
section Merged_P64Shorten
set_option Elab.async false

/-!
# Lemma SH (shortening) and A2 (PROOF.md 2.6)

Bad slopes whose agreement sets contain a fixed set `Λ*` of `λ*` lines are MCA-bad slopes of a
shortened Reed-Solomon code on `L \ Λ*` of degree `D - λ*` at agreement `A - λ*`. ArkLib's weighted
Johnson exact correlated agreement (A2, `exists_weightedJohnson_line_exactCorrelatedPair`) bounds
them by `johnsonWeightedRefinedExceptionCount`. The two instances of PROOF.md (2.6) follow.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64Shorten

open Polynomial ReedSolomon ReedSolomon.HiddenDerivative

variable {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- A polynomial vanishing on the nodes of `s` is a multiple of the nodal polynomial. -/
lemma nodal_mul_divByMonic (s : Finset ι) (ω : ι ↪ F) (f : F[X])
    (hf : ∀ i ∈ s, f.eval (ω i) = 0) :
    Lagrange.nodal s ω * (f /ₘ Lagrange.nodal s ω) = f := by
  have hmon := Lagrange.nodal_monic (s := s) (v := ω)
  have hr : f %ₘ Lagrange.nodal s ω = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := s) (v := ω)
      (ω.injective.injOn)
    · rw [← Lagrange.degree_nodal (s := s) (v := ω)]
      exact degree_modByMonic_lt _ hmon
    · intro i hi
      have h := modByMonic_add_div f (Lagrange.nodal s ω)
      have he := congrArg (eval (ω i)) h
      rw [eval_add, eval_mul, Lagrange.eval_nodal_at_node hi, zero_mul, add_zero, hf i hi] at he
      exact he
  have h := modByMonic_add_div f (Lagrange.nodal s ω)
  rw [hr, zero_add] at h
  exact h

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
lemma natDegree_le_of_degree_lt_nat {p : F[X]} {c D : ℕ} (h : p.degree < c) (hc : c ≤ D + 1) :
    p.natDegree ≤ D := by
  by_cases hp : p = 0
  · simp [hp]
  · have := (natDegree_lt_iff_degree_lt hp).mpr h
    omega

/-- **Lemma SH with A2.** -/
theorem card_filter_subset_le (ω : ι ↪ F) (u₀ u₁ : ι → F) (Λs : Finset ι)
    (D A n' D' A' m B H : ℕ) (hn' : (Finset.univ \ Λs).card = n') (hD' : D' + Λs.card = D)
    (hA' : A' + Λs.card ≤ A)
    (hcert : IsJohnsonWeightedCertificate n' D' A' m B H) (hD1 : 1 ≤ D') (hDA : D' + 1 ≤ A')
    (hAn : A' ≤ n') (hB : B ≤ 2 * D' + 1)
    (Vs : Finset F) (P : F → F[X]) (Az : F → Finset ι)
    (hdeg : ∀ z ∈ Vs, (P z).natDegree ≤ D) (hAz : ∀ z ∈ Vs, A ≤ (Az z).card)
    (hag : ∀ z ∈ Vs, ∀ i ∈ Az z, (P z).eval (ω i) = u₀ i + z * u₁ i)
    (hbad : ∀ z ∈ Vs, ¬ ∃ p₀ p₁ : F[X], p₀.natDegree ≤ D ∧ p₁.natDegree ≤ D ∧
      ∀ i ∈ Az z, p₀.eval (ω i) = u₀ i ∧ p₁.eval (ω i) = u₁ i) :
    ((Vs.filter fun z => Λs ⊆ Az z).card : ℚ) ≤
      johnsonWeightedRefinedExceptionCount n' D' A' B H := by
  classical
  set Lc := Finset.univ \ Λs
  let e : Fin n' ≃ Lc := (Lc.equivFin.trans (finCongr hn')).symm
  let idx : Fin n' → ι := fun k => (e k).1
  have hidx_inj : Function.Injective idx := fun a b h => e.injective (Subtype.ext h)
  have hidx_mem : ∀ k, idx k ∉ Λs := fun k => by
    have := (e k).2
    simp only [Lc, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
    exact this
  have hidx_surj : ∀ i, i ∉ Λs → ∃ k, idx k = i := fun i hi =>
    ⟨e.symm ⟨i, by simp [Lc, hi]⟩, by simp [idx]⟩
  let dom : Fin n' ↪ F := ⟨fun k => ω (idx k), ω.injective.comp hidx_inj⟩
  let G := Lagrange.nodal Λs ω
  have hGmon : G.Monic := Lagrange.nodal_monic
  have hGdeg : G.natDegree = Λs.card := Lagrange.natDegree_nodal
  have hGne : ∀ i, i ∉ Λs → G.eval (ω i) ≠ 0 := by
    intro i hi
    rw [Lagrange.eval_nodal]
    exact Finset.prod_ne_zero_iff.mpr fun j hj h => hi (by
      have := ω.injective (sub_eq_zero.mp h)
      exact this ▸ hj)
  let p₀ := Lagrange.interpolate Λs ω u₀
  let p₁ := Lagrange.interpolate Λs ω u₁
  have hinj : Set.InjOn ω Λs := ω.injective.injOn
  have hp₀ : ∀ i ∈ Λs, p₀.eval (ω i) = u₀ i := fun i hi =>
    Lagrange.eval_interpolate_at_node u₀ hinj hi
  have hp₁ : ∀ i ∈ Λs, p₁.eval (ω i) = u₁ i := fun i hi =>
    Lagrange.eval_interpolate_at_node u₁ hinj hi
  have hp₀deg : p₀.degree < Λs.card := Lagrange.degree_interpolate_lt u₀ hinj
  have hp₁deg : p₁.degree < Λs.card := Lagrange.degree_interpolate_lt u₁ hinj
  let f : Fin n' → F := fun k => (u₀ (idx k) - p₀.eval (ω (idx k))) / G.eval (ω (idx k))
  let g : Fin n' → F := fun k => (u₁ (idx k) - p₁.eval (ω (idx k))) / G.eval (ω (idx k))
  obtain ⟨ex, hexcard, hex⟩ :=
    exists_weightedJohnson_line_exactCorrelatedPair dom f g hcert hD1 hDA hB
  refine le_trans ?_ hexcard
  have hsub : (Vs.filter fun z => Λs ⊆ Az z) ⊆ ex := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzV, hΛ⟩ := hz
    by_contra hzex
    let Δ : F[X] := P z - p₀ - C z * p₁
    have hΔ : ∀ i ∈ Λs, Δ.eval (ω i) = 0 := by
      intro i hi
      simp only [Δ, eval_sub, eval_mul, eval_C, hag z hzV i (hΛ hi), hp₀ i hi, hp₁ i hi]
      ring
    let v : F[X] := Δ /ₘ G
    have hGv : G * v = Δ := nodal_mul_divByMonic Λs ω Δ hΔ
    have hΔdeg : Δ.natDegree ≤ D := by
      have h0 : p₀.natDegree ≤ D :=
        natDegree_le_of_degree_lt_nat hp₀deg (by omega)
      have h1 : (C z * p₁).natDegree ≤ D := by
        exact (natDegree_C_mul_le z p₁).trans (natDegree_le_of_degree_lt_nat hp₁deg (by omega))
      simpa using natDegree_sub_le_of_le (natDegree_sub_le_of_le (hdeg z hzV) h0) h1
    have hvdeg : v.degree < (D' + 1 : ℕ) := by
      have : v.natDegree ≤ D' := by
        simp only [v]
        rw [natDegree_divByMonic _ hGmon, hGdeg]
        omega
      exact lt_of_le_of_lt (degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le this)
    have hveval : ∀ k, idx k ∈ Az z → v.eval (dom k) = f k + z * g k := by
      intro k hk
      have hG0 := hGne (idx k) (hidx_mem k)
      have h := congrArg (eval (ω (idx k))) hGv
      rw [eval_mul] at h
      have hΔx : Δ.eval (ω (idx k)) = (u₀ (idx k) - p₀.eval (ω (idx k))) +
          z * (u₁ (idx k) - p₁.eval (ω (idx k))) := by
        simp only [Δ, eval_sub, eval_mul, eval_C, hag z hzV _ hk]
        ring
      have hx : v.eval (ω (idx k)) = ((u₀ (idx k) - p₀.eval (ω (idx k))) +
          z * (u₁ (idx k) - p₁.eval (ω (idx k)))) / G.eval (ω (idx k)) := by
        rw [eq_div_iff hG0, mul_comm, h, hΔx]
      simp only [dom, Function.Embedding.coeFn_mk, f, g]
      rw [hx, add_div, mul_div_assoc]
    have hagree : A' ≤ (polynomialAgreementSet dom (fun k => f k + z * g k) v).card := by
      have hcardsd : A' ≤ (Az z \ Λs).card := by
        have := Finset.le_card_sdiff Λs (Az z)
        have := hAz z hzV
        omega
      calc A' ≤ (Az z \ Λs).card := hcardsd
        _ = ((Finset.univ.filter fun k => idx k ∈ Az z)).card := by
          symm
          apply Finset.card_bij (fun k _ => idx k)
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_sdiff.mpr ⟨hk, hidx_mem k⟩
          · intro a _ b _ h
            exact hidx_inj h
          · intro i hi
            rw [Finset.mem_sdiff] at hi
            obtain ⟨k, hk⟩ := hidx_surj i hi.2
            exact ⟨k, by simp [hk, hi.1], hk⟩
        _ ≤ _ := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [polynomialAgreementSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hveval k hk
    obtain ⟨pair, hq₀, hq₁, hveq, hagset⟩ := hex z hzex v hvdeg (by convert hagree)
    apply hbad z hzV
    refine ⟨p₀ + G * pair.1, p₁ + G * pair.2, ?_, ?_, ?_⟩
    · have h0 : p₀.natDegree ≤ D :=
        natDegree_le_of_degree_lt_nat hp₀deg (by omega)
      have h1 : pair.1.natDegree ≤ D' :=
        natDegree_le_of_degree_lt_nat hq₀ (by omega)
      refine natDegree_add_le_of_degree_le h0 ?_
      exact natDegree_mul_le.trans (by omega)
    · have h0 : p₁.natDegree ≤ D :=
        natDegree_le_of_degree_lt_nat hp₁deg (by omega)
      have h1 : pair.2.natDegree ≤ D' :=
        natDegree_le_of_degree_lt_nat hq₁ (by omega)
      refine natDegree_add_le_of_degree_le h0 ?_
      exact natDegree_mul_le.trans (by omega)
    · intro i hi
      by_cases hiΛ : i ∈ Λs
      · simp [eval_add, eval_mul, Lagrange.eval_nodal_at_node hiΛ, G, hp₀ i hiΛ, hp₁ i hiΛ]
      · obtain ⟨k, rfl⟩ := hidx_surj i hiΛ
        have hmem := Finset.ext_iff.mp hagset k
        simp only [polynomialAgreementSet, commonPolynomialAgreementSet, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem
        have hk := hmem.mp (by simpa using hveval k hi)
        have hG0 := hGne (idx k) (hidx_mem k)
        simp only [dom, Function.Embedding.coeFn_mk, f, g, Function.Embedding.trans_apply] at hk
        simp only [eval_add, eval_mul, hk.1, hk.2]
        constructor <;> field_simp <;> ring
  exact_mod_cast Finset.card_le_card hsub

/-! ### The two instances of PROOF.md (2.6) -/







end P64Shorten
end ProximityPrize.SubmissionBinaryLower

end Merged_P64Shorten

-- merged module P64Light
section Merged_P64Light
set_option Elab.async false

/-!
# Full lines: Lemma AF and Theorem Q2 (PROOF.md 4.4, 4.10.4)

`BadData` packages the facts about the bad slopes on a factor `R` used by the class bounds:
witnesses of degree at most `D` through the curve, full agreement sets of size at least `A`, and
badness of the pair on each agreement set.

- `card_le_of_full_subset`: `L` full lines in every agreement set but `d` per line, so
  `|Vs| ≤ L·d + |B(Λ*)|` (Theorem Q2(b), Corollary S3, Lemma AF(1)).
- `card_le_of_afLight`: Lemma AF(1), (2): at least 208984 full lines, or at most 208983 lines,
  gives `|Vs| ≤ 208984·d + 117013736431`.
- `not_dangerous_of_quadric`: Theorem Q2(a) in the form "fewer than 208984 full lines": a quadric
  then has no dangerous slope.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64Light

open Polynomial BCHKSSubstitutionVanish P64LineOrder P64Incidence P64Shorten P64Cofactor

variable {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- The line `Y = u0 i + Z·u1 i`. -/
noncomputable def lineOf (u₀ u₁ : ι → F) (i : ι) : F[X] :=
  (Polynomial.C (u₀ i) : F[X]) + Polynomial.X * Polynomial.C (u₁ i)








end P64Light
end ProximityPrize.SubmissionBinaryLower

end Merged_P64Light
end UnitOfP64Light
