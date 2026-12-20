import ProximityPrize.SubmissionLower.Jet4_HasseOrder
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertPurity
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Nakayama

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-!
# Length-Weighted Affine Bézout in Arbitrary Dimension and `𝔸⁵`

Proves the length-weighted affine Bézout theorem for any prime ideal `P ⊂ MvPolynomial (Fin n) k`
and any proper cut `Q ∉ P` (specialized to `GeoJets5` and `GeoJets5Alg`):
1. `cycleLength` & `cycleWeight`: local intersection multiplicity `length_{R_W}(R_W / J R_W)`.
2. `coefficient_budget_any`: Noetherian induction via associated primes (`I.colon {g}` + `I ⊔ span {g}`)
   comparing `∑ cycleWeight J W * (affineHilbertPolynomial W).coeff d ≤ (affineHilbertPolynomial J).coeff d`.
3. `bezout_proper_cut` & `bezout_proper_cut_5D`:
   `∑_{W ∈ minimalPrimes(P ⊔ span {Q})} cycleWeight(W) * affineDegree(W) ≤ affineDegree(P) * deg(Q)`.
4. `nakayama_local_length_ge` & `principalCut_cycleLength_ge`:
   local vanishing `algebraMap Q ∈ m_W ^ l` along a minimal prime `W` of `P ⊔ span {Q}` implies
   `l ≤ cycleLength (P ⊔ span {Q}) W` (works even at singular points via Nakayama on the 1D
   local domain `R_W / P R_W`).
5. `weighted_cut_of_local_order`, `weighted_cut_of_vanishesTo`, and `two_step_dichotomy`.
-/

namespace Koala6978.Jet4.AlgGeo

noncomputable section

open MvPolynomial Finset Filter
open Koala6978.Jet4
open scoped BigOperators

/-! ### Local Intersection Length (`cycleLength` / `cycleWeight`) -/

/-- Local intersection length `length_{R_P}(R_P / J R_P)` of an ideal `J` at a prime `P`. -/
def cycleLength {R : Type*} [CommRing R] (J P : Ideal R) [P.IsPrime] : ℕ∞ :=
  Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P)))

/-- Natural-number multiplicity `cycleWeight J P = (cycleLength J P).toNat` (0 if `P` is not prime). -/
def cycleWeight {R : Type*} [CommRing R] (J P : Ideal R) : ℕ := by
  classical
  exact if h : P.IsPrime then (@cycleLength R _ J P h).toNat else 0

section QuotientExact

variable {R : Type*} [CommRing R]

private def quotientMul (I : Ideal R) (g : R) :
    (R ⧸ I.colon {g}) →ₗ[R] (R ⧸ I) :=
  Submodule.liftQ (I.colon {g})
    ((Ideal.Quotient.mkₐ R I).toLinearMap.comp (LinearMap.mulLeft R g))
    (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      have hx' := Submodule.mem_colon_singleton.mp hx
      simpa [smul_eq_mul, mul_comm] using hx')

private theorem quotientMul_mk (I : Ideal R) (g x : R) :
    quotientMul I g (Ideal.Quotient.mk (I.colon {g}) x) = Ideal.Quotient.mk I (g * x) :=
  rfl

private theorem quotientMul_injective (I : Ideal R) (g : R) :
    Function.Injective (quotientMul I g) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [LinearMap.mem_ker, quotientMul_mk, Ideal.Quotient.eq_zero_iff_mem] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  exact hy

private theorem quotientMul_exact (I : Ideal R) (g : R) :
    Function.Exact (quotientMul I g)
      (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {g})) := by
  rw [LinearMap.exact_iff]
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker] at hy
    change Ideal.Quotient.mk (I ⊔ Ideal.span {g}) x = 0 at hy
    rw [Ideal.Quotient.eq_zero_iff_mem] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    refine ⟨Ideal.Quotient.mk (I.colon {g}) c, ?_⟩
    rw [quotientMul_mk, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, mul_comm]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker, quotientMul_mk]
    change Ideal.Quotient.mk (I ⊔ Ideal.span {g}) (g * x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self g))

private theorem colon_map_localization (I : Ideal R) (g : R)
    (T : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization T S] :
    (I.colon {g}).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon {algebraMap R S g} := by
  ext z
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq T z
  rw [Submodule.mem_colon_singleton, smul_eq_mul,
    mul_comm _ (algebraMap R S g), IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mk'_mem_map_algebraMap_iff, IsLocalization.mk'_mem_map_algebraMap_iff]
  simp only [Submodule.mem_colon_singleton, smul_eq_mul, mul_assoc, mul_comm g]

theorem cycleLength_step (I P : Ideal R) [P.IsPrime] (g : R) :
    cycleLength I P = cycleLength (I.colon {g}) P + cycleLength (I ⊔ Ideal.span {g}) P := by
  let L := Localization.AtPrime P
  let r := algebraMap R L
  let J := I.map r
  let a := r g
  have h := Module.length_eq_add_of_exact (quotientMul J a)
    (Submodule.factor (le_sup_left : J ≤ J ⊔ Ideal.span {a}))
    (quotientMul_injective J a) (Submodule.factor_surjective le_sup_left)
    (quotientMul_exact J a)
  change Module.length L (L ⧸ I.map r) =
    Module.length L (L ⧸ (I.colon {g}).map r) + Module.length L (L ⧸ (I ⊔ Ideal.span {g}).map r)
  rw [colon_map_localization I g P.primeCompl L, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  exact h

theorem cycleLength_eq_zero_of_not_le {I P : Ideal R} [P.IsPrime] (h : ¬ I ≤ P) :
    cycleLength I P = 0 := by
  let L := Localization.AtPrime P
  have htop : I.map (algebraMap R L) = ⊤ := by
    by_contra ht
    exact h (Set.disjoint_compl_left_iff_subset.mp
      ((IsLocalization.map_algebraMap_ne_top_iff_disjoint P.primeCompl L I).mp ht))
  change Module.length L (L ⧸ I.map (algebraMap R L)) = 0
  simp [htop, Module.length_eq_zero]

theorem cycleLength_self (P : Ideal R) [P.IsPrime] : cycleLength P P = 1 := by
  let L := Localization.AtPrime P
  change Module.length L (L ⧸ P.map (algebraMap R L)) = 1
  rw [Localization.AtPrime.map_eq_maximalIdeal]
  have h : IsSimpleModule L (L ⧸ IsLocalRing.maximalIdeal L) :=
    isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal L).1
  exact Module.length_eq_one _ _

theorem cycleLength_pos {I P : Ideal R} [P.IsPrime] (h : I ≤ P) :
    1 ≤ cycleLength I P := by
  let L := Localization.AtPrime P
  have htop : I.map (algebraMap R L) ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint P.primeCompl L I).mpr
      (Set.disjoint_compl_left_iff_subset.mpr h)
  have _ := Ideal.Quotient.nontrivial_iff.mpr htop
  exact Order.one_le_iff_ne_zero.mpr (Module.length_pos (R := L)).ne'

theorem exists_prime_colon [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ g : R, g ∉ I ∧ (I.colon {g}).IsPrime := by
  have _ := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨A, hA, _⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing
    R (1 : R ⧸ I) one_ne_zero
  obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.mp hA
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  have heq : A = I.colon {g} := by
    ext a
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk I a * Ideal.Quotient.mk I g = 0 ↔ a * g ∈ I
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [heq] at hp
  refine ⟨g, fun hg => hp.ne_top ?_, hp⟩
  simpa only [Submodule.colon_eq_top_iff_subset, Set.singleton_subset_iff, SetLike.mem_coe] using hg

end QuotientExact

/-! ### Hilbert Polynomial Additivity and Length-Weighted Bézout in Any Dimension -/

section AffineBezout

variable {n : ℕ} {k : Type*} [Field k]

private theorem hilbert_step_any (I : Ideal (MvPolynomial (Fin n) k))
    (g : MvPolynomial (Fin n) k) (N : ℕ) (hN : g.totalDegree ≤ N) :
    affineHilbertFunction (I ⊔ Ideal.span {g}) N +
      affineHilbertFunction (I.colon {g}) (N - g.totalDegree) ≤
    affineHilbertFunction I N := by
  let J := I ⊔ Ideal.span {g}
  let A := I.colon {g}
  let q := Ideal.Quotient.factorₐ k (show I ≤ J from le_sup_left)
  let cut : quotientDegreeLE I N →ₗ[k] quotientDegreeLE J N :=
    (q.toLinearMap.domRestrict _).codRestrict _ fun y => by
      obtain ⟨p, hp, hpy⟩ := mem_quotientDegreeLE.mp y.property
      change q y.val ∈ _
      rw [← hpy]
      exact mk_mem_quotientDegreeLE hp
  have hcut : Function.Surjective cut := by
    intro y
    obtain ⟨p, hp, hpy⟩ := mem_quotientDegreeLE.mp y.property
    exact ⟨⟨Ideal.Quotient.mk I p, mk_mem_quotientDegreeLE hp⟩, Subtype.ext hpy⟩
  let mul := (quotientMul I g).restrictScalars k
  let emb : quotientDegreeLE A (N - g.totalDegree) →ₗ[k] quotientDegreeLE I N :=
    (mul.domRestrict _).codRestrict _ fun y => by
      obtain ⟨p, hp, hpy⟩ := mem_quotientDegreeLE.mp y.property
      change quotientMul I g y.val ∈ _
      rw [← hpy, quotientMul_mk, mul_comm]
      exact mk_mem_quotientDegreeLE ((MvPolynomial.totalDegree_mul p g).trans (by omega))
  have hemb (y : quotientDegreeLE A (N - g.totalDegree)) : emb y ∈ LinearMap.ker cut := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change q (quotientMul I g y.val) = 0
    have hex := LinearMap.exact_iff.mp (quotientMul_exact I g)
    have hm : quotientMul I g y.val ∈ LinearMap.range (quotientMul I g) :=
      LinearMap.mem_range_self _ _
    rw [← hex] at hm
    exact hm
  have hinj : Function.Injective (emb.codRestrict (LinearMap.ker cut) hemb) := by
    intro x y he
    exact Subtype.ext (quotientMul_injective I g (congrArg (fun z => z.val.val) he))
  have hker := LinearMap.finrank_le_finrank_of_injective hinj
  have hrank := cut.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hcut, finrank_top] at hrank
  change affineHilbertFunction J N + affineHilbertFunction A (N - g.totalDegree) ≤ _
  unfold affineHilbertFunction
  omega

private theorem hilbert_coeff_step_any (d : ℕ) (I : Ideal (MvPolynomial (Fin n) k))
    (g : MvPolynomial (Fin n) k) (hI : (affineHilbertPolynomial I).natDegree ≤ d) :
    (affineHilbertPolynomial (I ⊔ Ideal.span {g})).coeff d +
      (affineHilbertPolynomial (I.colon {g})).coeff d ≤
    (affineHilbertPolynomial I).coeff d := by
  let J := I ⊔ Ideal.span {g}
  let A := I.colon {g}
  let b := g.totalDegree
  let S := affineHilbertPolynomial J + Polynomial.taylor (-(b : ℚ)) (affineHilbertPolynomial A)
  have hA : (affineHilbertPolynomial A).natDegree ≤ d :=
    (natDegree_affineHilbertPolynomial_le_of_le Ideal.le_colon).trans hI
  have hJ : (affineHilbertPolynomial J).natDegree ≤ d :=
    (natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans hI
  have hS : S.natDegree ≤ d :=
    Polynomial.natDegree_add_le_of_degree_le hJ (by rwa [Polynomial.natDegree_taylor])
  have hc : S.coeff d ≤ (affineHilbertPolynomial I).coeff d := by
    refine Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hS hI ?_
    obtain ⟨N₀, h₀⟩ := exists_eval_affineHilbertPolynomial A
    filter_upwards [eventually_eval_affineHilbertPolynomial J,
      eventually_eval_affineHilbertPolynomial I,
      eventually_ge_atTop (N₀ + b)] with N h₁ h₂ hN
    have hb : b ≤ N := by omega
    simp only [S, Polynomial.eval_add, Polynomial.taylor_eval, h₁, h₂, ← sub_eq_add_neg,
      ← Nat.cast_sub hb, h₀ (N - b) (by omega : N₀ ≤ N - b)]
    exact_mod_cast hilbert_step_any I g N hb
  simpa only [S, Polynomial.coeff_add, Polynomial.coeff_taylor_of_natDegree_le _ hA] using hc

private theorem coeff_d_nonneg (d : ℕ) (P : Ideal (MvPolynomial (Fin n) k))
    (hP : (affineHilbertPolynomial P).natDegree ≤ d) :
    0 ≤ (affineHilbertPolynomial P).coeff d :=
  Polynomial.coeff_nonneg_of_natDegree_le_of_eventually_eval_natCast_nonneg
    hP (eventually_eval_affineHilbertPolynomial_nonneg P)

/-- General Noetherian-induction length-weighted Hilbert coefficient budget in any dimension `d`. -/
theorem coefficient_budget_any (d : ℕ) (J : Ideal (MvPolynomial (Fin n) k))
    (hd : (affineHilbertPolynomial J).natDegree ≤ d) :
    (∀ P (hp : J.IsMinimalPrime P), @cycleLength _ _ J P hp.isPrime ≠ ⊤) ∧
      ∑ P ∈ J.minimalPrimesFinset,
        (cycleWeight J P : ℚ) * (affineHilbertPolynomial P).coeff d ≤
      (affineHilbertPolynomial J).coeff d := by
  classical
  let T := J.minimalPrimesFinset
  suffices aux : ∀ I : Ideal (MvPolynomial (Fin n) k), J ≤ I →
      (∀ P (hp : J.IsMinimalPrime P), @cycleLength _ _ I P hp.isPrime ≠ ⊤) ∧
      ∑ P ∈ T, (cycleWeight I P : ℚ) * (affineHilbertPolynomial P).coeff d ≤
        (affineHilbertPolynomial I).coeff d from aux J le_rfl
  intro I
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal (MvPolynomial (Fin n) k))) with
  | h I ih =>
    intro hJI
    by_cases hI : I = ⊤
    · subst I
      have hz (P : Ideal (MvPolynomial (Fin n) k)) (hp : P.IsPrime) :
          @cycleLength _ _ ⊤ P hp = 0 :=
        @cycleLength_eq_zero_of_not_le _ _ ⊤ P hp (by simpa using hp.ne_top)
      exact ⟨fun P hp => by simp [hz P hp.isPrime], by
        refine le_of_eq ?_
        simp only [cycleWeight, affineHilbertPolynomial_top, Polynomial.coeff_zero]
        apply Finset.sum_eq_zero
        intro P hP
        have hp := (Ideal.mem_minimalPrimesFinset.mp hP).isPrime
        simp [dite_eq_left hp, hz P hp]⟩
    obtain ⟨g, hg, hprime⟩ := exists_prime_colon I hI
    let A := I.colon {g}
    let B := I ⊔ Ideal.span {g}
    have hIA : I ≤ A := Ideal.le_colon
    have hIB : I < B := lt_of_le_not_ge le_sup_left
      (fun h => hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))))
    obtain ⟨hfin, hbudget⟩ := ih B hIB (hJI.trans hIB.le)
    have hstep (P : Ideal (MvPolynomial (Fin n) k)) (hp : J.IsMinimalPrime P) :
        @cycleLength _ _ I P hp.isPrime =
          @cycleLength _ _ A P hp.isPrime + @cycleLength _ _ B P hp.isPrime :=
      @cycleLength_step _ _ I P hp.isPrime g
    have hterm (P : Ideal (MvPolynomial (Fin n) k)) (hp : J.IsMinimalPrime P) :
        @cycleLength _ _ A P hp.isPrime = if P = A then 1 else 0 := by
      split_ifs with h
      · subst P
        exact @cycleLength_self _ _ A hp.isPrime
      · exact @cycleLength_eq_zero_of_not_le _ _ A P hp.isPrime
          (fun hAP => h (le_antisymm (hp.2 ⟨hprime, hJI.trans hIA⟩ hAP) hAP))
    have hfinite (P : Ideal (MvPolynomial (Fin n) k)) (hp : J.IsMinimalPrime P) :
        @cycleLength _ _ A P hp.isPrime ≠ ⊤ := by
      rw [hterm P hp]; split_ifs <;> simp
    have hweight (P : Ideal (MvPolynomial (Fin n) k)) (hP : P ∈ T) :
        (cycleWeight I P : ℚ) = (cycleWeight B P : ℚ) + (if P = A then 1 else 0) := by
      have hp := Ideal.mem_minimalPrimesFinset.mp hP
      simp only [cycleWeight, dite_eq_left hp.isPrime]
      rw [hstep P hp, ENat.toNat_add (hfinite P hp) (hfin P hp), hterm P hp, Nat.cast_add]
      split_ifs <;> simp [add_comm]
    have hdim := (natDegree_affineHilbertPolynomial_le_of_le hJI).trans hd
    refine ⟨fun P hp => by
      rw [hstep P hp]
      exact WithTop.add_ne_top.mpr ⟨hfinite P hp, hfin P hp⟩, ?_⟩
    calc
      _ = (∑ P ∈ T, (cycleWeight B P : ℚ) * (affineHilbertPolynomial P).coeff d) +
          (if A ∈ T then (affineHilbertPolynomial A).coeff d else 0) := by
        rw [← Finset.sum_ite_eq' T A (fun P => (affineHilbertPolynomial P).coeff d),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun P hP => ?_
        rw [hweight P hP, add_mul, ite_mul, one_mul, zero_mul]
      _ ≤ (affineHilbertPolynomial B).coeff d + (affineHilbertPolynomial A).coeff d := by
        apply add_le_add hbudget
        split_ifs
        · exact le_rfl
        · exact coeff_d_nonneg d A ((natDegree_affineHilbertPolynomial_le_of_le hIA).trans hdim)
      _ ≤ _ := hilbert_coeff_step_any d I g hdim

/-- **Length-weighted Affine Bézout Theorem in arbitrary dimension `n`:**
For any prime `P ⊂ MvPolynomial (Fin n) k` and proper cut `Q ∉ P`, every minimal prime `W`
of `P ⊔ span {Q}` has finite multiplicity `cycleWeight (P ⊔ span {Q}) W` and
`∑ W ∈ minimalPrimes(P ⊔ span {Q}), cycleWeight(W) * affineDegree(W) ≤ affineDegree(P) * deg(Q)`. -/
theorem bezout_proper_cut {P : Ideal (MvPolynomial (Fin n) k)} (hP : P.IsPrime)
    {Q : MvPolynomial (Fin n) k} (hQ : Q ∉ P) :
    (∀ W (hW : (P ⊔ Ideal.span {Q}).IsMinimalPrime W),
      @cycleLength _ _ (P ⊔ Ideal.span {Q}) W hW.isPrime ≠ ⊤) ∧
      (∑ W ∈ (P ⊔ Ideal.span {Q}).minimalPrimesFinset,
        (cycleWeight (P ⊔ Ideal.span {Q}) W : ℚ) * MvPolynomial.affineDegree W) ≤
      MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) := by
  classical
  have _ := hP
  let J := P ⊔ Ideal.span {Q}
  by_cases hJtop : J = ⊤
  · have hemp : J.minimalPrimesFinset = ∅ := by
      ext W
      simp only [Ideal.mem_minimalPrimesFinset, Finset.notMem_empty, iff_false]
      intro hW
      exact hW.isPrime.ne_top (top_le_iff.mp (hJtop ▸ hW.le))
    refine ⟨fun W hW => False.elim (hW.isPrime.ne_top (top_le_iff.mp (hJtop ▸ hW.le))), ?_⟩
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (affineDegree_nonneg P) (Nat.cast_nonneg _)
  · let d := (affineHilbertPolynomial P).natDegree
    have hd_pos : 1 ≤ d := by
      obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJtop
      have _ : M.IsPrime := hMmax.isPrime
      obtain ⟨W, hW, _⟩ := Ideal.exists_minimalPrimes_le hJM
      have hdrop := principalCut_natDegree_affineHilbertPolynomial_add_one hQ hW
      omega
    obtain ⟨hdegJ, hcoeffJ⟩ :=
      principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hP hQ le_rfl
    obtain ⟨hfin, hbudget⟩ := coefficient_budget_any (d - 1) J hdegJ
    refine ⟨hfin, ?_⟩
    have hfac : ((d - 1).factorial : ℚ) * (d : ℚ) = (d.factorial : ℚ) := by
      have hn : d * (d - 1).factorial = d.factorial := Nat.mul_factorial_pred (by omega)
      have hq : ((d * (d - 1).factorial : ℕ) : ℚ) = (d.factorial : ℚ) := by exact_mod_cast hn
      push_cast at hq
      linarith
    have hlhs :
        (∑ W ∈ J.minimalPrimesFinset, (cycleWeight J W : ℚ) * affineDegree W) =
        ((d - 1).factorial : ℚ) *
          ∑ W ∈ J.minimalPrimesFinset,
            (cycleWeight J W : ℚ) * (affineHilbertPolynomial W).coeff (d - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW => ?_
      have hWmin := Ideal.mem_minimalPrimesFinset.mp hW
      have hWdim : (affineHilbertPolynomial W).natDegree = d - 1 := by
        have hdrop := principalCut_natDegree_affineHilbertPolynomial_add_one hQ hWmin
        omega
      rw [affineDegree, Polynomial.leadingCoeff, hWdim]
      ring
    rw [hlhs]
    calc
      ((d - 1).factorial : ℚ) *
          ∑ W ∈ J.minimalPrimesFinset,
            (cycleWeight J W : ℚ) * (affineHilbertPolynomial W).coeff (d - 1)
        ≤ ((d - 1).factorial : ℚ) * (affineHilbertPolynomial J).coeff (d - 1) :=
          mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _)
      _ ≤ ((d - 1).factorial : ℚ) *
            ((Q.totalDegree : ℚ) * (d : ℚ) * (affineHilbertPolynomial P).leadingCoeff) :=
          mul_le_mul_of_nonneg_left hcoeffJ (Nat.cast_nonneg _)
      _ = (((d - 1).factorial : ℚ) * (d : ℚ)) *
            (affineHilbertPolynomial P).leadingCoeff * (Q.totalDegree : ℚ) := by ring
      _ = affineDegree P * (Q.totalDegree : ℚ) := by
          rw [hfac]
          rfl

/-- Frozen 5D Bézout theorem over `GeoJets5 = MvPolynomial (Fin 5) GenericField`. -/
theorem bezout_proper_cut_5D {P : Ideal GeoJets5} (hP : P.IsPrime)
    {Q : GeoJets5} (hQ : Q ∉ P) :
    (∑ W ∈ (P ⊔ Ideal.span {Q}).minimalPrimesFinset,
      (cycleWeight (P ⊔ Ideal.span {Q}) W : ℚ) * MvPolynomial.affineDegree W) ≤
    MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) :=
  (bezout_proper_cut hP hQ).2

/-- Frozen 5D Bézout theorem over `GeoJets5Alg = MvPolynomial (Fin 5) GeoField`. -/
theorem bezout_proper_cut_5D_alg {P : Ideal GeoJets5Alg} (hP : P.IsPrime)
    {Q : GeoJets5Alg} (hQ : Q ∉ P) :
    (∑ W ∈ (P ⊔ Ideal.span {Q}).minimalPrimesFinset,
      (cycleWeight (P ⊔ Ideal.span {Q}) W : ℚ) * MvPolynomial.affineDegree W) ≤
    MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) :=
  (bezout_proper_cut hP hQ).2

end AffineBezout

/-! ### Nakayama Local Length Lower Bound and Multiplicity on Principal Cuts -/

/-- For any Noetherian local domain `A` with nonzero maximal ideal `m`,
`l ≤ length_A(A / m^l)` for every `l : ℕ` (strict Nakayama chain `m^{k+1} < m^k`). -/
theorem nakayama_local_length_ge {A : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A]
    (hm_ne : IsLocalRing.maximalIdeal A ≠ ⊥) (l : ℕ) :
    (l : ℕ∞) ≤ Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ l) := by
  let m := IsLocalRing.maximalIdeal A
  have hm_pow_ne : ∀ k : ℕ, m ^ k ≠ ⊥ := by
    intro k
    obtain ⟨a, ha, ha0⟩ : ∃ a ∈ m, a ≠ 0 := by
      by_contra h
      push Not at h
      exact hm_ne (le_antisymm (fun x hx => Ideal.mem_bot.mpr (h x hx)) bot_le)
    intro hbot
    have hpow : a ^ k ∈ m ^ k := Ideal.pow_mem_pow ha k
    rw [hbot, Ideal.mem_bot] at hpow
    exact pow_ne_zero k ha0 hpow
  have hstrict : ∀ k : ℕ, m ^ (k + 1) < m ^ k := by
    intro k
    refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ k)) fun heq => hm_pow_ne k ?_
    have hle : m ^ k ≤ m • m ^ k := by
      rw [smul_eq_mul, ← pow_succ']
      exact heq.symm.le
    have hjac : m ≤ Ring.jacobson A := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact Submodule.eq_bot_of_le_smul_of_le_jacobson m (m ^ k)
      (IsNoetherian.noetherian _) hle hjac
  induction l with
  | zero => simp
  | succ l ih =>
    have hle : m ^ (l + 1) ≤ m ^ l := (hstrict l).le
    let q := Submodule.factor hle
    have hq_surj : Function.Surjective q := Submodule.factor_surjective hle
    let K := LinearMap.ker q
    have hK_nontriv : Nontrivial K := by
      obtain ⟨x, hxl, hxl1⟩ : ∃ x ∈ m ^ l, x ∉ m ^ (l + 1) := by
        by_contra h
        push Not at h
        exact (hstrict l).ne (le_antisymm hle h)
      refine ⟨⟨⟨Ideal.Quotient.mk (m ^ (l + 1)) x, ?_⟩, 0, ?_⟩⟩
      · rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk (m ^ l) x = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hxl
      · intro h0
        have hmk : Ideal.Quotient.mk (m ^ (l + 1)) x = 0 := congrArg Subtype.val h0
        exact hxl1 (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
    have hlen_add :
        Module.length A (A ⧸ m ^ (l + 1)) = Module.length A K + Module.length A (A ⧸ m ^ l) :=
      Module.length_eq_add_of_exact K.subtype q Subtype.val_injective hq_surj
        (LinearMap.exact_iff.mpr (Submodule.range_subtype K).symm)
    have hK_pos : (1 : ℕ∞) ≤ Module.length A K :=
      Order.one_le_iff_ne_zero.mpr (Module.length_pos (R := A) (M := K)).ne'
    rw [hlen_add, Nat.cast_add, Nat.cast_one, add_comm]
    exact add_le_add hK_pos ih

private theorem ideal_pow_mono {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (k : ℕ) :
    I ^ k ≤ J ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

/-- Local vanishing `algebraMap Q ∈ m_W ^ l` along any minimal prime `W` of `P ⊔ span {Q}`
(with `P` prime and `Q ∉ P`) implies `l ≤ cycleLength (P ⊔ span {Q}) W`. -/
theorem principalCut_cycleLength_ge {R : Type*} [CommRing R] [IsNoetherianRing R]
    {P W : Ideal R} [P.IsPrime] [W.IsPrime] {Q : R} (hQ : Q ∉ P)
    (hW : (P ⊔ Ideal.span {Q}).IsMinimalPrime W) {l : ℕ}
    (hord : algebraMap R (Localization.AtPrime W) Q ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime W) ^ l) :
    (l : ℕ∞) ≤ cycleLength (P ⊔ Ideal.span {Q}) W := by
  let L := Localization.AtPrime W
  let r := algebraMap R L
  let PW : Ideal L := P.map r
  have hPW_le : P ≤ W := le_sup_left.trans hW.le
  have hQW : Q ∈ W := hW.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self Q))
  have hPW_prime : PW.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint W.primeCompl L P ‹P.IsPrime›
      (Set.disjoint_compl_left_iff_subset.mpr hPW_le)
  have _ : PW.IsPrime := hPW_prime
  let A := L ⧸ PW
  let π : L →+* A := Ideal.Quotient.mk PW
  have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hPW_prime.ne_top
  have _ : IsLocalRing A := IsLocalRing.of_surjective' π hπ_surj
  have hπ_max : ∀ y ∈ IsLocalRing.maximalIdeal L, π y ∈ IsLocalRing.maximalIdeal A := by
    intro y hy
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu.exists_left_inv
    obtain ⟨v, rfl⟩ := hπ_surj u
    have h1 : 1 - v * y ∈ PW := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_one, map_mul, hu_eq, sub_self])
    have hPW_m : PW ≤ IsLocalRing.maximalIdeal L := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := W)]
      exact Ideal.map_mono hPW_le
    have := (IsLocalRing.maximalIdeal L).add_mem (hPW_m h1)
      ((IsLocalRing.maximalIdeal L).mul_mem_left v hy)
    simp at this
  have hmA_ne : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    intro hbot
    have h1 : r Q ∈ IsLocalRing.maximalIdeal L := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := W)]
      exact Ideal.mem_map_of_mem r hQW
    have hQmem : π (r Q) ∈ IsLocalRing.maximalIdeal A := hπ_max _ h1
    rw [hbot, Ideal.mem_bot] at hQmem
    have hQrP : r Q ∈ PW := Ideal.Quotient.eq_zero_iff_mem.mp hQmem
    rw [IsLocalization.mem_map_algebraMap_iff W.primeCompl] at hQrP
    obtain ⟨⟨⟨p, hp⟩, s⟩, hs⟩ := hQrP
    have hmemP : (s : R) * Q ∈ P := by
      have h1 : r ((s : R) * Q) = r p := by
        rw [map_mul]
        simpa [mul_comm] using hs
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists W.primeCompl L).mp h1
      have htp : (t : R) * ((s : R) * Q) ∈ P := by
        rw [ht]
        exact P.mul_mem_left _ hp
      exact (‹P.IsPrime›.mem_or_mem htp).resolve_left (fun htP => t.2 (hPW_le htP))
    exact hQ ((‹P.IsPrime›.mem_or_mem hmemP).resolve_left (fun hsP => s.2 (hPW_le hsP)))
  have hJQ : (P ⊔ Ideal.span {Q}).map r ≤ (IsLocalRing.maximalIdeal A ^ l).comap π := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_le_iff]
    constructor
    · intro x hx
      change π x ∈ IsLocalRing.maximalIdeal A ^ l
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Ideal.zero_mem _
    · rw [Ideal.span_singleton_le_iff_mem]
      change π (r Q) ∈ IsLocalRing.maximalIdeal A ^ l
      have hmap_pow : (IsLocalRing.maximalIdeal L ^ l).map π ≤ IsLocalRing.maximalIdeal A ^ l := by
        rw [Ideal.map_pow]
        exact ideal_pow_mono (Ideal.map_le_iff_le_comap.mpr hπ_max) l
      exact hmap_pow (Ideal.mem_map_of_mem π hord)
  have hlen_le :
      Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ l) ≤
      Module.length L (L ⧸ (P ⊔ Ideal.span {Q}).map r) := by
    have h1 :
        Module.length L (A ⧸ IsLocalRing.maximalIdeal A ^ l) =
        Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ l) :=
      Module.length_eq_of_surjective (S := L) (R := A) hπ_surj
    rw [← h1]
    let f : L →ₗ[L] (A ⧸ IsLocalRing.maximalIdeal A ^ l) :=
      ((Submodule.mkQ (IsLocalRing.maximalIdeal A ^ l)).restrictScalars L).comp
        (Ideal.Quotient.mkₐ L PW).toLinearMap
    let ψ : (L ⧸ (P ⊔ Ideal.span {Q}).map r) →ₗ[L] (A ⧸ IsLocalRing.maximalIdeal A ^ l) :=
      Submodule.liftQ ((P ⊔ Ideal.span {Q}).map r) f
        (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hJQ hx))
    refine Module.length_le_of_surjective ψ fun y => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := hπ_surj a
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  exact (nakayama_local_length_ge hmA_ne l).trans hlen_le

/-- Weighted Bézout bound on any subset `S ⊆ minimalPrimes(P ⊔ span {Q})` where `Q ∈ m_W ^ l`. -/
theorem weighted_cut_of_local_order {n : ℕ} {k : Type*} [Field k]
    {P : Ideal (MvPolynomial (Fin n) k)} (hP : P.IsPrime)
    {Q : MvPolynomial (Fin n) k} (hQ : Q ∉ P)
    (l : ℕ) (S : Finset (Ideal (MvPolynomial (Fin n) k)))
    (hS : ∀ W ∈ S, ∃ (hWp : W.IsPrime), (P ⊔ Ideal.span {Q}).IsMinimalPrime W ∧
      algebraMap (MvPolynomial (Fin n) k) (@Localization.AtPrime _ _ W hWp) Q ∈
        IsLocalRing.maximalIdeal (@Localization.AtPrime _ _ W hWp) ^ l) :
    (l : ℚ) * (∑ W ∈ S, MvPolynomial.affineDegree W) ≤
      MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) := by
  classical
  have _ := hP
  obtain ⟨hfin, hbez⟩ := bezout_proper_cut hP hQ
  let J := P ⊔ Ideal.span {Q}
  have hsub : S ⊆ J.minimalPrimesFinset := fun W hW =>
    Ideal.mem_minimalPrimesFinset.mpr (hS W hW).choose_spec.1
  calc
    (l : ℚ) * (∑ W ∈ S, MvPolynomial.affineDegree W)
      = ∑ W ∈ S, (l : ℚ) * MvPolynomial.affineDegree W := Finset.mul_sum _ _ _
    _ ≤ ∑ W ∈ S, (cycleWeight J W : ℚ) * MvPolynomial.affineDegree W := by
        refine Finset.sum_le_sum fun W hW => ?_
        obtain ⟨hWp, hWmin, hord⟩ := hS W hW
        have _ := hWp
        have hlen := principalCut_cycleLength_ge hQ hWmin hord
        have hw : l ≤ cycleWeight J W := by
          have hen : (cycleWeight J W : ℕ∞) = cycleLength J W := by
            simp only [cycleWeight, dite_eq_left hWp]
            exact ENat.natCast_toNat (hfin W hWmin)
          exact_mod_cast (hen ▸ hlen)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (affineDegree_nonneg W)
    _ ≤ ∑ W ∈ J.minimalPrimesFinset, (cycleWeight J W : ℚ) * MvPolynomial.affineDegree W :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun W _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (affineDegree_nonneg W)
    _ ≤ MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) := hbez

/-- Weighted Bézout bound using Hasse `VanishesTo` over any perfect field `k` (e.g. `GeoField`). -/
theorem weighted_cut_of_vanishesTo {n : ℕ} {k : Type*} [Field k] [PerfectField k]
    {P : Ideal (MvPolynomial (Fin n) k)} (hP : P.IsPrime)
    {Q : MvPolynomial (Fin n) k} (hQ : Q ∉ P)
    (l : ℕ) (S : Finset (Ideal (MvPolynomial (Fin n) k)))
    (hS : ∀ W ∈ S, (P ⊔ Ideal.span {Q}).IsMinimalPrime W ∧ VanishesTo W Q l) :
    (l : ℚ) * (∑ W ∈ S, MvPolynomial.affineDegree W) ≤
      MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) := by
  refine weighted_cut_of_local_order hP hQ l S fun W hW => ?_
  obtain ⟨hWmin, hvan⟩ := hS W hW
  have _ := hWmin.isPrime
  exact ⟨hWmin.isPrime, hWmin, mem_maximalIdeal_pow_of_vanishesTo hvan⟩

/-- Dichotomy helper for Group 4: partitions a finite set `S` of prime components into
persistent components (`∀ Q ∈ T, VanishesTo W Q l`) and cuttable components
(`∃ Q ∈ T, ¬ VanishesTo W Q l`). -/
theorem two_step_dichotomy {n : ℕ} {k : Type*} [CommSemiring k]
    (S : Finset (Ideal (MvPolynomial (Fin n) k)))
    (T : Set (MvPolynomial (Fin n) k)) (l : ℕ) :
    ∃ (S_pers S_cut : Finset (Ideal (MvPolynomial (Fin n) k))),
      S_pers ⊆ S ∧ S_cut ⊆ S ∧ S = S_pers ∪ S_cut ∧ Disjoint S_pers S_cut ∧
      (∀ W ∈ S_pers, ∀ Q ∈ T, VanishesTo W Q l) ∧
      (∀ W ∈ S_cut, ∃ Q ∈ T, ¬ VanishesTo W Q l) := by
  classical
  let S_pers := S.filter fun W => ∀ Q ∈ T, VanishesTo W Q l
  let S_cut := S.filter fun W => ¬ (∀ Q ∈ T, VanishesTo W Q l)
  refine ⟨S_pers, S_cut, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · ext W
    simp only [S_pers, S_cut, Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro W h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  · intro W hW
    exact (Finset.mem_filter.mp hW).2
  · intro W hW
    have hnot := (Finset.mem_filter.mp hW).2
    push Not at hnot
    exact hnot

end

end Koala6978.Jet4.AlgGeo
