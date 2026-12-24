import ProximityPrize.SubmissionLower.GraphSurface7044
import ProximityPrize.SubmissionLower.KListCompanion7000
import Mathlib.RingTheory.Polynomial.GaussLemma

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option linter.constructorNameAsVariable false

/-!
# Graph-Surface Bridge for Scalar List-Size Bounds (`GraphScalarBridge7060.lean`)

Connects `Equation = MvPolynomial (Option (Fin 3)) K` and `i4.close A w` to the
`GraphSurface7044` / `StaticDiff7000` shift-counting machinery at degree cap `k = b7000 = 131071`,
giving sharp bounds on both `commonMarks` (vanishing on `d.common`) and nonregular roots `V`
(vanishing on `Q` with vanishing separant on every irreducible factor `G ∣ Q`).
-/

namespace Koala7000.ProfileList

open Polynomial MvPolynomial Finset PolynomialDifferential UniqueFactorizationMonoid
open K1 (I K node)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7044.Graph
open P5_8 (Jn Equation caps)
open scoped Polynomial BigOperators

noncomputable section

/-- Embed a `Jn = ⟨B, J, C⟩` degree triple into `Cap4 = (B, min B J, C, J)`. -/
def jnCap4 (a : Jn) : Cap4 := (a.B, min a.B a.J, a.C, a.J)

lemma chamber4_jnCap4 {a : Jn} (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    Chamber4 (jnCap4 a) := by
  unfold Chamber4 jnCap4
  dsimp only
  omega

/-- Variable equivalence `Option (Fin 3) ≃ Fin 4` (`none ↦ 3`, `some i ↦ i.castSucc`). -/
def eqToFin4 : Option (Fin 3) ≃ Fin 4 where
  toFun
    | none => 3
    | some 0 => 0
    | some 1 => 1
    | some 2 => 2
  invFun
    | 0 => some 0
    | 1 => some 1
    | 2 => some 2
    | 3 => none
  left_inv x := by
    rcases x with _ | i
    · rfl
    · fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Lift `Equation = MvPolynomial (Option (Fin 3)) K` to `MvPolynomial (Fin 4) L`. -/
def eqToL4 : Equation →+* MvPolynomial (Fin 4) L :=
  (MvPolynomial.rename eqToFin4).toRingHom.comp (MvPolynomial.map (algebraMap K L))

/-- Embed `Equation` into `Poly4 = BaseField[Y, Z, E, z]` (`z`-free). -/
def toPoly4Q : Equation →+* Poly4 :=
  embedL4.comp eqToL4

lemma isZFree_toPoly4Q (Q : Equation) : IsZFree (toPoly4Q Q) :=
  isZFree_embedL4 (eqToL4 Q)

private lemma embedL4_monomial (u : Fin 4 →₀ ℕ) (c : L) :
    embedL4 (MvPolynomial.monomial u c) =
      MvPolynomial.monomial (Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) + Finsupp.single 2 (u 2))
        (algebraMap (Polynomial L) BaseField (Polynomial.monomial (u 3) c)) := by
  rw [MvPolynomial.monomial_eq, map_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
    map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    embedL4, MvPolynomial.eval₂Hom_C]
  simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    RingHom.comp_apply]
  have hcoeff_eq : (MvPolynomial.C (σ := Fin 4) (algebraMap L BaseField c) : Poly4) *
      (MvPolynomial.C (σ := Fin 4) (algebraMap (Polynomial L) BaseField Polynomial.X) : Poly4) ^ u 3 =
      MvPolynomial.C (σ := Fin 4) (algebraMap (Polynomial L) BaseField (Polynomial.monomial (u 3) c)) := by
    have h1 : algebraMap L BaseField c * (algebraMap (Polynomial L) BaseField Polynomial.X) ^ u 3 =
        algebraMap (Polynomial L) BaseField (Polynomial.monomial (u 3) c) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply L (Polynomial L) BaseField]
    rw [← map_pow, ← map_mul, h1]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_four]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
    ite_true, ite_false, add_zero, zero_add, pow_zero, mul_one]
  rw [← hcoeff_eq]
  ac_rfl

lemma embedL4_injective : Function.Injective embedL4 := by
  rw [injective_iff_map_eq_zero]
  intro R0 h0
  ext m
  -- Project `embedL4 R0` onto the `(m 0, m 1, m 2)` monomial in `Poly4`
  let e : Fin 4 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2)
  have hcoeff : (embedL4 R0).coeff e =
      algebraMap (Polynomial L) BaseField
        (∑ u ∈ R0.support.filter (fun u => u 0 = m 0 ∧ u 1 = m 1 ∧ u 2 = m 2),
          Polynomial.monomial (u 3) (R0.coeff u)) := by
    conv_lhs => rw [R0.as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [embedL4_monomial, MvPolynomial.coeff_monomial]
    have heq : (Finsupp.single (0 : Fin 4) (u 0) + Finsupp.single 1 (u 1) + Finsupp.single 2 (u 2) = e) ↔
        (u 0 = m 0 ∧ u 1 = m 1 ∧ u 2 = m 2) := by
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · have := congrFun (congrArg DFunLike.coe h) 0; simpa [e] using this
        · have := congrFun (congrArg DFunLike.coe h) 1; simpa [e] using this
        · have := congrFun (congrArg DFunLike.coe h) 2; simpa [e] using this
      · rintro ⟨h0', h1', h2'⟩
        dsimp only [e]; rw [h0', h1', h2']
    by_cases h1 : Finsupp.single (0 : Fin 4) (u 0) + Finsupp.single 1 (u 1) + Finsupp.single 2 (u 2) = e
    · rw [ite_eq_left h1, ite_eq_left (heq.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (heq.mpr h))]
  rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
  have hpoly0 : (∑ u ∈ R0.support.filter (fun u => u 0 = m 0 ∧ u 1 = m 1 ∧ u 2 = m 2),
      Polynomial.monomial (u 3) (R0.coeff u)) = 0 :=
    IsFractionRing.injective (Polynomial L) BaseField (hcoeff.symm.trans (map_zero _).symm)
  have hcm := congrArg (fun p : Polynomial L => p.coeff (m 3)) hpoly0
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcm
  simp_rw [Polynomial.coeff_monomial] at hcm
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hm : m ∈ R0.support
  · rw [Finset.sum_eq_single m] at hcm
    · simpa using hcm
    · intro u hu hum
      have huf := (Finset.mem_filter.mp hu).2
      have hu3 : u 3 ≠ m 3 := by
        intro h3; apply hum; ext i; fin_cases i
        · exact huf.1
        · exact huf.2.1
        · exact huf.2.2
        · exact h3
      simp [hu3]
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨hm, rfl, rfl, rfl⟩)).elim
  · exact MvPolynomial.notMem_support_iff.mp hm

lemma eqToL4_injective : Function.Injective eqToL4 :=
  (MvPolynomial.rename_injective eqToFin4 eqToFin4.injective).comp
    (MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective)

lemma toPoly4Q_injective : Function.Injective toPoly4Q :=
  embedL4_injective.comp eqToL4_injective

private lemma toPoly4Q_X (v : Option (Fin 3)) :
    toPoly4Q (MvPolynomial.X v) =
      match v with
      | none => MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)
      | some 0 => MvPolynomial.X 0
      | some 1 => MvPolynomial.X 1
      | some 2 => MvPolynomial.X 2 := by
  have hbase : toPoly4Q (MvPolynomial.X v) = embedL4 (MvPolynomial.X (eqToFin4 v)) := by
    rw [toPoly4Q, eqToL4, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.map_X, MvPolynomial.rename_X]
  rw [hbase, embedL4, MvPolynomial.eval₂Hom_X']
  rcases v with _ | i
  · rfl
  · fin_cases i <;> rfl

lemma eval_toPoly4Q (Q : Equation) (f : Polynomial K) :
    MvPolynomial.eval (polyJetPoint (liftPoly f)) (toPoly4Q Q) =
      algebraMap (Polynomial L) BaseField (liftPoly (differentialSpecialization Q f)) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp [toPoly4Q, eqToL4, embedL4, differentialSpecialization, differentialSpecializationHom, liftPoly]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← differentialSpecializationHom_apply (p + q) f, map_add,
      differentialSpecializationHom_apply, differentialSpecializationHom_apply,
      liftPoly, liftPoly, liftPoly, Polynomial.map_add, map_add]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, ← differentialSpecializationHom_apply (p * MvPolynomial.X v) f, map_mul,
      differentialSpecializationHom_apply, differentialSpecializationHom_apply,
      liftPoly, liftPoly, liftPoly, Polynomial.map_mul, map_mul]
    congr 1
    rw [toPoly4Q_X]
    rcases v with _ | i
    · rw [MvPolynomial.eval_C]
      simp [differentialSpecialization, differentialSpecializationHom]
    · fin_cases i
      · dsimp only; rw [MvPolynomial.eval_X]
        simp [polyJetPoint, differentialSpecialization, differentialSpecializationHom]
      · dsimp only; rw [MvPolynomial.eval_X]
        simp [polyJetPoint, differentialSpecialization, differentialSpecializationHom,
          Polynomial.hasseDeriv_one, Polynomial.derivative_map]
      · dsimp only; rw [MvPolynomial.eval_X]
        simp [polyJetPoint, differentialSpecialization, differentialSpecializationHom,
          hasse2, Polynomial.hasseDeriv_map]

lemma eval_toPoly4Q_eq_zero_iff (Q : Equation) (f : Polynomial K) :
    MvPolynomial.eval (polyJetPoint (liftPoly f)) (toPoly4Q Q) = 0 ↔
      differentialSpecialization Q f = 0 := by
  rw [eval_toPoly4Q]
  constructor
  · intro h
    have hL : liftPoly (differentialSpecialization Q f) = 0 :=
      IsFractionRing.injective (Polynomial L) BaseField (h.trans (map_zero _).symm)
    exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
      (hL.trans (Polynomial.map_zero _).symm)
  · intro h; rw [h, liftPoly, Polynomial.map_zero, map_zero]

lemma toPoly4Q_pderiv_some2 (Q : Equation) :
    toPoly4Q (MvPolynomial.pderiv (some (Fin.last 2)) Q) = MvPolynomial.pderiv 2 (toPoly4Q Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.pderiv_C, map_zero]
    have hC : toPoly4Q (MvPolynomial.C a) = MvPolynomial.C (algebraMap L BaseField (algebraMap K L a)) := by
      rw [toPoly4Q, eqToL4, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.map_C, MvPolynomial.rename_C, embedL4, MvPolynomial.eval₂Hom_C,
        RingHom.comp_apply]
    rw [hC, MvPolynomial.pderiv_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hX : toPoly4Q (MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X v)) =
        MvPolynomial.pderiv 2 (toPoly4Q (MvPolynomial.X v)) := by
      rw [toPoly4Q_X]
      rcases v with _ | i
      · rw [MvPolynomial.pderiv_X_of_ne (by decide), map_zero, MvPolynomial.pderiv_C]
      · fin_cases i
        · dsimp only; rw [MvPolynomial.pderiv_X_of_ne (by decide), map_zero, MvPolynomial.pderiv_X_of_ne (by decide)]
        · dsimp only; rw [MvPolynomial.pderiv_X_of_ne (by decide), map_zero, MvPolynomial.pderiv_X_of_ne (by decide)]
        · dsimp only
          change toPoly4Q (MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X (some (Fin.last 2)))) =
            MvPolynomial.pderiv 2 (MvPolynomial.X 2)
          rw [MvPolynomial.pderiv_X_self, map_one, MvPolynomial.pderiv_X_self]
    rw [hX]

lemma hasCap4_toPoly4Q (Q : Equation) :
    HasCap4 (toPoly4Q Q) (jnCap4 (caps Q), 0) := by
  intro m hm
  have hsupp_eq : (eqToL4 Q).support = Q.support.image (Finsupp.mapDomain eqToFin4) := by
    dsimp only [eqToL4]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.support_rename_of_injective eqToFin4.injective,
      MvPolynomial.support_map_of_injective _ (algebraMap K L).injective]
  -- Expand `toPoly4Q Q = embedL4 (eqToL4 Q)` as a sum of monomials.
  have hmem_ex : ∃ u ∈ Q.support,
      m 0 = u (some 0) ∧ m 1 = u (some 1) ∧ m 2 = u (some 2) ∧ m 3 = 0 := by
    rw [toPoly4Q, RingHom.comp_apply, (eqToL4 Q).as_sum, map_sum] at hm
    have hsum := MvPolynomial.support_sum hm
    rw [Finset.mem_biUnion] at hsum
    obtain ⟨v, hv, hmv⟩ := hsum
    rw [embedL4_monomial] at hmv
    have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmv)
    rw [hsupp_eq, Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    have hu0 : (Finsupp.mapDomain eqToFin4 u) 0 = u (some 0) :=
      Finsupp.mapDomain_apply_of_injective eqToFin4.injective u (some 0)
    have hu1 : (Finsupp.mapDomain eqToFin4 u) 1 = u (some 1) :=
      Finsupp.mapDomain_apply_of_injective eqToFin4.injective u (some 1)
    have hu2 : (Finsupp.mapDomain eqToFin4 u) 2 = u (some 2) :=
      Finsupp.mapDomain_apply_of_injective eqToFin4.injective u (some 2)
    refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
    · have := congrFun (congrArg DFunLike.coe hmeq) 0
      simpa [hu0] using this
    · have := congrFun (congrArg DFunLike.coe hmeq) 1
      simpa [hu1] using this
    · have := congrFun (congrArg DFunLike.coe hmeq) 2
      simpa [hu2] using this
    · have := congrFun (congrArg DFunLike.coe hmeq) 3
      simpa using this
  obtain ⟨u, hu, h0, h1, h2, h3⟩ := hmem_ex
  have hB : u (some 0) + u (some 1) + u (some 2) ≤ (caps Q).B := by
    have hle : Finsupp.weight jetDegreeWeight u ≤ jetTotalDegree Q :=
      MvPolynomial.le_weightedTotalDegree jetDegreeWeight hu
    rw [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_three] at hle
    simp only [smul_eq_mul, jetDegreeWeight_none, jetDegreeWeight_some, mul_zero, mul_one, zero_add] at hle
    exact hle
  have hJ : u (some 1) + 2 * u (some 2) ≤ (caps Q).J := by
    have hle : Finsupp.weight i4.indexWeight u ≤ (caps Q).J :=
      MvPolynomial.le_weightedTotalDegree i4.indexWeight hu
    rw [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_three] at hle
    simp only [smul_eq_mul, i4.indexWeight, Option.elim_none, Option.elim_some, Fin.val_zero,
      Fin.val_one, Fin.val_two, mul_zero, mul_one, zero_add] at hle
    omega
  have hC : u (some 2) ≤ (caps Q).C := by
    have hle := MvPolynomial.le_degreeOf_of_mem_support (some (Fin.last 2)) hu
    exact hle
  simp only [Support4Cap, Set.mem_ofPred_eq, jnCap4]
  omega

lemma trueWeightLT_toPoly4Q {Q : Equation} (hwt : differentialWeightedDegree i4.N Q < p7000) :
    TrueWeightLT (toPoly4Q Q) b7000 p7000 := by
  refine ⟨eqToL4 Q, 1, one_ne_zero, by simp [toPoly4Q], ?_⟩
  intro m hm
  have hsupp_eq : (eqToL4 Q).support = Q.support.image (Finsupp.mapDomain eqToFin4) := by
    dsimp only [eqToL4]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.support_rename_of_injective eqToFin4.injective,
      MvPolynomial.support_map_of_injective _ (algebraMap K L).injective]
  rw [hsupp_eq, Finset.mem_image] at hm
  obtain ⟨u, hu, rfl⟩ := hm
  have hle : Finsupp.weight (differentialWeight i4.N) u ≤ differentialWeightedDegree i4.N Q :=
    MvPolynomial.le_weightedTotalDegree (differentialWeight i4.N) hu
  rw [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_three] at hle
  simp only [smul_eq_mul, differentialWeight, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.sub_zero, mul_one] at hle
  have h0 : (Finsupp.mapDomain eqToFin4 u) 0 = u (some 0) :=
    Finsupp.mapDomain_apply_of_injective eqToFin4.injective u (some 0)
  have h1 : (Finsupp.mapDomain eqToFin4 u) 1 = u (some 1) :=
    Finsupp.mapDomain_apply_of_injective eqToFin4.injective u (some 1)
  have h2 : (Finsupp.mapDomain eqToFin4 u) 2 = u (some 2) :=
    Finsupp.mapDomain_apply_of_injective eqToFin4.injective u (some 2)
  have h3 : (Finsupp.mapDomain eqToFin4 u) 3 = u none :=
    Finsupp.mapDomain_apply_of_injective eqToFin4.injective u none
  rw [h0, h1, h2, h3]
  have hN : b7000 = i4.N := rfl
  rw [hN]
  have hlin : u none + i4.N * u (some 0) + (i4.N - 1) * u (some 1) + (i4.N - 2) * u (some 2) =
      u none + (u (some 0) * i4.N + u (some 1) * (i4.N - 1) + u (some 2) * (i4.N - 2)) := by ring
  omega

/-- Superadditivity, monotonicity, and nonnegativity of `Koala7044.Graph.mix`. -/
lemma mix_nonneg {P : Cap4} (hCh : Chamber4 P) : 0 ≤ mix P := by
  unfold mix
  have h1 := J4_nonneg hCh
  have h2 := M4_nonneg hCh hCh chamber4_ray3
  omega

lemma mix_mono {P1 P2 : Cap4} (h1 : Chamber4 P1) (h2 : Chamber4 P2) (hle : leCap4 P1 P2) :
    mix P1 ≤ mix P2 := by
  unfold mix
  have hJ := J4_mono h1 h2 hle
  have hM := M4_mono h1 h2 h1 h2 chamber4_ray3 chamber4_ray3 hle hle (leCap4_refl ray3)
  omega

lemma mix_superadd {P1 P2 : Cap4} (h1 : Chamber4 P1) (h2 : Chamber4 P2) :
    mix P1 + mix P2 ≤ mix (addCap4 P1 P2) := by
  unfold mix
  have hJ := J4_superadd h1 h2
  have hM_eq : M4 (addCap4 P1 P2) (addCap4 P1 P2) ray3 =
      M4 P1 P1 ray3 + 2 * M4 P1 P2 ray3 + M4 P2 P2 ray3 := by
    rw [M4_add_left, M4_symm12 P1 (addCap4 P1 P2), M4_add_left,
      M4_symm12 P2 (addCap4 P1 P2), M4_add_left, M4_symm12 P2 P1]
    ring
  have hM12 := M4_nonneg h1 h2 chamber4_ray3
  linarith

/-- Build a `ScalarFam b7000 w T` from any finset `T ⊆ close A w`. -/
def scalarFamOfClose {w : i4.Node → i4.K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ i4.close A w) :
    ScalarFam b7000 w T where
  scalar := id
  distinct := Set.injOn_id _
  deg_le := fun f hf => by
    have hdeg := (ht hf).1
    by_cases h0 : f = 0
    · simp [h0]
    · have hlt := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg
      change f.natDegree < 131072 at hlt
      change f.natDegree ≤ 131071
      omega
  hits := fun f hf => (ht hf).2

/-- Product bound for `GraphSurface7044.graph_surface_boundS` on any nonzero `z`-free `G ∈ Poly4`. -/
theorem graph_surface_product_boundS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_lo : b7000 ≤ k) (hk_hi : k ≤ b7000 + 4527)
    {P : Cap4} (hCh : Chamber4 P) (hPlt : P.1 < p7000)
    {G : Poly4} (hGne : G ≠ 0) (hGcap : HasCap4 G (P, 0))
    (hwt : TrueWeightLT G k p7000)
    {Γ_G : Finset α} (hsub : Γ_G ⊆ Γ)
    (honG : ∀ γ ∈ Γ_G, MvPolynomial.eval (staticJetPointS F γ) G = 0) :
    (Γ_G.card : ℚ) ≤
      (cpConst k : ℚ) * (P.1 : ℚ) ^ 2 +
        (if P.2.2.1 = 0 then 0 else Koala7044.Graph.total P k) := by
  classical
  by_cases hP2 : P.2.2.1 = 0
  · rw [ite_eq_left hP2, add_zero]
    have hcap_lo : HasCap4 G ((P.1, P.1, 0, P.1), 0) := by
      intro m hm
      have hmG := hGcap m hm
      simp only [Support4Cap, Set.mem_ofPred_eq] at hmG ⊢
      have hCh1 : P.2.1 ≤ P.1 := hCh.2.1
      omega
    exact static_lower_countS F hk_lo hk_hi hPlt hGne hcap_lo hsub honG
  · rw [ite_eq_right hP2]
    suffices hgen : ∀ (D : ℕ) (f : Poly4) (Γ_f : Finset α),
        f ≠ 0 → IsZFree f → f.totalDegree ≤ D → (exactCap4 f).1 < p7000 →
        TrueWeightLT f k p7000 → Γ_f ⊆ Γ →
        (∀ γ ∈ Γ_f, MvPolynomial.eval (staticJetPointS F γ) f = 0) →
        (Γ_f.card : ℚ) ≤
          (cpConst k : ℚ) * ((exactCap4 f).1 : ℚ) ^ 2 +
            Koala7044.Graph.total (exactCap4 f) k by
      have hleP : leCap4 (exactCap4 G) P := leCap4_exactCap4_of_hasCap4 hGcap
      have hlt_ex : (exactCap4 G).1 < p7000 := lt_of_le_of_lt hleP.1 hPlt
      have hres := hgen G.totalDegree G Γ_G hGne (isZFree_of_hasCap4 hGcap) le_rfl hlt_ex hwt hsub honG
      have hd_le : ((exactCap4 G).1 : ℚ) ≤ (P.1 : ℚ) := by exact_mod_cast hleP.1
      have hJ_le : (J4 (exactCap4 G) : ℚ) ≤ (J4 P : ℚ) := by
        exact_mod_cast J4_mono (chamber4_exactCap4 G) hCh hleP
      have hM_le : (mix (exactCap4 G) : ℚ) ≤ (mix P : ℚ) := by
        exact_mod_cast mix_mono (chamber4_exactCap4 G) hCh hleP
      have htot_le : Koala7044.Graph.total (exactCap4 G) k ≤ Koala7044.Graph.total P k := by
        unfold Koala7044.Graph.total
        have hCnn : (0 : ℚ) ≤ 5 * (Cstat k : ℚ) := by positivity
        have hknn : (0 : ℚ) ≤ ((k : ℚ) + 1) * k := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left hJ_le hCnn)
          (mul_le_mul_of_nonneg_left hM_le hknn)
      have hsq : ((exactCap4 G).1 : ℚ) ^ 2 ≤ (P.1 : ℚ) ^ 2 := by nlinarith
      exact hres.trans (add_le_add (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)) htot_le)
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro f Γ_f hfne hfZ hftd hflt hfwt hfsub honf
      have hChf := chamber4_exactCap4 f
      have htot_nn : 0 ≤ Koala7044.Graph.total (exactCap4 f) k := by
        unfold Koala7044.Graph.total
        have hJ : (0 : ℚ) ≤ (J4 (exactCap4 f) : ℚ) := by exact_mod_cast J4_nonneg hChf
        have hM : (0 : ℚ) ≤ (mix (exactCap4 f) : ℚ) := by exact_mod_cast mix_nonneg hChf
        positivity
      by_cases htd0 : f.totalDegree = 0
      · have hfC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
        have hc0 : f.coeff 0 ≠ 0 := fun h0 => hfne (by rw [hfC, h0, map_zero])
        have hemp : Γ_f = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro γ hγ; have h0 := honf γ hγ; rw [hfC, MvPolynomial.eval_C] at h0; exact hc0 h0
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
      · by_cases hirr : Irreducible f
        · by_cases hdeg2 : f.degreeOf 2 = 0
          · have hcap_lo : HasCap4 f (((exactCap4 f).1, (exactCap4 f).1, 0, (exactCap4 f).1), 0) := by
              intro m hm
              have hm_ex := hasCap4_exactCap4 hfZ m hm
              have hle2 : m 2 ≤ f.degreeOf 2 := by
                rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
              simp only [Support4Cap, Set.mem_ofPred_eq] at hm_ex ⊢
              have htd : (exactCap4 f).2.1 ≤ (exactCap4 f).1 := hChf.2.1
              omega
            have hlo_cnt := static_lower_countS F hk_lo hk_hi hflt hfne hcap_lo hfsub honf
            linarith
          · have hRE : 1 ≤ f.degreeOf 2 := Nat.pos_of_ne_zero hdeg2
            have hu1 : 1 ≤ (exactCap4 f).2.2.1 := by
              have hne_s : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hfne
              obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 2)
              have hm2 : m 2 = f.degreeOf 2 := by
                rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm
              have hle : m 2 ≤ (exactCap4 f).2.2.1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
              omega
            have hhi_cnt := graph_surface_boundS F hk_lo hk_hi hChf hu1 hflt
              hirr (hasCap4_exactCap4 hfZ) hRE hfwt hfsub honf
            have hcp_nn : (0 : ℚ) ≤ (cpConst k : ℚ) * ((exactCap4 f).1 : ℚ) ^ 2 := by positivity
            linarith
        · have hnu : ¬ IsUnit f := fun hu => by
            obtain ⟨_, hnil⟩ := MvPolynomial.isUnit_iff.mp hu
            have hfC : f = MvPolynomial.C (f.coeff 0) := by
              ext m
              by_cases hm : m = 0
              · subst hm; simp
              · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
                exact (hnil m hm).eq_zero
            apply htd0; rw [hfC, MvPolynomial.totalDegree_C]
          rw [irreducible_iff] at hirr
          push Not at hirr
          obtain ⟨f1, f2, hfac, hf1_nu, hf2_nu⟩ := hirr hnu
          have hf1_ne : f1 ≠ 0 := fun h0 => hfne (by rw [hfac, h0, zero_mul])
          have hf2_ne : f2 ≠ 0 := fun h0 => hfne (by rw [hfac, h0, mul_zero])
          have hf1_td_pos : 0 < f1.totalDegree := by
            by_contra h0; have hz : f1.totalDegree = 0 := by omega
            have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
            have hc0 : f1.coeff 0 ≠ 0 := fun h => hf1_ne (by rw [hC, h, map_zero])
            exact hf1_nu (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
          have hf2_td_pos : 0 < f2.totalDegree := by
            by_contra h0; have hz : f2.totalDegree = 0 := by omega
            have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
            have hc0 : f2.coeff 0 ≠ 0 := fun h => hf2_ne (by rw [hC, h, map_zero])
            exact hf2_nu (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
          have htd_eq : f.totalDegree = f1.totalDegree + f2.totalDegree := by
            rw [hfac]; exact MvPolynomial.totalDegree_mul_of_isDomain hf1_ne hf2_ne
          have hf1Z : IsZFree f1 := by
            have h3 : (f1 * f2).degreeOf 3 = 0 := by
              rw [← hfac, MvPolynomial.degreeOf_eq_sup]
              exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => le_of_eq (hfZ m hm))
            have hm3 := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf1_ne hf2_ne
            intro m hm
            have hle : m 3 ≤ f1.degreeOf 3 := by
              rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
            omega
          have hf2Z : IsZFree f2 := by
            have h3 : (f1 * f2).degreeOf 3 = 0 := by
              rw [← hfac, MvPolynomial.degreeOf_eq_sup]
              exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => le_of_eq (hfZ m hm))
            have hm3 := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf1_ne hf2_ne
            intro m hm
            have hle : m 3 ≤ f2.degreeOf 3 := by
              rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
            omega
          have hex_mul : exactCap4 f = addCap4 (exactCap4 f1) (exactCap4 f2) := by
            rw [hfac]; exact exactCap4_mul hf1_ne hf2_ne
          obtain ⟨hwt1, hwt2⟩ := trueWeightLT_of_dvd hf1Z hf2Z hf1_ne hf2_ne (hfac ▸ hfwt)
          let Γ1 := Γ_f.filter fun γ => MvPolynomial.eval (staticJetPointS F γ) f1 = 0
          let Γ2 := Γ_f.filter fun γ => MvPolynomial.eval (staticJetPointS F γ) f2 = 0
          have hcov : Γ_f ⊆ Γ1 ∪ Γ2 := fun γ hγ => by
            have h0 := honf γ hγ; rw [hfac, map_mul] at h0
            rcases mul_eq_zero.mp h0 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
          have hcard : (Γ_f.card : ℚ) ≤ (Γ1.card : ℚ) + (Γ2.card : ℚ) := by
            exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le Γ1 Γ2)
          have h1 := ih f1.totalDegree (by omega) f1 Γ1 hf1_ne hf1Z le_rfl
            (by rw [hex_mul] at hflt; dsimp [addCap4] at hflt; omega) hwt1
            ((Finset.filter_subset _ _).trans hfsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
          have h2 := ih f2.totalDegree (by omega) f2 Γ2 hf2_ne hf2Z le_rfl
            (by rw [hex_mul] at hflt; dsimp [addCap4] at hflt; omega) hwt2
            ((Finset.filter_subset _ _).trans hfsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
          have hJsup : (J4 (exactCap4 f1) : ℚ) + (J4 (exactCap4 f2) : ℚ) ≤ (J4 (exactCap4 f) : ℚ) := by
            rw [hex_mul]; exact_mod_cast J4_superadd (chamber4_exactCap4 f1) (chamber4_exactCap4 f2)
          have hMsup : (mix (exactCap4 f1) : ℚ) + (mix (exactCap4 f2) : ℚ) ≤ (mix (exactCap4 f) : ℚ) := by
            rw [hex_mul]; exact_mod_cast mix_superadd (chamber4_exactCap4 f1) (chamber4_exactCap4 f2)
          have htot_sup : Koala7044.Graph.total (exactCap4 f1) k + Koala7044.Graph.total (exactCap4 f2) k ≤
              Koala7044.Graph.total (exactCap4 f) k := by
            unfold Koala7044.Graph.total
            have hCnn : (0 : ℚ) ≤ 5 * (Cstat k : ℚ) := by positivity
            have hknn : (0 : ℚ) ≤ ((k : ℚ) + 1) * k := by positivity
            nlinarith
          have hdsq : ((exactCap4 f1).1 : ℚ) ^ 2 + ((exactCap4 f2).1 : ℚ) ^ 2 ≤ ((exactCap4 f).1 : ℚ) ^ 2 := by
            rw [hex_mul]; dsimp only [addCap4]; push_cast
            have hnn1 : (0 : ℚ) ≤ ((exactCap4 f1).1 : ℚ) := Nat.cast_nonneg _
            have hnn2 : (0 : ℚ) ≤ ((exactCap4 f2).1 : ℚ) := Nat.cast_nonneg _
            nlinarith
          have hcp_nn : (0 : ℚ) ≤ (cpConst k : ℚ) := Nat.cast_nonneg _
          nlinarith

/-- Integer formula for the graph-surface bound on `Jn` at `k = b7000`. -/
def graphTotalNat (P : Cap4) : ℕ :=
  (5 * (Cstat b7000 : ℤ) * J4 P + ((b7000 : ℤ) + 1) * (b7000 : ℤ) * Koala7044.Graph.mix P).toNat

def graphCommonCount (a : Jn) : ℕ :=
  cpConst b7000 * a.B ^ 2 + if a.C = 0 then 0 else graphTotalNat (jnCap4 a)

def graphNonregCount (a : Jn) : ℕ :=
  cpConst b7000 * a.B ^ 2 + ((Cstat b7000 : ℤ) * J4 (jnCap4 a)).toNat

/-- Bound on `commonMarks` via `GraphSurface7044`:
`|commonMarks| ≤ graphCommonCount (caps d.common)`. -/
theorem graph_common_count {w : i4.Node → i4.K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ i4.close A w)
    {G : Equation} (hGne : G ≠ 0) (halloc : Allocation (caps G))
    (hwt : differentialWeightedDegree i4.N G < p7000)
    (hroot : ∀ f ∈ T, differentialSpecialization G f = 0) :
    T.card ≤ graphCommonCount (caps G) := by
  let F := scalarFamOfClose ht
  have hCh : Chamber4 (jnCap4 (caps G)) :=
    chamber4_jnCap4 halloc.top_index halloc.top_total halloc.index_total
  have hPlt : (jnCap4 (caps G)).1 < p7000 := by
    have ht' := halloc.total
    dsimp only [jnCap4, p7000]
    omega
  have hG4_ne : toPoly4Q G ≠ 0 := fun h => hGne (toPoly4Q_injective (h.trans (map_zero _).symm))
  have hres := graph_surface_product_boundS F le_rfl (by omega) hCh hPlt hG4_ne
    (hasCap4_toPoly4Q G) (trueWeightLT_toPoly4Q hwt) (Finset.Subset.refl T)
    (fun f hf => (eval_toPoly4Q_eq_zero_iff G f).mpr (hroot f hf))
  have htot_eq : (if (jnCap4 (caps G)).2.2.1 = 0 then (0 : ℚ) else Koala7044.Graph.total (jnCap4 (caps G)) b7000) =
      ((if (caps G).C = 0 then 0 else graphTotalNat (jnCap4 (caps G)) : ℕ) : ℚ) := by
    change (if (caps G).C = 0 then (0 : ℚ) else Koala7044.Graph.total (jnCap4 (caps G)) b7000) = _
    split_ifs with hz
    · simp
    · unfold graphTotalNat Koala7044.Graph.total
      have hnn : 0 ≤ 5 * (Cstat b7000 : ℤ) * J4 (jnCap4 (caps G)) +
          ((b7000 : ℤ) + 1) * (b7000 : ℤ) * Koala7044.Graph.mix (jnCap4 (caps G)) := by
        have hJ := J4_nonneg hCh
        have hM := mix_nonneg hCh
        positivity
      have hcast : (((5 * (Cstat b7000 : ℤ) * J4 (jnCap4 (caps G)) +
          ((b7000 : ℤ) + 1) * (b7000 : ℤ) * Koala7044.Graph.mix (jnCap4 (caps G))).toNat : ℕ) : ℚ) =
          ((5 * (Cstat b7000 : ℤ) * J4 (jnCap4 (caps G)) +
          ((b7000 : ℤ) + 1) * (b7000 : ℤ) * Koala7044.Graph.mix (jnCap4 (caps G)) : ℤ) : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]
      push_cast; ring
  rw [htot_eq] at hres
  have hq : (T.card : ℚ) ≤ (graphCommonCount (caps G) : ℚ) := by
    unfold graphCommonCount
    push_cast
    simpa [jnCap4] using hres
  exact_mod_cast hq

/-! ### Coprimality of irreducible `G : Equation` and `pderiv (some 2) G`, and `graph_nonregular_count` -/

private lemma exists_elim_E_of_irred {G : Equation} (hGirr : Irreducible G)
    (hE1 : 1 ≤ G.degreeOf (some (Fin.last 2))) (hElt : G.degreeOf (some (Fin.last 2)) < p7000) :
    ∃ A B c : Equation, c ≠ 0 ∧ c.degreeOf (some (Fin.last 2)) = 0 ∧
      A * G + B * MvPolynomial.pderiv (some (Fin.last 2)) G = c := by
  classical
  let sw : Option (Fin 3) ≃ Fin 4 := eqToFin4.trans (Equiv.swap (2 : Fin 4) 0)
  let ψ : Equation ≃+* Polynomial (MvPolynomial (Fin 3) K) :=
    (MvPolynomial.renameEquiv K sw).toRingEquiv.trans (MvPolynomial.finSuccEquiv K 3).toRingEquiv
  let R0 := MvPolynomial (Fin 3) K
  let g : Polynomial R0 := ψ G
  have hψ_pderiv : ∀ f : Equation, ψ (MvPolynomial.pderiv (some (Fin.last 2)) f) = (ψ f).derivative := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : ψ (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
        change (MvPolynomial.finSuccEquiv K 3) (MvPolynomial.rename sw (MvPolynomial.C a)) = _
        rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        rfl
      rw [MvPolynomial.pderiv_C, map_zero, hC, Polynomial.derivative_C]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p v hp =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
        map_mul, Polynomial.derivative_mul]
      have hX : ψ (MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X v)) = (ψ (MvPolynomial.X v)).derivative := by
        rcases v with _ | i
        · rw [MvPolynomial.pderiv_X_of_ne (by decide), map_zero]
          have h1 : ψ (MvPolynomial.X none) = Polynomial.C (MvPolynomial.X 2) := by
            change (MvPolynomial.finSuccEquiv K 3) (MvPolynomial.rename sw (MvPolynomial.X none)) = _
            have hsw : sw none = (2 : Fin 3).succ := by decide
            rw [MvPolynomial.rename_X, hsw, MvPolynomial.finSuccEquiv_X_succ]
          rw [h1, Polynomial.derivative_C]
        · fin_cases i
          · change ψ (MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X (some 0))) =
              (ψ (MvPolynomial.X (some 0))).derivative
            rw [MvPolynomial.pderiv_X_of_ne (by decide), map_zero]
            have h1 : ψ (MvPolynomial.X (some 0)) = Polynomial.C (MvPolynomial.X 1) := by
              change (MvPolynomial.finSuccEquiv K 3) (MvPolynomial.rename sw (MvPolynomial.X (some 0))) = _
              have hsw : sw (some 0) = (1 : Fin 3).succ := by decide
              rw [MvPolynomial.rename_X, hsw, MvPolynomial.finSuccEquiv_X_succ]
            rw [h1, Polynomial.derivative_C]
          · change ψ (MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X (some 1))) =
              (ψ (MvPolynomial.X (some 1))).derivative
            rw [MvPolynomial.pderiv_X_of_ne (by decide), map_zero]
            have h1 : ψ (MvPolynomial.X (some 1)) = Polynomial.C (MvPolynomial.X 0) := by
              change (MvPolynomial.finSuccEquiv K 3) (MvPolynomial.rename sw (MvPolynomial.X (some 1))) = _
              have hsw : sw (some 1) = (0 : Fin 3).succ := by decide
              rw [MvPolynomial.rename_X, hsw, MvPolynomial.finSuccEquiv_X_succ]
            rw [h1, Polynomial.derivative_C]
          · change ψ (MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X (some (Fin.last 2)))) =
              (ψ (MvPolynomial.X (some (Fin.last 2)))).derivative
            rw [MvPolynomial.pderiv_X_self, map_one]
            have h1 : ψ (MvPolynomial.X (some (Fin.last 2))) = Polynomial.X := by
              change (MvPolynomial.finSuccEquiv K 3) (MvPolynomial.rename sw (MvPolynomial.X (some (Fin.last 2)))) = _
              have hsw : sw (some (Fin.last 2)) = 0 := by decide
              rw [MvPolynomial.rename_X, hsw, MvPolynomial.finSuccEquiv_X_zero]
            rw [h1, Polynomial.derivative_X]
      rw [hX]; ring
  have hψ_deg : ∀ f : Equation, (ψ f).natDegree = f.degreeOf (some (Fin.last 2)) := by
    intro f
    have hsw0 : sw (some (Fin.last 2)) = 0 := by decide
    have h := MvPolynomial.degreeOf_rename_of_injective (p := f) sw.injective (some (Fin.last 2))
    rw [hsw0] at h
    change ((MvPolynomial.finSuccEquiv K 3) ((MvPolynomial.renameEquiv K sw) f)).natDegree = _
    rw [MvPolynomial.natDegree_finSuccEquiv, MvPolynomial.renameEquiv_apply, h]
  have hg_irr : Irreducible g := (MulEquiv.irreducible_iff ψ.toMulEquiv).mpr hGirr
  have hg_deg1 : 1 ≤ g.natDegree := by rw [hψ_deg]; exact hE1
  have hg_deglt : g.natDegree < p7000 := by rw [hψ_deg]; exact hElt
  have hg_prim : g.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    obtain ⟨q, hq⟩ := hr
    rcases hg_irr.isUnit_or_isUnit hq with hu | hu
    · exact Polynomial.isUnit_C.mp hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hne_r : r ≠ 0 := fun h => hg_irr.ne_zero (by rw [hq, h, map_zero, zero_mul])
      have hdg : g.natDegree = (Polynomial.C r).natDegree + q.natDegree := by
        rw [hq]; exact Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hne_r) hu.ne_zero
      rw [Polynomial.natDegree_C, h0] at hdg; omega
  let FR := FractionRing R0
  let ιR : R0 →+* FR := algebraMap R0 FR
  have hgF_irr : Irreducible (g.map ιR) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hg_prim).mp hg_irr
  have hgF_deg : (g.map ιR).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R0 FR) g
  have hcharFR : CharP FR p7000 := by
    have hK : CharP K p7000 := by unfold p7000; infer_instance
    have hR0 : CharP R0 p7000 := inferInstance
    exact charP_of_injective_algebraMap (IsFractionRing.injective R0 FR) p7000
  have hgF'_ne : (g.map ιR).derivative ≠ 0 := by
    intro h0
    have hlc := congrArg (fun p : Polynomial FR => p.coeff ((g.map ιR).natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hlc
    have hsub : (g.map ιR).natDegree - 1 + 1 = (g.map ιR).natDegree := by omega
    have hsub_cast : (((g.map ιR).natDegree - 1 : ℕ) : FR) + 1 = ((g.map ιR).natDegree : FR) := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, hsub]
    rw [hsub, hsub_cast] at hlc
    have hne_lc : (g.map ιR).coeff (g.map ιR).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hgF_irr.ne_zero
    have hcast_ne : (((g.map ιR).natDegree : ℕ) : FR) ≠ 0 := by
      intro hz
      have hdvd := (CharP.cast_eq_zero_iff FR p7000 _).mp hz
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    exact (mul_eq_zero.mp hlc).elim hne_lc hcast_ne
  have hgF'_deg : (g.map ιR).derivative.natDegree < (g.map ιR).natDegree :=
    lt_of_le_of_lt (Polynomial.natDegree_derivative_le _) (by omega)
  have hndvd : ¬ (g.map ιR ∣ (g.map ιR).derivative) := by
    rintro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := fun h0 => hgF'_ne (by rw [hq, h0, mul_zero])
    have hm := Polynomial.natDegree_mul hgF_irr.ne_zero hq_ne
    rw [← hq] at hm; omega
  have hcop : IsCoprime (g.map ιR) (g.map ιR).derivative :=
    (hgF_irr.coprime_iff_not_dvd).mpr hndvd
  obtain ⟨aF, bF, habF⟩ := hcop
  -- Clear denominators of `aF` and `bF` over `R0`:
  have hclear : ∀ p : Polynomial FR, ∃ (d : R0) (p0 : Polynomial R0), d ≠ 0 ∧ p0.map ιR = Polynomial.C (ιR d) * p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 h1 h2 =>
      obtain ⟨d1, q1, hd1, hq1⟩ := h1
      obtain ⟨d2, q2, hd2, hq2⟩ := h2
      refine ⟨d1 * d2, Polynomial.C d2 * q1 + Polynomial.C d1 * q2, mul_ne_zero hd1 hd2, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        hq1, hq2, map_mul, Polynomial.C_mul]
      ring
    | monomial n x =>
      obtain ⟨⟨num, den⟩, hmk⟩ := IsLocalization.surj (nonZeroDivisors R0) x
      refine ⟨den.1, Polynomial.monomial n num, mem_nonZeroDivisors_iff_ne_zero.mp den.2, ?_⟩
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← mul_assoc, ← map_mul, show ιR den.1 * x = ιR num from by rw [mul_comm]; exact hmk]
  obtain ⟨da, a0, hda, ha0⟩ := hclear aF
  obtain ⟨db, b0, hdb, hb0⟩ := hclear bF
  let d : R0 := da * db
  let A0 : Polynomial R0 := Polynomial.C db * a0
  let B0 : Polynomial R0 := Polynomial.C da * b0
  have hd_ne : d ≠ 0 := mul_ne_zero hda hdb
  have hcomb : A0 * g + B0 * g.derivative = Polynomial.C d := by
    apply Polynomial.map_injective ιR (IsFractionRing.injective R0 FR)
    rw [Polynomial.map_add, Polynomial.map_mul (f := ιR) (p := A0) (q := g),
      Polynomial.map_mul (f := ιR) (p := B0) (q := g.derivative), ← Polynomial.derivative_map]
    have hA0 : A0.map ιR = Polynomial.C (ιR db) * (Polynomial.C (ιR da) * aF) := by
      dsimp only [A0]; rw [Polynomial.map_mul, Polynomial.map_C, ha0]
    have hB0 : B0.map ιR = Polynomial.C (ιR da) * (Polynomial.C (ιR db) * bF) := by
      dsimp only [B0]; rw [Polynomial.map_mul, Polynomial.map_C, hb0]
    have hdC : (Polynomial.C d).map ιR = Polynomial.C (ιR da) * Polynomial.C (ιR db) := by
      dsimp only [d]; rw [Polynomial.map_C, map_mul, Polynomial.C_mul]
    rw [hA0, hB0, hdC]
    calc Polynomial.C (ιR db) * (Polynomial.C (ιR da) * aF) * g.map ιR +
          Polynomial.C (ιR da) * (Polynomial.C (ιR db) * bF) * (g.map ιR).derivative
        = Polynomial.C (ιR da) * Polynomial.C (ιR db) * (aF * g.map ιR + bF * (g.map ιR).derivative) := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
              mul_comm (Polynomial.C (ιR db)) (Polynomial.C (ιR da))]
      _ = Polynomial.C (ιR da) * Polynomial.C (ιR db) * 1 := by rw [habF]
      _ = Polynomial.C (ιR da) * Polynomial.C (ιR db) := mul_one _
  refine ⟨ψ.symm A0, ψ.symm B0, ψ.symm (Polynomial.C d), ?_, ?_, ?_⟩
  · intro h0
    have := congrArg ψ h0
    rw [ψ.apply_symm_apply, map_zero] at this
    exact hd_ne (Polynomial.C_eq_zero.mp this)
  · rw [← hψ_deg, ψ.apply_symm_apply, Polynomial.natDegree_C]
  · apply ψ.injective
    rw [map_add, map_mul, ψ.apply_symm_apply, map_mul, ψ.apply_symm_apply, ψ.apply_symm_apply,
      hψ_pderiv]
    exact hcomb

/-- Bound on singular roots of an irreducible `G : Equation` (`G = 0` and `pderiv (some 2) G = 0`). -/
private lemma irred_nonregular_bound {w : i4.Node → i4.K} {Γ : Finset (Polynomial K)}
    (F : ScalarFam b7000 w Γ) (hFid : F.scalar = id)
    {G : Equation} (hGirr : Irreducible G)
    (hGlt : (exactCap4 (toPoly4Q G)).1 < p7000)
    {Γ_G : Finset (Polynomial K)} (hsub : Γ_G ⊆ Γ)
    (honG : ∀ f ∈ Γ_G, differentialSpecialization G f = 0)
    (honS : ∀ f ∈ Γ_G, differentialSpecialization (separant G (Fin.last 2)) f = 0) :
    (Γ_G.card : ℚ) ≤
      (cpConst b7000 : ℚ) * ((exactCap4 (toPoly4Q G)).1 : ℚ) ^ 2 +
        (Cstat b7000 : ℚ) * (J4 (exactCap4 (toPoly4Q G)) : ℚ) := by
  classical
  have hpt : ∀ f : Polynomial K, staticJetPointS F f = polyJetPoint (liftPoly f) := fun f => by
    simp [staticJetPointS, polyJetPoint, hFid]
  let G4 := toPoly4Q G
  have hG4_ne : G4 ≠ 0 := fun h => hGirr.ne_zero (toPoly4Q_injective (h.trans (map_zero _).symm))
  have hG4_Z : IsZFree G4 := isZFree_toPoly4Q G
  set PG := exactCap4 G4
  have hChG : Chamber4 PG := chamber4_exactCap4 G4
  have hJ4G_nn : (0 : ℚ) ≤ (J4 PG : ℚ) := by exact_mod_cast J4_nonneg hChG
  by_cases hE0 : G.degreeOf (some (Fin.last 2)) = 0
  · -- `G` is `E`-free, so `G4` is `E`-free!
    have hG4_E0 : ∀ m ∈ G4.support, m 2 = 0 := by
      intro m hm
      have hcap := hasCap4_toPoly4Q G m hm
      simp only [Support4Cap, Set.mem_ofPred_eq, jnCap4] at hcap
      have hC0 : (caps G).C = 0 := hE0
      omega
    have hcap_lo : HasCap4 G4 ((PG.1, PG.1, 0, PG.1), 0) := by
      intro m hm
      have hm_ex : m ∈ Support4Cap PG.1 PG.2.1 PG.2.2.1 PG.2.2.2 0 := hasCap4_exactCap4 hG4_Z m hm
      have hm2 := hG4_E0 m hm
      have htd : PG.2.1 ≤ PG.1 := hChG.2.1
      simp only [Support4Cap, Set.mem_ofPred_eq] at hm_ex ⊢
      omega
    have hlo := static_lower_countS F le_rfl (by omega) hGlt hG4_ne hcap_lo hsub
      (fun f hf => by rw [hpt f]; exact (eval_toPoly4Q_eq_zero_iff G f).mpr (honG f hf))
    have hCnn : (0 : ℚ) ≤ (Cstat b7000 : ℚ) * (J4 PG : ℚ) := mul_nonneg (Nat.cast_nonneg _) hJ4G_nn
    linarith
  · have hE1 : 1 ≤ G.degreeOf (some (Fin.last 2)) := Nat.pos_of_ne_zero hE0
    have hElt : G.degreeOf (some (Fin.last 2)) < p7000 := by
      have hG4_deg : G4.degreeOf 2 = G.degreeOf (some (Fin.last 2)) := by
        have hle1 : G4.degreeOf 2 ≤ G.degreeOf (some (Fin.last 2)) := by
          rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro m hm
          exact (hasCap4_toPoly4Q G m hm).2.1
        have hle2 : G.degreeOf (some (Fin.last 2)) ≤ G4.degreeOf 2 := by
          have hne_s : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hGirr.ne_zero
          obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Option (Fin 3) →₀ ℕ => s (some (Fin.last 2)))
          have hu2 : u (some (Fin.last 2)) = G.degreeOf (some (Fin.last 2)) := by
            rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm
          -- Show `e = (u (some 0), u (some 1), u (some 2), 0) ∈ G4.support`!
          let e : Fin 4 →₀ ℕ := Finsupp.single 0 (u (some 0)) + Finsupp.single 1 (u (some 1)) + Finsupp.single 2 (u (some 2))
          have he_mem : e ∈ G4.support := by
            rw [MvPolynomial.mem_support_iff]
            intro hc0
            -- Same fiber extraction as `embedL4_injective` shows `u ∈ G.support` forces `G4.coeff e ≠ 0`!
            have hpoly0 : (∑ v ∈ (eqToL4 G).support.filter
                (fun v => v 0 = u (some 0) ∧ v 1 = u (some 1) ∧ v 2 = u (some 2)),
                Polynomial.monomial (v 3) ((eqToL4 G).coeff v)) = 0 := by
              have hcoeff : G4.coeff e = algebraMap (Polynomial L) BaseField
                  (∑ v ∈ (eqToL4 G).support.filter
                    (fun v => v 0 = u (some 0) ∧ v 1 = u (some 1) ∧ v 2 = u (some 2)),
                    Polynomial.monomial (v 3) ((eqToL4 G).coeff v)) := by
                dsimp only [G4, toPoly4Q]
                conv_lhs => rw [RingHom.comp_apply, (eqToL4 G).as_sum, map_sum, MvPolynomial.coeff_sum]
                rw [map_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [embedL4_monomial, MvPolynomial.coeff_monomial]
                have heq : (Finsupp.single (0 : Fin 4) (v 0) + Finsupp.single 1 (v 1) + Finsupp.single 2 (v 2) = e) ↔
                    (v 0 = u (some 0) ∧ v 1 = u (some 1) ∧ v 2 = u (some 2)) := by
                  constructor
                  · intro h; refine ⟨?_, ?_, ?_⟩
                    · have := congrFun (congrArg DFunLike.coe h) 0; simpa [e] using this
                    · have := congrFun (congrArg DFunLike.coe h) 1; simpa [e] using this
                    · have := congrFun (congrArg DFunLike.coe h) 2; simpa [e] using this
                  · rintro ⟨h0', h1', h2'⟩; dsimp only [e]; rw [h0', h1', h2']
                by_cases h1' : Finsupp.single (0 : Fin 4) (v 0) + Finsupp.single 1 (v 1) + Finsupp.single 2 (v 2) = e
                · rw [ite_eq_left h1', ite_eq_left (heq.mp h1')]
                · rw [ite_eq_right h1', ite_eq_right (fun h => h1' (heq.mpr h))]
              rw [hc0] at hcoeff
              exact IsFractionRing.injective (Polynomial L) BaseField (hcoeff.symm.trans (map_zero _).symm)
            let m0 := Finsupp.mapDomain eqToFin4 u
            have hm0_0 : m0 0 = u (some 0) := Finsupp.mapDomain_apply_of_injective eqToFin4.injective u (some 0)
            have hm0_1 : m0 1 = u (some 1) := Finsupp.mapDomain_apply_of_injective eqToFin4.injective u (some 1)
            have hm0_2 : m0 2 = u (some 2) := Finsupp.mapDomain_apply_of_injective eqToFin4.injective u (some 2)
            have hm0_supp : m0 ∈ (eqToL4 G).support := by
              dsimp only [eqToL4, m0]
              rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                MvPolynomial.support_rename_of_injective eqToFin4.injective,
                MvPolynomial.support_map_of_injective _ (algebraMap K L).injective]
              exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
            have hcm := congrArg (fun p : Polynomial L => p.coeff (m0 3)) hpoly0
            rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcm
            simp_rw [Polynomial.coeff_monomial] at hcm
            rw [Finset.sum_eq_single m0] at hcm
            · exact MvPolynomial.mem_support_iff.mp hm0_supp (by simpa using hcm)
            · intro v hv hvm
              have hvf := (Finset.mem_filter.mp hv).2
              have hv3 : v 3 ≠ m0 3 := by
                intro h3; apply hvm; ext i; fin_cases i
                · exact hvf.1.trans hm0_0.symm
                · exact hvf.2.1.trans hm0_1.symm
                · exact hvf.2.2.trans hm0_2.symm
                · exact h3
              simp [hv3]
            · intro hnot
              exact (hnot (Finset.mem_filter.mpr ⟨hm0_supp, hm0_0, hm0_1, hm0_2⟩)).elim
          have hle_e := MvPolynomial.le_degreeOf_of_mem_support 2 he_mem
          have he2 : e 2 = u (some (Fin.last 2)) := by simp [e]
          omega
        omega
      have hle_PG : G4.degreeOf 2 ≤ PG.1 := by
        have h1 : G4.degreeOf 2 ≤ PG.2.2.1 := by
          rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro m hm
          exact (hasCap4_exactCap4 hG4_Z m hm).2.1
        have h2 : PG.2.2.1 ≤ PG.1 := hChG.1.trans hChG.2.1
        omega
      omega
    obtain ⟨A, B, c, hc_ne, hc_E0, hbez⟩ := exists_elim_E_of_irred hGirr hE1 hElt
    let SG : Poly4 := MvPolynomial.pderiv 2 G4
    have hSG_eq : SG = toPoly4Q (separant G (Fin.last 2)) := (toPoly4Q_pderiv_some2 G).symm
    have hSG_cap : HasCap4 SG (PG, 0) := by
      rcases hPG : PG with ⟨d, t, u, w⟩
      have hGcap : HasCap4 G4 ((d, t, u, w), 0) := hPG ▸ hasCap4_exactCap4 hG4_Z
      exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl)
        (hasCap4_pderiv_2 hGcap)
    have hbez4 : toPoly4Q A * G4 + toPoly4Q B * SG = toPoly4Q c := by
      have h := congrArg toPoly4Q hbez
      rw [map_add, map_mul, map_mul, toPoly4Q_pderiv_some2] at h
      exact h
    have hc4_ne : toPoly4Q c ≠ 0 := fun h => hc_ne (toPoly4Q_injective (h.trans (map_zero _).symm))
    have hc4_E0 : (toPoly4Q c).degreeOf 2 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le
      intro m hm
      have hcap := hasCap4_toPoly4Q c m hm
      have hC0 : (caps c).C = 0 := hc_E0
      simp only [Support4Cap, Set.mem_ofPred_eq, jnCap4] at hcap
      omega
    have hSG_not_SR : ∀ {R : Poly4}, Irreducible R → IsZFree R → R ∣ G4 → 1 ≤ R.degreeOf 2 →
        SG ∉ staticSurfaceIdeal R := by
      intro R hRirr hRZ hRdvd hRE hmem
      let ev3 : Poly4 →ₐ[BaseField] Poly4 := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
      have hev3_zf : ∀ f : Poly4, IsZFree f → ev3 f = f := fun f hf => by
        conv_rhs => rw [← f.support_sum_monomial_coeff]
        conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm3 : m 3 = 0 := hf m hm
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_four, hm3, pow_zero, mul_one]; simp [ev3]
      rw [staticSurfaceIdeal, Ideal.mem_span_pair] at hmem
      obtain ⟨u, v, huv⟩ := hmem
      have hdiv := congrArg ev3 huv
      rw [hev3_zf SG (isZFree_pderiv hG4_Z 2), map_add, map_mul, map_mul, hev3_zf R hRZ,
        show ev3 (MvPolynomial.X 3) = 0 by simp [ev3], mul_zero, add_zero] at hdiv
      have hR_dvd_SG : R ∣ SG := ⟨ev3 u, by rw [← hdiv, mul_comm]⟩
      have hR_dvd_c : R ∣ toPoly4Q c := by
        rw [← hbez4]
        exact dvd_add (dvd_mul_of_dvd_right hRdvd _) (dvd_mul_of_dvd_right hR_dvd_SG _)
      obtain ⟨q, hq⟩ := hR_dvd_c
      have hq_ne : q ≠ 0 := fun h0 => hc4_ne (by rw [hq, h0, mul_zero])
      have hmul := MvPolynomial.degreeOf_mul_eq (n := (2 : Fin 4)) hRirr.ne_zero hq_ne
      rw [← hq, hc4_E0] at hmul; omega
    -- Strong induction over divisors `f ∣ G4` bounding `|Γ_f| ≤ cpConst * d_f^2 + Cstat * M4(P_f, PG, PG)`!
    suffices hdiv_bound : ∀ (D : ℕ) (f : Poly4) (Γ_f : Finset (Polynomial K)),
        f ≠ 0 → IsZFree f → f ∣ G4 → f.totalDegree ≤ D → Γ_f ⊆ Γ →
        (∀ γ ∈ Γ_f, MvPolynomial.eval (staticJetPointS F γ) f = 0) →
        (∀ γ ∈ Γ_f, MvPolynomial.eval (staticJetPointS F γ) SG = 0) →
        (Γ_f.card : ℚ) ≤
          (cpConst b7000 : ℚ) * ((exactCap4 f).1 : ℚ) ^ 2 +
            (Cstat b7000 : ℚ) * (M4 (exactCap4 f) PG PG : ℚ) by
      have hres := hdiv_bound G4.totalDegree G4 Γ_G hG4_ne hG4_Z dvd_rfl le_rfl hsub
        (fun f hf => by rw [hpt f]; exact (eval_toPoly4Q_eq_zero_iff G f).mpr (honG f hf))
        (fun f hf => by rw [hSG_eq, hpt f]; exact (eval_toPoly4Q_eq_zero_iff _ f).mpr (honS f hf))
      rwa [M4_diag] at hres
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro f Γ_f hfne hfZ hfdvd hftd hfsub honf honSG
      have hChf := chamber4_exactCap4 f
      have hle_fG : leCap4 (exactCap4 f) PG := by
        obtain ⟨q, hq⟩ := hfdvd
        have hq_ne : q ≠ 0 := fun h0 => hG4_ne (by rw [hq, h0, mul_zero])
        have hex := exactCap4_mul hfne hq_ne
        rw [← hq] at hex
        change leCap4 (exactCap4 f) (exactCap4 G4)
        rw [hex]; unfold leCap4 addCap4; dsimp only; omega
      have hflt : (exactCap4 f).1 < p7000 := lt_of_le_of_lt hle_fG.1 hGlt
      have hMf_nn : (0 : ℚ) ≤ (M4 (exactCap4 f) PG PG : ℚ) := by
        exact_mod_cast M4_nonneg hChf hChG hChG
      by_cases htd0 : f.totalDegree = 0
      · have hfC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
        have hc0 : f.coeff 0 ≠ 0 := fun h0 => hfne (by rw [hfC, h0, map_zero])
        have hemp : Γ_f = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro γ hγ; have h0 := honf γ hγ; rw [hfC, MvPolynomial.eval_C] at h0; exact hc0 h0
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      · by_cases hirr : Irreducible f
        · by_cases hdeg2 : f.degreeOf 2 = 0
          · have hcap_lo : HasCap4 f (((exactCap4 f).1, (exactCap4 f).1, 0, (exactCap4 f).1), 0) := by
              intro m hm
              have hm_ex := hasCap4_exactCap4 hfZ m hm
              have hle2 : m 2 ≤ f.degreeOf 2 := by
                rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
              simp only [Support4Cap, Set.mem_ofPred_eq] at hm_ex ⊢
              have htd : (exactCap4 f).2.1 ≤ (exactCap4 f).1 := hChf.2.1
              omega
            have hlo_cnt := static_lower_countS F le_rfl (by omega) hflt hfne hcap_lo hfsub honf
            have hCnn : (0 : ℚ) ≤ (Cstat b7000 : ℚ) * (M4 (exactCap4 f) PG PG : ℚ) :=
              mul_nonneg (Nat.cast_nonneg _) hMf_nn
            linarith
          · have hRE : 1 ≤ f.degreeOf 2 := Nat.pos_of_ne_zero hdeg2
            have hu1 : 1 ≤ (exactCap4 f).2.2.1 := by
              have hne_s : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hfne
              obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 2)
              have hm2 : m 2 = f.degreeOf 2 := by
                rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm
              have hle : m 2 ≤ (exactCap4 f).2.2.1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
              omega
            have hsep := graph_separant_boundS F le_rfl (by omega) hChf hChG hu1 hflt
              hirr (hasCap4_exactCap4 hfZ) hSG_cap (hSG_not_SR hirr hfZ hfdvd hRE)
              hfsub honf honSG
            have hMle : (M4 (exactCap4 f) (exactCap4 f) PG : ℚ) ≤ (M4 (exactCap4 f) PG PG : ℚ) := by
              exact_mod_cast M4_mono hChf hChf hChf hChG hChG hChG (leCap4_refl _) hle_fG (leCap4_refl _)
            have hCnn : (0 : ℚ) ≤ (Cstat b7000 : ℚ) := Nat.cast_nonneg _
            have hcp_nn : (0 : ℚ) ≤ (cpConst b7000 : ℚ) * ((exactCap4 f).1 : ℚ) ^ 2 := by positivity
            nlinarith
        · have hnu : ¬ IsUnit f := fun hu => by
            obtain ⟨_, hnil⟩ := MvPolynomial.isUnit_iff.mp hu
            have hfC : f = MvPolynomial.C (f.coeff 0) := by
              ext m
              by_cases hm : m = 0
              · subst hm; simp
              · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
                exact (hnil m hm).eq_zero
            apply htd0; rw [hfC, MvPolynomial.totalDegree_C]
          rw [irreducible_iff] at hirr
          push Not at hirr
          obtain ⟨f1, f2, hfac, hf1_nu, hf2_nu⟩ := hirr hnu
          have hf1_ne : f1 ≠ 0 := fun h0 => hfne (by rw [hfac, h0, zero_mul])
          have hf2_ne : f2 ≠ 0 := fun h0 => hfne (by rw [hfac, h0, mul_zero])
          have hf1_td_pos : 0 < f1.totalDegree := by
            by_contra h0; have hz : f1.totalDegree = 0 := by omega
            have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
            have hc0 : f1.coeff 0 ≠ 0 := fun h => hf1_ne (by rw [hC, h, map_zero])
            exact hf1_nu (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
          have hf2_td_pos : 0 < f2.totalDegree := by
            by_contra h0; have hz : f2.totalDegree = 0 := by omega
            have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
            have hc0 : f2.coeff 0 ≠ 0 := fun h => hf2_ne (by rw [hC, h, map_zero])
            exact hf2_nu (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
          have htd_eq : f.totalDegree = f1.totalDegree + f2.totalDegree := by
            rw [hfac]; exact MvPolynomial.totalDegree_mul_of_isDomain hf1_ne hf2_ne
          have hf1Z : IsZFree f1 := by
            have h3 : (f1 * f2).degreeOf 3 = 0 := by
              rw [← hfac, MvPolynomial.degreeOf_eq_sup]
              exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => le_of_eq (hfZ m hm))
            have hm3 := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf1_ne hf2_ne
            intro m hm
            have hle : m 3 ≤ f1.degreeOf 3 := by
              rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
            omega
          have hf2Z : IsZFree f2 := by
            have h3 : (f1 * f2).degreeOf 3 = 0 := by
              rw [← hfac, MvPolynomial.degreeOf_eq_sup]
              exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => le_of_eq (hfZ m hm))
            have hm3 := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf1_ne hf2_ne
            intro m hm
            have hle : m 3 ≤ f2.degreeOf 3 := by
              rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
            omega
          have hex_mul : exactCap4 f = addCap4 (exactCap4 f1) (exactCap4 f2) := by
            rw [hfac]; exact exactCap4_mul hf1_ne hf2_ne
          let Γ1 := Γ_f.filter fun γ => MvPolynomial.eval (staticJetPointS F γ) f1 = 0
          let Γ2 := Γ_f.filter fun γ => MvPolynomial.eval (staticJetPointS F γ) f2 = 0
          have hcov : Γ_f ⊆ Γ1 ∪ Γ2 := fun γ hγ => by
            have h0 := honf γ hγ; rw [hfac, map_mul] at h0
            rcases mul_eq_zero.mp h0 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
          have hcard : (Γ_f.card : ℚ) ≤ (Γ1.card : ℚ) + (Γ2.card : ℚ) := by
            exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le Γ1 Γ2)
          have h1 := ih f1.totalDegree (by omega) f1 Γ1 hf1_ne hf1Z
            ((dvd_mul_right f1 f2).trans (hfac ▸ hfdvd)) le_rfl
            ((Finset.filter_subset _ _).trans hfsub)
            (fun γ hγ => (Finset.mem_filter.mp hγ).2)
            (fun γ hγ => honSG γ (Finset.mem_filter.mp hγ).1)
          have h2 := ih f2.totalDegree (by omega) f2 Γ2 hf2_ne hf2Z
            ((dvd_mul_left f2 f1).trans (hfac ▸ hfdvd)) le_rfl
            ((Finset.filter_subset _ _).trans hfsub)
            (fun γ hγ => (Finset.mem_filter.mp hγ).2)
            (fun γ hγ => honSG γ (Finset.mem_filter.mp hγ).1)
          have hMadd : (M4 (exactCap4 f1) PG PG : ℚ) + (M4 (exactCap4 f2) PG PG : ℚ) =
              (M4 (exactCap4 f) PG PG : ℚ) := by
            rw [hex_mul, M4_add_left]; push_cast; rfl
          have hdsq : ((exactCap4 f1).1 : ℚ) ^ 2 + ((exactCap4 f2).1 : ℚ) ^ 2 ≤ ((exactCap4 f).1 : ℚ) ^ 2 := by
            rw [hex_mul]; dsimp only [addCap4]; push_cast
            have hnn1 : (0 : ℚ) ≤ ((exactCap4 f1).1 : ℚ) := Nat.cast_nonneg _
            have hnn2 : (0 : ℚ) ≤ ((exactCap4 f2).1 : ℚ) := Nat.cast_nonneg _
            nlinarith
          have hcp_nn : (0 : ℚ) ≤ (cpConst b7000 : ℚ) := Nat.cast_nonneg _
          nlinarith

/-- Bound on nonregular roots `V` of `Q` (`differentialSpecialization Q f = 0 ∧ ¬ ae8 Q f`):
`V.card ≤ graphNonregCount smallCaps`. -/
theorem graph_nonregular_count {w : i4.Node → i4.K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ i4.close A w)
    {Q : Equation} (hQ : i4.ato small Q)
    (hroot : ∀ f ∈ T, differentialSpecialization Q f = 0 ∧ ¬ i4.ae8 Q f) :
    T.card ≤ graphNonregCount smallCaps := by
  classical
  let _ : StrongNormalizationMonoid Equation := UniqueFactorizationMonoid.strongNormalizationMonoid
  let F := scalarFamOfClose ht
  let Sfac : Finset Equation := (normalizedFactors Q).toFinset
  have hprod_dvd : (∏ G ∈ Sfac, G) ∣ Q :=
    (Multiset.toFinset_prod_dvd_prod (normalizedFactors Q)).trans (prod_normalizedFactors hQ.1).dvd
  have hQ4_ne : toPoly4Q Q ≠ 0 := fun h => hQ.1 (toPoly4Q_injective (h.trans (map_zero _).symm))
  have hPsmall_ch : Chamber4 (jnCap4 smallCaps) := by
    unfold Chamber4 jnCap4 smallCaps; decide
  have hQ_cap : HasCap4 (toPoly4Q Q) (jnCap4 smallCaps, 0) := by
    refine hasCap4_mono ?_ (hasCap4_toPoly4Q Q)
    unfold leClass4 leCap4 jnCap4 smallCaps
    dsimp only
    have hB : (caps Q).B ≤ 1294 := hQ.2.1
    have hJ : (caps Q).J ≤ 420 := hQ.2.2.1
    have hC : (caps Q).C ≤ 192 := hQ.2.2.2
    refine ⟨⟨hB, ?_, hC, hJ⟩, le_rfl⟩
    omega
  have hle_Q : leCap4 (exactCap4 (toPoly4Q Q)) (jnCap4 smallCaps) :=
    leCap4_exactCap4_of_hasCap4 hQ_cap
  have hQlt : (exactCap4 (toPoly4Q Q)).1 < p7000 := by
    have h1 := hle_Q.1
    dsimp only [jnCap4, smallCaps, p7000] at h1 ⊢; omega
  have hcov : T ⊆ Sfac.biUnion fun G => T.filter fun f => differentialSpecialization G f = 0 := by
    intro f hf
    have hQf : differentialSpecialization Q f = 0 := (hroot f hf).1
    obtain ⟨u, hu⟩ := prod_normalizedFactors hQ.1
    have hprod_ev := congrArg (differentialSpecializationHom f) hu
    rw [map_mul, show differentialSpecializationHom f Q = 0 from hQf] at hprod_ev
    have hu_ne : differentialSpecializationHom f (u : Equation) ≠ 0 :=
      (u.isUnit.map (differentialSpecializationHom f).toRingHom).ne_zero
    have hms_zero : ((normalizedFactors Q).map (differentialSpecializationHom f)).prod = 0 := by
      have h1 := (mul_eq_zero.mp hprod_ev).resolve_right hu_ne
      rwa [map_multiset_prod] at h1
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hms_zero
    obtain ⟨G, hGmem, hGf⟩ := hms_zero
    exact Finset.mem_biUnion.mpr ⟨G, Multiset.mem_toFinset.mpr hGmem,
      Finset.mem_filter.mpr ⟨hf, hGf⟩⟩
  have hcard_sum : (T.card : ℚ) ≤
      ∑ G ∈ Sfac, ((T.filter fun f => differentialSpecialization G f = 0).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  -- Superadditivity of `exactCap4` over `Sfac`:
  have hex_prod : ∀ s : Finset Equation, (∀ G ∈ s, G ≠ 0) →
      (∑ G ∈ s, ((exactCap4 (toPoly4Q G)).1 : ℚ) ^ 2) ≤ ((exactCap4 (toPoly4Q (∏ G ∈ s, G))).1 : ℚ) ^ 2 ∧
      (∑ G ∈ s, (J4 (exactCap4 (toPoly4Q G)) : ℚ)) ≤ (J4 (exactCap4 (toPoly4Q (∏ G ∈ s, G))) : ℚ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty, Finset.prod_empty, map_one]
      refine ⟨by positivity, ?_⟩
      exact_mod_cast J4_nonneg (chamber4_exactCap4 1)
    | insert a s ha ih =>
      intro hne
      have ha_ne : a ≠ 0 := hne a (Finset.mem_insert_self a s)
      have hs_ne : ∀ G ∈ s, G ≠ 0 := fun G hG => hne G (Finset.mem_insert_of_mem hG)
      have hp_ne : (∏ G ∈ s, G) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
      have ha4_ne : toPoly4Q a ≠ 0 := fun h => ha_ne (toPoly4Q_injective (h.trans (map_zero _).symm))
      have hp4_ne : toPoly4Q (∏ G ∈ s, G) ≠ 0 := fun h => hp_ne (toPoly4Q_injective (h.trans (map_zero _).symm))
      obtain ⟨ih1, ih2⟩ := ih hs_ne
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, map_mul,
        exactCap4_mul ha4_ne hp4_ne]
      refine ⟨?_, ?_⟩
      · dsimp only [addCap4]; push_cast
        have hn1 : (0 : ℚ) ≤ ((exactCap4 (toPoly4Q a)).1 : ℚ) := Nat.cast_nonneg _
        have hn2 : (0 : ℚ) ≤ ((exactCap4 (toPoly4Q (∏ G ∈ s, G))).1 : ℚ) := Nat.cast_nonneg _
        nlinarith
      · have hsup := J4_superadd (chamber4_exactCap4 (toPoly4Q a)) (chamber4_exactCap4 (toPoly4Q (∏ G ∈ s, G)))
        have hsupQ : (J4 (exactCap4 (toPoly4Q a)) : ℚ) + (J4 (exactCap4 (toPoly4Q (∏ G ∈ s, G))) : ℚ) ≤
            (J4 (addCap4 (exactCap4 (toPoly4Q a)) (exactCap4 (toPoly4Q (∏ G ∈ s, G)))) : ℚ) := by
          exact_mod_cast hsup
        linarith
  have hSfac_ne : ∀ G ∈ Sfac, G ≠ 0 := fun G hG =>
    (irreducible_of_normalized_factor G (Multiset.mem_toFinset.mp hG)).ne_zero
  obtain ⟨hsum_d2, hsum_J4⟩ := hex_prod Sfac hSfac_ne
  have hprod_le_Q : leCap4 (exactCap4 (toPoly4Q (∏ G ∈ Sfac, G))) (exactCap4 (toPoly4Q Q)) := by
    obtain ⟨q, hq⟩ := hprod_dvd
    have hp4_ne : toPoly4Q (∏ G ∈ Sfac, G) ≠ 0 :=
      fun h => (Finset.prod_ne_zero_iff.mpr hSfac_ne) (toPoly4Q_injective (h.trans (map_zero _).symm))
    have hq4_ne : toPoly4Q q ≠ 0 := fun h => hQ4_ne (by rw [hq, map_mul, h, mul_zero])
    rw [hq, map_mul, exactCap4_mul hp4_ne hq4_ne]
    unfold leCap4 addCap4; dsimp only; omega
  have hprod_le_small : leCap4 (exactCap4 (toPoly4Q (∏ G ∈ Sfac, G))) (jnCap4 smallCaps) :=
    leCap4_trans hprod_le_Q hle_Q
  have hsum_bound : (T.card : ℚ) ≤
      (cpConst b7000 : ℚ) * ((jnCap4 smallCaps).1 : ℚ) ^ 2 +
        (Cstat b7000 : ℚ) * (J4 (jnCap4 smallCaps) : ℚ) := by
    refine hcard_sum.trans ?_
    calc ∑ G ∈ Sfac, ((T.filter fun f => differentialSpecialization G f = 0).card : ℚ)
        ≤ ∑ G ∈ Sfac, ((cpConst b7000 : ℚ) * ((exactCap4 (toPoly4Q G)).1 : ℚ) ^ 2 +
            (Cstat b7000 : ℚ) * (J4 (exactCap4 (toPoly4Q G)) : ℚ)) := by
          refine Finset.sum_le_sum fun G hG => ?_
          have hGmem := Multiset.mem_toFinset.mp hG
          have hGirr : Irreducible G := irreducible_of_normalized_factor G hGmem
          have hGdvd : G ∣ Q := dvd_of_mem_normalizedFactors hGmem
          have hGlt : (exactCap4 (toPoly4Q G)).1 < p7000 := by
            obtain ⟨q, hq⟩ := hGdvd
            have hG4_ne : toPoly4Q G ≠ 0 := fun h => hGirr.ne_zero (toPoly4Q_injective (h.trans (map_zero _).symm))
            have hq4_ne : toPoly4Q q ≠ 0 := fun h => hQ4_ne (by rw [hq, map_mul, h, mul_zero])
            have hex := exactCap4_mul hG4_ne hq4_ne
            rw [← map_mul, ← hq] at hex
            have hle : (exactCap4 (toPoly4Q G)).1 ≤ (exactCap4 (toPoly4Q Q)).1 := by
              rw [hex]; dsimp [addCap4]; omega
            omega
          exact irred_nonregular_bound F rfl hGirr hGlt (Finset.filter_subset _ _)
            (fun f hf => (Finset.mem_filter.mp hf).2)
            (fun f hf => by
              by_contra hne
              exact (hroot f (Finset.mem_filter.mp hf).1).2
                ⟨G, hGirr, hGdvd, (Finset.mem_filter.mp hf).2, hne⟩)
      _ = (cpConst b7000 : ℚ) * (∑ G ∈ Sfac, ((exactCap4 (toPoly4Q G)).1 : ℚ) ^ 2) +
            (Cstat b7000 : ℚ) * (∑ G ∈ Sfac, (J4 (exactCap4 (toPoly4Q G)) : ℚ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (cpConst b7000 : ℚ) * ((exactCap4 (toPoly4Q (∏ G ∈ Sfac, G))).1 : ℚ) ^ 2 +
            (Cstat b7000 : ℚ) * (J4 (exactCap4 (toPoly4Q (∏ G ∈ Sfac, G))) : ℚ) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_d2 (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hsum_J4 (Nat.cast_nonneg _))
      _ ≤ (cpConst b7000 : ℚ) * ((jnCap4 smallCaps).1 : ℚ) ^ 2 +
            (Cstat b7000 : ℚ) * (J4 (jnCap4 smallCaps) : ℚ) := by
          have hd_le : ((exactCap4 (toPoly4Q (∏ G ∈ Sfac, G))).1 : ℚ) ≤ ((jnCap4 smallCaps).1 : ℚ) := by
            exact_mod_cast hprod_le_small.1
          have hsq : ((exactCap4 (toPoly4Q (∏ G ∈ Sfac, G))).1 : ℚ) ^ 2 ≤ ((jnCap4 smallCaps).1 : ℚ) ^ 2 := by
            nlinarith
          have hJ_le : (J4 (exactCap4 (toPoly4Q (∏ G ∈ Sfac, G))) : ℚ) ≤ (J4 (jnCap4 smallCaps) : ℚ) := by
            exact_mod_cast J4_mono (chamber4_exactCap4 _) hPsmall_ch hprod_le_small
          exact add_le_add (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hJ_le (Nat.cast_nonneg _))
  have hq : (T.card : ℚ) ≤ (graphNonregCount smallCaps : ℚ) := by
    unfold graphNonregCount
    have hnn : 0 ≤ (Cstat b7000 : ℤ) * J4 (jnCap4 smallCaps) := by
      have hJ := J4_nonneg hPsmall_ch; positivity
    have hcast : ((((Cstat b7000 : ℤ) * J4 (jnCap4 smallCaps)).toNat : ℕ) : ℚ) =
        (((Cstat b7000 : ℤ) * J4 (jnCap4 smallCaps) : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    push_cast
    rw [hcast]
    push_cast
    simpa [jnCap4] using hsum_bound
  exact_mod_cast hq

end
end Koala7000.ProfileList
