import ProximityPrize.SubmissionLower.Order2BankExists
import ProximityPrize.SubmissionLower.Seal10Escape
import ProximityPrize.SubmissionLower.Z6969Pack0534
import ProximityPrize.SubmissionLower.Far6978Chart
open Koala6971.Order2.Seal83


set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace Koala6980.Part37
open K1 (K)
open K1_14 (Jet atX jetAt)
open Research6969
open Research6966.NonlinearMarkRows (evaluate)
/-- Incident marks and solutions of the cleared graph law coincide,
including marks at which both graph coefficients vanish. -/
theorem jetAt_iff_graph_law {G : Jet} (slope : G.natDegree = 1)
    (z : K) (S : Polynomial K) :
    jetAt G z S = 0 ↔
      evaluate (NativeSurfaceCount.label z) (atX S) (G.coeff 1) * atX S.derivative =
        evaluate (NativeSurfaceCount.label z) (atX S) (-G.coeff 0) := by
  let ev := evaluate (NativeSurfaceCount.label z) (atX S)
  let φ := Polynomial.eval₂RingHom ev (atX S.derivative)
  have eq := congrArg φ (Polynomial.eq_X_add_C_of_natDegree_le_one slope.le)
  simp only [φ, map_add, map_mul, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X] at eq
  have identity : jetAt G z S = ev (G.coeff 1) * atX S.derivative + ev (G.coeff 0) := eq
  change jetAt G z S = 0 ↔ ev (G.coeff 1) * atX S.derivative = ev (-G.coeff 0)
  rw [identity, map_neg, eq_neg_iff_add_eq_zero]

end Koala6980.Part37

#print axioms Koala6980.Part37.jetAt_iff_graph_law

/-! Cleared substitution at the actual mark. The linear equation is used
before differentiating, so evaluation at a zero denominator is included. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Order2UpperSeal83

open Koala6971.Order2

noncomputable section

open K1 (I K p node)
open K1_14 (L FX Seeds Equation Jet atX liftPoly seedEmbedding jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues SeedPoly nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

/-- Clear denominators of `substEval2 G P` by `(2 * G₁)^K` (`K ≥ e 1 + 3 * e 2` on `P.support`). -/
def clearedSubstGen (G : Jet) (K : ℕ) (P : Jet2) : Equation :=
  ∑ e ∈ P.support,
    Polynomial.C (P.coeff e) * Polynomial.X ^ e 0 *
      (2 * G.coeff 1) ^ (K - e 1 - 3 * e 2) *
      (-2 * G.coeff 0) ^ e 1 *
      (4 * P2 G) ^ e 2

/-- Exact field identity: `clearedSubstGen G K P` equals `(2 * G₁)^K * substEval2 G P` in `K0`. -/
theorem algebraMap_clearedSubstGen (G : Jet) (K : ℕ) (P : Jet2)
    (hG1 : G.coeff 1 ≠ 0) (hK : ∀ e ∈ P.support, e 1 + 3 * e 2 ≤ K) :
    algebraMap Equation K0 (clearedSubstGen G K P) =
      (2 * algebraMap Equation K0 (G.coeff 1)) ^ K * substEval2 G P := by
  let inc := algebraMap Equation K0
  have h1ne : inc (G.coeff 1) ≠ 0 :=
    (map_ne_zero_iff inc (IsFractionRing.injective Equation K0)).mpr hG1
  have h2ne : (2 : K0) ≠ 0 := two_ne_zero_K0
  have h21 : (2 : K0) * inc (G.coeff 1) ≠ 0 := mul_ne_zero h2ne h1ne
  have hy1 : inc (-2 * G.coeff 0) = (2 * inc (G.coeff 1)) * y1Star G := by
    rw [map_mul, map_neg, map_ofNat, y1Star]
    have hrat1 : ∀ (a b : K0), b ≠ 0 → (-2 : K0) * a = 2 * b * (-a / b) := by
      intro a b hb; field_simp [hb]
    exact hrat1 _ _ h1ne
  have hy2 : inc (4 * P2 G) = (2 * inc (G.coeff 1)) ^ 3 * y2Star G := by
    rw [map_mul, map_ofNat, y2Star_eq_div G hG1]
    have hrat2 : ∀ (p2 b : K0), b ≠ 0 → (2 : K0) ≠ 0 →
        (4 : K0) * p2 = (2 * b) ^ 3 * (p2 / (2 * b ^ 3)) := by
      intro p2 b hb h2; field_simp [hb, h2]; ring
    exact hrat2 _ _ h1ne h2ne
  unfold clearedSubstGen
  rw [map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e he
  have hle := hK e he
  have hmon : substEval2 G (MvPolynomial.monomial e (P.coeff e)) =
      inc (Polynomial.C (P.coeff e)) * (inc Polynomial.X) ^ e 0 *
        (y1Star G) ^ e 1 * (y2Star G) ^ e 2 := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
    simp [substEval2, inc, mul_assoc]
  rw [hmon]
  change inc (Polynomial.C (P.coeff e) * Polynomial.X ^ e 0 *
      (2 * G.coeff 1) ^ (K - e 1 - 3 * e 2) * (-2 * G.coeff 0) ^ e 1 * (4 * P2 G) ^ e 2) =
    (2 * inc (G.coeff 1)) ^ K *
      (inc (Polynomial.C (P.coeff e)) * inc Polynomial.X ^ e 0 * y1Star G ^ e 1 * y2Star G ^ e 2)
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    map_mul inc 2 (G.coeff 1), map_ofNat, hy1, hy2,
    mul_pow (2 * inc (G.coeff 1)) (y1Star G),
    mul_pow ((2 * inc (G.coeff 1)) ^ 3) (y2Star G), ← pow_mul]
  have hpow : (2 * inc (G.coeff 1)) ^ (K - e 1 - 3 * e 2) *
      (2 * inc (G.coeff 1)) ^ e 1 * (2 * inc (G.coeff 1)) ^ (3 * e 2) =
      (2 * inc (G.coeff 1)) ^ K := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  rw [← hpow]; ring

theorem clearedSubstGen_ne_zero (G : Jet) (K : ℕ) (P : Jet2)
    (hG1 : G.coeff 1 ≠ 0) (hK : ∀ e ∈ P.support, e 1 + 3 * e 2 ≤ K)
    (hne : substEval2 G P ≠ 0) :
    clearedSubstGen G K P ≠ 0 := by
  intro h0
  have h := algebraMap_clearedSubstGen G K P hG1 hK
  rw [h0, map_zero] at h
  have h1ne : algebraMap Equation K0 (G.coeff 1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Equation K0)).mpr hG1
  have h21 : (2 * algebraMap Equation K0 (G.coeff 1)) ^ K ≠ 0 :=
    pow_ne_zero K (mul_ne_zero two_ne_zero_K0 h1ne)
  exact mul_ne_zero h21 hne h.symm

/-! ### 2. Exact `y₀`-Degree and Seed-Degree Bounds on `clearedSubstGen` -/

private theorem eqDX_seedDegree_le (E : Equation) (s : ℕ)
    (hE : ∀ k, (E.coeff k).totalDegree ≤ s) (k : ℕ) :
    ((eqDX E).coeff k).totalDegree ≤ s := by
  rw [eqDX_coeff]; apply Finset.sup_le; intro m hm
  have hmem : m ∈ (E.coeff k).support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hm (by
      rw [Research6966.GenericPhysicalCentre.deriv_coeff, MvPolynomial.notMem_support_iff.mp hnot, map_zero])
  exact (MvPolynomial.le_totalDegree hmem).trans (hE k)

private theorem totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R]
    (S : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ S, f i).totalDegree ≤ S.sup fun i => (f i).totalDegree := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

private theorem deriv_seedDegree_le (E : Equation) (s : ℕ)
    (hE : ∀ k, (E.coeff k).totalDegree ≤ s) (k : ℕ) :
    (E.derivative.coeff k).totalDegree ≤ s := by
  rw [Polynomial.coeff_derivative]; apply Finset.sup_le; intro m hm
  have hmem : m ∈ (E.coeff (k + 1)).support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hm (by
      rw [show ((k : Seeds) + 1) = MvPolynomial.C ((k : FX) + 1) from by simp,
        mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero])
  exact (MvPolynomial.le_totalDegree hmem).trans (hE (k + 1))

private theorem equation_seedDegree_mul (A B : Equation) (u v : ℕ)
    (hA : ∀ k, (A.coeff k).totalDegree ≤ u) (hB : ∀ k, (B.coeff k).totalDegree ≤ v) (k : ℕ) :
    ((A * B).coeff k).totalDegree ≤ u + v := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun uv _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA uv.1) (hB uv.2))

private theorem equation_seedDegree_pow (A : Equation) (u n : ℕ)
    (hA : ∀ k, (A.coeff k).totalDegree ≤ u) (k : ℕ) :
    ((A ^ n).coeff k).totalDegree ≤ n * u := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact equation_seedDegree_mul (A ^ n) A (n * u) u ih hA k

private theorem P2_seedDegree_le {G : Jet} {s : ℕ} (hseed : seedDegree G ≤ s) (k : ℕ) :
    ((P2 G).coeff k).totalDegree ≤ 3 * s := by
  have hs := (seedDegree_le G s).mp hseed
  have h1 : ∀ k, ((G.coeff 1 ^ 2).coeff k).totalDegree ≤ 2 * s :=
    equation_seedDegree_pow (G.coeff 1) s 2 (hs 1)
  have h0 : ∀ k, ((G.coeff 0 ^ 2).coeff k).totalDegree ≤ 2 * s :=
    equation_seedDegree_pow (G.coeff 0) s 2 (hs 0)
  have h10 : ∀ k, ((G.coeff 1 * G.coeff 0).coeff k).totalDegree ≤ 2 * s := fun k => by
    simpa [two_mul] using equation_seedDegree_mul (G.coeff 1) (G.coeff 0) s s (hs 1) (hs 0) k
  have hsum : ∀ k, (((G.coeff 0).derivative + eqDX (G.coeff 1)).coeff k).totalDegree ≤ s := fun k => by
    rw [Polynomial.coeff_add]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (deriv_seedDegree_le _ s (hs 0) k) (eqDX_seedDegree_le _ s (hs 1) k))
  unfold P2
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simpa [show 2 * s + s = 3 * s by omega] using
        equation_seedDegree_mul _ _ (2 * s) s h10 hsum k
    · simpa [show 2 * s + s = 3 * s by omega] using
        equation_seedDegree_mul _ _ (2 * s) s h1 (eqDX_seedDegree_le _ s (hs 0)) k
  · simpa [show 2 * s + s = 3 * s by omega] using
      equation_seedDegree_mul _ _ (2 * s) s h0 (deriv_seedDegree_le _ s (hs 1)) k

theorem clearedSubstGen_seedDegree_le {G : Jet} {U K s : ℕ} {P : Jet2}
    (hseed : seedDegree G ≤ s)
    (hU : ∀ e ∈ P.support, (P.coeff e).totalDegree ≤ U)
    (hK : ∀ e ∈ P.support, e 1 + 3 * e 2 ≤ K) (i : ℕ) :
    ((clearedSubstGen G K P).coeff i).totalDegree ≤ U + K * s := by
  have hs := (seedDegree_le G s).mp hseed
  have h2G1 : ∀ k, ((2 * G.coeff 1).coeff k).totalDegree ≤ s := fun k => by
    rw [show (2 : Equation) = Polynomial.C (MvPolynomial.C (2 : FX)) from by
        rw [map_ofNat, map_ofNat],
      Polynomial.coeff_C_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [hs 1 k])
  have hm2G0 : ∀ k, ((-2 * G.coeff 0).coeff k).totalDegree ≤ s := fun k => by
    rw [show (-2 : Equation) = Polynomial.C (MvPolynomial.C (-2 : FX)) from by
        rw [map_neg, map_ofNat, map_neg, map_ofNat],
      Polynomial.coeff_C_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [hs 0 k])
  have hP2 : ∀ k, ((4 * P2 G).coeff k).totalDegree ≤ 3 * s := fun k => by
    rw [show (4 : Equation) = Polynomial.C (MvPolynomial.C (4 : FX)) from by
        rw [map_ofNat, map_ofNat],
      Polynomial.coeff_C_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [P2_seedDegree_le hseed k])
  unfold clearedSubstGen
  rw [Polynomial.finsetSum_coeff]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun e he => ?_)
  have hue := hU e he
  have hke := hK e he
  have ht0 : ∀ k, ((Polynomial.C (P.coeff e) * (Polynomial.X : Equation) ^ e 0).coeff k).totalDegree ≤ U := fun k => by
    rw [Polynomial.coeff_C_mul_X_pow]; split_ifs <;> simp [hue]
  have ht1 : ∀ k, (((2 * G.coeff 1) ^ (K - e 1 - 3 * e 2)).coeff k).totalDegree ≤ (K - e 1 - 3 * e 2) * s :=
    equation_seedDegree_pow _ s _ h2G1
  have ht2 : ∀ k, (((-2 * G.coeff 0) ^ e 1).coeff k).totalDegree ≤ e 1 * s :=
    equation_seedDegree_pow _ s _ hm2G0
  have ht3 : ∀ k, (((4 * P2 G) ^ e 2).coeff k).totalDegree ≤ e 2 * (3 * s) :=
    equation_seedDegree_pow _ (3 * s) _ hP2
  have hm1 := equation_seedDegree_mul _ _ U ((K - e 1 - 3 * e 2) * s) ht0 ht1
  have hm2 := equation_seedDegree_mul _ _ (U + (K - e 1 - 3 * e 2) * s) (e 1 * s) hm1 ht2
  have hm3 := equation_seedDegree_mul _ _ (U + (K - e 1 - 3 * e 2) * s + e 1 * s) (e 2 * (3 * s)) hm2 ht3 i
  have harith : U + (K - e 1 - 3 * e 2) * s + e 1 * s + e 2 * (3 * s) = U + K * s := by
    have hsub : (K - e 1 - 3 * e 2) + e 1 + 3 * e 2 = K := by omega
    calc U + (K - e 1 - 3 * e 2) * s + e 1 * s + e 2 * (3 * s)
        = U + ((K - e 1 - 3 * e 2) + e 1 + 3 * e 2) * s := by ring
      _ = U + K * s := by rw [hsub]
  omega

/-! ### 3. Mark Evaluation Identity (`evalJet2` ↔ `evalAt2` ↔ `clearedSubstGen`) -/

/-- Evaluate `Jet2` at a mark `(z, S)` by setting `z ↦ label z` and `(y₀, y₁, y₂) ↦ (atX S, atX S', atX (hasse2 S))`. -/
def evalJet2 (z : K) (S : Polynomial K) : Jet2 →+* FX :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval (NativeSurfaceCount.label z))
    ![atX S, atX S.derivative, atX (hasse2 S)]

/-- Evaluating `centerEval2 Q` via `evalJet2` matches `evalAt2 Q` embedded into `FX`! -/
theorem evalJet2_centerEval2 (z : K) (S : Polynomial K) (Q : Source2) :
    evalJet2 z S (centerEval2 Q) = algebraMap (Polynomial L) FX (evalAt2 Q z S) := by
  have hcomp : (evalJet2 z S).comp centerEval2.toRingHom =
      (algebraMap (Polynomial L) FX).comp
        (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)]) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        centerEval2, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, evalJet2,
        MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom]
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => simp only [map_add, Polynomial.map_add, h₁, h₂]
      | monomial a s =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow]
        have hC : (Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (σ := Fin 2) (Algebra.ofId L FX))
            (MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X))
            (fun _ => Commute.all _ _)) (Polynomial.C s) =
            MvPolynomial.map (algebraMap L FX) s := by
          simp [Polynomial.eval₂AlgHom_apply]
        have hX : (Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (σ := Fin 2) (Algebra.ofId L FX))
            (MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X))
            (fun _ => Commute.all _ _)) Polynomial.X =
            MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X) := by
          simp [Polynomial.eval₂AlgHom_apply]
        rw [hC, hX, MvPolynomial.eval_C]
        congr 1
        have hseed : (MvPolynomial.eval (NativeSurfaceCount.label z)).comp
            (MvPolynomial.map (algebraMap L FX)) =
            ((algebraMap (Polynomial L) FX).comp Polynomial.C).comp (evalSeedAt z) := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp [evalSeedAt, IsScalarTower.algebraMap_apply L (Polynomial L) FX,
              Polynomial.algebraMap_eq]
          · intro j
            fin_cases j
            · simp [evalSeedAt, NativeSurfaceCount.label, K1_14_1.seedPair, seedEmbedding,
                IsScalarTower.algebraMap_apply L (Polynomial L) FX, Polynomial.algebraMap_eq]
            · simp [evalSeedAt, NativeSurfaceCount.label, K1_14_1.seedPair, seedEmbedding,
                IsScalarTower.algebraMap_apply L (Polynomial L) FX, Polynomial.algebraMap_eq]
        exact DFunLike.congr_fun hseed s
    · intro j
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · simp [evalJet2, centerEval2, atX]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          centerEval2, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, evalJet2,
          MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        dsimp only [atX, liftPoly]
        rw [Polynomial.derivative_map]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          centerEval2, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, evalJet2,
          MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        dsimp only [atX, liftPoly]
        rw [hasse2_map]
  exact DFunLike.congr_fun hcomp Q

/-- `2 * hasse2 S = S''` over any commutative ring. -/
theorem two_mul_hasse2 {R : Type*} [CommRing R] (S : Polynomial R) :
    2 * hasse2 S = S.derivative.derivative := by
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := R) 2) S
  change (2 : ℕ) • hasse2 S = S.derivative.derivative at h
  simpa [nsmul_eq_mul] using h

/-- Product rule for `Differential.deriv` on any differential commutative ring (avoiding instance diamonds). -/
theorem diff_deriv_mul {R : Type*} [CommRing R] [Differential R] (a b : R) :
    Differential.deriv (a * b) = a * Differential.deriv b + b * Differential.deriv a := by
  have h := (Differential.deriv (R := R)).leibniz a b
  simpa [smul_eq_mul] using h

/-- Product rule for `Differential.deriv` on `FX`. -/
theorem fx_deriv_mul (a b : FX) :
    Differential.deriv (a * b) = a * Differential.deriv b + b * Differential.deriv a :=
  diff_deriv_mul a b

/-- Total derivative of `evaluate (label z) (atX S) E` in `FX`. -/
private theorem deriv_evaluate_label (z : K) (S : Polynomial K) (E : Equation) :
    Differential.deriv (evaluate (NativeSurfaceCount.label z) (atX S) E) =
      evaluate (NativeSurfaceCount.label z) (atX S) (eqDX E) +
      evaluate (NativeSurfaceCount.label z) (atX S) E.derivative * atX S.derivative := by
  have hdx : Differential.deriv (atX S) = atX S.derivative := by
    rw [atX, Research6966.GenericPhysicalCentre.physical_poly]; simp [atX, liftPoly]
  have hseed_deriv (s : Seeds) :
      Differential.deriv (MvPolynomial.eval (NativeSurfaceCount.label z) s) =
        MvPolynomial.eval (NativeSurfaceCount.label z) (Differential.deriv s) :=
    Research6966.GenericPhysicalCentre.deriv_eval (NativeSurfaceCount.label z)
      (NativeSurfaceCount.label_fixed z) s
  induction E using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, (eqDX).map_add, hP, hQ]; ring
  | monomial k s =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hC : evaluate (NativeSurfaceCount.label z) (atX S) (Polynomial.C s) =
        MvPolynomial.eval (NativeSurfaceCount.label z) s := by simp [evaluate]
    have hX : evaluate (NativeSurfaceCount.label z) (atX S) Polynomial.X = atX S := by
      simp [evaluate]
    have hpow : ∀ n : ℕ, Differential.deriv ((atX S) ^ n) =
        (n : FX) * (atX S) ^ (n - 1) * atX S.derivative := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, fx_deriv_mul, ih, hdx]
        cases n with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring
    have heqDX : eqDX (Polynomial.C s * Polynomial.X ^ k) =
        Polynomial.C (Differential.deriv s) * Polynomial.X ^ k := by
      rw [eqDX.leibniz, eqDX.map_pow]
      have hX0 : eqDX Polynomial.X = 0 := polyCoeffDeriv_X _
      have hC' : eqDX (Polynomial.C s) = Polynomial.C (Differential.deriv s) := polyCoeffDeriv_C _ s
      rw [hX0, hC', mul_zero, mul_zero, zero_add, mul_comm]
    have hder : (Polynomial.C s * Polynomial.X ^ k).derivative =
        Polynomial.C s * ((k : Equation) * Polynomial.X ^ (k - 1)) := by
      rw [Polynomial.derivative_C_mul_X_pow]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
          Polynomial.C_add, Polynomial.C_eq_natCast, map_one]
        push_cast; ring
    rw [heqDX, hder]
    rw [map_mul (evaluate _ _), map_pow (evaluate _ _), map_mul (evaluate _ _),
      map_mul (evaluate _ _), map_pow (evaluate _ _), hC, hX, fx_deriv_mul, hseed_deriv, hpow]
    have hC' : evaluate (NativeSurfaceCount.label z) (atX S) (Polynomial.C (Differential.deriv s)) =
        MvPolynomial.eval (NativeSurfaceCount.label z) (Differential.deriv s) := by simp [evaluate]
    rw [hC', map_natCast]; ring

/-- Key evaluation identity on any mark `(z, S)` lying on `G = 0`:
`evaluate (label z) (atX S) (clearedSubstGen G K P) = (2 * ev G₁)^K * evalJet2 z S P`! -/
theorem evaluate_clearedSubstGen {G : Jet} (hslope : G.natDegree = 1)
    (z : K) (S : Polynomial K) (hroot : jetAt G z S = 0)
    (K : ℕ) (P : Jet2) (hK : ∀ e ∈ P.support, e 1 + 3 * e 2 ≤ K) :
    evaluate (NativeSurfaceCount.label z) (atX S) (clearedSubstGen G K P) =
      (2 * evaluate (NativeSurfaceCount.label z) (atX S) (G.coeff 1)) ^ K * evalJet2 z S P := by
  let ev := evaluate (NativeSurfaceCount.label z) (atX S)
  -- First-order ODE from `jetAt G z S = 0`: `ev G₁ * y₁ = -ev G₀`!
  have hlaw : ev (G.coeff 1) * atX S.derivative = -ev (G.coeff 0) := by
    have h := (Koala6980.Part37.jetAt_iff_graph_law hslope z S).mp hroot
    simpa only [ev, map_neg] using h
  have hlaw0 : ev (G.coeff 1) * atX S.derivative + ev (G.coeff 0) = 0 := by
    linear_combination hlaw
  -- Differentiate `hlaw0` to obtain `(2 * ev G₁)^3 * atX (hasse2 S) = ev (4 * P2 G)`!
  have h2y2 : Differential.deriv (atX S.derivative) = 2 * atX (hasse2 S) := by
    have h1 : Differential.deriv (atX S.derivative) = atX S.derivative.derivative := by
      rw [atX, Research6966.GenericPhysicalCentre.physical_poly]; simp [atX, liftPoly]
    rw [h1, ← two_mul_hasse2 S, atX, liftPoly, Polynomial.map_mul, Polynomial.map_ofNat,
      map_mul, map_ofNat]; rfl
  have hdiff := congrArg (Differential.deriv (R := FX)) hlaw0
  rw [map_zero (Differential.deriv (R := FX)), map_add (Differential.deriv (R := FX)),
    fx_deriv_mul, deriv_evaluate_label, deriv_evaluate_label, h2y2] at hdiff
  have horder2 : (2 * ev (G.coeff 1)) ^ 3 * atX (hasse2 S) = ev (4 * P2 G) := by
    have hP2 : ev (P2 G) =
        ev (G.coeff 1) * ev (G.coeff 0) * (ev (G.coeff 0).derivative + ev (eqDX (G.coeff 1))) -
        ev (G.coeff 1) ^ 2 * ev (eqDX (G.coeff 0)) -
        ev (G.coeff 0) ^ 2 * ev (G.coeff 1).derivative := by
      unfold P2; simp only [ev, map_sub, map_add, map_mul, map_pow]
    rw [map_mul ev 4 (P2 G), map_ofNat ev 4, hP2]
    linear_combination 4 * ev (G.coeff 1) ^ 2 * hdiff -
      4 * ev (G.coeff 1) * (ev (eqDX (G.coeff 1)) + ev (G.coeff 0).derivative) * hlaw -
      4 * ev (G.coeff 1).derivative * (ev (G.coeff 1) * atX S.derivative - ev (G.coeff 0)) * hlaw
  have horder1 : (2 * ev (G.coeff 1)) * atX S.derivative = ev (-2 * G.coeff 0) := by
    simp only [ev, map_mul, map_neg, map_ofNat]
    linear_combination 2 * hlaw
  change ev (clearedSubstGen G K P) = (2 * ev (G.coeff 1)) ^ K * evalJet2 z S P
  unfold clearedSubstGen
  rw [map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e he
  have hle := hK e he
  have hmon : evalJet2 z S (MvPolynomial.monomial e (P.coeff e)) =
      MvPolynomial.eval (NativeSurfaceCount.label z) (P.coeff e) *
        (atX S) ^ e 0 * (atX S.derivative) ^ e 1 * (atX (hasse2 S)) ^ e 2 := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
    simp [evalJet2, mul_assoc]
  rw [hmon]
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    map_mul ev 2 (G.coeff 1), map_ofNat]
  have hC : ev (Polynomial.C (P.coeff e)) =
      MvPolynomial.eval (NativeSurfaceCount.label z) (P.coeff e) := by simp [ev, evaluate]
  have hX : ev Polynomial.X = atX S := by simp [ev, evaluate]
  rw [hC, hX, ← horder1, ← horder2,
    mul_pow (2 * ev (G.coeff 1)) (atX S.derivative),
    mul_pow ((2 * ev (G.coeff 1)) ^ 3) (atX (hasse2 S)), ← pow_mul]
  have hpow : (2 * ev (G.coeff 1)) ^ (K - e 1 - 3 * e 2) *
      (2 * ev (G.coeff 1)) ^ e 1 * (2 * ev (G.coeff 1)) ^ (3 * e 2) =
      (2 * ev (G.coeff 1)) ^ K := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [← hpow]; ring

end
end Koala6978.Order2UpperSeal83

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
namespace Koala6978.Band78.Order2SmallSeal83

open Koala6971.Order2
open Koala6978.Order2UpperSeal83 (clearedSubstGen)
noncomputable section

open K1 (I K p node)
open K1_14 (L FX Seeds Equation Jet atX liftPoly seedEmbedding jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues SeedPoly nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

/-! ### General-`a` Degree Bound for `P2` and `clearedSubstGen` -/

private theorem eqDX_natDegree_le_s (E : Equation) : (eqDX E).natDegree ≤ E.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
  rw [eqDX_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]

private theorem P2_natDegree_le_gen {G : Jet} {a : ℕ} (ha : 2 ≤ a) (hjet : jetDegree G ≤ a) :
    (P2 G).natDegree ≤ 3 * a - 2 := by
  have hj := (jetDegree_le G a).mp hjet
  have hG0 : (G.coeff 0).natDegree ≤ a :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 0 k hne; omega
  have hG1 : (G.coeff 1).natDegree ≤ a - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 1 k hne; omega
  have hG0' : (G.coeff 0).derivative.natDegree ≤ a - 1 :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have hG1' : (G.coeff 1).derivative.natDegree ≤ a - 2 :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have hdG0 : (eqDX (G.coeff 0)).natDegree ≤ a := (eqDX_natDegree_le_s _).trans hG0
  have hdG1 : (eqDX (G.coeff 1)).natDegree ≤ a - 1 := (eqDX_natDegree_le_s _).trans hG1
  unfold P2
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 := Polynomial.natDegree_mul_le (p := G.coeff 1) (q := G.coeff 0)
      have h2 := Polynomial.natDegree_add_le (G.coeff 0).derivative (eqDX (G.coeff 1))
      omega
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have := Polynomial.natDegree_pow_le (p := G.coeff 1) (n := 2)
      omega
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have := Polynomial.natDegree_pow_le (p := G.coeff 0) (n := 2)
    omega

theorem clearedSubstGen_natDegree_le_gen {G : Jet} {a B K : ℕ} {P : Jet2}
    (ha : 2 ≤ a) (hjet : jetDegree G ≤ a)
    (hB : ∀ e ∈ P.support, grade2 e ≤ B)
    (hK : ∀ e ∈ P.support, e 1 + 3 * e 2 ≤ K) :
    (clearedSubstGen G K P).natDegree ≤ (a - 1) * K + B := by
  have hj := (jetDegree_le G a).mp hjet
  have hG0 : (G.coeff 0).natDegree ≤ a :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 0 k hne; omega
  have hG1 : (G.coeff 1).natDegree ≤ a - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 1 k hne; omega
  have h2G1 : (2 * G.coeff 1).natDegree ≤ a - 1 :=
    (Polynomial.natDegree_mul_le).trans (by
      have : (2 : Equation).natDegree = 0 := Polynomial.natDegree_ofNat 2; omega)
  have hm2G0 : (-2 * G.coeff 0).natDegree ≤ a :=
    (Polynomial.natDegree_mul_le).trans (by
      have : (-2 : Equation).natDegree = 0 := by
        rw [Polynomial.natDegree_neg]; exact Polynomial.natDegree_ofNat 2
      omega)
  have hP2 : (4 * P2 G).natDegree ≤ 3 * a - 2 :=
    (Polynomial.natDegree_mul_le).trans (by
      have h4 : (4 : Equation).natDegree = 0 := Polynomial.natDegree_ofNat 4
      have hp := P2_natDegree_le_gen ha hjet; omega)
  unfold clearedSubstGen
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e he => ?_)
  dsimp only [Function.comp_apply]
  have hge := hB e he
  have hke := hK e he
  have hd0 : (Polynomial.C (P.coeff e) * (Polynomial.X : Equation) ^ e 0).natDegree ≤ e 0 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hd1 : ((2 * G.coeff 1) ^ (K - e 1 - 3 * e 2)).natDegree ≤ (K - e 1 - 3 * e 2) * (a - 1) :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h2G1)
  have hd2 : ((-2 * G.coeff 0) ^ e 1).natDegree ≤ e 1 * a :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ hm2G0)
  have hd3 : ((4 * P2 G) ^ e 2).natDegree ≤ e 2 * (3 * a - 2) :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ hP2)
  have hm1 := Polynomial.natDegree_mul_le (p := Polynomial.C (P.coeff e) * Polynomial.X ^ e 0)
    (q := (2 * G.coeff 1) ^ (K - e 1 - 3 * e 2))
  have hm2 := Polynomial.natDegree_mul_le
    (p := Polynomial.C (P.coeff e) * Polynomial.X ^ e 0 * (2 * G.coeff 1) ^ (K - e 1 - 3 * e 2))
    (q := (-2 * G.coeff 0) ^ e 1)
  have hm3 := Polynomial.natDegree_mul_le
    (p := Polynomial.C (P.coeff e) * Polynomial.X ^ e 0 * (2 * G.coeff 1) ^ (K - e 1 - 3 * e 2) *
      (-2 * G.coeff 0) ^ e 1)
    (q := (4 * P2 G) ^ e 2)
  dsimp only [grade2] at hge
  have halg : e 0 + (K - e 1 - 3 * e 2) * (a - 1) + e 1 * a + e 2 * (3 * a - 2) =
      (a - 1) * K + (e 0 + e 1 + e 2) := by
    have hsub : K - e 1 - 3 * e 2 + e 1 + 3 * e 2 = K := by omega
    have ha1 : a = (a - 1) + 1 := by omega
    have h3a : 3 * a - 2 = 3 * (a - 1) + 1 := by omega
    nlinarith
  omega
end
end Koala6978.Band78.Order2SmallSeal83

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Part37
noncomputable section

open K1 (I K p)
open K1_14 (L FX Equation Jet atX liftPoly jetAt triangle)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree seedDegree_le)
open Koala6971.Order2
open Koala6979.Solve09.Order2Peel (evaluated2_sum_ge_peel)
open Koala6979.Solve09 (rankCap_60_82_23)
open Koala6978.Order2SmallSeal83 (sumSlots2_82_23 sumOrd2_82_23 sumDeg2_82_23
  poleMoment2_82_23 sumJetBC2_82_23 escape_of_supply_gt_avoid2)
open Koala6978.Order2UpperSeal83 (clearedSubstGen clearedSubstGen_ne_zero
  clearedSubstGen_seedDegree_le evaluate_clearedSubstGen evalJet2_centerEval2)
open Koala6978.Band78.Order2SmallSeal83 (clearedSubstGen_natDegree_le_gen)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open scoped Polynomial BigOperators Differential

attribute [local instance] Research6966.GenericPhysicalCentre.physical
  Research6966.GenericPhysicalCentre.seeds

open Koala6979.Solve09.Order2Peel (physical_codim_le2_peel)
open Koala6979.Solve09 (rankCap)
/-- **`rankCap` Complete-Space Lower Bound (`complete2_finrank_ge_peel88`):** -/
theorem complete2_finrank_ge_peel88 {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131071)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W : ℕ}
    (hw : rawWidthCond2 h B J W) :
    rawVolume2 h B J U W ≤
      Fintype.card I * (triangle U * rankCap m B J) +
      2 * h * (U + 1) * PoleCut87.moment B J +
      Module.finrank L (complete2 Crt word m B J U W) := by
  have hamb := finrank_ambient2 (U := U) hhi hw
  have hphys := physical_codim_le2_peel (h := h) (m := m) (B := B) (J := J) (U := U) (W := W) word
  have hpole := PoleCut87.pole_bound87 hpos hchar Crt word m B J U W
  omega

/-- **`rankCap` Telescoping Supply Bound (`evaluated2_sum_ge_peel88`):**
Sum the residual dimensions over all widths. -/
theorem evaluated2_sum_ge_peel88 {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131069)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W : ℕ}
    (hw : rawWidthCond2 h B J W) :
    rawVolume2 h B J U W ≤
      Fintype.card I * (triangle U * rankCap m B J) +
      2 * h * (U + 1) * PoleCut87.moment B J +
      ∑ k ∈ Finset.range (W + 1), Module.finrank FX (evaluated2 Crt word m B J U k) := by
  have hcomp := complete2_finrank_ge_peel88 hpos hchar (by omega) Crt word (m := m) (U := U) hw
  have htel := telescope2 hhi Crt word m B J U W
  omega


private def sumRangeS (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeS f n + f n

private theorem sumRangeS_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeS f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeS, ih, Finset.sum_range_succ]

private theorem moment88_60 : PoleCut87.moment 82 23 = 22283625 := by
  have eq : PoleCut87.moment 82 23 =
      sumRangeS (fun q => sumRangeS (fun r => slotCount2 q r * ((82+23-q-r)*(82-q))) (min 23 (2*q)+1)) 83 := by
    rw [sumRangeS_eq]; unfold PoleCut87.moment
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [eq]; decide +kernel


private theorem rank_balance {h raw rows : ℕ} (lo : 2613 ≤ h) (hi : h ≤ 2994)
    (volume : raw + (131071 - h) * 519428 = 10772160 * 11154 + 165126)
    (supply : 746031 * raw ≤
      262144 * (746031 * 199368) + 2 * h * 1221 * 22283625 + rows) :
    3 * h * 746031 * 124228 + 1 ≤ rows := by
  omega

/-- The sum of evaluated ranks covers the entire Jacobian avoidance cost,
with a uniform positive reserve attained in the estimate at height 2613. -/
theorem rank_supply {h : ℕ} (lo : 2613 ≤ h) (hi : h ≤ 2994)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) :
    3 * h * triangle 1220 * Koala6971.Order2.Seal83.sumJetBC2 82 23 + 1 ≤
      ∑ W ∈ Finset.range (60 * 179536),
        Module.finrank FX (evaluated2 Crt word 60 82 23 1220 W) := by
  have hw : rawWidthCond2 h 82 23 10772159 := by
    intro q hq r _
    have bound : q * (131071 - h) ≤ 82 * (131071 - 2613) :=
      Nat.mul_le_mul hq (by omega)
    omega
  have volume := Koala6971.Order2.Seal83.rawSlotVolume2_eq hw
  rw [sumDeg2_82_23, sumSlots2_82_23, sumOrd2_82_23] at volume
  have supply := evaluated2_sum_ge_peel88 (hpos := by omega)
    (hchar := by change h < 2130706433; omega) (hhi := by omega)
    Crt word (m := 60) (U := 1220) hw
  have nodes : Fintype.card I = 262144 := Fintype.card_fin (2 ^ 18)
  have seeds : triangle 1220 = 746031 := by unfold triangle; norm_num
  unfold rawVolume2 at supply
  rw [nodes, seeds, rankCap_60_82_23, moment88_60,
    show 10772159 + 1 = 60 * 179536 from rfl] at supply
  rw [seeds, sumJetBC2_82_23]
  exact rank_balance lo hi volume supply

/-- The escaping polynomial lies in the original complete space on the
given chart, so it retains contact at the same cutoff. -/
theorem escape {h : ℕ} (lo : 2613 ≤ h) (hi : h ≤ 2994)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 60 * 179536, ∃ Q ∈ complete2 Crt word 60 82 23 1220 W,
      substEval2 G (centerEval2 Q) ≠ 0 := by
  have shift : 3 * h * 23 ≤ 60 * 179536 := by omega
  have hs := rank_supply lo hi Crt word
  have strict : 3 * h * triangle 1220 * Koala6971.Order2.Seal83.sumJetBC2 82 23 <
      ∑ W ∈ Finset.range (60 * 179536),
        Module.finrank FX (evaluated2 Crt word 60 82 23 1220 W) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 1)) hs
  exact escape_of_supply_gt_avoid2
    (by change 23 < 2130706433; decide) shift Crt word strict G hJ

/-- In a slot of index at most 23, the cost of both jet denominators
is at most 34. The seed bound holds for the entire coefficient. -/
theorem projection_support {h W : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) {P : Jet2}
    (inside : P ∈ evaluated2 Crt word 60 82 23 1220 W) :
    ∀ e ∈ P.support, grade2 e ≤ 82 ∧ e 1 + 3 * e 2 ≤ 34 ∧
      (P.coeff e).totalDegree ≤ 1220 := by
  have filt := evaluated2_le_jet2Filt Crt word inside
  intro e he
  have hn : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  obtain ⟨u, hu⟩ : ∃ u, (P.coeff e).coeff u ≠ 0 := by
    by_contra! allZero
    apply hn
    apply MvPolynomial.ext
    intro v
    simpa using allZero v
  have caps := filt e u hu
  refine ⟨caps.1, ?_, ?_⟩
  · have index := caps.2.1
    unfold jetOrder2 at index
    omega
  · apply Finset.sup_le
    intro v hv
    exact (filt e v (MvPolynomial.mem_support_iff.mp hv)).2.2.1

/-- Project an escaping evaluated row and bound both degrees. The last
field records a polynomial identity, with no division at a marked point. -/
theorem project_row {h W a s : ℕ} {D : PoleData h} {G : Jet}
    (Crt : CRTLift D) (word : I → L)
    (ha : 2 ≤ a) (slope : G.natDegree = 1)
    (grade : jetDegree G ≤ a) (seed : seedDegree G ≤ s)
    {P : Jet2} (inside : P ∈ evaluated2 Crt word 60 82 23 1220 W)
    (escaped : substEval2 G P ≠ 0) :
    let H := clearedSubstGen G 34 P
    H ≠ 0 ∧ H.natDegree ≤ 82 + 34 * (a - 1) ∧
      (∀ i, (H.coeff i).totalDegree ≤ 1220 + 34 * s) ∧
      ∀ (z : K) (S : Polynomial K), jetAt G z S = 0 →
        evaluate (NativeSurfaceCount.label z) (atX S) H =
          (2 * evaluate (NativeSurfaceCount.label z) (atX S) (G.coeff 1)) ^ 34 *
            Koala6978.Order2UpperSeal83.evalJet2 z S P := by
  have hn : G ≠ 0 := by
    intro zero
    rw [zero, Polynomial.natDegree_zero] at slope
    omega
  have lead : G.coeff 1 ≠ 0 := by
    rw [← slope]
    exact Polynomial.leadingCoeff_ne_zero.mpr hn
  have caps := projection_support Crt word inside
  have denom : ∀ e ∈ P.support, e 1 + 3 * e 2 ≤ 34 := fun e he => (caps e he).2.1
  refine ⟨clearedSubstGen_ne_zero G 34 P lead denom escaped, ?_, ?_, ?_⟩
  · rw [Nat.add_comm 82, Nat.mul_comm 34]
    exact clearedSubstGen_natDegree_le_gen ha grade (fun e he => (caps e he).1) denom
  · exact clearedSubstGen_seedDegree_le seed (fun e he => (caps e he).2.2) denom
  · intro z S root
    exact evaluate_clearedSubstGen slope z S root 34 P denom

/-- One nonzero equation serves all incident marks compatible with this
chart and word. The hit sets may differ from one mark to the next. -/
theorem terminal_projection {h a s : ℕ} (lo : 2613 ≤ h) (hi : h ≤ 2994)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    {G : Jet} (ha : 2 ≤ a) (slope : G.natDegree = 1)
    (grade : jetDegree G ≤ a) (seed : seedDegree G ≤ s) (hJ : jacDet G ≠ 0) :
    ∃ H : Equation, H ≠ 0 ∧ H.natDegree ≤ 82 + 34 * (a - 1) ∧
      (∀ i, (H.coeff i).totalDegree ≤ 1220 + 34 * s) ∧
      ∀ (z : K) (S : Polynomial K), MarkResidues D z S →
        (liftPoly S).natDegree ≤ 131071 + h →
        ∀ hits : Finset I, 179536 ≤ hits.card →
          (∀ i ∈ hits, (liftPoly S).eval (nodeL i) = word i) →
          jetAt G z S = 0 → evaluate (NativeSurfaceCount.label z) (atX S) H = 0 := by
  obtain ⟨W, hW, Q, hQ, escaped⟩ := escape lo hi Crt word G hJ
  have inside : centerEval2 Q ∈ evaluated2 Crt word 60 82 23 1220 W :=
    Submodule.subset_span ⟨Q, hQ, rfl⟩
  obtain ⟨hn, hd, hs, hev⟩ := project_row Crt word ha slope grade seed inside escaped
  refine ⟨clearedSubstGen G 34 (centerEval2 Q), hn, hd, hs, ?_⟩
  intro z S residue degree hits card agreements root
  have van := contact_vanish2 Crt word nodes z S residue degree hits card agreements hW hQ
  rw [hev z S root, evalJet2_centerEval2, van, map_zero, mul_zero]

/-- The family itself supplies the adjacent pole chart. No additional
regularity or generic-position assumption on the marks is needed. -/
theorem equation_of_family {u del} {M : P1.ModelAt 34143 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179536 M Γ)
    (lo : 2613 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2994)
    {G : Jet} {a s : ℕ} (ha : 2 ≤ a) (slope : G.natDegree = 1)
    (grade : jetDegree G ≤ a) (seed : seedDegree G ≤ s) (hJ : jacDet G ≠ 0) :
    ∃ H : Equation, H ≠ 0 ∧ H.natDegree ≤ 82 + 34 * (a - 1) ∧
      (∀ i, (H.coeff i).totalDegree ≤ 1220 + 34 * s) ∧
      ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) = 0 →
        evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
  obtain ⟨D, ⟨Crt⟩, nodes, residues⟩ := Lower6960.Far6978PoleChart.of_family M F
  let word : I → L := fun i => algebraMap K L (M.word i)
  obtain ⟨H, hn, hd, hs, onMark⟩ :=
    terminal_projection lo hi Crt word nodes ha slope grade seed hJ
  refine ⟨H, hn, hd, hs, ?_⟩
  intro γ hγ root
  have mark := F.mark γ hγ
  have deg : (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat := by
    rcases mark.scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at bound
      omega
  refine onMark (M.label γ) (F.scalar γ) (residues γ hγ)
    (Polynomial.natDegree_map_le.trans deg) mark.bad.support mark.bad.agreement ?_ root
  intro i hi'
  dsimp only [liftPoly, nodeL, word]
  rw [Polynomial.eval_map_apply, mark.scalar_hits i hi']

#print axioms rank_supply
#print axioms escape
#print axioms equation_of_family
end
end Koala6980.Part37
