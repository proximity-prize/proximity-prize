import ProximityPrize.SubmissionLower.Band73_O2JacobianEscape
import ProximityPrize.SubmissionLower.Z6969Pack0534_74
import ProximityPrize.SubmissionLower.Z6969Pack0589_74

namespace Band74U

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Order-2 69.72 Supply, Jacobian Escape, and Cleared Substitution (`Order2_6972Subst.lean`)

Self-contained `69.72` (`A = 179691, H = 33833, W = 28752159, d = 133716`, `[2271, 2291]`,
`1 ≤ s ≤ 30`) retune of the Order-2 CRT jet pole bank `(m = 160, B = 222, J = 64, U = 1500)`,
reusing `Order2BankCore`, `Order2NodeRank`, `Order2BankExists`, and `Order2JacobianEscape`.
-/

namespace Koala6974.Band74U.Order2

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

/-- Filtration subspaces of `Jet2` supported on `jetExpFinset B J × seedExpFinset U` with `e 1 + e 2 < k`. -/
private def jet2Filt6974 (B J U k : ℕ) : Submodule FX Jet2 where
  carrier := {P | ∀ e u, (P.coeff e).coeff u ≠ 0 →
    grade2 e ≤ B ∧ jetOrder2 e ≤ J ∧ K1_14_1.seedWeight u ≤ U ∧ e 1 + e 2 < k}
  zero_mem' := fun _ _ h => by simp at h
  add_mem' := fun {P Q} hP hQ e u h => by
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add] at h
    by_cases hp : (P.coeff e).coeff u ≠ 0
    · exact hP e u hp
    · push Not at hp; rw [hp, zero_add] at h; exact hQ e u h
  smul_mem' := fun c P hP e u h => by
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul] at h
    exact hP e u (right_ne_zero_of_mul h)

theorem evaluated2_le_jet2Filt6974 {h m B J U W : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (word : I → L) :
    evaluated2 Crt word m B J U W ≤ jet2Filt6974 B J U (J + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨Q, hQ, rfl⟩ e u hne
  have hQamb : Q ∈ ambient2 h B J U W := hQ.1.1
  have hsub : ∀ (r : Polynomial SeedPoly) (v : Fin 2 →₀ ℕ),
      ((Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
        (MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X))
        (fun _ => Commute.all _ _)) r).coeff v =
      algebraMap (Polynomial L) FX (∑ a ∈ r.support, Polynomial.monomial a ((r.coeff a).coeff v)) := by
    intro r v
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ hr₁ hr₂ =>
      rw [map_add, MvPolynomial.coeff_add, hr₁, hr₂, ← map_add]
      congr 1; apply Polynomial.ext; intro a
      have hS (t : Polynomial SeedPoly) :
          (∑ x ∈ t.support, (Polynomial.monomial x ((t.coeff x).coeff v)).coeff a) = (t.coeff a).coeff v := by
        by_cases ha : a ∈ t.support
        · rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hne; simp [Polynomial.coeff_monomial, hne]
          · intro h; exact (h ha).elim
        · rw [Polynomial.notMem_support_iff.mp ha, MvPolynomial.coeff_zero]
          apply Finset.sum_eq_zero; intro x hx
          have hne : x ≠ a := fun h => ha (h ▸ hx)
          simp [Polynomial.coeff_monomial, hne]
      rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
        Polynomial.finsetSum_coeff, hS, hS, hS, Polynomial.coeff_add, MvPolynomial.coeff_add]
    | monomial a s =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : (Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
          (MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X))
          (fun _ => Commute.all _ _)) (Polynomial.C s) =
          MvPolynomial.map (algebraMap L FX) s := by
        simp [Polynomial.eval₂AlgHom_apply]
      have hX : (Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (σ := Fin 2) (Algebra.ofId L FX))
          (MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X))
          (fun _ => Commute.all _ _)) Polynomial.X =
          MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X) := by
        simp [Polynomial.eval₂AlgHom_apply]
      rw [hC, hX, ← map_pow MvPolynomial.C, mul_comm, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_map, Polynomial.C_mul_X_pow_eq_monomial]
      by_cases hs : s = 0
      · subst hs; simp
      · rw [Polynomial.support_monomial a hs, Finset.sum_singleton, Polynomial.coeff_monomial_same,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        simp [IsScalarTower.algebraMap_apply L (Polynomial L) FX, Polynomial.algebraMap_eq, mul_comm]
  have hce_supp : ∀ (p : Polynomial SeedPoly) (v : Fin 2 →₀ ℕ),
      ((Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
          (MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X))
          (fun _ => Commute.all _ _)) p).coeff v ≠ 0 →
      ∃ a, (p.coeff a).coeff v ≠ 0 := by
    intro p v h
    by_contra! hall
    apply h
    rw [hsub]
    have hz : (∑ a ∈ p.support, Polynomial.monomial a ((p.coeff a).coeff v)) = 0 := by
      apply Finset.sum_eq_zero; intro a _; rw [hall a, map_zero]
    rw [hz, map_zero]
  rw [centerEval2, MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map] at hne
  obtain ⟨a, ha⟩ := hce_supp (Q.coeff e) u hne
  have hel : trueEligible2 h B J U W e a u := by
    by_contra hnot; exact ha (hQamb e a u hnot)
  have hbc : e 1 + e 2 < J + 1 := by
    have := hel.2.1; unfold jetOrder2 at this; omega
  exact ⟨hel.1, hel.2.1, hel.2.2.1, hbc⟩

/-! ### 1. Generic Cleared Substitution `clearedSubstGen` -/

/-- Clear denominators of `substEval2 G P` by `(2 * G₁)^K` (`K ≥ e 1 + 3 * e 2` on `P.support`). -/
def clearedSubstGen (G : Jet) (K : ℕ) (P : Jet2) : Equation :=
  ∑ e ∈ P.support,
    Polynomial.C (P.coeff e) * Polynomial.X ^ e 0 *
      (2 * G.coeff 1) ^ (K - e 1 - 3 * e 2) *
      (-2 * G.coeff 0) ^ e 1 *
      (4 * P2 G) ^ e 2

/-- Lift a `z`-independent order-2 polynomial `S : MvPolynomial (Fin 3) FX` into `Jet2`. -/
def liftFX3 : MvPolynomial (Fin 3) FX →+* Jet2 :=
  MvPolynomial.map (MvPolynomial.C : FX →+* Seeds)

theorem substEval2_liftFX3 (G : Jet) (S : MvPolynomial (Fin 3) FX) :
    substEval2 G (liftFX3 S) = evalQ0 G S := by
  have hcomp : (substEval2 G).comp liftFX3 = evalQ0 G := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [substEval2, liftFX3, evalQ0]
    · intro j; fin_cases j <;> simp [substEval2, liftFX3, evalQ0]
  exact DFunLike.congr_fun hcomp S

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

private theorem eqDX_natDegree_le (E : Equation) : (eqDX E).natDegree ≤ E.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
  rw [eqDX_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]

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

private theorem P2_natDegree_le {G : Jet} (hjet : jetDegree G ≤ 2) : (P2 G).natDegree ≤ 4 := by
  have hj := (jetDegree_le G 2).mp hjet
  have hG0 : (G.coeff 0).natDegree ≤ 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 0 k hne; omega
  have hG1 : (G.coeff 1).natDegree ≤ 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 1 k hne; omega
  have hG0' : (G.coeff 0).derivative.natDegree ≤ 1 :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have hG1' : (G.coeff 1).derivative.natDegree ≤ 0 :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have hdG0 : (eqDX (G.coeff 0)).natDegree ≤ 2 := (eqDX_natDegree_le _).trans hG0
  have hdG1 : (eqDX (G.coeff 1)).natDegree ≤ 1 := (eqDX_natDegree_le _).trans hG1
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

theorem clearedSubstGen_natDegree_le {G : Jet} {B K : ℕ} {P : Jet2}
    (hjet : jetDegree G ≤ 2)
    (hB : ∀ e ∈ P.support, grade2 e ≤ B)
    (hK : ∀ e ∈ P.support, e 1 + 3 * e 2 ≤ K) :
    (clearedSubstGen G K P).natDegree ≤ K + B := by
  have hj := (jetDegree_le G 2).mp hjet
  have hG0 : (G.coeff 0).natDegree ≤ 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 0 k hne; omega
  have hG1 : (G.coeff 1).natDegree ≤ 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 1 k hne; omega
  have h2G1 : (2 * G.coeff 1).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le).trans (by
      have : (2 : Equation).natDegree = 0 := Polynomial.natDegree_ofNat 2
      omega)
  have hm2G0 : (-2 * G.coeff 0).natDegree ≤ 2 :=
    (Polynomial.natDegree_mul_le).trans (by
      have : (-2 : Equation).natDegree = 0 := by
        rw [Polynomial.natDegree_neg]; exact Polynomial.natDegree_ofNat 2
      omega)
  have hP2 : (4 * P2 G).natDegree ≤ 4 :=
    (Polynomial.natDegree_mul_le).trans (by
      have h4 : (4 : Equation).natDegree = 0 := Polynomial.natDegree_ofNat 4
      have hp := P2_natDegree_le hjet
      omega)
  unfold clearedSubstGen
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e he => ?_)
  dsimp only [Function.comp_apply]
  have hge := hB e he
  have hke := hK e he
  have hd0 : (Polynomial.C (P.coeff e) * (Polynomial.X : Equation) ^ e 0).natDegree ≤ e 0 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hd1 : ((2 * G.coeff 1) ^ (K - e 1 - 3 * e 2)).natDegree ≤ K - e 1 - 3 * e 2 :=
    (Polynomial.natDegree_pow_le).trans (by nlinarith)
  have hd2 : ((-2 * G.coeff 0) ^ e 1).natDegree ≤ 2 * e 1 :=
    (Polynomial.natDegree_pow_le).trans (by nlinarith)
  have hd3 : ((4 * P2 G) ^ e 2).natDegree ≤ 4 * e 2 :=
    (Polynomial.natDegree_pow_le).trans (by nlinarith)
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
  omega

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

theorem evalJet2_liftFX3 (z : K) (S : Polynomial K) (P : MvPolynomial (Fin 3) FX) :
    evalJet2 z S (liftFX3 P) =
      MvPolynomial.aeval ![atX S, atX S.derivative, atX (hasse2 S)] P := by
  have hcomp : (evalJet2 z S).comp liftFX3 =
      (MvPolynomial.aeval ![atX S, atX S.derivative, atX (hasse2 S)]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [evalJet2, liftFX3]
    · intro j; fin_cases j <;> simp [evalJet2, liftFX3]
  exact DFunLike.congr_fun hcomp P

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
    have h := Lower6960.Prefix6969Rescue.graph_law hslope hroot
    simpa [ev, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
      NativeLostCurve.seed, NativeSurfaceCount.label] using h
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

end Koala6974.Band74U.Order2

end Band74U
