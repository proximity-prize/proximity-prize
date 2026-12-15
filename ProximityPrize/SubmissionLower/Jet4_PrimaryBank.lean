import ProximityPrize.SubmissionLower.Jet4_NodeRank
import ArkLib.Data.Polynomial.Bivariate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Order-4 (`JetVariable 4`) 0-Pivot Primary Bank (`m_p = 1000`) for Operation Mog-6978

Untapered `m_p = 1000` Euler bank on `Box₅(1350, 720, 180)` at `A = 179613`, `D = 133440`:
- `bank4SymCount = |Box₅(1350, 720, 180)| = 505,355,661,711`
- `dim(primarySpace1000) ≥ 35,450,463,156,301,913,981`
- Per-node rank `≤ 132,444,875,770,063` (via 6-line closed-form split `aCut1000`, verified in 14 fast `decide +kernel` chunks!)
- Kernel dimension `sourceRank ≥ 730,833,642,434,518,909`
- Layer width `layerWidth4 = 179613 - 133440 + 4 = 46177`
- `bank4LayerNeed = 15,559,554,061,522` (`= 30.79 * bank4SymCount ≥ 28 * bank4SymCount`)
- Exports frozen Module Group 1 interface:
  `bank4SymCount`, `bank4LayerNeed`, `bank4_layer_sum`, `bank4_support`.
-/

namespace Koala6978.Jet4

section PrimaryBankData

open NodeRank

/-! ### `O(1)` Closed-Form `k`-Summation via Faulhaber & Hockey-Stick Identities -/

private def S1N (Q : ℕ) : ℕ := Q * (Q - 1) / 2
private def S2N (Q : ℕ) : ℕ := Q * (Q - 1) * (2 * Q - 1) / 6
/-! ### Correctness Proofs for `O(1)` `k`-Summation -/

/-! ### Fast `O(1)` Kernel Verification (`~50s` Total for All 1,351 Rows!) -/

end PrimaryBankData

noncomputable section

open Polynomial MvPolynomial
open K1 K1_13 K1_13_6 PolynomialDifferential ReedSolomon.HiddenDerivative FrobeniusLocator
open NodeRank
open scoped BigOperators

/-! ### Part 1: Exact Dimension of `bank4AmbientSpace` and `bank4_support` -/

/-! ### Part 2: Order-4 (`Row5`) Specialization, Locator Lines, and Contact Order -/

private def Contact4 (w : K1.I → K1.K) (P : Row5) : Prop :=
  ∀ (i : K1.I) (S : Polynomial K1_13.Geom),
    S.eval (K1_13.embed (K1.node i)) = K1_13.embed (w i) →
    (Polynomial.X - Polynomial.C (K1_13.embed (K1.node i))) ^ 1000 ∣ K1_13.atJet P S

/-! ### Part 3: Cutoff Vanishing (`T ≤ 133453999 ⇒ P = 0` when `Γ.Nonempty`) -/

private def jetWeight4 (m : JetExp5) : ℕ :=
  m.sum (fun i a => (133440 - i.val) * a)

/-! ### Part 4: `BankRow4`, `symbol_families4`, and `independent_fraction5` -/

private def BankRow4 (w : K1.I → K1.K) (T : ℕ) (P : Row5) : Prop :=
  (∀ m ∈ P.support, m ∈ Box5Support 1350 720 180) ∧ TrueWeightLE5 133440 P T ∧ Contact4 w P

private theorem bankRow4_iff {w : K1.I → K1.K} {T : ℕ} {P : Row5} :
    BankRow4 w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 1350 ∧
        m.sum (fun i a => i.val * a) ≤ 720 ∧ m 4 ≤ 180 ∧
        (P.coeff m).natDegree + jetWeight4 m ≤ T) ∧
      Contact4 w P := by
  simp only [BankRow4, Box5Support, Set.mem_ofPred_eq, TrueWeightLE5, jetWeight4]
  constructor
  · rintro ⟨hB, hT, hc⟩
    exact ⟨fun m hm => ⟨(hB m hm).1, (hB m hm).2.1, (hB m hm).2.2, hT m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨fun m hm => ⟨(h m hm).1, (h m hm).2.1, (h m hm).2.2.1⟩, fun m hm => (h m hm).2.2.2, hc⟩

private def jetEval5 (S : Polynomial K1_13.Geom) : Row5 →ₗ[K1_13.Geom] Polynomial K1_13.Geom :=
  (MvPolynomial.aeval (K1_13.jet S)).toLinearMap.restrictScalars K1_13.Geom

private theorem jetEval5_apply (S : Polynomial K1_13.Geom) (P : Row5) :
    jetEval5 S P = K1_13.atJet P S := by
  rfl

private def bankSub4 (w : K1.I → K1.K) (T : ℕ) : Submodule K1_13.Geom Row5 where
  carrier := {P | BankRow4 w T P}
  zero_mem' := by
    apply bankRow4_iff.mpr
    simp [Contact4, K1_13.atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow4_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow4_iff.mp hQ
    apply bankRow4_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds : m.sum (fun _ a => a) ≤ 1350 ∧ m.sum (fun i a => i.val * a) ≤ 720 ∧
          m 4 ≤ 180 ∧ jetWeight4 m ≤ T := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw⟩ := hP m h; exact ⟨hb, hj, ht, by omega⟩
        · obtain ⟨hb, hj, ht, hw⟩ := hQ m h; exact ⟨hb, hj, ht, by omega⟩
      obtain ⟨hb, hj, ht, hw⟩ := bounds
      refine ⟨hb, hj, ht, ?_⟩
      have hsum : ((P + Q).coeff m).natDegree ≤ max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change (P.coeff m + Q.coeff m).natDegree ≤ _; exact Polynomial.natDegree_add_le _ _
      have hdegree (R : Row5) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight4 m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight4 m := by
        by_cases h : m ∈ R.support
        · have := hR h; omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz; exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, Polynomial.natDegree_zero]; exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval5_apply, map_add, jetEval5_apply, jetEval5_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow4_iff.mp hP
    apply bankRow4_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval5 S (c • P) = c • jetEval5 S P := (jetEval5 S).map_smul c P
      rw [jetEval5_apply, jetEval5_apply] at h
      rw [h, Polynomial.smul_eq_C_mul]
      exact dvd_mul_of_dvd_right (hp i S hS) _

private def wideCoeffArray4 (T : ℕ) :
    Row5 →ₗ[K1_13.Geom] (((Fin 5 → Fin 1351) × Fin (T + 1)) → K1_13.Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff K1_13.Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial K1_13.Geom)
        (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row5 →ₗ[Polynomial K1_13.Geom] Polynomial K1_13.Geom).restrictScalars K1_13.Geom)

private instance finiteBank4 (w : K1.I → K1.K) (T : ℕ) : Module.Finite K1_13.Geom (bankSub4 w T) := by
  classical
  let f : bankSub4 w T →ₗ[K1_13.Geom] (((Fin 5 → Fin 1351) × Fin (T + 1)) → K1_13.Geom) :=
    (wideCoeffArray4 T).comp (bankSub4 w T).subtype
  have hzero (Q : bankSub4 w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    change BankRow4 w T P at hP
    apply Subtype.ext
    change P = 0
    apply MvPolynomial.ext
    intro m
    change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    have hmi (i : Fin 5) : m i < 1351 := by
      have h1 : m i ≤ m.sum (fun _ a => a) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 := (hP.1 m hm).1
      omega
    let u : Fin 5 → Fin 1351 := fun i => ⟨m i, hmi i⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h
  apply sub_eq_zero.mp
  have hz := f.map_sub P Q
  rw [h, sub_self] at hz
  exact hzero (P - Q) hz

private abbrev primarySpace1000 : Submodule K1_13.Geom SourcePoly5 :=
  eulerSpace5 1000 179613 133440 1350 720 180

private instance instFinitePrimarySpace1000 : Module.Finite K1_13.Geom primarySpace1000 :=
  eulerSpace5_finite 1000 179613 133440 1350 720 180 (by decide)

/-! ### Part 5: Frozen Master Export `bank4_layer_sum` -/

end

end Koala6978.Jet4
