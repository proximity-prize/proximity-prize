import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.SymbolicEulerRank
import ProximityPrize.SubmissionLower.PascalRankLB
import ProximityPrize.SubmissionLower.PeelCore

/-!
# Characteristic-Free Kronecker-Pascal Peeling Rank Lower Bound (`PeelRankLB.lean`)

Connects `PeelCore.lean` and `PascalRankLB.lean` to the actual order-`D` local contact operator
`localContact D m x r` on `BoxSpace D B J K` over EVERY field `K` of EVERY characteristic
(including `ZMod 2` and `KoalaBear`), with zero hex receipts, zero `native_decide`, zero
`set_option`, and zero `sorry`:

1. **Scalar Euler-Block Reduction (`blockMat_eq_phiPlain_signed`):**
   Evaluating `T = 1` and absorbing diagonal signs `(-1)^{j * e_{j+1}}` shows that every
   `(s, k)` Euler block of `originContact D m K` has the exact same rank over `K` as the
   submatrix of the scalar automorphism `Phi_D : Y_0 ↦ Y_0 + ∑_{j=1}^D Y_j, Y_j ↦ Y_j`.
2. **Exact Two-Region Universal Rank Theorem (`regionI_II_rank_eq`):**
   Using the unimodular cyclic conjugation `Psi_cyc = B⁻¹ ∘ Phi_D ∘ A` and `pascalMatrix_det`,
   proves `rank_K(M_{s,k}) = blockB0 D m J s k` with 100% exact equality on BOTH Region I
   (`J ≤ k`) and Region II (`s + k < m`) for ALL `D ≥ 1` over every field `K`.
3. **Jacobi Nullity Identity & `Omega_cyc` Kronecker-Pascal Duality (`regionIII_rank_ge`):**
   Using the 5-line Jacobi nullity identity `rank(A) + |H| = |T| + rank(B)` together with
   `Omega_cyc = flip0 ∘ A_cyc⁻¹ ∘ Phi_D⁻¹ ∘ B ∘ flip0` and `PeelCore.regionIII_dual_rank_ge`,
   proves `(blockTargExp D m J s k).card - peelDefect0 D m J s k ≤ rank_K(M_{s,k})` on every
   Region-III block (`k < J ∧ m ≤ s + k`).
4. **Global Characteristic-Free Contact Rank Lower Bound (`localContact_finrank_ge_peelLB`):**
   `peelLB (d + 1) m B J ≤ Module.finrank K (LinearMap.range ((localContact (d + 1) m x r).domRestrict (BoxSpace (d + 1) B J K)))`.
-/

namespace ProximityPrize.SubmissionLower.PeelRankLB

open Polynomial MvPolynomial Matrix Finset
open ProximityPrize.SubmissionLower.SymbolicEulerRank
open ProximityPrize.SubmissionLower.PascalRankLB
open ProximityPrize.SubmissionLower.PeelCore
open scoped BigOperators

noncomputable section

/-! ### 1. Pure Scalar Polynomial Automorphisms (`phiSigned`, `phiPlain`, `A`, `B`, `A_cyc`, `flip0`) -/

/-- Scalar polynomial ring `K[Y_0, ..., Y_D]`. -/
abbrev ScalarPoly (D : ℕ) (K : Type*) [CommSemiring K] :=
  MvPolynomial (Fin (D + 1)) K

/-- Evaluation at `T = 1` mapping `JetPoly D K →ₐ[K] ScalarPoly D K`. -/
def evalT1 (D : ℕ) (K : Type*) [CommRing K] : JetPoly D K →ₐ[K] ScalarPoly D K :=
  MvPolynomial.mapAlgHom (Polynomial.aeval (1 : K))

private theorem evalT1_coeff {D : ℕ} {K : Type*} [CommRing K]
    (P : JetPoly D K) (e : Fin (D + 1) →₀ ℕ) :
    (evalT1 D K P).coeff e = (P.coeff e).eval 1 := by
  have hmap : evalT1 D K P = MvPolynomial.map (Polynomial.aeval (1 : K)).toRingHom P := rfl
  rw [hmap, MvPolynomial.coeff_map]
  change (Polynomial.aeval (1 : K)) (P.coeff e) = _
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  simp

private theorem evalT1_jetMon {D : ℕ} {K : Type*} [Field K]
    (e : Fin (D + 1) →₀ ℕ) (u : ℕ) :
    evalT1 D K (jetMon K e u) = MvPolynomial.monomial e (1 : K) := by
  ext e'
  rw [evalT1_coeff, jetMon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs with h
  · simp [Polynomial.eval_monomial]
  · simp

/-- Signed scalar contact shift `Y_0 ↦ Y_0 + ∑ (-1)^j Y_{j+1}`, `Y_{j+1} ↦ Y_{j+1}`. -/
def phiSigned (D : ℕ) (K : Type*) [CommRing K] : ScalarPoly D K →ₐ[K] ScalarPoly D K :=
  MvPolynomial.aeval fun i : Fin (D + 1) =>
    Fin.cases
      (MvPolynomial.X 0 + ∑ j : Fin D, MvPolynomial.C ((-1 : K) ^ j.val) * MvPolynomial.X j.succ)
      (fun j : Fin D => MvPolynomial.X j.succ)
      i

private theorem evalT1_comp_backShiftMap (D : ℕ) (K : Type*) [CommRing K] (P : JetPoly D K) :
    evalT1 D K (backShiftMap D K P) = phiSigned D K (evalT1 D K P) := by
  have hhom :
      (evalT1 D K).comp ((backShiftMap D K).restrictScalars K) =
        (phiSigned D K).comp (evalT1 D K) := by
    apply MvPolynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change evalT1 D K (backShiftMap D K (MvPolynomial.C Polynomial.X)) =
        phiSigned D K (evalT1 D K (MvPolynomial.C Polynomial.X))
      simp [evalT1, backShiftMap, phiSigned]
    · intro i
      refine Fin.cases ?_ ?_ i
      · change evalT1 D K (backShiftMap D K (MvPolynomial.X 0)) =
          phiSigned D K (evalT1 D K (MvPolynomial.X 0))
        have hX0 : evalT1 D K (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [evalT1]
        rw [hX0]
        simp only [backShiftMap, phiSigned, MvPolynomial.aeval_X, Fin.cases_zero, map_add, map_sum,
          map_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hC : evalT1 D K (MvPolynomial.C (backShiftCoeff (R := K) j.val)) =
            MvPolynomial.C ((-1 : K) ^ j.val) := by
          ext e'
          rw [evalT1_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
          split_ifs with h
          · simp [backShiftCoeff]
          · simp
        have hXj : evalT1 D K (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
          simp [evalT1]
        rw [hC, hXj]
      · intro j
        change evalT1 D K (backShiftMap D K (MvPolynomial.X j.succ)) =
          phiSigned D K (evalT1 D K (MvPolynomial.X j.succ))
        simp [evalT1, backShiftMap, phiSigned]
  exact AlgHom.congr_fun hhom P

/-- Diagonal sign involution `Y_0 ↦ Y_0`, `Y_{j+1} ↦ (-1)^j Y_{j+1}`. -/
def signMap (D : ℕ) (K : Type*) [CommRing K] : ScalarPoly D K →ₐ[K] ScalarPoly D K :=
  MvPolynomial.aeval fun i : Fin (D + 1) =>
    Fin.cases (MvPolynomial.X 0)
      (fun j : Fin D => MvPolynomial.C ((-1 : K) ^ j.val) * MvPolynomial.X j.succ) i

/-- Diagonal sign scalar associated to an exponent `e`. -/
def expSign {D : ℕ} (K : Type*) [CommRing K] (e : Fin (D + 1) →₀ ℕ) : K :=
  ∏ j : Fin D, ((-1 : K) ^ j.val) ^ (e j.succ)

private theorem expSign_mul_self {D : ℕ} (K : Type*) [CommRing K] (e : Fin (D + 1) →₀ ℕ) :
    expSign K e * expSign K e = 1 := by
  unfold expSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← mul_pow, ← pow_add, ← two_mul, pow_mul]
  simp

private theorem signMap_monomial {D : ℕ} (K : Type*) [CommRing K] (e : Fin (D + 1) →₀ ℕ) :
    signMap D K (MvPolynomial.monomial e (1 : K)) = MvPolynomial.monomial e (expSign K e) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd]
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ]
  have h0 : signMap D K (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [signMap]
  have hs (j : Fin D) : signMap D K (MvPolynomial.X j.succ) =
      MvPolynomial.C ((-1 : K) ^ j.val) * MvPolynomial.X j.succ := by simp [signMap]
  simp_rw [map_pow, h0, hs, mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, mul_comm (MvPolynomial.X 0 ^ e 0),
    mul_assoc]
  have hmon : MvPolynomial.X 0 ^ e 0 * ∏ j : Fin D, MvPolynomial.X j.succ ^ e j.succ =
      MvPolynomial.monomial e (1 : K) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_succ]
  rw [hmon, MvPolynomial.C_mul_monomial, mul_one]
  rfl

/-- Unsigned scalar contact shift `Phi_D : Y_0 ↦ Y_0 + ∑ Y_{j+1}`, `Y_{j+1} ↦ Y_{j+1}`. -/
def phiPlain (D : ℕ) (K : Type*) [CommRing K] : ScalarPoly D K →ₐ[K] ScalarPoly D K :=
  MvPolynomial.aeval fun i : Fin (D + 1) =>
    Fin.cases (MvPolynomial.X 0 + ∑ j : Fin D, MvPolynomial.X j.succ)
      (fun j : Fin D => MvPolynomial.X j.succ) i

/-- Inverse unsigned contact shift `Phi_D⁻¹ : Y_0 ↦ Y_0 - ∑ Y_{j+1}`, `Y_{j+1} ↦ Y_{j+1}`. -/
def phiPlainInv (D : ℕ) (K : Type*) [CommRing K] : ScalarPoly D K →ₐ[K] ScalarPoly D K :=
  MvPolynomial.aeval fun i : Fin (D + 1) =>
    Fin.cases (MvPolynomial.X 0 - ∑ j : Fin D, MvPolynomial.X j.succ)
      (fun j : Fin D => MvPolynomial.X j.succ) i

def phiPlainEquiv (D : ℕ) (K : Type*) [CommRing K] : ScalarPoly D K ≃ₐ[K] ScalarPoly D K :=
  AlgEquiv.ofAlgHom (phiPlain D K) (phiPlainInv D K)
    (by
      apply MvPolynomial.algHom_ext; intro i
      refine Fin.cases ?_ ?_ i
      · simp [phiPlain, phiPlainInv]
      · intro j; simp [phiPlain, phiPlainInv])
    (by
      apply MvPolynomial.algHom_ext; intro i
      refine Fin.cases ?_ ?_ i
      · simp [phiPlain, phiPlainInv]
      · intro j; simp [phiPlain, phiPlainInv])

private theorem phiSigned_eq_conj_phiPlain (D : ℕ) (K : Type*) [CommRing K] (P : ScalarPoly D K) :
    phiSigned D K P = signMap D K (phiPlain D K (signMap D K P)) := by
  have hhom : phiSigned D K = (signMap D K).comp ((phiPlain D K).comp (signMap D K)) := by
    apply MvPolynomial.algHom_ext; intro i
    refine Fin.cases ?_ ?_ i
    · simp [phiSigned, signMap, phiPlain]
    · intro j
      simp only [AlgHom.comp_apply, phiSigned, signMap, phiPlain, MvPolynomial.aeval_X,
        Fin.cases_succ, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, ← pow_add, ← two_mul, pow_mul]
      simp
  exact AlgHom.congr_fun hhom P

private theorem phiSigned_coeff_eq {D : ℕ} (K : Type*) [CommRing K]
    (e e' : Fin (D + 1) →₀ ℕ) :
    (phiSigned D K (MvPolynomial.monomial e (1 : K))).coeff e' =
      expSign K e' * (phiPlain D K (MvPolynomial.monomial e (1 : K))).coeff e' * expSign K e := by
  rw [phiSigned_eq_conj_phiPlain, signMap_monomial]
  have hsm : MvPolynomial.monomial e (expSign K e) =
      expSign K e • MvPolynomial.monomial e (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, map_smul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
  set Q := phiPlain D K (MvPolynomial.monomial e (1 : K))
  have hQ : (signMap D K Q).coeff e' = expSign K e' * Q.coeff e' := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hterm (d : Fin (D + 1) →₀ ℕ) :
        (signMap D K (MvPolynomial.monomial d (Q.coeff d))).coeff e' =
          if d = e' then expSign K e' * Q.coeff e' else 0 := by
      have hm : MvPolynomial.monomial d (Q.coeff d) = Q.coeff d • MvPolynomial.monomial d 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, signMap_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        smul_eq_mul]
      split_ifs with hd
      · subst hd; ring
      · simp
    simp_rw [hterm]
    by_cases hmem : e' ∈ Q.support
    · rw [Finset.sum_eq_single e']
      · simp
      · intro b _ hbe; simp [hbe]
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
      · intro b hb; have hbe : b ≠ e' := fun h => hmem (h ▸ hb); simp [hbe]
  rw [hQ]; ring

/-! ### 2. Euler-Block Matrix & Exact Scalar Bridge -/

/-- Exact `(s, k)` Euler-block matrix of `originContact (d + 1) m K`. -/
def blockMat (d m J s k : ℕ) (K : Type*) [Field K] :
    Matrix (blockTargExp (d + 1) m J s k) (blockDomExp (d + 1) J s k) K :=
  fun e' e =>
    jetCoeff (originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J)))
      e'.1 (jetIdx e'.1 + k - J)

/-- Pure scalar matrix of `phiPlain (d + 1) K` on `(blockTargExp, blockDomExp)`. -/
def phiBlockMat (d m J s k : ℕ) (K : Type*) [Field K] :
    Matrix (blockTargExp (d + 1) m J s k) (blockDomExp (d + 1) J s k) K :=
  fun e' e => (phiPlain (d + 1) K (MvPolynomial.monomial e.1 (1 : K))).coeff e'.1

private theorem blockMat_entry_eq {d m J s k : ℕ} (K : Type*) [Field K]
    (e' : blockTargExp (d + 1) m J s k) (e : blockDomExp (d + 1) J s k) :
    blockMat d m J s k K e' e = expSign K e'.1 * phiBlockMat d m J s k K e' e * expSign K e.1 := by
  unfold blockMat phiBlockMat
  rw [← phiSigned_coeff_eq]
  obtain ⟨_, hlo_e, _⟩ := mem_blockDomExp.mp e.2
  obtain ⟨_, hlo_e', hm_e'⟩ := mem_blockTargExp.mp e'.2
  let u := jetIdx e.1 + k - J
  let u' := jetIdx e'.1 + k - J
  have hlt : u' + (d + 1 + 1) * e'.1 0 < m := by dsimp only [u']; omega
  rw [originContact_apply, jetCoeff_truncContact, ite_eq_left hlt]
  have heval :
      (phiSigned (d + 1) K (MvPolynomial.monomial e.1 (1 : K))).coeff e'.1 =
        ((backShiftMap (d + 1) K (jetMon K e.1 u)).coeff e'.1).eval 1 := by
    rw [← evalT1_jetMon (K := K) e.1 u, ← evalT1_comp_backShiftMap, evalT1_coeff]
  rw [heval]
  set p : Polynomial K := (backShiftMap (d + 1) K (jetMon K e.1 u)).coeff e'.1
  have hsupp : ∀ v ∈ p.support, v = u' := by
    intro v hv
    have hnz : jetCoeff (backShiftMap (d + 1) K (jetMon K e.1 u)) e'.1 v ≠ 0 :=
      Polynomial.mem_support_iff.mp hv
    obtain ⟨_, heul, _⟩ := backShift_tail_le e.1 u e'.1 v hnz
    dsimp only [u, u'] at heul ⊢
    omega
  have hp_eq : p = Polynomial.monomial u' (p.coeff u') := by
    conv_lhs => rw [p.as_sum_support]
    by_cases hmem : u' ∈ p.support
    · rw [Finset.sum_eq_single u']
      · intro v hv hne; exact absurd (hsupp v hv) hne
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hmem, map_zero]
      · intro v hv; exact absurd (hsupp v hv) (fun h => hmem (h ▸ hv))
  conv_rhs => rw [hp_eq, Polynomial.eval_monomial, one_pow, mul_one]
  rfl

/-- Helper: reindexing a matrix by row and column equivalences preserves rank. -/
private theorem matrix_rank_submatrix_equiv {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β']
    {K : Type*} [Field K] (eR : α' ≃ α) (eC : β' ≃ β) (M : Matrix α β K) :
    (M.submatrix eR eC).rank = M.rank := by
  let PL : Matrix α' α K := Matrix.of fun i j => if eR i = j then 1 else 0
  let PR : Matrix β β' K := Matrix.of fun i j => if i = eC j then 1 else 0
  have h1 : M.submatrix eR eC = PL * M * PR := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, PL, PR, Matrix.of_apply]
    rw [Finset.sum_eq_single (eC j)]
    · rw [ite_eq_left rfl, mul_one, Finset.sum_eq_single (eR i)]
      · rw [ite_eq_left rfl, one_mul]
      · intro k _ hk; rw [ite_eq_right (Ne.symm hk), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; rw [ite_eq_right hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let QL : Matrix α α' K := Matrix.of fun i j => if eR.symm i = j then 1 else 0
  let QR : Matrix β' β K := Matrix.of fun i j => if i = eC.symm j then 1 else 0
  have h2 : M = QL * M.submatrix eR eC * QR := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, QL, QR, Matrix.of_apply]
    rw [Finset.sum_eq_single (eC.symm j)]
    · rw [ite_eq_left rfl, mul_one, Finset.sum_eq_single (eR.symm i)]
      · rw [ite_eq_left rfl, one_mul, eR.apply_symm_apply, eC.apply_symm_apply]
      · intro k _ hk; rw [ite_eq_right (Ne.symm hk), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; rw [ite_eq_right hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply le_antisymm
  · rw [h1]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [h2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Helper: multiplying rows and columns of a matrix by nonzero scalars preserves rank. -/
private theorem matrix_rank_diag_scale {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {K : Type*} [Field K]
    (M : Matrix α β K) (r : α → K) (c : β → K)
    (hr : ∀ a, r a ≠ 0) (hc : ∀ b, c b ≠ 0) :
    (Matrix.of fun a b => r a * M a b * c b).rank = M.rank := by
  let N : Matrix α β K := Matrix.of fun a b => r a * M a b * c b
  have hN : N = Matrix.diagonal r * M * Matrix.diagonal c := by
    ext a b
    simp [N, Matrix.mul_apply, Matrix.diagonal_apply]
  have hle1 : N.rank ≤ M.rank := by
    rw [hN]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hM : M = Matrix.diagonal (fun a => (r a)⁻¹) * N * Matrix.diagonal (fun b => (c b)⁻¹) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq', N, Matrix.of_apply]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hr a), one_mul, mul_assoc,
      mul_inv_cancel₀ (hc b), mul_one]
  have hle2 : M.rank ≤ N.rank := by
    conv_lhs => rw [hM]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle1 hle2

private theorem expSign_ne_zero {D : ℕ} (K : Type*) [Field K] (e : Fin (D + 1) →₀ ℕ) :
    expSign K e ≠ 0 := by
  intro h0
  have h1 := expSign_mul_self K e
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

theorem blockMat_rank_eq_phiBlockMat (d m J s k : ℕ) (K : Type*) [Field K] :
    (blockMat d m J s k K).rank = (phiBlockMat d m J s k K).rank := by
  have heq : blockMat d m J s k K =
      Matrix.of fun e' e => expSign K e'.1 * phiBlockMat d m J s k K e' e * expSign K e.1 := by
    ext e' e; exact blockMat_entry_eq K e' e
  rw [heq]
  exact matrix_rank_diag_scale (phiBlockMat d m J s k K)
    (fun e' => expSign K e'.1) (fun e => expSign K e.1)
    (fun e' => expSign_ne_zero K e'.1) (fun e => expSign_ne_zero K e.1)

/-! ### 3. Matrix Representation of Linear Maps on Homogeneous `ScalarPoly` Spaces -/

/-- Support of `f (monomial e 1)` for a homogeneous degree-1 variable substitution. -/
private theorem homog_support_of_vars {D : ℕ} {K : Type*} [CommRing K]
    (f : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (hvar : ∀ (i : Fin (D + 1)) (e' : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i)).coeff e' ≠ 0 → grade e' = 1)
    (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (f (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0) :
    grade e' = grade e := by
  have hmul : ∀ (P Q : ScalarPoly D K) (a b : ℕ),
      (∀ d, P.coeff d ≠ 0 → grade d = a) →
      (∀ d, Q.coeff d ≠ 0 → grade d = b) →
      ∀ d, (P * Q).coeff d ≠ 0 → grade d = a + b := by
    intro P Q a b hP hQ d hd
    rw [MvPolynomial.coeff_mul] at hd
    have hex : ∃ x ∈ Finset.antidiagonal d, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finset.sum_eq_zero fun x hx => h x hx)
    obtain ⟨⟨x1, x2⟩, hxmem, hxne⟩ := hex
    have hx1 : P.coeff x1 ≠ 0 := left_ne_zero_of_mul hxne
    have hx2 : Q.coeff x2 ≠ 0 := right_ne_zero_of_mul hxne
    rw [← (Finset.mem_antidiagonal.mp hxmem), grade_add, hP x1 hx1, hQ x2 hx2]
  have hpow : ∀ (i : Fin (D + 1)) (n : ℕ) (d : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i) ^ n).coeff d ≠ 0 → grade d = n := by
    intro i n
    induction n with
    | zero =>
      intro d hd
      rw [pow_zero, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h0
      · subst h0; exact grade_zero
      · exact absurd rfl hd
    | succ n ih =>
      intro d hd
      rw [pow_succ] at hd
      exact hmul _ _ n 1 ih (hvar i) d hd
  have hprod : ∀ (S : Finset (Fin (D + 1))) (d : Fin (D + 1) →₀ ℕ),
      (∏ i ∈ S, f (MvPolynomial.X i) ^ e i).coeff d ≠ 0 → grade d = ∑ i ∈ S, e i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro d hd
      rw [Finset.prod_empty, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h0
      · subst h0; simp [grade_zero]
      · exact absurd rfl hd
    | insert a S ha ih =>
      intro d hd
      rw [Finset.prod_insert ha] at hd
      rw [Finset.sum_insert ha]
      exact hmul _ _ (e a) (∑ i ∈ S, e i) (hpow a (e a)) ih d hd
  have hm : f (MvPolynomial.monomial e (1 : K)) = ∏ i : Fin (D + 1), f (MvPolynomial.X i) ^ e i := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp)]
    refine Finset.prod_congr rfl fun i _ => map_pow f (MvPolynomial.X i) (e i)
  rw [hm] at hne
  exact hprod Finset.univ e' hne

/-- Support jetIdx monotonicity when every `f (X i)` only uses variables `j` with `i ≤ j` (up)
or `j ≤ i` (down). -/
private theorem jetIdx_mono_of_vars {D : ℕ} {K : Type*} [CommRing K]
    (f : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (hvar : ∀ (i : Fin (D + 1)) (e' : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i)).coeff e' ≠ 0 → i.val ≤ jetIdx e')
    (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (f (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0) :
    jetIdx e ≤ jetIdx e' := by
  have hmul : ∀ (P Q : ScalarPoly D K) (a b : ℕ),
      (∀ d, P.coeff d ≠ 0 → a ≤ jetIdx d) →
      (∀ d, Q.coeff d ≠ 0 → b ≤ jetIdx d) →
      ∀ d, (P * Q).coeff d ≠ 0 → a + b ≤ jetIdx d := by
    intro P Q a b hP hQ d hd
    rw [MvPolynomial.coeff_mul] at hd
    have hex : ∃ x ∈ Finset.antidiagonal d, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finset.sum_eq_zero fun x hx => h x hx)
    obtain ⟨⟨x1, x2⟩, hxmem, hxne⟩ := hex
    rw [← (Finset.mem_antidiagonal.mp hxmem), jetIdx_add]
    exact Nat.add_le_add (hP x1 (left_ne_zero_of_mul hxne)) (hQ x2 (right_ne_zero_of_mul hxne))
  have hpow : ∀ (i : Fin (D + 1)) (n : ℕ) (d : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i) ^ n).coeff d ≠ 0 → i.val * n ≤ jetIdx d := by
    intro i n
    induction n with
    | zero => intro d _; simp
    | succ n ih =>
      intro d hd
      rw [pow_succ] at hd
      have h := hmul _ _ (i.val * n) i.val ih (hvar i) d hd
      rw [Nat.mul_succ]; exact h
  have hprod : ∀ (S : Finset (Fin (D + 1))) (d : Fin (D + 1) →₀ ℕ),
      (∏ i ∈ S, f (MvPolynomial.X i) ^ e i).coeff d ≠ 0 →
        ∑ i ∈ S, i.val * e i ≤ jetIdx d := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro d _; simp
    | insert a S ha ih =>
      intro d hd
      rw [Finset.prod_insert ha] at hd
      rw [Finset.sum_insert ha]
      exact hmul _ _ (a.val * e a) (∑ i ∈ S, i.val * e i) (hpow a (e a)) ih d hd
  have hm : f (MvPolynomial.monomial e (1 : K)) = ∏ i : Fin (D + 1), f (MvPolynomial.X i) ^ e i := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp)]
    refine Finset.prod_congr rfl fun i _ => map_pow f (MvPolynomial.X i) (e i)
  rw [hm] at hne
  exact hprod Finset.univ e' hne

private theorem jetIdx_anti_of_vars {D : ℕ} {K : Type*} [CommRing K]
    (f : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (hvar : ∀ (i : Fin (D + 1)) (e' : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i)).coeff e' ≠ 0 → jetIdx e' ≤ i.val)
    (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (f (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0) :
    jetIdx e' ≤ jetIdx e := by
  have hmul : ∀ (P Q : ScalarPoly D K) (a b : ℕ),
      (∀ d, P.coeff d ≠ 0 → jetIdx d ≤ a) →
      (∀ d, Q.coeff d ≠ 0 → jetIdx d ≤ b) →
      ∀ d, (P * Q).coeff d ≠ 0 → jetIdx d ≤ a + b := by
    intro P Q a b hP hQ d hd
    rw [MvPolynomial.coeff_mul] at hd
    have hex : ∃ x ∈ Finset.antidiagonal d, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finset.sum_eq_zero fun x hx => h x hx)
    obtain ⟨⟨x1, x2⟩, hxmem, hxne⟩ := hex
    rw [← (Finset.mem_antidiagonal.mp hxmem), jetIdx_add]
    exact Nat.add_le_add (hP x1 (left_ne_zero_of_mul hxne)) (hQ x2 (right_ne_zero_of_mul hxne))
  have hpow : ∀ (i : Fin (D + 1)) (n : ℕ) (d : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i) ^ n).coeff d ≠ 0 → jetIdx d ≤ i.val * n := by
    intro i n
    induction n with
    | zero =>
      intro d hd
      rw [pow_zero, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h0
      · subst h0; simp [jetIdx_zero]
      · exact absurd rfl hd
    | succ n ih =>
      intro d hd
      rw [pow_succ] at hd
      have h := hmul _ _ (i.val * n) i.val ih (hvar i) d hd
      rw [Nat.mul_succ]; exact h
  have hprod : ∀ (S : Finset (Fin (D + 1))) (d : Fin (D + 1) →₀ ℕ),
      (∏ i ∈ S, f (MvPolynomial.X i) ^ e i).coeff d ≠ 0 →
        jetIdx d ≤ ∑ i ∈ S, i.val * e i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro d hd
      rw [Finset.prod_empty, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h0
      · subst h0; simp [jetIdx_zero]
      · exact absurd rfl hd
    | insert a S ha ih =>
      intro d hd
      rw [Finset.prod_insert ha] at hd
      rw [Finset.sum_insert ha]
      exact hmul _ _ (a.val * e a) (∑ i ∈ S, i.val * e i) (hpow a (e a)) ih d hd
  have hm : f (MvPolynomial.monomial e (1 : K)) = ∏ i : Fin (D + 1), f (MvPolynomial.X i) ^ e i := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp)]
    refine Finset.prod_congr rfl fun i _ => map_pow f (MvPolynomial.X i) (e i)
  rw [hm] at hne
  exact hprod Finset.univ e' hne

private theorem e0_eq_of_vars {D : ℕ} {K : Type*} [CommRing K]
    (f : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (h0 : f (MvPolynomial.X 0) = MvPolynomial.X 0)
    (hs : ∀ (j : Fin D) (e' : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X j.succ)).coeff e' ≠ 0 → e' 0 = 0)
    (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (f (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0) :
    e' 0 = e 0 := by
  have hmul : ∀ (P Q : ScalarPoly D K) (a b : ℕ),
      (∀ d, P.coeff d ≠ 0 → d 0 = a) →
      (∀ d, Q.coeff d ≠ 0 → d 0 = b) →
      ∀ d, (P * Q).coeff d ≠ 0 → d 0 = a + b := by
    intro P Q a b hP hQ d hd
    rw [MvPolynomial.coeff_mul] at hd
    have hex : ∃ x ∈ Finset.antidiagonal d, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finset.sum_eq_zero fun x hx => h x hx)
    obtain ⟨⟨x1, x2⟩, hxmem, hxne⟩ := hex
    rw [← (Finset.mem_antidiagonal.mp hxmem), Finsupp.coe_add, Pi.add_apply,
      hP x1 (left_ne_zero_of_mul hxne), hQ x2 (right_ne_zero_of_mul hxne)]
  have hpow_s : ∀ (j : Fin D) (n : ℕ) (d : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X j.succ) ^ n).coeff d ≠ 0 → d 0 = 0 := by
    intro j n
    induction n with
    | zero =>
      intro d hd; rw [pow_zero, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h; · subst h; simp
      · exact absurd rfl hd
    | succ n ih =>
      intro d hd; rw [pow_succ] at hd
      exact hmul _ _ 0 0 ih (hs j) d hd
  have hprod_s : ∀ (S : Finset (Fin D)) (d : Fin (D + 1) →₀ ℕ),
      (∏ j ∈ S, f (MvPolynomial.X j.succ) ^ e j.succ).coeff d ≠ 0 → d 0 = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro d hd; rw [Finset.prod_empty, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h; · subst h; simp
      · exact absurd rfl hd
    | insert a S ha ih =>
      intro d hd; rw [Finset.prod_insert ha] at hd
      exact hmul _ _ 0 0 (hpow_s a (e a.succ)) ih d hd
  have hm : f (MvPolynomial.monomial e (1 : K)) =
      MvPolynomial.X 0 ^ e 0 * ∏ j : Fin D, f (MvPolynomial.X j.succ) ^ e j.succ := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ, map_pow, h0]
    congr 1
    refine Finset.prod_congr rfl fun j _ => map_pow f (MvPolynomial.X j.succ) (e j.succ)
  rw [hm] at hne
  have hx0 : ∀ d, ((MvPolynomial.X (R := K) (0 : Fin (D + 1))) ^ e 0).coeff d ≠ 0 → d 0 = e 0 := by
    intro d hd
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hd
    split_ifs at hd with h
    · rw [← h, Finsupp.single_eq_same]
    · exact absurd rfl hd
  have h := hmul _ _ (e 0) 0 hx0 (hprod_s Finset.univ) e' hne
  omega

/-- Finite set of all exponents `Fin (D + 1) →₀ ℕ` with `grade e = s`. -/
def homogExp (D s : ℕ) : Finset (Fin (D + 1) →₀ ℕ) :=
  (boxExpFinset D s (D * s)).filter fun e => grade e = s

theorem mem_homogExp {D s : ℕ} {e : Fin (D + 1) →₀ ℕ} :
    e ∈ homogExp D s ↔ grade e = s := by
  unfold homogExp
  rw [Finset.mem_filter, mem_boxExpFinset_iff]
  constructor
  · exact fun h => h.2
  · intro hs
    refine ⟨⟨hs.le, ?_⟩, hs⟩
    rw [← hs]; exact jetIdx_le_mul_grade e

/-- Submatrix of an `AlgHom` `f` on arbitrary row/column exponent sets `R, C`. -/
def algMat {D : ℕ} {K : Type*} [CommRing K] (f : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (R C : Finset (Fin (D + 1) →₀ ℕ)) : Matrix R C K :=
  fun r c => (f (MvPolynomial.monomial c.1 (1 : K))).coeff r.1

/-- Matrix multiplication matches composition of grade-preserving `AlgHom`s on `homogExp D s`. -/
private theorem algMat_comp_homog {D s : ℕ} {K : Type*} [CommRing K]
    (f g : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (hg : ∀ e e', (g (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → grade e' = grade e)
    (R C : Finset (Fin (D + 1) →₀ ℕ))
    (hC : ∀ c ∈ C, grade c = s) :
    algMat (f.comp g) R C = algMat f R (homogExp D s) * algMat g (homogExp D s) C := by
  ext r c
  rw [Matrix.mul_apply]
  unfold algMat
  change (f (g (MvPolynomial.monomial c.1 (1 : K)))).coeff r.1 = _
  set Q := g (MvPolynomial.monomial c.1 (1 : K))
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hsub : Q.support ⊆ homogExp D s := by
    intro d hd
    rw [mem_homogExp, hg c.1 d (MvPolynomial.mem_support_iff.mp hd), hC c.1 c.2]
  have hsum :
      (∑ d ∈ Q.support, (f (MvPolynomial.monomial d (Q.coeff d))).coeff r.1) =
      ∑ d ∈ homogExp D s, (f (MvPolynomial.monomial d (1 : K))).coeff r.1 * Q.coeff d := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hm : MvPolynomial.monomial d (Q.coeff d) = Q.coeff d • MvPolynomial.monomial d 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
    · intro d _ hd
      rw [MvPolynomial.notMem_support_iff.mp hd, mul_zero]
  rw [hsum]
  exact (Finset.sum_coe_sort (homogExp D s)
    (fun d => (f (MvPolynomial.monomial d (1 : K))).coeff r.1 * Q.coeff d)).symm

/-- Submatrix conjugation preserves rank when `L, L⁻¹` preserve `R^c` and `Rmap, Rmap⁻¹` preserve `C`. -/
private theorem algMat_rank_eq_of_conj {D s : ℕ} {K : Type*} [Field K]
    (L LInv F Rmap RmapInv : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (R C : Finset (Fin (D + 1) →₀ ℕ))
    (hR : R ⊆ homogExp D s) (hC : C ⊆ homogExp D s)
    (hLInv_id : LInv.comp L = AlgHom.id K _)
    (hR_id : Rmap.comp RmapInv = AlgHom.id K _)
    (hLg : ∀ e e', (L (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → grade e' = grade e)
    (hFg : ∀ e e', (F (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → grade e' = grade e)
    (hRg : ∀ e e', (Rmap (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → grade e' = grade e)
    (hRIg : ∀ e e', (RmapInv (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → grade e' = grade e)
    (hL_ker : ∀ d ∈ homogExp D s, d ∉ R → ∀ r ∈ R, (L (MvPolynomial.monomial d 1)).coeff r = 0)
    (hLI_ker : ∀ d ∈ homogExp D s, d ∉ R → ∀ r ∈ R, (LInv (MvPolynomial.monomial d 1)).coeff r = 0)
    (hR_pres : ∀ c ∈ C, ∀ d, (Rmap (MvPolynomial.monomial c 1)).coeff d ≠ 0 → d ∈ C)
    (hRI_pres : ∀ c ∈ C, ∀ d, (RmapInv (MvPolynomial.monomial c 1)).coeff d ≠ 0 → d ∈ C) :
    (algMat (L.comp (F.comp Rmap)) R C).rank = (algMat F R C).rank := by
  have hC_s : ∀ c ∈ C, grade c = s := fun c hc => mem_homogExp.mp (hC hc)
  have hR_s : ∀ r ∈ R, grade r = s := fun r hr => mem_homogExp.mp (hR hr)
  have hH_s : ∀ d ∈ homogExp D s, grade d = s := fun d hd => mem_homogExp.mp hd
  have hFRg : ∀ e e', ((F.comp Rmap) (MvPolynomial.monomial e 1)).coeff e' ≠ 0 → grade e' = grade e := by
    intro e e' hne
    have hcomp := algMat_comp_homog F Rmap hRg {e'} {e} (fun c hc => by simp at hc; subst hc; rfl)
    have hent : algMat (F.comp Rmap) {e'} {e} ⟨e', Finset.mem_singleton_self _⟩ ⟨e, Finset.mem_singleton_self _⟩ =
        (algMat F {e'} (homogExp D (grade e)) * algMat Rmap (homogExp D (grade e)) {e})
          ⟨e', Finset.mem_singleton_self _⟩ ⟨e, Finset.mem_singleton_self _⟩ := by
      rw [hcomp]
    rw [Matrix.mul_apply] at hent
    change ((F.comp Rmap) (MvPolynomial.monomial e 1)).coeff e' = _ at hent
    rw [hent] at hne
    have hex : ∃ d : homogExp D (grade e),
        algMat F {e'} (homogExp D (grade e)) ⟨e', Finset.mem_singleton_self _⟩ d *
          algMat Rmap (homogExp D (grade e)) {e} d ⟨e, Finset.mem_singleton_self _⟩ ≠ 0 := by
      by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun d _ => h d)
    obtain ⟨d, hd⟩ := hex
    have h1 := hFg d.1 e' (left_ne_zero_of_mul hd)
    rw [h1, mem_homogExp.mp d.2]
  have hmul_L : ∀ (G : ScalarPoly D K →ₐ[K] ScalarPoly D K)
      (hGg : ∀ e e', (G (MvPolynomial.monomial e 1)).coeff e' ≠ 0 → grade e' = grade e),
      algMat (L.comp G) R C = algMat L R R * algMat G R C := by
    intro G hGg
    rw [algMat_comp_homog L G hGg R C hC_s]
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [algMat]
    rw [Finset.sum_coe_sort (homogExp D s)
      (fun d => (L (MvPolynomial.monomial d 1)).coeff r.1 * (G (MvPolynomial.monomial c.1 1)).coeff d)]
    rw [Finset.sum_coe_sort R
      (fun d => (L (MvPolynomial.monomial d 1)).coeff r.1 * (G (MvPolynomial.monomial c.1 1)).coeff d)]
    symm
    refine Finset.sum_subset hR fun d hd hdR => ?_
    rw [hL_ker d hd hdR r.1 r.2, zero_mul]
  have hmul_LI : ∀ (G : ScalarPoly D K →ₐ[K] ScalarPoly D K)
      (hGg : ∀ e e', (G (MvPolynomial.monomial e 1)).coeff e' ≠ 0 → grade e' = grade e),
      algMat (LInv.comp G) R C = algMat LInv R R * algMat G R C := by
    intro G hGg
    rw [algMat_comp_homog LInv G hGg R C hC_s]
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [algMat]
    rw [Finset.sum_coe_sort (homogExp D s)
      (fun d => (LInv (MvPolynomial.monomial d 1)).coeff r.1 * (G (MvPolynomial.monomial c.1 1)).coeff d)]
    rw [Finset.sum_coe_sort R
      (fun d => (LInv (MvPolynomial.monomial d 1)).coeff r.1 * (G (MvPolynomial.monomial c.1 1)).coeff d)]
    symm
    refine Finset.sum_subset hR fun d hd hdR => ?_
    rw [hLI_ker d hd hdR r.1 r.2, zero_mul]
  have hmul_R : ∀ (G : ScalarPoly D K →ₐ[K] ScalarPoly D K),
      algMat (G.comp Rmap) R C = algMat G R C * algMat Rmap C C := by
    intro G
    rw [algMat_comp_homog G Rmap hRg R C hC_s]
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [algMat]
    rw [Finset.sum_coe_sort (homogExp D s)
      (fun d => (G (MvPolynomial.monomial d 1)).coeff r.1 * (Rmap (MvPolynomial.monomial c.1 1)).coeff d)]
    rw [Finset.sum_coe_sort C
      (fun d => (G (MvPolynomial.monomial d 1)).coeff r.1 * (Rmap (MvPolynomial.monomial c.1 1)).coeff d)]
    symm
    refine Finset.sum_subset hC fun d _ hdC => ?_
    have h0 : (Rmap (MvPolynomial.monomial c.1 1)).coeff d = 0 := by
      by_contra hnz; exact hdC (hR_pres c.1 c.2 d hnz)
    rw [h0, mul_zero]
  have hmul_RI : ∀ (G : ScalarPoly D K →ₐ[K] ScalarPoly D K),
      algMat (G.comp RmapInv) R C = algMat G R C * algMat RmapInv C C := by
    intro G
    rw [algMat_comp_homog G RmapInv hRIg R C hC_s]
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [algMat]
    rw [Finset.sum_coe_sort (homogExp D s)
      (fun d => (G (MvPolynomial.monomial d 1)).coeff r.1 * (RmapInv (MvPolynomial.monomial c.1 1)).coeff d)]
    rw [Finset.sum_coe_sort C
      (fun d => (G (MvPolynomial.monomial d 1)).coeff r.1 * (RmapInv (MvPolynomial.monomial c.1 1)).coeff d)]
    symm
    refine Finset.sum_subset hC fun d _ hdC => ?_
    have h0 : (RmapInv (MvPolynomial.monomial c.1 1)).coeff d = 0 := by
      by_contra hnz; exact hdC (hRI_pres c.1 c.2 d hnz)
    rw [h0, mul_zero]
  have h1 : algMat (L.comp (F.comp Rmap)) R C =
      algMat L R R * algMat F R C * algMat Rmap C C := by
    rw [hmul_L (F.comp Rmap) hFRg, hmul_R F, Matrix.mul_assoc]
  have h2 : algMat F R C =
      algMat LInv R R * algMat (L.comp (F.comp Rmap)) R C * algMat RmapInv C C := by
    have hFLg : ∀ e e', ((L.comp (F.comp Rmap)) (MvPolynomial.monomial e 1)).coeff e' ≠ 0 →
        grade e' = grade e := by
      intro e e' hne
      have hcomp := algMat_comp_homog L (F.comp Rmap) hFRg {e'} {e}
        (fun c hc => by simp at hc; subst hc; rfl)
      have hent : algMat (L.comp (F.comp Rmap)) {e'} {e}
          ⟨e', Finset.mem_singleton_self _⟩ ⟨e, Finset.mem_singleton_self _⟩ =
        (algMat L {e'} (homogExp D (grade e)) * algMat (F.comp Rmap) (homogExp D (grade e)) {e})
          ⟨e', Finset.mem_singleton_self _⟩ ⟨e, Finset.mem_singleton_self _⟩ := by rw [hcomp]
      rw [Matrix.mul_apply] at hent
      change ((L.comp (F.comp Rmap)) (MvPolynomial.monomial e 1)).coeff e' = _ at hent
      rw [hent] at hne
      have hex : ∃ d : homogExp D (grade e),
          algMat L {e'} (homogExp D (grade e)) ⟨e', Finset.mem_singleton_self _⟩ d *
            algMat (F.comp Rmap) (homogExp D (grade e)) {e} d ⟨e, Finset.mem_singleton_self _⟩ ≠ 0 := by
        by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun d _ => h d)
      obtain ⟨d, hd⟩ := hex
      rw [hLg d.1 e' (left_ne_zero_of_mul hd), mem_homogExp.mp d.2]
    have hcomp_eq : (LInv.comp (L.comp (F.comp Rmap))).comp RmapInv = F := by
      rw [← AlgHom.comp_assoc, hLInv_id, AlgHom.id_comp, AlgHom.comp_assoc, hR_id, AlgHom.comp_id]
    rw [← hmul_LI (L.comp (F.comp Rmap)) hFLg, ← hmul_RI (LInv.comp (L.comp (F.comp Rmap))),
      hcomp_eq]
  apply le_antisymm
  · rw [h1]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [h2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-! ### 4. Theorem 2.1: Exact Two-Region Universal Rank Theorem via `Psi_cyc` -/

/-- Right automorphism `A`: `X_D ↦ ∑_{j=1}^D X_j`, `X_i ↦ X_i` (`i < D`). -/
def mapA (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    if i = Fin.last (d + 1) then ∑ j : Fin (d + 1), MvPolynomial.X j.succ
    else MvPolynomial.X i

/-- Inverse `A⁻¹`: `X_D ↦ X_D - ∑_{j=1}^{D-1} X_j`, `X_i ↦ X_i` (`i < D`). -/
def mapAInv (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    if i = Fin.last (d + 1) then
      MvPolynomial.X (Fin.last (d + 1)) - ∑ r : Fin d, MvPolynomial.X r.castSucc.succ
    else MvPolynomial.X i

/-- Left automorphism `B`: `X_0 ↦ X_0`, `X_{j+1} ↦ ∑_{r ≥ j} X_{r+1}`. -/
def mapB (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    Fin.cases (MvPolynomial.X 0)
      (fun j : Fin (d + 1) => ∑ r : Fin (d + 1), if j.val ≤ r.val then MvPolynomial.X r.succ else 0)
      i

/-- Inverse `B⁻¹`: `X_0 ↦ X_0`, `X_i ↦ X_i - X_{i+1}` (`1 ≤ i < D`), `X_D ↦ X_D`. -/
def mapBInv (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    Fin.cases (MvPolynomial.X 0)
      (fun j : Fin (d + 1) =>
        Fin.lastCases (MvPolynomial.X (Fin.last (d + 1)))
          (fun r : Fin d => MvPolynomial.X r.castSucc.succ - MvPolynomial.X r.succ.succ) j)
      i

/-- Cyclic conjugation `Psi_cyc = B⁻¹ ∘ Phi_D ∘ A`. -/
def psiCyc (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  (mapBInv d K).comp ((phiPlain (d + 1) K).comp (mapA d K))

private theorem mapBInv_sum_tail (d : ℕ) (K : Type*) [CommRing K] (j : Fin (d + 1)) :
    (∑ r : Fin (d + 1), if j.val ≤ r.val then mapBInv d K (MvPolynomial.X r.succ) else 0) =
      MvPolynomial.X j.succ := by
  have hdown : ∀ (k : ℕ) (hk : k ≤ d),
      (∑ r : Fin (d + 1), if d - k ≤ r.val then mapBInv d K (MvPolynomial.X r.succ) else 0) =
        MvPolynomial.X (⟨d - k, by omega⟩ : Fin (d + 1)).succ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      rw [Finset.sum_eq_single (Fin.last d)]
      · rw [Fin.val_last, ite_eq_left le_rfl]
        simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_last]
        rfl
      · intro r _ hne
        have hlt : ¬ d ≤ r.val := by
          have := r.isLt
          have hnv : r.val ≠ d := fun h => hne (Fin.ext h)
          omega
        rw [ite_eq_right hlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro hk
      let idx : Fin (d + 1) := ⟨d - (k + 1), by omega⟩
      let idx' : Fin d := ⟨d - (k + 1), by omega⟩
      have hidx_eq : idx = idx'.castSucc := Fin.ext rfl
      have hsplit :
          (∑ r : Fin (d + 1), if d - (k + 1) ≤ r.val then mapBInv d K (MvPolynomial.X r.succ) else 0) =
          mapBInv d K (MvPolynomial.X idx.succ) +
            ∑ r : Fin (d + 1), if d - k ≤ r.val then mapBInv d K (MvPolynomial.X r.succ) else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        rw [ite_eq_left (by simp [idx])]
        congr 1
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        have h0 : ¬ d - k ≤ idx.val := by simp [idx]; omega
        rw [ite_eq_right h0, zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r.val ≠ d - (k + 1) := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        by_cases hle : d - k ≤ r.val
        · rw [ite_eq_left hle, ite_eq_left (by omega)]
        · rw [ite_eq_right hle, ite_eq_right (by omega)]
      rw [hsplit, ih (by omega)]
      have hBidx : mapBInv d K (MvPolynomial.X idx.succ) =
          MvPolynomial.X idx.succ - MvPolynomial.X (⟨d - k, by omega⟩ : Fin (d + 1)).succ := by
        rw [hidx_eq]
        simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_castSucc]
        congr 2
        ext
        simp [idx']
        omega
      rw [hBidx, sub_add_cancel]
  have hj := hdown (d - j.val) (Nat.sub_le d j.val)
  have hsub : d - (d - j.val) = j.val := Nat.sub_sub_self (Nat.lt_succ_iff.mp j.isLt)
  simpa only [hsub, Fin.eta] using hj

private theorem mapB_comp_mapBInv (d : ℕ) (K : Type*) [CommRing K] :
    (mapB d K).comp (mapBInv d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  refine Fin.cases ?_ ?_ i
  · simp [mapB, mapBInv]
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [AlgHom.comp_apply, mapBInv, mapB, MvPolynomial.aeval_X, Fin.cases_succ,
        Fin.lastCases_last, AlgHom.id_apply]
      have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
      rw [← hlast]
      simp only [Fin.cases_succ]
      rw [Finset.sum_eq_single (Fin.last d)]
      · rw [ite_eq_left le_rfl]
      · intro r _ hne
        have hlt : ¬ (Fin.last d : Fin (d + 1)).val ≤ r.val := by
          have := r.isLt; have hnv : r.val ≠ d := fun h => hne (Fin.ext h); simp; omega
        rw [ite_eq_right hlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r
      simp only [AlgHom.comp_apply, mapBInv, mapB, MvPolynomial.aeval_X, Fin.cases_succ,
        Fin.lastCases_castSucc, map_sub, AlgHom.id_apply]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r.castSucc]
      · rw [ite_eq_left le_rfl, ite_eq_right (by simp), sub_zero]
      · intro x _ hne
        have hnv : x.val ≠ r.val := fun h => hne (Fin.ext h)
        by_cases hle : r.val + 1 ≤ x.val
        · rw [ite_eq_left (by simp; omega), ite_eq_left (by simp; omega), sub_self]
        · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), sub_self]
      · intro h; exact absurd (Finset.mem_univ _) h

private theorem mapBInv_comp_mapB (d : ℕ) (K : Type*) [CommRing K] :
    (mapBInv d K).comp (mapB d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  refine Fin.cases ?_ ?_ i
  · simp [mapB, mapBInv]
  · intro j
    simp only [AlgHom.comp_apply, mapB, MvPolynomial.aeval_X, Fin.cases_succ, map_sum,
      AlgHom.id_apply]
    have hterm (r : Fin (d + 1)) :
        mapBInv d K (if j.val ≤ r.val then MvPolynomial.X r.succ else 0) =
          if j.val ≤ r.val then mapBInv d K (MvPolynomial.X r.succ) else 0 := by
      split_ifs <;> simp
    simp_rw [hterm]
    exact mapBInv_sum_tail d K j

private theorem mapA_comp_mapAInv (d : ℕ) (K : Type*) [CommRing K] :
    (mapA d K).comp (mapAInv d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, mapAInv, MvPolynomial.aeval_X, AlgHom.id_apply]
  split_ifs with hi
  · rw [hi, map_sub, map_sum]
    simp only [mapA, MvPolynomial.aeval_X, ite_true]
    have hne (r : Fin d) : r.castSucc.succ ≠ Fin.last (d + 1) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp_rw [ite_eq_right (hne _)]
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
    rw [hlast, add_sub_cancel_left]
  · simp [mapA, hi]

private theorem mapAInv_comp_mapA (d : ℕ) (K : Type*) [CommRing K] :
    (mapAInv d K).comp (mapA d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, mapA, MvPolynomial.aeval_X, AlgHom.id_apply]
  split_ifs with hi
  · rw [hi, map_sum, Fin.sum_univ_castSucc]
    have hne (r : Fin d) : r.castSucc.succ ≠ Fin.last (d + 1) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
    simp only [mapAInv, MvPolynomial.aeval_X, hlast, ite_true]
    simp_rw [ite_eq_right (hne _)]
    ring
  · simp [mapAInv, hi]

private theorem psiCyc_X_zero (d : ℕ) (K : Type*) [CommRing K] :
    psiCyc d K (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X (0 : Fin (d + 1)).succ := by
  unfold psiCyc
  have h0ne : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  simp only [AlgHom.comp_apply, mapA, MvPolynomial.aeval_X, ite_eq_right h0ne,
    phiPlain, Fin.cases_zero, map_add, map_sum]
  have hB0 : mapBInv d K (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [mapBInv]
  rw [hB0]
  congr 1
  have htail := mapBInv_sum_tail d K 0
  simpa only [Fin.val_zero, Nat.zero_le, ite_true] using htail

private theorem psiCyc_X_last (d : ℕ) (K : Type*) [CommRing K] :
    psiCyc d K (MvPolynomial.X (Fin.last (d + 1))) = MvPolynomial.X (0 : Fin (d + 1)).succ := by
  unfold psiCyc
  simp only [AlgHom.comp_apply, mapA, MvPolynomial.aeval_X, ite_true, map_sum]
  have hp (j : Fin (d + 1)) : phiPlain (d + 1) K (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
    simp [phiPlain]
  simp_rw [hp]
  have htail := mapBInv_sum_tail d K 0
  simpa only [Fin.val_zero, Nat.zero_le, ite_true] using htail

private theorem psiCyc_X_mid (d : ℕ) (K : Type*) [CommRing K] (r : Fin d) :
    psiCyc d K (MvPolynomial.X r.castSucc.succ) =
      MvPolynomial.X r.castSucc.succ - MvPolynomial.X r.succ.succ := by
  unfold psiCyc
  have hne : r.castSucc.succ ≠ Fin.last (d + 1) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp only [AlgHom.comp_apply, mapA, MvPolynomial.aeval_X, ite_eq_right hne,
    phiPlain, Fin.cases_succ, mapBInv, Fin.lastCases_castSucc]

/-- Target weight `W_targ(e') = ∑ i, (i.val - 1) * e' i = ∑ r : Fin d, (r + 1) * e'_{r+2}`. -/
def psiWtTarg {d : ℕ} (e' : Fin (d + 2) →₀ ℕ) : ℕ :=
  ∑ i : Fin (d + 2), (i.val - 1) * e' i

/-- Domain weight `W_dom(e) = ∑ r : Fin d, (r + 1) * e_{r+1}`. -/
def psiWtDom {d : ℕ} (e : Fin (d + 2) →₀ ℕ) : ℕ :=
  ∑ r : Fin d, (r.val + 1) * e r.castSucc.succ

private theorem psiWtTarg_eq_sum {d : ℕ} (e' : Fin (d + 2) →₀ ℕ) :
    psiWtTarg e' = ∑ r : Fin d, (r.val + 1) * e' r.succ.succ := by
  unfold psiWtTarg
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp

private theorem psiWtTarg_add {d : ℕ} (e₁ e₂ : Fin (d + 2) →₀ ℕ) :
    psiWtTarg (e₁ + e₂) = psiWtTarg e₁ + psiWtTarg e₂ := by
  simp only [psiWtTarg, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem psiWtTarg_single {d : ℕ} (i : Fin (d + 2)) (n : ℕ) :
    psiWtTarg (Finsupp.single i n) = (i.val - 1) * n := by
  simp [psiWtTarg, Finsupp.single_apply]

/-- Exact triangularity and diagonal binomial coefficient of `psiCyc`! -/
private theorem psiCyc_monomial_triangular {d : ℕ} (K : Type*) [CommRing K]
    (e e' : Fin (d + 2) →₀ ℕ) :
    ((psiCyc d K (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → psiWtTarg e' ≤ psiWtDom e) ∧
    (psiWtTarg e' = psiWtDom e →
      (psiCyc d K (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 →
        (∀ r : Fin d, e' r.succ.succ = e r.castSucc.succ)) ∧
    ((∀ r : Fin d, e' r.succ.succ = e r.castSucc.succ) → grade e' = grade e →
      (psiCyc d K (MvPolynomial.monomial e (1 : K))).coeff e' =
        (-1 : K) ^ (∑ r : Fin d, e r.castSucc.succ) * (((e 0).choose (e' 0) : ℕ) : K)) := by
  classical
  let e1 : Fin (d + 2) := (0 : Fin (d + 1)).succ
  have hm : psiCyc d K (MvPolynomial.monomial e (1 : K)) =
      (MvPolynomial.X 0 + MvPolynomial.X e1) ^ (e 0) *
      (MvPolynomial.X e1) ^ (e (Fin.last (d + 1))) *
      ∏ r : Fin d, (MvPolynomial.X r.castSucc.succ +
        MvPolynomial.C (-1 : K) * MvPolynomial.X r.succ.succ) ^ (e r.castSucc.succ) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
    simp_rw [map_pow, psiCyc_X_zero, hlast, psiCyc_X_last, psiCyc_X_mid, sub_eq_add_neg]
    have hneg (r : Fin d) :
        -MvPolynomial.X (R := K) r.succ.succ = MvPolynomial.C (-1 : K) * MvPolynomial.X r.succ.succ := by
      simp
    simp_rw [hneg]
    ring
  -- Expand `(X 0 + X e1)^(e 0)` and the product over `Fin d` into explicit monomial sums.
  let Qbox : Finset (ℕ × (Fin d → ℕ)) :=
    Finset.range (e 0 + 1) ×ˢ Fintype.piFinset (fun r : Fin d => Finset.range (e r.castSucc.succ + 1))
  let expOf (p : ℕ × (Fin d → ℕ)) : Fin (d + 2) →₀ ℕ :=
    Finsupp.single 0 p.1 +
    Finsupp.single e1 (e 0 - p.1 + e (Fin.last (d + 1))) +
    ∑ r : Fin d, (Finsupp.single r.castSucc.succ (e r.castSucc.succ - p.2 r) +
      Finsupp.single r.succ.succ (p.2 r))
  let coeffOf (p : ℕ × (Fin d → ℕ)) : K :=
    (((e 0).choose p.1 : ℕ) : K) *
      ∏ r : Fin d, (-1 : K) ^ (p.2 r) * (((e r.castSucc.succ).choose (p.2 r) : ℕ) : K)
  have hexpand : psiCyc d K (MvPolynomial.monomial e (1 : K)) =
      ∑ p ∈ Qbox, MvPolynomial.monomial (expOf p) (coeffOf p) := by
    rw [hm]
    have h0 : (MvPolynomial.X (R := K) (0 : Fin (d + 2)) + MvPolynomial.X e1) ^ (e 0) =
        ∑ q ∈ Finset.range (e 0 + 1),
          MvPolynomial.monomial (Finsupp.single 0 q + Finsupp.single e1 (e 0 - q))
            (((e 0).choose q : ℕ) : K) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, ← MvPolynomial.C_eq_natCast,
        mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    have hp (r : Fin d) :
        (MvPolynomial.X (R := K) r.castSucc.succ +
          MvPolynomial.C (-1 : K) * MvPolynomial.X r.succ.succ) ^ (e r.castSucc.succ) =
        ∑ t ∈ Finset.range (e r.castSucc.succ + 1),
          MvPolynomial.monomial
            (Finsupp.single r.castSucc.succ (e r.castSucc.succ - t) + Finsupp.single r.succ.succ t)
            ((-1 : K) ^ t * (((e r.castSucc.succ).choose t : ℕ) : K)) := by
      rw [add_comm (MvPolynomial.X (R := K) r.castSucc.succ), add_pow]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        ← MvPolynomial.C_eq_natCast]
      calc
        MvPolynomial.C ((-1 : K) ^ t) * MvPolynomial.monomial (Finsupp.single r.succ.succ t) 1 *
            MvPolynomial.monomial (Finsupp.single r.castSucc.succ (e r.castSucc.succ - t)) 1 *
            MvPolynomial.C (((e r.castSucc.succ).choose t : ℕ) : K)
          = MvPolynomial.C ((-1 : K) ^ t * (((e r.castSucc.succ).choose t : ℕ) : K)) *
              (MvPolynomial.monomial (Finsupp.single r.castSucc.succ (e r.castSucc.succ - t)) 1 *
                MvPolynomial.monomial (Finsupp.single r.succ.succ t) 1) := by
              rw [map_mul]; ring
        _ = _ := by
              rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
    have hprod_sum :
        (∏ r : Fin d, (MvPolynomial.X (R := K) r.castSucc.succ +
          MvPolynomial.C (-1 : K) * MvPolynomial.X r.succ.succ) ^ (e r.castSucc.succ)) =
        ∑ t ∈ Fintype.piFinset (fun r : Fin d => Finset.range (e r.castSucc.succ + 1)),
          MvPolynomial.monomial
            (∑ r : Fin d, (Finsupp.single r.castSucc.succ (e r.castSucc.succ - t r) +
              Finsupp.single r.succ.succ (t r)))
            (∏ r : Fin d, (-1 : K) ^ (t r) * (((e r.castSucc.succ).choose (t r) : ℕ) : K)) := by
      simp_rw [hp]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      -- Product of monomials = monomial of sum and product
      have hpm : ∀ (S : Finset (Fin d)) (f1 : Fin d → (Fin (d + 2) →₀ ℕ)) (f2 : Fin d → K),
          ∏ r ∈ S, MvPolynomial.monomial (f1 r) (f2 r) =
            MvPolynomial.monomial (∑ r ∈ S, f1 r) (∏ r ∈ S, f2 r) := by
        intro S f1 f2
        induction S using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
            MvPolynomial.monomial_mul_monomial]
      exact hpm Finset.univ _ _
    rw [h0, hprod_sum, MvPolynomial.X_pow_eq_monomial, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    congr 1
    dsimp only [expOf]
    rw [add_assoc (Finsupp.single 0 p.1), ← Finsupp.single_add]
  have hwt (p : ℕ × (Fin d → ℕ)) (hp : p ∈ Qbox) :
      psiWtTarg (expOf p) = ∑ r : Fin d, (r.val * e r.castSucc.succ + p.2 r) := by
    have ht : ∀ r : Fin d, p.2 r ≤ e r.castSucc.succ := fun r =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) r))
    dsimp only [expOf]
    rw [psiWtTarg_add, psiWtTarg_add, psiWtTarg_single, psiWtTarg_single]
    have h0 : (0 : Fin (d + 2)).val - 1 = 0 := rfl
    have h1 : e1.val - 1 = 0 := rfl
    rw [h0, h1, zero_mul, zero_mul, add_zero, zero_add]
    have hsum_wt : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)),
        psiWtTarg (∑ r ∈ S, g r) = ∑ r ∈ S, psiWtTarg (g r) := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp [psiWtTarg]
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, psiWtTarg_add, ih]
    rw [hsum_wt]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [psiWtTarg_add, psiWtTarg_single, psiWtTarg_single]
    have hca : r.castSucc.succ.val - 1 = r.val := by simp
    have hsu : r.succ.succ.val - 1 = r.val + 1 := by simp
    rw [hca, hsu]
    have htr := ht r
    have hmul : r.val * (e r.castSucc.succ - p.2 r) + r.val * p.2 r = r.val * e r.castSucc.succ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel htr]
    have hmul2 : (r.val + 1) * p.2 r = r.val * p.2 r + p.2 r := by ring
    omega
  have hwt_le (p : ℕ × (Fin d → ℕ)) (hp : p ∈ Qbox) : psiWtTarg (expOf p) ≤ psiWtDom e := by
    rw [hwt p hp, psiWtDom]
    refine Finset.sum_le_sum fun r _ => ?_
    have htr : p.2 r ≤ e r.castSucc.succ :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) r))
    rw [Nat.succ_mul]
    omega
  have hwt_eq_iff (p : ℕ × (Fin d → ℕ)) (hp : p ∈ Qbox) :
      psiWtTarg (expOf p) = psiWtDom e ↔ ∀ r : Fin d, p.2 r = e r.castSucc.succ := by
    have ht : ∀ r : Fin d, p.2 r ≤ e r.castSucc.succ := fun r =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) r))
    rw [hwt p hp, psiWtDom]
    constructor
    · intro heq r
      by_contra hne
      have hlt : r.val * e r.castSucc.succ + p.2 r < (r.val + 1) * e r.castSucc.succ := by
        have := ht r; rw [Nat.succ_mul]; omega
      have hle_all : ∀ r' ∈ (Finset.univ : Finset (Fin d)),
          r'.val * e r'.castSucc.succ + p.2 r' ≤ (r'.val + 1) * e r'.castSucc.succ := by
        intro r' _; have := ht r'; rw [Nat.succ_mul]; omega
      have hsum_lt := Finset.sum_lt_sum hle_all ⟨r, Finset.mem_univ r, hlt⟩
      omega
    · intro hall
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hall r]; ring
  have hexp_succ (p : ℕ × (Fin d → ℕ)) (ht_eq : ∀ r : Fin d, p.2 r = e r.castSucc.succ) :
      ∀ r : Fin d, expOf p r.succ.succ = e r.castSucc.succ := by
    intro r
    dsimp only [expOf]
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply]
    have h0 : Finsupp.single (0 : Fin (d + 2)) p.1 r.succ.succ = 0 :=
      Finsupp.single_eq_of_ne (Fin.succ_ne_zero _)
    have h1 : Finsupp.single e1 (e 0 - p.1 + e (Fin.last (d + 1))) r.succ.succ = 0 := by
      refine Finsupp.single_eq_of_ne ?_
      intro heq; have := congrArg Fin.val heq; simp [e1] at this
    rw [h0, h1, add_zero, zero_add]
    have hsum_apply : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)) (i : Fin (d + 2)),
        (∑ x ∈ S, g x) i = ∑ x ∈ S, g x i := by
      intro S g i
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
    rw [hsum_apply]
    have hterm (x : Fin d) :
        (Finsupp.single x.castSucc.succ (e x.castSucc.succ - p.2 x) +
          Finsupp.single x.succ.succ (p.2 x)) r.succ.succ =
        if x = r then e r.castSucc.succ else 0 := by
      rw [ht_eq x, Nat.sub_self, Finsupp.single_zero, zero_add, Finsupp.single_apply]
      by_cases hxr : x = r
      · subst hxr; simp
      · have hne : x.succ.succ ≠ r.succ.succ := fun h =>
          hxr (Fin.succ_injective _ (Fin.succ_injective _ h))
        rw [ite_eq_right hne, ite_eq_right hxr]
    simp_rw [hterm]
    simp
  have hcoeff_sum :
      (psiCyc d K (MvPolynomial.monomial e (1 : K))).coeff e' =
        ∑ p ∈ Qbox, if expOf p = e' then coeffOf p else 0 := by
    rw [hexpand, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun p _ => MvPolynomial.coeff_monomial _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    rw [hcoeff_sum] at hne
    have hex : ∃ p ∈ Qbox, (if expOf p = e' then coeffOf p else 0) ≠ 0 := by
      by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun p hp => h p hp)
    obtain ⟨p, hp, hpnz⟩ := hex
    have heq : expOf p = e' := by by_contra h; rw [ite_eq_right h] at hpnz; exact hpnz rfl
    rw [← heq]
    exact hwt_le p hp
  · intro hweq hne
    rw [hcoeff_sum] at hne
    have hex : ∃ p ∈ Qbox, (if expOf p = e' then coeffOf p else 0) ≠ 0 := by
      by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun p hp => h p hp)
    obtain ⟨p, hp, hpnz⟩ := hex
    have heq : expOf p = e' := by by_contra h; rw [ite_eq_right h] at hpnz; exact hpnz rfl
    have hteq : ∀ r : Fin d, p.2 r = e r.castSucc.succ :=
      (hwt_eq_iff p hp).mp (heq.symm ▸ hweq)
    intro r
    rw [← heq]
    exact hexp_succ p hteq r
  · intro htail hgrade
    rw [hcoeff_sum]
    have hweq : psiWtTarg e' = psiWtDom e := by
      rw [psiWtTarg_eq_sum, psiWtDom]
      refine Finset.sum_congr rfl fun r _ => by rw [htail r]
    by_cases hle0 : e' 0 ≤ e 0
    · let p0 : ℕ × (Fin d → ℕ) := (e' 0, fun r => e r.castSucc.succ)
      have hp0_mem : p0 ∈ Qbox := by
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle0), ?_⟩
        exact Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hp0_exp : expOf p0 = e' := by
        have hsucc : ∀ r : Fin d, expOf p0 r.succ.succ = e' r.succ.succ := fun r =>
          (hexp_succ p0 (fun _ => rfl) r).trans (htail r).symm
        have hzero : expOf p0 0 = e' 0 := by
          dsimp only [expOf, p0]
          have hsum0 : (∑ r : Fin d,
              (Finsupp.single r.castSucc.succ (e r.castSucc.succ - e r.castSucc.succ) +
                Finsupp.single r.succ.succ (e r.castSucc.succ))) 0 = 0 := by
            have hsa : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)),
                (∑ x ∈ S, g x) 0 = ∑ x ∈ S, g x 0 := by
              intro S g
              induction S using Finset.induction_on with
              | empty => simp
              | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
            rw [hsa]
            refine Finset.sum_eq_zero fun r _ => ?_
            simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm]
          rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply, hsum0, add_zero,
            Finsupp.single_eq_same]
          have h10 : Finsupp.single e1 (e 0 - e' 0 + e (Fin.last (d + 1))) 0 = 0 := by
            dsimp only [e1]; exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm
          rw [h10, add_zero]
        have hgr : grade (expOf p0) = grade e' := by
          rw [hgrade]
          have hgs : grade (expOf p0) = e 0 + e (Fin.last (d + 1)) + ∑ r : Fin d, e r.castSucc.succ := by
            dsimp only [expOf, p0]
            have hga : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)),
                grade (∑ x ∈ S, g x) = ∑ x ∈ S, grade (g x) := by
              intro S g
              induction S using Finset.induction_on with
              | empty => exact grade_zero
              | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, grade_add, ih]
            rw [grade_add, grade_add, grade_single, grade_single, hga]
            have ht (r : Fin d) :
                grade (Finsupp.single r.castSucc.succ (e r.castSucc.succ - e r.castSucc.succ) +
                  Finsupp.single r.succ.succ (e r.castSucc.succ)) = e r.castSucc.succ := by
              rw [Nat.sub_self, Finsupp.single_zero, zero_add, grade_single]
            simp_rw [ht]
            omega
          have hge : grade e = e 0 + e (Fin.last (d + 1)) + ∑ r : Fin d, e r.castSucc.succ := by
            unfold grade
            rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
            have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
            rw [hlast]; omega
          omega
        ext i
        refine Fin.cases hzero (fun i1 => ?_) i
        refine Fin.cases ?_ (fun r => hsucc r) i1
        have hge1 : grade (expOf p0) = expOf p0 0 + expOf p0 e1 + ∑ r : Fin d, expOf p0 r.succ.succ := by
          unfold grade; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; dsimp only [e1]; omega
        have hge2 : grade e' = e' 0 + e' e1 + ∑ r : Fin d, e' r.succ.succ := by
          unfold grade; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; dsimp only [e1]; omega
        have hsum_eq : ∑ r : Fin d, expOf p0 r.succ.succ = ∑ r : Fin d, e' r.succ.succ :=
          Finset.sum_congr rfl fun r _ => hsucc r
        change expOf p0 e1 = e' e1
        omega
      rw [Finset.sum_eq_single p0]
      · rw [ite_eq_left hp0_exp]
        dsimp only [coeffOf, p0]
        simp_rw [Nat.choose_self, Nat.cast_one, mul_one]
        rw [← Finset.prod_pow_eq_pow_sum, mul_comm]
      · intro p hp hpne
        rw [ite_eq_right]
        intro hexp
        have hteq : ∀ r : Fin d, p.2 r = e r.castSucc.succ :=
          (hwt_eq_iff p hp).mp (hexp.symm ▸ hweq)
        have hq0 : p.1 = e' 0 := by
          have h0 : expOf p 0 = e' 0 := congrArg (fun f : Fin (d + 2) →₀ ℕ => f 0) hexp
          have hsum0 : (∑ r : Fin d,
              (Finsupp.single r.castSucc.succ (e r.castSucc.succ - p.2 r) +
                Finsupp.single r.succ.succ (p.2 r))) 0 = 0 := by
            have hsa : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)),
                (∑ x ∈ S, g x) 0 = ∑ x ∈ S, g x 0 := by
              intro S g
              induction S using Finset.induction_on with
              | empty => simp
              | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
            rw [hsa]
            refine Finset.sum_eq_zero fun r _ => ?_
            simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm]
          dsimp only [expOf] at h0
          rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply, hsum0, add_zero,
            Finsupp.single_eq_same] at h0
          have h10 : Finsupp.single e1 (e 0 - p.1 + e (Fin.last (d + 1))) 0 = 0 := by
            dsimp only [e1]; exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm
          rw [h10, add_zero] at h0
          exact h0
        exact hpne (Prod.ext hq0 (funext hteq))
      · intro h; exact absurd hp0_mem h
    · have hgt : e 0 < e' 0 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [ite_eq_right]
      intro hexp
      have hqle : p.1 ≤ e 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
      have h0 : expOf p 0 = e' 0 := congrArg (fun f : Fin (d + 2) →₀ ℕ => f 0) hexp
      have hsum0 : (∑ r : Fin d,
          (Finsupp.single r.castSucc.succ (e r.castSucc.succ - p.2 r) +
            Finsupp.single r.succ.succ (p.2 r))) 0 = 0 := by
        have hsa : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)),
            (∑ x ∈ S, g x) 0 = ∑ x ∈ S, g x 0 := by
          intro S g
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
        rw [hsa]
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm]
      dsimp only [expOf] at h0
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply, hsum0, add_zero,
        Finsupp.single_eq_same] at h0
      have h10 : Finsupp.single e1 (e 0 - p.1 + e (Fin.last (d + 1))) 0 = 0 := by
        dsimp only [e1]; exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm
      rw [h10, add_zero] at h0
      omega

/-- Build domain exponent `(e0, tau_0, ..., tau_{d-1}, eD)` from `(e0, tau, eD)`. -/
def mkDomExp {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) : Fin (d + 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons e0 (Fin.snoc tau eD))

/-- Build target exponent `(e0, e1, tau_0, ..., tau_{d-1})` from `(e0, e1, tau)`. -/
def mkTargExp {d : ℕ} (e0 e1 : ℕ) (tau : Fin d → ℕ) : Fin (d + 2) →₀ ℕ :=
  mkExpTail e0 e1 tau

private theorem mkDomExp_zero {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) :
    mkDomExp e0 eD tau 0 = e0 := by simp [mkDomExp]

private theorem mkDomExp_mid {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) (r : Fin d) :
    mkDomExp e0 eD tau r.castSucc.succ = tau r := by
  simp [mkDomExp, Fin.cons_succ, Fin.snoc_castSucc]

private theorem mkDomExp_last {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) :
    mkDomExp e0 eD tau (Fin.last (d + 1)) = eD := by
  have hlast : Fin.last (d + 1) = (Fin.last d : Fin (d + 1)).succ := Fin.ext rfl
  rw [hlast]
  simp [mkDomExp]

private theorem grade_mkDomExp {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) :
    grade (mkDomExp e0 eD tau) = e0 + eD + vecW tau := by
  unfold grade vecW
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, mkDomExp_zero]
  have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
  rw [hlast, mkDomExp_last]
  have hmid : (∑ r : Fin d, mkDomExp e0 eD tau r.castSucc.succ) = ∑ r : Fin d, tau r :=
    Finset.sum_congr rfl fun r _ => mkDomExp_mid e0 eD tau r
  rw [hmid]; omega

private theorem jetIdx_mkDomExp {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) :
    jetIdx (mkDomExp e0 eD tau) = vecV tau + (d + 1) * eD := by
  rw [jetIdx_eq_sum_succ, Fin.sum_univ_castSucc]
  have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
  rw [hlast, mkDomExp_last]
  have hmid : (∑ r : Fin d, (r.castSucc.val + 1) * mkDomExp e0 eD tau r.castSucc.succ) =
      vecV tau := by
    unfold vecV
    refine Finset.sum_congr rfl fun r _ => by rw [mkDomExp_mid]; rfl
  rw [hmid]; simp

private theorem grade_mkTargExp {d : ℕ} (e0 e1 : ℕ) (tau : Fin d → ℕ) :
    grade (mkTargExp e0 e1 tau) = e0 + e1 + vecW tau := by
  unfold mkTargExp
  rw [grade_eq_add_tailWeight, expTail_mkExpTail, mkExpTail_zero, mkExpTail_one]
  rfl

private theorem jetIdx_mkTargExp {d : ℕ} (e0 e1 : ℕ) (tau : Fin d → ℕ) :
    jetIdx (mkTargExp e0 e1 tau) = e1 + vecV tau + vecW tau := by
  unfold mkTargExp
  rw [jetIdx_eq_add_tailIdx, expTail_mkExpTail, mkExpTail_one]
  unfold tailIdx vecV vecW
  have hsplit : (∑ r : Fin d, (r.val + 2) * tau r) =
      (∑ r : Fin d, (r.val + 1) * tau r) + ∑ r : Fin d, tau r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  omega

/-- Full `lo = 0` domain set `{e | grade e = s ∧ jetIdx e ≤ J}`. -/
def domZeroSet (d J s : ℕ) : Finset (Fin (d + 2) →₀ ℕ) :=
  blockDomExp (d + 1) J s J

/-- Full `lo = 0` target set `{e' | grade e' = s ∧ jetIdx e' + (d + 2) * e' 0 < Tlim}`. -/
def targZeroSet (d Tlim s : ℕ) : Finset (Fin (d + 2) →₀ ℕ) :=
  (homogExp (d + 1) s).filter fun e' => jetIdx e' + (d + 2) * e' 0 < Tlim

private theorem mem_domZeroSet {d J s : ℕ} {e : Fin (d + 2) →₀ ℕ} :
    e ∈ domZeroSet d J s ↔ grade e = s ∧ jetIdx e ≤ J := by
  unfold domZeroSet
  rw [mem_blockDomExp, Nat.sub_self]
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, Nat.zero_le _, h3⟩⟩

private theorem mem_targZeroSet {d Tlim s : ℕ} {e' : Fin (d + 2) →₀ ℕ} :
    e' ∈ targZeroSet d Tlim s ↔ grade e' = s ∧ jetIdx e' + (d + 2) * e' 0 < Tlim := by
  unfold targZeroSet
  rw [Finset.mem_filter, mem_homogExp]

/-- Core `Psi_cyc` rank lower bound on `(targZeroSet d Tlim s, domZeroSet d J s)`:
for every `tau`, we get `min(|dom(tau)|, |targ(tau)|)` linearly independent columns! -/
private theorem psiCyc_zero_rank_ge (d J Tlim s : ℕ) (K : Type*) [Field K] :
    (∑ tau ∈ boundedBox d s,
      min (if vecW tau ≤ s ∧ vecV tau ≤ J then
            min (s - vecW tau) ((J - vecV tau) / (d + 1)) + 1 else 0)
          (if vecW tau ≤ s ∧ s + vecV tau < Tlim then
            min (s - vecW tau) ((Tlim - s - 1 - vecV tau) / (d + 1)) + 1 else 0)) ≤
      (algMat (psiCyc d K) (targZeroSet d Tlim s) (domZeroSet d J s)).rank := by
  classical
  let domCnt (tau : Fin d → ℕ) : ℕ :=
    if vecW tau ≤ s ∧ vecV tau ≤ J then
      min (s - vecW tau) ((J - vecV tau) / (d + 1)) + 1 else 0
  let targCnt (tau : Fin d → ℕ) : ℕ :=
    if vecW tau ≤ s ∧ s + vecV tau < Tlim then
      min (s - vecW tau) ((Tlim - s - 1 - vecV tau) / (d + 1)) + 1 else 0
  let rOf (tau : Fin d → ℕ) : ℕ := min (domCnt tau) (targCnt tau)
  let Active : Finset (Fin d → ℕ) := (boundedBox d s).filter fun tau => 0 < rOf tau
  let Idx := Σ tau : Active, Fin (rOf tau.1)
  have hActive_prop (tau : Active) :
      vecW tau.1 ≤ s ∧ vecV tau.1 ≤ J ∧ s + vecV tau.1 < Tlim ∧
      rOf tau.1 ≤ s - vecW tau.1 + 1 ∧
      (d + 1) * (rOf tau.1 - 1) ≤ J - vecV tau.1 ∧
      (d + 1) * (rOf tau.1 - 1) ≤ Tlim - s - 1 - vecV tau.1 := by
    have hpos : 0 < rOf tau.1 := (Finset.mem_filter.mp tau.2).2
    have hdp : 0 < domCnt tau.1 := lt_of_lt_of_le hpos (min_le_left _ _)
    have htp : 0 < targCnt tau.1 := lt_of_lt_of_le hpos (min_le_right _ _)
    have hd_cond : vecW tau.1 ≤ s ∧ vecV tau.1 ≤ J := by
      by_contra h; dsimp only [domCnt] at hdp; rw [ite_eq_right h] at hdp; omega
    have ht_cond : vecW tau.1 ≤ s ∧ s + vecV tau.1 < Tlim := by
      by_contra h; dsimp only [targCnt] at htp; rw [ite_eq_right h] at htp; omega
    have hd_eq : domCnt tau.1 = min (s - vecW tau.1) ((J - vecV tau.1) / (d + 1)) + 1 := by
      dsimp only [domCnt]; rw [ite_eq_left hd_cond]
    have ht_eq : targCnt tau.1 = min (s - vecW tau.1) ((Tlim - s - 1 - vecV tau.1) / (d + 1)) + 1 := by
      dsimp only [targCnt]; rw [ite_eq_left ht_cond]
    have hr1 : rOf tau.1 - 1 ≤ s - vecW tau.1 := by
      have h1 : rOf tau.1 ≤ domCnt tau.1 := min_le_left _ _
      rw [hd_eq] at h1; omega
    have hr2 : rOf tau.1 - 1 ≤ (J - vecV tau.1) / (d + 1) := by
      have h1 : rOf tau.1 ≤ domCnt tau.1 := min_le_left _ _
      rw [hd_eq] at h1; omega
    have hr3 : rOf tau.1 - 1 ≤ (Tlim - s - 1 - vecV tau.1) / (d + 1) := by
      have h1 : rOf tau.1 ≤ targCnt tau.1 := min_le_right _ _
      rw [ht_eq] at h1; omega
    have hmul2 := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mp hr2
    have hmul3 := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mp hr3
    refine ⟨hd_cond.1, hd_cond.2, ht_cond.2, by omega, by rw [Nat.mul_comm]; exact hmul2,
      by rw [Nat.mul_comm]; exact hmul3⟩
  -- For slice `tau`, domain columns take `eD = r - 1 - j` (so `e0 = v0 + j`), target rows take `e'0 = i`.
  let domVec (x : Idx) : domZeroSet d J s :=
    let tau := x.1.1
    let r := rOf tau
    let t := s - vecW tau
    let eD := r - 1 - x.2.val
    let e0 := t - eD
    ⟨mkDomExp e0 eD tau, by
      obtain ⟨hw, hv, _, hr_t, hr_J, _⟩ := hActive_prop x.1
      have hj := x.2.isLt
      rw [mem_domZeroSet, grade_mkDomExp, jetIdx_mkDomExp]
      have hmul : (d + 1) * eD ≤ (d + 1) * (r - 1) := Nat.mul_le_mul_left _ (by omega)
      dsimp only [e0, t, eD, r, tau] at hr_t hr_J hmul ⊢
      exact ⟨by omega, by omega⟩⟩
  let targVec (tau : Active) (i : Fin (rOf tau.1)) : targZeroSet d Tlim s :=
    let t := s - vecW tau.1
    ⟨mkTargExp i.val (t - i.val) tau.1, by
      obtain ⟨hw, _, htlim, hr_t, _, hr_T⟩ := hActive_prop tau
      have hi := i.isLt
      rw [mem_targZeroSet, grade_mkTargExp, jetIdx_mkTargExp]
      have hmul : (d + 1) * i.val ≤ (d + 1) * (rOf tau.1 - 1) := Nat.mul_le_mul_left _ (by omega)
      have hmul2 : (d + 2) * i.val = (d + 1) * i.val + i.val := by ring
      refine ⟨by dsimp only [t]; omega, ?_⟩
      dsimp only [mkTargExp]; rw [mkExpTail_zero]
      dsimp only [t]; omega⟩
  let M := algMat (psiCyc d K) (targZeroSet d Tlim s) (domZeroSet d J s)
  let fam (x : Idx) : (domZeroSet d J s → K) := fun c => if c = domVec x then 1 else 0
  have hli : LinearIndependent K (fun x : Idx => M.mulVec (fam x)) := by
    apply (Fintype.linearIndependent_iff (R := K)).mpr
    intro c hc
    by_contra hne
    push Not at hne
    let Supp : Finset Active :=
      Finset.univ.filter fun tau : Active => ∃ j : Fin (rOf tau.1), c ⟨tau, j⟩ ≠ 0
    have hSupp_ne : Supp.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩⟩
    obtain ⟨tau0, htau0_mem, htau0_max⟩ :=
      Finset.exists_max_image Supp (fun tau : Active => vecV tau.1) hSupp_ne
    let r0 := rOf tau0.1
    let t0 := s - vecW tau0.1
    let v0 := t0 - (r0 - 1)
    let sgn0 : K := (-1 : K) ^ (vecW tau0.1)
    have hmul0 : (pascalMatrix K v0 r0).mulVec (fun j => c ⟨tau0, j⟩) = 0 := by
      funext i
      have hcoord : (∑ x : Idx, c x • M.mulVec (fam x)) (targVec tau0 i) = 0 := by
        rw [hc]; rfl
      rw [Finset.sum_apply] at hcoord
      have hterm (x : Idx) :
          (c x • M.mulVec (fam x)) (targVec tau0 i) =
            c x * M (targVec tau0 i) (domVec x) := by
        simp [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, fam]
      simp_rw [hterm] at hcoord
      have hother (x : Idx) (hxne : x.1 ≠ tau0) :
          c x * M (targVec tau0 i) (domVec x) = 0 := by
        by_cases hcx : c x = 0
        · rw [hcx, zero_mul]
        · suffices hz : M (targVec tau0 i) (domVec x) = 0 by rw [hz, mul_zero]
          by_contra hnz
          obtain ⟨hle, heq_tail, _⟩ := psiCyc_monomial_triangular K (domVec x).1 (targVec tau0 i).1
          have hwt_le := hle hnz
          have hwtT : psiWtTarg (targVec tau0 i).1 = vecV tau0.1 := by
            rw [psiWtTarg_eq_sum]; unfold vecV
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [targVec, mkTargExp]
            have h1 := congrFun (expTail_mkExpTail i.val (s - vecW tau0.1 - i.val) tau0.1) r
            change (r.val + 1) * mkExpTail i.val (s - vecW tau0.1 - i.val) tau0.1 r.succ.succ = _
            rw [show mkExpTail i.val (s - vecW tau0.1 - i.val) tau0.1 r.succ.succ = tau0.1 r from h1]
          have hwtD : psiWtDom (domVec x).1 = vecV x.1.1 := by
            unfold psiWtDom vecV
            refine Finset.sum_congr rfl fun r _ => by dsimp only [domVec]; rw [mkDomExp_mid]
          rw [hwtT, hwtD] at hwt_le
          have hmax := htau0_max x.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hcx⟩)
          have hweq : psiWtTarg (targVec tau0 i).1 = psiWtDom (domVec x).1 := by omega
          have htail_eq := heq_tail hweq hnz
          have htau_eq : tau0.1 = x.1.1 := by
            funext r
            have h1 := htail_eq r
            have hL : (targVec tau0 i).1 r.succ.succ = tau0.1 r :=
              congrFun (expTail_mkExpTail i.val (s - vecW tau0.1 - i.val) tau0.1) r
            have hR : (domVec x).1 r.castSucc.succ = x.1.1 r := mkDomExp_mid _ _ _ r
            rw [hL, hR] at h1; exact h1
          exact hxne (Subtype.ext htau_eq.symm)
      rw [Fintype.sum_sigma, Finset.sum_eq_single tau0] at hcoord
      · have hdiag (j : Fin r0) :
            M (targVec tau0 i) (domVec ⟨tau0, j⟩) = sgn0 * pascalMatrix K v0 r0 i j := by
          obtain ⟨_, _, hcoeff⟩ := psiCyc_monomial_triangular K (domVec ⟨tau0, j⟩).1 (targVec tau0 i).1
          have htail : ∀ r : Fin d, (targVec tau0 i).1 r.succ.succ = (domVec ⟨tau0, j⟩).1 r.castSucc.succ := by
            intro r
            have hL : (targVec tau0 i).1 r.succ.succ = tau0.1 r :=
              congrFun (expTail_mkExpTail i.val (s - vecW tau0.1 - i.val) tau0.1) r
            have hR : (domVec ⟨tau0, j⟩).1 r.castSucc.succ = tau0.1 r := mkDomExp_mid _ _ _ r
            rw [hL, hR]
          have hgr : grade (targVec tau0 i).1 = grade (domVec ⟨tau0, j⟩).1 := by
            rw [(mem_targZeroSet.mp (targVec tau0 i).2).1, (mem_domZeroSet.mp (domVec ⟨tau0, j⟩).2).1]
          change (psiCyc d K (MvPolynomial.monomial (domVec ⟨tau0, j⟩).1 1)).coeff (targVec tau0 i).1 = _
          rw [hcoeff htail hgr]
          have hsumW : (∑ r : Fin d, (domVec ⟨tau0, j⟩).1 r.castSucc.succ) = vecW tau0.1 := by
            unfold vecW; refine Finset.sum_congr rfl fun r _ => mkDomExp_mid _ _ _ r
          have h0D : (domVec ⟨tau0, j⟩).1 0 = v0 + j.val := by
            dsimp only [domVec]; rw [mkDomExp_zero]
            obtain ⟨_, _, _, hr_t, _, _⟩ := hActive_prop tau0
            have hj := j.isLt
            dsimp only [v0, t0, r0] at hr_t ⊢; omega
          have h0T : (targVec tau0 i).1 0 = i.val := mkExpTail_zero _ _ _
          rw [hsumW, h0D, h0T]
          rfl
        simp_rw [hdiag] at hcoord
        have hfact : sgn0 * (pascalMatrix K v0 r0).mulVec (fun j => c ⟨tau0, j⟩) i = 0 := by
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [← hcoord]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hsgn_ne : sgn0 ≠ 0 := by
          dsimp only [sgn0]; exact pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp hfact).resolve_left hsgn_ne
      · intro tau _ hne
        exact Finset.sum_eq_zero fun j _ => hother ⟨tau, j⟩ hne
      · intro h; exact absurd (Finset.mem_univ tau0) h
    have hzero := pascalMatrix_mulVec_injective K v0 r0 (hmul0.trans (Matrix.mulVec_zero _).symm)
    obtain ⟨j0, hj0⟩ := (Finset.mem_filter.mp htau0_mem).2
    exact hj0 (congrFun hzero j0)
  have hcard : Fintype.card Idx ≤ M.rank := by
    let vecR (x : Idx) : LinearMap.range M.mulVecLin := ⟨M.mulVec (fam x), ⟨fam x, rfl⟩⟩
    have hliR : LinearIndependent K vecR := by
      apply (Fintype.linearIndependent_iff (R := K)).mpr
      intro c hc
      apply Fintype.linearIndependent_iff.mp hli c
      have := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, vecR] using this
    exact hliR.fintype_card_le_finrank
  have hsum : Fintype.card Idx = ∑ tau ∈ boundedBox d s, rOf tau := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort Active rOf]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun tau htau hnot => ?_
    have : ¬ 0 < rOf tau := fun h => hnot (Finset.mem_filter.mpr ⟨htau, h⟩)
    omega
  rwa [hsum] at hcard

/-- Exact cardinality of `domZeroSet d J s` as sum of slice counts. -/
private theorem domZeroSet_card_eq (d J s : ℕ) :
    (domZeroSet d J s).card =
      ∑ tau ∈ boundedBox d s,
        if vecW tau ≤ s ∧ vecV tau ≤ J then
          min (s - vecW tau) ((J - vecV tau) / (d + 1)) + 1 else 0 := by
  classical
  have hbi : (domZeroSet d J s).card =
      ((boundedBox d s).sigma fun tau =>
        Finset.range (if vecW tau ≤ s ∧ vecV tau ≤ J then
          min (s - vecW tau) ((J - vecV tau) / (d + 1)) + 1 else 0)).card := by
    symm
    refine Finset.card_bij
      (fun x _ => mkDomExp (s - vecW x.1 - x.2) x.2 x.1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma] at hx
      have hx2 := Finset.mem_range.mp hx.2
      have hcond : vecW x.1 ≤ s ∧ vecV x.1 ≤ J := by
        by_contra h; rw [ite_eq_right h] at hx2; omega
      obtain ⟨hw1, hv1⟩ := hcond
      rw [ite_eq_left ⟨hw1, hv1⟩] at hx2
      have hle1 : x.2 ≤ s - vecW x.1 := by omega
      have hle2 : x.2 ≤ (J - vecV x.1) / (d + 1) := by omega
      have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mp hle2
      rw [mem_domZeroSet, grade_mkDomExp, jetIdx_mkDomExp]
      rw [Nat.mul_comm] at hmul
      exact ⟨by omega, by omega⟩
    · intro x1 hx1 x2 hx2 heq
      have htau : x1.1 = x2.1 := by
        funext r
        have := congrArg (fun f : Fin (d + 2) →₀ ℕ => f r.castSucc.succ) heq
        rwa [mkDomExp_mid, mkDomExp_mid] at this
      have heD : x1.2 = x2.2 := by
        have := congrArg (fun f : Fin (d + 2) →₀ ℕ => f (Fin.last (d + 1))) heq
        rwa [mkDomExp_last, mkDomExp_last] at this
      exact Sigma.ext htau (heq_of_eq heD)
    · intro e he
      obtain ⟨hs, hJ⟩ := mem_domZeroSet.mp he
      let tau : Fin d → ℕ := fun r => e r.castSucc.succ
      let eD : ℕ := e (Fin.last (d + 1))
      have he_eq : mkDomExp (s - vecW tau - eD) eD tau = e := by
        have hgr : grade e = e 0 + eD + vecW tau := by
          unfold grade vecW
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
          rw [hlast]; dsimp only [eD, tau]; omega
        ext i
        refine Fin.cases ?_ (fun i1 => ?_) i
        · rw [mkDomExp_zero]; omega
        · refine Fin.lastCases ?_ (fun r => mkDomExp_mid _ _ _ r) i1
          have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
          rw [hlast, mkDomExp_last]
      have hgr : e 0 + eD + vecW tau = s := by
        have h1 := grade_mkDomExp (s - vecW tau - eD) eD tau
        have h2 : grade e = e 0 + eD + vecW tau := by
          unfold grade vecW; rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
          rw [hlast]; dsimp only [eD, tau]; omega
        omega
      have hji : vecV tau + (d + 1) * eD ≤ J := by
        rw [← jetIdx_mkDomExp (s - vecW tau - eD) eD tau, he_eq]; exact hJ
      have hw_tau : vecW tau ≤ s := by omega
      have hv_tau : vecV tau ≤ J := by omega
      refine ⟨⟨tau, eD⟩, Finset.mem_sigma.mpr ⟨mem_boundedBox_of_vecW_le hw_tau, ?_⟩, he_eq⟩
      dsimp only
      rw [Finset.mem_range, ite_eq_left ⟨hw_tau, hv_tau⟩, Nat.lt_succ_iff, le_min_iff,
        Nat.le_div_iff_mul_le (by omega : 0 < d + 1), Nat.mul_comm eD (d + 1)]
      exact ⟨by omega, by omega⟩
  rw [hbi, Finset.card_sigma]
  simp only [Finset.card_range]

/-- Exact cardinality of `targZeroSet d Tlim s` as sum of slice counts. -/
private theorem targZeroSet_card_eq (d Tlim s : ℕ) :
    (targZeroSet d Tlim s).card =
      ∑ tau ∈ boundedBox d s,
        if vecW tau ≤ s ∧ s + vecV tau < Tlim then
          min (s - vecW tau) ((Tlim - s - 1 - vecV tau) / (d + 1)) + 1 else 0 := by
  classical
  have hbi : (targZeroSet d Tlim s).card =
      ((boundedBox d s).sigma fun tau =>
        Finset.range (if vecW tau ≤ s ∧ s + vecV tau < Tlim then
          min (s - vecW tau) ((Tlim - s - 1 - vecV tau) / (d + 1)) + 1 else 0)).card := by
    symm
    refine Finset.card_bij
      (fun x _ => mkTargExp x.2 (s - vecW x.1 - x.2) x.1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma] at hx
      have hx2 := Finset.mem_range.mp hx.2
      have hcond : vecW x.1 ≤ s ∧ s + vecV x.1 < Tlim := by
        by_contra h; rw [ite_eq_right h] at hx2; omega
      obtain ⟨hw1, hv1⟩ := hcond
      rw [ite_eq_left ⟨hw1, hv1⟩] at hx2
      have hle1 : x.2 ≤ s - vecW x.1 := by omega
      have hle2 : x.2 ≤ (Tlim - s - 1 - vecV x.1) / (d + 1) := by omega
      have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mp hle2
      have hmul2 : (d + 2) * x.2 = (d + 1) * x.2 + x.2 := by ring
      rw [mem_targZeroSet, grade_mkTargExp, jetIdx_mkTargExp]
      dsimp only [mkTargExp]; rw [mkExpTail_zero]
      rw [Nat.mul_comm] at hmul
      exact ⟨by omega, by omega⟩
    · intro x1 _ x2 _ heq
      have htau : x1.1 = x2.1 := by
        funext r
        have := congrArg (fun f : Fin (d + 2) →₀ ℕ => f r.succ.succ) heq
        have h1 : mkTargExp x1.2 (s - vecW x1.1 - x1.2) x1.1 r.succ.succ = x1.1 r :=
          congrFun (expTail_mkExpTail _ _ _) r
        have h2 : mkTargExp x2.2 (s - vecW x2.1 - x2.2) x2.1 r.succ.succ = x2.1 r :=
          congrFun (expTail_mkExpTail _ _ _) r
        rwa [h1, h2] at this
      have he0 : x1.2 = x2.2 := by
        have := congrArg (fun f : Fin (d + 2) →₀ ℕ => f 0) heq
        dsimp only [mkTargExp] at this
        rwa [mkExpTail_zero, mkExpTail_zero] at this
      exact Sigma.ext htau (heq_of_eq he0)
    · intro e' he'
      obtain ⟨hs, hT⟩ := mem_targZeroSet.mp he'
      let tau : Fin d → ℕ := expTail e'
      let e0 : ℕ := e' 0
      have hgr : e0 + e' 1 + vecW tau = s := by
        have := grade_eq_add_tailWeight e'
        have hwt : vecW tau = tailWeight (expTail e') := rfl
        dsimp only [e0]; omega
      have he'_eq : mkTargExp e0 (s - vecW tau - e0) tau = e' := by
        have hsub : s - vecW tau - e0 = e' 1 := by omega
        rw [hsub]; exact mkExpTail_eta e'
      have hji : jetIdx e' = e' 1 + vecV tau + vecW tau := by
        conv_lhs => rw [← he'_eq, jetIdx_mkTargExp]
        omega
      have hmul2 : (d + 2) * e0 = (d + 1) * e0 + e0 := by ring
      have hw_tau : vecW tau ≤ s := by omega
      have hT' : jetIdx e' + (d + 2) * e0 < Tlim := hT
      have hv_tau : s + vecV tau < Tlim := by omega
      refine ⟨⟨tau, e0⟩, Finset.mem_sigma.mpr ⟨mem_boundedBox_of_vecW_le hw_tau, ?_⟩, he'_eq⟩
      dsimp only
      rw [Finset.mem_range, ite_eq_left ⟨hw_tau, hv_tau⟩, Nat.lt_succ_iff, le_min_iff,
        Nat.le_div_iff_mul_le (by omega : 0 < d + 1), Nat.mul_comm e0 (d + 1)]
      exact ⟨by omega, by omega⟩
  rw [hbi, Finset.card_sigma]
  simp only [Finset.card_range]

/-- Helper: if `(MvPolynomial.X i).coeff d' ≠ 0`, then `d' = Finsupp.single i 1`. -/
private theorem coeff_X_ne_zero {D : ℕ} {K : Type*} [CommRing K]
    (i : Fin (D + 1)) (d' : Fin (D + 1) →₀ ℕ)
    (h : (MvPolynomial.X (R := K) i).coeff d' ≠ 0) : d' = Finsupp.single i 1 := by
  rw [MvPolynomial.coeff_X] at h
  by_contra hne
  exact h (ite_eq_right (Ne.symm hne))

/-- Support properties of `mapA`, `mapAInv`, `mapB`, `mapBInv`, `phiPlain`, `phiPlainInv`. -/
private theorem mapA_grade_jetIdx (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapA d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e' ≤ jetIdx e := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapA d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ jetIdx d' ≤ i.val := by
    intro i d' hd'
    simp only [mapA, MvPolynomial.aeval_X] at hd'
    split_ifs at hd' with hi
    · rw [MvPolynomial.coeff_sum] at hd'
      have hex : ∃ j : Fin (d + 1), (MvPolynomial.X (R := K) j.succ).coeff d' ≠ 0 := by
        by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun j _ => h j)
      obtain ⟨j, hj⟩ := hex
      rw [coeff_X_ne_zero j.succ d' hj, grade_single, jetIdx_single, mul_one, hi]
      exact ⟨rfl, by simp; omega⟩
    · rw [coeff_X_ne_zero i d' hd', grade_single, jetIdx_single, mul_one]
      exact ⟨rfl, le_rfl⟩
  exact ⟨homog_support_of_vars (mapA d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_anti_of_vars (mapA d K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

private theorem mapAInv_grade_jetIdx (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapAInv d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e' ≤ jetIdx e := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapAInv d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ jetIdx d' ≤ i.val := by
    intro i d' hd'
    simp only [mapAInv, MvPolynomial.aeval_X] at hd'
    split_ifs at hd' with hi
    · rw [MvPolynomial.coeff_sub] at hd'
      by_cases h1 : (MvPolynomial.X (R := K) (Fin.last (d + 1))).coeff d' ≠ 0
      · rw [coeff_X_ne_zero _ d' h1, grade_single, jetIdx_single, mul_one, hi]
        exact ⟨rfl, le_rfl⟩
      · push Not at h1; rw [h1, zero_sub, neg_ne_zero, MvPolynomial.coeff_sum] at hd'
        have hex : ∃ r : Fin d, (MvPolynomial.X (R := K) r.castSucc.succ).coeff d' ≠ 0 := by
          by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun r _ => h r)
        obtain ⟨r, hr⟩ := hex
        rw [coeff_X_ne_zero _ d' hr, grade_single, jetIdx_single, mul_one, hi]
        exact ⟨rfl, by simp⟩
    · rw [coeff_X_ne_zero i d' hd', grade_single, jetIdx_single, mul_one]
      exact ⟨rfl, le_rfl⟩
  exact ⟨homog_support_of_vars (mapAInv d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_anti_of_vars (mapAInv d K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

private theorem mapB_grade_jetIdx_e0 (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapB d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e ≤ jetIdx e' ∧ e' 0 = e 0 := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapB d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ i.val ≤ jetIdx d' := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [mapB, MvPolynomial.aeval_X, Fin.cases_zero] at hd'
      rw [coeff_X_ne_zero 0 d' hd', grade_single, jetIdx_single]; simp
    · intro d' hd'
      simp only [mapB, MvPolynomial.aeval_X, Fin.cases_succ, MvPolynomial.coeff_sum] at hd'
      have hex : ∃ r : Fin (d + 1),
          (if j.val ≤ r.val then MvPolynomial.X (R := K) r.succ else 0).coeff d' ≠ 0 := by
        by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun r _ => h r)
      obtain ⟨r, hr⟩ := hex
      split_ifs at hr with hle
      · rw [coeff_X_ne_zero r.succ d' hr, grade_single, jetIdx_single, mul_one]
        exact ⟨rfl, by simp; omega⟩
      · simp at hr
  refine ⟨homog_support_of_vars (mapB d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_mono_of_vars (mapB d K) (fun i d' h => (hvar i d' h).2) e e' hne,
    e0_eq_of_vars (mapB d K) (by simp [mapB]) ?_ e e' hne⟩
  intro j d' hd'
  simp only [mapB, MvPolynomial.aeval_X, Fin.cases_succ, MvPolynomial.coeff_sum] at hd'
  have hex : ∃ r : Fin (d + 1),
      (if j.val ≤ r.val then MvPolynomial.X (R := K) r.succ else 0).coeff d' ≠ 0 := by
    by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun r _ => h r)
  obtain ⟨r, hr⟩ := hex
  split_ifs at hr with hle
  · rw [coeff_X_ne_zero r.succ d' hr, Finsupp.single_eq_of_ne (Fin.succ_ne_zero r).symm]
  · simp at hr

private theorem mapBInv_grade_jetIdx_e0 (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapBInv d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e ≤ jetIdx e' ∧ e' 0 = e 0 := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapBInv d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ i.val ≤ jetIdx d' := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_zero] at hd'
      rw [coeff_X_ne_zero 0 d' hd', grade_single, jetIdx_single]; simp
    · refine Fin.lastCases ?_ (fun r => ?_) j
      · intro d' hd'
        simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_last] at hd'
        rw [coeff_X_ne_zero _ d' hd', grade_single, jetIdx_single, mul_one]
        exact ⟨rfl, by simp⟩
      · intro d' hd'
        simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_castSucc,
          MvPolynomial.coeff_sub] at hd'
        by_cases h1 : (MvPolynomial.X (R := K) r.castSucc.succ).coeff d' ≠ 0
        · rw [coeff_X_ne_zero _ d' h1, grade_single, jetIdx_single, mul_one]
          exact ⟨rfl, le_rfl⟩
        · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hd'
          rw [coeff_X_ne_zero _ d' hd', grade_single, jetIdx_single, mul_one]
          exact ⟨rfl, by simp⟩
  refine ⟨homog_support_of_vars (mapBInv d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_mono_of_vars (mapBInv d K) (fun i d' h => (hvar i d' h).2) e e' hne,
    e0_eq_of_vars (mapBInv d K) (by simp [mapBInv]) ?_ e e' hne⟩
  intro j
  refine Fin.lastCases ?_ (fun r => ?_) j
  · intro d' hd'
    simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_last] at hd'
    rw [coeff_X_ne_zero _ d' hd']
    exact Finsupp.single_eq_of_ne (by intro hc; have := congrArg Fin.val hc; simp at this)
  · intro d' hd'
    simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_castSucc,
      MvPolynomial.coeff_sub] at hd'
    by_cases h1 : (MvPolynomial.X (R := K) r.castSucc.succ).coeff d' ≠ 0
    · rw [coeff_X_ne_zero _ d' h1, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm]
    · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hd'
      rw [coeff_X_ne_zero _ d' hd', Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm]

private theorem phiPlain_grade_jetIdx (D : ℕ) (K : Type*) [CommRing K] (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (phiPlain D K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e ≤ jetIdx e' := by
  have hvar : ∀ (i : Fin (D + 1)) (d' : Fin (D + 1) →₀ ℕ),
      (phiPlain D K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ i.val ≤ jetIdx d' := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_zero] at hd'
      change (MvPolynomial.X (R := K) (0 : Fin (D + 1))).coeff d' +
        (∑ j : Fin D, MvPolynomial.X (R := K) j.succ).coeff d' ≠ 0 at hd'
      refine ⟨?_, by simp⟩
      by_cases h1 : (MvPolynomial.X (R := K) (0 : Fin (D + 1))).coeff d' ≠ 0
      · rw [coeff_X_ne_zero 0 d' h1, grade_single]
      · push Not at h1; rw [h1, zero_add, MvPolynomial.coeff_sum] at hd'
        have hex : ∃ j : Fin D, (MvPolynomial.X (R := K) j.succ).coeff d' ≠ 0 := by
          by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun j _ => h j)
        obtain ⟨j, hj⟩ := hex
        rw [coeff_X_ne_zero j.succ d' hj, grade_single]
    · intro d' hd'
      simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_succ] at hd'
      rw [coeff_X_ne_zero j.succ d' hd', grade_single, jetIdx_single, mul_one]
      exact ⟨rfl, le_rfl⟩
  exact ⟨homog_support_of_vars (phiPlain D K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_mono_of_vars (phiPlain D K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

private theorem phiPlainInv_grade_jetIdx (D : ℕ) (K : Type*) [CommRing K] (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (phiPlainInv D K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e ≤ jetIdx e' := by
  have hvar : ∀ (i : Fin (D + 1)) (d' : Fin (D + 1) →₀ ℕ),
      (phiPlainInv D K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ i.val ≤ jetIdx d' := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [phiPlainInv, MvPolynomial.aeval_X, Fin.cases_zero, MvPolynomial.coeff_sub] at hd'
      refine ⟨?_, by simp⟩
      by_cases h1 : (MvPolynomial.X (R := K) (0 : Fin (D + 1))).coeff d' ≠ 0
      · rw [coeff_X_ne_zero 0 d' h1, grade_single]
      · push Not at h1; rw [h1, zero_sub, neg_ne_zero, MvPolynomial.coeff_sum] at hd'
        have hex : ∃ j : Fin D, (MvPolynomial.X (R := K) j.succ).coeff d' ≠ 0 := by
          by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun j _ => h j)
        obtain ⟨j, hj⟩ := hex
        rw [coeff_X_ne_zero j.succ d' hj, grade_single]
    · intro d' hd'
      simp only [phiPlainInv, MvPolynomial.aeval_X, Fin.cases_succ] at hd'
      rw [coeff_X_ne_zero j.succ d' hd', grade_single, jetIdx_single, mul_one]
      exact ⟨rfl, le_rfl⟩
  exact ⟨homog_support_of_vars (phiPlainInv D K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_mono_of_vars (phiPlainInv D K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

/-- **Theorem 2.1 (`regionI_II_rank_ge`):**
Over EVERY field `K`, for ALL `d, m, J, s, k` in Region I (`J ≤ k`) OR Region II (`s + k < m`),
`blockB0 (d + 1) m J s k ≤ (phiBlockMat d m J s k K).rank`. -/
theorem regionI_II_rank_ge (d m J s k : ℕ) (K : Type*) [Field K]
    (hreg : J ≤ k ∨ s + k < m) :
    blockB0 (d + 1) m J s k ≤ (phiBlockMat d m J s k K).rank := by
  let Tlim := m + J - k
  have hconj :
      (algMat (psiCyc d K) (targZeroSet d Tlim s) (domZeroSet d J s)).rank =
        (algMat (phiPlain (d + 1) K) (targZeroSet d Tlim s) (domZeroSet d J s)).rank := by
    exact algMat_rank_eq_of_conj (mapBInv d K) (mapB d K) (phiPlain (d + 1) K)
      (mapA d K) (mapAInv d K) (targZeroSet d Tlim s) (domZeroSet d J s)
      (fun r hr => mem_homogExp.mpr (mem_targZeroSet.mp hr).1)
      (fun c hc => mem_homogExp.mpr (mem_domZeroSet.mp hc).1)
      (mapB_comp_mapBInv d K)
      (mapA_comp_mapAInv d K)
      (fun e e' h => (mapBInv_grade_jetIdx_e0 d K e e' h).1)
      (fun e e' h => (phiPlain_grade_jetIdx (d + 1) K e e' h).1)
      (fun e e' h => (mapA_grade_jetIdx d K e e' h).1)
      (fun e e' h => (mapAInv_grade_jetIdx d K e e' h).1)
      (fun e he hnot r hr => by
        by_contra hnz
        obtain ⟨_, hjle, he0⟩ := mapBInv_grade_jetIdx_e0 d K e r hnz
        have hlt := (mem_targZeroSet.mp hr).2
        rw [he0] at hlt
        have hge : Tlim ≤ jetIdx e + (d + 2) * e 0 := by
          by_contra h; exact hnot (mem_targZeroSet.mpr ⟨mem_homogExp.mp he, by omega⟩)
        omega)
      (fun e he hnot r hr => by
        by_contra hnz
        obtain ⟨_, hjle, he0⟩ := mapB_grade_jetIdx_e0 d K e r hnz
        have hlt := (mem_targZeroSet.mp hr).2
        rw [he0] at hlt
        have hge : Tlim ≤ jetIdx e + (d + 2) * e 0 := by
          by_contra h; exact hnot (mem_targZeroSet.mpr ⟨mem_homogExp.mp he, by omega⟩)
        omega)
      (fun c hc e' hnz => by
        obtain ⟨hg, hj⟩ := mapA_grade_jetIdx d K c e' hnz
        obtain ⟨hcs, hcJ⟩ := mem_domZeroSet.mp hc
        exact mem_domZeroSet.mpr ⟨hg.trans hcs, hj.trans hcJ⟩)
      (fun c hc e' hnz => by
        obtain ⟨hg, hj⟩ := mapAInv_grade_jetIdx d K c e' hnz
        obtain ⟨hcs, hcJ⟩ := mem_domZeroSet.mp hc
        exact mem_domZeroSet.mpr ⟨hg.trans hcs, hj.trans hcJ⟩)
  by_cases hII : s + k < m
  · -- Region II (and Region I with `s + k < m`): `algMat phiPlain` on `(targZero, domZero)` is injective!
    have hfull : (domZeroSet d J s).card ≤
        (algMat (phiPlain (d + 1) K) (targZeroSet d Tlim s) (domZeroSet d J s)).rank := by
      rw [← hconj]
      refine le_trans ?_ (psiCyc_zero_rank_ge d J Tlim s K)
      rw [domZeroSet_card_eq]
      refine Finset.sum_le_sum fun tau _ => ?_
      by_cases hc : vecW tau ≤ s ∧ vecV tau ≤ J
      · have hT : vecW tau ≤ s ∧ s + vecV tau < Tlim := ⟨hc.1, by dsimp only [Tlim]; omega⟩
        rw [ite_eq_left hc, ite_eq_left hT]
        have hdiv : (J - vecV tau) / (d + 1) ≤ (Tlim - s - 1 - vecV tau) / (d + 1) :=
          Nat.div_le_div_right (by dsimp only [Tlim]; omega)
        omega
      · rw [ite_eq_right hc]; exact Nat.zero_le _
    -- Full column rank on `domZeroSet` implies `mulVec` is injective!
    set M0 := algMat (phiPlain (d + 1) K) (targZeroSet d Tlim s) (domZeroSet d J s)
    have hker0 : Module.finrank K (LinearMap.ker M0.mulVecLin) = 0 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker M0.mulVecLin
      have hdom : Module.finrank K (domZeroSet d J s → K) = (domZeroSet d J s).card := by
        rw [Module.finrank_pi, Fintype.card_coe]
      change M0.rank + Module.finrank K (LinearMap.ker M0.mulVecLin) = _ at hrn
      rw [hdom] at hrn
      omega
    have hinj0 : Function.Injective M0.mulVec := by
      intro x y hxy
      have hmem : x - y ∈ LinearMap.ker M0.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hxy, sub_self]
      have hbot : LinearMap.ker M0.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hker0
      rw [hbot, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    -- Restricting injectivity to `blockDomExp ⊆ domZeroSet` (whose image stays in `blockTargExp`)!
    have hDsub : blockDomExp (d + 1) J s k ⊆ domZeroSet d J s := by
      intro e he; obtain ⟨h1, _, h3⟩ := mem_blockDomExp.mp he; exact mem_domZeroSet.mpr ⟨h1, h3⟩
    have hTsub : blockTargExp (d + 1) m J s k ⊆ targZeroSet d Tlim s := by
      intro e' he'; obtain ⟨h1, _, h3⟩ := mem_blockTargExp.mp he'
      change jetIdx e' + (d + 2) * e' 0 + k < m + J at h3
      exact mem_targZeroSet.mpr ⟨h1, by dsimp only [Tlim]; omega⟩
    have hinj_blk : Function.Injective (phiBlockMat d m J s k K).mulVec := by
      intro x y hxy
      let x0 : domZeroSet d J s → K := fun c =>
        if hc : c.1 ∈ blockDomExp (d + 1) J s k then x ⟨c.1, hc⟩ else 0
      let y0 : domZeroSet d J s → K := fun c =>
        if hc : c.1 ∈ blockDomExp (d + 1) J s k then y ⟨c.1, hc⟩ else 0
      have hM0_eq : M0.mulVec x0 = M0.mulVec y0 := by
        funext r
        by_cases hr : r.1 ∈ blockTargExp (d + 1) m J s k
        · have hrow' (z : blockDomExp (d + 1) J s k → K) :
              M0.mulVec (fun c : domZeroSet d J s =>
                if hc : c.1 ∈ blockDomExp (d + 1) J s k then z ⟨c.1, hc⟩ else 0) r =
              (phiBlockMat d m J s k K).mulVec z ⟨r.1, hr⟩ := by
            rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
            have hL :
                (∑ c : domZeroSet d J s,
                  M0 r c * (if hc : c.1 ∈ blockDomExp (d + 1) J s k then z ⟨c.1, hc⟩ else 0)) =
                ∑ c ∈ domZeroSet d J s,
                  (phiPlain (d + 1) K (MvPolynomial.monomial c 1)).coeff r.1 *
                    (if hc : c ∈ blockDomExp (d + 1) J s k then z ⟨c, hc⟩ else 0) := by
              dsimp only [M0, algMat]
              exact Finset.sum_coe_sort (domZeroSet d J s)
                (fun c => (phiPlain (d + 1) K (MvPolynomial.monomial c 1)).coeff r.1 *
                  (if hc : c ∈ blockDomExp (d + 1) J s k then z ⟨c, hc⟩ else 0))
            rw [hL]
            have hR :
                (∑ c : blockDomExp (d + 1) J s k, phiBlockMat d m J s k K ⟨r.1, hr⟩ c * z c) =
                ∑ c ∈ blockDomExp (d + 1) J s k,
                  (phiPlain (d + 1) K (MvPolynomial.monomial c 1)).coeff r.1 *
                    (if hc : c ∈ blockDomExp (d + 1) J s k then z ⟨c, hc⟩ else 0) := by
              rw [← Finset.sum_coe_sort (blockDomExp (d + 1) J s k)
                (fun c => (phiPlain (d + 1) K (MvPolynomial.monomial c 1)).coeff r.1 *
                  (if hc : c ∈ blockDomExp (d + 1) J s k then z ⟨c, hc⟩ else 0))]
              refine Finset.sum_congr rfl fun c _ => by simp [phiBlockMat, c.2]
            rw [hR]
            symm
            refine Finset.sum_subset hDsub fun c _ hcnot => ?_
            rw [dite_eq_right hcnot, mul_zero]
          rw [hrow' x, hrow' y, hxy]
        · -- `r.1 ∉ blockTargExp`, so `jetIdx r.1 < J - k`, hence every `c ∈ blockDomExp` has coeff `0`!
          have hlo_lt : jetIdx r.1 < J - k := by
            obtain ⟨hrs, hrT⟩ := mem_targZeroSet.mp r.2
            by_contra hge
            have hlt' : jetIdx r.1 + (d + 1 + 1) * r.1 0 + k < m + J := by
              change jetIdx r.1 + (d + 2) * r.1 0 + k < m + J
              dsimp only [Tlim] at hrT; omega
            exact hr (mem_blockTargExp.mpr ⟨hrs, by omega, hlt'⟩)
          have hzero (z : blockDomExp (d + 1) J s k → K) :
              M0.mulVec (fun c : domZeroSet d J s =>
                if hc : c.1 ∈ blockDomExp (d + 1) J s k then z ⟨c.1, hc⟩ else 0) r = 0 := by
            rw [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun c _ => ?_
            by_cases hc : c.1 ∈ blockDomExp (d + 1) J s k
            · have hM0 : M0 r c = 0 := by
                by_contra hnz
                have hjle := (phiPlain_grade_jetIdx (d + 1) K c.1 r.1 hnz).2
                have hlo_c := (mem_blockDomExp.mp hc).2.1
                omega
              rw [hM0, zero_mul]
            · rw [dite_eq_right hc, mul_zero]
          rw [hzero x, hzero y]
      have hxy0 := hinj0 hM0_eq
      funext c
      have := congrFun hxy0 ⟨c.1, hDsub c.2⟩
      simpa [x0, y0, c.2] using this
    have hker_blk : Module.finrank K (LinearMap.ker (phiBlockMat d m J s k K).mulVecLin) = 0 := by
      have hbot : LinearMap.ker (phiBlockMat d m J s k K).mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
        exact hinj_blk (hv.trans (Matrix.mulVec_zero _).symm)
      rw [hbot]; simp
    have hrn := LinearMap.finrank_range_add_finrank_ker (phiBlockMat d m J s k K).mulVecLin
    have hdom : Module.finrank K (blockDomExp (d + 1) J s k → K) = (blockDomExp (d + 1) J s k).card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    change (phiBlockMat d m J s k K).rank + _ = _ at hrn
    rw [hker_blk, add_zero, hdom] at hrn
    rw [hrn]
    exact min_le_left _ _
  · -- Region I surjective case (`J ≤ k` and `m ≤ s + k`): `blockDom = domZero`, `blockTarg = targZero`!
    have hJk : J ≤ k := hreg.resolve_right hII
    have hDeq : blockDomExp (d + 1) J s k = domZeroSet d J s := by
      ext e; rw [mem_blockDomExp, mem_domZeroSet]
      have h0 : J - k = 0 := Nat.sub_eq_zero_of_le hJk
      rw [h0]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, Nat.zero_le _, h3⟩⟩
    have hTeq : blockTargExp (d + 1) m J s k = targZeroSet d Tlim s := by
      ext e'; rw [mem_blockTargExp, mem_targZeroSet]
      have h0 : J - k = 0 := Nat.sub_eq_zero_of_le hJk
      rw [h0]
      constructor
      · rintro ⟨h1, _, h3⟩
        change jetIdx e' + (d + 2) * e' 0 + k < m + J at h3
        exact ⟨h1, by dsimp only [Tlim]; omega⟩
      · rintro ⟨h1, h3⟩
        have hlt' : jetIdx e' + (d + 1 + 1) * e' 0 + k < m + J := by
          change jetIdx e' + (d + 2) * e' 0 + k < m + J
          dsimp only [Tlim] at h3; omega
        exact ⟨h1, Nat.zero_le _, hlt'⟩
    have hrk_eq : (phiBlockMat d m J s k K).rank =
        (algMat (phiPlain (d + 1) K) (targZeroSet d Tlim s) (domZeroSet d J s)).rank := by
      have hsub : phiBlockMat d m J s k K =
          (algMat (phiPlain (d + 1) K) (targZeroSet d Tlim s) (domZeroSet d J s)).submatrix
            (fun r => ⟨r.1, hTeq ▸ r.2⟩) (fun c => ⟨c.1, hDeq ▸ c.2⟩) := by
        ext r c; rfl
      rw [hsub]
      let eR : blockTargExp (d + 1) m J s k ≃ targZeroSet d Tlim s :=
        Equiv.subtypeEquivRight (fun x => by rw [hTeq])
      let eC : blockDomExp (d + 1) J s k ≃ domZeroSet d J s :=
        Equiv.subtypeEquivRight (fun x => by rw [hDeq])
      exact matrix_rank_submatrix_equiv eR eC _
    rw [hrk_eq, ← hconj]
    refine le_trans (min_le_right _ _) ?_
    rw [hTeq, targZeroSet_card_eq]
    refine le_trans ?_ (psiCyc_zero_rank_ge d J Tlim s K)
    refine Finset.sum_le_sum fun tau _ => ?_
    by_cases hT : vecW tau ≤ s ∧ s + vecV tau < Tlim
    · have hD : vecW tau ≤ s ∧ vecV tau ≤ J := ⟨hT.1, by dsimp only [Tlim] at hT; omega⟩
      rw [ite_eq_left hT, ite_eq_left hD]
      have hdiv : (Tlim - s - 1 - vecV tau) / (d + 1) ≤ (J - vecV tau) / (d + 1) :=
        Nat.div_le_div_right (by dsimp only [Tlim]; omega)
      omega
    · rw [ite_eq_right hT]; exact Nat.zero_le _

/-! ### 5. Theorem 2.2 + `PeelCore`: Jacobi Nullity & `Omega_cyc` on Region III -/

/-- Left cyclic automorphism `A_cyc`: `X_0 ↦ X_0`, `X_{j+1} ↦ ∑_{r ≤ j} X_{r+1}`. -/
def mapACyc (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    Fin.cases (MvPolynomial.X 0)
      (fun j : Fin (d + 1) => ∑ r : Fin (d + 1), if r.val ≤ j.val then MvPolynomial.X r.succ else 0)
      i

/-- Inverse `A_cyc⁻¹`: `X_0 ↦ X_0`, `X_1 ↦ X_1`, `X_{r+2} ↦ X_{r+2} - X_{r+1}`. -/
def mapACycInv (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    Fin.cases (MvPolynomial.X 0)
      (fun j : Fin (d + 1) =>
        Fin.cases (MvPolynomial.X (0 : Fin (d + 1)).succ)
          (fun r : Fin d => MvPolynomial.X r.succ.succ - MvPolynomial.X r.castSucc.succ) j)
      i

/-- Sign flip on variable `0`: `X_0 ↦ -X_0`, `X_{j+1} ↦ X_{j+1}`. -/
def flip0 (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    Fin.cases (-MvPolynomial.X 0) (fun j : Fin (d + 1) => MvPolynomial.X j.succ) i

/-- Dual Kronecker-Pascal conjugation `Omega_cyc = flip0 ∘ A_cyc⁻¹ ∘ Phi_D⁻¹ ∘ B ∘ flip0`. -/
def omegaCyc (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  (flip0 d K).comp ((mapACycInv d K).comp ((phiPlainInv (d + 1) K).comp ((mapB d K).comp (flip0 d K))))

private theorem flip0_comp_flip0 (d : ℕ) (K : Type*) [CommRing K] :
    (flip0 d K).comp (flip0 d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [flip0]
  · simp [flip0]

private theorem mapACycInv_sum_prefix (d : ℕ) (K : Type*) [CommRing K] (j : Fin (d + 1)) :
    (∑ r : Fin (d + 1), if r.val ≤ j.val then mapACycInv d K (MvPolynomial.X r.succ) else 0) =
      MvPolynomial.X j.succ := by
  have hup : ∀ (k : ℕ) (hk : k < d + 1),
      (∑ r : Fin (d + 1), if r.val ≤ k then mapACycInv d K (MvPolynomial.X r.succ) else 0) =
        MvPolynomial.X (⟨k, hk⟩ : Fin (d + 1)).succ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp only [Fin.val_zero, le_rfl, ite_true, mapACycInv, MvPolynomial.aeval_X,
          Fin.cases_succ, Fin.cases_zero]
        rfl
      · intro r _ hne
        have hgt : ¬ r.val ≤ 0 := by have hnv : r.val ≠ 0 := fun h => hne (Fin.ext h); omega
        rw [ite_eq_right hgt]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro hk
      let idx : Fin (d + 1) := ⟨k + 1, hk⟩
      let idx' : Fin d := ⟨k, by omega⟩
      have hidx_eq : idx = idx'.succ := Fin.ext rfl
      have hsplit :
          (∑ r : Fin (d + 1), if r.val ≤ k + 1 then mapACycInv d K (MvPolynomial.X r.succ) else 0) =
          mapACycInv d K (MvPolynomial.X idx.succ) +
            ∑ r : Fin (d + 1), if r.val ≤ k then mapACycInv d K (MvPolynomial.X r.succ) else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx), ite_eq_left (by simp [idx])]
        congr 1; symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        have h0 : ¬ idx.val ≤ k := by simp [idx]
        rw [ite_eq_right h0, zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r.val ≠ k + 1 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        by_cases hle : r.val ≤ k
        · rw [ite_eq_left hle, ite_eq_left (by omega)]
        · rw [ite_eq_right hle, ite_eq_right (by omega)]
      rw [hsplit, ih (by omega), hidx_eq]
      simp only [mapACycInv, MvPolynomial.aeval_X, Fin.cases_succ]
      have hca : idx'.castSucc.succ = (⟨k, by omega⟩ : Fin (d + 1)).succ := Fin.ext rfl
      have hsu : idx'.succ.succ = (⟨k + 1, hk⟩ : Fin (d + 1)).succ := Fin.ext rfl
      rw [hca, hsu, sub_add_cancel]
  simpa only [Fin.eta] using hup j.val j.isLt

private theorem mapACyc_comp_mapACycInv (d : ℕ) (K : Type*) [CommRing K] :
    (mapACyc d K).comp (mapACycInv d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [mapACyc, mapACycInv]
  · refine Fin.cases ?_ (fun r => ?_) j
    · simp only [AlgHom.comp_apply, mapACycInv, mapACyc, MvPolynomial.aeval_X, Fin.cases_succ,
        Fin.cases_zero, AlgHom.id_apply]
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp
      · intro x _ hne
        have hgt : ¬ x.val ≤ (0 : Fin (d + 1)).val := by
          have hnv : x.val ≠ 0 := fun h => hne (Fin.ext h); simp; omega
        rw [ite_eq_right hgt]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [AlgHom.comp_apply, mapACycInv, mapACyc, MvPolynomial.aeval_X, Fin.cases_succ,
        map_sub, AlgHom.id_apply]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r.succ]
      · rw [ite_eq_left le_rfl, ite_eq_right (by simp), sub_zero]
      · intro x _ hne
        have hnv : x.val ≠ r.val + 1 := fun h => hne (Fin.ext h)
        by_cases hle : x.val ≤ r.val
        · rw [ite_eq_left (by simp; omega), ite_eq_left (by simp; omega), sub_self]
        · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), sub_self]
      · intro h; exact absurd (Finset.mem_univ _) h

private theorem mapACycInv_comp_mapACyc (d : ℕ) (K : Type*) [CommRing K] :
    (mapACycInv d K).comp (mapACyc d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [mapACyc, mapACycInv]
  · simp only [AlgHom.comp_apply, mapACyc, MvPolynomial.aeval_X, Fin.cases_succ, map_sum,
      AlgHom.id_apply]
    have hterm (r : Fin (d + 1)) :
        mapACycInv d K (if r.val ≤ j.val then MvPolynomial.X r.succ else 0) =
          if r.val ≤ j.val then mapACycInv d K (MvPolynomial.X r.succ) else 0 := by
      split_ifs <;> simp
    simp_rw [hterm]
    exact mapACycInv_sum_prefix d K j

private theorem mapACycInv_sum_all (d : ℕ) (K : Type*) [CommRing K] :
    (∑ r : Fin (d + 1), mapACycInv d K (MvPolynomial.X r.succ)) =
      MvPolynomial.X (Fin.last (d + 1)) := by
  have h := mapACycInv_sum_prefix d K (Fin.last d)
  have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
  rw [hlast] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hle : r.val ≤ (Fin.last d : Fin (d + 1)).val := by simp; omega
  rw [ite_eq_left hle]

private theorem omegaCyc_X_zero (d : ℕ) (K : Type*) [CommRing K] :
    omegaCyc d K (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X (Fin.last (d + 1)) := by
  unfold omegaCyc
  have h1 : flip0 d K (MvPolynomial.X 0) = -MvPolynomial.X 0 := by simp [flip0]
  have h2 : mapB d K (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [mapB]
  have h3 : phiPlainInv (d + 1) K (MvPolynomial.X 0) =
      MvPolynomial.X 0 - ∑ r : Fin (d + 1), MvPolynomial.X r.succ := by simp [phiPlainInv]
  have h4 : mapACycInv d K (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [mapACycInv]
  simp only [AlgHom.comp_apply]
  rw [h1, map_neg, h2, map_neg, h3, map_neg, map_sub, h4, map_sum, mapACycInv_sum_all,
    map_neg, map_sub, h1]
  have hlast_ne : (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d : Fin (d + 1)).succ := Fin.ext rfl
  rw [hlast_ne]
  have h5 : flip0 d K (MvPolynomial.X (Fin.last d : Fin (d + 1)).succ) =
      MvPolynomial.X (Fin.last d : Fin (d + 1)).succ := by
    simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]
  rw [h5]
  ring

private theorem omegaCyc_X_one (d : ℕ) (K : Type*) [CommRing K] :
    omegaCyc d K (MvPolynomial.X (0 : Fin (d + 1)).succ) = MvPolynomial.X (Fin.last (d + 1)) := by
  unfold omegaCyc
  simp only [AlgHom.comp_apply]
  have h1 : flip0 d K (MvPolynomial.X (0 : Fin (d + 1)).succ) = MvPolynomial.X (0 : Fin (d + 1)).succ := by
    simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]
  have h2 : mapB d K (MvPolynomial.X (0 : Fin (d + 1)).succ) = ∑ r : Fin (d + 1), MvPolynomial.X r.succ := by
    simp only [mapB, MvPolynomial.aeval_X, Fin.cases_succ, Fin.val_zero, Nat.zero_le, ite_true]
  have hp (r : Fin (d + 1)) : phiPlainInv (d + 1) K (MvPolynomial.X r.succ) = MvPolynomial.X r.succ := by
    simp only [phiPlainInv, MvPolynomial.aeval_X, Fin.cases_succ]
  rw [h1, h2, map_sum]
  simp_rw [hp]
  rw [map_sum, mapACycInv_sum_all]
  have hlast_ne : (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d : Fin (d + 1)).succ := Fin.ext rfl
  rw [hlast_ne]
  simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]

private theorem omegaCyc_X_high (d : ℕ) (K : Type*) [CommRing K] (r : Fin d) :
    omegaCyc d K (MvPolynomial.X r.succ.succ) =
      MvPolynomial.X (Fin.last (d + 1)) - MvPolynomial.X r.castSucc.succ := by
  unfold omegaCyc
  simp only [AlgHom.comp_apply]
  have h1 : flip0 d K (MvPolynomial.X r.succ.succ) = MvPolynomial.X r.succ.succ := by
    simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]
  have h2 : mapB d K (MvPolynomial.X r.succ.succ) =
      ∑ x : Fin (d + 1), if r.succ.val ≤ x.val then MvPolynomial.X x.succ else 0 := by
    simp only [mapB, MvPolynomial.aeval_X, Fin.cases_succ]
  have hp (x : Fin (d + 1)) :
      phiPlainInv (d + 1) K (if r.succ.val ≤ x.val then MvPolynomial.X x.succ else 0) =
        if r.succ.val ≤ x.val then MvPolynomial.X x.succ else 0 := by
    split_ifs <;> simp only [phiPlainInv, MvPolynomial.aeval_X, Fin.cases_succ, map_zero]
  have ha (x : Fin (d + 1)) :
      mapACycInv d K (if r.succ.val ≤ x.val then MvPolynomial.X x.succ else 0) =
        if r.succ.val ≤ x.val then mapACycInv d K (MvPolynomial.X x.succ) else 0 := by
    split_ifs <;> simp
  rw [h1, h2, map_sum]
  simp_rw [hp]
  rw [map_sum]
  simp_rw [ha]
  have hdiff :
      (∑ x : Fin (d + 1), if r.succ.val ≤ x.val then mapACycInv d K (MvPolynomial.X x.succ) else 0) =
      (∑ x : Fin (d + 1), mapACycInv d K (MvPolynomial.X x.succ)) -
        (∑ x : Fin (d + 1), if x.val ≤ r.castSucc.val then mapACycInv d K (MvPolynomial.X x.succ) else 0) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : r.val + 1 ≤ x.val
    · rw [ite_eq_left (by simp; omega), ite_eq_right (by simp; omega), add_zero]
    · rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega), zero_add]
  rw [hdiff, mapACycInv_sum_all, mapACycInv_sum_prefix, map_sub]
  have hlast_ne : (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d : Fin (d + 1)).succ := Fin.ext rfl
  rw [hlast_ne]
  simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]

/-- Exact binomial expansion of `X_D^a * ∏_{j : Fin D} (X_D + c_j * X_j)^{v_j}`! -/
private theorem coeff_prod_binomial_last {D : ℕ} {K : Type*} [CommRing K]
    (c : Fin D → K) (v : Fin D → ℕ) (a : ℕ) (e : Fin (D + 1) →₀ ℕ)
    (hgr : grade e = a + ∑ j : Fin D, v j) :
    (MvPolynomial.X (Fin.last D) ^ a *
      ∏ j : Fin D, (MvPolynomial.X (Fin.last D) + MvPolynomial.C (c j) * MvPolynomial.X j.castSucc) ^ v j).coeff e =
      ∏ j : Fin D, (c j) ^ (e j.castSucc) * ((v j).choose (e j.castSucc) : K) := by
  classical
  let Tbox : Finset (Fin D → ℕ) :=
    Fintype.piFinset fun j : Fin D => Finset.range (v j + 1)
  let expT (t : Fin D → ℕ) : Fin (D + 1) →₀ ℕ :=
    Finsupp.single (Fin.last D) a +
    ∑ j : Fin D, (Finsupp.single (Fin.last D) (v j - t j) + Finsupp.single j.castSucc (t j))
  let coeffT (t : Fin D → ℕ) : K :=
    ∏ j : Fin D, (c j) ^ (t j) * ((v j).choose (t j) : K)
  have hexp :
      MvPolynomial.X (Fin.last D) ^ a *
        ∏ j : Fin D, (MvPolynomial.X (Fin.last D) + MvPolynomial.C (c j) * MvPolynomial.X j.castSucc) ^ v j =
      ∑ t ∈ Tbox, MvPolynomial.monomial (expT t) (coeffT t) := by
    have hfac (j : Fin D) :
        (MvPolynomial.X (Fin.last D) + MvPolynomial.C (c j) * MvPolynomial.X j.castSucc) ^ v j =
        ∑ q ∈ Finset.range (v j + 1),
          MvPolynomial.monomial
            (Finsupp.single (Fin.last D) (v j - q) + Finsupp.single j.castSucc q)
            ((c j) ^ q * ((v j).choose q : K)) := by
      rw [add_comm (MvPolynomial.X (R := K) (Fin.last D)), add_pow]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        ← MvPolynomial.C_eq_natCast]
      calc
        MvPolynomial.C ((c j) ^ q) * MvPolynomial.monomial (Finsupp.single j.castSucc q) 1 *
            MvPolynomial.monomial (Finsupp.single (Fin.last D) (v j - q)) 1 *
            MvPolynomial.C (((v j).choose q : ℕ) : K)
          = MvPolynomial.C ((c j) ^ q * (((v j).choose q : ℕ) : K)) *
              (MvPolynomial.monomial (Finsupp.single (Fin.last D) (v j - q)) 1 *
                MvPolynomial.monomial (Finsupp.single j.castSucc q) 1) := by
              rw [map_mul]; ring
        _ = _ := by
              rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
    simp_rw [hfac]
    rw [Finset.prod_univ_sum, MvPolynomial.X_pow_eq_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hpm : ∀ (S : Finset (Fin D)) (f1 : Fin D → (Fin (D + 1) →₀ ℕ)) (f2 : Fin D → K),
        ∏ j ∈ S, MvPolynomial.monomial (f1 j) (f2 j) =
          MvPolynomial.monomial (∑ j ∈ S, f1 j) (∏ j ∈ S, f2 j) := by
      intro S f1 f2
      induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert x S hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx, ih,
          MvPolynomial.monomial_mul_monomial]
    rw [hpm Finset.univ, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hexp, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hsum_apply : ∀ (S : Finset (Fin D)) (g : Fin D → (Fin (D + 1) →₀ ℕ)) (i : Fin (D + 1)),
      (∑ x ∈ S, g x) i = ∑ x ∈ S, g x i := by
    intro S g i
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.coe_add, Pi.add_apply, ih]
  have hexp_cast (t : Fin D → ℕ) (j : Fin D) : expT t j.castSucc = t j := by
    dsimp only [expT]
    rw [Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne, zero_add, hsum_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne, zero_add, Finsupp.single_eq_same]
    · intro x _ hxj
      rw [Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne, zero_add,
        Finsupp.single_eq_of_ne (fun h => hxj (Fin.castSucc_injective D h).symm)]
    · intro h; exact absurd (Finset.mem_univ j) h
  by_cases hle : ∀ j : Fin D, e j.castSucc ≤ v j
  · let t0 : Fin D → ℕ := fun j => e j.castSucc
    have ht0_mem : t0 ∈ Tbox := Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hle j))
    have ht0_eq : expT t0 = e := by
      ext i
      refine Fin.lastCases ?_ (fun j => hexp_cast t0 j) i
      dsimp only [expT, t0]
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hsum_apply]
      have hterm (j : Fin D) :
          (Finsupp.single (Fin.last D) (v j - e j.castSucc) +
            Finsupp.single j.castSucc (e j.castSucc)) (Fin.last D) = v j - e j.castSucc := by
        rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne', add_zero]
      simp_rw [hterm]
      have hge : grade e = (∑ j : Fin D, e j.castSucc) + e (Fin.last D) := by
        unfold grade; exact Fin.sum_univ_castSucc e
      have hsum_add : (∑ j : Fin D, (v j - e j.castSucc)) + ∑ j : Fin D, e j.castSucc =
          ∑ j : Fin D, v j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle j)
      omega
    rw [Finset.sum_eq_single t0]
    · rw [ite_eq_left ht0_eq]
    · intro t _ htne
      rw [ite_eq_right]
      intro h
      exact htne (funext fun j => by rw [← hexp_cast t j, h])
    · intro h; exact absurd ht0_mem h
  · push Not at hle
    obtain ⟨j0, hj0⟩ := hle
    have hprod0 : (∏ j : Fin D, (c j) ^ (e j.castSucc) * ((v j).choose (e j.castSucc) : K)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      rw [Nat.choose_eq_zero_of_lt hj0, Nat.cast_zero, mul_zero]
    rw [hprod0]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [ite_eq_right]
    intro h
    have htj0 : t j0 ≤ v j0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp ht) j0))
    have heq := hexp_cast t j0
    rw [h] at heq
    omega

/-- Exact Kronecker-Pascal matrix entry of `omegaCyc d K`! -/
private theorem omegaCyc_coeff_eq {d s : ℕ} (K : Type*) [CommRing K]
    (e e' : Fin (d + 2) →₀ ℕ) (he : grade e = s) (he' : grade e' = s) :
    (omegaCyc d K (MvPolynomial.monomial e' (1 : K))).coeff e =
      (-1 : K) ^ (∑ r : Fin d, e r.castSucc.succ) *
        ∏ j : Fin (d + 1),
          (((Fin.cons (e' 0) (fun r : Fin d => e' r.succ.succ) : Fin (d + 1) → ℕ) j).choose
            (e j.castSucc) : K) := by
  let v : Fin (d + 1) → ℕ := Fin.cons (e' 0) (fun r : Fin d => e' r.succ.succ)
  let c : Fin (d + 1) → K := Fin.cons (1 : K) (fun _ : Fin d => (-1 : K))
  have hm : omegaCyc d K (MvPolynomial.monomial e' (1 : K)) =
      MvPolynomial.X (Fin.last (d + 1)) ^ (e' (0 : Fin (d + 1)).succ) *
      ∏ j : Fin (d + 1),
        (MvPolynomial.X (Fin.last (d + 1)) + MvPolynomial.C (c j) * MvPolynomial.X j.castSucc) ^ v j := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ]
    simp_rw [map_pow, omegaCyc_X_zero, omegaCyc_X_one, omegaCyc_X_high]
    have h0 : MvPolynomial.X (Fin.last (d + 1)) + MvPolynomial.C (c 0) * MvPolynomial.X (0 : Fin (d + 1)).castSucc =
        MvPolynomial.X (0 : Fin (d + 2)) + MvPolynomial.X (Fin.last (d + 1)) := by
      simp only [c, Fin.cons_zero, map_one, one_mul, Fin.castSucc_zero]
      ring
    have hs (r : Fin d) :
        MvPolynomial.X (Fin.last (d + 1)) + MvPolynomial.C (c r.succ) * MvPolynomial.X r.succ.castSucc =
          MvPolynomial.X (Fin.last (d + 1)) - MvPolynomial.X r.castSucc.succ := by
      simp [c, sub_eq_add_neg]
    rw [h0]
    simp_rw [hs]
    dsimp only [v]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  have hgr : grade e = e' (0 : Fin (d + 1)).succ + ∑ j : Fin (d + 1), v j := by
    rw [he, ← he']
    unfold grade
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [v, Fin.cons_zero, Fin.cons_succ]
    omega
  rw [hm, coeff_prod_binomial_last c v (e' (0 : Fin (d + 1)).succ) e hgr]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Fin.prod_univ_succ]
  simp only [c, Fin.cons_zero, Fin.cons_succ, one_pow, one_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

/-- Ambient Region-III `V_lo` space, `H_set`, and `Tc_set`. -/
private def vLoSet (d J s k : ℕ) : Finset (Fin (d + 2) →₀ ℕ) :=
  (homogExp (d + 1) s).filter fun e => J - k ≤ jetIdx e

private def hSet (d J s : ℕ) : Finset (Fin (d + 2) →₀ ℕ) :=
  (homogExp (d + 1) s).filter fun e => J < jetIdx e

private def tcSet (d m J s k : ℕ) : Finset (Fin (d + 2) →₀ ℕ) :=
  (homogExp (d + 1) s).filter fun e' =>
    J - k ≤ jetIdx e' ∧ m + J ≤ jetIdx e' + (d + 2) * e' 0 + k

/-- **5-Line Jacobi Nullity Identity** for an invertible matrix `M` partitioned as `V = D ⊔ H = T ⊔ Tc`. -/
private theorem jacobi_nullity_rank {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]
    (M MInv : Matrix α α K) (hLM : MInv * M = 1) (hRM : M * MInv = 1)
    (D H T Tc : Finset α)
    (hDH_disj : Disjoint D H) (hDH_cov : D ∪ H = Finset.univ)
    (hTTc_disj : Disjoint T Tc) (hTTc_cov : T ∪ Tc = Finset.univ) :
    (M.submatrix (fun t : T => t.1) (fun d : D => d.1)).rank + H.card =
      T.card + (MInv.submatrix (fun h : H => h.1) (fun c : Tc => c.1)).rank := by
  let A := M.submatrix (fun t : T => t.1) (fun d : D => d.1)
  let B := MInv.submatrix (fun h : H => h.1) (fun c : Tc => c.1)
  let f : (α → K) ≃ₗ[K] (α → K) :=
    LinearEquiv.ofLinearMap M.mulVecLin MInv.mulVecLin
      (by
        apply LinearMap.ext; intro v; funext a
        change (M.mulVec (MInv.mulVec v)) a = v a
        rw [Matrix.mulVec_mulVec, hRM, Matrix.one_mulVec])
      (by
        apply LinearMap.ext; intro v; funext a
        change (MInv.mulVec (M.mulVec v)) a = v a
        rw [Matrix.mulVec_mulVec, hLM, Matrix.one_mulVec])
  let KD : Submodule K (α → K) := {
    carrier := {v | ∀ h ∈ H, v h = 0}
    zero_mem' := by simp
    add_mem' := fun hx hy h hh => by simp [hx h hh, hy h hh]
    smul_mem' := fun c _ hx h hh => by simp [hx h hh]
  }
  let KTc : Submodule K (α → K) := {
    carrier := {v | ∀ t ∈ T, v t = 0}
    zero_mem' := by simp
    add_mem' := fun hx hy t ht => by simp [hx t ht, hy t ht]
    smul_mem' := fun c _ hx t ht => by simp [hx t ht]
  }
  -- `ker A ≃ₗ[K] KD ⊓ KTc.comap f`
  let embD : (D → K) →ₗ[K] (α → K) := {
    toFun := fun x a => if ha : a ∈ D then x ⟨a, ha⟩ else 0
    map_add' := fun x y => by funext a; dsimp only [Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun c x => by funext a; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  }
  let embTc : (Tc → K) →ₗ[K] (α → K) := {
    toFun := fun y a => if ha : a ∈ Tc then y ⟨a, ha⟩ else 0
    map_add' := fun x y => by funext a; dsimp only [Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun c x => by funext a; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  }
  have hD_iff (a : α) : a ∈ D ↔ a ∉ H := by
    constructor
    · exact fun ha hh => Finset.disjoint_left.mp hDH_disj ha hh
    · intro hnot
      have hu : a ∈ D ∪ H := hDH_cov.symm ▸ Finset.mem_univ a
      exact (Finset.mem_union.mp hu).resolve_right hnot
  have hTc_iff (a : α) : a ∈ Tc ↔ a ∉ T := by
    constructor
    · exact fun ha ht => Finset.disjoint_right.mp hTTc_disj ha ht
    · intro hnot
      have hu : a ∈ T ∪ Tc := hTTc_cov.symm ▸ Finset.mem_univ a
      exact (Finset.mem_union.mp hu).resolve_left hnot
  have hmulA (x : D → K) (t : T) : (f (embD x)) t.1 = A.mulVec x t := by
    change (M.mulVec (embD x)) t.1 = A.mulVec x t
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    have hR : (∑ d : D, A t d * x d) = ∑ d ∈ D, M t.1 d * (if hd : d ∈ D then x ⟨d, hd⟩ else 0) := by
      rw [← Finset.sum_coe_sort D]; refine Finset.sum_congr rfl fun d _ => by simp [A, d.2]
    rw [hR]; symm
    refine Finset.sum_subset (Finset.subset_univ D) fun a _ ha => by simp [ha]
  have hmulB (y : Tc → K) (h : H) : (f.symm (embTc y)) h.1 = B.mulVec y h := by
    change (MInv.mulVec (embTc y)) h.1 = B.mulVec y h
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    have hR : (∑ c : Tc, B h c * y c) = ∑ c ∈ Tc, MInv h.1 c * (if hc : c ∈ Tc then y ⟨c, hc⟩ else 0) := by
      rw [← Finset.sum_coe_sort Tc]; refine Finset.sum_congr rfl fun c _ => by simp [B, c.2]
    rw [hR]; symm
    refine Finset.sum_subset (Finset.subset_univ Tc) fun a _ ha => by simp [ha]
  let fA : LinearMap.ker A.mulVecLin →ₗ[K] (KD ⊓ KTc.comap f.toLinearMap : Submodule K (α → K)) := {
    toFun := fun x => ⟨embD x.1, by
      refine ⟨fun h hh => ?_, fun t ht => ?_⟩
      · have hnot : h ∉ D := (hD_iff h).not.mpr (not_not.mpr hh)
        simp [embD, hnot]
      · change (f (embD x.1)) t = 0
        rw [hmulA x.1 ⟨t, ht⟩]
        have hx := x.2; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
        exact congrFun hx ⟨t, ht⟩⟩
    map_add' := fun x y => Subtype.ext (embD.map_add x.1 y.1)
    map_smul' := fun c x => Subtype.ext (embD.map_smul c x.1)
  }
  let eA : LinearMap.ker A.mulVecLin ≃ₗ[K] (KD ⊓ KTc.comap f.toLinearMap : Submodule K (α → K)) :=
    LinearEquiv.ofBijective fA
      ⟨fun x y hxy => by
          ext d
          have := congrFun (congrArg Subtype.val hxy) d.1
          simpa [fA, embD, d.2] using this,
       fun ⟨v, hvD, hvT⟩ => by
          refine ⟨⟨fun d => v d.1, ?_⟩, ?_⟩
          · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            funext t
            have hveq : embD (fun d => v d.1) = v := by
              funext a; by_cases ha : a ∈ D
              · simp [embD, ha]
              · simp [embD, ha]; exact (hvD a (by rwa [hD_iff, not_not] at ha)).symm
            rw [← hmulA, hveq]
            exact hvT t.1 t.2
          · ext a; change embD (fun d => v d.1) a = v a; by_cases ha : a ∈ D
            · simp [embD, ha]
            · simp [embD, ha]; exact (hvD a (by rwa [hD_iff, not_not] at ha)).symm⟩
  let fB : LinearMap.ker B.mulVecLin →ₗ[K] (KTc ⊓ KD.comap f.symm.toLinearMap : Submodule K (α → K)) := {
    toFun := fun y => ⟨embTc y.1, by
      refine ⟨fun t ht => ?_, fun h hh => ?_⟩
      · have hnot : t ∉ Tc := (hTc_iff t).not.mpr (not_not.mpr ht)
        simp [embTc, hnot]
      · change (f.symm (embTc y.1)) h = 0
        rw [hmulB y.1 ⟨h, hh⟩]
        have hy := y.2; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
        exact congrFun hy ⟨h, hh⟩⟩
    map_add' := fun x y => Subtype.ext (embTc.map_add x.1 y.1)
    map_smul' := fun c x => Subtype.ext (embTc.map_smul c x.1)
  }
  let eB : LinearMap.ker B.mulVecLin ≃ₗ[K] (KTc ⊓ KD.comap f.symm.toLinearMap : Submodule K (α → K)) :=
    LinearEquiv.ofBijective fB
      ⟨fun x y hxy => by
          ext c
          have := congrFun (congrArg Subtype.val hxy) c.1
          simpa [fB, embTc, c.2] using this,
       fun ⟨w, hwT, hwD⟩ => by
          refine ⟨⟨fun c => w c.1, ?_⟩, ?_⟩
          · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            funext h
            have hweq : embTc (fun c => w c.1) = w := by
              funext a; by_cases ha : a ∈ Tc
              · simp [embTc, ha]
              · simp [embTc, ha]; exact (hwT a (by rwa [hTc_iff, not_not] at ha)).symm
            rw [← hmulB, hweq]
            exact hwD h.1 h.2
          · ext a; change embTc (fun c => w c.1) a = w a; by_cases ha : a ∈ Tc
            · simp [embTc, ha]
            · simp [embTc, ha]; exact (hwT a (by rwa [hTc_iff, not_not] at ha)).symm⟩
  let fAB : (KD ⊓ KTc.comap f.toLinearMap : Submodule K (α → K)) →ₗ[K]
      (KTc ⊓ KD.comap f.symm.toLinearMap : Submodule K (α → K)) := {
    toFun := fun x => ⟨f x.1, x.2.2, by change f.symm (f x.1) ∈ KD; simpa using x.2.1⟩
    map_add' := fun x y => Subtype.ext (f.map_add x.1 y.1)
    map_smul' := fun c x => Subtype.ext (f.map_smul c x.1)
  }
  let eAB : (KD ⊓ KTc.comap f.toLinearMap : Submodule K (α → K)) ≃ₗ[K]
      (KTc ⊓ KD.comap f.symm.toLinearMap : Submodule K (α → K)) :=
    LinearEquiv.ofBijective fAB
      ⟨fun x y hxy => Subtype.ext (f.injective (congrArg Subtype.val hxy)),
       fun ⟨w, hwT, hwD⟩ => ⟨⟨f.symm w, hwD, by change f (f.symm w) ∈ KTc; simpa using hwT⟩,
         Subtype.ext (f.apply_symm_apply w)⟩⟩
  have hker_eq : Module.finrank K (LinearMap.ker A.mulVecLin) =
      Module.finrank K (LinearMap.ker B.mulVecLin) :=
    (eA.trans (eAB.trans eB.symm)).finrank_eq
  have hrnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hdomA : Module.finrank K (D → K) = D.card := by rw [Module.finrank_pi, Fintype.card_coe]
  have hdomB : Module.finrank K (Tc → K) = Tc.card := by rw [Module.finrank_pi, Fintype.card_coe]
  have hcardDH : D.card + H.card = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hDH_disj, hDH_cov, Finset.card_univ]
  have hcardTTc : T.card + Tc.card = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hTTc_disj, hTTc_cov, Finset.card_univ]
  change A.rank + _ = _ at hrnA
  change B.rank + _ = _ at hrnB
  rw [hdomA] at hrnA
  rw [hdomB] at hrnB
  change A.rank + H.card = T.card + B.rank
  omega

/-- Support properties of `mapACyc`, `mapACycInv`, and `flip0`. -/
private theorem mapACyc_grade_jetIdx (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapACyc d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e' ≤ jetIdx e := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapACyc d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ jetIdx d' ≤ i.val := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [mapACyc, MvPolynomial.aeval_X, Fin.cases_zero] at hd'
      rw [coeff_X_ne_zero 0 d' hd', grade_single, jetIdx_single]; simp
    · intro d' hd'
      simp only [mapACyc, MvPolynomial.aeval_X, Fin.cases_succ, MvPolynomial.coeff_sum] at hd'
      have hex : ∃ r : Fin (d + 1),
          (if r.val ≤ j.val then MvPolynomial.X (R := K) r.succ else 0).coeff d' ≠ 0 := by
        by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun r _ => h r)
      obtain ⟨r, hr⟩ := hex
      split_ifs at hr with hle
      · rw [coeff_X_ne_zero r.succ d' hr, grade_single, jetIdx_single, mul_one]
        exact ⟨rfl, by simp; omega⟩
      · simp at hr
  exact ⟨homog_support_of_vars (mapACyc d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_anti_of_vars (mapACyc d K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

private theorem mapACycInv_grade_jetIdx (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapACycInv d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e' ≤ jetIdx e := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapACycInv d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ jetIdx d' ≤ i.val := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [mapACycInv, MvPolynomial.aeval_X, Fin.cases_zero] at hd'
      rw [coeff_X_ne_zero 0 d' hd', grade_single, jetIdx_single]; simp
    · refine Fin.cases ?_ (fun r => ?_) j
      · intro d' hd'
        simp only [mapACycInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.cases_zero] at hd'
        rw [coeff_X_ne_zero _ d' hd', grade_single, jetIdx_single, mul_one]
        exact ⟨rfl, le_rfl⟩
      · intro d' hd'
        simp only [mapACycInv, MvPolynomial.aeval_X, Fin.cases_succ, MvPolynomial.coeff_sub] at hd'
        by_cases h1 : (MvPolynomial.X (R := K) r.succ.succ).coeff d' ≠ 0
        · rw [coeff_X_ne_zero _ d' h1, grade_single, jetIdx_single, mul_one]
          exact ⟨rfl, le_rfl⟩
        · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hd'
          rw [coeff_X_ne_zero _ d' hd', grade_single, jetIdx_single, mul_one]
          exact ⟨rfl, by simp⟩
  exact ⟨homog_support_of_vars (mapACycInv d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_anti_of_vars (mapACycInv d K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

private theorem flip0_monomial (d : ℕ) (K : Type*) [CommRing K] (e : Fin (d + 2) →₀ ℕ) :
    flip0 d K (MvPolynomial.monomial e (1 : K)) =
      MvPolynomial.monomial e ((-1 : K) ^ (e 0)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ]
  have h0 : flip0 d K (MvPolynomial.X 0) = MvPolynomial.C (-1 : K) * MvPolynomial.X 0 := by
    simp [flip0]
  have hs (j : Fin (d + 1)) : flip0 d K (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
    simp [flip0]
  simp_rw [map_pow, h0, hs, mul_pow, ← map_pow]
  rw [mul_assoc]
  have hmon : MvPolynomial.X 0 ^ e 0 * ∏ j : Fin (d + 1), MvPolynomial.X j.succ ^ e j.succ =
      MvPolynomial.monomial e (1 : K) := by
    conv_rhs =>
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp),
        Fin.prod_univ_succ]
  rw [hmon, MvPolynomial.C_mul_monomial, mul_one]

private theorem flip0_grade_jetIdx_e0 (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (flip0 d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    e' = e := by
  rw [flip0_monomial, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with h
  · exact h.symm
  · exact absurd rfl hne

/-- Step 1 of Region III: Jacobi nullity gives `rank(phiBlock) + |hSet| = |blockTarg| + rank(phiPlainInv_{H, Tc})`. -/
private theorem regionIII_jacobi_eq (d m J s k : ℕ) (K : Type*) [Field K] :
    (phiBlockMat d m J s k K).rank + (hSet d J s).card =
      (blockTargExp (d + 1) m J s k).card +
        (algMat (phiPlainInv (d + 1) K) (hSet d J s) (tcSet d m J s k)).rank := by
  classical
  let V := vLoSet d J s k
  let Dset : Finset V := Finset.univ.filter fun e => jetIdx e.1 ≤ J
  let Hset : Finset V := Finset.univ.filter fun e => J < jetIdx e.1
  let Tset : Finset V := Finset.univ.filter fun e => jetIdx e.1 + (d + 2) * e.1 0 + k < m + J
  let Tcset : Finset V := Finset.univ.filter fun e => m + J ≤ jetIdx e.1 + (d + 2) * e.1 0 + k
  let M : Matrix V V K := algMat (phiPlain (d + 1) K) V V
  let MInv : Matrix V V K := algMat (phiPlainInv (d + 1) K) V V
  have hV_s : ∀ v ∈ V, grade v = s := fun v hv => mem_homogExp.mp (Finset.mem_filter.mp hv).1
  have hLM : MInv * M = 1 := by
    have hcomp := algMat_comp_homog (phiPlainInv (d + 1) K) (phiPlain (d + 1) K)
      (fun e e' h => (phiPlain_grade_jetIdx (d + 1) K e e' h).1) V V hV_s
    have hmul_eq : MInv * M = algMat ((phiPlainInv (d + 1) K).comp (phiPlain (d + 1) K)) V V := by
      rw [hcomp]
      ext r c
      rw [Matrix.mul_apply, Matrix.mul_apply]
      dsimp only [M, MInv, algMat]
      rw [Finset.sum_coe_sort V
        (fun x => (phiPlainInv (d + 1) K (MvPolynomial.monomial x 1)).coeff r.1 *
          (phiPlain (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x)]
      rw [Finset.sum_coe_sort (homogExp (d + 1) s)
        (fun x => (phiPlainInv (d + 1) K (MvPolynomial.monomial x 1)).coeff r.1 *
          (phiPlain (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxnot => ?_
      have h0 : (phiPlain (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x = 0 := by
        by_contra hnz
        have hj := (phiPlain_grade_jetIdx (d + 1) K c.1 x hnz).2
        have hlo := (Finset.mem_filter.mp c.2).2
        exact hxnot (Finset.mem_filter.mpr ⟨hx, le_trans hlo hj⟩)
      rw [h0, mul_zero]
    rw [hmul_eq]
    have hid : (phiPlainInv (d + 1) K).comp (phiPlain (d + 1) K) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext; intro i
      exact (phiPlainEquiv (d + 1) K).symm_apply_apply (MvPolynomial.X i)
    rw [hid]
    ext r c
    change (MvPolynomial.monomial c.1 (1 : K)).coeff r.1 = (1 : Matrix V V K) r c
    rw [MvPolynomial.coeff_monomial, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : c.1 ≠ r.1 := fun h => hrc (Subtype.ext h.symm)
      rw [ite_eq_right hne, ite_eq_right hrc]
  have hRM : M * MInv = 1 := by
    have hcomp := algMat_comp_homog (phiPlain (d + 1) K) (phiPlainInv (d + 1) K)
      (fun e e' h => (phiPlainInv_grade_jetIdx (d + 1) K e e' h).1) V V hV_s
    have hmul_eq : M * MInv = algMat ((phiPlain (d + 1) K).comp (phiPlainInv (d + 1) K)) V V := by
      rw [hcomp]
      ext r c
      rw [Matrix.mul_apply, Matrix.mul_apply]
      dsimp only [M, MInv, algMat]
      rw [Finset.sum_coe_sort V
        (fun x => (phiPlain (d + 1) K (MvPolynomial.monomial x 1)).coeff r.1 *
          (phiPlainInv (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x)]
      rw [Finset.sum_coe_sort (homogExp (d + 1) s)
        (fun x => (phiPlain (d + 1) K (MvPolynomial.monomial x 1)).coeff r.1 *
          (phiPlainInv (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxnot => ?_
      have h0 : (phiPlainInv (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x = 0 := by
        by_contra hnz
        have hj := (phiPlainInv_grade_jetIdx (d + 1) K c.1 x hnz).2
        have hlo := (Finset.mem_filter.mp c.2).2
        exact hxnot (Finset.mem_filter.mpr ⟨hx, le_trans hlo hj⟩)
      rw [h0, mul_zero]
    rw [hmul_eq]
    have hid : (phiPlain (d + 1) K).comp (phiPlainInv (d + 1) K) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext; intro i
      exact (phiPlainEquiv (d + 1) K).apply_symm_apply (MvPolynomial.X i)
    rw [hid]
    ext r c
    change (MvPolynomial.monomial c.1 (1 : K)).coeff r.1 = (1 : Matrix V V K) r c
    rw [MvPolynomial.coeff_monomial, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : c.1 ≠ r.1 := fun h => hrc (Subtype.ext h.symm)
      rw [ite_eq_right hne, ite_eq_right hrc]
  have hjac := jacobi_nullity_rank M MInv hLM hRM Dset Hset Tset Tcset
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
    (by ext x; simp [Dset, Hset]; omega)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
    (by ext x; simp [Tset, Tcset]; omega)
  let eD : Dset ≃ blockDomExp (d + 1) J s k := {
    toFun := fun x => ⟨x.1.1, mem_blockDomExp.mpr
      ⟨mem_homogExp.mp (Finset.mem_filter.mp x.1.2).1, (Finset.mem_filter.mp x.1.2).2,
        (Finset.mem_filter.mp x.2).2⟩⟩
    invFun := fun x => ⟨⟨x.1, Finset.mem_filter.mpr
      ⟨mem_homogExp.mpr (mem_blockDomExp.mp x.2).1, (mem_blockDomExp.mp x.2).2.1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_blockDomExp.mp x.2).2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let eT : Tset ≃ blockTargExp (d + 1) m J s k := {
    toFun := fun x => ⟨x.1.1, mem_blockTargExp.mpr
      ⟨mem_homogExp.mp (Finset.mem_filter.mp x.1.2).1, (Finset.mem_filter.mp x.1.2).2,
        (Finset.mem_filter.mp x.2).2⟩⟩
    invFun := fun x => ⟨⟨x.1, Finset.mem_filter.mpr
      ⟨mem_homogExp.mpr (mem_blockTargExp.mp x.2).1, (mem_blockTargExp.mp x.2).2.1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_blockTargExp.mp x.2).2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let eH : Hset ≃ hSet d J s := {
    toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp x.1.2).1, (Finset.mem_filter.mp x.2).2⟩⟩
    invFun := fun x => ⟨⟨x.1, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp x.2).1, le_trans (Nat.sub_le J k) (le_of_lt (Finset.mem_filter.mp x.2).2)⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let eTc : Tcset ≃ tcSet d m J s k := {
    toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp x.1.2).1, (Finset.mem_filter.mp x.1.2).2, (Finset.mem_filter.mp x.2).2⟩⟩
    invFun := fun x => ⟨⟨x.1, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2.1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hrA : (M.submatrix (fun t : Tset => t.1) (fun c : Dset => c.1)).rank =
      (phiBlockMat d m J s k K).rank := by
    have hsub : M.submatrix (fun t : Tset => t.1) (fun c : Dset => c.1) =
        (phiBlockMat d m J s k K).submatrix eT eD := by ext t c; rfl
    rw [hsub, matrix_rank_submatrix_equiv eT eD]
  have hrB : (MInv.submatrix (fun h : Hset => h.1) (fun c : Tcset => c.1)).rank =
      (algMat (phiPlainInv (d + 1) K) (hSet d J s) (tcSet d m J s k)).rank := by
    have hsub : MInv.submatrix (fun h : Hset => h.1) (fun c : Tcset => c.1) =
        (algMat (phiPlainInv (d + 1) K) (hSet d J s) (tcSet d m J s k)).submatrix eH eTc := by
      ext h c; rfl
    rw [hsub, matrix_rank_submatrix_equiv eH eTc]
  have hHcard : Hset.card = (hSet d J s).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr eH
  have hTcard : Tset.card = (blockTargExp (d + 1) m J s k).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr eT
  rw [hrA, hrB, hHcard, hTcard] at hjac
  exact hjac

/-- Middle conjugation `mapACycInv ∘ phiPlainInv ∘ mapB`. -/
private def midOmega (d : ℕ) (K : Type*) [CommRing K] :
    ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  (mapACycInv d K).comp ((phiPlainInv (d + 1) K).comp (mapB d K))

/-- Step 2a of Region III: Conjugating `phiPlainInv` to `midOmega` preserves rank on `(hSet, tcSet)`. -/
private theorem regionIII_conj_step1 (d m J s k : ℕ) (K : Type*) [Field K] :
    (algMat (midOmega d K) (hSet d J s) (tcSet d m J s k)).rank =
      (algMat (phiPlainInv (d + 1) K) (hSet d J s) (tcSet d m J s k)).rank := by
  exact algMat_rank_eq_of_conj (mapACycInv d K) (mapACyc d K) (phiPlainInv (d + 1) K)
    (mapB d K) (mapBInv d K) (hSet d J s) (tcSet d m J s k)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (mapACyc_comp_mapACycInv d K)
    (mapB_comp_mapBInv d K)
    (fun e e' h => (mapACycInv_grade_jetIdx d K e e' h).1)
    (fun e e' h => (phiPlainInv_grade_jetIdx (d + 1) K e e' h).1)
    (fun e e' h => (mapB_grade_jetIdx_e0 d K e e' h).1)
    (fun e e' h => (mapBInv_grade_jetIdx_e0 d K e e' h).1)
    (fun e he hnot r hr => by
      by_contra hnz
      have hj := (mapACycInv_grade_jetIdx d K e r hnz).2
      have hrJ := (Finset.mem_filter.mp hr).2
      have heJ : jetIdx e ≤ J := by
        by_contra h; exact hnot (Finset.mem_filter.mpr ⟨he, by omega⟩)
      omega)
    (fun e he hnot r hr => by
      by_contra hnz
      have hj := (mapACyc_grade_jetIdx d K e r hnz).2
      have hrJ := (Finset.mem_filter.mp hr).2
      have heJ : jetIdx e ≤ J := by
        by_contra h; exact hnot (Finset.mem_filter.mpr ⟨he, by omega⟩)
      omega)
    (fun c hc e' hnz => by
      obtain ⟨hg, hj, he0⟩ := mapB_grade_jetIdx_e0 d K c e' hnz
      obtain ⟨hcs, hlo, htm⟩ := Finset.mem_filter.mp hc
      rw [← he0] at htm
      exact Finset.mem_filter.mpr ⟨mem_homogExp.mpr (hg.trans (mem_homogExp.mp hcs)),
        le_trans hlo hj, by omega⟩)
    (fun c hc e' hnz => by
      obtain ⟨hg, hj, he0⟩ := mapBInv_grade_jetIdx_e0 d K c e' hnz
      obtain ⟨hcs, hlo, htm⟩ := Finset.mem_filter.mp hc
      rw [← he0] at htm
      exact Finset.mem_filter.mpr ⟨mem_homogExp.mpr (hg.trans (mem_homogExp.mp hcs)),
        le_trans hlo hj, by omega⟩)

/-- Helper: diagonal `flip0` action on a monomial is `(-1)^(e 0) • monomial e 1`. -/
private theorem flip0_monomial_pow (d : ℕ) (K : Type*) [CommRing K] (e : Fin (d + 2) →₀ ℕ) :
    flip0 d K (MvPolynomial.monomial e (1 : K)) =
      MvPolynomial.monomial e ((-1 : K) ^ (e 0)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ]
  have h0 : flip0 d K (MvPolynomial.X 0) = -MvPolynomial.X 0 := by simp [flip0]
  have hs (j : Fin (d + 1)) : flip0 d K (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
    simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]
  rw [map_pow, h0]
  simp_rw [map_pow, hs]
  rw [neg_eq_neg_one_mul, mul_pow,
    show (-1 : ScalarPoly (d + 1) K) ^ e 0 = MvPolynomial.C ((-1 : K) ^ e 0) by simp,
    mul_assoc]
  conv_rhs =>
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ]

/-- Helper: coefficient of `flip0 P` is `(-1)^(e 0) * P.coeff e`. -/
private theorem flip0_coeff (d : ℕ) (K : Type*) [CommRing K]
    (P : ScalarPoly (d + 1) K) (e : Fin (d + 2) →₀ ℕ) :
    (flip0 d K P).coeff e = (-1 : K) ^ (e 0) * P.coeff e := by
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  have hterm (a : Fin (d + 2) →₀ ℕ) :
      (flip0 d K (MvPolynomial.monomial a (P.coeff a))).coeff e =
        if a = e then (-1 : K) ^ (e 0) * P.coeff e else 0 := by
    have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, flip0_monomial_pow, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · rw [mul_zero]
  simp_rw [hterm]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro a _ hae; simp [hae]
    · intro h; exact absurd he h
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, mul_zero]
    intro a ha; exact ite_eq_right (fun h : a = e => he (h ▸ ha))

/-- Step 2 of Region III: Conjugating `phiPlainInv` to `omegaCyc` preserves rank on `(hSet, tcSet)`. -/
private theorem regionIII_conj_eq (d m J s k : ℕ) (K : Type*) [Field K] :
    (algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k)).rank =
      (algMat (phiPlainInv (d + 1) K) (hSet d J s) (tcSet d m J s k)).rank := by
  rw [← regionIII_conj_step1 d m J s k K]
  let DL : Matrix (hSet d J s) (hSet d J s) K :=
    Matrix.diagonal fun r => (-1 : K) ^ (r.1 0)
  let DR : Matrix (tcSet d m J s k) (tcSet d m J s k) K :=
    Matrix.diagonal fun c => (-1 : K) ^ (c.1 0)
  have hmat :
      algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k) =
        DL * algMat (midOmega d K) (hSet d J s) (tcSet d m J s k) * DR := by
    ext r c
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    unfold algMat omegaCyc midOmega
    simp only [AlgHom.comp_apply]
    rw [flip0_coeff, flip0_monomial_pow]
    have hm : MvPolynomial.monomial c.1 ((-1 : K) ^ (c.1 0)) =
        ((-1 : K) ^ (c.1 0)) • MvPolynomial.monomial c.1 (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, map_smul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
    ring
  have hDL2 : DL * DL = 1 := by
    ext i j; simp only [DL, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_pow]; simp
    · simp [h]
  have hDR2 : DR * DR = 1 := by
    ext i j; simp only [DR, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_pow]; simp
    · simp [h]
  have hle1 : (algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k)).rank ≤
      (algMat (midOmega d K) (hSet d J s) (tcSet d m J s k)).rank := by
    rw [hmat]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle2 : (algMat (midOmega d K) (hSet d J s) (tcSet d m J s k)).rank ≤
      (algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k)).rank := by
    have hinv : algMat (midOmega d K) (hSet d J s) (tcSet d m J s k) =
        DL * algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k) * DR := by
      rw [hmat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDL2, Matrix.one_mul,
        Matrix.mul_assoc, hDR2, Matrix.mul_one]
    rw [hinv]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle1 hle2

/-- Step 3 of Region III: Exact bijection identifying `omegaCyc` with `PeelCore.kroneckerPascalMat`. -/
private theorem regionIII_omega_rank_eq (d m J s k : ℕ) (K : Type*) [Field K] :
    (hSet d J s).card = (regionIII_H (d + 1) J s).card ∧
      (algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k)).rank =
        (kroneckerPascalMat K (regionIII_H (d + 1) J s) (regionIII_Tc d m J s k)).rank := by
  let toHVec (e : Fin (d + 2) →₀ ℕ) : Fin (d + 1) → ℕ := fun j => e j.castSucc
  let ofHVec (u : Fin (d + 1) → ℕ) : Fin (d + 2) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.snoc u (s - vecW u))
  have hgr_split (e : Fin (d + 2) →₀ ℕ) :
      vecW (toHVec e) + e (Fin.last (d + 1)) = grade e := by
    unfold grade vecW toHVec; exact (Fin.sum_univ_castSucc e).symm
  have hjetIdx_add_vecU (e : Fin (d + 2) →₀ ℕ) (hs : grade e = s) :
      jetIdx e + vecU (toHVec e) = (d + 1) * s := by
    have hgr : vecW (toHVec e) + e (Fin.last (d + 1)) = s := (hgr_split e).trans hs
    unfold jetIdx vecU toHVec
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have hpair :
        (∑ j : Fin (d + 1), j.castSucc.val * e j.castSucc) +
          (∑ j : Fin (d + 1), (d + 1 - j.val) * e j.castSucc) =
        (d + 1) * ∑ j : Fin (d + 1), e j.castSucc := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.isLt
      have hadd : j.val + (d + 1 - j.val) = d + 1 := by omega
      simp only [Fin.val_castSucc]
      rw [← Nat.add_mul, hadd]
    have hmul : (d + 1) * vecW (toHVec e) + (d + 1) * e (Fin.last (d + 1)) = (d + 1) * s := by
      rw [← Nat.mul_add, hgr]
    unfold vecW toHVec at hmul
    omega
  let eH_vec : hSet d J s ≃ regionIII_H (d + 1) J s := {
    toFun := fun x => ⟨toHVec x.1, by
      obtain ⟨hxs, hxJ⟩ := Finset.mem_filter.mp x.2
      have hs := mem_homogExp.mp hxs
      have hsum := hjetIdx_add_vecU x.1 hs
      have hsp := hgr_split x.1
      have hw : vecW (toHVec x.1) ≤ s := by omega
      have hJD : J < (d + 1) * s := by omega
      unfold regionIII_H
      rw [ite_eq_left hJD, mem_peelH]
      exact ⟨hw, by omega⟩⟩
    invFun := fun u => ⟨ofHVec u.1, by
      let u0 : Fin (d + 1) → ℕ := u.1
      have hu : u0 ∈ regionIII_H (d + 1) J s := u.2
      unfold regionIII_H at hu
      have hJD : J < (d + 1) * s := by
        by_contra h; rw [ite_eq_right h] at hu; exact (Finset.notMem_empty _ hu).elim
      rw [ite_eq_left hJD, mem_peelH] at hu
      have hgr : grade (ofHVec u0) = s := by
        unfold grade ofHVec
        rw [Fin.sum_univ_castSucc]
        have h1 : (∑ i : Fin (d + 1),
            (Finsupp.equivFunOnFinite.symm (Fin.snoc u0 (s - vecW u0))) i.castSucc) = vecW u0 := by
          unfold vecW; refine Finset.sum_congr rfl fun j _ => by simp
        have h2 : (Finsupp.equivFunOnFinite.symm (Fin.snoc u0 (s - vecW u0))) (Fin.last (d + 1)) =
            s - vecW u0 := by simp
        rw [h1, h2]; omega
      have hto : toHVec (ofHVec u0) = u0 := by
        funext j; simp [toHVec, ofHVec]
      have hsum := hjetIdx_add_vecU (ofHVec u0) hgr
      rw [hto] at hsum
      change ofHVec u0 ∈ hSet d J s
      exact Finset.mem_filter.mpr ⟨mem_homogExp.mpr hgr, by omega⟩⟩
    left_inv := fun x => by
      ext i
      have hs := mem_homogExp.mp (Finset.mem_filter.mp x.2).1
      have hsp := hgr_split x.1
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change (Finsupp.equivFunOnFinite.symm (Fin.snoc (toHVec x.1) (s - vecW (toHVec x.1))))
          (Fin.last (d + 1)) = x.1 (Fin.last (d + 1))
        simp; omega
      · simp [ofHVec, toHVec]
    right_inv := fun u => by ext j; simp [toHVec, ofHVec]
  }
  let toTcVec (e' : Fin (d + 2) →₀ ℕ) : Fin (d + 1) → ℕ :=
    Fin.cons (e' 0) (fun r : Fin d => e' r.succ.succ)
  let ofTcVec (v : Fin (d + 1) → ℕ) : Fin (d + 2) →₀ ℕ :=
    mkExpTail (v 0) (s - vecW v) (Fin.tail v)
  have hjetIdx_tc (e' : Fin (d + 2) →₀ ℕ) (hs : grade e' = s) :
      jetIdx e' + e' 0 = s + vecV (Fin.tail (toTcVec e')) := by
    have hgr := grade_eq_add_tailWeight e'
    have hji := jetIdx_eq_add_tailIdx e'
    have htail : Fin.tail (toTcVec e') = expTail e' := by funext r; simp [toTcVec, expTail]
    rw [htail]
    have hsplit : tailIdx (expTail e') = vecV (expTail e') + tailWeight (expTail e') := by
      unfold tailIdx vecV tailWeight
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    omega
  let eTc_vec : tcSet d m J s k ≃ regionIII_Tc d m J s k := {
    toFun := fun x => ⟨toTcVec x.1, by
      obtain ⟨hxs, hlo, htm⟩ := Finset.mem_filter.mp x.2
      have hs := mem_homogExp.mp hxs
      have hji := hjetIdx_tc x.1 hs
      have hw : vecW (toTcVec x.1) ≤ s := by
        have hgr := grade_eq_add_tailWeight x.1
        have hwt : vecW (toTcVec x.1) = x.1 0 + tailWeight (expTail x.1) := by
          unfold vecW toTcVec tailWeight expTail
          rw [Fin.sum_univ_succ]; simp
        omega
      unfold regionIII_Tc
      rw [Finset.mem_filter]
      have hv0 : toTcVec x.1 0 = x.1 0 := rfl
      have hmul2 : (d + 2) * x.1 0 = (d + 1) * x.1 0 + x.1 0 := by ring
      refine ⟨mem_boundedBox_of_vecW_le hw, hw, ?_, ?_⟩
      · rw [hv0]; omega
      · rw [hv0]; omega⟩
    invFun := fun v => ⟨ofTcVec v.1, by
      have hv : v.1 ∈ regionIII_Tc d m J s k := v.2
      unfold regionIII_Tc at hv
      obtain ⟨_, hw, htm, hlo⟩ := Finset.mem_filter.mp hv
      have hw_split : vecW v.1 = v.1 0 + tailWeight (Fin.tail v.1) := by
        unfold vecW tailWeight; rw [Fin.sum_univ_succ]; rfl
      have hgr : grade (ofTcVec v.1) = s := by
        unfold ofTcVec
        rw [grade_eq_add_tailWeight, mkExpTail_zero, mkExpTail_one, expTail_mkExpTail]
        omega
      have hto : toTcVec (ofTcVec v.1) = v.1 := by
        funext i
        refine Fin.cases ?_ (fun r => ?_) i
        · simp [toTcVec, ofTcVec, mkExpTail_zero]
        · simp only [toTcVec, Fin.cons_succ]
          exact congrFun (expTail_mkExpTail (v.1 0) (s - vecW v.1) (Fin.tail v.1)) r
      have hji := hjetIdx_tc (ofTcVec v.1) hgr
      rw [hto] at hji
      have he0 : ofTcVec v.1 0 = v.1 0 := mkExpTail_zero _ _ _
      rw [he0] at hji
      have hmul2 : (d + 2) * v.1 0 = (d + 1) * v.1 0 + v.1 0 := by ring
      refine Finset.mem_filter.mpr ⟨mem_homogExp.mpr hgr, by omega, ?_⟩
      rw [he0]; omega⟩
    left_inv := fun x => by
      have hs := mem_homogExp.mp (Finset.mem_filter.mp x.2).1
      have hgr := grade_eq_add_tailWeight x.1
      have hw : vecW (toTcVec x.1) = x.1 0 + tailWeight (expTail x.1) := by
        unfold vecW toTcVec tailWeight expTail; rw [Fin.sum_univ_succ]; simp
      have htail : Fin.tail (toTcVec x.1) = expTail x.1 := by funext r; simp [toTcVec, expTail]
      have hv0 : toTcVec x.1 0 = x.1 0 := rfl
      have hsub : s - vecW (toTcVec x.1) = x.1 1 := by omega
      ext i
      change mkExpTail (toTcVec x.1 0) (s - vecW (toTcVec x.1)) (Fin.tail (toTcVec x.1)) i = x.1 i
      rw [hv0, hsub, htail, mkExpTail_eta]
    right_inv := fun v => by
      ext i
      refine Fin.cases ?_ (fun r => ?_) i
      · simp [toTcVec, ofTcVec, mkExpTail_zero]
      · simp only [toTcVec, Fin.cons_succ]
        exact congrFun (expTail_mkExpTail (v.1 0) (s - vecW v.1) (Fin.tail v.1)) r
  }
  refine ⟨by simpa only [Fintype.card_coe] using Fintype.card_congr eH_vec, ?_⟩
  let rowSgn (u : regionIII_H (d + 1) J s) : K := (-1 : K) ^ (∑ r : Fin d, u.1 r.succ)
  have hsub : algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k) =
      (Matrix.of fun u v =>
        rowSgn u * kroneckerPascalMat K (regionIII_H (d + 1) J s) (regionIII_Tc d m J s k) u v *
          (1 : K)).submatrix eH_vec eTc_vec := by
    ext e e'
    have he := mem_homogExp.mp (Finset.mem_filter.mp e.2).1
    have he' := mem_homogExp.mp (Finset.mem_filter.mp e'.2).1
    change (omegaCyc d K (MvPolynomial.monomial e'.1 (1 : K))).coeff e.1 = _
    rw [omegaCyc_coeff_eq K e.1 e'.1 he he']
    simp only [Matrix.submatrix_apply, Matrix.of_apply, mul_one, rowSgn, kroneckerPascalMat]
    rfl
  rw [hsub, matrix_rank_submatrix_equiv eH_vec eTc_vec]
  exact matrix_rank_diag_scale
    (kroneckerPascalMat K (regionIII_H (d + 1) J s) (regionIII_Tc d m J s k))
    rowSgn (fun _ => (1 : K))
    (fun u => pow_ne_zero _ (by norm_num)) (fun _ => one_ne_zero)

/-- **Exact Region-III Jacobi Duality Identity (`regionIII_jacobi_dual_eq`):**
Over EVERY field `K` and ALL `d, m, J, s, k`:
`(phiBlockMat d m J s k K).rank + (regionIII_H (d + 1) J s).card = (blockTargExp (d + 1) m J s k).card + (kroneckerPascalMat K (regionIII_H (d + 1) J s) (regionIII_Tc d m J s k)).rank`. -/
theorem regionIII_jacobi_dual_eq (d m J s k : ℕ) (K : Type*) [Field K] :
    (phiBlockMat d m J s k K).rank + (regionIII_H (d + 1) J s).card =
      (blockTargExp (d + 1) m J s k).card +
        (kroneckerPascalMat K (regionIII_H (d + 1) J s) (regionIII_Tc d m J s k)).rank := by
  have hjac := regionIII_jacobi_eq d m J s k K
  have hconj := regionIII_conj_eq d m J s k K
  obtain ⟨hHcard, hrk⟩ := regionIII_omega_rank_eq d m J s k K
  rw [← hconj, hrk, hHcard] at hjac
  exact hjac

/-- **Theorem 2.2 + `PeelCore` (`regionIII_rank_ge`):**
Over EVERY field `K`, for ALL `d, m, J, s, k` in Region III (`k < J ∧ m ≤ s + k`),
`(blockTargExp (d + 1) m J s k).card - peelDefect0 (d + 1) m J s k ≤ (phiBlockMat d m J s k K).rank`. -/
theorem regionIII_rank_ge (d m J s k : ℕ) (K : Type*) [Field K]
    (hreg : m ≤ s + k) (hk : k < J) :
    (blockTargExp (d + 1) m J s k).card - peelDefect0 (d + 1) m J s k ≤
      (phiBlockMat d m J s k K).rank := by
  have hjac := regionIII_jacobi_dual_eq d m J s k K
  have hpeel := regionIII_dual_rank_ge d m J s k K hreg hk
  omega

/-! ### 6. Master Theorem: Global `peelLB` Contact Rank Lower Bound -/

/-- Per-block characteristic-free Kronecker-Pascal peeling rank lower bound. -/
def peelBlockLB (D m J s k : ℕ) : ℕ :=
  if J ≤ k ∨ s + k < m then
    blockB0 D m J s k
  else
    (blockTargExp D m J s k).card - peelDefect0 D m J s k

/-- Global characteristic-free Kronecker-Pascal peeling rank lower bound `peelLB(D, m, B, J)`. -/
def peelLB (D m B J : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s), peelBlockLB D m J s k

/-- Every `(s, k)` Euler block satisfies `peelBlockLB (d + 1) m J s k ≤ (blockMat d m J s k K).rank`. -/
theorem peelBlockLB_le_blockMat_rank (d m J s k : ℕ) (K : Type*) [Field K] :
    peelBlockLB (d + 1) m J s k ≤ (blockMat d m J s k K).rank := by
  rw [blockMat_rank_eq_phiBlockMat]
  unfold peelBlockLB
  split_ifs with hreg
  · exact regionI_II_rank_ge d m J s k K hreg
  · push Not at hreg
    exact regionIII_rank_ge d m J s k K hreg.2 hreg.1

/-- Lift a block vector `v : blockDomExp (d + 1) J s k → K` to a `JetPoly (d + 1) K`. -/
private def blockPoly (d J s k : ℕ) {K : Type*} [Field K]
    (v : blockDomExp (d + 1) J s k → K) : JetPoly (d + 1) K :=
  ∑ e : blockDomExp (d + 1) J s k,
    (v e) • jetMon K e.1 (jetIdx e.1 + k - J)

private theorem blockPoly_mem_box {d B J s k : ℕ} {K : Type*} [Field K]
    (hs : s ≤ B) (v : blockDomExp (d + 1) J s k → K) :
    blockPoly d J s k v ∈ BoxSpace (d + 1) B J K := by
  unfold blockPoly
  apply Submodule.sum_mem; intro e _
  apply Submodule.smul_mem
  obtain ⟨hgs, _, hJle⟩ := mem_blockDomExp.mp e.2
  intro e0 he0
  have heq : e0 = e.1 := by
    by_contra hne
    have h0 : (jetMon K e.1 (jetIdx e.1 + k - J)).coeff e0 = 0 := by
      unfold jetMon; rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
    exact (MvPolynomial.mem_support_iff.mp he0) h0
  subst heq
  exact ⟨hgs.le.trans hs, hJle⟩

private theorem blockPoly_jetCoeff_other {d m J s k s' k' : ℕ} {K : Type*} [Field K]
    (hne : (s', k') ≠ (s, k)) (v : blockDomExp (d + 1) J s' k' → K)
    (e' : blockTargExp (d + 1) m J s k) :
    jetCoeff (originContact (d + 1) m K (blockPoly d J s' k' v))
      e'.1 (jetIdx e'.1 + k - J) = 0 := by
  unfold blockPoly
  rw [map_sum]
  unfold jetCoeff
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [map_smul]
  change jetCoeff (v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k' - J)))
    e'.1 (jetIdx e'.1 + k - J) = 0
  rw [jetCoeff_smul]
  suffices hz : jetCoeff (originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k' - J)))
      e'.1 (jetIdx e'.1 + k - J) = 0 by rw [hz, mul_zero]
  by_contra hnz
  rw [originContact_apply, jetCoeff_truncContact] at hnz
  split_ifs at hnz with hlt
  · obtain ⟨hgr, heul, _⟩ := backShift_tail_le e.1 (jetIdx e.1 + k' - J)
      e'.1 (jetIdx e'.1 + k - J) hnz
    obtain ⟨hDs, hDlo, _⟩ := mem_blockDomExp.mp e.2
    obtain ⟨hTs, hTlo, _⟩ := mem_blockTargExp.mp e'.2
    exact hne (Prod.ext (by omega) (by omega))
  · exact hnz rfl

private theorem blockPoly_jetCoeff_self {d m J s k : ℕ} {K : Type*} [Field K]
    (v : blockDomExp (d + 1) J s k → K) (e' : blockTargExp (d + 1) m J s k) :
    jetCoeff (originContact (d + 1) m K (blockPoly d J s k v))
      e'.1 (jetIdx e'.1 + k - J) =
    (blockMat d m J s k K).mulVec v e' := by
  unfold blockPoly
  rw [map_sum, Matrix.mulVec, dotProduct]
  unfold jetCoeff
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul]
  change jetCoeff (v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J)))
    e'.1 (jetIdx e'.1 + k - J) = blockMat d m J s k K e' e * v e
  rw [jetCoeff_smul, mul_comm]; rfl

private theorem li_of_fintype_sub {ι K V : Type*} [Fintype ι] [Field K]
    [AddCommGroup V] [Module K V] {S : Submodule K V}
    {v : ι → S} (h : ∀ c : ι → K, (∑ x : ι, c x • (v x : V)) = 0 → ∀ x, c x = 0) :
    LinearIndependent K v :=
  ((Fintype.linearIndependent_iff (R := K)).mpr h).of_comp S.subtype

/-- Helper: linearly independent columns across disjoint `(s, k)` blocks lift to linearly
independent images in `range (originContact|_Box)`. -/
private theorem block_cols_linearIndependent (d m B J : ℕ) (K : Type*) [Field K]
    (Blocks : Finset (ℕ × ℕ)) (hB : ∀ b ∈ Blocks, b.1 ≤ B)
    (rk : Blocks → ℕ)
    (cols : (b : Blocks) → Fin (rk b) → (blockDomExp (d + 1) J b.1.1 b.1.2 → K))
    (hcols : ∀ b : Blocks,
      LinearIndependent K (fun i : Fin (rk b) => (blockMat d m J b.1.1 b.1.2 K).mulVec (cols b i))) :
    ∃ vec : (Σ b : Blocks, Fin (rk b)) →
        LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K)),
      LinearIndependent K vec := by
  let vec (x : Σ b : Blocks, Fin (rk b)) :
      LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K)) :=
    ⟨originContact (d + 1) m K (blockPoly d J x.1.1.1 x.1.1.2 (cols x.1 x.2)),
      ⟨⟨blockPoly d J x.1.1.1 x.1.1.2 (cols x.1 x.2),
        blockPoly_mem_box (hB x.1.1 x.1.2) (cols x.1 x.2)⟩, rfl⟩⟩
  refine ⟨vec, li_of_fintype_sub ?_⟩
  intro c hval0 ⟨b, i⟩
  have hcomb : (∑ j : Fin (rk b), c ⟨b, j⟩ •
      (blockMat d m J b.1.1 b.1.2 K).mulVec (cols b j)) = 0 := by
    funext e'
    rw [Finset.sum_apply, Pi.zero_apply]
    have hcoord : jetCoeff (∑ x : Σ b : Blocks, Fin (rk b), c x • (vec x).1)
        e'.1 (jetIdx e'.1 + b.1.2 - J) = 0 := by
      rw [hval0, jetCoeff_zero]
    have hsum_c :
        jetCoeff (∑ x : Σ b : Blocks, Fin (rk b), c x • (vec x).1)
          e'.1 (jetIdx e'.1 + b.1.2 - J) =
        ∑ x : Σ b : Blocks, Fin (rk b),
          c x * jetCoeff (vec x).1 e'.1 (jetIdx e'.1 + b.1.2 - J) := by
      unfold jetCoeff
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun x _ => jetCoeff_smul _ _ _ _
    rw [hsum_c, Fintype.sum_sigma, Finset.sum_eq_single b] at hcoord
    · rw [← hcoord]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, blockPoly_jetCoeff_self]
    · intro b' _ hbne
      exact Finset.sum_eq_zero fun j _ => by
        have hpair : (b'.1.1, b'.1.2) ≠ (b.1.1, b.1.2) := fun h =>
          hbne (Subtype.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
        rw [show (vec ⟨b', j⟩).1 = originContact (d + 1) m K (blockPoly d J b'.1.1 b'.1.2 (cols b' j)) from rfl,
          blockPoly_jetCoeff_other hpair, mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  exact (Fintype.linearIndependent_iff.mp (hcols b)) (fun j => c ⟨b, j⟩) hcomb i

/-- Global origin-contact rank lower bound `peelLB (d + 1) m B J ≤ finrank(range(originContact|_Box))`. -/
theorem originContact_finrank_ge_peelLB (d m B J : ℕ) (K : Type*) [Field K] :
    peelLB (d + 1) m B J ≤
      Module.finrank K
        (LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K))) := by
  classical
  let R := LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K))
  let Blocks : Finset (ℕ × ℕ) :=
    (Finset.range (B + 1)).biUnion fun s =>
      (Finset.range (m + J - s)).image fun k => (s, k)
  have hBlocks_le : ∀ b ∈ Blocks, b.1 ≤ B := by
    intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨s, hs, hk⟩
    rcases Finset.mem_image.mp hk with ⟨k, _, heq⟩
    have := congrArg Prod.fst heq; dsimp only at this; rw [← this]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  let rk (b : Blocks) : ℕ := (blockMat d m J b.1.1 b.1.2 K).rank
  have hcol (b : Blocks) :
      ∃ cols : Fin (rk b) → (blockDomExp (d + 1) J b.1.1 b.1.2 → K),
        LinearIndependent K (fun i : Fin (rk b) => (blockMat d m J b.1.1 b.1.2 K).mulVec (cols i)) := by
    let M := blockMat d m J b.1.1 b.1.2 K
    let bRng : Module.Basis (Fin M.rank) K (LinearMap.range M.mulVecLin) :=
      Module.finBasis K (LinearMap.range M.mulVecLin)
    have hpre : ∀ i : Fin M.rank, ∃ v : blockDomExp (d + 1) J b.1.1 b.1.2 → K,
        M.mulVec v = (bRng i).1 := fun i => (bRng i).2
    choose cols hcols using hpre
    refine ⟨cols, ?_⟩
    have hli : LinearIndependent K (fun i : Fin M.rank => bRng i) := bRng.linearIndependent
    have hli_val : LinearIndependent K (fun i : Fin M.rank => (bRng i).1) :=
      hli.map' (LinearMap.range M.mulVecLin).subtype (Submodule.ker_subtype _)
    simpa only [← hcols] using hli_val
  choose cols hcols using hcol
  obtain ⟨vec, hlin⟩ := block_cols_linearIndependent d m B J K Blocks hBlocks_le rk cols hcols
  let Idx := Σ b : Blocks, Fin (rk b)
  -- Establish `Module.Finite K R` via the finite block-target cover.
  have hfinR : Module.Finite K R := by
    let BigTarg : Submodule K (JetPoly (d + 1) K) :=
      ⨆ s ∈ Finset.range (B + 1),
        ⨆ k ∈ Finset.range (m + J - s),
          BlockTargSub (d + 1) m J s k K
    have hfg_finset : ∀ (S : Finset ℕ) (F : ℕ → Submodule K (JetPoly (d + 1) K)),
        (∀ i ∈ S, (F i).FG) → (⨆ i ∈ S, F i).FG := by
      intro S F hF
      induction S using Finset.induction_on with
      | empty => simp only [Finset.notMem_empty, iSup_false, iSup_bot]; exact Submodule.fg_bot
      | insert a S ha ih =>
        have hsup : (⨆ i ∈ insert a S, F i) = F a ⊔ (⨆ i ∈ S, F i) := by
          simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
        rw [hsup]
        exact Submodule.FG.sup (hF a (Finset.mem_insert_self a S))
          (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hBig_fin : Module.Finite K BigTarg :=
      Module.Finite.iff_fg.mpr <|
        hfg_finset (Finset.range (B + 1)) _ fun s _ =>
          hfg_finset (Finset.range (m + J - s)) _ fun k _ =>
            Submodule.fg_span ((blockTargExp (d + 1) m J s k).finite_toSet.image _)
    have hR_le : R ≤ BigTarg := by
      rintro _ ⟨⟨P, hP⟩, rfl⟩
      change originContact (d + 1) m K P ∈ BigTarg
      have hdecomp : P = ∑ e ∈ P.support, ∑ u ∈ (P.coeff e).support,
          (jetCoeff P e u) • jetMon K e u := by
        conv_lhs => rw [P.as_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        conv_lhs => rw [(P.coeff e).as_sum_support]
        rw [map_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold jetMon jetCoeff
        ext e0
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs with hde
        · rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
        · simp
      rw [hdecomp, map_sum]
      apply Submodule.sum_mem; intro e he
      rw [map_sum]
      apply Submodule.sum_mem; intro u _
      rw [map_smul]; apply Submodule.smul_mem
      obtain ⟨hB, hJ⟩ := hP e he
      let s := grade e
      let k := u + J - jetIdx e
      by_cases hk : k < m + J - s
      · refine Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hB)) ?_)
        refine Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr hk) ?_)
        let Q := originContact (d + 1) m K (jetMon K e u)
        have hQ : Q = ∑ e' ∈ Q.support, ∑ u' ∈ (Q.coeff e').support,
            (jetCoeff Q e' u') • jetMon K e' u' := by
          conv_lhs => rw [Q.as_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_
          conv_lhs => rw [(Q.coeff e').as_sum_support]
          rw [map_sum]
          refine Finset.sum_congr rfl fun u' _ => ?_
          unfold jetMon jetCoeff
          ext e0
          rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          split_ifs with hde
          · rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
          · simp
        change Q ∈ BlockTargSub (d + 1) m J s k K
        rw [hQ]
        apply Submodule.sum_mem; intro e' _
        apply Submodule.sum_mem; intro u' hu'
        apply Submodule.smul_mem
        have hnz : jetCoeff Q e' u' ≠ 0 := Polynomial.mem_support_iff.mp hu'
        have htr := jetCoeff_truncContact (D := d + 1) (m := m)
          (backShiftMap (d + 1) K (jetMon K e u)) e' u'
        change jetCoeff Q e' u' = _ at htr
        have hlt : u' + (d + 1 + 1) * e' 0 < m := by
          by_contra hge; rw [ite_eq_right hge] at htr; exact hnz htr
        rw [ite_eq_left hlt] at htr
        rw [htr] at hnz
        obtain ⟨hg', heu', _⟩ := backShift_tail_le e u e' u' hnz
        have hu'_eq : u' = jetIdx e' + k - J := by omega
        have he'_mem : e' ∈ blockTargExp (d + 1) m J s k :=
          mem_blockTargExp.mpr ⟨hg', by omega, by omega⟩
        rw [hu'_eq]
        exact Submodule.subset_span ⟨e', he'_mem, rfl⟩
      · have hzero : originContact (d + 1) m K (jetMon K e u) = 0 := by
          ext e' u'
          change jetCoeff (originContact (d + 1) m K (jetMon K e u)) e' u' = 0
          rw [originContact_apply, jetCoeff_truncContact]
          split_ifs with hlt
          · by_contra hnz
            obtain ⟨hg', heu', _⟩ := backShift_tail_le e u e' u' hnz
            have h1 := grade_eq_add_jdiff e'
            have h2 := jdiff_le_jetIdx e'
            have h3 : e' 0 ≤ (d + 1 + 1) * e' 0 := Nat.le_mul_of_pos_left _ (by omega)
            omega
          · rfl
        rw [hzero]; exact Submodule.zero_mem _
    have : IsNoetherian K BigTarg := isNoetherian_of_isNoetherianRing_of_finite K BigTarg
    exact Module.Finite.of_injective (Submodule.inclusion hR_le) (Submodule.inclusion_injective hR_le)
  have hcard_le := hlin.fintype_card_le_finrank
  have hcard_eq : Fintype.card Idx =
      ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s),
        (blockMat d m J s k K).rank := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, rk]
    rw [Finset.sum_coe_sort Blocks (fun p => (blockMat d m J p.1 p.2 K).rank)]
    dsimp only [Blocks]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_image]
      intro k1 _ k2 _ h; exact (Prod.mk.inj h).2
    · intro s1 _ s2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨k2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hcard_eq] at hcard_le
  refine le_trans ?_ hcard_le
  unfold peelLB
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun k _ => ?_
  exact peelBlockLB_le_blockMat_rank d m J s k K

/-- **Global Characteristic-Free Kronecker-Pascal Peeling Contact Rank Theorem
(`localContact_finrank_ge_peelLB`):**
Valid at ANY evaluation point `(x, r) : K × K`, ANY order `D = d + 1 ≥ 1`, ANY `m, B, J`,
and ANY field `K` of ANY characteristic (including `ZMod 2` and `KoalaBear`), with ZERO
hex receipts, ZERO `native_decide`, ZERO `set_option`, and ZERO `sorry`! -/
theorem localContact_finrank_ge_peelLB (d m B J : ℕ) {K : Type*} [Field K] (x r : K) :
    peelLB (d + 1) m B J ≤
      Module.finrank K
        (LinearMap.range ((localContact (d + 1) m x r).domRestrict (BoxSpace (d + 1) B J K))) := by
  rw [localContact_range_eq_originContact]
  exact originContact_finrank_ge_peelLB d m B J K

end

end ProximityPrize.SubmissionLower.PeelRankLB
