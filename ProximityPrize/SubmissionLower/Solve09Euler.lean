import ProximityPrize.SubmissionLower.Solve09Jet
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! Scalar reduction and the triangular kernel of the order two block.
Only the upper estimate is needed for the contact codimension. -/
set_option maxHeartbeats 1200000

namespace Koala6979.Solve09
open Polynomial MvPolynomial Matrix Finset
open Koala6979.Solve09.Euler
open scoped BigOperators
noncomputable section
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
    obtain ⟨_, heul, _⟩ := shift_grades e.1 u e'.1 v hnz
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

/-- Non-deprecated coefficient-of-sum helper for `MvPolynomial`. -/
private theorem mv_coeff_add {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  Finsupp.add_apply _ _ _

/-! ### 1. General Unitriangular Kernel Rank Upper Bound & Global Block Upper Bound -/

/-- **Unitriangular Kernel Rank Upper Bound (`matrix_rank_le_card_sub_of_unitriangular_ker`):**
If `S ⊆ C` indexes kernel vectors `v : S → (C → K)` of `M : Matrix R C K` that are strictly
triangular with respect to `key : C → α` (`v c c ≠ 0` and every other nonzero coordinate `c'`
satisfies `key c' < key c`), then `v` is linearly independent in `ker(M.mulVecLin)` and
`M.rank + S.card ≤ Fintype.card C` over EVERY field `K`. -/
theorem matrix_rank_le_card_sub_of_unitriangular_ker
    {R C α K : Type*} [Fintype R] [Fintype C] [DecidableEq C] [LinearOrder α] [Field K]
    (M : Matrix R C K) (S : Finset C) (key : C → α)
    (v : S → (C → K))
    (hker : ∀ c : S, M.mulVec (v c) = 0)
    (hdiag : ∀ c : S, v c c.1 ≠ 0)
    (hsupp : ∀ (c : S) (c' : C), v c c' ≠ 0 → c' = c.1 ∨ key c' < key c.1) :
    M.rank + S.card ≤ Fintype.card C := by
  classical
  let w : S → LinearMap.ker M.mulVecLin := fun c => ⟨v c, by
    rw [LinearMap.mem_ker]; exact hker c⟩
  have hli : LinearIndependent K w := by
    refine ((Fintype.linearIndependent_iff (R := K)).mpr ?_).of_comp
      (LinearMap.ker M.mulVecLin).subtype
    intro coeff hsum
    by_contra hne
    push Not at hne
    obtain ⟨c0, hc0⟩ := hne
    let Tnz : Finset S := Finset.univ.filter fun c : S => coeff c ≠ 0
    have hTne : Tnz.Nonempty := ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ c0, hc0⟩⟩
    obtain ⟨cm, hcmT, hcmMax⟩ := Finset.exists_max_image Tnz (fun c : S => key c.1) hTne
    have hcm_nz : coeff cm ≠ 0 := (Finset.mem_filter.mp hcmT).2
    have hev := congrFun hsum cm.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Function.comp_apply, Submodule.coe_subtype] at hev
    dsimp only [w] at hev
    have hzero_other : ∀ c : S, c ≠ cm → coeff c * v c cm.1 = 0 := by
      intro c hcne
      by_cases hcc : coeff c = 0
      · rw [hcc, zero_mul]
      · have hcT : c ∈ Tnz := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcc⟩
        have hkle : key c.1 ≤ key cm.1 := hcmMax c hcT
        have hv0 : v c cm.1 = 0 := by
          by_contra hvnz
          rcases hsupp c cm.1 hvnz with heq | hlt
          · exact hcne (Subtype.ext heq.symm)
          · exact not_lt_of_ge hkle hlt
        rw [hv0, mul_zero]
    rw [Finset.sum_eq_single cm (fun c _ hc => hzero_other c hc)
      (fun h => (h (Finset.mem_univ cm)).elim)] at hev
    exact mul_ne_zero hcm_nz (hdiag cm) hev
  have hcard_le : Fintype.card S ≤ Module.finrank K (LinearMap.ker M.mulVecLin) :=
    hli.fintype_card_le_finrank
  have hrk_nul := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrk_nul
  have hS : Fintype.card S = S.card := Fintype.card_coe S
  change Module.finrank K (LinearMap.range M.mulVecLin) + S.card ≤ Fintype.card C
  omega

/-- Helper: `finrank` of a finite supremum of finite-dimensional submodules is at most the sum
of their `finrank`s. -/
private theorem finrank_biSup_le_sum {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Finset ι) (F : ι → Submodule K V) (hfin : ∀ i ∈ S, Module.Finite K (F i)) :
    Module.Finite K (⨆ i ∈ S, F i : Submodule K V) ∧
      Module.finrank K (⨆ i ∈ S, F i : Submodule K V) ≤
        ∑ i ∈ S, Module.finrank K (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), F i : Submodule K V) = ⊥ := by simp
    rw [hbot, Finset.sum_empty]
    exact ⟨inferInstance, by simp⟩
  | insert a S ha ih =>
    have hfinA : Module.Finite K (F a) := hfin a (Finset.mem_insert_self a S)
    obtain ⟨hfinS, hleS⟩ := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
    have hsup : (⨆ i ∈ insert a S, F i : Submodule K V) = F a ⊔ (⨆ i ∈ S, F i) := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hsup, Finset.sum_insert ha]
    have hfinSup : Module.Finite K (F a ⊔ (⨆ i ∈ S, F i) : Submodule K V) :=
      Module.Finite.iff_fg.mpr (Submodule.FG.sup (Module.Finite.iff_fg.mp hfinA)
        (Module.Finite.iff_fg.mp hfinS))
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F a) (⨆ i ∈ S, F i)
    exact ⟨hfinSup, by omega⟩

/-- **Global Euler-Block Rank Upper Bound (`originContact_finrank_le_sum_blockMat_rank`):**
For EVERY jet order `D = d + 1 ≥ 1`, EVERY `m, B, J`, and EVERY field `K`, the global contact
rank on `BoxSpace (d + 1) B J K` is at most the sum of its `(s, k)` Euler-block ranks. -/
theorem originContact_finrank_le_sum_blockMat_rank (d m B J : ℕ) (K : Type*) [Field K] :
    Module.finrank K
        (LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K))) ≤
      ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s),
        (blockMat d m J s k K).rank := by
  classical
  let R := LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K))
  let Blocks : Finset (ℕ × ℕ) :=
    (Finset.range (B + 1)).biUnion fun s =>
      (Finset.range (m + J - s)).image fun k => (s, k)
  let bLin (b : ℕ × ℕ) : (blockDomExp (d + 1) J b.1 b.2 → K) →ₗ[K] JetPoly (d + 1) K :=
    { toFun := fun v =>
        ∑ e : blockDomExp (d + 1) J b.1 b.2,
          v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + b.2 - J))
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let F (b : ℕ × ℕ) : Submodule K (JetPoly (d + 1) K) := LinearMap.range (bLin b)
  -- For each block `b = (s, k)`, `finrank (F b) ≤ (blockMat d m J s k K).rank`.
  have hFb_le : ∀ b : ℕ × ℕ,
      Module.Finite K (F b) ∧ Module.finrank K (F b) ≤ (blockMat d m J b.1 b.2 K).rank := by
    intro b
    let s := b.1
    let k := b.2
    have hfinF : Module.Finite K (F b) := LinearMap.finiteDimensional_range (bLin b)
    -- Define the target-coordinate evaluation map `evalT : JetPoly → (blockTargExp → K)`.
    let evalT : JetPoly (d + 1) K →ₗ[K] (blockTargExp (d + 1) m J s k → K) :=
      { toFun := fun Q e' => jetCoeff Q e'.1 (jetIdx e'.1 + k - J)
        map_add' := fun Q1 Q2 => by
          funext e'; simp only [Pi.add_apply, jetCoeff, mv_coeff_add, Polynomial.coeff_add]
        map_smul' := fun c Q => by
          funext e'; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, jetCoeff_smul] }
    have hcomp : evalT.comp (bLin b) = (blockMat d m J s k K).mulVecLin := by
      apply LinearMap.ext; intro v; funext e'
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        bLin, evalT, LinearMap.coe_mk, AddHom.coe_mk]
      unfold jetCoeff
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun e _ => ?_
      change jetCoeff (v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J)))
        e'.1 (jetIdx e'.1 + k - J) = blockMat d m J s k K e' e * v e
      rw [jetCoeff_smul, mul_comm]; rfl
    have hinj : Function.Injective (evalT.domRestrict (F b)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨Q, ⟨v, rfl⟩⟩ hQ
      apply Subtype.ext
      change bLin b v = 0
      ext e' u'
      change jetCoeff (bLin b v) e' u' = 0
      have hev : ∀ x : blockTargExp (d + 1) m J s k,
          jetCoeff (bLin b v) x.1 (jetIdx x.1 + k - J) = 0 := fun x => congrFun hQ x
      by_cases hmem : e' ∈ blockTargExp (d + 1) m J s k ∧ u' = jetIdx e' + k - J
      · rw [hmem.2]; exact hev ⟨e', hmem.1⟩
      · unfold bLin
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        unfold jetCoeff
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun e _ => ?_
        change jetCoeff (v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J))) e' u' = 0
        rw [jetCoeff_smul]
        suffices hz : jetCoeff (originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J))) e' u' = 0 by
          rw [hz, mul_zero]
        by_contra hnz
        rw [originContact_apply, jetCoeff_truncContact] at hnz
        split_ifs at hnz with hlt
        · obtain ⟨hg', heul, _⟩ := shift_grades e.1 (jetIdx e.1 + k - J) e' u' hnz
          obtain ⟨hgs, hlo, _⟩ := mem_blockDomExp.mp e.2
          have hu'_eq : u' = jetIdx e' + k - J := by omega
          have he'_mem : e' ∈ blockTargExp (d + 1) m J s k :=
            mem_blockTargExp.mpr ⟨hg'.trans hgs, by omega, by omega⟩
          exact hmem ⟨he'_mem, hu'_eq⟩
        · exact hnz rfl
    have hrange_le :
        LinearMap.range (evalT.domRestrict (F b)) ≤
          LinearMap.range (blockMat d m J s k K).mulVecLin := by
      rintro _ ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩
      exact ⟨v, congrFun (congrArg DFunLike.coe hcomp.symm) v⟩
    have h1 : Module.finrank K (F b) =
        Module.finrank K (LinearMap.range (evalT.domRestrict (F b))) :=
      (LinearEquiv.ofInjective _ hinj).finrank_eq
    have h2 : Module.finrank K (LinearMap.range (evalT.domRestrict (F b))) ≤
        (blockMat d m J s k K).rank :=
      Submodule.finrank_mono hrange_le
    exact ⟨hfinF, h1 ▸ h2⟩
  -- Containment `R ≤ ⨆ b ∈ Blocks, F b`.
  have hR_le : R ≤ ⨆ b ∈ Blocks, F b := by
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    change originContact (d + 1) m K P ∈ ⨆ b ∈ Blocks, F b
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
    · have hb_mem : (s, k) ∈ Blocks := by
        dsimp only [Blocks]
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le hB),
          Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩
      refine Submodule.mem_iSup_of_mem (s, k) (Submodule.mem_iSup_of_mem hb_mem ?_)
      have he_dom : e ∈ blockDomExp (d + 1) J s k :=
        mem_blockDomExp.mpr ⟨rfl, by dsimp only [k]; omega, hJ⟩
      let eD : blockDomExp (d + 1) J s k := ⟨e, he_dom⟩
      refine ⟨fun x => if x = eD then 1 else 0, ?_⟩
      dsimp only [bLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single eD]
      · rw [ite_eq_left rfl, one_smul]
        have hu_eq : jetIdx e + k - J = u := by dsimp only [k]; omega
        rw [show eD.1 = e from rfl, hu_eq]
      · intro x _ hx; rw [ite_eq_right hx, zero_smul]
      · intro h; exact absurd (Finset.mem_univ eD) h
    · have hzero : originContact (d + 1) m K (jetMon K e u) = 0 := by
        ext e' u'
        change jetCoeff (originContact (d + 1) m K (jetMon K e u)) e' u' = 0
        rw [originContact_apply, jetCoeff_truncContact]
        split_ifs with hlt
        · by_contra hnz
          obtain ⟨hg', heu', _⟩ := shift_grades e u e' u' hnz
          have h1 := grade_eq_add_jdiff e'
          have h2 := jdiff_le_jetIdx e'
          have h3 : e' 0 ≤ (d + 1 + 1) * e' 0 := Nat.le_mul_of_pos_left _ (by omega)
          dsimp only [s, k] at hk; omega
        · rfl
      rw [hzero]; exact Submodule.zero_mem _
  obtain ⟨hfinSup, hleSup⟩ := finrank_biSup_le_sum Blocks F (fun b _ => (hFb_le b).1)
  have h1 : Module.finrank K R ≤ Module.finrank K (⨆ b ∈ Blocks, F b : Submodule K (JetPoly (d + 1) K)) :=
    Submodule.finrank_mono hR_le
  have h2 : ∑ b ∈ Blocks, Module.finrank K (F b) ≤
      ∑ b ∈ Blocks, (blockMat d m J b.1 b.2 K).rank :=
    Finset.sum_le_sum fun b _ => (hFb_le b).2
  have hsum_eq :
      ∑ b ∈ Blocks, (blockMat d m J b.1 b.2 K).rank =
      ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s),
        (blockMat d m J s k K).rank := by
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
  exact (h1.trans hleSup).trans (h2.trans_eq hsum_eq)

/-- Local contact rank at any `(x, r) : K × K` is at most the sum of the Euler-block ranks. -/
theorem localContact_finrank_le_sum_blockMat_rank (d m B J : ℕ) {K : Type*} [Field K] (x r : K) :
    Module.finrank K
        (LinearMap.range ((localContact (d + 1) m x r).domRestrict (BoxSpace (d + 1) B J K))) ≤
      ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s),
        (blockMat d m J s k K).rank := by
  rw [localContact_range_eq_originContact]
  exact originContact_finrank_le_sum_blockMat_rank d m B J K

/-- Additive monomial order `(e_0, -e_1, e_2)` on `Fin 3 →₀ ℕ` (via `Prod.Lex`). -/
def domKey2 (e : Fin 3 →₀ ℕ) : ℕ ×ₗ ℤ ×ₗ ℕ :=
  toLex (e 0, toLex (-(e 1 : ℤ), e 2))

private theorem domKey2_lt_iff (a b : Fin 3 →₀ ℕ) :
    domKey2 a < domKey2 b ↔
      a 0 < b 0 ∨ (a 0 = b 0 ∧ b 1 < a 1) ∨ (a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 < b 2) := by
  simp only [domKey2, Prod.Lex.lt_iff, ofLex_toLex, neg_lt_neg_iff, neg_inj, Nat.cast_lt,
    Nat.cast_inj]
  tauto

private theorem domKey2_add_lt_add_left (a b c : Fin 3 →₀ ℕ) (h : domKey2 a < domKey2 b) :
    domKey2 (c + a) < domKey2 (c + b) := by
  rw [domKey2_lt_iff] at h ⊢
  simp only [Finsupp.add_apply]; omega

private theorem domKey2_add_lt_add_right (a b c : Fin 3 →₀ ℕ) (h : domKey2 a < domKey2 b) :
    domKey2 (a + c) < domKey2 (b + c) := by
  rw [domKey2_lt_iff] at h ⊢
  simp only [Finsupp.add_apply]; omega

/-- The 6 explicit primal `Z`-polynomial factors for `D = 2` Region III (all with lead coeff `+1`
under `domKey2`). -/
def d2FacL0 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 0
def d2FacL1 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 0 - MvPolynomial.X 1
def d2FacL2 (K : Type*) [CommRing K] : ScalarPoly 2 K :=
  MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2
def d2FacY1 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 1
def d2FacY2 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 2
def d2FacQ2 (K : Type*) [CommRing K] : ScalarPoly 2 K :=
  MvPolynomial.X 0 * (MvPolynomial.X 2 - MvPolynomial.X 1) + MvPolynomial.X 1 ^ 2

private def IsMonicDom2 {K : Type*} [CommRing K] (P : ScalarPoly 2 K) (e : Fin 3 →₀ ℕ) : Prop :=
  P.coeff e = 1 ∧ ∀ w : Fin 3 →₀ ℕ, P.coeff w ≠ 0 → w = e ∨ domKey2 w < domKey2 e

private theorem isMonicDom2_one (K : Type*) [CommRing K] :
    IsMonicDom2 (1 : ScalarPoly 2 K) 0 := by
  refine ⟨by simp, fun w hw => ?_⟩
  rw [MvPolynomial.coeff_one] at hw
  split_ifs at hw with h
  · exact Or.inl h.symm
  · exact absurd rfl hw

private theorem isMonicDom2_mul {K : Type*} [CommRing K]
    {P Q : ScalarPoly 2 K} {e1 e2 : Fin 3 →₀ ℕ}
    (hP : IsMonicDom2 P e1) (hQ : IsMonicDom2 Q e2) :
    IsMonicDom2 (P * Q) (e1 + e2) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (e1, e2)]
    · rw [hP.1, hQ.1, mul_one]
    · intro x hx hne
      have hsum : x.1 + x.2 = e1 + e2 := Finset.mem_antidiagonal.mp hx
      by_cases h1 : P.coeff x.1 = 0
      · rw [h1, zero_mul]
      · by_cases h2 : Q.coeff x.2 = 0
        · rw [h2, mul_zero]
        · exfalso
          rcases hP.2 x.1 h1 with hx1 | hx1
          · rcases hQ.2 x.2 h2 with hx2 | hx2
            · exact hne (Prod.ext hx1 hx2)
            · have hlt := domKey2_add_lt_add_left x.2 e2 e1 hx2
              have h1' : e1 + x.2 = e1 + e2 := calc
                e1 + x.2 = x.1 + x.2 := by rw [hx1]
                _ = e1 + e2 := hsum
              rw [h1'] at hlt
              exact lt_irrefl _ hlt
          · rcases hQ.2 x.2 h2 with hx2 | hx2
            · have hlt := domKey2_add_lt_add_right x.1 e1 e2 hx1
              have h1' : x.1 + e2 = e1 + e2 := calc
                x.1 + e2 = x.1 + x.2 := by rw [hx2]
                _ = e1 + e2 := hsum
              rw [h1'] at hlt
              exact lt_irrefl _ hlt
            · have hlt1 := domKey2_add_lt_add_right x.1 e1 x.2 hx1
              have hlt2 := domKey2_add_lt_add_left x.2 e2 e1 hx2
              have hlt := hlt1.trans hlt2
              rw [hsum] at hlt
              exact lt_irrefl _ hlt
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : (e1, e2).1 + (e1, e2).2 = e1 + e2)) h
  · intro w hw
    rw [MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    rcases hP.2 x.1 (left_ne_zero_of_mul hxne) with hx1 | hx1
    · rcases hQ.2 x.2 (right_ne_zero_of_mul hxne) with hx2 | hx2
      · exact Or.inl (by rw [← hsum, hx1, hx2])
      · exact Or.inr (by rw [← hsum, hx1]; exact domKey2_add_lt_add_left x.2 e2 e1 hx2)
    · rcases hQ.2 x.2 (right_ne_zero_of_mul hxne) with hx2 | hx2
      · exact Or.inr (by rw [← hsum, hx2]; exact domKey2_add_lt_add_right x.1 e1 e2 hx1)
      · exact Or.inr (by
          rw [← hsum]
          exact (domKey2_add_lt_add_right x.1 e1 x.2 hx1).trans
            (domKey2_add_lt_add_left x.2 e2 e1 hx2))

private theorem isMonicDom2_pow {K : Type*} [CommRing K]
    {P : ScalarPoly 2 K} {e : Fin 3 →₀ ℕ} (hP : IsMonicDom2 P e) (n : ℕ) :
    IsMonicDom2 (P ^ n) (n • e) := by
  induction n with
  | zero => simpa using isMonicDom2_one K
  | succ n ih =>
    rw [pow_succ, add_smul, one_smul]
    exact isMonicDom2_mul ih hP

/-- Multiplicative invariant for primal `D = 2` polynomials:
homogeneous of grade `g`, `jetIdx ∈ [jmin, jmax]`, and `phiPlain 2 K P` has every monomial
with `tord = 3*w_0 + jetIdx w ≥ tmin`. -/
private def D2Inv {K : Type*} [CommRing K] (P : ScalarPoly 2 K) (g jmin jmax tmin : ℕ) : Prop :=
  (∀ w : Fin 3 →₀ ℕ, P.coeff w ≠ 0 →
    grade w = g ∧ jmin ≤ jetIdx w ∧ jetIdx w ≤ jmax) ∧
  (∀ w : Fin 3 →₀ ℕ, (phiPlain 2 K P).coeff w ≠ 0 → tmin ≤ 3 * w 0 + jetIdx w)

private theorem d2Inv_one (K : Type*) [CommRing K] :
    D2Inv (1 : ScalarPoly 2 K) 0 0 0 0 := by
  refine ⟨fun w hw => ?_, fun _ _ => Nat.zero_le _⟩
  rw [MvPolynomial.coeff_one] at hw
  split_ifs at hw with h
  · subst h; simp [grade_zero, jetIdx_zero]
  · exact absurd rfl hw

private theorem d2Inv_mul {K : Type*} [CommRing K] {P Q : ScalarPoly 2 K}
    {g1 j1 J1 t1 g2 j2 J2 t2 : ℕ}
    (hP : D2Inv P g1 j1 J1 t1) (hQ : D2Inv Q g2 j2 J2 t2) :
    D2Inv (P * Q) (g1 + g2) (j1 + j2) (J1 + J2) (t1 + t2) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ : ∃ x ∈ Finset.antidiagonal w, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hw (Finset.sum_eq_zero fun x hx => h x hx)
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    have h1 := hP.1 x.1 (left_ne_zero_of_mul hxne)
    have h2 := hQ.1 x.2 (right_ne_zero_of_mul hxne)
    rw [← hsum, grade_add, jetIdx_add]; omega
  · rw [map_mul, MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ :
        ∃ x ∈ Finset.antidiagonal w,
          (phiPlain 2 K P).coeff x.1 * (phiPlain 2 K Q).coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hw (Finset.sum_eq_zero fun x hx => h x hx)
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    have h1 := hP.2 x.1 (left_ne_zero_of_mul hxne)
    have h2 := hQ.2 x.2 (right_ne_zero_of_mul hxne)
    rw [← hsum, jetIdx_add, Finsupp.add_apply]; omega

private theorem d2Inv_pow {K : Type*} [CommRing K] {P : ScalarPoly 2 K}
    {g j J t : ℕ} (hP : D2Inv P g j J t) (n : ℕ) :
    D2Inv (P ^ n) (n * g) (n * j) (n * J) (n * t) := by
  induction n with
  | zero => simpa using d2Inv_one K
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    exact d2Inv_mul ih hP

private def d2e0 : Fin 3 →₀ ℕ := Finsupp.single 0 1
private def d2e1 : Fin 3 →₀ ℕ := Finsupp.single 1 1
private def d2e2 : Fin 3 →₀ ℕ := Finsupp.single 2 1

private theorem phiPlain2_X0 (K : Type*) [CommRing K] :
    phiPlain 2 K (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by
  simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_zero, Fin.sum_univ_two, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  ring

private theorem phiPlain2_X1 (K : Type*) [CommRing K] :
    phiPlain 2 K (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  change phiPlain 2 K (MvPolynomial.X (0 : Fin 2).succ) = MvPolynomial.X (0 : Fin 2).succ
  simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_succ]

private theorem phiPlain2_X2 (K : Type*) [CommRing K] :
    phiPlain 2 K (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  change phiPlain 2 K (MvPolynomial.X (1 : Fin 2).succ) = MvPolynomial.X (1 : Fin 2).succ
  simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_succ]

private theorem coeff_X3_eq {K : Type*} [CommRing K] (i : Fin 3) (w : Fin 3 →₀ ℕ) :
    (MvPolynomial.X i : ScalarPoly 2 K).coeff w = if Finsupp.single i 1 = w then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]

private theorem grade_single3 (i : Fin 3) : grade (Finsupp.single i 1) = 1 := by
  fin_cases i <;> simp [grade]

private theorem jetIdx_single3 (i : Fin 3) : jetIdx (Finsupp.single i 1) = i.val := by
  fin_cases i <;> simp [jetIdx, Fin.sum_univ_three]

private theorem d2FacL0_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacL0 K) d2e0 ∧ D2Inv (d2FacL0 K) 1 0 0 1 := by
  refine ⟨⟨by simp [d2FacL0, d2e0], fun w hw => ?_⟩, ?_, ?_⟩
  · unfold d2FacL0 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · exact Or.inl h.symm
    · exact absurd rfl hw
  · intro w hw; unfold d2FacL0 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [grade_single3, jetIdx_single3]
    · exact absurd rfl hw
  · intro w hw
    unfold d2FacL0 at hw
    rw [phiPlain2_X0, mv_coeff_add, mv_coeff_add,
      coeff_X3_eq, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [jetIdx_single3]
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · subst h1; simp [jetIdx_single3]
      · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
        · subst h2; simp [jetIdx_single3]
        · simp [h0, h1, h2] at hw

private theorem d2FacL1_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacL1 K) d2e0 ∧ D2Inv (d2FacL1 K) 1 0 1 2 := by
  have hphi : phiPlain 2 K (d2FacL1 K) = MvPolynomial.X 0 + MvPolynomial.X 2 := by
    simp only [d2FacL1, map_sub, phiPlain2_X0, phiPlain2_X1]; ring
  refine ⟨⟨?_, fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacL1 d2e0
    rw [MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp at this),
      sub_zero]
  · unfold d2FacL1 at hw
    rw [MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · exact Or.inl h0.symm
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · right; subst h1; rw [domKey2_lt_iff]; simp [d2e0]
      · simp [h0, h1] at hw
  · unfold d2FacL1 at hw
    rw [MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [grade_single3, jetIdx_single3]
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · subst h1; simp [grade_single3, jetIdx_single3]
      · simp [h0, h1] at hw
  · rw [hphi, mv_coeff_add, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [jetIdx_single3]
    · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
      · subst h2; simp [jetIdx_single3]
      · simp [h0, h2] at hw

private theorem d2FacL2_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacL2 K) d2e0 ∧ D2Inv (d2FacL2 K) 1 0 2 3 := by
  have hphi : phiPlain 2 K (d2FacL2 K) = MvPolynomial.X 0 := by
    simp only [d2FacL2, map_sub, phiPlain2_X0, phiPlain2_X1, phiPlain2_X2]; ring
  refine ⟨⟨?_, fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacL2 d2e0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, coeff_X3_eq]
    have h01 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single (0 : Fin 3) 1 := fun h => by
      have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    have h02 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single (0 : Fin 3) 1 := fun h => by
      have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    rw [ite_eq_left rfl, ite_eq_right h01, ite_eq_right h02]
    ring
  · unfold d2FacL2 at hw
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · exact Or.inl h0.symm
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · right; subst h1; rw [domKey2_lt_iff]; simp [d2e0]
      · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
        · right; subst h2; rw [domKey2_lt_iff]; simp [d2e0]
        · simp [h0, h1, h2] at hw
  · unfold d2FacL2 at hw
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [grade_single3, jetIdx_single3]
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · subst h1; simp [grade_single3, jetIdx_single3]
      · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
        · subst h2; simp [grade_single3, jetIdx_single3]
        · simp [h0, h1, h2] at hw
  · rw [hphi, coeff_X3_eq] at hw
    split_ifs at hw with h0
    · subst h0; simp [jetIdx_single3]
    · exact absurd rfl hw

private theorem d2FacY1_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacY1 K) d2e1 ∧ D2Inv (d2FacY1 K) 1 1 1 1 := by
  refine ⟨⟨by simp [d2FacY1, d2e1], fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacY1 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · exact Or.inl h.symm
    · exact absurd rfl hw
  · unfold d2FacY1 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [grade_single3, jetIdx_single3]
    · exact absurd rfl hw
  · unfold d2FacY1 at hw; rw [phiPlain2_X1, coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [jetIdx_single3]
    · exact absurd rfl hw

private theorem d2FacY2_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacY2 K) d2e2 ∧ D2Inv (d2FacY2 K) 1 2 2 2 := by
  refine ⟨⟨by simp [d2FacY2, d2e2], fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacY2 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · exact Or.inl h.symm
    · exact absurd rfl hw
  · unfold d2FacY2 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [grade_single3, jetIdx_single3]
    · exact absurd rfl hw
  · unfold d2FacY2 at hw; rw [phiPlain2_X2, coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [jetIdx_single3]
    · exact absurd rfl hw

private theorem d2FacQ2_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacQ2 K) (d2e0 + d2e2) ∧ D2Inv (d2FacQ2 K) 2 1 2 4 := by
  have hQ : d2FacQ2 K =
      MvPolynomial.monomial (d2e0 + d2e2) 1 -
      MvPolynomial.monomial (d2e0 + d2e1) 1 +
      MvPolynomial.monomial (d2e1 + d2e1) 1 := by
    unfold d2FacQ2
    rw [mul_sub, sq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X]
    simp only [d2e0, d2e1, d2e2, MvPolynomial.monomial_mul_monomial, one_mul]
  have hphi : phiPlain 2 K (d2FacQ2 K) =
      MvPolynomial.monomial (d2e0 + d2e2) 1 -
      MvPolynomial.monomial (d2e0 + d2e1) 1 +
      MvPolynomial.monomial (d2e2 + d2e2) 1 := by
    have h1 : phiPlain 2 K (d2FacQ2 K) =
        MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 2 * MvPolynomial.X 2 := by
      simp only [d2FacQ2, map_add, map_sub, map_mul, map_pow, phiPlain2_X0, phiPlain2_X1,
        phiPlain2_X2]; ring
    rw [h1, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X]
    simp only [d2e0, d2e1, d2e2, MvPolynomial.monomial_mul_monomial, one_mul]
  refine ⟨⟨?_, fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hQ, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 2; simp [d2e0, d2e1, d2e2] at this),
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp [d2e0, d2e1, d2e2] at this)]
    ring
  · rw [hQ, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hw
    by_cases h1 : d2e0 + d2e2 = w
    · exact Or.inl h1.symm
    · by_cases h2 : d2e0 + d2e1 = w
      · right; subst h2; rw [domKey2_lt_iff]; simp [d2e0, d2e1, d2e2]
      · by_cases h3 : d2e1 + d2e1 = w
        · right; subst h3; rw [domKey2_lt_iff]; simp [d2e0, d2e1, d2e2]
        · simp [h1, h2, h3] at hw
  · rw [hQ, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hw
    by_cases h1 : d2e0 + d2e2 = w
    · subst h1; simp [d2e0, d2e2, grade_add, jetIdx_add, grade_single3, jetIdx_single3]
    · by_cases h2 : d2e0 + d2e1 = w
      · subst h2; simp [d2e0, d2e1, grade_add, jetIdx_add, grade_single3, jetIdx_single3]
      · by_cases h3 : d2e1 + d2e1 = w
        · subst h3; simp [d2e1, grade_add, jetIdx_add, grade_single3, jetIdx_single3]
        · simp [h1, h2, h3] at hw
  · rw [hphi, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hw
    by_cases h1 : d2e0 + d2e2 = w
    · subst h1; simp [d2e0, d2e2, jetIdx_add, jetIdx_single3]
    · by_cases h2 : d2e0 + d2e1 = w
      · subst h2; simp [d2e0, d2e1, jetIdx_add, jetIdx_single3]
      · by_cases h3 : d2e2 + d2e2 = w
        · subst h3; simp [d2e2, jetIdx_add, jetIdx_single3]
        · simp [h1, h2, h3] at hw

/-- Exact closed-form `phiPlain 2` minimum `tord` achieved by the 6-factor primal polynomial at
`e ∈ blockDomExp 2 J s k`. -/
def valD2 (J k : ℕ) (e : Fin 3 →₀ ℕ) : ℕ :=
  let ji := jetIdx e
  min (ji + 3 * e 0)
    (min ((J + ji + 4 * e 0) / 2)
      (min (J + e 0 + e 2) (ji + e 0 + k)))

/-- Leading-monomial set of the 6-factor unitriangular kernel for `phiBlockMat 1 m J s k K`. -/
def leadSetD2 (m J s k : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (blockDomExp 2 J s k).filter fun e => m + J - k ≤ valD2 J k e

/-- Complement of `leadSetD2` inside `blockDomExp 2 J s k`. -/
def nonLeadSetD2 (m J s k : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (blockDomExp 2 J s k).filter fun e => valD2 J k e < m + J - k

/-- Unitriangular rank upper bound for `D = 2` Region III (`phiBlockMat 1 m J s k K`):
`rank_K(phiBlockMat 1 m J s k K) ≤ (nonLeadSetD2 m J s k).card` over EVERY field `K`. -/
theorem regionIII_D2_rank_le_nonLead (m J s k : ℕ) (K : Type*) [Field K] (hk : k ≤ J) :
    (phiBlockMat 1 m J s k K).rank ≤ (nonLeadSetD2 m J s k).card := by
  classical
  let S : Finset (blockDomExp 2 J s k) :=
    Finset.univ.filter fun e : blockDomExp 2 J s k => m + J - k ≤ valD2 J k e.1
  have hcard_sum : S.card + (nonLeadSetD2 m J s k).card = (blockDomExp 2 J s k).card := by
    have hS_eq : S.card = (leadSetD2 m J s k).card := by
      unfold leadSetD2
      refine Finset.card_bij (fun (e : blockDomExp 2 J s k) _ => e.1)
        (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ?_)
      have he' := Finset.mem_filter.mp he
      exact ⟨⟨e, he'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩, rfl⟩
    rw [hS_eq]
    unfold leadSetD2 nonLeadSetD2
    have h := Finset.card_filter_add_card_filter_not (s := blockDomExp 2 J s k)
      (p := fun e => m + J - k ≤ valD2 J k e)
    simpa only [not_le] using h
  -- For each `e ∈ blockDomExp 2 J s k`, pick optimal `a` for `Q2` and greedy `(n2, n1, n0)` for `L2, L1, L0`.
  let polyOf (e : blockDomExp 2 J s k) : ScalarPoly 2 K :=
    let e0 := e.1 0
    let e1 := e.1 1
    let e2 := e.1 2
    let ji := jetIdx e.1
    let dlo := ji - (J - k)
    let dhi := J - ji
    let Amax := min e0 (min e2 dlo)
    let a := if dhi ≤ 2 * e0 then min Amax ((2 * e0 - dhi) / 2) else 0
    let rem0 := e0 - a
    let rise := min (2 * rem0) dhi
    let n2 := rise / 2
    let n1 := rise % 2
    let n0 := rem0 - n2 - n1
    d2FacQ2 K ^ a * d2FacL2 K ^ n2 * d2FacL1 K ^ n1 * d2FacL0 K ^ n0 *
      d2FacY1 K ^ e1 * d2FacY2 K ^ (e2 - a)
  have hpoly_spec (e : blockDomExp 2 J s k) :
      IsMonicDom2 (polyOf e) e.1 ∧
      (∀ w : Fin 3 →₀ ℕ, (polyOf e).coeff w ≠ 0 → w ∈ blockDomExp 2 J s k) ∧
      (∀ w : Fin 3 →₀ ℕ, (phiPlain 2 K (polyOf e)).coeff w ≠ 0 →
        valD2 J k e.1 ≤ 3 * w 0 + jetIdx w) := by
    obtain ⟨hgs, hlo, hhi⟩ := mem_blockDomExp.mp e.2
    have hji_eq : jetIdx e.1 = e.1 1 + 2 * e.1 2 := by
      simp [jetIdx, Fin.sum_univ_three]
    have hgr_eq : grade e.1 = e.1 0 + e.1 1 + e.1 2 := by
      simp [grade, Fin.sum_univ_three]
    let e0 := e.1 0
    let e1 := e.1 1
    let e2 := e.1 2
    let ji := jetIdx e.1
    let dlo := ji - (J - k)
    let dhi := J - ji
    let Amax := min e0 (min e2 dlo)
    let a := if dhi ≤ 2 * e0 then min Amax ((2 * e0 - dhi) / 2) else 0
    let rem0 := e0 - a
    let rise := min (2 * rem0) dhi
    let n2 := rise / 2
    let n1 := rise % 2
    let n0 := rem0 - n2 - n1
    have ha_le : a ≤ e0 ∧ a ≤ e2 ∧ a ≤ dlo := by
      dsimp only [a, Amax]; split_ifs <;> omega
    have hrem : n2 + n1 + n0 = rem0 := by
      dsimp only [n0, n1, n2, rise]; omega
    have hlead_raw : IsMonicDom2 (polyOf e)
        (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) :=
      isMonicDom2_mul
        (isMonicDom2_mul
          (isMonicDom2_mul
            (isMonicDom2_mul
              (isMonicDom2_mul (isMonicDom2_pow (d2FacQ2_spec K).1 a)
                (isMonicDom2_pow (d2FacL2_spec K).1 n2))
              (isMonicDom2_pow (d2FacL1_spec K).1 n1))
            (isMonicDom2_pow (d2FacL0_spec K).1 n0))
          (isMonicDom2_pow (d2FacY1_spec K).1 e1))
        (isMonicDom2_pow (d2FacY2_spec K).1 (e2 - a))
    have he_eq :
        a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2 =
          e.1 := by
      ext i; fin_cases i
      · change (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) 0 = e.1 0
        simp [d2e0, d2e1, d2e2]
        dsimp only [e0, rem0] at hrem ha_le ⊢; omega
      · change (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) 1 = e.1 1
        simp [d2e0, d2e1, d2e2, e1]
      · change (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) 2 = e.1 2
        simp [d2e0, d2e1, d2e2]
        dsimp only [e2] at ha_le ⊢; omega
    rw [he_eq] at hlead_raw
    have hinv_raw :=
      d2Inv_mul
        (d2Inv_mul
          (d2Inv_mul
            (d2Inv_mul
              (d2Inv_mul (d2Inv_pow (d2FacQ2_spec K).2 a)
                (d2Inv_pow (d2FacL2_spec K).2 n2))
              (d2Inv_pow (d2FacL1_spec K).2 n1))
            (d2Inv_pow (d2FacL0_spec K).2 n0))
          (d2Inv_pow (d2FacY1_spec K).2 e1))
        (d2Inv_pow (d2FacY2_spec K).2 (e2 - a))
    have hval_bound :
        valD2 J k e.1 ≤ a * 4 + n2 * 3 + n1 * 2 + n0 * 1 + e1 * 1 + (e2 - a) * 2 := by
      have hlin : a * 4 + n2 * 3 + n1 * 2 + n0 * 1 + e1 * 1 + (e2 - a) * 2 =
          ji + e0 + a + rise := by
        have : 2 * n2 + n1 = rise := by dsimp only [n2, n1]; omega
        dsimp only [e0, e1, e2, ji, rem0] at hji_eq ha_le hrem this ⊢; omega
      rw [hlin]
      have hmin_ge :
          min (ji + 3 * e0) (min ((J + ji + 4 * e0) / 2) (min (J + e0 + e2) (ji + e0 + k))) ≤
            ji + e0 + a + rise := by
        dsimp only [a, Amax, rem0, rise, dlo, dhi, ji, e0, e2] at hlo hhi ⊢
        by_cases hcase : J - jetIdx e.1 ≤ 2 * e.1 0
        · rw [ite_eq_left hcase]
          by_cases hmin : min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) ≤
              (2 * e.1 0 - (J - jetIdx e.1)) / 2
          · rw [min_eq_left hmin]
            have hrise : min (2 * (e.1 0 - min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k)))))
                (J - jetIdx e.1) = J - jetIdx e.1 := by omega
            rw [hrise]
            have h1 : min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) = e.1 0 ∨
                min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) = e.1 2 ∨
                min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) = jetIdx e.1 - (J - k) := by omega
            rcases h1 with hm | hm | hm <;> rw [hm]
            · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
            · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by omega)))
            · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by omega)))
          · have hmin_eq : min (min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))))
                ((2 * e.1 0 - (J - jetIdx e.1)) / 2) = (2 * e.1 0 - (J - jetIdx e.1)) / 2 :=
              min_eq_right (by omega)
            rw [hmin_eq]
            have hrise2 : min (2 * (e.1 0 - (2 * e.1 0 - (J - jetIdx e.1)) / 2))
                (J - jetIdx e.1) = J - jetIdx e.1 := by omega
            rw [hrise2]
            exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
        · rw [ite_eq_right hcase]
          exact (min_le_left _ _).trans (by omega)
      exact hmin_ge
    refine ⟨hlead_raw, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨hgw, hjl, hjh⟩ := hinv_raw.1 w hw
      rw [mem_blockDomExp]
      have h2n : 2 * n2 + n1 = rise := by dsimp only [n2, n1]; omega
      dsimp only [e0, e1, e2, ji, dlo, dhi, rem0, rise] at hgs hlo hhi hji_eq hgr_eq ha_le hrem h2n hgw hjl hjh ⊢
      refine ⟨by omega, by omega, by omega⟩
    · exact hval_bound.trans (hinv_raw.2 w hw)
  let vec (e : S) : blockDomExp 2 J s k → K := fun w => (polyOf e.1).coeff w.1
  have hker : ∀ e : S, (phiBlockMat 1 m J s k K).mulVec (vec e) = 0 := by
    intro e
    funext w
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hphi_eq :
        ∑ x : blockDomExp 2 J s k, phiBlockMat 1 m J s k K w x * vec e x =
        (phiPlain 2 K (polyOf e.1)).coeff w.1 := by
      conv_rhs => rw [(polyOf e.1).as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      have hsub : (polyOf e.1).support ⊆ blockDomExp 2 J s k :=
        fun x hx => (hpoly_spec e.1).2.1 x (MvPolynomial.mem_support_iff.mp hx)
      rw [Finset.sum_subset hsub (fun x _ hx => by
        simp [MvPolynomial.notMem_support_iff.mp hx])]
      rw [← Finset.sum_coe_sort (blockDomExp 2 J s k)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsm : MvPolynomial.monomial x.1 ((polyOf e.1).coeff x.1) =
          (polyOf e.1).coeff x.1 • MvPolynomial.monomial x.1 (1 : K) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
      rfl
    rw [hphi_eq]
    by_contra hnz
    have hge := (hpoly_spec e.1).2.2 w.1 hnz
    have hval := (Finset.mem_filter.mp e.2).2
    obtain ⟨_, _, hm_lt⟩ := mem_blockTargExp.mp w.2
    omega
  have hdiag : ∀ e : S, vec e e.1 ≠ 0 := by
    intro e; dsimp only [vec]; rw [(hpoly_spec e.1).1.1]; exact one_ne_zero
  have hsupp_tri : ∀ (e : S) (w : blockDomExp 2 J s k), vec e w ≠ 0 →
      w = e.1 ∨ domKey2 w.1 < domKey2 e.1.1 := by
    intro e w hw
    rcases (hpoly_spec e.1).1.2 w.1 hw with heq | hlt
    · exact Or.inl (Subtype.ext heq)
    · exact Or.inr hlt
  have hmain := matrix_rank_le_card_sub_of_unitriangular_ker
    (phiBlockMat 1 m J s k K) S (fun w : blockDomExp 2 J s k => domKey2 w.1)
    vec hker hdiag hsupp_tri
  have hcardC : Fintype.card (blockDomExp (1 + 1) J s k) = (blockDomExp 2 J s k).card := by
    exact Fintype.card_coe (blockDomExp 2 J s k)
  rw [hcardC] at hmain
  omega

end
end Koala6979.Solve09

#print axioms Koala6979.Solve09.regionIII_D2_rank_le_nonLead
#print axioms Koala6979.Solve09.localContact_finrank_le_sum_blockMat_rank
