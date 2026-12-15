import ProximityPrize.SubmissionLower.ExactPeelRankD2
import ProximityPrize.SubmissionLower.Order2BankExists

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Order-2 Jet Physical Contact Rank Bridge via `ExactPeelRankD2` (`Order2PeelBridge.lean`)

Connects our characteristic-free `ExactPeelRankD2.localContact_D2_finrank_eq_peelLB` directly to
`Koala6971.Order2`'s physical contact and pole-cancellation framework (`Order2BankCore`,
`Order2NodeRank`, `Order2BankExists`), upgrading `nodeRank2 m B J` to the exact optimal rank
`peelLB 2 m B J` with zero hex receipts and zero `native_decide`:

1. **Seed-Slice Commutation (`seedSlice2_atPhysical2`):**
   Extracts the `u`-th seed coefficient slice `Source2 →ₗ[L] JetPoly 2 L` and proves exact
   commutation with `atPhysical2 x r` and `atPhysical 2 x r`.
2. **Sharp Single-Node & Global Physical Codimension (`single_node_codim_le2_peel`,
   `physical_codim_le2_peel`):**
   `finrank L (ambient2 h B J U W) ≤ Fintype.card I * (triangle U * peelLB 2 m B J) + finrank L (contacted2 h word m B J U W)`.
3. **Sharp Telescoping Bank Supply (`complete2_finrank_ge_peel`, `evaluated2_sum_ge_peel`):**
   Replaces `nodeRank2 m B J` by `peelLB 2 m B J` inside `Order2BankExists`.
4. **Fast Pure-Kernel Evaluator (`peelLB_2_eq_fast`) & Certified Ranks:**
   - `peelLB_60_82_23 : peelLB 2 60 82 23 = 199368`
   - `peelLB_78_107_29 : peelLB 2 78 107 29 = 520200` (vs PR #721's `nodeRank2 78 107 29 = 522112`).
-/

namespace Koala6974.Order2Peel

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly PoleData CRTLift nodeL)
open Koala6971.Order2
open ProximityPrize.SubmissionLower.SymbolicEulerRank
open ProximityPrize.SubmissionLower.PeelCore
open ProximityPrize.SubmissionLower.PeelRankLB
open ProximityPrize.SubmissionLower.ExactPeelRankD2
open scoped Polynomial BigOperators

noncomputable section

/-! ### 1. Seed-Coefficient Slicing `Source2 →ₗ[L] JetPoly 2 L` and Commutation -/

/-- Extract the coefficient of seed monomial `u : Fin 2 →₀ ℕ` from each `X`-coefficient of
`p : Polynomial SeedPoly`. -/
def polySeedSlice (u : Fin 2 →₀ ℕ) : Polynomial SeedPoly →ₗ[L] Polynomial L where
  toFun p := ∑ a ∈ p.support, Polynomial.monomial a ((p.coeff a).coeff u)
  map_add' p q := by
    classical
    ext a
    have hc (r : Polynomial SeedPoly) :
        (∑ k ∈ r.support, Polynomial.monomial k ((r.coeff k).coeff u)).coeff a =
          (r.coeff a).coeff u := by
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      by_cases ha : a ∈ r.support
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro h; exact absurd ha h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp ha]; simp
        · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb); simp [hba]
    change (∑ k ∈ (p + q).support, Polynomial.monomial k (((p + q).coeff k).coeff u)).coeff a =
      (∑ k ∈ p.support, Polynomial.monomial k ((p.coeff k).coeff u)).coeff a +
        (∑ k ∈ q.support, Polynomial.monomial k ((q.coeff k).coeff u)).coeff a
    rw [hc (p + q), hc p, hc q, Polynomial.coeff_add]
    exact Finsupp.add_apply _ _ _
  map_smul' c p := by
    classical
    ext a
    have hc (r : Polynomial SeedPoly) :
        (∑ k ∈ r.support, Polynomial.monomial k ((r.coeff k).coeff u)).coeff a =
          (r.coeff a).coeff u := by
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      by_cases ha : a ∈ r.support
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro h; exact absurd ha h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp ha]; simp
        · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb); simp [hba]
    simp only [RingHom.id_apply]
    change (∑ k ∈ (c • p).support, Polynomial.monomial k (((c • p).coeff k).coeff u)).coeff a =
      (c • ∑ k ∈ p.support, Polynomial.monomial k ((p.coeff k).coeff u)).coeff a
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hc (c • p), hc p,
      AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_smul, smul_eq_mul]

theorem coeff_polySeedSlice (u : Fin 2 →₀ ℕ) (p : Polynomial SeedPoly) (a : ℕ) :
    (polySeedSlice u p).coeff a = (p.coeff a).coeff u := by
  classical
  change (∑ k ∈ p.support, Polynomial.monomial k ((p.coeff k).coeff u)).coeff a =
    (p.coeff a).coeff u
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases ha : a ∈ p.support
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp ha]; simp
    · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb); simp [hba]

/-- Extract the coefficient of seed monomial `u : Fin 2 →₀ ℕ` from every `(e, a)` slot of
`P : Source2`, landing in `JetPoly 2 L`. -/
def seedSlice2 (u : Fin 2 →₀ ℕ) : Source2 →ₗ[L] JetPoly 2 L where
  toFun P := ∑ e ∈ P.support, MvPolynomial.monomial e (polySeedSlice u (P.coeff e))
  map_add' P Q := by
    classical
    apply MvPolynomial.ext
    intro e
    have hc (R : Source2) :
        (∑ d ∈ R.support, MvPolynomial.monomial d (polySeedSlice u (R.coeff d))).coeff e =
          polySeedSlice u (R.coeff e) := by
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ R.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro b _ hbe; simp [hbe]
        · intro h; exact absurd he h
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
        · intro b hb; have hbe : b ≠ e := fun h => he (h ▸ hb); simp [hbe]
    have hadd_r :
        (∑ d ∈ P.support, MvPolynomial.monomial d (polySeedSlice u (P.coeff d)) +
          ∑ d ∈ Q.support, MvPolynomial.monomial d (polySeedSlice u (Q.coeff d))).coeff e =
        (∑ d ∈ P.support, MvPolynomial.monomial d (polySeedSlice u (P.coeff d))).coeff e +
          (∑ d ∈ Q.support, MvPolynomial.monomial d (polySeedSlice u (Q.coeff d))).coeff e :=
      Finsupp.add_apply _ _ _
    have hadd_pq : (P + Q).coeff e = P.coeff e + Q.coeff e := Finsupp.add_apply _ _ _
    rw [hadd_r, hc (P + Q), hc P, hc Q, hadd_pq, map_add]
  map_smul' c P := by
    classical
    apply MvPolynomial.ext
    intro e
    have hc (R : Source2) :
        (∑ d ∈ R.support, MvPolynomial.monomial d (polySeedSlice u (R.coeff d))).coeff e =
          polySeedSlice u (R.coeff e) := by
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ R.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro b _ hbe; simp [hbe]
        · intro h; exact absurd he h
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
        · intro b hb; have hbe : b ≠ e := fun h => he (h ▸ hb); simp [hbe]
    let S : JetPoly 2 L := ∑ d ∈ P.support, MvPolynomial.monomial d (polySeedSlice u (P.coeff d))
    have hsmul_r : (c • S).coeff e = c • S.coeff e := by
      ext a
      have hcc : c • S = MvPolynomial.C (Polynomial.C c) * S := by
        rw [← MvPolynomial.smul_eq_C_mul]
        apply MvPolynomial.ext; intro d
        simp [Polynomial.smul_eq_C_mul]
      rw [hcc, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    have hsmul_p : (c • P).coeff e = c • P.coeff e := by
      ext a v
      change coeffAt2 (c • P) e a v = ((c • P.coeff e).coeff a).coeff v
      rw [coeffAt2_smul, AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_smul, smul_eq_mul,
        coeffAt2]
    simp only [RingHom.id_apply]
    change (∑ d ∈ (c • P).support, MvPolynomial.monomial d (polySeedSlice u ((c • P).coeff d))).coeff e =
      (c • S).coeff e
    rw [hsmul_r, hc (c • P), hsmul_p, map_smul]
    exact congrArg (c • ·) (hc P).symm

theorem jetCoeff_seedSlice2 (u : Fin 2 →₀ ℕ) (P : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) :
    jetCoeff (seedSlice2 u P) e a = coeffAt2 P e a u := by
  classical
  unfold jetCoeff coeffAt2
  have hc : (seedSlice2 u P).coeff e = polySeedSlice u (P.coeff e) := by
    change (∑ d ∈ P.support, MvPolynomial.monomial d (polySeedSlice u (P.coeff d))).coeff e = _
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases he : e ∈ P.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hbe; simp [hbe]
      · intro h; exact absurd he h
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
      · intro b hb; have hbe : b ≠ e := fun h => he (h ▸ hb); simp [hbe]
  rw [hc, coeff_polySeedSlice]

/-- Canonical `L`-algebra map `Polynomial L →ₐ[L] Polynomial SeedPoly` lifting coefficients via `MvPolynomial.C`. -/
private def liftPolyL : Polynomial L →ₐ[L] Polynomial SeedPoly where
  toRingHom := Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly)
  commutes' c := by
    change Polynomial.map (MvPolynomial.C : L →+* SeedPoly) (Polynomial.C c) =
      Polynomial.C (MvPolynomial.C c)
    exact Polynomial.map_C _

/-- Canonical `L`-algebra embedding `JetPoly 2 L →ₐ[L] Source2` sending scalar `c : L` to
constant seed `MvPolynomial.C c : SeedPoly`. -/
def liftJet2 : JetPoly 2 L →ₐ[L] Source2 :=
  MvPolynomial.mapAlgHom (R := L) liftPolyL

private theorem coeffAt2_C_C_mul_liftJet2 (s : SeedPoly) (Q : JetPoly 2 L)
    (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ) :
    coeffAt2 (MvPolynomial.C (Polynomial.C s) * liftJet2 Q) e a u =
      s.coeff u * jetCoeff Q e a := by
  unfold coeffAt2 jetCoeff liftJet2 liftPolyL
  rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  change (s * ((MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly)) Q).coeff e).coeff a).coeff u = _
  rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    mul_comm s, MvPolynomial.coeff_C_mul, mul_comm]

private theorem seedSlice2_C_C_mul_liftJet2 (u : Fin 2 →₀ ℕ) (s : SeedPoly) (Q : JetPoly 2 L) :
    seedSlice2 u (MvPolynomial.C (Polynomial.C s) * liftJet2 Q) = (s.coeff u) • Q := by
  apply MvPolynomial.ext; intro e
  ext a
  change jetCoeff (seedSlice2 u (MvPolynomial.C (Polynomial.C s) * liftJet2 Q)) e a =
    jetCoeff ((s.coeff u) • Q) e a
  rw [jetCoeff_seedSlice2, coeffAt2_C_C_mul_liftJet2, jetCoeff_smul]

private theorem atPhysical2_comp_liftJet2 (x r : L) (Q : JetPoly 2 L) :
    atPhysical2 x r (liftJet2 Q) = liftJet2 (atPhysical 2 x r Q) := by
  change ((atPhysical2 x r).comp liftJet2) Q = (liftJet2.comp (atPhysical 2 x r)) Q
  congr 1
  apply MvPolynomial.algHom_ext'
  · apply Polynomial.algHom_ext
    change atPhysical2 x r (liftJet2 (MvPolynomial.C Polynomial.X)) =
      liftJet2 (atPhysical 2 x r (MvPolynomial.C Polynomial.X))
    have hL : liftJet2 (MvPolynomial.C Polynomial.X) = MvPolynomial.C (Polynomial.X (R := SeedPoly)) := by
      change MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly))
        (MvPolynomial.C Polynomial.X) = _
      rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X]
    have hA1 : atPhysical2 x r (MvPolynomial.C (Polynomial.X (R := SeedPoly))) =
        MvPolynomial.C (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x)) := by
      simp [atPhysical2]
    have hA2 : atPhysical 2 x r (MvPolynomial.C Polynomial.X) =
        MvPolynomial.C (Polynomial.X + Polynomial.C x) := by
      simp [atPhysical, rawShift, backShiftMap, MvPolynomial.algebraMap_eq]
    rw [hL, hA1, hA2]
    change MvPolynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C x)) =
      MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly))
        (MvPolynomial.C (Polynomial.X + Polynomial.C x))
    rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C]
  · intro j
    change atPhysical2 x r (liftJet2 (MvPolynomial.X j)) =
      liftJet2 (atPhysical 2 x r (MvPolynomial.X j))
    have hLX : liftJet2 (MvPolynomial.X j) = MvPolynomial.X j := by
      simp [liftJet2]
    rw [hLX]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
    · have h1 : atPhysical2 x r (MvPolynomial.X 0) =
          MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
            MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
            MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2 := by
        simp [atPhysical2]
      have h2 : atPhysical 2 x r (MvPolynomial.X 0) =
          MvPolynomial.C (Polynomial.C r) + MvPolynomial.X 0 +
            MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 := by
        simp only [atPhysical, rawShift, backShiftMap, backShiftCoeff, AlgHom.comp_apply,
          AlgHom.coe_restrictScalars', MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X,
          MvPolynomial.aeval_X, Fin.cases_zero, map_add, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two, pow_zero, pow_one, one_mul, neg_mul,
          map_neg, map_pow]
        ring
      rw [h1, h2]
      have hmapC (p : Polynomial L) :
          liftJet2 (MvPolynomial.C p) = MvPolynomial.C (p.map (MvPolynomial.C : L →+* SeedPoly)) := by
        change MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly)) (MvPolynomial.C p) = _
        rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom]
      rw [map_sub, map_add, map_add, map_mul, map_mul, hmapC, hmapC, hmapC]
      simp only [Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, liftJet2,
        MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
    · have h1 : atPhysical2 x r (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [atPhysical2]
      have h2 : atPhysical 2 x r (MvPolynomial.X 1) = MvPolynomial.X 1 := by
        change backShiftMap 2 L (rawShift 2 x r (MvPolynomial.X (0 : Fin 2).succ)) =
          MvPolynomial.X (0 : Fin 2).succ
        simp only [rawShift, backShiftMap, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, MvPolynomial.aeval_X, Fin.cases_succ]
      rw [h1, h2]; simp [liftJet2]
    · have h1 : atPhysical2 x r (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [atPhysical2]
      have h2 : atPhysical 2 x r (MvPolynomial.X 2) = MvPolynomial.X 2 := by
        change backShiftMap 2 L (rawShift 2 x r (MvPolynomial.X (1 : Fin 2).succ)) =
          MvPolynomial.X (1 : Fin 2).succ
        simp only [rawShift, backShiftMap, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, MvPolynomial.aeval_X, Fin.cases_succ]
      rw [h1, h2]; simp [liftJet2]

/-- **Exact Seed-Slice Commutation (`seedSlice2_atPhysical2`):**
`atPhysical2 x r` acts purely on `(X, y₀, y₁, y₂)` and therefore commutes with extracting any
seed-monomial slice `u : Fin 2 →₀ ℕ`. -/
theorem seedSlice2_atPhysical2 (u : Fin 2 →₀ ℕ) (x r : L) (P : Source2) :
    seedSlice2 u (atPhysical2 x r P) = atPhysical 2 x r (seedSlice2 u P) := by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | monomial e p =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add (MvPolynomial.monomial e), map_add, map_add, map_add, map_add, h₁, h₂]
    | monomial a s =>
      have hfac : MvPolynomial.monomial e (Polynomial.monomial a s) =
          MvPolynomial.C (Polynomial.C s) * liftJet2 (jetMon L e a) := by
        apply MvPolynomial.ext; intro e'
        ext a' v
        change (((MvPolynomial.monomial e (Polynomial.monomial a s)).coeff e').coeff a').coeff v =
          coeffAt2 (MvPolynomial.C (Polynomial.C s) * liftJet2 (jetMon L e a)) e' a' v
        rw [coeffAt2_C_C_mul_liftJet2]
        unfold jetMon jetCoeff
        rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        by_cases he : e = e'
        · subst he
          simp only [ite_true, Polynomial.coeff_monomial]
          by_cases ha : a = a'
          · subst ha; simp
          · simp [ha]
        · simp [he]
      have hat_C : atPhysical2 x r (MvPolynomial.C (Polynomial.C s)) =
          MvPolynomial.C (Polynomial.C s) := by
        simp [atPhysical2]
      rw [hfac, map_mul, hat_C, atPhysical2_comp_liftJet2, seedSlice2_C_C_mul_liftJet2,
        seedSlice2_C_C_mul_liftJet2, map_smul]

/-! ### 2. Exact `peelLB`-Powered Physical Codimension and Telescoping Bank Supply -/

private theorem grade_eq_grade2 (e : Fin 3 →₀ ℕ) : grade e = grade2 e := by
  simp [grade, grade2, Fin.sum_univ_three, add_assoc]

private theorem jetIdx_eq_jetOrder2 (e : Fin 3 →₀ ℕ) : jetIdx e = jetOrder2 e := by
  simp [jetIdx, jetOrder2, Fin.sum_univ_three]

theorem seedSlice2_mem_boxSpace {h B J U W : ℕ} (u : Fin 2 →₀ ℕ) {P : Source2}
    (hP : P ∈ ambient2 h B J U W) : seedSlice2 u P ∈ BoxSpace 2 B J L := by
  intro e he
  have hne : (seedSlice2 u P).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have ⟨a, ha⟩ : ∃ a, jetCoeff (seedSlice2 u P) e a ≠ 0 := by
    by_contra! h0
    apply hne
    ext a
    exact h0 a
  rw [jetCoeff_seedSlice2] at ha
  have hel : trueEligible2 h B J U W e a u := by
    by_contra hnot
    exact ha (hP e a u hnot)
  rw [grade_eq_grade2, jetIdx_eq_jetOrder2]
  exact ⟨hel.1, hel.2.1⟩

private theorem totalDegree_backShiftMap_le (R : JetPoly 2 L) :
    (backShiftMap 2 L R).totalDegree ≤ R.totalDegree := by
  have hX (i : Fin 3) : (MvPolynomial.X i : JetPoly 2 L).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_X]
  have hCmul (p : Polynomial L) (Q : JetPoly 2 L) :
      (MvPolynomial.C p * Q).totalDegree ≤ Q.totalDegree := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
  have hvar (i : Fin 3) :
      (backShiftMap 2 L (MvPolynomial.X i)).totalDegree ≤ 1 := by
    fin_cases i
    · simp only [backShiftMap, backShiftCoeff, MvPolynomial.aeval_X,
        Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (hX 0) ?_)
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((hCmul _ _).trans (hX 1)) ((hCmul _ _).trans (hX 2)))
    · simp only [backShiftMap, MvPolynomial.aeval_X]; exact hX 1
    · simp only [backShiftMap, MvPolynomial.aeval_X]; exact hX 2
  have hmon (e : Fin 3 →₀ ℕ) (p : Polynomial L) :
      (backShiftMap 2 L (MvPolynomial.monomial e p)).totalDegree ≤ grade e := by
    rw [MvPolynomial.monomial_eq, map_mul]
    have hCp : backShiftMap 2 L (MvPolynomial.C p) = MvPolynomial.C p := by
      simp [backShiftMap, MvPolynomial.algebraMap_eq]
    rw [hCp]
    refine (hCmul p _).trans ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_three]
    simp only [map_pow]
    have h0 : (backShiftMap 2 L (MvPolynomial.X 0) ^ e 0).totalDegree ≤ e 0 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e 0) (hvar 0))
    have h1 : (backShiftMap 2 L (MvPolynomial.X 1) ^ e 1).totalDegree ≤ e 1 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e 1) (hvar 1))
    have h2 : (backShiftMap 2 L (MvPolynomial.X 2) ^ e 2).totalDegree ≤ e 2 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e 2) (hvar 2))
    have hm1 := MvPolynomial.totalDegree_mul
      (backShiftMap 2 L (MvPolynomial.X 0) ^ e 0 * backShiftMap 2 L (MvPolynomial.X 1) ^ e 1)
      (backShiftMap 2 L (MvPolynomial.X 2) ^ e 2)
    have hm2 := MvPolynomial.totalDegree_mul
      (backShiftMap 2 L (MvPolynomial.X 0) ^ e 0) (backShiftMap 2 L (MvPolynomial.X 1) ^ e 1)
    have hg : grade e = e 0 + e 1 + e 2 := by simp [grade, Fin.sum_univ_three, add_assoc]
    omega
  have hsum_td : ∀ (S : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → JetPoly 2 L),
      (∑ e ∈ S, f e).totalDegree ≤ S.sup fun e => (f e).totalDegree := by
    classical
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine (hsum_td R.support _).trans (Finset.sup_le fun e he => ?_)
  refine (hmon e (R.coeff e)).trans ?_
  have hle := MvPolynomial.le_totalDegree he
  simpa [grade, Finsupp.sum_fintype] using hle

private theorem localContact_range_finite (m B J : ℕ) (x r : L) :
    Module.Finite L (LinearMap.range ((localContact 2 m x r).domRestrict (BoxSpace 2 B J L))) := by
  classical
  let T : Finset ((Fin 3 →₀ ℕ) × ℕ) := boxExpFinset 2 B (2 * B) ×ˢ Finset.range m
  let SpanT : Submodule L (JetPoly 2 L) :=
    Submodule.span L ((T.image fun p => jetMon L p.1 p.2 : Finset (JetPoly 2 L)) : Set (JetPoly 2 L))
  have hSpan_fin : Module.Finite L SpanT :=
    Module.Finite.span_of_finite L (Finset.finite_toSet _)
  have hsub : LinearMap.range ((localContact 2 m x r).domRestrict (BoxSpace 2 B J L)) ≤ SpanT := by
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    change localContact 2 m x r P ∈ SpanT
    let Q := localContact 2 m x r P
    have hQ_decomp : Q = ∑ e ∈ Q.support, ∑ a ∈ (Q.coeff e).support,
        (jetCoeff Q e a) • jetMon L e a := by
      conv_lhs => rw [Q.as_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      conv_lhs => rw [(Q.coeff e).as_sum_support]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold jetMon jetCoeff
      apply MvPolynomial.ext; intro e0
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs
      · rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
      · simp
    change Q ∈ SpanT
    rw [hQ_decomp]
    apply Submodule.sum_mem; intro e _
    apply Submodule.sum_mem; intro a ha
    apply Submodule.smul_mem
    have hnz : jetCoeff Q e a ≠ 0 := Polynomial.mem_support_iff.mp ha
    have htr := jetCoeff_truncContact (D := 2) (m := m) (atPhysical 2 x r P) e a
    change jetCoeff Q e a = _ at htr
    have hlt : a + 3 * e 0 < m := by
      by_contra hge
      rw [ite_eq_right hge] at htr
      exact hnz htr
    rw [ite_eq_left hlt] at htr
    rw [htr] at hnz
    have hraw : rawShift 2 x r P ∈ BoxSpace 2 B J L := rawShift_mem_box x r hP
    have hraw_td : (rawShift 2 x r P).totalDegree ≤ B := by
      apply Finset.sup_le; intro e₀ he₀
      have hgr := (hraw e₀ he₀).1
      simpa [grade, Finsupp.sum_fintype] using hgr
    have hmem_bs : e ∈ (backShiftMap 2 L (rawShift 2 x r P)).support := by
      rw [MvPolynomial.mem_support_iff]
      intro hz
      apply hnz
      change ((backShiftMap 2 L (rawShift 2 x r P)).coeff e).coeff a = 0
      rw [hz, Polynomial.coeff_zero]
    have hgrade_le : grade e ≤ B := by
      have hle := (MvPolynomial.le_totalDegree hmem_bs).trans
        ((totalDegree_backShiftMap_le (rawShift 2 x r P)).trans hraw_td)
      simpa [grade, Finsupp.sum_fintype] using hle
    have hmemT : (e, a) ∈ T := by
      refine Finset.mem_product.mpr ⟨(mem_boxExpFinset_iff 2 B (2 * B) e).mpr ⟨hgrade_le, ?_⟩,
        Finset.mem_range.mpr (by omega)⟩
      exact (jetIdx_le_mul_grade e).trans (Nat.mul_le_mul_left 2 hgrade_le)
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(e, a), hmemT, rfl⟩))
  have : IsNoetherian L SpanT := isNoetherian_of_isNoetherianRing_of_finite L SpanT
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

/-- **Sharp Single-Node Physical Contact Codimension (`single_node_codim_le2_peel`):**
Replaces `nodeRank2 m B J` by the exact `ExactPeelRankD2` contact rank `peelLB 2 m B J`. -/
theorem single_node_codim_le2_peel {h m B J U W : ℕ} (x rL : L) :
    Module.finrank L (ambient2 h B J U W) ≤
      triangle U * peelLB 2 m B J +
        Module.finrank L (ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) := by
  have : Module.Finite L (ambient2 h B J U W) := ambient2_finite h B J U W
  let R := LinearMap.range ((localContact 2 m x rL).domRestrict (BoxSpace 2 B J L))
  have : Module.Finite L R := localContact_range_finite m B J x rL
  let nodeIn (u : seedExpFinset U) : ambient2 h B J U W →ₗ[L] BoxSpace 2 B J L :=
    ((seedSlice2 u.1).comp (ambient2 h B J U W).subtype).codRestrict (BoxSpace 2 B J L)
      (fun P => seedSlice2_mem_boxSpace u.1 P.2)
  let A : ambient2 h B J U W →ₗ[L] (seedExpFinset U → R) :=
    LinearMap.pi fun u => ((localContact 2 m x rL).domRestrict (BoxSpace 2 B J L)).rangeRestrict.comp (nodeIn u)
  have hker_mem (P : LinearMap.ker A) : (P.1 : Source2) ∈ singleContact2 x rL m := by
    intro e a u hlt
    by_cases hu : u ∈ seedExpFinset U
    · have h0 := congrFun (LinearMap.mem_ker.mp P.2) ⟨u, hu⟩
      have hval : localContact 2 m x rL (seedSlice2 u P.1.1) = 0 := congrArg Subtype.val h0
      have hc := congrArg (fun Q : JetPoly 2 L => jetCoeff Q e a) hval
      rw [jetCoeff_zero] at hc
      change jetCoeff (truncContact 2 m L (atPhysical 2 x rL (seedSlice2 u P.1.1))) e a = 0 at hc
      rw [jetCoeff_truncContact, ite_eq_left hlt, ← seedSlice2_atPhysical2, jetCoeff_seedSlice2] at hc
      exact hc
    · have hsl0 : seedSlice2 u P.1.1 = 0 := by
        apply MvPolynomial.ext; intro e'
        ext a'
        change jetCoeff (seedSlice2 u P.1.1) e' a' = 0
        rw [jetCoeff_seedSlice2]
        exact P.1.2 e' a' u (fun hel => hu (mem_seedExpFinset.mpr hel.2.2.1))
      have h0 : seedSlice2 u (atPhysical2 x rL P.1.1) = 0 := by
        rw [seedSlice2_atPhysical2, hsl0, map_zero]
      have hc := congrArg (fun Q : JetPoly 2 L => jetCoeff Q e a) h0
      rw [jetCoeff_seedSlice2, jetCoeff_zero] at hc
      exact hc
  let f : LinearMap.ker A →ₗ[L] (ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) :=
    ((ambient2 h B J U W).subtype.comp (LinearMap.ker A).subtype).codRestrict _
      (fun P => Submodule.mem_inf.mpr ⟨P.1.2, hker_mem P⟩)
  have hf : Function.Injective f := fun P Q hPQ => by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun x : ↥(ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) =>
      (x : Source2)) hPQ
  have : IsNoetherian L (ambient2 h B J U W) :=
    isNoetherian_of_isNoetherianRing_of_finite L (ambient2 h B J U W)
  have : Module.Finite L (ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr : Module.finrank L (LinearMap.range A) ≤ triangle U * peelLB 2 m B J := by
    refine (Submodule.finrank_le (LinearMap.range A)).trans ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      card_seedExpFinset, nsmul_eq_mul, localContact_D2_finrank_eq_peelLB m B J x rL]
    exact le_rfl
  have hnull := LinearMap.finrank_range_add_finrank_ker A
  omega

private theorem codim_inf_le2_peel (V U W : Submodule L Source2) [Module.Finite L V] :
    Module.finrank L V - Module.finrank L (V ⊓ (U ⊓ W) : Submodule L Source2) ≤
      (Module.finrank L V - Module.finrank L (V ⊓ U : Submodule L Source2)) +
      (Module.finrank L V - Module.finrank L (V ⊓ W : Submodule L Source2)) := by
  have he : (V ⊓ U) ⊓ (V ⊓ W) = V ⊓ (U ⊓ W) := by
    apply le_antisymm
    · exact le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
    · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (le_inf inf_le_left (inf_le_right.trans inf_le_right))
  have : IsNoetherian L V := isNoetherian_of_isNoetherianRing_of_finite L V
  have : Module.Finite L (V ⊓ U : Submodule L Source2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
  have : Module.Finite L (V ⊓ W : Submodule L Source2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ U) (V ⊓ W)
  rw [he] at h
  have hsup : Module.finrank L ((V ⊓ U) ⊔ (V ⊓ W) : Submodule L Source2) ≤ Module.finrank L V :=
    Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  omega

/-- **Global Exact `peelLB` Physical Contact Codimension (`physical_codim_le2_peel`):** -/
theorem physical_codim_le2_peel {h m B J U W : ℕ} (word : I → L) :
    Module.finrank L (ambient2 h B J U W) ≤
      Fintype.card I * (triangle U * peelLB 2 m B J) +
        Module.finrank L (contacted2 h word m B J U W) := by
  have : Module.Finite L (ambient2 h B J U W) := ambient2_finite h B J U W
  have hphys : physical2 word m = (Finset.univ : Finset I).inf (fun k => singleContact2 (nodeL k) (word k) m) := by
    ext P
    simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, Finset.mem_univ, forall_true_left]
    rfl
  have hind : ∀ T : Finset I,
      Module.finrank L (ambient2 h B J U W) -
        Module.finrank L (ambient2 h B J U W ⊓ T.inf (fun k => singleContact2 (nodeL k) (word k) m) : Submodule L Source2) ≤
      T.card * (triangle U * peelLB 2 m B J) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [show (∅ : Finset I).inf (fun k => singleContact2 (nodeL k) (word k) m) = ⊤ from rfl,
        inf_top_eq, Finset.card_empty, Nat.zero_mul, Nat.sub_self]
    | insert k T hk ih =>
      rw [Finset.inf_insert, Finset.card_insert_of_notMem hk, Nat.succ_mul]
      have h1 : Module.finrank L (ambient2 h B J U W) -
          Module.finrank L (ambient2 h B J U W ⊓ singleContact2 (nodeL k) (word k) m : Submodule L Source2) ≤
          triangle U * peelLB 2 m B J := by
        have := single_node_codim_le2_peel (h := h) (m := m) (B := B) (J := J) (U := U) (W := W) (nodeL k) (word k)
        omega
      exact (codim_inf_le2_peel _ _ _).trans (by omega)
  have hall := hind Finset.univ
  rw [← hphys, Finset.card_univ] at hall
  change Module.finrank L (ambient2 h B J U W) -
      Module.finrank L (contacted2 h word m B J U W) ≤ _ at hall
  omega

/-- **Exact `peelLB` Complete-Space Lower Bound (`complete2_finrank_ge_peel`):** -/
theorem complete2_finrank_ge_peel {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131071)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W : ℕ}
    (hw : rawWidthCond2 h B J W) :
    rawVolume2 h B J U W ≤
      Fintype.card I * (triangle U * peelLB 2 m B J) +
      2 * h * (U + 1) * poleMoment2 B J +
      Module.finrank L (complete2 Crt word m B J U W) := by
  have hamb := finrank_ambient2 (U := U) hhi hw
  have hphys := physical_codim_le2_peel (h := h) (m := m) (B := B) (J := J) (U := U) (W := W) word
  have hpole := pole_bound2 hpos hchar Crt word m B J U W
  omega

/-- **Exact `peelLB` Telescoping Supply Bound (`evaluated2_sum_ge_peel`):**
Drop-in sharp replacement for `Order2BankExists.evaluated2_sum_ge`. -/
theorem evaluated2_sum_ge_peel {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131069)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W : ℕ}
    (hw : rawWidthCond2 h B J W) :
    rawVolume2 h B J U W ≤
      Fintype.card I * (triangle U * peelLB 2 m B J) +
      2 * h * (U + 1) * poleMoment2 B J +
      ∑ k ∈ Finset.range (W + 1), Module.finrank FX (evaluated2 Crt word m B J U k) := by
  have hcomp := complete2_finrank_ge_peel hpos hchar (by omega) Crt word (m := m) (U := U) hw
  have htel := telescope2 hhi Crt word m B J U W
  omega

/-- **Exact `peelLB` Complete-Space Lower Bound (`complete2_finrank_ge_peel_trimmed`):** -/
theorem complete2_finrank_ge_peel_trimmed {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131071)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W : ℕ}
    (hw : rawWidthCond2 h B J W) :
    rawVolume2 h B J U W ≤
      Fintype.card I * (triangle U * peelLB 2 m B J) +
      2 * h * (U + 1) * trimmedMoment2 B J +
      Module.finrank L (complete2 Crt word m B J U W) := by
  have hamb := finrank_ambient2 (U := U) hhi hw
  have hphys := physical_codim_le2_peel (h := h) (m := m) (B := B) (J := J) (U := U) (W := W) word
  have hpole := pole_bound2_trimmed hpos hchar Crt word m B J U W
  omega

/-- **Exact `peelLB` Telescoping Supply Bound (`evaluated2_sum_ge_peel_trimmed`):**
Drop-in sharp replacement for `Order2BankExists.evaluated2_sum_ge`. -/
theorem evaluated2_sum_ge_peel_trimmed {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131069)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W : ℕ}
    (hw : rawWidthCond2 h B J W) :
    rawVolume2 h B J U W ≤
      Fintype.card I * (triangle U * peelLB 2 m B J) +
      2 * h * (U + 1) * trimmedMoment2 B J +
      ∑ k ∈ Finset.range (W + 1), Module.finrank FX (evaluated2 Crt word m B J U k) := by
  have hcomp := complete2_finrank_ge_peel_trimmed hpos hchar (by omega) Crt word (m := m) (U := U) hw
  have htel := telescope2 hhi Crt word m B J U W
  omega

end

/-! ### 3. Pure-Kernel Fast `peelLB 2` Evaluator & Certified Ranks -/

section ComputablePeelLB2

/-- Exact `O(1)` closed form for `∑ jd ∈ range (s + 1), pref2 jd hi` (reusing `SymbolicEulerRank.sumPref2`). -/
private theorem sumPref2_eq_local (s hi : ℕ) :
    sumPref2 s hi = ∑ jd ∈ Finset.range (s + 1), pref2 jd hi := by
  induction s with
  | zero =>
    unfold sumPref2 pref2
    simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold sumPref2 pref2
    dsimp only
    by_cases hhi : hi < s + 1
    · rw [ite_eq_left hhi, add_zero]
      have hmin1 : min (s + 1) hi = hi := min_eq_right (by omega)
      have hmin2 : min s hi = hi := min_eq_right (by omega)
      rw [hmin1, hmin2]
    · rw [ite_eq_right hhi]
      have hmin1 : min (s + 1) hi = s + 1 := min_eq_left (by omega)
      have hmin2 : min s hi = s := min_eq_left (by omega)
      rw [hmin1, hmin2]
      by_cases hhalf : s + 1 ≤ hi / 2
      · have hm1 : min (s + 1) (hi / 2) = s + 1 := min_eq_left hhalf
        have hm2 : min s (hi / 2) = s := min_eq_left (by omega)
        have h2s : min hi (2 * (s + 1)) = 2 * (s + 1) := min_eq_right (by omega)
        rw [hm1, hm2, h2s]
        have hz1 : s + 1 - (s + 1) = 0 := Nat.sub_self _
        have hz2 : s - s = 0 := Nat.sub_self _
        rw [hz1, hz2]
        simp only [zero_mul, Nat.zero_div, Nat.sub_zero, add_zero]
        have hd1 : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
        have hd2 : 2 ∣ (s + 1 + 1) * (s + 1 + 2) := (Nat.even_mul_succ_self (s + 1 + 1)).two_dvd
        have heq : 2 * ((s + 1 + 1) * (s + 1 + 2) / 2) =
            2 * ((s + 1) * (s + 2) / 2 + (2 * (s + 1) + 1 - (s + 1))) := by
          conv_lhs => rw [Nat.mul_div_cancel' hd2]
          conv_rhs => rw [Nat.mul_add, Nat.mul_div_cancel' hd1]
          have hsub : 2 * (s + 1) + 1 - (s + 1) = s + 2 := by omega
          rw [hsub]; ring
        omega
      · have hm1 : min (s + 1) (hi / 2) = hi / 2 := min_eq_right (by omega)
        have hm2 : min s (hi / 2) = hi / 2 := min_eq_right (by omega)
        have h2s : min hi (2 * (s + 1)) = hi := min_eq_left (by omega)
        rw [hm1, hm2, h2s]
        set m := hi / 2
        set k := s - m
        have hk1 : s + 1 - m = k + 1 := by omega
        change (m + 1) * (m + 2) / 2 +
            ((s + 1 - m) * (hi + 1) - (s + 1 - m) * (2 * m + (s + 1 - m) + 1) / 2) =
          (m + 1) * (m + 2) / 2 +
            (k * (hi + 1) - k * (2 * m + k + 1) / 2) + (hi + 1 - (s + 1))
        rw [hk1]
        conv_rhs => rw [add_assoc]
        congr 1
        have hpar1 : 2 ∣ k * (2 * m + k + 1) := by
          rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨t * (2 * m + (t + t) + 1), by ring⟩
          · rw [ht]; exact ⟨(2 * t + 1) * (m + t + 1), by ring⟩
        have hpar2 : 2 ∣ (k + 1) * (2 * m + (k + 1) + 1) := by
          rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨t * (2 * m + (t + t) + 1), by ring⟩
          · rw [ht]; exact ⟨(2 * t + 1) * (m + t + 1), by ring⟩
        have hstep : (k + 1) * (2 * m + (k + 1) + 1) / 2 =
            k * (2 * m + k + 1) / 2 + (s + 1) := by
          have h2 : 2 * ((k + 1) * (2 * m + (k + 1) + 1) / 2) =
              2 * (k * (2 * m + k + 1) / 2 + (s + 1)) := by
            conv_lhs => rw [Nat.mul_div_cancel' hpar2]
            conv_rhs => rw [Nat.mul_add, Nat.mul_div_cancel' hpar1]
            have hks : k + m = s := by omega
            nlinarith
          omega
        have hle1 : k * (2 * m + k + 1) / 2 ≤ k * (hi + 1) := by
          have : k * (2 * m + k + 1) ≤ 2 * (k * (hi + 1)) := by
            have : 2 * m + k + 1 ≤ 2 * (hi + 1) := by omega
            calc
              k * (2 * m + k + 1) ≤ k * (2 * (hi + 1)) := Nat.mul_le_mul_left k this
              _ = 2 * (k * (hi + 1)) := by ring
          omega
        have hle2 : s + 1 ≤ hi + 1 := by omega
        rw [hstep, Nat.add_mul, one_mul]
        omega

private theorem card_tailPrefix_diff_local (jd lo hi : ℕ) (hle : lo ≤ hi) :
    ((boxExpFinset 2 jd hi).filter fun e => e 0 = 0 ∧ grade e = jd ∧ lo ≤ jetIdx e).card =
      (tailPrefixFinset 2 jd hi).card -
        (if lo = 0 then 0 else (tailPrefixFinset 2 jd (lo - 1)).card) := by
  let U := tailPrefixFinset 2 jd hi
  let A := (boxExpFinset 2 jd hi).filter fun e => e 0 = 0 ∧ grade e = jd ∧ lo ≤ jetIdx e
  by_cases hlo : lo = 0
  · subst hlo
    rw [ite_eq_left rfl, Nat.sub_zero]
    congr 1; ext e
    simp only [Finset.mem_filter, mem_boxExpFinset_iff, mem_tailPrefixFinset]
    constructor
    · rintro ⟨⟨_, hhi⟩, h0, hg, _⟩; exact ⟨h0, hg, hhi⟩
    · rintro ⟨h0, hg, hhi⟩; exact ⟨⟨hg.le, hhi⟩, h0, hg, Nat.zero_le _⟩
  · rw [ite_eq_right hlo]
    let B := tailPrefixFinset 2 jd (lo - 1)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e hA hB
      simp only [A, Finset.mem_filter] at hA
      rw [mem_tailPrefixFinset] at hB
      omega
    have hunion : A ∪ B = U := by
      ext e
      simp only [A, B, U, Finset.mem_union, Finset.mem_filter, mem_boxExpFinset_iff,
        mem_tailPrefixFinset]
      constructor
      · rintro (⟨⟨_, hhi⟩, h0, hg, _⟩ | ⟨h0, hg, hlo'⟩)
        · exact ⟨h0, hg, hhi⟩
        · exact ⟨h0, hg, by omega⟩
      · rintro ⟨h0, hg, hhi⟩
        by_cases hge : lo ≤ jetIdx e
        · exact Or.inl ⟨⟨hg.le, hhi⟩, h0, hg, hge⟩
        · exact Or.inr ⟨h0, hg, by omega⟩
    have hcard : A.card + B.card = U.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    change A.card = U.card - B.card
    omega

private theorem card_blockDomExp_2 (J s k : ℕ) :
    (blockDomExp 2 J s k).card =
      sumPref2 s J - (if J - k = 0 then 0 else sumPref2 s (J - k - 1)) := by
  have hpart :
      blockDomExp 2 J s k =
        (Finset.range (s + 1)).biUnion fun jd =>
          ((boxExpFinset 2 jd J).filter fun e => e 0 = 0 ∧ grade e = jd ∧ J - k ≤ jetIdx e).image
            (fun e => e + Finsupp.single 0 (s - jd)) := by
    ext e
    simp only [mem_blockDomExp, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_filter, mem_boxExpFinset_iff]
    constructor
    · rintro ⟨hs, hlo, hJ⟩
      let e_t : Fin 3 →₀ ℕ := e - Finsupp.single 0 (e 0)
      have he0 : e 0 ≤ s := by rw [← hs, grade_eq_add_jdiff]; omega
      have het0 : e_t 0 = 0 := by simp [e_t]
      have het_add : e_t + Finsupp.single 0 (e 0) = e := by
        ext i; by_cases hi : i = 0
        · subst hi; simp [e_t]
        · simp [e_t, Finsupp.single_eq_of_ne hi]
      have hgt : grade e_t = s - e 0 := by
        have := congrArg grade het_add; rw [grade_add, grade_single, hs] at this; omega
      have hjt : jetIdx e_t = jetIdx e := by
        have := congrArg jetIdx het_add
        rw [jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero] at this; exact this
      refine ⟨s - e 0, by omega, e_t, ⟨⟨hgt.le, by rw [hjt]; exact hJ⟩, het0, hgt, by rw [hjt]; exact hlo⟩, ?_⟩
      have hsub : s - (s - e 0) = e 0 := by omega
      rw [hsub, het_add]
    · rintro ⟨jd, hjd, e_t, ⟨⟨_, hJ⟩, het0, hgt, hlo⟩, rfl⟩
      rw [grade_add, grade_single, hgt, jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero]
      exact ⟨by omega, hlo, hJ⟩
  have hsum :
      (blockDomExp 2 J s k).card =
        ∑ jd ∈ Finset.range (s + 1), (pref2 jd J - prefLt pref2 jd (J - k)) := by
    rw [hpart, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro jd _
      rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),
        card_tailPrefix_diff_local jd (J - k) J (Nat.sub_le J k), card_tailPrefix_2 jd J]
      unfold prefLt
      split_ifs with hz
      · rfl
      · rw [card_tailPrefix_2 jd (J - k - 1)]
    · intro jd1 h1m jd2 h2m hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image, Finset.mem_filter] at h1 h2
      obtain ⟨e1, ⟨_, h10, _, _⟩, rfl⟩ := h1
      obtain ⟨e2, ⟨_, h20, _, _⟩, heq⟩ := h2
      have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
      simp only [Finsupp.coe_add, Pi.add_apply, h10, h20, zero_add, Finsupp.single_eq_same] at h0
      have hle1 : jd1 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1m)
      have hle2 : jd2 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2m)
      omega
  rw [hsum]
  by_cases h0 : J - k = 0
  · simp [h0, prefLt, sumPref2_eq_local]
  · rw [ite_eq_right h0, sumPref2_eq_local, sumPref2_eq_local]
    have hle : ∀ jd ∈ Finset.range (s + 1), prefLt pref2 jd (J - k) ≤ pref2 jd J := by
      intro jd _
      unfold prefLt
      rw [ite_eq_right h0, ← card_tailPrefix_2, ← card_tailPrefix_2]
      apply Finset.card_le_card; intro e he
      rw [mem_tailPrefixFinset] at he ⊢
      exact ⟨he.1, he.2.1, by omega⟩
    have hadd : (∑ jd ∈ Finset.range (s + 1), (pref2 jd J - prefLt pref2 jd (J - k))) +
        (∑ jd ∈ Finset.range (s + 1), prefLt pref2 jd (J - k)) =
      ∑ jd ∈ Finset.range (s + 1), pref2 jd J := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun jd hjd => Nat.sub_add_cancel (hle jd hjd)
    have hneg : (∑ jd ∈ Finset.range (s + 1), prefLt pref2 jd (J - k)) =
        ∑ jd ∈ Finset.range (s + 1), pref2 jd (J - k - 1) := by
      apply Finset.sum_congr rfl; intro jd _; simp [prefLt, h0]
    omega

private theorem card_blockTargExp_2 (m J s k : ℕ) (hk : k < m + J - s) :
    (blockTargExp 2 m J s k).card =
      if m = 0 then 0
      else sumRangeFast
        (fun a0 => pref2 (s - a0) (m + J - 1 - k - 3 * a0) - prefLt pref2 (s - a0) (J - k))
        (min s ((m + J - 1 - k - (J - k)) / 3) + 1) := by
  by_cases hm0 : m = 0
  · subst hm0
    rw [ite_eq_left rfl]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he; rw [mem_blockTargExp] at he; omega
  · rw [ite_eq_right hm0, sumRangeFast_eq]
    have hhi_ge : J - k ≤ m + J - 1 - k := by omega
    have hpart :
        blockTargExp 2 m J s k =
          (Finset.range (min s ((m + J - 1 - k - (J - k)) / 3) + 1)).biUnion fun a0 =>
            ((boxExpFinset 2 (s - a0) (m + J - 1 - k - 3 * a0)).filter
              fun e => e 0 = 0 ∧ grade e = s - a0 ∧ J - k ≤ jetIdx e).image
              (fun e => e + Finsupp.single 0 a0) := by
      ext e
      simp only [mem_blockTargExp, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_filter, mem_boxExpFinset_iff]
      constructor
      · rintro ⟨hs, hlo, hlt⟩
        let e_t : Fin 3 →₀ ℕ := e - Finsupp.single 0 (e 0)
        have he0_s : e 0 ≤ s := by rw [← hs, grade_eq_add_jdiff]; omega
        have he0_div : e 0 ≤ (m + J - 1 - k - (J - k)) / 3 := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 3)]; omega
        have het0 : e_t 0 = 0 := by simp [e_t]
        have het_add : e_t + Finsupp.single 0 (e 0) = e := by
          ext i; by_cases hi : i = 0
          · subst hi; simp [e_t]
          · simp [e_t, Finsupp.single_eq_of_ne hi]
        have hgt : grade e_t = s - e 0 := by
          have := congrArg grade het_add; rw [grade_add, grade_single, hs] at this; omega
        have hjt : jetIdx e_t = jetIdx e := by
          have := congrArg jetIdx het_add
          rw [jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero] at this; exact this
        refine ⟨e 0, by omega, e_t, ⟨⟨hgt.le, by rw [hjt]; omega⟩, het0, hgt, by rw [hjt]; exact hlo⟩, het_add⟩
      · rintro ⟨a0, ha0, e_t, ⟨⟨_, hhi⟩, het0, hgt, hlo⟩, rfl⟩
        have ha0_s : a0 ≤ s := by omega
        have ha0_mul : 3 * a0 ≤ m + J - 1 - k - (J - k) := by
          have h1 : a0 ≤ (m + J - 1 - k - (J - k)) / 3 := by omega
          exact (Nat.mul_le_mul_left 3 h1).trans (Nat.mul_div_le _ 3)
        rw [grade_add, grade_single, hgt, jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero]
        have he0_eq : (e_t + Finsupp.single 0 a0 : Fin 3 →₀ ℕ) 0 = a0 := by simp [het0]
        rw [he0_eq]
        exact ⟨by omega, hlo, by omega⟩
    rw [hpart, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro a0 ha0
      have ha0_mul : 3 * a0 ≤ m + J - 1 - k - (J - k) := by
        have h1 : a0 ≤ (m + J - 1 - k - (J - k)) / 3 := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0); omega
        exact (Nat.mul_le_mul_left 3 h1).trans (Nat.mul_div_le _ 3)
      rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),
        card_tailPrefix_diff_local (s - a0) (J - k) (m + J - 1 - k - 3 * a0) (by omega),
        card_tailPrefix_2 (s - a0) (m + J - 1 - k - 3 * a0)]
      unfold prefLt
      split_ifs with hz
      · rfl
      · rw [card_tailPrefix_2 (s - a0) (J - k - 1)]
    · intro a1 _ a2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image, Finset.mem_filter] at h1 h2
      obtain ⟨e1, ⟨_, h10, _, _⟩, rfl⟩ := h1
      obtain ⟨e2, ⟨_, h20, _, _⟩, heq⟩ := h2
      have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
      simp only [Finsupp.coe_add, Pi.add_apply, h10, h20, zero_add, Finsupp.single_eq_same] at h0
      exact hne h0.symm

/-- Pure-`Nat` tail-free evaluator for `peelDefect0 2 m J s k`. -/
def peelDefect0Fast2 (m J s k : ℕ) : ℕ :=
  if J < 2 * s then
    let lo := J - k
    let Tmax := m + J - s - k
    let gap := J + 1 - Tmax
    let R := min s ((2 * s - J - 1) / 2) + 1
    sumRangeFast
      (fun r => peelDefect 1 (s - r) (2 * (s - r) - J - 1) gap (initL1 2 Tmax lo (s - r)))
      R
  else 0

private theorem peelDefect0Fast2_eq (m J s k : ℕ) :
    peelDefect0Fast2 m J s k = peelDefect0 2 m J s k := by
  unfold peelDefect0Fast2 peelDefect0
  split_ifs
  · exact sumRangeFast_eq _ _
  · rfl

/-- Fast pure-kernel evaluator for `peelLB 2 m B J` (zero `Finset` construction!). -/
def peelLBFast2 (m B J : ℕ) : ℕ :=
  sumRangeFast
    (fun s =>
      let domJ := sumPref2 s J
      sumRangeFast
        (fun k =>
          let lo := J - k
          let hiBase := m + J - 1 - k
          let targ :=
            if m = 0 then 0
            else sumRangeFast
              (fun a0 => pref2 (s - a0) (hiBase - 3 * a0) - prefLt pref2 (s - a0) lo)
              (min s ((hiBase - lo) / 3) + 1)
          if J ≤ k ∨ s + k < m then
            let dom := domJ - (if lo = 0 then 0 else sumPref2 s (lo - 1))
            min dom targ
          else
            targ - peelDefect0Fast2 m J s k)
        (m + J - s))
    (B + 1)

theorem peelLB_2_eq_fast (m B J : ℕ) : peelLB 2 m B J = peelLBFast2 m B J := by
  unfold peelLB peelLBFast2
  rw [sumRangeFast_eq]
  apply Finset.sum_congr rfl; intro s _
  rw [sumRangeFast_eq]
  apply Finset.sum_congr rfl; intro k hk
  have hk_lt : k < m + J - s := Finset.mem_range.mp hk
  unfold peelBlockLB blockB0
  dsimp only
  rw [card_blockDomExp_2 J s k, card_blockTargExp_2 m J s k hk_lt, peelDefect0Fast2_eq]

/-- **Certified Exact `D = 2` Contact Rank for Optimal Bank `(60, 82, 23)`:**
`peelLB 2 60 82 23 = 199,368` (verified purely inside Lean 4 kernel!). -/
theorem peelLB_60_82_23 : peelLB 2 60 82 23 = 199368 := by
  rw [peelLB_2_eq_fast]
  decide +kernel

/-- **Certified Exact `D = 2` Contact Rank for Bank `(78, 107, 29)`:**
`peelLB 2 78 107 29 = 520,200` (verified purely inside the Lean 4 kernel). -/
theorem peelLB_78_107_29 : peelLB 2 78 107 29 = 520200 := by
  rw [peelLB_2_eq_fast]
  decide +kernel

/-- **Certified Exact `D = 2` Contact Rank for Bank `(56, 77, 21)`:**
`peelLB 2 56 77 21 = 148,302` (verified purely inside the Lean 4 kernel). -/
theorem peelLB_56_77_21 : peelLB 2 56 77 21 = 148302 := by
  rw [peelLB_2_eq_fast]
  decide +kernel

/-- **Certified Exact `D = 2` Contact Rank for Bank `(68, 93, 25)`:**
`peelLB 2 68 93 25 = 301,847` (verified purely inside the Lean 4 kernel). -/
theorem peelLB_68_93_25 : peelLB 2 68 93 25 = 301847 := by
  rw [peelLB_2_eq_fast]
  decide +kernel

end ComputablePeelLB2

end Koala6974.Order2Peel
