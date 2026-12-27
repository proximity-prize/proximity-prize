-- Local contact construction adapted from LegacyPart165, for unions of nested supports.
import ProximityPrize.SubmissionLower.LegacyPart165
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop
noncomputable section
open Classical
open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L)
open K1_14_1 (SeedPoly nodeL)
open Koala6971.Order2 (Source2 JetPolys2 grade2 jetOrder2 coeffAt2 atPhysical2 physical2)
open scoped Polynomial BigOperators
open Koala7000.TriNodeRank
private def jetMon (e₀ e₁ e₂ : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e₀, e₁, e₂]
@[simp] private lemma jetMon_zero (e₀ e₁ e₂ : ℕ) : jetMon e₀ e₁ e₂ 0 = e₀ := rfl
@[simp] private lemma jetMon_one (e₀ e₁ e₂ : ℕ) : jetMon e₀ e₁ e₂ 1 = e₁ := rfl
@[simp] private lemma jetMon_two (e₀ e₁ e₂ : ℕ) : jetMon e₀ e₁ e₂ 2 = e₂ := rfl
private lemma coeff_seedSliceLocal_raw (s : Fin 2 →₀ ℕ) (H : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) :
    ((∑ d ∈ H.support, MvPolynomial.monomial d
      (∑ b ∈ (H.coeff d).support, Polynomial.monomial b (((H.coeff d).coeff b).coeff s))).coeff e).coeff a =
      coeffAt2 H e a s := by
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases he : e ∈ H.support
  · rw [Finset.sum_eq_single e]
    · rw [if_pos rfl, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      by_cases ha : a ∈ (H.coeff e).support
      · rw [Finset.sum_eq_single a]
        · simp [coeffAt2]
        · intro b _ hba; simp [hba]
        · intro h'; exact absurd ha h'
      · rw [Finset.sum_eq_zero]
        · simp [coeffAt2, Polynomial.notMem_support_iff.mp ha]
        · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb); simp [hba]
    · intro d _ hde; simp [hde]
    · intro h'; exact absurd he h'
  · rw [Finset.sum_eq_zero]
    · simp [coeffAt2, MvPolynomial.notMem_support_iff.mp he]
    · intro d hd; have hde : d ≠ e := fun h => he (h ▸ hd); simp [hde]
private def seedSliceLocal (s : Fin 2 →₀ ℕ) : Source2 →ₗ[L] LocalJet L where
  toFun P := ∑ e ∈ P.support, MvPolynomial.monomial e
    (∑ a ∈ (P.coeff e).support, Polynomial.monomial a (((P.coeff e).coeff a).coeff s))
  map_add' P Q := by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    rw [MvPolynomial.coeff_add, Polynomial.coeff_add, coeff_seedSliceLocal_raw,
      coeff_seedSliceLocal_raw, coeff_seedSliceLocal_raw, Koala6971.Order2.coeffAt2_add]
  map_smul' c P := by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    change ((∑ d ∈ (c • P).support, MvPolynomial.monomial d
        (∑ b ∈ ((c • P).coeff d).support, Polynomial.monomial b ((((c • P).coeff d).coeff b).coeff s))).coeff e).coeff a =
      ((c • ∑ d ∈ P.support, MvPolynomial.monomial d
        (∑ b ∈ (P.coeff d).support, Polynomial.monomial b (((P.coeff d).coeff b).coeff s))).coeff e).coeff a
    rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, coeff_seedSliceLocal_raw,
      coeff_seedSliceLocal_raw, Koala6971.Order2.coeffAt2_smul, smul_eq_mul]
private lemma coeff_seedSliceLocal (s : Fin 2 →₀ ℕ) (P : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) :
    ((seedSliceLocal s P).coeff e).coeff a = coeffAt2 P e a s :=
  coeff_seedSliceLocal_raw s P e a
private def scaleR3 {F : Type*} [Field F] : LocalJet F →ₐ[Polynomial F] LocalJet F :=
  MvPolynomial.aeval ![MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
private lemma coeff_scaleR3 {F : Type*} [Field F] (P : LocalJet F) (e : Fin 3 →₀ ℕ) (a : ℕ) :
    ((scaleR3 P).coeff e).coeff a =
      if 3 * e 0 ≤ a then (P.coeff e).coeff (a - 3 * e 0) else 0 := by
  classical
  have hmon (d : Fin 3 →₀ ℕ) (p : Polynomial F) :
      scaleR3 (MvPolynomial.monomial d p) =
        MvPolynomial.monomial d (Polynomial.X ^ (3 * d 0) * p) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three]
    simp only [scaleR3, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow, map_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, MvPolynomial.algebraMap_eq, mul_pow, ← pow_mul]
    calc MvPolynomial.C p *
            ((MvPolynomial.C Polynomial.X ^ (3 * d 0) * MvPolynomial.X 0 ^ d 0) *
              MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2)
        = MvPolynomial.C (Polynomial.X ^ (3 * d 0) * p) *
            (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2) := by
          rw [map_mul MvPolynomial.C, map_pow MvPolynomial.C]; ring
      _ = MvPolynomial.monomial d (Polynomial.X ^ (3 * d 0) * p) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]
          apply congrArg (fun m => MvPolynomial.monomial m _)
          ext j; fin_cases j <;> simp
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  simp_rw [hmon, MvPolynomial.coeff_monomial]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · rw [if_pos rfl, Polynomial.coeff_X_pow_mul']
    · intro d _ hde; simp [hde]
    · intro h'; exact absurd he h'
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]
      split_ifs <;> rfl
    · intro d hd; have hde : d ≠ e := fun h => he (h ▸ hd); simp [hde]
private lemma scaleR3_atPhysical_eq_localShear (s : Fin 2 →₀ ℕ) (x r : L) (P : Source2) :
    scaleR3 (seedSliceLocal s (atPhysical2 x r P)) =
      localShear L (localCenter x r (seedSliceLocal s P)) := by
  let scaleR3L : LocalJet L →ₗ[L] LocalJet L := (scaleR3.restrictScalars L).toLinearMap
  let shearL : LocalJet L →ₗ[L] LocalJet L := ((localShear L).restrictScalars L).toLinearMap
  change scaleR3L (seedSliceLocal s (atPhysical2 x r P)) =
    shearL (localCenter x r (seedSliceLocal s P))

  let inc : LocalJet L →+* Source2 :=
    MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := L)))
  let atPhysLoc : LocalJet L →ₐ[L] LocalJet L :=
    let base : Polynomial L →ₐ[L] Polynomial L := Polynomial.aeval (Polynomial.X + Polynomial.C x)
    let ev : LocalJet L →ₐ[Polynomial L] LocalJet L :=
      MvPolynomial.aeval
        ![MvPolynomial.C (Polynomial.C r) + MvPolynomial.X 0 +
            MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2,
          MvPolynomial.X 1,
          MvPolynomial.X 2]
    (ev.restrictScalars L).comp (MvPolynomial.mapAlgHom (R := L) base)
  have hcomm_hom : (atPhysical2 x r).toRingHom.comp inc = inc.comp atPhysLoc.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      have hatC : ∀ q : Polynomial SeedPoly, atPhysical2 x r (MvPolynomial.C q) =
          MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
            (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
            (fun _ => Commute.all _ _) q) := fun q => by
        simp only [atPhysical2, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.mapAlgHom_apply,
          MvPolynomial.map_C, AlgHom.coe_restrictScalars', MvPolynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
        rfl
      have hlocC : atPhysLoc (MvPolynomial.C p) =
          MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C x) p) := by
        simp only [atPhysLoc, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.mapAlgHom_apply,
          MvPolynomial.map_C, AlgHom.coe_restrictScalars', AlgHom.coe_toRingHom, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [show inc (MvPolynomial.C p) = MvPolynomial.C (p.map (MvPolynomial.C (R := L))) from by
        simp only [inc, MvPolynomial.map_C, Polynomial.coe_mapRingHom]]
      rw [hatC, hlocC]
      dsimp only [inc]
      rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom]
      apply congrArg MvPolynomial.C
      clear hlocC hatC
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        simp only [Polynomial.map_add, map_add]
        rw [h₁, h₂]
      | monomial k c =>
        rw [Polynomial.map_monomial, Polynomial.eval₂AlgHom_apply,
          Polynomial.eval₂_monomial, Polynomial.aeval_monomial, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
        simp only [IsScalarTower.toAlgHom_apply, Polynomial.algebraMap_eq, Algebra.smul_def,
          map_mul, Polynomial.map_C]
        rfl
    · intro j
      fin_cases j
      · have hL : atPhysical2 x r (MvPolynomial.X 0) =
            MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
              MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
              MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2 := by
          simp [atPhysical2]
        have hR : atPhysLoc (MvPolynomial.X 0) =
            MvPolynomial.C (Polynomial.C r) + MvPolynomial.X 0 +
              MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
              MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 := by
          simp [atPhysLoc]
        simp only [Fin.zero_eta, Fin.isValue, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom]
        rw [show inc (MvPolynomial.X 0) = MvPolynomial.X 0 from by simp only [inc, MvPolynomial.map_X],
          hL, hR]
        simp only [inc, map_sub, map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
          Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X]
      · have hL : atPhysical2 x r (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [atPhysical2]
        have hR : atPhysLoc (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [atPhysLoc]
        simp only [Fin.mk_one, Fin.isValue, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom]
        rw [show inc (MvPolynomial.X 1) = MvPolynomial.X 1 from by simp only [inc, MvPolynomial.map_X],
          hL, hR]; simp only [inc, MvPolynomial.map_X]
      · have hL : atPhysical2 x r (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [atPhysical2]
        have hR : atPhysLoc (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [atPhysLoc]
        change atPhysical2 x r (inc (MvPolynomial.X 2)) = inc (atPhysLoc (MvPolynomial.X 2))
        rw [show inc (MvPolynomial.X 2) = MvPolynomial.X 2 from by simp only [inc, MvPolynomial.map_X],
          hL, hR]; simp only [inc, MvPolynomial.map_X]
  have heq_loc : scaleR3.toRingHom.comp atPhysLoc.toRingHom =
      (localShear L).toRingHom.comp (localCenter x r).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        scaleR3, atPhysLoc, localShear, localCenter, AlgHom.coe_comp, Function.comp_apply,
        MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, AlgHom.coe_restrictScalars',
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    · intro j
      fin_cases j
      · change scaleR3 (atPhysLoc (MvPolynomial.X 0)) = localShear L (localCenter x r (MvPolynomial.X 0))
        simp only [scaleR3, atPhysLoc, localShear, localCenter, AlgHom.coe_comp, Function.comp_apply,
          MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, AlgHom.coe_restrictScalars',
          MvPolynomial.aeval_X, Matrix.cons_val_zero, map_sub, map_add, map_mul, map_pow,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        ring
      · change scaleR3 (atPhysLoc (MvPolynomial.X 1)) = localShear L (localCenter x r (MvPolynomial.X 1))
        simp only [scaleR3, atPhysLoc, localShear, localCenter, AlgHom.coe_comp, Function.comp_apply,
          MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, AlgHom.coe_restrictScalars',
          MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
      · change scaleR3 (atPhysLoc (MvPolynomial.X 2)) = localShear L (localCenter x r (MvPolynomial.X 2))
        simp only [scaleR3, atPhysLoc, localShear, localCenter, AlgHom.coe_comp, Function.comp_apply,
          MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, AlgHom.coe_restrictScalars',
          MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.head_cons, Matrix.tail_cons]
  have hcomm_slice (u : Fin 2 →₀ ℕ) (c : L) (Q : LocalJet L) :
      seedSliceLocal s (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c)) * inc Q) =
        if u = s then c • Q else 0 := by
    apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro b
    rw [coeff_seedSliceLocal, coeffAt2, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    dsimp only [inc]
    rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      mul_comm, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_monomial]
    split_ifs with hus
    · simp [MvPolynomial.coeff_smul, Polynomial.coeff_smul, mul_comm]
    · simp [hus]
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial e f =>
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [map_add (MvPolynomial.monomial e), map_add, h₁, h₂]
    | monomial a p =>
      induction p using MvPolynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        simp only [map_add (Polynomial.monomial a), map_add (MvPolynomial.monomial e), map_add, h₁, h₂]
      | monomial u c =>
        let Q0 : LocalJet L := MvPolynomial.monomial e (Polynomial.monomial a (1 : L))
        have hsrc : MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial u c)) =
            MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c)) * inc Q0 := by
          apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro b
          rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul]
          dsimp only [inc]
          rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          split_ifs with hde
          · rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply,
              Finsupp.single_apply]
            split_ifs with hba <;> simp
          · simp
        have hfix : atPhysical2 x r (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c))) =
            MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c)) := by
          simp only [atPhysical2, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.mapAlgHom_apply,
            MvPolynomial.map_C, AlgHom.coe_restrictScalars', AlgHom.coe_toRingHom, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]
          rfl
        have hcommQ : atPhysical2 x r (inc Q0) = inc (atPhysLoc Q0) :=
          RingHom.congr_fun hcomm_hom Q0
        rw [hsrc, map_mul, hfix, hcommQ, hcomm_slice, hcomm_slice]
        split_ifs with hus
        · simp only [map_smul]
          exact congrArg (c • ·) (RingHom.congr_fun heq_loc Q0)
        · simp only [map_zero]
private lemma localCenter_preserves_tri {F : Type*} [Field F] {D w t u : ℕ} (x r : F)
    {P : LocalJet F} (hP : ∀ e a, ¬ TriSupport D w t u e → (P.coeff e).coeff a = 0) :
    ∀ e a, ¬ TriSupport D w t u e → ((localCenter x r P).coeff e).coeff a = 0 := by
  classical

  have hmon (d : Fin 3 →₀ ℕ) (p : Polynomial F) (hd : TriSupport D w t u d) :
      ∀ e a, ¬ TriSupport D w t u e →
        ((localCenter x r (MvPolynomial.monomial d p)).coeff e).coeff a = 0 := by
    intro e a hne
    have hexp : localCenter x r (MvPolynomial.monomial d p) =
        MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C x) p) *
          (MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C r)) ^ d 0 *
          MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_three]
      simp only [localCenter, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.mapAlgHom_apply,
        MvPolynomial.map_C, MvPolynomial.map_X,
        AlgHom.coe_restrictScalars', AlgHom.coe_toRingHom, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, MvPolynomial.algebraMap_eq, map_mul, map_pow]
      ring
    rw [hexp, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, MvPolynomial.coeff_sum,
      Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero; intro k hk
    rw [Finset.mem_range] at hk
    have hm : MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C x) p) *
        (MvPolynomial.X 0 ^ k * MvPolynomial.C (Polynomial.C r) ^ (d 0 - k) * ((d 0).choose k : LocalJet F)) *
        MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 =
        MvPolynomial.monomial (jetMon k (d 1) (d 2))
          (Polynomial.aeval (Polynomial.X + Polynomial.C x) p *
            Polynomial.C r ^ (d 0 - k) * ((d 0).choose k : Polynomial F)) := by
      have hrearr : MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C x) p) *
          (MvPolynomial.X 0 ^ k * MvPolynomial.C (Polynomial.C r) ^ (d 0 - k) * ((d 0).choose k : LocalJet F)) *
          MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 =
          MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C x) p *
            Polynomial.C r ^ (d 0 - k) * ((d 0).choose k : Polynomial F)) *
          (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2) := by
        simp only [map_mul, map_pow, map_natCast]; ring
      rw [hrearr, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]
      apply congrArg (fun m => MvPolynomial.monomial m _)
      ext s; fin_cases s <;> simp
    rw [hm, MvPolynomial.coeff_monomial]
    split_ifs with hje
    · exfalso; subst hje; apply hne
      unfold TriSupport at hd ⊢; simp only [jetMon_zero, jetMon_one, jetMon_two]
      omega
    · simp
  intro e a hne
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero; intro d hd
  have hdtri : TriSupport D w t u d := by
    by_contra hnot
    have hp0 : P.coeff d = 0 := Polynomial.ext fun b => hP d b hnot
    exact MvPolynomial.mem_support_iff.mp hd hp0
  exact hmon d (P.coeff d) hdtri e a hne
private lemma localShear_localTrunc_eq {F : Type*} [Field F] (S : ℕ) (P : LocalJet F) :
    localTrunc F S (localShear F P) = localTrunc F S (localShear F (localTrunc F S P)) := by

  have hhi : ∀ Q : LocalJet F, (∀ e a, a < S → (Q.coeff e).coeff a = 0) →
      localTrunc F S (localShear F Q) = 0 := by
    intro Q hQ
    have hmon (d : Fin 3 →₀ ℕ) (a : ℕ) (ha : S ≤ a) :
        localTrunc F S (localShear F (MvPolynomial.monomial d (Polynomial.monomial a (1 : F)))) = 0 := by
      have hfactor : MvPolynomial.monomial d (Polynomial.monomial a (1 : F)) =
          MvPolynomial.C (Polynomial.monomial a (1 : F)) * MvPolynomial.monomial d 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      have hC : localShear F (MvPolynomial.C (Polynomial.monomial a (1 : F))) =
          MvPolynomial.C (Polynomial.monomial a (1 : F)) := by
        simp [localShear]
      rw [hfactor, map_mul, hC]
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
      rw [coeff_localTrunc]
      split_ifs with hb
      · rw [MvPolynomial.coeff_C_mul, Polynomial.monomial_one_right_eq_X_pow,
          Polynomial.coeff_X_pow_mul', if_neg (by omega)]
        simp
      · simp
    let shearF : LocalJet F →ₗ[F] LocalJet F := ((localShear F).restrictScalars F).toLinearMap
    change localTrunc F S (shearF Q) = 0
    have hQsum : Q = ∑ d ∈ Q.support, ∑ a ∈ (Q.coeff d).support,
        ((Q.coeff d).coeff a) • MvPolynomial.monomial d (Polynomial.monomial a (1 : F)) := by
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_sum]
      by_cases hd : d ∈ Q.support
      · rw [Finset.sum_eq_single d]
        · apply Polynomial.ext; intro a
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          by_cases ha : a ∈ (Q.coeff d).support
          · rw [Finset.sum_eq_single a]
            · simp [MvPolynomial.coeff_monomial]
            · intro b _ hba
              simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, hba]
            · intro h'; exact absurd ha h'
          · rw [Finset.sum_eq_zero]
            · exact Polynomial.notMem_support_iff.mp ha
            · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb)
              simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, hba]
        · intro d' _ hd'
          rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero fun b _ => by simp [MvPolynomial.coeff_monomial, hd']
        · intro h'; exact absurd hd h'
      · rw [Finset.sum_eq_zero]
        · exact MvPolynomial.notMem_support_iff.mp hd
        · intro d' hd'; have hde : d' ≠ d := fun h => hd (h ▸ hd')
          rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero fun b _ => by simp [MvPolynomial.coeff_monomial, hde]
    rw [hQsum, map_sum, map_sum]
    apply Finset.sum_eq_zero; intro d _
    rw [map_sum, map_sum]
    apply Finset.sum_eq_zero; intro a ha
    have hge : S ≤ a := by
      by_contra hlt; push Not at hlt
      exact Polynomial.mem_support_iff.mp ha (hQ d a hlt)
    rw [map_smul, map_smul, show localTrunc F S (shearF (MvPolynomial.monomial d (Polynomial.monomial a 1))) = 0 from hmon d a hge, smul_zero]
  have hdiff := hhi (P - localTrunc F S P) (fun e a ha => by
    rw [MvPolynomial.coeff_sub, Polynomial.coeff_sub, coeff_localTrunc, if_pos ha, sub_self])
  rw [map_sub, map_sub, sub_eq_zero] at hdiff
  exact hdiff

/-- The local image of one triangular support. -/
def box (S D w t u : ℕ) : Submodule L (LocalJet L) :=
  LinearMap.range (localOrdContact L S D w t u)
set_option maxSynthPendingDepth 16 in
theorem box_finite (S D w t u : ℕ) : Module.Finite L (box S D w t u) := by
    have hfin_loc : Module.Finite L (LocalTri L S D w t u) := by
      let idxSet := ((Finset.range (D + 1)) ×ˢ ((Finset.range (D + 1)) ×ˢ
        ((Finset.range (D + 1)) ×ˢ (Finset.range S)))).image fun p =>
        MvPolynomial.monomial (jetMon p.1 p.2.1 p.2.2.1) (Polynomial.monomial p.2.2.2 (1 : L))
      have hle : LocalTri L S D w t u ≤ Submodule.span L (idxSet : Set (LocalJet L)) := by
        intro P hP
        have hPsum : P = ∑ e ∈ P.support, ∑ a ∈ (P.coeff e).support,
            ((P.coeff e).coeff a) • MvPolynomial.monomial e (Polynomial.monomial a (1 : L)) := by
          apply MvPolynomial.ext; intro e
          rw [MvPolynomial.coeff_sum]
          by_cases he : e ∈ P.support
          · rw [Finset.sum_eq_single e]
            · apply Polynomial.ext; intro a
              rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
              by_cases ha : a ∈ (P.coeff e).support
              · rw [Finset.sum_eq_single a]
                · simp [MvPolynomial.coeff_monomial]
                · intro b _ hba
                  simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, hba]
                · intro h'; exact absurd ha h'
              · rw [Finset.sum_eq_zero]
                · exact Polynomial.notMem_support_iff.mp ha
                · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb)
                  simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, hba]
            · intro d _ hde
              rw [MvPolynomial.coeff_sum]
              exact Finset.sum_eq_zero fun b _ => by simp [MvPolynomial.coeff_monomial, hde]
            · intro h'; exact absurd he h'
          · rw [Finset.sum_eq_zero]
            · exact MvPolynomial.notMem_support_iff.mp he
            · intro d hd; have hde : d ≠ e := fun h => he (h ▸ hd)
              rw [MvPolynomial.coeff_sum]
              exact Finset.sum_eq_zero fun b _ => by simp [MvPolynomial.coeff_monomial, hde]
        rw [hPsum]
        refine Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun a ha =>
          Submodule.smul_mem _ _ ?_
        have hc : TriSupport D w t u e ∧ a < S := by
          by_contra hnot; exact Polynomial.mem_support_iff.mp ha (hP e a hnot)
        refine Submodule.subset_span (Finset.mem_image.mpr ⟨(e 0, e 1, e 2, a), ?_, ?_⟩)
        · simp only [Finset.mem_product, Finset.mem_range]; unfold TriSupport at hc; omega
        · apply congrArg (fun d => MvPolynomial.monomial d _); ext s; fin_cases s <;> simp
      haveI : Module.Finite L (Submodule.span L (idxSet : Set (LocalJet L))) :=
        Module.Finite.span_of_finite L (Finset.finite_toSet _)
      exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact LinearMap.finiteDimensional_range (localOrdContact L S D w t u)

/-- Support can be covered one monomial at a time by possibly different boxes. -/
private lemma in_image {S w u : ℕ} {ImType : Submodule L (LocalJet L)}
    (x r : L) (P : LocalJet L)
    (hP : ∀ e a, (P.coeff e).coeff a ≠ 0 →
      ∃ d t', TriSupport d w t' u e ∧ box S d w t' u ≤ ImType) :
    localTrunc L S (localShear L (localTrunc L S (localCenter x r P))) ∈ ImType := by
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  obtain ⟨a,ha⟩ : ∃ a, (P.coeff e).coeff a ≠ 0 := by
    by_contra! hn
    apply MvPolynomial.mem_support_iff.mp he
    ext a
    simp [hn]
  obtain ⟨d,t,he',hin⟩ := hP e a ha
  let Q := MvPolynomial.monomial e (P.coeff e)
  have hQ : ∀ e' a', ¬ TriSupport d w t u e' → (Q.coeff e').coeff a' = 0 := by
    intro e' a' hn
    have hne : e ≠ e' := fun eq => hn (eq ▸ he')
    simp [Q, MvPolynomial.coeff_monomial, hne]
  have hmem : localTrunc L S (localCenter x r Q) ∈ LocalTri L S d w t u := by
    intro e' a' hn
    rw [coeff_localTrunc]
    split_ifs with hlt
    · exact localCenter_preserves_tri x r hQ e' a' (fun ht => hn ⟨ht, hlt⟩)
    · rfl
  exact hin (show _ ∈ LinearMap.range (localOrdContact L S d w t u) from
    ⟨⟨localTrunc L S (localCenter x r Q),hmem⟩,rfl⟩)

set_option maxSynthPendingDepth 16 in
theorem cover_codim_le {D w t u A₀ A₁ S : ℕ} {U : Submodule L Source2}
    [Module.Finite L U] (hU : U ≤ TriRectAmbient D w t u A₀ A₁) (word : I → L)
    (ImType : Submodule L (LocalJet L)) [Module.Finite L ImType]
    (hcover : ∀ P ∈ U, ∀ e a s, coeffAt2 P e a s ≠ 0 →
      ∃ d t', TriSupport d w t' u e ∧ box S d w t' u ≤ ImType) :
    Module.finrank L U ≤
      Fintype.card I * ((A₀ + 1) * (A₁ + 1) * Module.finrank L ImType) +
        Module.finrank L (U ⊓ physical2 word S : Submodule L Source2) := by
  classical
  let RectSet : Finset (Fin 2 →₀ ℕ) :=
    ((Finset.range (A₀ + 1)) ×ˢ (Finset.range (A₁ + 1))).map
      ⟨fun p => Finsupp.equivFunOnFinite.symm ![p.1, p.2], by
        intro p₁ p₂ h
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        ext <;> simpa using (by first | exact h0 | exact h1)⟩
  have hRect_card : RectSet.card = (A₀ + 1) * (A₁ + 1) := by
    simp [RectSet]
  have hRect_mem (s : Fin 2 →₀ ℕ) : s ∈ RectSet ↔ RectParam A₀ A₁ s := by
    simp only [RectSet, Finset.mem_map, Finset.mem_product, Finset.mem_range,
      Function.Embedding.coeFn_mk, RectParam]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; simp; omega
    · rintro ⟨h0, h1⟩; refine ⟨(s 0, s 1), ⟨by omega, by omega⟩, ?_⟩
      ext j; fin_cases j <;> simp

  let φ_single (i : I) (s : RectSet) : U →ₗ[L] ImType :=
    { toFun := fun P =>
        let Qloc : LocalJet L := localTrunc L S (localCenter (nodeL i) (word i) (seedSliceLocal s.1 P.1))
        ⟨localTrunc L S (localShear L Qloc), in_image (w := w) (u := u)
          (nodeL i) (word i) (seedSliceLocal s.1 P.1)
          (fun e a hn => hcover P.1 P.2 e a s.1 (by rwa [← coeff_seedSliceLocal]))⟩
      map_add' := fun P Q => by
        apply Subtype.ext
        change localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
            (seedSliceLocal s.1 (P.1 + Q.1))))) =
          localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
            (seedSliceLocal s.1 P.1)))) +
          localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
            (seedSliceLocal s.1 Q.1))))
        simp only [map_add]
      map_smul' := fun c P => by
        apply Subtype.ext
        let shearL : LocalJet L →ₗ[L] LocalJet L := ((localShear L).restrictScalars L).toLinearMap
        change localTrunc L S (shearL (localTrunc L S (localCenter (nodeL i) (word i)
            (seedSliceLocal s.1 (c • P.1))))) =
          c • localTrunc L S (shearL (localTrunc L S (localCenter (nodeL i) (word i)
            (seedSliceLocal s.1 P.1))))
        simp only [map_smul] }
  let Φ : U →ₗ[L] (I → RectSet → ImType) :=
    LinearMap.pi fun i => LinearMap.pi fun s => φ_single i s
  have hker_le : Module.finrank L (LinearMap.ker Φ) ≤
      Module.finrank L (U ⊓ physical2 word S : Submodule L Source2) := by
    let incl : LinearMap.ker Φ →ₗ[L] (U ⊓ physical2 word S : Submodule L Source2) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          intro i e a s hlt
          by_cases hs : RectParam A₀ A₁ s
          · have hzero := congrFun (congrFun (LinearMap.mem_ker.mp x.2) i) ⟨s, (hRect_mem s).mpr hs⟩
            have hval : localTrunc L S (localShear L (localCenter (nodeL i) (word i)
                (seedSliceLocal s x.1.1))) = 0 := by
              have h1 := congrArg Subtype.val hzero
              change localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
                (seedSliceLocal s x.1.1)))) = 0 at h1
              rwa [← localShear_localTrunc_eq] at h1
            rw [← scaleR3_atPhysical_eq_localShear] at hval
            have hc := congrArg (fun H : LocalJet L => (H.coeff e).coeff (a + 3 * e 0)) hval
            rw [coeff_localTrunc, if_pos hlt, coeff_scaleR3, if_pos (by omega),
              Nat.add_sub_cancel, coeff_seedSliceLocal] at hc
            simpa using hc
          · have hslice0 : seedSliceLocal s x.1.1 = 0 := by
              apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro b
              rw [coeff_seedSliceLocal]
              simpa using hU x.1.2 d b s (fun hc => hs hc.2)
            have hsc := scaleR3_atPhysical_eq_localShear s (nodeL i) (word i) x.1.1
            rw [hslice0, map_zero, map_zero] at hsc
            have hc := congrArg (fun H : LocalJet L => (H.coeff e).coeff (a + 3 * e 0)) hsc
            rw [coeff_scaleR3, if_pos (by omega), Nat.add_sub_cancel, coeff_seedSliceLocal] at hc
            simpa using hc⟩
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
    have hinj : Function.Injective incl := fun x y h => by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : (U ⊓ physical2 word S : Submodule L Source2) => (z : Source2)) h
    haveI : Module.Finite L (U ⊓ physical2 word S : Submodule L Source2) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have htarget : Module.finrank L (I → RectSet → ImType) =
      Fintype.card I * ((A₀ + 1) * (A₁ + 1) * Module.finrank L ImType) := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, hRect_card]
  have hnull := Φ.finrank_range_add_finrank_ker
  have hrange_le : Module.finrank L (LinearMap.range Φ) ≤
      Fintype.card I * ((A₀ + 1) * (A₁ + 1) * Module.finrank L ImType) :=
    (LinearMap.range Φ).finrank_le.trans_eq htarget
  omega
end
end Atlas71.Crop
