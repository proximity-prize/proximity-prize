import ProximityPrize.SubmissionLower.LegacyPart165
import ProximityPrize.SubmissionLower.PluckerCentered
import ProximityPrize.SubmissionLower.SkyMass

set_option linter.all false
set_option Elab.async false

section UnitCropLocal
-- Local contact construction adapted from LegacyPart165, for unions of nested supports.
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
end UnitCropLocal

section UnitCropCover
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop
noncomputable section
open K1_14 (L)
open Koala7000.TriNodeRank

/-- Accumulate a linear cost over the removed corner of the support. -/
def fee (P : ℕ) (c r : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => fee P c r n + ((P : ℤ) - n) * (2 * (n + (1 : ℤ))) * (c + r * (n + (1 : ℤ)))

theorem fee_total (P : ℕ) (c r : ℤ) :
    6 * fee P c r P = (P : ℤ)*(P+1)*(P+2)*(2*c+(P+1)*r) := by
  have gen (n : ℕ) : 6 * fee P c r n =
      6*((P : ℤ)+1)*c*n*(n+1) + 2*((P+1)*r-c)*n*(n+1)*(2*n+1) - 3*r*n^2*(n+1)^2 := by
    induction n with
    | zero => simp [fee]
    | succ n ih =>
      rw [fee, mul_add, ih]
      push_cast
      ring
  rw [gen]
  ring

def keep (D w P n : ℕ) (e : Fin 3 →₀ ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ n → e 1 + e 2 = w-P+j → e 0 + e 1 + e 2 ≤ D - 2*j

/-- The image is covered by triangular images with decreasing degree limits. -/
def cover (S D w P : ℕ) : ℕ → Submodule L (LocalJet L)
  | 0 => box S D w (w-P) (w/2)
  | n+1 => box S (D-2*(n+1)) w (w-P+n+1) (w/2) ⊔ cover S D w P n

theorem cover_finite (S D w P n : ℕ) : Module.Finite L (cover S D w P n) := by
  induction n with
  | zero => exact box_finite _ _ _ _ _
  | succ n ih =>
    rw [cover]
    have := box_finite S (D-2*(n+1)) w (w-P+n+1) (w/2)
    infer_instance

theorem cover_support (S D w P n : ℕ) (e : Fin 3 →₀ ℕ)
    (he : TriSupport D w (w-P+n) (w/2) e) (hk : keep D w P n e) :
    ∃ d t', TriSupport d w t' (w/2) e ∧ box S d w t' (w/2) ≤ cover S D w P n := by
  induction n with
  | zero => exact ⟨D,w-P,he,le_rfl⟩
  | succ n ih =>
    rw [cover]
    by_cases h : e 1 + e 2 = w-P+n+1
    · have hdeg := hk (n+1) (by omega) le_rfl (by omega)
      refine ⟨D-2*(n+1),w-P+n+1,?_,le_sup_left⟩
      unfold TriSupport at he ⊢
      omega
    · obtain ⟨d,t,hd,hin⟩ := ih (by unfold TriSupport at he ⊢; omega)
        (fun j hj hjn => hk j hj (by omega))
      exact ⟨d,t,hd,hin.trans le_sup_right⟩

private theorem box_le {S d d' w t t' u : ℕ} (hd : d ≤ d') (ht : t ≤ t') :
    box S d w t u ≤ box S d' w t' u := by
  rintro _ ⟨⟨Q,hQ⟩,rfl⟩
  have hQ' : Q ∈ LocalTri L S d' w t' u := by
    intro e a hnot
    apply hQ e a
    rintro ⟨⟨hg,ha,hu,hw⟩,hS⟩
    exact hnot ⟨⟨hg.trans hd, ha.trans ht, hu, hw⟩,hS⟩
  exact ⟨⟨Q,hQ'⟩,rfl⟩

private theorem head_le (S D w P n : ℕ) :
    box S (D - 2*n) w (w-P+n) (w/2) ≤ cover S D w P n := by
  cases n with
  | zero => simp only [cover, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, le_refl]
  | succ n =>
    rw [cover]
    exact le_sup_left

private theorem box_rank (S D w t u : ℕ) :
    Module.finrank L (box S D w t u) = triRank S D w t u :=
  triOrdContact_finrank_eq L S D w t u

private theorem cover_step (S D w P n : ℕ) :
    Module.finrank L (cover S D w P (n+1)) +
      triRank S (D-2*(n+1)) w (w-P+n) (w/2) ≤
    triRank S (D-2*(n+1)) w (w-P+n+1) (w/2) + Module.finrank L (cover S D w P n) := by
  let U := box S (D-2*(n+1)) w (w-P+n+1) (w/2)
  let V := cover S D w P n
  have hu : Module.Finite L U := box_finite _ _ _ _ _
  have hv : Module.Finite L V := cover_finite _ _ _ _ _
  have hint : box S (D-2*(n+1)) w (w-P+n) (w/2) ≤ U ⊓ V :=
    le_inf (box_le le_rfl (by omega))
      ((box_le (show D-2*(n+1) ≤ D-2*n by omega) le_rfl).trans (head_le S D w P n))
  have h := Submodule.finrank_mono hint
  rw [box_rank] at h
  have he := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [← box_rank S (D-2*(n+1)) w (w-P+n+1) (w/2)]
  change Module.finrank L (U ⊔ V : Submodule L (LocalJet L)) + _ ≤ Module.finrank L U + Module.finrank L V
  rw [← he]
  exact Nat.add_le_add_left h _

def locBase (S D w P : ℕ) : ℤ := 2 * ((S : ℤ) + w - P - D) - 1

theorem cover_bound (S D w P n : ℕ) (hw : 2*P ≤ w) (hd : w + 2*P ≤ D)
    (hs : 2*S + 8*P ≤ w + 2*D) (hn : n ≤ P) :
    6 * (Module.finrank L (cover S D w P n) : ℤ) + fee P (locBase S D w P) 4 n ≤
      6 * (triRank S D w (w-P+n) (w/2) : ℤ) := by
  induction n with
  | zero => simp [cover, box_rank, fee]
  | succ n ih =>
    have hprev := ih (by omega)
    let d := D - 2*(n+1)
    let t := w-P+n+1
    have hdrop := rank_drop S d (2*(n+1)) w t (by unfold t; omega)
      (by unfold d; omega) (by unfold t; omega) (by unfold d t; omega)
    rw [show d + 2*(n+1) = D by unfold d; omega, show t - 1 = w-P+n by unfold t; omega] at hdrop
    have hstep : (Module.finrank L (cover S D w P (n+1)) : ℤ) +
        triRank S d w (w-P+n) (w/2) ≤
        triRank S d w t (w/2) + (Module.finrank L (cover S D w P n) : ℤ) := by
      exact_mod_cast cover_step S D w P n
    have ht : (t : ℤ) = w - (P : ℤ) + n + 1 := by unfold t; omega
    have hdeg : (d : ℤ) = D - 2 * (n + (1 : ℤ)) := by unfold d; omega
    rw [ht, hdeg] at hdrop
    rw [fee]
    change _ ≤ 6 * (triRank S D w t (w/2) : ℤ)
    unfold locBase at hprev ⊢
    push_cast at hdrop
    linarith only [hdrop,hstep,hprev]

end
end Atlas71.Crop
end UnitCropCover

section UnitCropStrip
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop
noncomputable section
open K1_14 (L)
open Koala6971.Order2 (Source2 coeffAt2 coeffAt2_add coeffAt2_smul grade2 jetOrder2)
open Koala7000.TriNodeRank Koala7000.Plucker
open scoped Classical

def floorDeg (w P shift : ℕ) (U : Submodule L Source2) : Prop :=
  ∀ F ∈ U, ∀ e ∈ F.support, w-P ≤ e 1 + e 2 → shift ≤ (F.coeff e).natDegree

private def factors (A B : ℕ) : ℤ := ((A : ℤ) + 1) * (B + 1)
private def cost (A B w t k W q shift : ℕ) : ℤ :=
  factors A B * ((w : ℤ) - t + 1) * ((W : ℤ) + w - shift - q * (k : ℤ))

/-- Delete the slice of grade q and derivative degree t. Only coordinates
at or above the degree floor have to be recorded. -/
private theorem remove_grade (D A B w P t k W q shift : ℕ)
    (hq : q ≤ D) (ht : t ≤ w) (hP : w-P ≤ t) (hW : D*k + shift ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B k W)
    (hmin : floorDeg w P shift U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    (Module.finrank L U : ℤ) ≤ Module.finrank L V + cost A B w t k W q shift ∧
    ∀ F ∈ V, ∀ e ∈ F.support, e 1 + e 2 = t → grade2 e ≠ q := by
  let card := W + w - shift - q*k
  let J := Fin (A+1) × Fin (B+1) × Fin (w-t+1) × Fin card
  let exp (r : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![q-t,t-r,r]
  let seed (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i,j]
  let Φ : U →ₗ[L] (J → L) :=
    { toFun := fun F x => coeffAt2 F.1 (exp x.2.2.1) (shift+x.2.2.2) (seed x.1 x.2.1)
      map_add' := fun F G => by
        funext x
        exact coeffAt2_add _ _ _ _ _
      map_smul' := fun c F => by
        funext x
        exact coeffAt2_smul _ _ _ _ _ }
  let embed : LinearMap.ker Φ →ₗ[L] Source2 := U.subtype.comp (LinearMap.ker Φ).subtype
  have hinj : Function.Injective embed := by
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  refine ⟨LinearMap.range embed, ?_, ?_, ?_⟩
  · rintro F ⟨x,rfl⟩
    exact x.1.2
  · have hnull := Φ.finrank_range_add_finrank_ker
    have hrange := (LinearMap.range Φ).finrank_le
    have heq : (Module.finrank L (J → L) : ℤ) = cost A B w t k W q shift := by
      have hcard : (card : ℤ) = (W : ℤ) + w - shift - q*(k : ℤ) := by
        have hqk := Nat.mul_le_mul_right k hq
        unfold card
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Module.finrank_self, mul_one, J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub ht, hcard, cost, factors]
      ring
    rw [LinearMap.finrank_range_of_inj hinj, ← heq]
    omega
  · rintro F ⟨x,rfl⟩ e he ht' hq'
    let F := x.1.1
    have hF : F ∈ U := x.1.2
    change e ∈ F.support at he
    let a := (F.coeff e).natDegree
    have ha : shift ≤ a := hmin F hF e he (ht' ▸ hP)
    have hlead : (F.coeff e).coeff a ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
    obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr hlead
    have hne : coeffAt2 F e a s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hel : triWeightedEligible D w w (w/2) A B k W e a s := by
      by_contra hn
      exact hne (hU hF e a s hn)
    obtain ⟨⟨_,_,_,hww⟩,⟨h0,h1⟩,hdeg⟩ := hel
    rw [hq'] at hdeg
    unfold jetOrder2 at hdeg
    let j : J := (⟨s 0,by omega⟩,⟨s 1,by omega⟩,⟨e 2,by omega⟩,⟨a-shift,by unfold card; omega⟩)
    have h0' := congrFun (LinearMap.mem_ker.mp x.2) j
    change coeffAt2 F (exp (e 2)) (shift+(a-shift)) (seed (s 0) (s 1)) = 0 at h0'
    have heq : exp (e 2) = e := by
      unfold grade2 at hq'
      ext i
      fin_cases i <;> simp [exp] <;> omega
    have heq' : seed (s 0) (s 1) = s := by
      ext i
      fin_cases i <;> simp [seed]
    rw [heq,heq',Nat.add_sub_of_le ha] at h0'
    exact hne h0'

private theorem remove_strip (D A B w P t k W d m shift : ℕ)
    (hd : d + m ≤ D) (ht : t ≤ w) (hP : w-P ≤ t) (hW : D*k + shift ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B k W)
    (hmin : floorDeg w P shift U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    2 * (Module.finrank L U : ℤ) ≤ 2 * Module.finrank L V +
      factors A B * ((w : ℤ) - t + 1) * m * (2 * ((W : ℤ) + w - shift) - k*(2*(d:ℤ)+m+1)) ∧
    ∀ F ∈ V, ∀ e ∈ F.support, e 1 + e 2 = t → grade2 e ≤ d+m → grade2 e ≤ d := by
  induction m with
  | zero => exact ⟨U,le_rfl,by simp,fun _ _ _ _ _ h => h⟩
  | succ m ih =>
    obtain ⟨V,hV,hstep,hkeep⟩ := ih (by omega)
    have : Module.Finite L V := Module.Finite.of_injective (Submodule.inclusion hV)
      (Submodule.inclusion_injective hV)
    obtain ⟨V',hV',hstep',hkeep'⟩ := remove_grade D A B w P t k W (d+m+1) shift
      (by omega) ht hP hW V (hV.trans hU) (fun F hF => hmin F (hV hF))
    refine ⟨V',hV'.trans hV,?_,?_⟩
    · unfold cost at hstep'
      push_cast at hstep' ⊢
      linarith only [hstep,hstep']
    · intro F hF e he htop hdeg
      have hne := hkeep' F hF e he htop
      exact hkeep F (hV' hF) e he htop (by omega)

def ambBase (D w k W shift : ℕ) : ℤ := 2 * ((W : ℤ) + w - shift) - k*(2*(D:ℤ)+1)

theorem remove_corner (D A B w P k W n shift : ℕ)
    (hd : 2*P ≤ D) (hw : P ≤ w) (hn : n ≤ P) (hW : D*k + shift ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B k W)
    (hmin : floorDeg w P shift U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    2 * (Module.finrank L U : ℤ) ≤ 2 * Module.finrank L V +
      ((A : ℤ) + 1) * (B+1) * fee P (ambBase D w k W shift) (2*k) n ∧
    ∀ F ∈ V, ∀ e ∈ F.support, keep D w P n e := by
  induction n with
  | zero => exact ⟨U,le_rfl,by simp [fee],fun _ _ _ _ _ _ _ => by omega⟩
  | succ n ih =>
    obtain ⟨V,hV,hstep,hkeep⟩ := ih (by omega)
    have : Module.Finite L V := Module.Finite.of_injective (Submodule.inclusion hV)
      (Submodule.inclusion_injective hV)
    let t := w-P+n+1
    let d := D-2*(n+1)
    obtain ⟨V',hV',hstep',hkeep'⟩ := remove_strip D A B w P t k W d (2*(n+1)) shift
      (by unfold d; omega) (by unfold t; omega) (by unfold t; omega) hW V (hV.trans hU)
      (fun F hF => hmin F (hV hF))
    refine ⟨V',hV'.trans hV,?_,?_⟩
    · have ht : (t : ℤ) = w - (P : ℤ) + n + 1 := by unfold t; omega
      have hdeg : (d : ℤ) = D - 2 * (n + (1 : ℤ)) := by unfold d; omega
      rw [ht,hdeg] at hstep'
      unfold factors at hstep'
      rw [fee]
      unfold ambBase at hstep ⊢
      push_cast at hstep'
      linarith only [hstep,hstep']
    · intro F hF e he j hj hjn ht
      by_cases h : j ≤ n
      · exact hkeep F (hV' hF) e he j hj h ht
      have hj' : j = n+1 := by omega
      subst j
      have hdeg : grade2 e ≤ D := by
        have hlead := Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
        obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr hlead
        have hel : triWeightedEligible D w w (w/2) A B k W e (F.coeff e).natDegree s := by
          by_contra hnot
          exact MvPolynomial.mem_support_iff.mp hs (hU (hV (hV' hF)) e _ s hnot)
        exact hel.1.1
      exact hkeep' F hF e he ht (by unfold d; omega)

end
end Atlas71.Crop
end UnitCropStrip

section UnitCropPhysical
-- Two-pole accounting adapted from SkyMass with physical contact imposed last.
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop
noncomputable section
open K1 (I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Koala6971.Order2 (Source2 physical2 coeffAt2)
open Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Physical (balance impose)
open scoped Classical

/-- Thirty-six times the gain per seed monomial. -/
def rebate (S D w P k W shift : ℕ) : ℤ :=
  (P : ℤ)*(P+1)*(P+2) *
    ((Fintype.card I : ℤ)*(2*locBase S D w P + (P+1)*4) -
      3*(2*ambBase D w k W shift + (P+1)*(2*k)))

theorem contact_bound (S D w P k W shift A B : ℕ) (word : I → L)
    (hw : 2*P ≤ w) (hd : w + 2*P ≤ D)
    (hs : 2*S + 8*P ≤ w + 2*D) (hW : D*k + shift ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B k W)
    (hmin : floorDeg w P shift U) :
    36 * (Module.finrank L U : ℤ) + ((A : ℤ)+1)*(B+1)*rebate S D w P k W shift ≤
      36 * ((Fintype.card I : ℤ) * ((A+1 : ℤ)*(B+1)*triRank S D w w (w/2)) +
          (Module.finrank L (U ⊓ physical2 word S : Submodule L Source2) : ℤ)) := by
  obtain ⟨V,hV,hcost,hkeep⟩ := remove_corner D A B w P k W P shift (by omega) (by omega)
    le_rfl hW U hU hmin
  have : Module.Finite L V := Module.Finite.of_injective (Submodule.inclusion hV)
    (Submodule.inclusion_injective hV)
  have : Module.Finite L (cover S D w P P) := cover_finite _ _ _ _ _
  have hrect := (hV.trans hU).trans (triWeightedAmbient_le_rect D w w (w/2) A B k W)
  have hcontact := cover_codim_le (S:=S) hrect word (cover S D w P P) (by
    intro F hF e a s hne
    have he : e ∈ F.support := by
      by_contra hn
      exact hne (by simp [coeffAt2, MvPolynomial.notMem_support_iff.mp hn])
    have ht : TriSupport D w w (w/2) e := by
      by_contra hn
      exact hne (hrect hF e a s (fun h => hn h.1))
    exact cover_support S D w P P e (by rwa [Nat.sub_add_cancel (by omega)]) (hkeep F hF e he))
  have hmon : Module.finrank L (V ⊓ physical2 word S : Submodule L Source2) ≤
      Module.finrank L (U ⊓ physical2 word S : Submodule L Source2) :=
    Submodule.finrank_mono (inf_le_inf_right _ hV)
  have hcod : (Module.finrank L V : ℤ) ≤
      (Fintype.card I : ℤ)*((A+1 : ℤ)*(B+1)*Module.finrank L (cover S D w P P)) +
        (Module.finrank L (U ⊓ physical2 word S : Submodule L Source2) : ℤ) := by
    exact_mod_cast hcontact.trans (Nat.add_le_add_left hmon _)
  have hrank := cover_bound S D w P P hw hd hs le_rfl
  rw [Nat.sub_add_cancel (show P ≤ w by omega)] at hrank
  have hloc := mul_le_mul_of_nonneg_left hrank
    (show 0 ≤ (Fintype.card I : ℤ) * ((A+1 : ℤ)*(B+1)) by positivity)
  have hsum := congrArg (fun x : ℤ => (Fintype.card I : ℤ) * ((A+1 : ℤ)*(B+1)) * x)
    (fee_total P (locBase S D w P) 4)
  have hsum' := congrArg (fun x : ℤ => ((A+1 : ℤ)*(B+1)) * x)
    (fee_total P (ambBase D w k W shift) (2*k))
  unfold rebate
  linarith only [hcost,hcod,hloc,hsum,hsum']

def bothPoles {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole) (D w g f A B k W : ℕ) :=
  TriWeightedAmbient D w w (w/2) A B k W ⊓ singleBlockPoleSliceSpace Crt 0 (D+w) g ⊓
    singleBlockPoleSliceSpace Crt 1 (D+w) f

theorem physical_rank_up
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w g f A B P shift : ℕ)
    (hw : 2*P ≤ w) (hd : w + 2*P ≤ D) (hs : 2*S + 8*P ≤ w + 2*D)
    (hW : D*k + shift ≤ S*T+2*h*(D+w)+w)
    (hmin : floorDeg w P shift (bothPoles Crt D w g f A B k (S*T+2*h*(D+w)))) :
    36 * balance h S T k D w w (w/2) g f A B +
      ((A:ℤ)+1)*(B+1)*rebate S D w P k (S*T+2*h*(D+w)) shift ≤
      36 * (Module.finrank L ↥(TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓
          impose Crt word S D w g f) : ℤ) := by
  let t := w
  let u := w/2
  let Amb := TriWeightedAmbient D w t u A B k (S * T + 2 * h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A B k (S * T + 2 * h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb
  have hU1_le : U1 ≤ TriRectAmbient D w t u A B :=
    triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w))
  have hcodim2 := singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A B hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  have : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ TriRectAmbient D w t u A B := inf_le_left.trans hU1_le
  have hcodim3 := singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D + w) D w t u f A B hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let U3 : Submodule L Source2 := U2 ⊓ singleBlockPoleSliceSpace Crt 1 (D + w) f
  have hsub (A g : ℕ) : (((A + 1) * (D + w) * triCount D w t u - ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) := by
    set P0 := (A + 1) * pluckerU D w t u (D + w) g
    set G0 := pluckerG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := simple_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      have := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    change ((M0 - (P0 - G0) : ℕ) : ℤ) ≤ _
    have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
    have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
    rw [← hP0, ← hM0]; omega
  have hc2 : (Module.finrank L U1 : ℤ) ≤
      ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
        ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
      (Module.finrank L U2 : ℤ) := by
    exact_mod_cast hcodim2
  have hc3 : (Module.finrank L U2 : ℤ) ≤
      ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
        ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) +
      (Module.finrank L U3 : ℤ) := by
    exact_mod_cast hcodim3
  have h2 : ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
        ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
      ((B + 1 : ℤ) * (h : ℤ)) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
        ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
    mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
  have h3 : ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
        ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) ≤
      ((A + 1 : ℤ) * (h : ℤ)) * ((B + 1 : ℤ) * (D + w) * triCount D w t u -
        ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f)) :=
    mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
  have hdim_Amb' : ((A + 1 : ℤ) * (B + 1 : ℤ)) *
      (((S : ℤ) * T + 2 * (h : ℤ) * (D + w)) * triCount D w t u -
        (k : ℤ) * triDegreeSum D w t u + triIndexSum D w t u) ≤ (Module.finrank L Amb : ℤ) := by
    push_cast at hdim_Amb
    exact hdim_Amb
  have hU3 : U3 ≤ Amb := inf_le_left.trans inf_le_left
  have : Module.Finite L U3 := Module.Finite.of_injective (Submodule.inclusion hU3)
    (Submodule.inclusion_injective hU3)
  have hcod := contact_bound S D w P k (S*T+2*h*(D+w)) shift A B word hw hd hs hW U3 hU3 hmin
  have heq :
      (TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓ impose Crt word S D w g f) =
        U3 ⊓ physical2 word S := by
    ext F
    constructor
    · intro hp
      exact ⟨⟨⟨hp.1,hp.2.1.2⟩,hp.2.2⟩,hp.2.1.1⟩
    · intro hp
      exact ⟨hp.1.1.1,⟨⟨hp.2,hp.1.1.2⟩,hp.1.2⟩⟩
  rw [heq]
  unfold balance
  dsimp only [U1, t, u] at hc2 hc3 h2 h3 hdim_Amb'
  linarith only [hcod, hc2, hc3, h2, h3, hdim_Amb']

end
end Atlas71.Crop
end UnitCropPhysical

section UnitCropPole
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Pole
noncomputable section
open K1_14 (L)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift)
open Koala6971.Order2 (Source2 RawSource2 hasse2 coeffAt2)
open Koala7000.TriNodeRank Koala7000.Plucker
open scoped Classical

def embed := Polynomial.mapRingHom (algebraMap SeedPoly SeedField)
def liftBlock (H : Polynomial L) := H.map (algebraMap L SeedField)

theorem forward_eq (H : Polynomial L) (G : Polynomial SeedField) :
    (forward2Gen H G).toRingHom =
      (fwd (liftBlock H) (liftBlock H).derivative (hasse2 (liftBlock H))
        G G.derivative (hasse2 G)).comp (MvPolynomial.map embed) := by
  apply MvPolynomial.ringHom_ext
  · intro p
    change forward2Gen H G (MvPolynomial.C p) = _
    rw [RingHom.comp_apply, MvPolynomial.map_C, fwd, MvPolynomial.eval₂Hom_C]
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p) = _
    rw [MvPolynomial.eval₂Hom_C]
    rfl
  · intro i
    change forward2Gen H G (MvPolynomial.X i) = _
    rw [RingHom.comp_apply, MvPolynomial.map_X, fwd, MvPolynomial.eval₂Hom_X']
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i) = _
    rw [MvPolynomial.eval₂Hom_X']
    rfl

theorem weighted_small {D w A B k W : ℕ} {F : Source2}
    (hF : F ∈ TriWeightedAmbient D w w (w/2) A B k W) :
    small (MvPolynomial.map embed F) (D+w) := by
  intro e he
  have he' : F.coeff e ≠ 0 := by
    intro h
    exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_map,h,map_zero])
  have hlead := Polynomial.leadingCoeff_ne_zero.mpr he'
  obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr hlead
  have hel : triWeightedEligible D w w (w/2) A B k W e (F.coeff e).natDegree s := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hs (hF e _ s hnot)
  have hh := hel.1
  unfold TriSupport at hh
  unfold wt
  omega

theorem pole_one {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (i : Fin 2) (n g : ℕ) {F : Source2} (hF : small (MvPolynomial.map embed F) n)
    (hp : F ∈ singleBlockPoleSliceSpace Crt i n g) (e : Exp) :
    liftBlock (Dpole.block i) ^ idx e ∣ embed (F.coeff e) := by
  have h := (mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hp) 0 (Nat.zero_le _)
  rw [Koala7054.Contact.hasse_id] at h
  let G := singleLift i Crt
  let H := liftBlock (Dpole.block i)
  change (MvPolynomial.C (H ^ n) : RawSource2) ∣
    (forward2Gen (Dpole.block i) G).toRingHom F at h
  rw [forward_eq,RingHom.comp_apply] at h
  have hh : H ≠ 0 := ((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
  have hd := div_of_fwd H H.derivative (hasse2 H) G G.derivative (hasse2 G) hh hF h e
  rw [MvPolynomial.coeff_map] at hd
  exact hd

theorem pole_floor {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (D w g f A B k W P : ℕ) :
    floorDeg w P (2*h*(w-P)) (bothPoles Crt D w g f A B k W) := by
  intro F hF e he htop
  have hsmall := weighted_small hF.1.1
  let H := fun i : Fin 2 => liftBlock (Dpole.block i)
  have hm (i : Fin 2) : H i ≠ 0 := ((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
  have hdeg (i : Fin 2) : (H i).natDegree = h := by
    unfold H liftBlock
    rw [Polynomial.natDegree_map,Dpole.degree]
  have hc : IsCoprime (H 0) (H 1) :=
    Dpole.coprime.map (Polynomial.mapRingHom (algebraMap L SeedField))
  have hd : H 0 ^ idx e * H 1 ^ idx e ∣ embed (F.coeff e) :=
    (hc.pow (m:=idx e) (n:=idx e)).mul_dvd
      (pole_one Crt 0 (D+w) g hsmall hF.1.2 e)
      (pole_one Crt 1 (D+w) f hsmall hF.2 e)
  have hinj : Function.Injective embed :=
    Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField)
  have hnz : embed (F.coeff e) ≠ 0 :=
    (map_ne_zero_iff embed hinj).mpr (MvPolynomial.mem_support_iff.mp he)
  have hbound := Polynomial.natDegree_le_of_dvd hd hnz
  rw [Polynomial.natDegree_mul (pow_ne_zero _ (hm 0)) (pow_ne_zero _ (hm 1)),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,hdeg,hdeg] at hbound
  have hle : (embed (F.coeff e)).natDegree ≤ (F.coeff e).natDegree :=
    Polynomial.natDegree_map_le
  have hi : w-P ≤ idx e := by unfold idx; omega
  linarith only [hbound,hle,Nat.mul_le_mul_left h hi]

end
end Atlas71.Crop.Pole
end UnitCropPole

section UnitDiagPhysical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Diag
noncomputable section
open K1_14 (L)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift)
open Koala6971.Order2 (Source2 RawSource2 hasse2 grade2)
open Koala7000.TriNodeRank Koala7000.Plucker Atlas71.Crop.Pole
open scoped Classical

def floorTop (n c : ℕ) (U : Submodule L Source2) : Prop :=
  ∀ F ∈ U, ∀ e ∈ F.support, top F e → c*(n-grade2 e) ≤ (F.coeff e).natDegree

theorem one_top {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (i : Fin 2) (n g : ℕ) {F : Source2}
    (hp : F ∈ singleBlockPoleSliceSpace Crt i n g) (e : Exp)
    (he : e ∈ F.support) (ht : top F e) :
    liftBlock (Dpole.block i) ^ (n-grade2 e) ∣ embed (F.coeff e) := by
  have h := (mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hp) 0 (Nat.zero_le _)
  rw [Koala7054.Contact.hasse_id] at h
  let G := singleLift i Crt
  let H := liftBlock (Dpole.block i)
  change (MvPolynomial.C (H ^ n) : RawSource2) ∣
    (forward2Gen (Dpole.block i) G).toRingHom F at h
  rw [forward_eq,RingHom.comp_apply] at h
  have hh : H ≠ 0 := ((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
  have hinj : Function.Injective embed :=
    Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField)
  have he' : e ∈ (MvPolynomial.map embed F).support := by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map]
    exact (map_ne_zero_iff embed hinj).mpr (MvPolynomial.mem_support_iff.mp he)
  have ht' : top (MvPolynomial.map embed F) e := by
    intro d hd ha
    apply ht _ _ ha
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] at hd
    exact MvPolynomial.mem_support_iff.mpr ((map_ne_zero_iff embed hinj).mp hd)
  obtain ⟨Q,hQ⟩ := h
  have hc := congrArg (fun T : RawSource2 => T.coeff e) hQ
  change (fwd H H.derivative (hasse2 H) G G.derivative (hasse2 G)
      (MvPolynomial.map embed F)).coeff e = (MvPolynomial.C (H ^ n) * Q).coeff e at hc
  rw [top_coeff _ _ _ _ _ _ _ e he' ht',MvPolynomial.coeff_map,MvPolynomial.coeff_C_mul] at hc
  by_cases hn : grade2 e ≤ n
  · refine ⟨Q.coeff e,mul_left_cancel₀ (pow_ne_zero (grade2 e) hh) ?_⟩
    change H ^ grade2 e * embed (F.coeff e) = H ^ grade2 e * (H ^ (n-grade2 e) * Q.coeff e)
    rw [hc,← mul_assoc,← pow_add,Nat.add_sub_of_le hn]
  · rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact one_dvd _

theorem both_top {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (D w g f A B k W : ℕ) :
    floorTop (D+w) (2*h) (bothPoles Crt D w g f A B k W) := by
  intro F hF e he ht
  let H := fun i : Fin 2 => liftBlock (Dpole.block i)
  have hm (i : Fin 2) : H i ≠ 0 := ((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
  have hdeg (i : Fin 2) : (H i).natDegree = h := by
    unfold H liftBlock
    rw [Polynomial.natDegree_map,Dpole.degree]
  have hc : IsCoprime (H 0) (H 1) :=
    Dpole.coprime.map (Polynomial.mapRingHom (algebraMap L SeedField))
  have hd : H 0 ^ (D+w-grade2 e) * H 1 ^ (D+w-grade2 e) ∣ embed (F.coeff e) :=
    (hc.pow (m:=D+w-grade2 e) (n:=D+w-grade2 e)).mul_dvd
      (one_top Crt 0 (D+w) g hF.1.2 e he ht)
      (one_top Crt 1 (D+w) f hF.2 e he ht)
  have hinj : Function.Injective embed :=
    Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField)
  have hnz : embed (F.coeff e) ≠ 0 :=
    (map_ne_zero_iff embed hinj).mpr (MvPolynomial.mem_support_iff.mp he)
  have hbound := Polynomial.natDegree_le_of_dvd hd hnz
  rw [Polynomial.natDegree_mul (pow_ne_zero _ (hm 0)) (pow_ne_zero _ (hm 1)),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,hdeg,hdeg] at hbound
  have hle : (embed (F.coeff e)).natDegree ≤ (F.coeff e).natDegree :=
    Polynomial.natDegree_map_le
  linarith only [hbound,hle]

end
end Atlas71.Crop.Diag

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Diag
noncomputable section
open K1_14 (L)
open Koala6971.Order2 (Source2 coeffAt2 coeffAt2_add coeffAt2_smul grade2 jetOrder2)
open Koala7000.TriNodeRank Koala7000.Plucker
open scoped Classical

private def factors (A B : ℕ) : ℤ := ((A : ℤ) + 1) * (B + 1)
private def cost (A B w t k W q : ℕ) : ℤ :=
  factors A B * ((w : ℤ) - t + 1) * ((W : ℤ) + w - q * (k : ℤ))

/-- Delete the slice of grade q and derivative degree t. Only coordinates
at or above the degree floor have to be recorded. -/
private theorem remove_grade (D A B w P t k W q c : ℕ)
    (hq : q ≤ D) (ht : t ≤ w) (hP : w-P ≤ t) (hW : D*k ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
    (hmin : floorTop (D+w) c U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    (Module.finrank L U : ℤ) ≤ Module.finrank L V + cost A B w t k W q ∧
    ∀ F ∈ V, ∀ e ∈ F.support, top F e → e 1 + e 2 = t → grade2 e ≠ q := by
  let shift := c*(D+w-q)
  let card := W + w - q*k
  let J := Fin (A+1) × Fin (B+1) × Fin (w-t+1) × Fin card
  let exp (r : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![q-t,t-r,r]
  let seed (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i,j]
  let Φ : U →ₗ[L] (J → L) :=
    { toFun := fun F x => coeffAt2 F.1 (exp x.2.2.1) (shift+x.2.2.2) (seed x.1 x.2.1)
      map_add' := fun F G => by
        funext x
        exact coeffAt2_add _ _ _ _ _
      map_smul' := fun c F => by
        funext x
        exact coeffAt2_smul _ _ _ _ _ }
  let embed : LinearMap.ker Φ →ₗ[L] Source2 := U.subtype.comp (LinearMap.ker Φ).subtype
  have hinj : Function.Injective embed := by
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  refine ⟨LinearMap.range embed, ?_, ?_, ?_⟩
  · rintro F ⟨x,rfl⟩
    exact x.1.2
  · have hnull := Φ.finrank_range_add_finrank_ker
    have hrange := (LinearMap.range Φ).finrank_le
    have heq : (Module.finrank L (J → L) : ℤ) = cost A B w t k W q := by
      have hcard : (card : ℤ) = (W : ℤ) + w - q*(k : ℤ) := by
        have hqk := Nat.mul_le_mul_right k hq
        unfold card
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Module.finrank_self, mul_one, J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub ht, hcard, cost, factors]
      ring
    rw [LinearMap.finrank_range_of_inj hinj, ← heq]
    omega
  · rintro F ⟨x,rfl⟩ e he hm ht' hq'
    let F := x.1.1
    have hF : F ∈ U := x.1.2
    change e ∈ F.support at he
    let a := (F.coeff e).natDegree
    have ha : shift ≤ a := by
      have h := hmin F hF e he hm
      rw [hq'] at h
      exact h
    have hlead : (F.coeff e).coeff a ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
    obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr hlead
    have hne : coeffAt2 F e a s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hel : triWeightedEligible D w w (w/2) A B (k+c) (W+c*(D+w)) e a s := by
      by_contra hn
      exact hne (hU hF e a s hn)
    obtain ⟨⟨_,_,_,hww⟩,⟨h0,h1⟩,hdeg⟩ := hel
    rw [hq'] at hdeg
    unfold jetOrder2 at hdeg
    rw [Nat.mul_add] at hdeg
    have hf : shift + q*c = c*(D+w) := by
      unfold shift
      rw [mul_comm q c,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    let j : J := (⟨s 0,by omega⟩,⟨s 1,by omega⟩,⟨e 2,by omega⟩,⟨a-shift,by unfold card; omega⟩)
    have h0' := congrFun (LinearMap.mem_ker.mp x.2) j
    change coeffAt2 F (exp (e 2)) (shift+(a-shift)) (seed (s 0) (s 1)) = 0 at h0'
    have heq : exp (e 2) = e := by
      unfold grade2 at hq'
      ext i
      fin_cases i <;> simp [exp] <;> omega
    have heq' : seed (s 0) (s 1) = s := by
      ext i
      fin_cases i <;> simp [seed]
    rw [heq,heq',Nat.add_sub_of_le ha] at h0'
    exact hne h0'

private theorem remove_strip (D A B w P t k W d m c : ℕ)
    (hd : d + m ≤ D) (ht : t ≤ w) (hP : w-P ≤ t) (hW : D*k ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
    (hmin : floorTop (D+w) c U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    2 * (Module.finrank L U : ℤ) ≤ 2 * Module.finrank L V +
      factors A B * ((w : ℤ) - t + 1) * m * (2 * ((W : ℤ) + w) - k*(2*(d:ℤ)+m+1)) ∧
    ∀ F ∈ V, ∀ e ∈ F.support, top F e → e 1 + e 2 = t → grade2 e ≤ d+m → grade2 e ≤ d := by
  induction m with
  | zero => exact ⟨U,le_rfl,by simp,fun _ _ _ _ _ _ h => h⟩
  | succ m ih =>
    obtain ⟨V,hV,hstep,hkeep⟩ := ih (by omega)
    have : Module.Finite L V := Module.Finite.of_injective (Submodule.inclusion hV)
      (Submodule.inclusion_injective hV)
    obtain ⟨V',hV',hstep',hkeep'⟩ := remove_grade D A B w P t k W (d+m+1) c
      (by omega) ht hP hW V (hV.trans hU) (fun F hF => hmin F (hV hF))
    refine ⟨V',hV'.trans hV,?_,?_⟩
    · unfold cost at hstep'
      push_cast at hstep' ⊢
      linarith only [hstep,hstep']
    · intro F hF e he hm htop hdeg
      have hne := hkeep' F hF e he hm htop
      exact hkeep F (hV' hF) e he hm htop (by omega)

theorem remove_corner (D A B w P k W n c : ℕ)
    (hd : 2*P ≤ D) (hw : P ≤ w) (hn : n ≤ P) (hW : D*k ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
    (hmin : floorTop (D+w) c U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    2 * (Module.finrank L U : ℤ) ≤ 2 * Module.finrank L V +
      ((A : ℤ) + 1) * (B+1) * fee P (ambBase D w k W 0) (2*k) n ∧
    ∀ F ∈ V, ∀ e ∈ F.support, top F e → keep D w P n e := by
  induction n with
  | zero => exact ⟨U,le_rfl,by simp [fee],fun _ _ _ _ _ _ _ _ => by omega⟩
  | succ n ih =>
    obtain ⟨V,hV,hstep,hkeep⟩ := ih (by omega)
    have : Module.Finite L V := Module.Finite.of_injective (Submodule.inclusion hV)
      (Submodule.inclusion_injective hV)
    let t := w-P+n+1
    let d := D-2*(n+1)
    obtain ⟨V',hV',hstep',hkeep'⟩ := remove_strip D A B w P t k W d (2*(n+1)) c
      (by unfold d; omega) (by unfold t; omega) (by unfold t; omega) hW V (hV.trans hU)
      (fun F hF => hmin F (hV hF))
    refine ⟨V',hV'.trans hV,?_,?_⟩
    · have ht : (t : ℤ) = w - (P : ℤ) + n + 1 := by unfold t; omega
      have hdeg : (d : ℤ) = D - 2 * (n + (1 : ℤ)) := by unfold d; omega
      rw [ht,hdeg] at hstep'
      unfold factors at hstep'
      rw [fee]
      unfold ambBase at hstep ⊢
      simp only [Nat.cast_zero,sub_zero] at hstep ⊢
      push_cast at hstep'
      linarith only [hstep,hstep']
    · intro F hF e he hm j hj hjn ht
      by_cases h : j ≤ n
      · exact hkeep F (hV' hF) e he hm j hj h ht
      have hj' : j = n+1 := by omega
      subst j
      have hdeg : grade2 e ≤ D := by
        have hlead := Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
        obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr hlead
        have hel : triWeightedEligible D w w (w/2) A B (k+c) (W+c*(D+w)) e (F.coeff e).natDegree s := by
          by_contra hnot
          exact MvPolynomial.mem_support_iff.mp hs (hU (hV (hV' hF)) e _ s hnot)
        exact hel.1.1
      exact hkeep' F hF e he hm ht (by unfold d; omega)

open Atlas71.Crop.Pole (wt)

theorem keep_all {D w P : ℕ} (hw : P ≤ w) (F : Source2)
    (hu : ∀ e ∈ F.support, e 1 + e 2 ≤ w)
    (hk : ∀ e ∈ F.support, top F e → keep D w P P e) :
    ∀ e ∈ F.support, keep D w P P e := by
  intro e he
  let V := F.support.filter (fun d => above d e)
  have he' : e ∈ V := Finset.mem_filter.mpr ⟨he,le_rfl,le_rfl⟩
  obtain ⟨d,hd,hm⟩ := Finset.exists_max_image V wt ⟨e,he'⟩
  obtain ⟨hd',ha,hb⟩ := Finset.mem_filter.mp hd
  have ht : top F d := by
    intro f hf hz
    apply hm
    exact Finset.mem_filter.mpr ⟨hf,ha.trans hz.1,hb.trans hz.2⟩
  intro j hj hjp hje
  have hv := hu d hd'
  let u := d 1 + d 2 - (w-P)
  have hv' := hk d hd' ht u (by unfold u;omega) (by unfold u;omega) (by unfold u;omega)
  unfold grade2 at ha
  unfold u at hv'
  omega

end
end Atlas71.Crop.Diag

-- Two-pole accounting adapted from SkyMass with physical contact imposed last.

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Diag
noncomputable section
open K1 (I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Koala6971.Order2 (Source2 physical2 coeffAt2)
open Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Physical (balance impose)
open scoped Classical

theorem contact_bound (S D w P k W c A B : ℕ) (word : I → L)
    (hw : 2*P ≤ w) (hd : w + 2*P ≤ D)
    (hs : 2*S + 8*P ≤ w + 2*D) (hW : D*k ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
    (hmin : floorTop (D+w) c U) :
    36 * (Module.finrank L U : ℤ) + ((A : ℤ)+1)*(B+1)*rebate S D w P k W 0 ≤
      36 * ((Fintype.card I : ℤ) * ((A+1 : ℤ)*(B+1)*triRank S D w w (w/2)) +
          (Module.finrank L (U ⊓ physical2 word S : Submodule L Source2) : ℤ)) := by
  obtain ⟨V,hV,hcost,hkeep⟩ := remove_corner D A B w P k W P c (by omega) (by omega)
    le_rfl hW U hU hmin
  have : Module.Finite L V := Module.Finite.of_injective (Submodule.inclusion hV)
    (Submodule.inclusion_injective hV)
  have : Module.Finite L (cover S D w P P) := cover_finite _ _ _ _ _
  have hrect := (hV.trans hU).trans (triWeightedAmbient_le_rect D w w (w/2) A B (k+c) (W+c*(D+w)))
  have hcontact := cover_codim_le (S:=S) hrect word (cover S D w P P) (by
    intro F hF e a s hne
    have he : e ∈ F.support := by
      by_contra hn
      exact hne (by simp [coeffAt2, MvPolynomial.notMem_support_iff.mp hn])
    have ht : TriSupport D w w (w/2) e := by
      by_contra hn
      exact hne (hrect hF e a s (fun h => hn h.1))
    have hu : ∀ d ∈ F.support, d 1 + d 2 ≤ w := by
      intro d hd'
      have hn := Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd')
      obtain ⟨s',hs'⟩ := MvPolynomial.support_nonempty.mpr hn
      have hu : TriSupport D w w (w/2) d := by
        by_contra hnot
        exact MvPolynomial.mem_support_iff.mp hs'
          (hrect hF d _ s' (fun h => hnot h.1))
      unfold TriSupport at hu
      omega
    exact cover_support S D w P P e (by rwa [Nat.sub_add_cancel (by omega)])
      (keep_all (by omega) F hu (hkeep F hF) e he))
  have hmon : Module.finrank L (V ⊓ physical2 word S : Submodule L Source2) ≤
      Module.finrank L (U ⊓ physical2 word S : Submodule L Source2) :=
    Submodule.finrank_mono (inf_le_inf_right _ hV)
  have hcod : (Module.finrank L V : ℤ) ≤
      (Fintype.card I : ℤ)*((A+1 : ℤ)*(B+1)*Module.finrank L (cover S D w P P)) +
        (Module.finrank L (U ⊓ physical2 word S : Submodule L Source2) : ℤ) := by
    exact_mod_cast hcontact.trans (Nat.add_le_add_left hmon _)
  have hrank := cover_bound S D w P P hw hd hs le_rfl
  rw [Nat.sub_add_cancel (show P ≤ w by omega)] at hrank
  have hloc := mul_le_mul_of_nonneg_left hrank
    (show 0 ≤ (Fintype.card I : ℤ) * ((A+1 : ℤ)*(B+1)) by positivity)
  have hsum := congrArg (fun x : ℤ => (Fintype.card I : ℤ) * ((A+1 : ℤ)*(B+1)) * x)
    (fee_total P (locBase S D w P) 4)
  have hsum' := congrArg (fun x : ℤ => ((A+1 : ℤ)*(B+1)) * x)
    (fee_total P (ambBase D w k W 0) (2*k))
  unfold rebate
  linarith only [hcost,hcod,hloc,hsum,hsum']

theorem physical_rank_up
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w g f A B P : ℕ)
    (hw : 2*P ≤ w) (hd : w + 2*P ≤ D) (hs : 2*S + 8*P ≤ w + 2*D)
    (hW : D*(k-2*h) ≤ S*T+w) (hk : 2*h ≤ k) :
    36 * balance h S T k D w w (w/2) g f A B +
      ((A:ℤ)+1)*(B+1)*rebate S D w P (k-2*h) (S*T) 0 ≤
      36 * (Module.finrank L ↥(TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓
          impose Crt word S D w g f) : ℤ) := by
  let t := w
  let u := w/2
  let Amb := TriWeightedAmbient D w t u A B k (S * T + 2 * h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A B k (S * T + 2 * h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb
  have hU1_le : U1 ≤ TriRectAmbient D w t u A B :=
    triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w))
  have hcodim2 := singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A B hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  have : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ TriRectAmbient D w t u A B := inf_le_left.trans hU1_le
  have hcodim3 := singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D + w) D w t u f A B hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let U3 : Submodule L Source2 := U2 ⊓ singleBlockPoleSliceSpace Crt 1 (D + w) f
  have hsub (A g : ℕ) : (((A + 1) * (D + w) * triCount D w t u - ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) := by
    set P0 := (A + 1) * pluckerU D w t u (D + w) g
    set G0 := pluckerG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := simple_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      have := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    change ((M0 - (P0 - G0) : ℕ) : ℤ) ≤ _
    have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
    have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
    rw [← hP0, ← hM0]; omega
  have hc2 : (Module.finrank L U1 : ℤ) ≤
      ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
        ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
      (Module.finrank L U2 : ℤ) := by
    exact_mod_cast hcodim2
  have hc3 : (Module.finrank L U2 : ℤ) ≤
      ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
        ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) +
      (Module.finrank L U3 : ℤ) := by
    exact_mod_cast hcodim3
  have h2 : ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
        ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
      ((B + 1 : ℤ) * (h : ℤ)) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
        ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
    mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
  have h3 : ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
        ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) ≤
      ((A + 1 : ℤ) * (h : ℤ)) * ((B + 1 : ℤ) * (D + w) * triCount D w t u -
        ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f)) :=
    mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
  have hdim_Amb' : ((A + 1 : ℤ) * (B + 1 : ℤ)) *
      (((S : ℤ) * T + 2 * (h : ℤ) * (D + w)) * triCount D w t u -
        (k : ℤ) * triDegreeSum D w t u + triIndexSum D w t u) ≤ (Module.finrank L Amb : ℤ) := by
    push_cast at hdim_Amb
    exact hdim_Amb
  have hU3 : U3 ≤ Amb := inf_le_left.trans inf_le_left
  have : Module.Finite L U3 := Module.Finite.of_injective (Submodule.inclusion hU3)
    (Submodule.inclusion_injective hU3)
  have heAmb : U3 ≤ TriWeightedAmbient D w w (w/2) A B ((k-2*h)+2*h) (S*T+2*h*(D+w)) := by
    rw [Nat.sub_add_cancel hk]
    exact hU3
  have hcod := contact_bound S D w P (k-2*h) (S*T) (2*h) A B word hw hd hs hW U3 heAmb
    (both_top Crt D w g f A B k (S*T+2*h*(D+w)))
  have heq :
      (TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓ impose Crt word S D w g f) =
        U3 ⊓ physical2 word S := by
    ext F
    constructor
    · intro hp
      exact ⟨⟨⟨hp.1,hp.2.1.2⟩,hp.2.2⟩,hp.2.1.1⟩
    · intro hp
      exact ⟨hp.1.1.1,⟨⟨hp.2,hp.1.1.2⟩,hp.1.2⟩⟩
  rw [heq]
  unfold balance
  dsimp only [U1, t, u] at hc2 hc3 h2 h3 hdim_Amb'
  linarith only [hcod, hc2, hc3, h2, h3, hdim_Amb']

end
end Atlas71.Crop.Diag
end UnitDiagPhysical

section UnitCropPoleMass
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop
noncomputable section
open K1 (I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Atlas71.Physical (denominator layer allowed horizon budget)

def gain (h : ℕ) : ℤ :=
  6758129780906306221077120000000 - 2970463929157435677120000000 * h

def mass (h : ℕ) : ℤ := Atlas71.Physical.mass h + gain h

theorem gain_eq (h : ℕ) (hi : h ≤ 5433) :
    (((3611999 : ℕ) : ℤ)+1)*(((277199 : ℕ) : ℤ)+1) *
      rebate 64489 88021 28892 4700 (131071+h-2*h) (64489*178363) 0 = 36 * gain h := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold gain rebate locBase ambBase
  rw [hc]
  push_cast [Nat.cast_sub (show 2*h ≤ 131071+h by omega)]
  ring

theorem layer_rank {h : ℕ} (lo : 980 ≤ h) (hi : h ≤ 5433)
    {Dpole : PoleData h} (Crt : CRTLift Dpole) (word : I → L) :
    mass h ≤ (Module.finrank L (layer (allowed Crt word) h 0) : ℤ) := by
  have hlo : 0 < h := by omega
  have hhi : h < K1.p := by change h < 2130706433; omega
  have hbound := Diag.physical_rank_up hlo hhi Dpole Crt word
    64489 178363 (131071+h) 88021 28892 0 0 3611999 277199 4700
    (by decide) (by decide) (by decide) (by omega) (by omega)
  have hgain := gain_eq h hi
  rw [hgain] at hbound
  unfold mass layer allowed horizon
  rw [Nat.sub_zero]
  linarith only [hbound,budget h]

theorem level880 {h N : ℕ} (lo : 980 ≤ h) (hn : mass h ≤ N) :
    (12238600:ℕ)*denominator*(3*h*88024) ≤ 100000000*6*N := by
  unfold mass Atlas71.Physical.mass gain at hn
  unfold denominator
  omega

theorem level1080 {h N : ℕ} (lo : 1515 ≤ h) (hn : mass h ≤ N) :
    (14194000:ℕ)*denominator*(3*h*88024) ≤ 100000000*6*N := by
  unfold mass Atlas71.Physical.mass gain at hn
  unfold denominator
  omega

end
end Atlas71.Crop
end UnitCropPoleMass
