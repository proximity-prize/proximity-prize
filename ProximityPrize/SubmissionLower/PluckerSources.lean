-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart166
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
def sourceCoeff2 {R : Type} [CommSemiring R] (P : TrueSource2 R)
    (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Exponent) : R :=
  ((P.coeff e).coeff a).coeff u
def forward2Gen {F : Type} [Field F] (H : Polynomial F) (lift : Polynomial (SeedFrac F)) :
    TrueSource2 F →ₐ[F] JetPolys2 (SeedFrac F) :=
  let h : Polynomial (SeedFrac F) := H.map (algebraMap F (SeedFrac F))
  { toRingHom := MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))))
      (fun j : Fin 3 =>
        ![MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C lift,
          MvPolynomial.C h * MvPolynomial.X 1 + MvPolynomial.C h.derivative * MvPolynomial.X 0 +
            MvPolynomial.C lift.derivative,
          MvPolynomial.C h * MvPolynomial.X 2 + MvPolynomial.C h.derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 h) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift)] j)
    commutes' := fun c => by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (Polynomial.C (MvPolynomial.C c))) = _
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      change MvPolynomial.C (Polynomial.C (algebraMap (Seed F) (SeedFrac F) (MvPolynomial.C c))) =
        MvPolynomial.C (Polynomial.C (algebraMap F (SeedFrac F) c))
      rw [IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq] }
section LocalHasseY
variable {F : Type} [Field F]
def hasseY (r : ℕ) : LocalJet F →ₗ[F] LocalJet F where
  toFun P := ∑ e ∈ P.support,
    if r ≤ e 0 then
      ((e 0).choose r : F) • MvPolynomial.monomial (e - Finsupp.single 0 r) (P.coeff e)
    else 0
  map_add' P Q := by
    classical
    let f (X0 : LocalJet F) (e : Fin 3 →₀ ℕ) : LocalJet F :=
      if r ≤ e 0 then ((e 0).choose r : F) • MvPolynomial.monomial (e - Finsupp.single 0 r) (X0.coeff e) else 0
    have h0 (X0 : LocalJet F) (e : Fin 3 →₀ ℕ) (he : e ∉ X0.support) : f X0 e = 0 := by
      simp [f, MvPolynomial.notMem_support_iff.mp he]
    have hsub1 : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
    change ∑ e ∈ (P + Q).support, f (P + Q) e = (∑ e ∈ P.support, f P e) + ∑ e ∈ Q.support, f Q e
    rw [Finset.sum_subset hsub1 (fun e _ hnot => h0 _ e hnot),
      Finset.sum_subset Finset.subset_union_left (fun e _ hnot => h0 _ e hnot),
      Finset.sum_subset Finset.subset_union_right (fun e _ hnot => h0 _ e hnot),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _
    simp only [f]
    split_ifs <;> simp [MvPolynomial.coeff_add, map_add, smul_add]
  map_smul' c P := by
    classical
    let f (X0 : LocalJet F) (e : Fin 3 →₀ ℕ) : LocalJet F :=
      if r ≤ e 0 then ((e 0).choose r : F) • MvPolynomial.monomial (e - Finsupp.single 0 r) (X0.coeff e) else 0
    have hsub : (c • P).support ⊆ P.support := MvPolynomial.support_smul
    change ∑ e ∈ (c • P).support, f (c • P) e = c • ∑ e ∈ P.support, f P e
    rw [Finset.sum_subset hsub (fun e _ hnot => by
          have h0 : (c • P).coeff e = 0 := MvPolynomial.notMem_support_iff.mp hnot
          simp only [f, h0, map_zero, smul_zero, ite_self]),
      Finset.smul_sum]
    apply Finset.sum_congr rfl; intro e _
    simp only [f]
    split_ifs
    · rw [MvPolynomial.coeff_smul, ← MvPolynomial.smul_monomial, smul_comm]
    · simp
lemma hasseY_monomial (r : ℕ) (e : Fin 3 →₀ ℕ) (p : Polynomial F) :
    hasseY r (MvPolynomial.monomial e p) =
      if r ≤ e 0 then ((e 0).choose r : F) • MvPolynomial.monomial (e - Finsupp.single 0 r) p else 0 := by
  classical
  by_cases hp : p = 0
  · subst hp; simp [hasseY]
  · change ∑ d ∈ (MvPolynomial.monomial e p).support, _ = _
    rw [MvPolynomial.support_monomial, if_neg hp, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      if_pos rfl]
theorem eval₂_add_hasseY {R : Type*} [CommRing R] [Algebra F R]
    (base : Polynomial F →+* R) (hbase : ∀ c : F, base (Polynomial.C c) = algebraMap F R c)
    (y Δ z v : R) (D : ℕ) (P : LocalJet F) (hP : ∀ e ∈ P.support, e 0 ≤ D) :
    MvPolynomial.eval₂Hom base ![y + Δ, z, v] P =
      ∑ r ∈ Finset.range (D + 1),
        Δ ^ r * MvPolynomial.eval₂Hom base ![y, z, v] (hasseY r P) := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  have hterm (e : Fin 3 →₀ ℕ) (he : e ∈ P.support) :
      MvPolynomial.eval₂Hom base ![y + Δ, z, v] (MvPolynomial.monomial e (P.coeff e)) =
        ∑ r ∈ Finset.range (D + 1),
          Δ ^ r * MvPolynomial.eval₂Hom base ![y, z, v] (hasseY r (MvPolynomial.monomial e (P.coeff e))) := by
    have heD : e 0 ≤ D := hP e he
    have heval (y' : R) (d : Fin 3 →₀ ℕ) (p : Polynomial F) :
        MvPolynomial.eval₂Hom base ![y', z, v] (MvPolynomial.monomial d p) =
          base p * y' ^ d 0 * z ^ d 1 * v ^ d 2 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_three]
      simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    rw [heval (y + Δ) e (P.coeff e), add_comm y Δ, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ heD))]
    · apply Finset.sum_congr rfl; intro r hr
      rw [Finset.mem_range] at hr
      have hre : r ≤ e 0 := by omega
      rw [hasseY_monomial, if_pos hre]
      have hsmul : ((e 0).choose r : F) • MvPolynomial.monomial (e - Finsupp.single 0 r) (P.coeff e) =
          MvPolynomial.monomial (e - Finsupp.single 0 r) (Polynomial.C ((e 0).choose r : F) * P.coeff e) := by
        rw [MvPolynomial.smul_monomial, Polynomial.smul_eq_C_mul]
      rw [hsmul, heval y (e - Finsupp.single 0 r), map_mul, hbase]
      have h0 : (e - Finsupp.single (0 : Fin 3) r) 0 = e 0 - r := by simp
      have h1 : (e - Finsupp.single (0 : Fin 3) r) 1 = e 1 := by simp
      have h2 : (e - Finsupp.single (0 : Fin 3) r) 2 = e 2 := by simp
      rw [h0, h1, h2, map_natCast]
      ring
    · intro r _ hnot
      rw [Finset.mem_range] at hnot
      rw [hasseY_monomial, if_neg (by omega), map_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  rw [← Finset.mul_sum, ← map_sum, ← map_sum, ← P.as_sum]
end LocalHasseY
section SimplePoleKerSec
variable {F : Type} [Field F]
def sourceHasse2Gen (i : Fin 2) (r : ℕ) : TrueSource2 F →ₗ[F] TrueSource2 F where
  toFun P := ∑ e ∈ P.support, MvPolynomial.monomial e
    (∑ a ∈ (P.coeff e).support, Polynomial.monomial a (K1_14_1_3.seedCoeff (R := F) i r ((P.coeff e).coeff a)))
  map_add' P Q := by
    classical
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    have hcoeff (X0 : TrueSource2 F) :
        ((∑ d ∈ X0.support, MvPolynomial.monomial d
          (∑ b ∈ (X0.coeff d).support, Polynomial.monomial b
            (K1_14_1_3.seedCoeff (R := F) i r ((X0.coeff d).coeff b)))).coeff e).coeff a =
        K1_14_1_3.seedCoeff (R := F) i r ((X0.coeff e).coeff a) := by
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases he : e ∈ X0.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
          by_cases ha : a ∈ (X0.coeff e).support
          · rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [Polynomial.coeff_monomial, hba]
            · intro h'; exact (h' ha).elim
          · rw [Finset.sum_eq_zero]
            · rw [Polynomial.notMem_support_iff.mp ha, map_zero]
            · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb)
              simp [Polynomial.coeff_monomial, hba]
        · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
        · intro h'; exact (h' he).elim
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero, map_zero]
        · intro d hd; have hde : d ≠ e := fun h => he (h ▸ hd)
          simp [MvPolynomial.coeff_monomial, hde]
    rw [MvPolynomial.coeff_add, Polynomial.coeff_add, hcoeff, hcoeff, hcoeff, MvPolynomial.coeff_add,
      Polynomial.coeff_add, map_add]
  map_smul' c P := by
    classical
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    have hcoeff (X0 : TrueSource2 F) :
        ((∑ d ∈ X0.support, MvPolynomial.monomial d
          (∑ b ∈ (X0.coeff d).support, Polynomial.monomial b
            (K1_14_1_3.seedCoeff (R := F) i r ((X0.coeff d).coeff b)))).coeff e).coeff a =
        K1_14_1_3.seedCoeff (R := F) i r ((X0.coeff e).coeff a) := by
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases he : e ∈ X0.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
          by_cases ha : a ∈ (X0.coeff e).support
          · rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [Polynomial.coeff_monomial, hba]
            · intro h'; exact (h' ha).elim
          · rw [Finset.sum_eq_zero]
            · rw [Polynomial.notMem_support_iff.mp ha, map_zero]
            · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb)
              simp [Polynomial.coeff_monomial, hba]
        · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
        · intro h'; exact (h' he).elim
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero, map_zero]
        · intro d hd; have hde : d ≠ e := fun h => he (h ▸ hd)
          simp [MvPolynomial.coeff_monomial, hde]
    rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, hcoeff (c • P), hcoeff P,
      MvPolynomial.coeff_smul, Polynomial.coeff_smul, map_smul]
    rfl
lemma coeff_sourceHasse2Gen (i : Fin 2) (r : ℕ) (P : TrueSource2 F) (e : Fin 3 →₀ ℕ) (a : ℕ) :
    ((sourceHasse2Gen i r P).coeff e).coeff a =
      K1_14_1_3.seedCoeff (R := F) i r ((P.coeff e).coeff a) := by
  classical
  change ((∑ d ∈ P.support, MvPolynomial.monomial d
    (∑ b ∈ (P.coeff d).support, Polynomial.monomial b
      (K1_14_1_3.seedCoeff (R := F) i r ((P.coeff d).coeff b)))).coeff e).coeff a = _
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
      by_cases ha : a ∈ (P.coeff e).support
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Polynomial.coeff_monomial, hba]
        · intro h'; exact (h' ha).elim
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp ha, map_zero]
        · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb)
          simp [Polynomial.coeff_monomial, hba]
    · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
    · intro h'; exact (h' he).elim
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero, map_zero]
    · intro d hd; have hde : d ≠ e := fun h => he (h ▸ hd)
      simp [MvPolynomial.coeff_monomial, hde]
end SimplePoleKerSec
end
end Koala7000.Plucker
end
