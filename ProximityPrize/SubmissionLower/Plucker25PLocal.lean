import ProximityPrize.SubmissionLower.Plucker25PComb
import ProximityPrize.SubmissionLower.Fast065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-!
# Simple-Pole Graded Plucker Kernel Lower Bound (`Plucker25PLocal.lean`)

Proves the characteristic-free simple-pole kernel dimension lower bound of Theorem 25.P
over ANY field `F`:

For every `(D, w, t, u, L, g, B : ℕ)`, `i : Fin 2`, and `a, b, c' : F` with `b ≠ 0`,
inside the single-variable local polynomial jet space `SingleSeedSlice F i B L D w t u`
(dimension `(B + 1) * L * triCount D w t u`), the kernel `SimplePoleKer` of all
Hasse-`z_i` pole tests through order `g` at `H = X` and residue `c(z_i) = (a z_i)/(b + c' z_i)`
satisfies:
  `(B + 1) * pluckerU D w t u L g - pluckerG D w t u L g ≤ Module.finrank F (SimplePoleKer ...)`
-/

namespace Koala7000.Plucker

noncomputable section

open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators

/-- Coefficient readout on `TrueSource2 R`. -/
def sourceCoeff2 {R : Type} [CommSemiring R] (P : TrueSource2 R)
    (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Exponent) : R :=
  ((P.coeff e).coeff a).coeff u

/-- Generalized order-2 CRT forward map over any field `F`. -/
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

/-! ### 1. Hasse-`Y` Derivative, `localShear` Formula, and Universal Hasse-Taylor Identity -/

section LocalHasseY

variable {F : Type} [Field F]

/-- Hasse derivative of order `r` in variable `0` (`Y`) on `LocalJet F`. -/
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

/-- Universal Hasse-Taylor expansion in `Y = X 0` for any ring evaluation `eval₂Hom base ![y + Δ, z, e]`. -/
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

/-- Scalar matrix entry `(-1)^{y - i} * C(q - j, h) * C(q - j - h, y - i)` (0 if `y < i`). -/
def shearCoeff (q j i y h : ℕ) : F :=
  if i ≤ y then (-1 : F) ^ (y - i) * ((q - j).choose h : F) * ((q - j - h).choose (y - i) : F) else 0

/-- Exact coefficient of `localShear F (hasseY r (l^a Y^{q-j} Z^{j-i} E^i))` at `(e, d)`. -/
theorem coeff_localShear_hasseY_monomial (q j i a r : ℕ) (hij : i ≤ j) (hjq : j ≤ q)
    (e : Fin 3 →₀ ℕ) (d : ℕ) :
    ((localShear F (hasseY r (MvPolynomial.monomial (jetMon3 (q - j) (j - i) i)
        (Polynomial.monomial a (1 : F))))).coeff e).coeff d =
      if e 0 + e 1 + e 2 + r = q ∧ d = a + (q - j - r) + 2 * e 0 + (e 2 - i) ∧ i ≤ e 2 then
        ((e 0 + r).choose r : F) * shearCoeff (F := F) q j i (e 2) (e 0 + r)
      else 0 := by
  classical
  rw [hasseY_monomial]
  simp only [jetMon3_zero]
  by_cases hr : r ≤ q - j
  · rw [if_pos hr]
    set n := q - j - r
    have hsub_eq : jetMon3 (q - j) (j - i) i - Finsupp.single (0 : Fin 3) r = jetMon3 n (j - i) i := by
      ext s; fin_cases s <;> simp [jetMon3, n]
    have hsmul_shear (s : F) (Q : LocalJet F) : localShear F (s • Q) = s • localShear F Q :=
      map_smul ((localShear F).restrictScalars F) s Q
    rw [hsub_eq, hsmul_shear, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
    -- Expand `localShear F (monomial (jetMon3 n (j - i) i) (monomial a 1))`
    have hexp : localShear F (MvPolynomial.monomial (jetMon3 n (j - i) i) (Polynomial.monomial a (1 : F))) =
        ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - m + 1),
          ((-1 : F) ^ k * (n.choose m : F) * ((n - m).choose k : F)) •
            MvPolynomial.monomial (jetMon3 m (n - m - k + (j - i)) (k + i))
              (Polynomial.monomial (a + n + 2 * m + k) (1 : F)) := by
      have hX0 : localShear F (MvPolynomial.X 0) =
          MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
          MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
          MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 0 := by
        simp [localShear]
      have hX1 : localShear F (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [localShear]
      have hX2 : localShear F (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [localShear]
      have hC : localShear F (MvPolynomial.C (Polynomial.monomial a (1 : F))) =
          MvPolynomial.C (Polynomial.monomial a (1 : F)) := by simp [localShear]
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro s; simp),
        Fin.prod_univ_three]
      simp only [jetMon3_zero, jetMon3_one, jetMon3_two, map_mul, map_pow]
      rw [hC, hX0, hX1, hX2]
      have hbin1 : (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
            MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 0) ^ n =
          ∑ m ∈ Finset.range (n + 1),
            ((MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 0) ^ m *
              (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
                MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2) ^ (n - m) * (n.choose m : LocalJet F)) := by
        rw [add_comm, add_pow]
      rw [hbin1, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      rw [Finset.mem_range] at hm
      have hbin2 : (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2) ^ (n - m) =
          ∑ k ∈ Finset.range (n - m + 1),
            ((-MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2) ^ k *
              (MvPolynomial.C Polynomial.X * MvPolynomial.X 1) ^ (n - m - k) * ((n - m).choose k : LocalJet F)) := by
        rw [sub_eq_add_neg, add_comm, add_pow]
        apply Finset.sum_congr rfl; intro k _
        have : -(MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 : LocalJet F) =
            -MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 := by ring
        rw [this]
      rw [hbin2]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_range] at hk
      -- Simplify the `(m, k)` monomial!
      rw [MvPolynomial.smul_monomial, Polynomial.smul_monomial, smul_eq_mul, mul_one,
        MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro s; simp), Fin.prod_univ_three]
      simp only [jetMon3_zero, jetMon3_one, jetMon3_two]
      have hneg : (-MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 : LocalJet F) ^ k =
          MvPolynomial.C (Polynomial.C ((-1 : F) ^ k)) * MvPolynomial.C (Polynomial.X ^ (2 * k)) * MvPolynomial.X 2 ^ k := by
        have hbase : (-MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 : LocalJet F) =
            MvPolynomial.C (Polynomial.C (-1 : F)) * MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 := by
          rw [Polynomial.C_neg, Polynomial.C_1, map_neg, map_one]; ring
        rw [hbase, mul_pow, mul_pow, ← map_pow MvPolynomial.C, ← map_pow Polynomial.C, ← map_pow MvPolynomial.C, ← pow_mul]
      have hX3 : (MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 0 : LocalJet F) ^ m =
          MvPolynomial.C (Polynomial.X ^ (3 * m)) * MvPolynomial.X 0 ^ m := by
        rw [mul_pow, ← map_pow MvPolynomial.C, ← pow_mul]
      have hX1 : (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 : LocalJet F) ^ (n - m - k) =
          MvPolynomial.C (Polynomial.X ^ (n - m - k)) * MvPolynomial.X 1 ^ (n - m - k) := by
        rw [mul_pow, ← map_pow MvPolynomial.C]
      have hnat1 : (n.choose m : LocalJet F) = MvPolynomial.C (Polynomial.C (n.choose m : F)) := by simp
      have hnat2 : ((n - m).choose k : LocalJet F) = MvPolynomial.C (Polynomial.C ((n - m).choose k : F)) := by simp
      rw [hneg, hX3, hX1, hnat1, hnat2]
      have hCprod :
          (MvPolynomial.C (Polynomial.monomial a (1 : F)) : LocalJet F) *
            MvPolynomial.C (Polynomial.X ^ (3 * m)) *
            MvPolynomial.C (Polynomial.C ((-1 : F) ^ k)) *
            MvPolynomial.C (Polynomial.X ^ (2 * k)) *
            MvPolynomial.C (Polynomial.X ^ (n - m - k)) *
            MvPolynomial.C (Polynomial.C ((n - m).choose k : F)) *
            MvPolynomial.C (Polynomial.C (n.choose m : F)) =
          (MvPolynomial.C (Polynomial.monomial (a + n + 2 * m + k)
            ((-1 : F) ^ k * (n.choose m : F) * ((n - m).choose k : F))) : LocalJet F) := by
        simp only [← map_mul MvPolynomial.C]
        apply congrArg MvPolynomial.C
        rw [Polynomial.monomial_one_right_eq_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
        have hpowX : (Polynomial.X : Polynomial F) ^ a * Polynomial.X ^ (3 * m) *
            Polynomial.X ^ (2 * k) * Polynomial.X ^ (n - m - k) =
            Polynomial.X ^ (a + n + 2 * m + k) := by
          simp only [← pow_add]; congr 1; omega
        rw [← hpowX, map_mul, map_mul]; ring
      have hZpow : (MvPolynomial.X 1 : LocalJet F) ^ (n - m - k) * MvPolynomial.X 1 ^ (j - i) =
          (MvPolynomial.X 1 : LocalJet F) ^ (n - m - k + (j - i)) := (pow_add _ _ _).symm
      have hEpow : (MvPolynomial.X 2 : LocalJet F) ^ k * MvPolynomial.X 2 ^ i =
          (MvPolynomial.X 2 : LocalJet F) ^ (k + i) := (pow_add _ _ _).symm
      rw [← hCprod, ← hZpow, ← hEpow]; ring
    rw [hexp, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
    by_cases hcond : e 0 + e 1 + e 2 + r = q ∧ d = a + (q - j - r) + 2 * e 0 + (e 2 - i) ∧ i ≤ e 2
    · rw [if_pos hcond]
      by_cases hbound : e 0 ≤ n ∧ e 2 - i ≤ n - e 0
      · rw [Finset.sum_eq_single (e 0)]
        · rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single (e 2 - i)]
          · have hje : jetMon3 (e 0) (n - e 0 - (e 2 - i) + (j - i)) ((e 2 - i) + i) = e := by
              ext s; fin_cases s <;> simp [jetMon3] <;> omega
            rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos hje,
              Polynomial.coeff_smul, Polynomial.coeff_monomial, Finsupp.single_apply,
              if_pos (by omega), smul_eq_mul, mul_one]
            simp only [shearCoeff, if_pos hcond.2.2]
            have hchoose_nat : (q - j).choose r * (q - j - r).choose (e 0) =
                (q - j).choose (e 0 + r) * (e 0 + r).choose r := by
              have h1 := Nat.choose_mul (n := q - j) (k := e 0 + r) (s := r) (by omega)
              have h2 : e 0 + r - r = e 0 := by omega
              rw [h2] at h1; exact h1.symm
            have hchooseF : ((q - j).choose r : F) * ((q - j - r).choose (e 0) : F) =
                ((q - j).choose (e 0 + r) : F) * ((e 0 + r).choose r : F) := by
              have h := congrArg (Nat.cast (R := F)) hchoose_nat
              push_cast at h; exact h
            have hsub2 : n - e 0 = q - j - (e 0 + r) := by omega
            rw [hsub2]
            calc ((q - j).choose r : F) *
                    ((-1 : F) ^ (e 2 - i) * ((q - j - r).choose (e 0) : F) *
                      ((q - j - (e 0 + r)).choose (e 2 - i) : F))
                = (((q - j).choose r : F) * ((q - j - r).choose (e 0) : F)) *
                    ((-1 : F) ^ (e 2 - i) * ((q - j - (e 0 + r)).choose (e 2 - i) : F)) := by ring
              _ = (((q - j).choose (e 0 + r) : F) * ((e 0 + r).choose r : F)) *
                    ((-1 : F) ^ (e 2 - i) * ((q - j - (e 0 + r)).choose (e 2 - i) : F)) := by rw [hchooseF]
              _ = ((e 0 + r).choose r : F) *
                    ((-1 : F) ^ (e 2 - i) * ((q - j).choose (e 0 + r) : F) *
                      ((q - j - (e 0 + r)).choose (e 2 - i) : F)) := by ring
          · intro k _ hkne
            have hne : jetMon3 (e 0) (n - e 0 - k + (j - i)) (k + i) ≠ e := by
              intro h; have := congrArg (fun g : Fin 3 →₀ ℕ => g 2) h
              simp only [jetMon3_two] at this; omega
            simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]
          · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
        · intro m _ hmne
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          apply Finset.sum_eq_zero; intro k _
          have hne : jetMon3 m (n - m - k + (j - i)) (k + i) ≠ e := by
            intro h; have := congrArg (fun g : Fin 3 →₀ ℕ => g 0) h
            simp only [jetMon3_zero] at this; exact hmne this
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]
        · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
      · -- Out of binomial range: both LHS and RHS vanish!
        have hLHS0 : ∑ m ∈ Finset.range (n + 1),
            ((∑ k ∈ Finset.range (n - m + 1),
              ((-1 : F) ^ k * (n.choose m : F) * ((n - m).choose k : F)) •
                MvPolynomial.monomial (jetMon3 m (n - m - k + (j - i)) (k + i))
                  (Polynomial.monomial (a + n + 2 * m + k) (1 : F))).coeff e).coeff d = 0 := by
          apply Finset.sum_eq_zero; intro m hm
          rw [Finset.mem_range] at hm
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          apply Finset.sum_eq_zero; intro k hk
          rw [Finset.mem_range] at hk
          have hne : jetMon3 m (n - m - k + (j - i)) (k + i) ≠ e := by
            intro h
            have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) h
            have h2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) h
            simp only [jetMon3_zero, jetMon3_two] at h0 h2
            omega
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]
        rw [hLHS0, mul_zero]
        simp only [shearCoeff, if_pos hcond.2.2]
        by_cases h1 : e 0 ≤ n
        · have h2 : q - j - (e 0 + r) < e 2 - i := by omega
          rw [Nat.choose_eq_zero_of_lt h2]; simp
        · have h2 : q - j < e 0 + r := by omega
          rw [Nat.choose_eq_zero_of_lt h2]; simp
    · rw [if_neg hcond]
      rw [show (∑ m ∈ Finset.range (n + 1),
          ((∑ k ∈ Finset.range (n - m + 1),
            ((-1 : F) ^ k * (n.choose m : F) * ((n - m).choose k : F)) •
              MvPolynomial.monomial (jetMon3 m (n - m - k + (j - i)) (k + i))
                (Polynomial.monomial (a + n + 2 * m + k) (1 : F))).coeff e).coeff d) = 0 from by
        apply Finset.sum_eq_zero; intro m hm
        rw [Finset.mem_range] at hm
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_range] at hk
        by_cases hje : jetMon3 m (n - m - k + (j - i)) (k + i) = e
        · have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hje
          have h1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hje
          have h2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hje
          simp only [jetMon3_zero, jetMon3_one, jetMon3_two] at h0 h1 h2
          have hdne : a + n + 2 * m + k ≠ d := by intro hd; apply hcond; refine ⟨by omega, by omega, by omega⟩
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hje, Polynomial.coeff_smul,
            Polynomial.coeff_monomial, hdne]
        · simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hje], mul_zero]
  · rw [if_neg hr, map_zero]
    simp only [MvPolynomial.coeff_zero, Pi.zero_apply, Polynomial.coeff_zero]
    split_ifs with hcond
    · simp only [shearCoeff, if_pos hcond.2.2]
      rw [Nat.choose_eq_zero_of_lt (by omega : q - j < e 0 + r)]; simp
    · rfl

/-- In block `(q, k)` (`k < w + L`), there exist `uCount w t u L g q k` `F`-linearly independent
centered `LocalJet F` vectors supported on `(jetMon3 (q - j) (j - i) i, k + j + i - w)`
whose sheared Hasse-`Y` partials vanish modulo `X^L` through order `g`. -/
theorem exists_block_centered_kernel (w t u L g q k : ℕ) :
    let cols := ((Finset.range (min q t + 1)) ×ˢ (Finset.range (u + 1))).filter
      (fun ji => ji.2 ≤ ji.1 ∧ ji.1 + ji.2 ≤ w ∧ w ≤ k + ji.1 + ji.2 ∧ k + ji.1 + ji.2 < w + L)
    ∃ v : Fin (uCount w t u L g q k) → (cols → F),
      LinearIndependent F v ∧
      ∀ idx : Fin (uCount w t u L g q k), ∀ r ≤ g,
        localTrunc F L (localShear F (hasseY r
          (∑ ji : cols, v idx ji •
            MvPolynomial.monomial (jetMon3 (q - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2)
              (Polynomial.monomial (k + ji.1.1 + ji.1.2 - w) (1 : F))))) = 0 := by
  classical
  set cols := ((Finset.range (min q t + 1)) ×ˢ (Finset.range (u + 1))).filter
    (fun ji => ji.2 ≤ ji.1 ∧ ji.1 + ji.2 ≤ w ∧ w ≤ k + ji.1 + ji.2 ∧ k + ji.1 + ji.2 < w + L)
  set rows := ((Finset.range (q + 1)) ×ˢ (Finset.range (q + 1))).filter
    (fun yh => yh.1 + yh.2 ≤ q ∧ yh.1 + q + k + 2 * yh.2 < w + L + 3 * min yh.2 g)
  let Φ : (cols → F) →ₗ[F] (rows → F) :=
    { toFun := fun c yh => ∑ ji : cols, c ji * shearCoeff (F := F) q ji.1.1 ji.1.2 yh.1.1 yh.1.2
      map_add' := fun c1 c2 => by ext yh; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s c => by ext yh; simp [mul_assoc, Finset.mul_sum] }
  have hker_dim : uCount w t u L g q k ≤ Module.finrank F (LinearMap.ker Φ) := by
    have hnull := Φ.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_coe] at hnull
    have hrg : Module.finrank F (LinearMap.range Φ) ≤ rows.card := by
      refine (LinearMap.range Φ).finrank_le.trans ?_
      rw [Module.finrank_pi, Fintype.card_coe]
    change cols.card - rows.card ≤ Module.finrank F (LinearMap.ker Φ)
    omega
  let b := Module.finBasis F (LinearMap.ker Φ)
  let emb : Fin (uCount w t u L g q k) → Fin (Module.finrank F (LinearMap.ker Φ)) := Fin.castLE hker_dim
  let v : Fin (uCount w t u L g q k) → (cols → F) := fun idx => (b (emb idx)).1
  refine ⟨v, ?_, ?_⟩
  · have hli1 : LinearIndependent F (fun idx : Fin (uCount w t u L g q k) => b (emb idx)) :=
      b.linearIndependent.comp emb (Fin.castLE_injective hker_dim)
    exact hli1.map' (LinearMap.ker Φ).subtype (Submodule.ker_subtype _)
  · intro idx r hrg
    have hmem : v idx ∈ LinearMap.ker Φ := (b (emb idx)).2
    have hΦ0 : ∀ yh : rows, ∑ ji : cols, v idx ji * shearCoeff (F := F) q ji.1.1 ji.1.2 yh.1.1 yh.1.2 = 0 :=
      fun yh => congrFun (LinearMap.mem_ker.mp hmem) yh
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro d
    rw [coeff_localTrunc]
    simp only [MvPolynomial.coeff_zero, Pi.zero_apply, Polynomial.coeff_zero]
    split_ifs with hdL
    · let shearL : LocalJet F →ₗ[F] LocalJet F := ((localShear F).restrictScalars F).toLinearMap
      change ((shearL (hasseY r (∑ ji : cols, _))).coeff e).coeff d = 0
      rw [map_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases hact : e 0 + e 1 + e 2 + r = q ∧ d + w + 3 * r = q + k + e 2 + 2 * (e 0 + r)
      · have hyh : (e 2, e 0 + r) ∈ rows := by
          simp only [rows, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        have hterm (ji : cols) :
            ((shearL (hasseY r (v idx ji •
              MvPolynomial.monomial (jetMon3 (q - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2)
                (Polynomial.monomial (k + ji.1.1 + ji.1.2 - w) (1 : F))))).coeff e).coeff d =
            ((e 0 + r).choose r : F) * (v idx ji * shearCoeff (F := F) q ji.1.1 ji.1.2 (e 2) (e 0 + r)) := by
          have hji := ji.2
          simp only [cols, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji
          rw [map_smul, map_smul, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
          change v idx ji * ((localShear F (hasseY r _)).coeff e).coeff d = _
          rw [coeff_localShear_hasseY_monomial q ji.1.1 ji.1.2 (k + ji.1.1 + ji.1.2 - w) r
              hji.2.1 (by omega) e d]
          by_cases hrj : r ≤ q - ji.1.1
          · by_cases hie : ji.1.2 ≤ e 2
            · rw [if_pos ⟨hact.1, by omega, hie⟩]; ring
            · rw [if_neg (fun h => hie h.2.2), mul_zero]
              simp only [shearCoeff, if_neg hie, mul_zero]
          · have hsc0 : shearCoeff (F := F) q ji.1.1 ji.1.2 (e 2) (e 0 + r) = 0 := by
              simp only [shearCoeff]
              split_ifs
              · rw [Nat.choose_eq_zero_of_lt (by omega : q - ji.1.1 < e 0 + r)]; simp
              · rfl
            rw [hsc0, mul_zero, mul_zero, mul_zero, ite_self, mul_zero]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [hΦ0 ⟨(e 2, e 0 + r), hyh⟩, mul_zero]
      · apply Finset.sum_eq_zero; intro ji _
        have hji := ji.2
        simp only [cols, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji
        rw [map_smul, map_smul, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
        change v idx ji * ((localShear F (hasseY r _)).coeff e).coeff d = 0
        rw [coeff_localShear_hasseY_monomial q ji.1.1 ji.1.2 (k + ji.1.1 + ji.1.2 - w) r
            hji.2.1 (by omega) e d]
        by_cases hrj : r ≤ q - ji.1.1
        · rw [if_neg (fun hc => hact ⟨hc.1, by omega⟩), mul_zero]
        · have hsc0 : shearCoeff (F := F) q ji.1.1 ji.1.2 (e 2) (e 0 + r) = 0 := by
            simp only [shearCoeff]
            split_ifs
            · rw [Nat.choose_eq_zero_of_lt (by omega : q - ji.1.1 < e 0 + r)]; simp
            · rfl
          rw [hsc0, mul_zero, ite_self, mul_zero]
    · rfl

end LocalHasseY

/-! ### 2. `sourceHasse2Gen`, `SingleSeedSlice`, and `SimplePoleKer` -/

section SimplePoleKerSec

variable {F : Type} [Field F]

/-- Seed Hasse shift of order `r` in variable `i : Fin 2` over any field `F`. -/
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

/-- Local single-variable slice of `TrueSource2 F` with `TriSupport D w t u`, `X`-degree `< L`,
`z_i`-degree `≤ B`, and `z_{other}`-degree `= 0`. -/
def SingleSeedSlice (F : Type) [Field F] (i : Fin 2) (B L D w t u : ℕ) :
    Submodule F (TrueSource2 F) where
  carrier := {P | ∀ e a s, sourceCoeff2 P e a s ≠ 0 →
    TriSupport D w t u e ∧ a < L ∧ s i ≤ B ∧ s (otherBlock i) = 0}
  zero_mem' := by intro _ _ _ h; exact (h (by simp [sourceCoeff2])).elim
  add_mem' := fun {P Q} hP hQ e a s hne => by
    by_contra hnot; apply hne
    have h1 : sourceCoeff2 P e a s = 0 := by by_contra h; exact hnot (hP e a s h)
    have h2 : sourceCoeff2 Q e a s = 0 := by by_contra h; exact hnot (hQ e a s h)
    simp only [sourceCoeff2, MvPolynomial.coeff_add, Polynomial.coeff_add] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  smul_mem' := fun c {P} hP e a s hne => by
    by_contra hnot; apply hne
    have h1 : sourceCoeff2 P e a s = 0 := by by_contra h; exact hnot (hP e a s h)
    simp only [sourceCoeff2, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul] at h1 ⊢
    rw [h1, mul_zero]

set_option maxSynthPendingDepth 16 in
theorem singleSeedSlice_finite_and_finrank (F : Type) [Field F] (i : Fin 2) (B L D w t u : ℕ) :
    Module.Finite F (SingleSeedSlice F i B L D w t u) ∧
      Module.finrank F (SingleSeedSlice F i B L D w t u) = (B + 1) * L * triCount D w t u := by
  classical
  have hoth_ne : otherBlock i ≠ i := by fin_cases i <;> decide
  have hfin2_cases : ∀ j : Fin 2, j ≠ i → j = otherBlock i := by
    intro j hj; fin_cases i <;> fin_cases j <;> simp_all [otherBlock]
  let idx := (triSupportFinset D w t u) ×ˢ ((Finset.range L) ×ˢ (Finset.range (B + 1)))
  let basisFun : idx → SingleSeedSlice F i B L D w t u := fun x =>
    ⟨MvPolynomial.monomial x.1.1 (Polynomial.monomial x.1.2.1 (MvPolynomial.monomial (Finsupp.single i x.1.2.2) (1 : F))),
      fun e a s hne => by
        have hx := x.2
        simp only [idx, Finset.mem_product, mem_triSupportFinset, Finset.mem_range] at hx
        simp only [sourceCoeff2, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h1
        · subst h1
          rw [Polynomial.coeff_monomial, Finsupp.single_apply] at hne
          split_ifs at hne with h2
          · subst h2
            rw [MvPolynomial.coeff_monomial] at hne
            split_ifs at hne with h3
            · subst h3
              refine ⟨hx.1, hx.2.1, by simp; omega, Finsupp.single_eq_of_ne hoth_ne⟩
            · exact (hne rfl).elim
          · simp at hne
        · simp at hne⟩
  have hli : LinearIndependent F basisFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have hval := congrArg (fun P : SingleSeedSlice F i B L D w t u =>
      sourceCoeff2 P.1 x.1.1 x.1.2.1 (Finsupp.single i x.1.2.2)) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, sourceCoeff2,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero, Polynomial.coeff_zero] at hval
    rw [Finset.sum_eq_single x] at hval
    · simpa [basisFun] using hval
    · intro y _ hyx
      by_cases h1 : y.1.1 = x.1.1
      · by_cases h2 : y.1.2.1 = x.1.2.1
        · have h3 : Finsupp.single i y.1.2.2 ≠ Finsupp.single i x.1.2.2 := by
            intro h
            have h3' := congrArg (fun f : Fin 2 →₀ ℕ => f i) h
            simp only [Finsupp.single_eq_same] at h3'
            exact hyx (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3')))
          simp [basisFun, h1, h2, h3]
        · simp [basisFun, h1, h2]
      · simp [basisFun, h1]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hsp : Submodule.span F (Set.range basisFun) = ⊤ := by
    rw [eq_top_iff]; intro P _
    have hPsum : P = ∑ e ∈ P.1.support, ∑ a ∈ (P.1.coeff e).support, ∑ s ∈ ((P.1.coeff e).coeff a).support,
        if h : (e, a, s i) ∈ idx then (sourceCoeff2 P.1 e a s) • basisFun ⟨(e, a, s i), h⟩ else 0 := by
      apply Subtype.ext
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
      change sourceCoeff2 P.1 e a s = _
      simp only [Submodule.coe_sum]
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
      by_cases hnz : sourceCoeff2 P.1 e a s ≠ 0
      · have hcond := P.2 e a s hnz
        have he : e ∈ P.1.support := MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [sourceCoeff2, h])
        have ha : a ∈ (P.1.coeff e).support := Polynomial.mem_support_iff.mpr fun h => hnz (by simp [sourceCoeff2, h])
        have hs : s ∈ ((P.1.coeff e).coeff a).support := MvPolynomial.mem_support_iff.mpr hnz
        have hs_eq : Finsupp.single i (s i) = s := by
          ext j; by_cases hji : j = i
          · rw [hji, Finsupp.single_eq_same]
          · rw [hfin2_cases j hji, Finsupp.single_eq_of_ne hoth_ne, hcond.2.2.2]
        have hmem : (e, a, s i) ∈ idx := by
          simp only [idx, Finset.mem_product, mem_triSupportFinset, Finset.mem_range]
          exact ⟨hcond.1, hcond.2.1, by omega⟩
        rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum,
            Finset.sum_eq_single a]
          · rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum,
              Finset.sum_eq_single s]
            · rw [dif_pos hmem]
              simp [basisFun, hs_eq, sourceCoeff2]
            · intro s' hs' hsne
              split_ifs with hm
              · have hs'c := P.2 e a s' (MvPolynomial.mem_support_iff.mp hs')
                have hs'ne : Finsupp.single i (s' i) ≠ s := by
                  intro h; apply hsne
                  ext j; by_cases hji : j = i
                  · rw [hji]; simpa using congrArg (fun f : Fin 2 →₀ ℕ => f i) h
                  · rw [hfin2_cases j hji, hs'c.2.2.2, hcond.2.2.2]
                simp [basisFun, hs'ne]
              · simp
            · intro h'; exact (h' hs).elim
          · intro a' _ hane
            rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
            apply Finset.sum_eq_zero; intro s' _
            split_ifs <;> simp [basisFun, hane]
          · intro h'; exact (h' ha).elim
        · intro e' _ hene
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
          apply Finset.sum_eq_zero; intro a' _
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
          apply Finset.sum_eq_zero; intro s' _
          split_ifs <;> simp [basisFun, hene]
        · intro h'; exact (h' he).elim
      · push Not at hnz; rw [hnz]
        symm; apply Finset.sum_eq_zero; intro e' _
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero; intro a' _
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero; intro s' hs'
        split_ifs with hm
        · by_cases he' : e' = e
          · subst he'
            by_cases ha' : a' = a
            · subst ha'
              have hs'c := P.2 e' a' s' (MvPolynomial.mem_support_iff.mp hs')
              have hs'eq : Finsupp.single i (s' i) = s' := by
                ext j; by_cases hji : j = i
                · rw [hji, Finsupp.single_eq_same]
                · rw [hfin2_cases j hji, Finsupp.single_eq_of_ne hoth_ne, hs'c.2.2.2]
              by_cases hss : s' = s
              · subst hss; simp [basisFun, hs'eq, hnz]
              · simp [basisFun, hs'eq, hss]
            · simp [basisFun, ha']
          · simp [basisFun, he']
        · simp
    rw [hPsum]
    refine Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun a _ =>
      Submodule.sum_mem _ fun s _ => ?_
    split_ifs with hm
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(e, a, s i), hm⟩, rfl⟩)
    · exact Submodule.zero_mem _
  refine ⟨Module.Finite.of_basis (Module.Basis.mk hli hsp.ge), ?_⟩
  have hfr := finrank_span_eq_card hli
  rw [hsp, finrank_top, Fintype.card_coe] at hfr
  rw [hfr]
  simp only [idx, Finset.card_product, Finset.card_range, card_triSupportFinset]
  ring

theorem finite_singleSeedSlice (F : Type) [Field F] (i : Fin 2) (B L D w t u : ℕ) :
    Module.Finite F (SingleSeedSlice F i B L D w t u) :=
  (singleSeedSlice_finite_and_finrank F i B L D w t u).1

theorem finrank_singleSeedSlice (F : Type) [Field F] (i : Fin 2) (B L D w t u : ℕ) :
    Module.finrank F (SingleSeedSlice F i B L D w t u) = (B + 1) * L * triCount D w t u :=
  (singleSeedSlice_finite_and_finrank F i B L D w t u).2

/-- The simple-pole Hasse kernel inside `SingleSeedSlice F i B L D w t u`. -/
def SimplePoleKer (F : Type) [Field F] (i : Fin 2) (B L D w t u g : ℕ) (a b c' : F) :
    Submodule F (SingleSeedSlice F i B L D w t u) where
  carrier := {P | ∀ r ≤ g,
    (MvPolynomial.C (Polynomial.X ^ L) : JetPolys2 (SeedFrac F)) ∣
      forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse2Gen i r P.1)}
  zero_mem' := fun r _ => by simp
  add_mem' := fun {P Q} hP hQ r hr => by
    change _ ∣ forward2Gen _ _ (sourceHasse2Gen i r (P.1 + Q.1))
    rw [map_add, map_add]
    exact dvd_add (hP r hr) (hQ r hr)
  smul_mem' := fun s {P} hP r hr => by
    change _ ∣ forward2Gen _ _ (sourceHasse2Gen i r (s • P.1))
    rw [map_smul, map_smul, Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hP r hr) _

/-! ### 3. Exact Ring Bridge `ψ ∘ localShear = forward2Gen X 0` and Finite-`ε` Taylor Shift -/

/-- Exact change of jet variables sending `(R, Z, E) ↦ (Y_2, Y_0 + X Y_1, Y_1 + X Y_2)`. -/
def shearToFwd (R : Type*) [CommRing R] :
    MvPolynomial (Fin 3) (Polynomial R) →ₐ[Polynomial R] MvPolynomial (Fin 3) (Polynomial R) :=
  MvPolynomial.aeval
    ![MvPolynomial.X 2,
      MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
      MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2]

/-- `shearToFwd ∘ localShear` is identically `Y ↦ X Y_0, Z ↦ Y_0 + X Y_1, E ↦ Y_1 + X Y_2`. -/
lemma shearToFwd_comp_localShear (R : Type*) [Field R] (P : LocalJet R) :
    shearToFwd R (localShear R P) =
      MvPolynomial.aeval
        ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2] P := by
  let lhs : LocalJet R →ₐ[Polynomial R] LocalJet R :=
    (shearToFwd R).comp (localShear R)
  let rhs : LocalJet R →ₐ[Polynomial R] LocalJet R :=
    MvPolynomial.aeval
      ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
        MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
        MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2]
  have heq : lhs = rhs := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j
    · change shearToFwd R (localShear R (MvPolynomial.X 0)) = rhs (MvPolynomial.X 0)
      simp only [shearToFwd, localShear, rhs, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · change shearToFwd R (localShear R (MvPolynomial.X 1)) = rhs (MvPolynomial.X 1)
      simp only [shearToFwd, localShear, rhs, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.head_cons]
    · change shearToFwd R (localShear R (MvPolynomial.X 2)) = rhs (MvPolynomial.X 2)
      simp only [shearToFwd, localShear, rhs, MvPolynomial.aeval_X, Matrix.cons_val_two,
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
  exact AlgHom.congr_fun heq P

lemma fwdX_C_dvd_of_localTrunc_zero {R : Type*} [CommRing R] (φ : F →+* R) (L : ℕ)
    (Q : LocalJet F) (hQ : localTrunc F L (localShear F Q) = 0) :
    (MvPolynomial.C (Polynomial.X ^ L) : MvPolynomial (Fin 3) (Polynomial R)) ∣
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom φ))
        ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2] Q := by
  -- First show `MvPolynomial.C (Polynomial.X ^ L) ∣ localShear F Q` in `LocalJet F`!
  have hdvd_loc : (MvPolynomial.C (Polynomial.X ^ L) : LocalJet F) ∣ localShear F Q := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro e
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have hc := congrArg (fun H : LocalJet F => (H.coeff e).coeff d) hQ
    rw [coeff_localTrunc, if_pos hd] at hc
    simpa using hc
  -- Map `hdvd_loc` along `MvPolynomial.map (Polynomial.mapRingHom φ)` and then apply `shearToFwd R`!
  let mapφ : LocalJet F →+* MvPolynomial (Fin 3) (Polynomial R) :=
    MvPolynomial.map (Polynomial.mapRingHom φ)
  have hdvd_map : (MvPolynomial.C (Polynomial.X ^ L) : MvPolynomial (Fin 3) (Polynomial R)) ∣
      shearToFwd R (mapφ (localShear F Q)) := by
    obtain ⟨U, hU⟩ := hdvd_loc
    refine ⟨shearToFwd R (mapφ U), ?_⟩
    rw [hU, map_mul, map_mul]
    congr 1
    simp [mapφ, shearToFwd]
  -- Check `shearToFwd R (mapφ (localShear F Q)) = eval₂Hom ... Q`!
  have hcomp : (shearToFwd R).toRingHom.comp (mapφ.comp (localShear F).toRingHom) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom φ))
        ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2] := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [shearToFwd, mapφ, localShear]
    · intro j
      fin_cases j
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.eval₂Hom_X', Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          localShear, mapφ, shearToFwd, MvPolynomial.aeval_X,
          map_add, map_sub, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
          Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_pow,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      · simp [localShear, mapφ, shearToFwd]
      · simp [localShear, mapφ, shearToFwd]
  rw [← RingHom.congr_fun hcomp Q]
  exact hdvd_map

/-- Lift a single-variable polynomial-valued jet `N : LocalJet F` with `Polynomial F` coefficients
(i.e., `u ↦ N(u)`) along `mobiusHomog B a b c'` into `TrueSource2 F` in variable `i : Fin 2`! -/
def embedUnivarSeed (i : Fin 2) (p : Polynomial F) : Seed F :=
  Polynomial.aeval (MvPolynomial.X i) p

lemma embedUnivarSeed_coeff (i : Fin 2) (p : Polynomial F) (s : Fin 2 →₀ ℕ) :
    (embedUnivarSeed i p).coeff s = if s (otherBlock i) = 0 then p.coeff (s i) else 0 := by
  classical
  have hoth_ne : otherBlock i ≠ i := by fin_cases i <;> decide
  have hfin2_cases : ∀ j : Fin 2, j ≠ i → j = otherBlock i := by
    intro j hj; fin_cases i <;> fin_cases j <;> simp_all [otherBlock]
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 =>
    simp only [embedUnivarSeed, map_add, MvPolynomial.coeff_add, Polynomial.coeff_add]
    rw [← embedUnivarSeed, ← embedUnivarSeed, h1, h2]
    split_ifs <;> simp
  | monomial k c =>
    rw [embedUnivarSeed, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases ho : s (otherBlock i) = 0
    · rw [if_pos ho]
      by_cases hk : k = s i
      · have hseq : Finsupp.single i k = s := by
          ext j; by_cases hji : j = i
          · rw [hji, Finsupp.single_eq_same, hk]
          · rw [hfin2_cases j hji, Finsupp.single_eq_of_ne hoth_ne, ho]
        rw [if_pos hseq, if_pos hk]
      · have hsne : Finsupp.single i k ≠ s := fun h => hk (by simpa using congrArg (fun f => f i) h)
        rw [if_neg hsne, if_neg hk]
    · rw [if_neg ho]
      have hsne : Finsupp.single i k ≠ s := by
        intro h; apply ho
        have := congrArg (fun f : Fin 2 →₀ ℕ => f (otherBlock i)) h
        rw [Finsupp.single_eq_of_ne hoth_ne] at this; exact this.symm
      rw [if_neg hsne]

lemma embedUnivarSeed_injective (i : Fin 2) : Function.Injective (embedUnivarSeed (F := F) i) := by
  intro p q h
  apply Polynomial.ext; intro k
  have hc := congrArg (fun f : Seed F => f.coeff (Finsupp.single i k)) h
  rw [embedUnivarSeed_coeff, embedUnivarSeed_coeff] at hc
  have hne : otherBlock i ≠ i := by fin_cases i <;> decide
  simpa [Finsupp.single_eq_of_ne hne] using hc

/-- Key Taylor membership lemma:
Suppose `Q : TrueSource2 F` is obtained from a finite sum `∑ m, q_m(u) * V_m(X, Y - u, Z, E)`
(where each `V_m ∈ LocalJet F` has `Y`-degree `≤ D` and `localTrunc F L (localShear F (hasseY r V_m)) = 0`
for all `r ≤ g`, and `q_m(u)` has `u`-degree so that the total `u`-degree of every `(e, a)` entry
is `≤ B`) by applying `mobiusHomog B a b c'` to every `(e, a)` entry and embedding `X ↦ X i`.
Then for ALL `0 ≤ r ≤ g`:
`MvPolynomial.C (Polynomial.X ^ L) ∣ forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse2Gen i r Q)`. -/
private theorem mobius_centered_mem_ker (i : Fin 2) (B L D g : ℕ) (a b c' : F) (hb : b ≠ 0)
    {ι : Type*} [Fintype ι] (V : ι → LocalJet F)
    (hVD : ∀ m, ∀ e ∈ (V m).support, e 0 ≤ D)
    (hVker : ∀ m, ∀ r ≤ g, localTrunc F L (localShear F (hasseY r (V m))) = 0)
    (q : ι → Polynomial F)
    -- `polyEntry e a ∈ Polynomial F` is the `u`-polynomial at jet `(e, a)` of `∑ m, q m (u) * V m (Y - u)`:
    (polyEntry : (Fin 3 →₀ ℕ) → ℕ → Polynomial F)
    (hdeg : ∀ e a, (polyEntry e a).natDegree ≤ B)
    (Q : TrueSource2 F)
    (hQ_coeff : ∀ e aX, ((Q.coeff e).coeff aX) = embedUnivarSeed i (mobiusHomog B a b c' (polyEntry e aX)))
    (hQ_eval : ∀ (R : Type) [CommRing R] [Algebra F R] (u : R) (y z v : R) (base : Polynomial F →+* R),
      (∀ s : F, base (Polynomial.C s) = algebraMap F R s) →
      (∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
        Polynomial.aeval u (polyEntry e k) * base (Polynomial.monomial k 1) * y ^ e 0 * z ^ e 1 * v ^ e 2) =
      ∑ m : ι, Polynomial.aeval u (q m) * MvPolynomial.eval₂Hom base ![y - u, z, v] (V m)) :
    ∀ r ≤ g,
      (MvPolynomial.C (Polynomial.X ^ L) : JetPolys2 (SeedFrac F)) ∣
        forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse2Gen i r Q) := by
  classical
  -- Work in `EpsRing := Polynomial (JetPolys2 (SeedFrac F))` (variable `ε = Polynomial.X`)!
  let SF := SeedFrac F
  letI : Field SF := inferInstanceAs (Field (SeedFrac F))
  let JR := JetPolys2 SF
  letI : CommRing JR := inferInstanceAs (CommRing (JetPolys2 (SeedFrac F)))
  let inc : F →+* SF := algebraMap F SF
  let zi : SF := algebraMap (Seed F) SF (MvPolynomial.X i)
  let u0 : SF := inc b + inc c' * zi
  have hu0 : u0 ≠ 0 := by
    have hpoly : (MvPolynomial.C b + MvPolynomial.C c' * MvPolynomial.X i : Seed F) ≠ 0 := by
      intro h
      have hv := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : F))) h
      simp at hv; exact hb hv
    intro hz
    apply hpoly
    apply IsFractionRing.injective (Seed F) SF
    rw [map_zero]; convert hz using 1
    simp only [u0, inc, zi, map_add, map_mul, IsScalarTower.algebraMap_apply F (Seed F) SF,
      MvPolynomial.algebraMap_eq]
  -- Define `invPoly ∈ Polynomial SF` satisfying `(C u0 + C (inc c') * ε) * invPoly ≡ 1 (mod ε^{g+1})`!
  let ratio : SF := -(inc c') * u0⁻¹
  let invPoly : Polynomial SF :=
    ∑ k ∈ Finset.range (g + 1), Polynomial.C (u0⁻¹ * ratio ^ k) * Polynomial.X ^ k
  have hinv_mod :
      (Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X) * invPoly =
        1 - Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1) := by
    have h1 : Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X =
        Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) := by
      have hmul_u0 : Polynomial.C u0 * Polynomial.C ratio = -Polynomial.C (inc c') := by
        rw [← map_mul, show u0 * ratio = -(inc c') from by
          dsimp only [ratio]; rw [mul_left_comm, mul_inv_cancel₀ hu0, mul_one]]
        rw [map_neg]
      calc Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X
          = Polynomial.C u0 - (-Polynomial.C (inc c')) * Polynomial.X := by ring
        _ = Polynomial.C u0 - (Polynomial.C u0 * Polynomial.C ratio) * Polynomial.X := by rw [hmul_u0]
        _ = Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) := by ring
    have h2 : invPoly = Polynomial.C u0⁻¹ * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k := by
      unfold invPoly
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [map_mul, map_pow, mul_pow]; ring
    rw [h1, h2]
    have hgeom : (1 - Polynomial.C ratio * Polynomial.X) *
        (∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k) =
        1 - (Polynomial.C ratio * Polynomial.X) ^ (g + 1) := by
      calc (1 - Polynomial.C ratio * Polynomial.X) * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k
          = (∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k) *
              (1 - Polynomial.C ratio * Polynomial.X) := mul_comm _ _
        _ = 1 - (Polynomial.C ratio * Polynomial.X) ^ (g + 1) := geom_sum_mul_neg _ _
    calc Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) *
            (Polynomial.C u0⁻¹ * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k)
        = (Polynomial.C u0 * Polynomial.C u0⁻¹) *
            ((1 - Polynomial.C ratio * Polynomial.X) * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k) := by ring
      _ = 1 * (1 - (Polynomial.C ratio * Polynomial.X) ^ (g + 1)) := by
          rw [← map_mul, mul_inv_cancel₀ hu0, map_one, hgeom]
      _ = 1 - Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1) := by
          rw [one_mul, mul_pow, ← map_pow]
  -- Define `c0 = residue i a b c'` and `cEps = (a * (z + ε)) * invPoly`!
  let c0 : SF := residue i a b c'
  have hc0_eq : c0 = inc a * zi * u0⁻¹ := by
    unfold c0 residue
    simp only [inc, zi, u0, div_eq_mul_inv]
    rfl
  let cEps : Polynomial SF :=
    (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) * invPoly
  have hcEps0 : cEps.coeff 0 = c0 := by
    simp only [cEps, invPoly, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero,
      mul_zero, add_zero, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · simp [hc0_eq, mul_assoc]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h'; exact (h' (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
  -- Define `Δ = C c0 - cEps`, so `X ∣ Δ`!
  let Δ : Polynomial SF := Polynomial.C c0 - cEps
  have hX_dvd_Δ : Polynomial.X ∣ Δ := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, hcEps0, sub_self]
  -- Define `liftJR : Polynomial SF →+* Polynomial JR` lifting `SF[ε]` to `JR[ε]` via `MvPolynomial.C ∘ Polynomial.C`!
  let sfToJR : SF →+* JR := (MvPolynomial.C (R := Polynomial SF)).comp Polynomial.C
  let liftJR : Polynomial SF →+* Polynomial JR := Polynomial.mapRingHom sfToJR
  -- Build the `ε`-shifted forward evaluation of `Q` in `Polynomial JR`:
  let Y0 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C c0)
  let Y1 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0
  let Y2 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1
  -- Map `Seed F →+* Polynomial SF` sending `X i ↦ C zi + ε`, `X (other i) ↦ C z_{other}`:
  let seedShift : Seed F →+* Polynomial SF :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp inc)
      (fun j => if j = i then Polynomial.C zi + Polynomial.X else Polynomial.C (algebraMap (Seed F) SF (MvPolynomial.X j)))
  have hseedShift_coeff (s : Seed F) (r : ℕ) :
      (seedShift s).coeff r = algebraMap (Seed F) SF (K1_14_1_3.seedCoeff (R := F) i r s) := by
    -- Notice `seedShift` is `Polynomial.mapRingHom (algebraMap (Seed F) SF) ∘ K1_14_1_3.translation i`!
    have hcomp : seedShift = (Polynomial.mapRingHom (algebraMap (Seed F) SF)).comp (K1_14_1_3.translation i).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [seedShift, K1_14_1_3.translation, inc, IsScalarTower.algebraMap_apply F (Seed F) SF,
          MvPolynomial.algebraMap_eq]
      · intro j
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          seedShift, K1_14_1_3.translation, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X,
          Polynomial.coe_mapRingHom]
        split_ifs with hji
        · subst hji; simp [zi]
        · simp
    rw [hcomp, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    rfl
  -- Key polynomial in `Polynomial JR`: `F_Q := ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support, liftJR (seedShift ((Q.coeff e).coeff k)) * C (C (X^k)) * C Y0^{e0} * C Y1^{e1} * C Y2^{e2}`!
  let FQ : Polynomial JR :=
    ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
      liftJR (seedShift ((Q.coeff e).coeff k)) *
        Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2)
  -- Step A: For EVERY `r`, `FQ.coeff r = forward2Gen Polynomial.X (Polynomial.C c0) (sourceHasse2Gen i r Q)`!
  have hFQ_coeff (r : ℕ) :
      FQ.coeff r = forward2Gen Polynomial.X (Polynomial.C c0) (sourceHasse2Gen i r Q) := by
    have hfwd_mon (e : Fin 3 →₀ ℕ) (p : Polynomial (Seed F)) :
        forward2Gen Polynomial.X (Polynomial.C c0) (MvPolynomial.monomial e p) =
          MvPolynomial.C (p.map (algebraMap (Seed F) SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
      simp only [map_mul, map_pow]
      have hC : forward2Gen Polynomial.X (Polynomial.C c0) (MvPolynomial.C p) =
          MvPolynomial.C (p.map (algebraMap (Seed F) SF)) := by
        simp [forward2Gen]; rfl
      have hX0 : forward2Gen Polynomial.X (Polynomial.C c0) (MvPolynomial.X 0) = Y0 := by
        simp [forward2Gen, Y0]; rfl
      have hX1 : forward2Gen Polynomial.X (Polynomial.C c0) (MvPolynomial.X 1) = Y1 := by
        simp [forward2Gen, Y1]; rfl
      have hX2 : forward2Gen Polynomial.X (Polynomial.C c0) (MvPolynomial.X 2) = Y2 := by
        simp [forward2Gen, Y2, hasse2_X, hasse2_C]; rfl
      rw [hC, hX0, hX1, hX2]; ring
    rw [show FQ.coeff r = ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
        sfToJR ((seedShift ((Q.coeff e).coeff k)).coeff r) *
          (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2) from by
      simp only [FQ, Polynomial.finsetSum_coeff, liftJR, Polynomial.coe_mapRingHom]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro k _
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map]]
    -- Expand RHS using `sourceHasse2Gen` definition
    conv_rhs =>
      rw [show sourceHasse2Gen i r Q = ∑ e ∈ Q.support, MvPolynomial.monomial e
        (∑ k ∈ (Q.coeff e).support, Polynomial.monomial k (K1_14_1_3.seedCoeff (R := F) i r ((Q.coeff e).coeff k))) from rfl]
      rw [map_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [hfwd_mon, Polynomial.map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [hseedShift_coeff, Polynomial.map_monomial]
    change MvPolynomial.C (Polynomial.C ((algebraMap (Seed F) SF) ((K1_14_1_3.seedCoeff i r) ((Q.coeff e).coeff k)))) *
        (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2) = _
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul MvPolynomial.C, Polynomial.C_mul_monomial, mul_one]
  -- Step B: Modulo `ε^{g+1}`, `FQ` equals `(C u0 + C (inc c') * ε)^B * (∑ m, q_m(cEps) * V_m(X, Y0 - cEps, Y1, Y2))`!
  let linDen : Polynomial SF := Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X
  have hmod_entry (p : Polynomial F) (hp : p.natDegree ≤ B) :
      Polynomial.X ^ (g + 1) ∣
        seedShift (embedUnivarSeed i (mobiusHomog B a b c' p)) -
          linDen ^ B * Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)) := by
    -- Compute `seedShift (embedUnivarSeed i q) = aeval (C zi + ε) (q.map (C ∘ inc))`!
    have hshift_eval (q : Polynomial F) :
        seedShift (embedUnivarSeed i q) = Polynomial.aeval (Polynomial.C zi + Polynomial.X) (q.map (Polynomial.C.comp inc)) := by
      induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 =>
        rw [show embedUnivarSeed i (q1 + q2) = embedUnivarSeed i q1 + embedUnivarSeed i q2 from map_add _ _ _,
          map_add, Polynomial.map_add, map_add, h1, h2]
      | monomial k s =>
        simp [embedUnivarSeed, seedShift, Polynomial.aeval_monomial, Polynomial.map_monomial]
    rw [hshift_eval, mobiusHomog]
    have hlin_cEps : Polynomial.X ^ (g + 1) ∣
        (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) - linDen * cEps := by
      have heq : (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) - linDen * cEps =
          (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) *
            (Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1)) := by
        have hmul : linDen * cEps = (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) *
            (linDen * invPoly) := by dsimp only [cEps]; ring
        rw [hmul, hinv_mod]
        simp only [map_mul]; ring
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hpow_dvd (k : ℕ) :
        Polynomial.X ^ (g + 1) ∣
          (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k - (linDen * cEps) ^ k :=
      dvd_trans hlin_cEps (sub_dvd_pow_sub_pow _ _ k)
    -- Expand both sides as sums over `k ∈ range (B + 1)`
    have hidSF (x : Polynomial SF) : algebraMap (Polynomial SF) (Polynomial SF) x = x := rfl
    have hL : Polynomial.aeval (Polynomial.C zi + Polynomial.X) ((mobiusHomog B a b c' p).map (Polynomial.C.comp inc)) =
        ∑ k ∈ Finset.range (B + 1),
          Polynomial.C (inc (p.coeff k)) * (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k *
            linDen ^ (B - k) := by
      unfold mobiusHomog
      rw [Polynomial.map_sum, map_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_X, map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
        RingHom.comp_apply, hidSF]
      have hlin_eq : Polynomial.C (inc b) + Polynomial.C (inc c') * (Polynomial.C zi + Polynomial.X) = linDen := by
        simp only [linDen, u0, map_add, map_mul]; ring
      rw [hlin_eq]
    have hR : linDen ^ B * Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)) =
        ∑ k ∈ Finset.range (B + 1),
          Polynomial.C (inc (p.coeff k)) * (linDen * cEps) ^ k * linDen ^ (B - k) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
      rw [Polynomial.map_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_range] at hk
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidSF]
      have hBk : linDen ^ k * linDen ^ (B - k) = linDen ^ B := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hcEps_pow : cEps ^ k =
          (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) ^ k * invPoly ^ k := mul_pow _ _ k
      rw [← hBk, mul_pow linDen cEps, hcEps_pow]; ring
    rw [← mobiusHomog, hL, hR, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    have : Polynomial.C (inc (p.coeff k)) * (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k * linDen ^ (B - k) -
        Polynomial.C (inc (p.coeff k)) * (linDen * cEps) ^ k * linDen ^ (B - k) =
        Polynomial.C (inc (p.coeff k)) * linDen ^ (B - k) *
          ((Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k - (linDen * cEps) ^ k) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right (hpow_dvd k) _
  -- Lift `hmod_entry` to `Polynomial JR` using `liftJR`!
  let baseJR : Polynomial F →+* Polynomial JR :=
    Polynomial.C.comp (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
  let F_model : Polynomial JR :=
    liftJR (linDen ^ B) *
      ∑ m : ι, Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) *
        MvPolynomial.eval₂Hom baseJR ![Polynomial.C Y0 - liftJR cEps, Polynomial.C Y1, Polynomial.C Y2] (V m)
  have hFQ_mod : Polynomial.X ^ (g + 1) ∣ FQ - F_model := by
    -- Express `F_model` using `hQ_eval` on `R = Polynomial JR` with `u = liftJR cEps`, `y = C Y0`, `z = C Y1`, `v = C Y2`!
    let algJR : Algebra F (Polynomial JR) := (Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
    letI : Algebra F (Polynomial JR) := algJR
    have hidJR (x : Polynomial JR) : algebraMap (Polynomial JR) (Polynomial JR) x = x := rfl
    have hbaseF : ∀ s : F, baseJR (Polynomial.C s) = algebraMap F (Polynomial JR) s := fun s => by
      change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C s))) =
        Polynomial.C (MvPolynomial.C (Polynomial.C (inc s)))
      rw [Polynomial.map_C]
    have heval := hQ_eval (Polynomial JR) (liftJR cEps) (Polynomial.C Y0) (Polynomial.C Y1) (Polynomial.C Y2) baseJR hbaseF
    have hFmodel_eq : F_model =
        ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
          liftJR (linDen ^ B * Polynomial.aeval cEps ((polyEntry e k).map (Polynomial.C.comp inc))) *
            Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2) := by
      have hidSF (x : Polynomial SF) : algebraMap (Polynomial SF) (Polynomial SF) x = x := rfl
      have haeval_lift (p : Polynomial F) :
          Polynomial.aeval (liftJR cEps) p = liftJR (Polynomial.aeval cEps (p.map (Polynomial.C.comp inc))) := by
        induction p using Polynomial.induction_on' with
        | add p1 p2 h1 h2 => simp [h1, h2]
        | monomial k s =>
          simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidSF]
          have : algebraMap F (Polynomial JR) s = liftJR (Polynomial.C (inc s)) := by
            change Polynomial.C (MvPolynomial.C (Polynomial.C (inc s))) = Polynomial.map sfToJR (Polynomial.C (inc s))
            rw [Polynomial.map_C]; rfl
          rw [this]
      have haeval_q (m : ι) :
          Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) =
            Polynomial.aeval (liftJR cEps) (q m) := by
        induction q m using Polynomial.induction_on' with
        | add p1 p2 h1 h2 => rw [Polynomial.map_add, map_add, map_add, h1, h2]
        | monomial k s =>
          simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidJR]
          rfl
      dsimp only [F_model]
      simp_rw [haeval_q, ← heval, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro k _
      rw [haeval_lift, map_mul]
      have hmonk : baseJR (Polynomial.monomial k (1 : F)) =
          Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF))) := by
        change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.monomial k (1 : F)))) = _
        rw [Polynomial.map_monomial, map_one]
      rw [hmonk]
      simp only [← map_pow Polynomial.C, map_mul Polynomial.C]
      ring
    rw [hFmodel_eq]
    dsimp only [FQ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun e _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [← sub_mul, ← map_sub, hQ_coeff e k]
    have hdvd1 := map_dvd liftJR (hmod_entry (polyEntry e k) (hdeg e k))
    have hXmap : liftJR (Polynomial.X ^ (g + 1)) = Polynomial.X ^ (g + 1) := by
      simp [liftJR]
    rw [hXmap] at hdvd1
    exact dvd_mul_of_dvd_left hdvd1 _
  -- Step C: Show every coefficient `r ≤ g` of `F_model` is divisible by `MvPolynomial.C (Polynomial.X ^ L)`!
  have hY0_sub : Polynomial.C Y0 - liftJR cEps =
      Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0) + liftJR Δ := by
    have hC0 : liftJR (Polynomial.C c0) = Polynomial.C (MvPolynomial.C (Polynomial.C c0)) := by
      change Polynomial.map sfToJR (Polynomial.C c0) = _
      rw [Polynomial.map_C]; rfl
    have hΔ : liftJR Δ = Polynomial.C (MvPolynomial.C (Polynomial.C c0)) - liftJR cEps := by
      dsimp only [Δ]; rw [map_sub, hC0]
    rw [hΔ]; dsimp only [Y0]; rw [map_add]; ring
  have hFmodel_coeff (r : ℕ) (hr : r ≤ g) :
      (MvPolynomial.C (Polynomial.X ^ L) : JR) ∣ F_model.coeff r := by
    -- Helper: if `∀ t ≤ g, d ∣ P.coeff t`, then for any `A`, `∀ t ≤ g, d ∣ (A * P).coeff t`!
    have hdvd_mul (d0 : JR) (A P : Polynomial JR) (hP : ∀ t ≤ g, d0 ∣ P.coeff t) :
        ∀ t ≤ g, d0 ∣ (A * P).coeff t := by
      intro t ht
      rw [Polynomial.coeff_mul]
      refine Finset.dvd_sum fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      exact dvd_mul_of_dvd_right (hP x.2 (by omega)) _
    dsimp only [F_model]
    refine hdvd_mul _ _ _ (fun t ht => ?_) r hr
    rw [Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun m _ => ?_
    refine hdvd_mul _ _ _ (fun s hs => ?_) t ht
    -- Apply `eval₂_add_hasseY` to `V m` at `y = C (C X * X 0)`, `Δ = liftJR Δ`!
    let algJR : Algebra F (Polynomial JR) := (Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
    letI : Algebra F (Polynomial JR) := algJR
    have hbaseF2 : ∀ x : F, baseJR (Polynomial.C x) = algebraMap F (Polynomial JR) x := fun x => by
      change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C x))) =
        Polynomial.C (MvPolynomial.C (Polynomial.C (inc x)))
      rw [Polynomial.map_C]
    rw [hY0_sub, eval₂_add_hasseY baseJR hbaseF2
      (Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0)) (liftJR Δ)
      (Polynomial.C Y1) (Polynomial.C Y2) D (V m) (hVD m)]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun j _ => ?_
    by_cases hj : j ≤ g
    · have hevalC :
          MvPolynomial.eval₂Hom baseJR
            ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0), Polynomial.C Y1, Polynomial.C Y2]
            (hasseY j (V m)) =
          Polynomial.C (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
            ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0, Y1, Y2] (hasseY j (V m))) := by
        have hcomp : MvPolynomial.eval₂Hom baseJR
            ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0), Polynomial.C Y1, Polynomial.C Y2] =
            Polynomial.C.comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
              ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0, Y1, Y2]) := by
          apply MvPolynomial.ringHom_ext
          · intro p
            rw [MvPolynomial.eval₂Hom_C]
            change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p))
            rw [MvPolynomial.eval₂Hom_C]
          · intro k
            fin_cases k
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0))
              rw [MvPolynomial.eval₂Hom_X']; rfl
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1))
              rw [MvPolynomial.eval₂Hom_X']; rfl
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2))
              rw [MvPolynomial.eval₂Hom_X']; rfl
        exact RingHom.congr_fun hcomp (hasseY j (V m))
      have hY1 : Y1 = MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 := add_comm _ _
      have hY2 : Y2 = MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2 := add_comm _ _
      rw [hevalC, hY1, hY2, Polynomial.coeff_mul_C]
      exact dvd_mul_of_dvd_right (fwdX_C_dvd_of_localTrunc_zero inc L (hasseY j (V m)) (hVker m j hj)) _
    · -- `j ≥ g + 1`: `X^{g+1} ∣ (liftJR Δ)^j`, so coeff at `s ≤ g` is `0`!
      have hdvd_X : Polynomial.X ^ (g + 1) ∣ (liftJR Δ) ^ j := by
        have h1 : Polynomial.X ∣ liftJR Δ := by
          have := map_dvd liftJR hX_dvd_Δ
          simpa [liftJR] using this
        exact dvd_trans (pow_dvd_pow Polynomial.X (by omega : g + 1 ≤ j)) (pow_dvd_pow_of_dvd h1 j)
      obtain ⟨U, hU⟩ := dvd_mul_of_dvd_left hdvd_X
        (MvPolynomial.eval₂Hom baseJR
          ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0), Polynomial.C Y1, Polynomial.C Y2]
          (hasseY j (V m)))
      rw [hU, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
      exact dvd_zero _
  -- Combine Steps A, B, C!
  intro r hr
  rw [← hFQ_coeff r]
  have hdiff0 : (FQ - F_model).coeff r = 0 := by
    obtain ⟨U, hU⟩ := hFQ_mod
    rw [hU, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  have heq : FQ.coeff r = F_model.coeff r := sub_eq_zero.mp (by rwa [← Polynomial.coeff_sub])
  rw [heq]
  exact hFmodel_coeff r hr

/-! ### 4. Main Local Theorem: `simple_pole_kernel_finrank_ge` -/

/-- Translate a `LocalJet F` polynomial by `Y ↦ Y - u` (`u = Polynomial.X`), yielding coefficients
in `Polynomial F` at each `(e, a)`. -/
private def translateYNegCoeff (V : LocalJet F) (e : Fin 3 →₀ ℕ) (a : ℕ) : Polynomial F :=
  ∑ d ∈ V.support,
    if d 1 = e 1 ∧ d 2 = e 2 ∧ e 0 ≤ d 0 then
      Polynomial.C (((V.coeff d).coeff a) * (-1 : F) ^ (d 0 - e 0) * ((d 0).choose (e 0) : F)) *
        Polynomial.X ^ (d 0 - e 0)
    else 0

private lemma translateYNegCoeff_eval_zero (V : LocalJet F) (e : Fin 3 →₀ ℕ) (a : ℕ) :
    (translateYNegCoeff V e a).eval 0 = (V.coeff e).coeff a := by
  classical
  unfold translateYNegCoeff
  change (Polynomial.evalRingHom 0) (∑ d ∈ V.support, _) = _
  rw [map_sum]
  by_cases he : e ∈ V.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro d _ hde
      split_ifs with h
      · have hpos : 0 < d 0 - e 0 := by
          by_contra h0; apply hde; ext s; fin_cases s <;> simp_all <;> omega
        simp [zero_pow (Nat.ne_of_gt hpos)]
      · simp
    · intro h'; exact (h' he).elim
  · rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero; intro d hd
    have hde : d ≠ e := fun h => he (h ▸ hd)
    split_ifs with h
    · have hpos : 0 < d 0 - e 0 := by
        by_contra h0; apply hde; ext s; fin_cases s <;> simp_all <;> omega
      simp [zero_pow (Nat.ne_of_gt hpos)]
    · simp

private lemma translateYNegCoeff_eval_identity {R : Type*} [CommRing R] [Algebra F R]
    (V : LocalJet F) (S : Finset ((Fin 3 →₀ ℕ) × ℕ))
    (hS : ∀ d ∈ V.support, ∀ a ∈ (V.coeff d).support, ∀ m ≤ d 0, (jetMon3 m (d 1) (d 2), a) ∈ S)
    (u y z v : R) (base : Polynomial F →+* R) (hbase : ∀ s : F, base (Polynomial.C s) = algebraMap F R s) :
    ∑ ea ∈ S,
      Polynomial.aeval u (translateYNegCoeff V ea.1 ea.2) *
        base (Polynomial.monomial ea.2 1) * y ^ ea.1 0 * z ^ ea.1 1 * v ^ ea.1 2 =
      MvPolynomial.eval₂Hom base ![y - u, z, v] V := by
  classical
  conv_rhs => rw [V.as_sum, map_sum]
  have hRHS (d : Fin 3 →₀ ℕ) (hd : d ∈ V.support) :
      MvPolynomial.eval₂Hom base ![y - u, z, v] (MvPolynomial.monomial d (V.coeff d)) =
        ∑ a ∈ (V.coeff d).support, ∑ m ∈ Finset.range (d 0 + 1),
          algebraMap F R (((V.coeff d).coeff a) * (-1 : F) ^ (d 0 - m) * ((d 0).choose m : F)) *
            u ^ (d 0 - m) * base (Polynomial.monomial a 1) * y ^ m * z ^ d 1 * v ^ d 2 := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    conv_lhs => rw [(V.coeff d).as_sum_support, map_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    have hmon : Polynomial.monomial a ((V.coeff d).coeff a) =
        Polynomial.C ((V.coeff d).coeff a) * Polynomial.monomial a 1 := by
      rw [Polynomial.C_mul_monomial, mul_one]
    rw [hmon, map_mul, hbase, sub_eq_add_neg, add_pow]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m _
    rw [show (-u : R) = algebraMap F R (-1 : F) * u from by simp]
    rw [mul_pow, ← map_pow (algebraMap F R), map_natCast]
    ring
  rw [Finset.sum_congr rfl hRHS]
  -- Expand LHS by definition of `translateYNegCoeff` and swap sums!
  have hLHS :
      ∑ ea ∈ S,
        Polynomial.aeval u (translateYNegCoeff V ea.1 ea.2) *
          base (Polynomial.monomial ea.2 1) * y ^ ea.1 0 * z ^ ea.1 1 * v ^ ea.1 2 =
      ∑ d ∈ V.support, ∑ ea ∈ S,
        if d 1 = ea.1 1 ∧ d 2 = ea.1 2 ∧ ea.1 0 ≤ d 0 then
          algebraMap F R (((V.coeff d).coeff ea.2) * (-1 : F) ^ (d 0 - ea.1 0) * ((d 0).choose (ea.1 0) : F)) *
            u ^ (d 0 - ea.1 0) * base (Polynomial.monomial ea.2 1) * y ^ ea.1 0 * z ^ ea.1 1 * v ^ ea.1 2
        else 0 := by
    simp_rw [translateYNegCoeff, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro ea _
    split_ifs <;> simp [Polynomial.aeval_C, Polynomial.aeval_X]
  rw [hLHS]
  apply Finset.sum_congr rfl; intro d hd
  -- Match `ea ∈ S` with `(jetMon3 m (d 1) (d 2), a)` for `a ∈ (V.coeff d).support, m ≤ d 0`!
  let T := ((V.coeff d).support) ×ˢ (Finset.range (d 0 + 1))
  let emb : (ℕ × ℕ) ↪ ((Fin 3 →₀ ℕ) × ℕ) :=
    ⟨fun am => (jetMon3 am.2 (d 1) (d 2), am.1), by
      intro x1 x2 h
      have h1 := congrArg (fun p : (Fin 3 →₀ ℕ) × ℕ => p.1 0) h
      have h2 := congrArg Prod.snd h
      simp only [jetMon3_zero] at h1
      exact Prod.ext h2 h1⟩
  have hsub : T.map emb ⊆ S := by
    intro ea hea
    rw [Finset.mem_map] at hea
    obtain ⟨⟨a, m⟩, ham, rfl⟩ := hea
    simp only [T, Finset.mem_product, Finset.mem_range] at ham
    exact hS d hd a ham.1 m (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro m hm
    rw [Finset.mem_range] at hm
    simp only [emb, Function.Embedding.coeFn_mk, jetMon3_zero, jetMon3_one, jetMon3_two]
    rw [if_pos ⟨trivial, trivial, by omega⟩]
  · intro ea _ hnot
    split_ifs with h
    · by_cases ha : ea.2 ∈ (V.coeff d).support
      · exfalso; apply hnot
        rw [Finset.mem_map]
        refine ⟨(ea.2, ea.1 0), by simp [T, ha]; omega, ?_⟩
        apply Prod.ext
        · ext s; fin_cases s <;> simp [emb, jetMon3] <;> omega
        · rfl
      · rw [Polynomial.notMem_support_iff.mp ha]; simp
    · rfl

private lemma forward2Gen_zero_map_localJet (V : LocalJet F) :
    forward2Gen Polynomial.X (0 : Polynomial (SeedFrac F))
        (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F))) V) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap F (SeedFrac F))))
        ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2] V := by
  have hcomp : (forward2Gen Polynomial.X (0 : Polynomial (SeedFrac F))).toRingHom.comp
      (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F)))) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap F (SeedFrac F))))
        ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2] := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.map_C, Polynomial.coe_mapRingHom, MvPolynomial.eval₂Hom_C]
      change MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F)))) _
        (MvPolynomial.C (q.map MvPolynomial.C)) = _
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
      congr 1
    · intro j
      fin_cases j
      · simp [forward2Gen]
      · simp [forward2Gen]; ring
      · have hz : hasse2 (0 : Polynomial (SeedFrac F)) = 0 := by simpa using hasse2_C (0 : SeedFrac F)
        simp [forward2Gen, hasse2_X, hz]; exact add_comm _ _
  exact RingHom.congr_fun hcomp V

set_option maxSynthPendingDepth 16 in
private lemma linearIndependent_simplePoleKer_iff {F : Type} [Field F] {i : Fin 2}
    {B L D w t u g : ℕ} {a b c' : F} {ι : Type*} [Fintype ι]
    (v : ι → SimplePoleKer F i B L D w t u g a b c') :
    LinearIndependent F v ↔ ∀ f : ι → F, ∑ x : ι, f x • v x = 0 → ∀ x, f x = 0 :=
  Fintype.linearIndependent_iff

private theorem simple_pole_grade_kernel_ge (F : Type) [Field F] (i : Fin 2)
    (B L D w t u g : ℕ) (a b c' : F) (hb : b ≠ 0) (k : Fin (w + L)) :
    ∃ (m : ℕ) (vecs : Fin m → SimplePoleKer F i B L D w t u g a b c'),
      (B + 1) * gradeU D w t u L g k.1 - gradeG D w t u L g k.1 ≤ m ∧
      LinearIndependent F vecs ∧
      ∀ idx e aX s, sourceCoeff2 (vecs idx).1.1 e aX s ≠ 0 →
        aX + w = k.1 + (e 1 + 2 * e 2) := by
  classical
  let colsOf (q : ℕ) :=
    ((Finset.range (min q t + 1)) ×ˢ (Finset.range (u + 1))).filter
      (fun ji => ji.2 ≤ ji.1 ∧ ji.1 + ji.2 ≤ w ∧ w ≤ k.1 + ji.1 + ji.2 ∧ k.1 + ji.1 + ji.2 < w + L)
  have hblk (q : Fin (D + 1)) := exists_block_centered_kernel (F := F) w t u L g q.1 k.1
  choose vblk hvblk_li hvblk_ker using hblk
  let SigIdx := Σ q : Fin (D + 1), Fin (uCount w t u L g q.1 k.1)
  let s := gradeU D w t u L g k.1
  have hcardSig : Fintype.card SigIdx = s := by
    simp only [SigIdx, s, gradeU, Fintype.card_sigma, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun q => uCount w t u L g q k.1) (D + 1)
  let eqvSig : Fin s ≃ SigIdx := (Fintype.equivFinOfCardEq hcardSig).symm
  let V (idx : Fin s) : LocalJet F :=
    let q := (eqvSig idx).1
    let jx := (eqvSig idx).2
    ∑ ji : colsOf q.1, vblk q jx ji •
      MvPolynomial.monomial (jetMon3 (q.1 - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2)
        (Polynomial.monomial (k.1 + ji.1.1 + ji.1.2 - w) (1 : F))
  let degV (idx : Fin s) : ℕ := (eqvSig idx).1.1
  -- Every `V idx` is homogeneous of jet total degree `degV idx` and grade `k.1 - w`:
  have hV_supp (idx : Fin s) (e : Fin 3 →₀ ℕ) (aX : ℕ) (hnz : ((V idx).coeff e).coeff aX ≠ 0) :
      TriSupport D w t u e ∧ e 0 + e 1 + e 2 = degV idx ∧ aX < L ∧ aX + w = k.1 + (e 1 + 2 * e 2) := by
    set q := (eqvSig idx).1
    set jx := (eqvSig idx).2
    change ((∑ ji : colsOf q.1, vblk q jx ji •
      (MvPolynomial.monomial (jetMon3 (q.1 - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2)
        (Polynomial.monomial (k.1 + ji.1.1 + ji.1.2 - w) (1 : F)) : LocalJet F)).coeff e).coeff aX ≠ 0 at hnz
    rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff] at hnz
    obtain ⟨ji, _, hji_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have hji := ji.2
    simp only [colsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hji_nz
    split_ifs at hji_nz with heq
    · subst heq
      rw [Polynomial.coeff_smul, Polynomial.coeff_monomial, Finsupp.single_apply] at hji_nz
      split_ifs at hji_nz with haeq
      · subst haeq
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
          (try simp only [jetMon3_zero, jetMon3_one, jetMon3_two, degV]) <;> omega
      · simp at hji_nz
    · simp at hji_nz
  -- Linear independence of `V : Fin s → LocalJet F`!
  have hV_li : LinearIndependent F V := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    set q := (eqvSig idx).1
    have hq_sum : ∑ jx : Fin (uCount w t u L g q.1 k.1), c (eqvSig.symm ⟨q, jx⟩) • vblk q jx = 0 := by
      ext ji
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hji := ji.2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji
      let e0 := jetMon3 (q.1 - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2
      let a0 := k.1 + ji.1.1 + ji.1.2 - w
      have hval := congrArg (fun H : LocalJet F => (H.coeff e0).coeff a0) hc
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
        show ((0 : LocalJet F).coeff e0).coeff a0 = 0 from by simp] at hval
      rw [← hval]
      rw [← Equiv.sum_comp eqvSig.symm, Fintype.sum_sigma]
      rw [Finset.sum_eq_single q]
      · apply Finset.sum_congr rfl; intro jx _
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
        congr 1
        dsimp only [V]
        rw [Equiv.apply_symm_apply, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single ji]
        · simp [e0, a0]
        · intro ji' _ hjine
          have hene : jetMon3 (q.1 - ji'.1.1) (ji'.1.1 - ji'.1.2) ji'.1.2 ≠ e0 := by
            intro h; apply hjine; apply Subtype.ext
            have h1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) h
            have h2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) h
            simp only [e0, jetMon3_one, jetMon3_two] at h1 h2
            have hji' := ji'.2
            simp only [colsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji'
            exact Prod.ext (by omega) h2
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hene]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro q' _ hqne
        apply Finset.sum_eq_zero; intro jx _
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
        have h0 : ((V (eqvSig.symm ⟨q', jx⟩)).coeff e0).coeff a0 = 0 := by
          by_contra hnz
          have hs := hV_supp (eqvSig.symm ⟨q', jx⟩) e0 a0 hnz
          have hdeg_e0 : e0 0 + e0 1 + e0 2 = q.1 := by
            simp only [e0, jetMon3_zero, jetMon3_one, jetMon3_two]; omega
          have : q'.1 = q.1 := by simpa [degV, hdeg_e0] using hs.2.1.symm
          exact hqne (Fin.ext this)
        rw [h0, mul_zero]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have h0 := Fintype.linearIndependent_iff.mp (hvblk_li q) _ hq_sum (eqvSig idx).2
    rw [show (⟨q, (eqvSig idx).2⟩ : SigIdx) = eqvSig idx from Sigma.eta _, Equiv.symm_apply_apply] at h0
    exact h0
  -- Split into the two cases `a = 0` vs `a ≠ 0`!
  by_cases ha0 : a = 0
  · -- Case `a = 0`: `residue i 0 b c' = 0`; multiply each `V idx` by `(X i)^p` for `p : Fin (B + 1)`!
    let m := (B + 1) * s
    let eqvM : Fin m ≃ Fin (B + 1) × Fin s := (finProdFinEquiv).symm
    let toSrc (p : Fin (B + 1)) (idx : Fin s) : TrueSource2 F :=
      MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F))) (V idx) *
        MvPolynomial.C (Polynomial.C (MvPolynomial.X i ^ p.1))
    have hcoeff_toSrc (p : Fin (B + 1)) (idx : Fin s) (e : Fin 3 →₀ ℕ) (aX : ℕ) (sv : Fin 2 →₀ ℕ) :
        sourceCoeff2 (toSrc p idx) e aX sv =
          if sv = Finsupp.single i p.1 then ((V idx).coeff e).coeff aX else 0 := by
      simp only [sourceCoeff2, toSrc, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul',
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases h : Finsupp.single i p.1 = sv
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    let vecs : Fin m → SimplePoleKer F i B L D w t u g a b c' := fun t_idx =>
      let p := (eqvM t_idx).1
      let idx := (eqvM t_idx).2
      ⟨⟨toSrc p idx, fun e aX sv hnz => by
          rw [hcoeff_toSrc] at hnz
          split_ifs at hnz with hsv
          · subst hsv
            have hs := hV_supp idx e aX hnz
            refine ⟨hs.1, hs.2.2.1, by simp; omega, ?_⟩
            fin_cases i <;> simp [otherBlock]
          · exact (hnz rfl).elim⟩,
        fun r hr => by
          have hhasse : sourceHasse2Gen i r (toSrc p idx) =
              if r ≤ p.1 then
                (p.1.choose r : F) • (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F))) (V idx) *
                  MvPolynomial.C (Polynomial.C (MvPolynomial.X i ^ (p.1 - r))))
              else 0 := by
            apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
            change (((sourceHasse2Gen i r (toSrc p idx)).coeff e).coeff aX).coeff sv = _
            rw [coeff_sourceHasse2Gen]
            have hsc : (((toSrc p idx).coeff e).coeff aX) =
                (((V idx).coeff e).coeff aX) • (MvPolynomial.X i ^ p.1 : Seed F) := by
              apply MvPolynomial.ext; intro sv'
              change sourceCoeff2 (toSrc p idx) e aX sv' = _
              rw [hcoeff_toSrc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_smul,
                MvPolynomial.coeff_monomial, smul_eq_mul]
              by_cases h : sv' = Finsupp.single i p.1
              · rw [if_pos h, if_pos h.symm, mul_one]
              · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
            rw [hsc, map_smul, MvPolynomial.coeff_smul]
            have hseed_pow : K1_14_1_3.seedCoeff (R := F) i r (MvPolynomial.X i ^ p.1) =
                if r ≤ p.1 then (p.1.choose r : F) • (MvPolynomial.X i ^ (p.1 - r) : Seed F) else 0 := by
              change (K1_14_1_3.translation i (MvPolynomial.X i ^ p.1)).coeff r = _
              have htr : K1_14_1_3.translation i (MvPolynomial.X i ^ p.1 : Seed F) =
                  (Polynomial.C (MvPolynomial.X i) + Polynomial.X) ^ p.1 := by
                simp [K1_14_1_3.translation]
              rw [htr, add_comm, add_pow, Polynomial.finsetSum_coeff]
              by_cases hrp : r ≤ p.1
              · rw [if_pos hrp, Finset.sum_eq_single r]
                · rw [← map_pow Polynomial.C,
                    show (p.1.choose r : Polynomial (Seed F)) = Polynomial.C (p.1.choose r : Seed F) from by simp,
                    mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ r), Polynomial.coeff_C_mul_X_pow,
                    if_pos rfl, MvPolynomial.smul_eq_C_mul, mul_comm]
                  simp
                · intro j _ hjne
                  rw [← map_pow Polynomial.C,
                    show (p.1.choose j : Polynomial (Seed F)) = Polynomial.C (p.1.choose j : Seed F) from by simp,
                    mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow,
                    if_neg (Ne.symm hjne)]
                · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
              · rw [if_neg hrp]
                apply Finset.sum_eq_zero; intro j hj
                rw [Finset.mem_range] at hj
                rw [← map_pow Polynomial.C,
                  show (p.1.choose j : Polynomial (Seed F)) = Polynomial.C (p.1.choose j : Seed F) from by simp,
                  mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow,
                  if_neg (by omega)]
            rw [hseed_pow]
            split_ifs with hrp
            · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, Polynomial.coeff_smul,
                MvPolynomial.coeff_smul, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
                Polynomial.coeff_C_mul, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom,
                Polynomial.coeff_map, mul_comm (MvPolynomial.X i ^ (p.1 - r)) (MvPolynomial.C _),
                MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul,
                smul_eq_mul, smul_eq_mul, smul_eq_mul]
              ring
            · simp
          rw [hhasse]
          split_ifs with hrp
          · rw [map_smul, map_mul, Algebra.smul_def]
            refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
            have hres0 : residue i a b c' = 0 := by simp [ha0, residue]
            rw [hres0, map_zero, forward2Gen_zero_map_localJet]
            have h0ker := hvblk_ker (eqvSig idx).1 (eqvSig idx).2 0 (Nat.zero_le g)
            have hhasse0 : hasseY 0 (V idx) = V idx := by
              conv_lhs => rw [(V idx).as_sum, map_sum]
              conv_rhs => rw [(V idx).as_sum]
              apply Finset.sum_congr rfl; intro e _
              rw [hasseY_monomial]; simp [Finsupp.single_zero]
            rw [hhasse0] at h0ker
            exact fwdX_C_dvd_of_localTrunc_zero (algebraMap F (SeedFrac F)) L (V idx) h0ker
          · simp⟩
    refine ⟨m, vecs, by dsimp only [m, s]; omega, ?_, ?_⟩
    · rw [linearIndependent_simplePoleKer_iff]
      intro cf hc' t_idx
      set p := (eqvM t_idx).1
      -- Project onto `sv = Finsupp.single i p.1` to get `∑ idx, cf (eqvM.symm (p, idx)) • V idx = 0`!
      have hV0 : ∑ idx : Fin s, cf (eqvM.symm (p, idx)) • V idx = 0 := by
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
          show ((0 : LocalJet F).coeff e).coeff aX = 0 from by simp]
        have hval := congrArg (fun P : SimplePoleKer F i B L D w t u g a b c' =>
          sourceCoeff2 P.1.1 e aX (Finsupp.single i p.1)) hc'
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, sourceCoeff2,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff,
          Polynomial.coeff_smul, smul_eq_mul] at hval
        rw [show (((0 : TrueSource2 F).coeff e).coeff aX).coeff (Finsupp.single i p.1) = 0 from by simp] at hval
        rw [← hval, ← Equiv.sum_comp eqvM.symm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single p]
        · apply Finset.sum_congr rfl; intro idx _
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
          congr 1
          change ((V idx).coeff e).coeff aX =
            sourceCoeff2 (toSrc (eqvM (eqvM.symm (p, idx))).1 (eqvM (eqvM.symm (p, idx))).2) e aX (Finsupp.single i p.1)
          rw [Equiv.apply_symm_apply, hcoeff_toSrc, if_pos rfl]
        · intro p' _ hpne
          apply Finset.sum_eq_zero; intro idx _
          change cf (eqvM.symm (p', idx)) *
            sourceCoeff2 (toSrc (eqvM (eqvM.symm (p', idx))).1 (eqvM (eqvM.symm (p', idx))).2) e aX (Finsupp.single i p.1) = 0
          rw [Equiv.apply_symm_apply, hcoeff_toSrc]
          have hne : Finsupp.single i p.1 ≠ Finsupp.single i p'.1 := fun h =>
            hpne (Fin.ext (by simpa using (congrArg (fun f : Fin 2 →₀ ℕ => f i) h).symm))
          rw [if_neg hne, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      have h0 := Fintype.linearIndependent_iff.mp hV_li _ hV0 (eqvM t_idx).2
      rw [show (p, (eqvM t_idx).2) = eqvM t_idx from Prod.eta _, Equiv.symm_apply_apply] at h0
      exact h0
    · intro t_idx e aX sv hnz
      change sourceCoeff2 (toSrc (eqvM t_idx).1 (eqvM t_idx).2) e aX sv ≠ 0 at hnz
      rw [hcoeff_toSrc] at hnz
      split_ifs at hnz with hsv
      · exact (hV_supp (eqvM t_idx).2 e aX hnz).2.2.2
      · exact (hnz rfl).elim
  · -- Case `a ≠ 0`: apply `translateYNegCoeff` + `poly_column_reduction` + `mobiusHomog B a b c'`!
    -- Define the finite row index set `GradeRows` of all `(e, aX)` in grade `k.1` with `TriSupport D w t u e ∧ aX < L`:
    let GradeRows : Finset ((Fin 3 →₀ ℕ) × ℕ) :=
      ((triSupportFinset D w t u) ×ˢ (Finset.range L)).filter
        (fun ea => ea.2 + w = k.1 + (ea.1 1 + 2 * ea.1 2))
    let M : Fin s → GradeRows → Polynomial F := fun idx r =>
      translateYNegCoeff (V idx) r.1.1 r.1.2
    -- 1. Nonzero `s × s` minor at `u = 0`!
    have hnzM : ∃ σ : Fin s ↪ GradeRows, (Matrix.of fun idx j => M idx (σ j)).det ≠ 0 := by
      -- Evaluating `M` at `0` gives `(V idx).coeff r.1.1 |>.coeff r.1.2`, which are linearly independent!
      have hli0 : LinearIndependent F (fun idx : Fin s => fun r : GradeRows => (M idx r).eval 0) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        apply Fintype.linearIndependent_iff.mp hV_li c
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
          show ((0 : LocalJet F).coeff e).coeff aX = 0 from by simp]
        by_cases hmem : (e, aX) ∈ GradeRows
        · have h0 := congrFun hc ⟨(e, aX), hmem⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M,
            translateYNegCoeff_eval_zero] at h0
          simpa [MvPolynomial.coeff_smul, Polynomial.coeff_smul] using h0
        · apply Finset.sum_eq_zero; intro idx _
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
          have h0 : ((V idx).coeff e).coeff aX = 0 := by
            by_contra hnz
            have hs := hV_supp idx e aX hnz
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨mem_triSupportFinset.mpr hs.1, Finset.mem_range.mpr hs.2.2.1⟩, hs.2.2.2⟩)
          rw [h0, mul_zero]
      obtain ⟨σ, hσ⟩ := exists_det_ne_zero_of_linearIndependent _ hli0
      refine ⟨σ, fun h0 => hσ ?_⟩
      have hmap := RingHom.map_det (Polynomial.evalRingHom (0 : F)) (Matrix.of fun idx j => M idx (σ j))
      rw [h0, map_zero] at hmap
      simpa [Matrix.map] using hmap.symm
    -- 2. Every `s × s` minor of `M` has `natDegree ≤ gradeG D w t u L g k.1`!
    have hM_deg (idx : Fin s) (r : GradeRows) :
        (M idx r).natDegree ≤ degV idx - (r.1.1 0 + r.1.1 1 + r.1.1 2) ∧
        (degV idx < r.1.1 0 + r.1.1 1 + r.1.1 2 → M idx r = 0) := by
      unfold M translateYNegCoeff
      constructor
      · refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun d hd => ?_⟩
        dsimp only [Function.comp_apply]
        split_ifs with h
        · by_cases hnz : ((V idx).coeff d).coeff r.1.2 = 0
          · simp [hnz]
          · have hs := hV_supp idx d r.1.2 hnz
            have hsub : d 0 - r.1.1 0 = degV idx - (r.1.1 0 + r.1.1 1 + r.1.1 2) := by omega
            rw [hsub]
            exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
        · simp
      · intro hlt
        apply Finset.sum_eq_zero; intro d hd
        split_ifs with h
        · by_cases hnz : ((V idx).coeff d).coeff r.1.2 = 0
          · simp [hnz]
          · have hs := hV_supp idx d r.1.2 hnz; omega
        · rfl
    have hdegM (σ : Fin s ↪ GradeRows) :
        (Matrix.of fun idx j => M idx (σ j)).det.natDegree ≤ gradeG D w t u L g k.1 := by
      rw [Matrix.det_apply]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun π _ => ?_⟩
      dsimp only [Function.comp_apply]
      rw [Units.smul_def, zsmul_eq_mul,
        show ((π.sign : ℤ) : Polynomial F) = Polynomial.C ((π.sign : ℤ) : F) from by simp]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      by_cases hvalid : ∀ j : Fin s, (σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2 ≤ degV (π j)
      · have hprod_le : (∏ j : Fin s, M (π j) (σ j)).natDegree ≤
            ∑ j : Fin s, (degV (π j) - ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2)) :=
          (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => (hM_deg (π j) (σ j)).1)
        -- Sum of `degV (π j)` = `gradeNum D w t u L g k.1`!
        have hsum_degV : ∑ j : Fin s, degV (π j) = gradeNum D w t u L g k.1 := by
          rw [Equiv.sum_comp π degV, ← Equiv.sum_comp eqvSig.symm]
          simp only [degV, Equiv.apply_symm_apply]
          rw [Fintype.sum_sigma]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          exact Fin.sum_univ_eq_sum_range (fun q => q * uCount w t u L g q k.1) (D + 1)
        -- Sum of `deg(σ j)` ≥ `greedyFill (fun q => cCount w t u L q k.1) D s`!
        have hsum_degR : greedyFill (fun q => cCount w t u L q k.1) D s ≤
            ∑ j : Fin s, ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2) := by
          apply greedyFill_le_inj D (fun r : GradeRows => r.1.1 0 + r.1.1 1 + r.1.1 2)
          · intro r
            have hr := (Finset.mem_product.mp (Finset.mem_filter.mp r.2).1).1
            exact (mem_triSupportFinset.mp hr).1
          · intro q hqD
            -- Inject `{r : GradeRows | deg r = q}` into `colsOf q` via `r ↦ (r.1.1 1 + r.1.1 2, r.1.1 2)`!
            let proj : GradeRows → ℕ × ℕ := fun r => (r.1.1 1 + r.1.1 2, r.1.1 2)
            have hcard_le : (Finset.univ.filter (fun r : GradeRows => r.1.1 0 + r.1.1 1 + r.1.1 2 = q)).card ≤
                (colsOf q).card := by
              refine Finset.card_le_card_of_injOn proj ?_ ?_
              · intro r hr
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
                have hr2 := r.2
                simp only [GradeRows, Finset.mem_filter, Finset.mem_product, mem_triSupportFinset,
                  TriSupport, Finset.mem_range] at hr2
                simp only [Finset.mem_coe, colsOf, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range, proj]
                refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
              · intro r1 hr1 r2 hr2 hproj
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
                have h1 := (Finset.mem_filter.mp r1.2).2
                have h2 := (Finset.mem_filter.mp r2.2).2
                have hp1 := congrArg Prod.fst hproj
                have hp2 := congrArg Prod.snd hproj
                dsimp only [proj] at hp1 hp2
                apply Subtype.ext; apply Prod.ext
                · ext idx'; fin_cases idx'
                  · change r1.1.1 0 = r2.1.1 0; omega
                  · change r1.1.1 1 = r2.1.1 1; omega
                  · change r1.1.1 2 = r2.1.1 2; omega
                · omega
            exact hcard_le
        have hsub_sum : ∑ j : Fin s, (degV (π j) - ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2)) +
            ∑ j : Fin s, ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2) =
            ∑ j : Fin s, degV (π j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hvalid j)
        unfold gradeG
        dsimp only [Matrix.of_apply, s] at hprod_le hsum_degV hsum_degR hsub_sum ⊢
        omega
      · push Not at hvalid
        obtain ⟨j0, hj0⟩ := hvalid
        have h0 : ∏ j : Fin s, M (π j) (σ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j0) ((hM_deg (π j0) (σ j0)).2 hj0)
        simp [h0]
    -- 3. Apply `poly_column_reduction` to `M`!
    obtain ⟨N, hNspan, hNli, hNdeg⟩ := poly_column_reduction M hnzM hdegM
    choose cN hcN using hNspan
    -- 4. Build the shifted reduced columns `u^p * N idx` (`p < B + 1 - colDeg (N idx)`),
    --    and apply `mobiusHomog B a b c'` to each entry!
    let ShiftIdx := Σ idx : Fin s, Fin (B + 1 - colDeg (N idx))
    let m := Fintype.card ShiftIdx
    let eqvM : Fin m ≃ ShiftIdx := (Fintype.equivFinOfCardEq rfl).symm
    have hm_ge : (B + 1) * s - gradeG D w t u L g k.1 ≤ m := by
      have h1 := nat_sub_sum_ge B (fun idx : Fin s => colDeg (N idx))
      rw [mul_comm s (B + 1)] at h1
      have hcard : m = ∑ idx : Fin s, (B + 1 - colDeg (N idx)) := by
        simp [m, ShiftIdx, Fintype.card_sigma]
      omega
    let polyEntryOf (x : ShiftIdx) (e : Fin 3 →₀ ℕ) (aX : ℕ) : Polynomial F :=
      if h : (e, aX) ∈ GradeRows then Polynomial.X ^ (x.2 : ℕ) * N x.1 ⟨(e, aX), h⟩ else 0
    have hpoly_deg (x : ShiftIdx) (e : Fin 3 →₀ ℕ) (aX : ℕ) : (polyEntryOf x e aX).natDegree ≤ B := by
      dsimp only [polyEntryOf]
      split_ifs with h
      · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X ^ (x.2 : ℕ)) (q := N x.1 ⟨(e, aX), h⟩)
        have h2 := Polynomial.natDegree_X_pow_le (R := F) (x.2 : ℕ)
        have h3 := natDegree_le_colDeg (N x.1) ⟨(e, aX), h⟩
        have h4 : (x.2 : ℕ) < B + 1 - colDeg (N x.1) := x.2.2
        omega
      · simp
    let toSrc (x : ShiftIdx) : TrueSource2 F :=
      ∑ r ∈ GradeRows,
        MvPolynomial.monomial r.1 (Polynomial.monomial r.2
          (embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1 r.2))))
    have htoSrc_coeff (x : ShiftIdx) (e : Fin 3 →₀ ℕ) (aX : ℕ) :
        ((toSrc x).coeff e).coeff aX = embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x e aX)) := by
      dsimp only [toSrc]
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases h : (e, aX) ∈ GradeRows
      · rw [Finset.sum_eq_single (e, aX)]
        · simp
        · intro r _ hrne
          by_cases h1 : r.1 = e
          · have h2 : r.2 ≠ aX := fun h2 => hrne (Prod.ext h1 h2)
            simp [MvPolynomial.coeff_monomial, h1, Polynomial.coeff_monomial, h2]
          · simp [MvPolynomial.coeff_monomial, h1]
        · intro h'; exact (h' h).elim
      · rw [Finset.sum_eq_zero]
        · simp [polyEntryOf, h, mobiusHomog, embedUnivarSeed]
        · intro r hr
          have hrne : r ≠ (e, aX) := fun heq => h (heq ▸ hr)
          by_cases h1 : r.1 = e
          · have h2 : r.2 ≠ aX := fun h2 => hrne (Prod.ext h1 h2)
            simp [MvPolynomial.coeff_monomial, h1, Polynomial.coeff_monomial, h2]
          · simp [MvPolynomial.coeff_monomial, h1]
    have htoSrc_slice (x : ShiftIdx) : toSrc x ∈ SingleSeedSlice F i B L D w t u := by
      intro e aX sv hnz
      change (((toSrc x).coeff e).coeff aX).coeff sv ≠ 0 at hnz
      rw [htoSrc_coeff, embedUnivarSeed_coeff] at hnz
      split_ifs at hnz with ho
      · have hmem : (e, aX) ∈ GradeRows := by
          by_contra hnot
          simp [polyEntryOf, hnot, mobiusHomog] at hnz
        have hdeg_mob := mobiusHomog_natDegree_le B a b c' (polyEntryOf x e aX)
        have hsv : sv i ≤ B := by
          by_contra hgt; push Not at hgt
          exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_mob hgt))
        have hgr := Finset.mem_filter.mp hmem
        have hp := Finset.mem_product.mp hgr.1
        exact ⟨mem_triSupportFinset.mp hp.1, Finset.mem_range.mp hp.2, hsv, ho⟩
      · exact (hnz rfl).elim
    have htoSrc_ker (x : ShiftIdx) :
        (⟨toSrc x, htoSrc_slice x⟩ : SingleSeedSlice F i B L D w t u) ∈ SimplePoleKer F i B L D w t u g a b c' := by
      apply mobius_centered_mem_ker i B L D g a b c' hb V
        (fun idx e he => by
          obtain ⟨aX, haX⟩ : ∃ aX, ((V idx).coeff e).coeff aX ≠ 0 := by
            by_contra! hall; apply MvPolynomial.mem_support_iff.mp he
            apply Polynomial.ext; intro aX; simpa using hall aX
          have hs := hV_supp idx e aX haX
          have hD := (eqvSig idx).1.2; dsimp only [degV] at hs; omega)
        (fun idx r hr => hvblk_ker (eqvSig idx).1 (eqvSig idx).2 r hr)
        (fun idx => Polynomial.X ^ (x.2 : ℕ) * cN x.1 idx)
        (polyEntryOf x)
        (hpoly_deg x)
        (toSrc x)
        (htoSrc_coeff x)
      intro R _ _ u0 y z v base hbase
      -- Expand `∑ e ∈ (toSrc x).support, ∑ k ∈ ...` to `∑ r ∈ GradeRows`!
      have hsum_GR :
          ∑ e ∈ (toSrc x).support, ∑ aX ∈ ((toSrc x).coeff e).support,
            Polynomial.aeval u0 (polyEntryOf x e aX) * base (Polynomial.monomial aX 1) * y ^ e 0 * z ^ e 1 * v ^ e 2 =
          ∑ r ∈ GradeRows,
            Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 := by
        let S_sup := (toSrc x).support.biUnion fun e => ((toSrc x).coeff e).support.image fun aX => (e, aX)
        have hsub : S_sup ⊆ GradeRows := by
          intro r hr
          simp only [S_sup, Finset.mem_biUnion, Finset.mem_image] at hr
          obtain ⟨e, _, aX, haX, rfl⟩ := hr
          by_contra hnot
          apply Polynomial.mem_support_iff.mp haX
          rw [htoSrc_coeff]; simp [polyEntryOf, hnot, mobiusHomog, embedUnivarSeed]
        have hL : ∑ e ∈ (toSrc x).support, ∑ aX ∈ ((toSrc x).coeff e).support,
            Polynomial.aeval u0 (polyEntryOf x e aX) * base (Polynomial.monomial aX 1) * y ^ e 0 * z ^ e 1 * v ^ e 2 =
            ∑ r ∈ S_sup,
              Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 := by
          unfold S_sup
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro e _
            rw [Finset.sum_image]
            intro a1 _ a2 _ h; exact congrArg Prod.snd h
          · intro e1 _ e2 _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro r h1 h2; simp only [Finset.mem_image] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
            exact hne (congrArg Prod.fst heq).symm
        rw [hL]
        refine Finset.sum_subset hsub fun r hr hnot => ?_
        have h0 : ((toSrc x).coeff r.1).coeff r.2 = 0 := by
          by_contra hnz
          apply hnot
          simp only [S_sup, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨r.1, MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [h]),
            r.2, Polynomial.mem_support_iff.mpr hnz, rfl⟩
        rw [htoSrc_coeff] at h0
        have hp0 : polyEntryOf x r.1 r.2 = 0 := by
          have hmob0 : mobiusHomog B a b c' (polyEntryOf x r.1 r.2) = mobiusHomog B a b c' 0 := by
            apply embedUnivarSeed_injective i
            rw [h0]; simp [mobiusHomog, embedUnivarSeed]
          exact mobiusHomog_injective B ha0 hb c' (hpoly_deg x r.1 r.2) (by simp) hmob0
        rw [hp0, map_zero, zero_mul, zero_mul, zero_mul, zero_mul]
      rw [hsum_GR]
      -- Substitute `polyEntryOf x r.1 r.2 = X^{x.2} * ∑ idx, cN x.1 idx * translateYNegCoeff (V idx) r.1 r.2`!
      have hterm (r : (Fin 3 →₀ ℕ) × ℕ) (hr : r ∈ GradeRows) :
          Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 =
          ∑ idx : Fin s,
            Polynomial.aeval u0 (Polynomial.X ^ (x.2 : ℕ) * cN x.1 idx) *
              (Polynomial.aeval u0 (translateYNegCoeff (V idx) r.1 r.2) *
                base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2) := by
        simp only [polyEntryOf, dif_pos hr, hcN x.1 ⟨r, hr⟩, Finset.mul_sum, map_sum,
          map_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro idx _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro idx _
      rw [← Finset.mul_sum]
      congr 1
      apply translateYNegCoeff_eval_identity (V idx) GradeRows _ u0 y z v base hbase
      intro d hd aX haX m hm
      have hs := hV_supp idx d aX (Polynomial.mem_support_iff.mp haX)
      simp only [GradeRows, Finset.mem_filter, Finset.mem_product, mem_triSupportFinset,
        TriSupport, Finset.mem_range, jetMon3_zero, jetMon3_one, jetMon3_two]
      have hdTri := hs.1; unfold TriSupport at hdTri
      exact ⟨⟨⟨by omega, hdTri.2.1, hdTri.2.2.1, hdTri.2.2.2⟩, hs.2.2.1⟩, hs.2.2.2⟩
    let vecs : Fin m → SimplePoleKer F i B L D w t u g a b c' := fun t_idx =>
      ⟨⟨toSrc (eqvM t_idx), htoSrc_slice (eqvM t_idx)⟩, htoSrc_ker (eqvM t_idx)⟩
    refine ⟨m, vecs, hm_ge, ?_, ?_⟩
    · -- Linear independence from `reduced_shifts_linearIndependent` + `mobiusHomog_injective`!
      have hli_shift := reduced_shifts_linearIndependent (B := B) N hNli
      rw [linearIndependent_simplePoleKer_iff]
      intro cf hc' t_idx
      have hrel : ∑ x : ShiftIdx, cf (eqvM.symm x) • (fun r : GradeRows => Polynomial.X ^ (x.2 : ℕ) * N x.1 r) = 0 := by
        funext r
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
        have hdeg_sum : (∑ x : ShiftIdx, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)).natDegree ≤ B := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun x _ => ?_⟩
          dsimp only [Function.comp_apply]
          have h1 := Polynomial.natDegree_smul_le (cf (eqvM.symm x)) (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)
          have h2 := hpoly_deg x r.1.1 r.1.2
          simp only [polyEntryOf, dif_pos r.2] at h2
          exact h1.trans h2
        apply mobiusHomog_injective B ha0 hb c' hdeg_sum (by simp)
        apply embedUnivarSeed_injective i
        have hval := congrArg (fun P : SimplePoleKer F i B L D w t u g a b c' =>
          ((P.1.1.coeff r.1.1).coeff r.1.2)) hc'
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul] at hval
        rw [show ((0 : TrueSource2 F).coeff r.1.1).coeff r.1.2 = 0 from by simp] at hval
        have hmob_sum : mobiusHomog B a b c' (∑ x : ShiftIdx, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)) =
            ∑ x : ShiftIdx, cf (eqvM.symm x) • mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2) := by
          have hadd : ∀ s0 : Finset ShiftIdx,
              mobiusHomog B a b c' (∑ x ∈ s0, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)) =
                ∑ x ∈ s0, cf (eqvM.symm x) • mobiusHomog B a b c' (Polynomial.X ^ (x.2 : ℕ) * N x.1 r) := by
            intro s0; induction s0 using Finset.induction_on with
            | empty => simp [mobiusHomog]
            | insert x s0 hx ih =>
              rw [Finset.sum_insert hx, mobiusHomog_add, mobiusHomog_smul, ih, Finset.sum_insert hx]
          rw [hadd]
          apply Finset.sum_congr rfl; intro x _; simp [polyEntryOf, dif_pos r.2]
        rw [hmob_sum, show mobiusHomog B a b c' 0 = 0 from by simp [mobiusHomog],
          show embedUnivarSeed i (0 : Polynomial F) = 0 from by simp [embedUnivarSeed],
          show embedUnivarSeed i (∑ x : ShiftIdx, cf (eqvM.symm x) • mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) =
            ∑ x : ShiftIdx, cf (eqvM.symm x) • embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) from by
            simp only [embedUnivarSeed, map_sum, map_smul]]
        rw [← hval, ← Equiv.sum_comp eqvM.symm]
        apply Finset.sum_congr rfl; intro x _
        congr 1
        change embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) =
          ((toSrc (eqvM (eqvM.symm x))).coeff r.1.1).coeff r.1.2
        rw [Equiv.apply_symm_apply, htoSrc_coeff]
      have h0 := Fintype.linearIndependent_iff.mp hli_shift _ hrel (eqvM t_idx)
      rw [Equiv.symm_apply_apply] at h0
      exact h0
    · intro t_idx e aX sv hnz
      change (((toSrc (eqvM t_idx)).coeff e).coeff aX).coeff sv ≠ 0 at hnz
      rw [htoSrc_coeff] at hnz
      have hmem : (e, aX) ∈ GradeRows := by
        by_contra hnot; simp [polyEntryOf, hnot, mobiusHomog, embedUnivarSeed] at hnz
      exact (Finset.mem_filter.mp hmem).2

set_option maxSynthPendingDepth 16 in
/-- **Theorem 25.P (Local Simple-Pole Kernel Dimension Lower Bound):**
Over ANY field `F`, for ANY `a, b, c' : F` with `b ≠ 0`, the simple-pole Hasse kernel
`SimplePoleKer F i B L D w t u g a b c'` inside `SingleSeedSlice F i B L D w t u`
has `F`-dimension at least `(B + 1) * pluckerU D w t u L g - pluckerG D w t u L g`. -/
theorem simple_pole_kernel_finrank_ge (F : Type) [Field F] (i : Fin 2)
    (B L D w t u g : ℕ) (a b c' : F) (hb : b ≠ 0) :
    (B + 1) * pluckerU D w t u L g - pluckerG D w t u L g ≤
      Module.finrank F (SimplePoleKer F i B L D w t u g a b c') := by
  classical
  -- Combine all grades `k : Fin (w + L)` into ONE linearly independent family!
  choose mG vecsG hmG hliG hsuppG using fun k : Fin (w + L) =>
    simple_pole_grade_kernel_ge F i B L D w t u g a b c' hb k
  let AllIdx := Σ k : Fin (w + L), Fin (mG k)
  let allVecs : AllIdx → SimplePoleKer F i B L D w t u g a b c' := fun p => vecsG p.1 p.2
  let toAmb : SimplePoleKer F i B L D w t u g a b c' →ₗ[F] TrueSource2 F :=
    (SingleSeedSlice F i B L D w t u).subtype.comp (SimplePoleKer F i B L D w t u g a b c').subtype
  have hli_amb : LinearIndependent F (toAmb ∘ allVecs) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    -- Slice `hc` by grade `k = p.1`: distinct grades have disjoint `(e, aX)` supports!
    have hk0 : ∑ j : Fin (mG p.1), c ⟨p.1, j⟩ • toAmb (vecsG p.1 j) = 0 := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
      rw [show (((∑ j : Fin (mG p.1), c ⟨p.1, j⟩ • toAmb (vecsG p.1 j)).coeff e).coeff aX).coeff sv =
          ∑ j : Fin (mG p.1), c ⟨p.1, j⟩ * sourceCoeff2 (vecsG p.1 j).1.1 e aX sv from by
        simp only [toAmb, LinearMap.comp_apply, Submodule.coe_subtype, sourceCoeff2, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]]
      rw [show (((0 : TrueSource2 F).coeff e).coeff aX).coeff sv = 0 from by simp]
      by_cases hgr : aX + w = p.1.1 + (e 1 + 2 * e 2)
      · have hval := congrArg (fun P : TrueSource2 F => sourceCoeff2 P e aX sv) hc
        rw [show sourceCoeff2 (∑ q : AllIdx, c q • (toAmb ∘ allVecs) q) e aX sv =
            ∑ q : AllIdx, c q * sourceCoeff2 (vecsG q.1 q.2).1.1 e aX sv from by
          simp only [sourceCoeff2, Function.comp_apply, toAmb, LinearMap.comp_apply,
            Submodule.coe_subtype, allVecs, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
            Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]] at hval
        rw [show sourceCoeff2 (0 : TrueSource2 F) e aX sv = 0 from by simp [sourceCoeff2]] at hval
        rw [Fintype.sum_sigma] at hval
        rw [Finset.sum_eq_single p.1] at hval
        · exact hval
        · intro k' _ hkne
          apply Finset.sum_eq_zero; intro j _
          have h0 : sourceCoeff2 (vecsG k' j).1.1 e aX sv = 0 := by
            by_contra hnz
            exact hkne (Fin.ext (by have := hsuppG k' j e aX sv hnz; omega))
          rw [h0, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · apply Finset.sum_eq_zero; intro j _
        have h0 : sourceCoeff2 (vecsG p.1 j).1.1 e aX sv = 0 := by
          by_contra hnz; exact hgr (hsuppG p.1 j e aX sv hnz)
        rw [h0, mul_zero]
    have hker_toAmb : LinearMap.ker toAmb = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y h; exact Subtype.ext (Subtype.ext h)
    have hliG_amb : LinearIndependent F (fun j => toAmb (vecsG p.1 j)) :=
      (hliG p.1).map' toAmb hker_toAmb
    exact Fintype.linearIndependent_iff.mp hliG_amb (fun j => c ⟨p.1, j⟩) hk0 p.2
  have hli_all : LinearIndependent F allVecs := hli_amb.of_comp toAmb
  haveI : Module.Finite F (SingleSeedSlice F i B L D w t u) :=
    finite_singleSeedSlice F i B L D w t u
  haveI : IsNoetherian F (SingleSeedSlice F i B L D w t u) :=
    isNoetherian_of_isNoetherianRing_of_finite F _
  haveI : Module.Finite F (SimplePoleKer F i B L D w t u g a b c') :=
    Module.Finite.of_injective (SimplePoleKer F i B L D w t u g a b c').subtype Subtype.val_injective
  have hcard_le : Fintype.card AllIdx ≤ Module.finrank F (SimplePoleKer F i B L D w t u g a b c') :=
    hli_all.fintype_card_le_finrank
  have hsum_ge : (B + 1) * pluckerU D w t u L g - pluckerG D w t u L g ≤ Fintype.card AllIdx := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h1 : ∑ k : Fin (w + L), ((B + 1) * gradeU D w t u L g k.1 - gradeG D w t u L g k.1) ≤
        ∑ k : Fin (w + L), mG k :=
      Finset.sum_le_sum fun k _ => hmG k
    have h2 : ∑ k : Fin (w + L), ((B + 1) * gradeU D w t u L g k.1) ≤
        (∑ k : Fin (w + L), ((B + 1) * gradeU D w t u L g k.1 - gradeG D w t u L g k.1)) +
        ∑ k : Fin (w + L), gradeG D w t u L g k.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by omega
    have hU : ∑ k : Fin (w + L), ((B + 1) * gradeU D w t u L g k.1) = (B + 1) * pluckerU D w t u L g := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]; rfl
    have hG : ∑ k : Fin (w + L), gradeG D w t u L g k.1 = pluckerG D w t u L g := by
      rw [Fin.sum_univ_eq_sum_range]; rfl
    omega
  exact hsum_ge.trans hcard_le

end SimplePoleKerSec

end

end Koala7000.Plucker
