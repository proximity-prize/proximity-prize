-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.PluckerSources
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
section LocalHasseY
variable {F : Type} [Field F]
def shearCoeff (q j i y h : ℕ) : F :=
  if i ≤ y then (-1 : F) ^ (y - i) * ((q - j).choose h : F) * ((q - j - h).choose (y - i) : F) else 0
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
      ·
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
section SimplePoleKerSec
variable {F : Type} [Field F]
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
def translateYNegCoeff (V : LocalJet F) (e : Fin 3 →₀ ℕ) (a : ℕ) : Polynomial F :=
  ∑ d ∈ V.support,
    if d 1 = e 1 ∧ d 2 = e 2 ∧ e 0 ≤ d 0 then
      Polynomial.C (((V.coeff d).coeff a) * (-1 : F) ^ (d 0 - e 0) * ((d 0).choose (e 0) : F)) *
        Polynomial.X ^ (d 0 - e 0)
    else 0
lemma translateYNegCoeff_eval_zero (V : LocalJet F) (e : Fin 3 →₀ ℕ) (a : ℕ) :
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
lemma translateYNegCoeff_eval_identity {R : Type*} [CommRing R] [Algebra F R]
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
lemma forward2Gen_zero_map_localJet (V : LocalJet F) :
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
end SimplePoleKerSec
end
end Koala7000.Plucker
end
