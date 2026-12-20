import ProximityPrize.SubmissionLower.Plucker25PLocal

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-!
# Graded Plucker Pole Codimension and Order-2 Donor Existence (`Plucker25P.lean`)

Completes Theorem 25.P over `K1_14.L`:
1. Single-block forward map, `otherSlice` decomposition, and `singleBlockPoleSliceSpace`.
2. Coalescing single-block deformation over `Parameter = Polynomial L` using
   `K1_14_1_7_3.blockLift` and `K1_14_1_7.specialization_rank_le`, transferring
   `simple_pole_kernel_finrank_ge` from generic split simple poles to arbitrary repeated poles
   (`singleSlice_pole_codim_le`, `singleBlockPole_codim_le`).
3. Rectangular-weighted order-2 ambient space `TriWeightedAmbient`, exact dimension lower bound,
   existence of 1-pole and 2-pole Hasse-transported donors (`exists_one_pole_donor`,
   `exists_two_pole_donor`), evaluation vanishing (`evalAt2_zero_of_one_pole`,
   `evalAt2_zero_of_two_pole`), and postgraph nonvanishing (`postgraph2_ne_zero`).
-/

namespace Koala7000.Plucker

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open K1_14_1_7 (Parameter GenericField Seed SeedFrac Exponent specialPoint genericPoint
  liftAt residue)
open K1_14_1_7_3 (BlockLift blockLift movingBlock movingBlock_spec movingBlock_degree
  generic_injective constGeneric genericBlock deriv_eval_ne_zero constant_eval_ne_zero
  generic_den generic_centre other_invol sum_other specialSeed seedEmbed seedEmbed_ne_zero)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open scoped Polynomial BigOperators

/-! ### 1. Single-Block Forward Map, `otherSlice`, and `singleBlockPoleSliceSpace` -/

/-- Single-block rational CRT lift for pole block `i : Fin 2`. -/
def singleLift {h : ℕ} {D : PoleData h} (i : Fin 2) (Crt : CRTLift D) : Polynomial SeedField :=
  (seedInField i (Crt.denominator i))⁻¹ • (Crt.numerator i).map (seedInField i)

/-- Single-block pole vanishing subspace with active-parameter Hasse transport through order `g`. -/
def singleBlockPoleSpace {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) (Lpole g : ℕ) : Submodule L Source2 where
  carrier := {P | ∀ r ≤ g,
    (MvPolynomial.C (((D.block i).map (algebraMap L SeedField)) ^ Lpole) : RawSource2) ∣
      forward2Gen (D.block i) (singleLift i Crt) (sourceHasse2 i r P)}
  zero_mem' := fun r _ => by simp
  add_mem' := fun {P Q} hP hQ r hr => by
    rw [map_add, map_add]; exact dvd_add (hP r hr) (hQ r hr)
  smul_mem' := fun c {P} hP r hr => by
    rw [map_smul, map_smul, Algebra.smul_def]; exact dvd_mul_of_dvd_right (hP r hr) _

lemma sourceHasse2_eq_gen (i : Fin 2) (r : ℕ) (P : Source2) :
    sourceHasse2 i r P = sourceHasse2Gen i r P := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  rw [coeff_sourceHasse2Gen]
  apply MvPolynomial.ext; intro u
  exact coeffAt2_sourceHasse2 i r P e a u

lemma sourceHasse2_comm (i j : Fin 2) (r1 r2 : ℕ) (P : Source2) :
    sourceHasse2 i r1 (sourceHasse2 j r2 P) = sourceHasse2 j r2 (sourceHasse2 i r1 P) := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  apply MvPolynomial.ext; intro u
  change coeffAt2 (sourceHasse2 i r1 (sourceHasse2 j r2 P)) e a u =
    coeffAt2 (sourceHasse2 j r2 (sourceHasse2 i r1 P)) e a u
  rw [coeffAt2_sourceHasse2, coeffAt2_sourceHasse2, seedCoeff_coeff_eq, seedCoeff_coeff_eq]
  change ((u i + r1).choose r1 : L) *
      coeffAt2 (sourceHasse2 j r2 P) e a (u + Finsupp.single i r1) =
    ((u j + r2).choose r2 : L) *
      coeffAt2 (sourceHasse2 i r1 P) e a (u + Finsupp.single j r2)
  rw [coeffAt2_sourceHasse2, coeffAt2_sourceHasse2, seedCoeff_coeff_eq, seedCoeff_coeff_eq]
  have hadd : u + Finsupp.single i r1 + Finsupp.single j r2 =
      u + Finsupp.single j r2 + Finsupp.single i r1 := by abel
  rw [hadd]
  by_cases hij : i = j
  · subst hij
    have h1 : (u + Finsupp.single i r1) i = u i + r1 := by simp
    have h2 : (u + Finsupp.single i r2) i = u i + r2 := by simp
    rw [h1, h2]
    have hbin : (u i + r1).choose r1 * (u i + r1 + r2).choose r2 =
        (u i + r2).choose r2 * (u i + r2 + r1).choose r1 := by
      have ha := Nat.choose_mul (n := u i + r1 + r2) (k := r1 + r2) (s := r1) (by omega)
      have hb := Nat.choose_mul (n := u i + r1 + r2) (k := r1 + r2) (s := r2) (by omega)
      have hc : (r1 + r2).choose r1 = (r1 + r2).choose r2 := by
        rw [Nat.choose_symm_add]
      have h1' : u i + r1 + r2 - r1 = u i + r2 := by omega
      have h2' : u i + r1 + r2 - r2 = u i + r1 := by omega
      have h3' : r1 + r2 - r1 = r2 := by omega
      have h4' : r1 + r2 - r2 = r1 := by omega
      rw [h1', h3'] at ha
      rw [h2', h4', ← hc] at hb
      have hsame : (u i + r1 + r2).choose r1 * (u i + r2).choose r2 =
          (u i + r1 + r2).choose r2 * (u i + r1).choose r1 := ha.symm.trans hb
      have heq : u i + r2 + r1 = u i + r1 + r2 := by omega
      rw [heq]; linarith
    have hcast : (((u i + r1).choose r1 * (u i + r1 + r2).choose r2 : ℕ) : L) =
        (((u i + r2).choose r2 * (u i + r2 + r1).choose r1 : ℕ) : L) := congrArg Nat.cast hbin
    push_cast at hcast
    set cval : L := ((P.coeff e).coeff a).coeff (u + Finsupp.single i r2 + Finsupp.single i r1)
    calc ((u i + r1).choose r1 : L) * (((u i + r1 + r2).choose r2 : L) * cval)
        = (((u i + r1).choose r1 : L) * ((u i + r1 + r2).choose r2 : L)) * cval := by ring
      _ = (((u i + r2).choose r2 : L) * ((u i + r2 + r1).choose r1 : L)) * cval := by rw [hcast]
      _ = ((u i + r2).choose r2 : L) * (((u i + r2 + r1).choose r1 : L) * cval) := by ring
  · have h1 : (u + Finsupp.single i r1) j = u j := by
      simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
    have h2 : (u + Finsupp.single j r2) i = u i := by
      simp [Finsupp.single_eq_of_ne hij]
    rw [h1, h2]; ring

lemma mem_physical2_sourceHasse2 (word : I → L) (S : ℕ) (i : Fin 2) (r : ℕ)
    {P : Source2} (hP : P ∈ physical2 word S) :
    sourceHasse2 i r P ∈ physical2 word S := by
  intro k e a u hlt
  rw [atPhysical2_sourceHasse2, coeffAt2_sourceHasse2, seedCoeff_coeff_eq]
  have h0 : coeffAt2 (atPhysical2 (nodeL k) (word k) P) e a (u + Finsupp.single i r) = 0 :=
    hP k e a (u + Finsupp.single i r) hlt
  change ((u i + r).choose r : L) * coeffAt2 (atPhysical2 (nodeL k) (word k) P) e a (u + Finsupp.single i r) = 0
  rw [h0, mul_zero]

/-- Extract the coefficient of `(X (otherBlock i))^m` in `SeedPoly`, leaving a univariate polynomial
in `X i`. -/
def seedOtherSlice (i : Fin 2) (m : ℕ) : SeedPoly →ₗ[L] SeedPoly where
  toFun q := ∑ u ∈ q.support.filter (fun u => u (otherBlock i) = m),
    MvPolynomial.monomial (u - Finsupp.single (otherBlock i) m) (q.coeff u)
  map_add' q1 q2 := by
    classical
    apply MvPolynomial.ext; intro s
    have hraw (q : SeedPoly) :
        (∑ u ∈ q.support.filter (fun u => u (otherBlock i) = m),
          MvPolynomial.monomial (u - Finsupp.single (otherBlock i) m) (q.coeff u)).coeff s =
        if s (otherBlock i) = 0 then q.coeff (s + Finsupp.single (otherBlock i) m) else 0 := by
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      split_ifs with hs0
      · set u0 := s + Finsupp.single (otherBlock i) m
        have hu0_sub : u0 - Finsupp.single (otherBlock i) m = s := by
          ext j; simp only [u0, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega
        have hu0_oth : u0 (otherBlock i) = m := by simp [u0, hs0]
        by_cases hmem : u0 ∈ q.support
        · rw [Finset.sum_eq_single u0]
          · rw [if_pos hu0_sub]
          · intro u hu hne
            have hu_oth := (Finset.mem_filter.mp hu).2
            rw [if_neg]; intro heq; apply hne
            ext j; have hj := congrArg (fun f : Fin 2 →₀ ℕ => f j) heq
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
            simp only [u0, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs at hj ⊢ with hji
            · subst hji; omega
            · omega
          · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hmem, hu0_oth⟩)).elim
        · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hmem]
          intro u hu
          have hu_oth := (Finset.mem_filter.mp hu).2
          rw [if_neg]; intro heq
          apply hmem
          have hueq : u = u0 := by
            ext j; have hj := congrArg (fun f : Fin 2 →₀ ℕ => f j) heq
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
            simp only [u0, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs at hj ⊢ with hji
            · subst hji; omega
            · omega
          rw [← hueq]; exact (Finset.mem_filter.mp hu).1
      · apply Finset.sum_eq_zero; intro u hu
        have hu_oth := (Finset.mem_filter.mp hu).2
        rw [if_neg]; intro heq
        have hj := congrArg (fun f : Fin 2 →₀ ℕ => f (otherBlock i)) heq
        simp [hu_oth] at hj; exact hs0 hj.symm
    rw [MvPolynomial.coeff_add, hraw, hraw, hraw, MvPolynomial.coeff_add]
    split_ifs <;> simp
  map_smul' c q := by
    classical
    apply MvPolynomial.ext; intro s
    have hraw (q0 : SeedPoly) :
        (∑ u ∈ q0.support.filter (fun u => u (otherBlock i) = m),
          MvPolynomial.monomial (u - Finsupp.single (otherBlock i) m) (q0.coeff u)).coeff s =
        if s (otherBlock i) = 0 then q0.coeff (s + Finsupp.single (otherBlock i) m) else 0 := by
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      split_ifs with hs0
      · set u0 := s + Finsupp.single (otherBlock i) m
        have hu0_sub : u0 - Finsupp.single (otherBlock i) m = s := by
          ext j; simp only [u0, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega
        have hu0_oth : u0 (otherBlock i) = m := by simp [u0, hs0]
        by_cases hmem : u0 ∈ q0.support
        · rw [Finset.sum_eq_single u0]
          · rw [if_pos hu0_sub]
          · intro u hu hne
            have hu_oth := (Finset.mem_filter.mp hu).2
            rw [if_neg]; intro heq; apply hne
            ext j; have hj := congrArg (fun f : Fin 2 →₀ ℕ => f j) heq
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
            simp only [u0, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs at hj ⊢ with hji
            · subst hji; omega
            · omega
          · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hmem, hu0_oth⟩)).elim
        · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hmem]
          intro u hu
          have hu_oth := (Finset.mem_filter.mp hu).2
          rw [if_neg]; intro heq
          apply hmem
          have hueq : u = u0 := by
            ext j; have hj := congrArg (fun f : Fin 2 →₀ ℕ => f j) heq
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
            simp only [u0, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs at hj ⊢ with hji
            · subst hji; omega
            · omega
          rw [← hueq]; exact (Finset.mem_filter.mp hu).1
      · apply Finset.sum_eq_zero; intro u hu
        have hu_oth := (Finset.mem_filter.mp hu).2
        rw [if_neg]; intro heq
        have hj := congrArg (fun f : Fin 2 →₀ ℕ => f (otherBlock i)) heq
        simp [hu_oth] at hj; exact hs0 hj.symm
    change (∑ u ∈ (c • q).support.filter (fun u => u (otherBlock i) = m),
        MvPolynomial.monomial (u - Finsupp.single (otherBlock i) m) ((c • q).coeff u)).coeff s =
      (c • ∑ u ∈ q.support.filter (fun u => u (otherBlock i) = m),
        MvPolynomial.monomial (u - Finsupp.single (otherBlock i) m) (q.coeff u)).coeff s
    rw [MvPolynomial.coeff_smul, hraw, hraw, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul]
    split_ifs <;> ring

lemma coeff_seedOtherSlice (i : Fin 2) (m : ℕ) (q : SeedPoly) (s : Exponent) :
    (seedOtherSlice i m q).coeff s =
      if s (otherBlock i) = 0 then q.coeff (s + Finsupp.single (otherBlock i) m) else 0 := by
  classical
  change (∑ u ∈ q.support.filter (fun u => u (otherBlock i) = m),
    MvPolynomial.monomial (u - Finsupp.single (otherBlock i) m) (q.coeff u)).coeff s = _
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  split_ifs with hs0
  · set u0 := s + Finsupp.single (otherBlock i) m
    have hu0_sub : u0 - Finsupp.single (otherBlock i) m = s := by
      ext j; simp only [u0, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hu0_oth : u0 (otherBlock i) = m := by simp [u0, hs0]
    by_cases hmem : u0 ∈ q.support
    · rw [Finset.sum_eq_single u0]
      · rw [if_pos hu0_sub]
      · intro u hu hne
        have hu_oth := (Finset.mem_filter.mp hu).2
        rw [if_neg]; intro heq; apply hne
        ext j; have hj := congrArg (fun f : Fin 2 →₀ ℕ => f j) heq
        simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
        simp only [u0, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs at hj ⊢ with hji
        · subst hji; omega
        · omega
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hmem, hu0_oth⟩)).elim
    · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hmem]
      intro u hu
      have hu_oth := (Finset.mem_filter.mp hu).2
      rw [if_neg]; intro heq
      apply hmem
      have hueq : u = u0 := by
        ext j; have hj := congrArg (fun f : Fin 2 →₀ ℕ => f j) heq
        simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
        simp only [u0, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs at hj ⊢ with hji
        · subst hji; omega
        · omega
      rw [← hueq]; exact (Finset.mem_filter.mp hu).1
  · apply Finset.sum_eq_zero; intro u hu
    have hu_oth := (Finset.mem_filter.mp hu).2
    rw [if_neg]; intro heq
    have hj := congrArg (fun f : Fin 2 →₀ ℕ => f (otherBlock i)) heq
    simp [hu_oth] at hj; exact hs0 hj.symm

/-- Extract the coefficient of `(X (otherBlock i))^m` across all `(e, a)` of `P : Source2`. -/
def otherSlice (i : Fin 2) (m : ℕ) : Source2 →ₗ[L] Source2 :=
  Koala6971.Order2.mapSource2Coeff (Koala6971.Order2.mapPolyCoeff (seedOtherSlice i m))

lemma coeffAt2_otherSlice (i : Fin 2) (m : ℕ) (P : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) :
    coeffAt2 (otherSlice i m P) e a s =
      if s (otherBlock i) = 0 then coeffAt2 P e a (s + Finsupp.single (otherBlock i) m) else 0 := by
  simp only [coeffAt2, otherSlice, Koala6971.Order2.coeff_mapSource2Coeff,
    Koala6971.Order2.coeff_mapPolyCoeff, coeff_seedOtherSlice]

lemma otherSlice_sourceHasse2_other (i : Fin 2) (r m : ℕ) (P : Source2) :
    otherSlice i m (sourceHasse2 (otherBlock i) r P) =
      ((m + r).choose r : L) • otherSlice i (m + r) P := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  apply MvPolynomial.ext; intro s
  change coeffAt2 (otherSlice i m (sourceHasse2 (otherBlock i) r P)) e a s =
    coeffAt2 (((m + r).choose r : L) • otherSlice i (m + r) P) e a s
  rw [Koala6971.Order2.coeffAt2_smul, coeffAt2_otherSlice, coeffAt2_otherSlice]
  split_ifs with hs0
  · rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq]
    have h1 : (s + Finsupp.single (otherBlock i) m) (otherBlock i) = m := by simp [hs0]
    have h2 : s + Finsupp.single (otherBlock i) m + Finsupp.single (otherBlock i) r =
        s + Finsupp.single (otherBlock i) (m + r) := by
      rw [add_assoc, ← Finsupp.single_add]
    rw [h1, h2]; rfl
  · rw [mul_zero]

lemma source_eq_sum_otherSlice (i : Fin 2) (N : ℕ) (P : Source2)
    (hN : ∀ e a s, coeffAt2 P e a s ≠ 0 → s (otherBlock i) ≤ N) :
    P = ∑ m ∈ Finset.range (N + 1),
      otherSlice i m P * MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i) ^ m)) := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  apply MvPolynomial.ext; intro s
  change coeffAt2 P e a s =
    (((∑ m ∈ Finset.range (N + 1),
      otherSlice i m P * MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i) ^ m))).coeff e).coeff a).coeff s
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  have hterm (m : ℕ) :
      (((otherSlice i m P * MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i) ^ m))).coeff e).coeff a).coeff s =
      if s (otherBlock i) = m then coeffAt2 P e a s else 0 := by
    rw [mul_comm, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial_mul']
    by_cases hle : Finsupp.single (otherBlock i) m ≤ s
    · rw [if_pos hle, show (((otherSlice i m P).coeff e).coeff a).coeff (s - Finsupp.single (otherBlock i) m) =
          coeffAt2 (otherSlice i m P) e a (s - Finsupp.single (otherBlock i) m) from rfl,
        coeffAt2_otherSlice, one_mul]
      have hsub_oth : (s - Finsupp.single (otherBlock i) m) (otherBlock i) = s (otherBlock i) - m := by simp
      have hge : m ≤ s (otherBlock i) := by simpa using hle (otherBlock i)
      by_cases heq : s (otherBlock i) = m
      · rw [if_pos (by omega), if_pos heq]
        congr 1; ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hji
        · subst hji; omega
        · omega
      · rw [if_neg (by omega), if_neg heq]
    · rw [if_neg hle]
      have hnot : s (otherBlock i) ≠ m := by
        intro heq; apply hle; rw [Finsupp.le_def]; intro j
        simp only [Finsupp.single_apply]
        split_ifs with hji
        · subst hji; omega
        · exact Nat.zero_le _
      rw [if_neg hnot]
  rw [Finset.sum_congr rfl (fun m _ => hterm m)]
  by_cases hleN : s (otherBlock i) ≤ N
  · rw [Finset.sum_eq_single (s (otherBlock i))]
    · simp
    · intro m _ hm; rw [if_neg hm.symm]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [Finset.sum_eq_zero]
    · by_contra hnz; exact hleN (hN e a s hnz)
    · intro m hm; rw [Finset.mem_range] at hm; rw [if_neg (by omega)]

/-- Slice-by-slice single-block pole vanishing subspace. Invariant under `sourceHasse2 (otherBlock i) r'`
for ALL `r' : ℕ`, and contained in `singleBlockPoleSpace Crt i Lpole g`. -/
def singleBlockPoleSliceSpace {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) (Lpole g : ℕ) : Submodule L Source2 where
  carrier := {P | ∀ m : ℕ, otherSlice i m P ∈ singleBlockPoleSpace Crt i Lpole g}
  zero_mem' := fun m => by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' := fun {P Q} hP hQ m => by rw [map_add]; exact Submodule.add_mem _ (hP m) (hQ m)
  smul_mem' := fun c {P} hP m => by rw [map_smul]; exact Submodule.smul_mem _ c (hP m)

lemma sourceHasse2_other_mem_singleBlockPoleSliceSpace {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) (Lpole g r : ℕ) {P : Source2}
    (hP : P ∈ singleBlockPoleSliceSpace Crt i Lpole g) :
    sourceHasse2 (otherBlock i) r P ∈ singleBlockPoleSliceSpace Crt i Lpole g := by
  intro m
  rw [otherSlice_sourceHasse2_other]
  exact Submodule.smul_mem _ _ (hP (m + r))

lemma mem_singleBlockPoleSpace_of_sliceSpace {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) (Lpole g : ℕ) {P : Source2}
    (hP : P ∈ singleBlockPoleSliceSpace Crt i Lpole g) :
    P ∈ singleBlockPoleSpace Crt i Lpole g := by
  classical
  -- Choose `N` bounding `s (otherBlock i)` across the finite support of `P`.
  let N : ℕ := P.support.sup fun e => (P.coeff e).support.sup fun a =>
    ((P.coeff e).coeff a).support.sup fun s => s (otherBlock i)
  have hN : ∀ e a s, coeffAt2 P e a s ≠ 0 → s (otherBlock i) ≤ N := by
    intro e a s hnz
    have hs : s ∈ ((P.coeff e).coeff a).support := MvPolynomial.mem_support_iff.mpr hnz
    have ha : a ∈ (P.coeff e).support :=
      Polynomial.mem_support_iff.mpr (fun h => hnz (by simp [coeffAt2, h]))
    have he : e ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr (fun h => hnz (by simp [coeffAt2, h]))
    exact (Finset.le_sup (f := fun s : Exponent => s (otherBlock i)) hs).trans
      ((Finset.le_sup (f := fun a => ((P.coeff e).coeff a).support.sup fun s => s (otherBlock i)) ha).trans
        (Finset.le_sup (f := fun e => (P.coeff e).support.sup fun a =>
          ((P.coeff e).coeff a).support.sup fun s => s (otherBlock i)) he))
  have hsum := source_eq_sum_otherSlice i N P hN
  intro r hr
  rw [hsum, map_sum, map_sum]
  refine Finset.dvd_sum fun m _ => ?_
  have hcomm : sourceHasse2 i r
      (otherSlice i m P * MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i) ^ m))) =
      sourceHasse2 i r (otherSlice i m P) *
        MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i) ^ m)) := by
    have hoth_ne : otherBlock i ≠ i := by fin_cases i <;> decide
    apply MvPolynomial.ext; intro e
    apply Polynomial.ext; intro a
    apply MvPolynomial.ext; intro s
    change coeffAt2 (sourceHasse2 i r _) e a s =
      (((sourceHasse2 i r (otherSlice i m P) *
        MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i) ^ m))).coeff e).coeff a).coeff s
    rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq, mul_comm (otherSlice i m P),
      MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial_mul', mul_comm (sourceHasse2 i r (otherSlice i m P)),
      MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_monomial_mul']
    have hiff : Finsupp.single (otherBlock i) m ≤ s + Finsupp.single i r ↔
        Finsupp.single (otherBlock i) m ≤ s := by
      constructor <;> intro h j
      · have hj := h j
        by_cases hji : j = otherBlock i
        · subst hji; simpa [Finsupp.single_eq_of_ne hoth_ne] using hj
        · simp [Finsupp.single_eq_of_ne hji]
      · exact (h j).trans (by simp)
    by_cases hle : Finsupp.single (otherBlock i) m ≤ s
    · rw [if_pos (hiff.mpr hle), if_pos hle, one_mul, one_mul]
      change ((s i + r).choose r : L) * _ = coeffAt2 (sourceHasse2 i r (otherSlice i m P)) e a
        (s - Finsupp.single (otherBlock i) m)
      rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq]
      have hsi : (s - Finsupp.single (otherBlock i) m) i = s i := by
        simp [Finsupp.single_eq_of_ne hoth_ne.symm]
      have hsub : s + Finsupp.single i r - Finsupp.single (otherBlock i) m =
          s - Finsupp.single (otherBlock i) m + Finsupp.single i r := by
        ext j
        have hjm := hle j
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hjm ⊢
        split_ifs <;> omega
      rw [hsi, hsub]
    · rw [if_neg (fun h => hle (hiff.mp h)), if_neg hle, mul_zero]
  rw [hcomm, map_mul]
  exact dvd_mul_of_dvd_left (hP m r hr) _

/-! ### 2. Coalescing Single-Block Deformation Over `Parameter` (`singleSlice_pole_codim_le`) -/

/-- Monic polynomial reduction coefficientwise on `TrueSource2 R`. -/
def modPolySource {R : Type} [CommRing R] (M : Polynomial (Seed R)) (Q : TrueSource2 R) :
    TrueSource2 R :=
  ∑ e ∈ Q.support, MvPolynomial.monomial e (Q.coeff e %ₘ M)

lemma coeff_modPolySource {R : Type} [CommRing R] (M : Polynomial (Seed R)) (hM : M.Monic)
    (Q : TrueSource2 R) (e : Fin 3 →₀ ℕ) :
    (modPolySource M Q).coeff e = Q.coeff e %ₘ M := by
  classical
  unfold modPolySource
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases he : e ∈ Q.support
  · rw [Finset.sum_eq_single e]
    · rw [if_pos rfl]
    · intro d _ hde; rw [if_neg hde]
    · intro h'; exact (h' he).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, Polynomial.zero_modByMonic]
    intro d hd; have hde : d ≠ e := fun h => he (h ▸ hd); rw [if_neg hde]

lemma modPolySource_add {R : Type} [CommRing R] (M : Polynomial (Seed R)) (hM : M.Monic)
    (P Q : TrueSource2 R) :
    modPolySource M (P + Q) = modPolySource M P + modPolySource M Q := by
  apply MvPolynomial.ext; intro e
  rw [MvPolynomial.coeff_add, coeff_modPolySource M hM, coeff_modPolySource M hM,
    coeff_modPolySource M hM, MvPolynomial.coeff_add, Polynomial.add_modByMonic]

lemma modPolySource_smul {R : Type} [CommRing R] (M : Polynomial (Seed R)) (hM : M.Monic)
    (c : R) (P : TrueSource2 R) :
    modPolySource M (c • P) = c • modPolySource M P := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · haveI : Subsingleton (TrueSource2 R) := inferInstance
    exact Subsingleton.elim _ _
  · haveI : Nontrivial (Seed R) := inferInstance
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_smul, coeff_modPolySource M hM, coeff_modPolySource M hM,
      MvPolynomial.coeff_smul]
    have hsmul (f : Polynomial (Seed R)) : c • f = Polynomial.C (MvPolynomial.C c) * f := by
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
    rw [hsmul, hsmul]
    have hC : (Polynomial.C (MvPolynomial.C c) : Polynomial (Seed R)) * (P.coeff e %ₘ M) +
        M * (Polynomial.C (MvPolynomial.C c) * (P.coeff e /ₘ M)) =
        Polynomial.C (MvPolynomial.C c) * P.coeff e := by
      have hdiv := Polynomial.modByMonic_add_div (P.coeff e) M
      calc _ = Polynomial.C (MvPolynomial.C c) * (P.coeff e %ₘ M + M * (P.coeff e /ₘ M)) := by ring
        _ = Polynomial.C (MvPolynomial.C c) * P.coeff e := by rw [hdiv]
    have hdeg : (Polynomial.C (MvPolynomial.C c) * (P.coeff e %ₘ M)).degree < M.degree := by
      calc (Polynomial.C (MvPolynomial.C c) * (P.coeff e %ₘ M)).degree
          ≤ (Polynomial.C (MvPolynomial.C c)).degree + (P.coeff e %ₘ M).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + (P.coeff e %ₘ M).degree :=
            add_le_add_left Polynomial.degree_C_le _
        _ = (P.coeff e %ₘ M).degree := zero_add _
        _ < M.degree := Polynomial.degree_modByMonic_lt _ hM
    rw [← hC, Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right M _), add_zero,
      (Polynomial.modByMonic_eq_self_iff hM).mpr hdeg]

/-- Ring map `TrueSource2 R →+* TrueSource2 S` induced by `φ : R →+* S`. -/
def mapSourceRing {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    TrueSource2 R →+* TrueSource2 S :=
  MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.map φ))

lemma coeff_mapSourceRing {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : TrueSource2 R) (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) :
    sourceCoeff2 (mapSourceRing φ P) e a s = φ (sourceCoeff2 P e a s) := by
  simp [sourceCoeff2, mapSourceRing, MvPolynomial.coeff_map, Polynomial.coeff_map]

lemma map_modPolySource {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Polynomial (Seed R)) (hM : M.Monic) (P : TrueSource2 R) :
    mapSourceRing φ (modPolySource M P) =
      modPolySource (M.map (MvPolynomial.map φ)) (mapSourceRing φ P) := by
  apply MvPolynomial.ext; intro e
  have hM' : (M.map (MvPolynomial.map φ)).Monic := hM.map _
  rw [mapSourceRing, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, coeff_modPolySource M hM,
    coeff_modPolySource _ hM', MvPolynomial.coeff_map, Polynomial.coe_mapRingHom,
    Polynomial.map_modByMonic _ hM]

/-- Active-parameter Hasse shift on `TrueSource2 R` for any commutative ring `R`. -/
def sourceHasse2Ring {R : Type} [CommRing R] (i : Fin 2) (r : ℕ) (P : TrueSource2 R) :
    TrueSource2 R :=
  ∑ e ∈ P.support, MvPolynomial.monomial e
    (∑ a ∈ (P.coeff e).support, Polynomial.monomial a
      (K1_14_1_3.seedCoeff (R := R) i r ((P.coeff e).coeff a)))

lemma coeff_sourceHasse2Ring {R : Type} [CommRing R] (i : Fin 2) (r : ℕ) (P : TrueSource2 R)
    (e : Fin 3 →₀ ℕ) (a : ℕ) :
    ((sourceHasse2Ring i r P).coeff e).coeff a =
      K1_14_1_3.seedCoeff (R := R) i r ((P.coeff e).coeff a) := by
  classical
  unfold sourceHasse2Ring
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
      by_cases ha : a ∈ (P.coeff e).support
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Polynomial.coeff_monomial, hba]
        · intro h'; exact (h' ha).elim
      · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp ha, map_zero]
        intro b hb; simp [Polynomial.coeff_monomial, show b ≠ a from fun h => ha (h ▸ hb)]
    · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
    · intro h'; exact (h' he).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero, map_zero]
    intro d hd; simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)]

lemma map_seedCoeff {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2) (r : ℕ)
    (p : Seed R) :
    MvPolynomial.map φ (K1_14_1_3.seedCoeff (R := R) i r p) =
      K1_14_1_3.seedCoeff (R := S) i r (MvPolynomial.map φ p) := by
  change MvPolynomial.map φ ((K1_14_1_3.translation i p).coeff r) =
    (K1_14_1_3.translation i (MvPolynomial.map φ p)).coeff r
  rw [← Polynomial.coeff_map]
  have h1 : (K1_14_1_3.translation (R := R) i p).map (MvPolynomial.map φ) =
      K1_14_1_3.translation (R := S) i (MvPolynomial.map φ p) := by
    have hhom : (Polynomial.mapRingHom (MvPolynomial.map φ)).comp
          (K1_14_1_3.translation (R := R) i).toRingHom =
        (K1_14_1_3.translation (R := S) i).toRingHom.comp (MvPolynomial.map φ) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [K1_14_1_3.translation]
      · intro j; by_cases h : j = i <;> simp [K1_14_1_3.translation, h]
    exact RingHom.congr_fun hhom p
  exact congrArg (fun f : Polynomial (Seed S) => f.coeff r) h1

lemma map_sourceHasse2Ring {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (i : Fin 2) (r : ℕ) (P : TrueSource2 R) :
    mapSourceRing φ (sourceHasse2Ring i r P) = sourceHasse2Ring i r (mapSourceRing φ P) := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  rw [mapSourceRing, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    coeff_sourceHasse2Ring, coeff_sourceHasse2Ring, map_seedCoeff, MvPolynomial.coeff_map,
    Polynomial.coe_mapRingHom, Polynomial.coeff_map]

lemma sourceHasse2Ring_eq_gen {F : Type} [Field F] (i : Fin 2) (r : ℕ) (P : TrueSource2 F) :
    sourceHasse2Ring i r P = sourceHasse2Gen i r P := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  rw [coeff_sourceHasse2Ring, coeff_sourceHasse2Gen]

/-- Cleared order-2 forward map on polynomials of total jet degree `≤ Dcap` over any ring `R`:
multiplies every monomial of jet degree `q ≤ Dcap` by `den^(Dcap - q)` and substitutes
cleared jets `(H * den * Y + num, ...)`. -/
def clearedFwd2 {R : Type} [CommRing R] (Dcap : ℕ)
    (H_seed num : Polynomial (Seed R)) (den : Seed R) (Q : TrueSource2 R) : TrueSource2 R :=
  let dC : TrueSource2 R := MvPolynomial.C (Polynomial.C den)
  let y0 : TrueSource2 R := dC * (MvPolynomial.C H_seed * MvPolynomial.X 0) + MvPolynomial.C num
  let y1 : TrueSource2 R := dC * (MvPolynomial.C H_seed * MvPolynomial.X 1 +
      MvPolynomial.C H_seed.derivative * MvPolynomial.X 0) + MvPolynomial.C num.derivative
  let y2 : TrueSource2 R := dC * (MvPolynomial.C H_seed * MvPolynomial.X 2 +
      MvPolynomial.C H_seed.derivative * MvPolynomial.X 1 +
      MvPolynomial.C (hasse2 H_seed) * MvPolynomial.X 0) + MvPolynomial.C (hasse2 num)
  ∑ e ∈ Q.support,
    MvPolynomial.C (Polynomial.C (den ^ (Dcap - (e 0 + e 1 + e 2)))) *
      MvPolynomial.C (Q.coeff e) * y0 ^ (e 0) * y1 ^ (e 1) * y2 ^ (e 2)

lemma clearedFwd2_linear {R : Type} [CommRing R] (Dcap : ℕ)
    (H_seed num : Polynomial (Seed R)) (den : Seed R) (Q : TrueSource2 R)
    (S : Finset (Fin 3 →₀ ℕ)) (hS : Q.support ⊆ S) :
    clearedFwd2 Dcap H_seed num den Q =
      let dC : TrueSource2 R := MvPolynomial.C (Polynomial.C den)
      let y0 : TrueSource2 R := dC * (MvPolynomial.C H_seed * MvPolynomial.X 0) + MvPolynomial.C num
      let y1 : TrueSource2 R := dC * (MvPolynomial.C H_seed * MvPolynomial.X 1 +
          MvPolynomial.C H_seed.derivative * MvPolynomial.X 0) + MvPolynomial.C num.derivative
      let y2 : TrueSource2 R := dC * (MvPolynomial.C H_seed * MvPolynomial.X 2 +
          MvPolynomial.C H_seed.derivative * MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 H_seed) * MvPolynomial.X 0) + MvPolynomial.C (hasse2 num)
      ∑ e ∈ S,
        MvPolynomial.C (Polynomial.C (den ^ (Dcap - (e 0 + e 1 + e 2)))) *
          MvPolynomial.C (Q.coeff e) * y0 ^ (e 0) * y1 ^ (e 1) * y2 ^ (e 2) := by
  unfold clearedFwd2
  exact Finset.sum_subset hS fun e _ hnot => by
    have h0 : Q.coeff e = 0 := MvPolynomial.notMem_support_iff.mp hnot
    simp [h0]

lemma clearedFwd2_add {R : Type} [CommRing R] (Dcap : ℕ)
    (H_seed num : Polynomial (Seed R)) (den : Seed R) (P Q : TrueSource2 R) :
    clearedFwd2 Dcap H_seed num den (P + Q) =
      clearedFwd2 Dcap H_seed num den P + clearedFwd2 Dcap H_seed num den Q := by
  classical
  let S := P.support ∪ Q.support
  rw [clearedFwd2_linear Dcap H_seed num den (P + Q) S MvPolynomial.support_add,
    clearedFwd2_linear Dcap H_seed num den P S Finset.subset_union_left,
    clearedFwd2_linear Dcap H_seed num den Q S Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  rw [MvPolynomial.coeff_add, map_add]; ring

lemma clearedFwd2_smul {R : Type} [CommRing R] (Dcap : ℕ)
    (H_seed num : Polynomial (Seed R)) (den : Seed R) (c : R) (P : TrueSource2 R) :
    clearedFwd2 Dcap H_seed num den (c • P) =
      c • clearedFwd2 Dcap H_seed num den P := by
  classical
  have hsmul (X0 : TrueSource2 R) : c • X0 = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) * X0 := by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  have hsmulP (f : Polynomial (Seed R)) : c • f = Polynomial.C (MvPolynomial.C c) * f := by
    apply Polynomial.ext; intro a; rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [clearedFwd2_linear Dcap H_seed num den (c • P) P.support MvPolynomial.support_smul,
    clearedFwd2, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [MvPolynomial.coeff_smul, hsmulP, hsmul, map_mul]; ring

lemma map_clearedFwd2_eq {F : Type} [Field F] (φ : Parameter →+* F)
    (Dcap : ℕ) (H_param : Polynomial Parameter)
    (num : Polynomial (Seed Parameter)) (den : Seed Parameter)
    (hden : MvPolynomial.map φ den ≠ 0)
    (Q : TrueSource2 Parameter) (hQ : ∀ e ∈ Q.support, e 0 + e 1 + e 2 ≤ Dcap) :
    MvPolynomial.map (Polynomial.mapRingHom (seedEmbed φ))
        (clearedFwd2 Dcap (H_param.map MvPolynomial.C) num den Q) =
      MvPolynomial.C (Polynomial.C (seedEmbed φ den ^ Dcap)) *
        forward2Gen (H_param.map φ) (liftAt φ num den) (mapSourceRing φ Q) := by
  set dF : SeedFrac F := seedEmbed φ den
  have hdF_ne : dF ≠ 0 := seedEmbed_ne_zero φ hden
  set H_F : Polynomial (SeedFrac F) := (H_param.map φ).map (algebraMap F (SeedFrac F))
  have hH_map : (H_param.map MvPolynomial.C).map (seedEmbed φ) = H_F := by
    dsimp only [H_F]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1; apply RingHom.ext; intro x
    simp only [RingHom.comp_apply, seedEmbed, MvPolynomial.map_C]
    rw [IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
  have hnum_map : num.map (seedEmbed φ) = Polynomial.C dF * liftAt φ num den := by
    rw [liftAt, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
    change num.map (seedEmbed φ) = Polynomial.C (dF * dF⁻¹) * num.map (seedEmbed φ)
    rw [mul_inv_cancel₀ hdF_ne, map_one, one_mul]
  have hnum_deriv : num.derivative.map (seedEmbed φ) =
      Polynomial.C dF * (liftAt φ num den).derivative := by
    rw [← Polynomial.derivative_map, hnum_map, Polynomial.derivative_C_mul]
  have hnum_hasse2 : (hasse2 num).map (seedEmbed φ) =
      Polynomial.C dF * hasse2 (liftAt φ num den) := by
    rw [← hasse2_map, hnum_map, hasse2_mul, hasse2_C, Polynomial.derivative_C,
      zero_mul, zero_mul, add_zero, add_zero]
  set f0 : JetPolys2 (SeedFrac F) :=
    MvPolynomial.C H_F * MvPolynomial.X 0 + MvPolynomial.C (liftAt φ num den)
  set f1 : JetPolys2 (SeedFrac F) :=
    MvPolynomial.C H_F * MvPolynomial.X 1 + MvPolynomial.C H_F.derivative * MvPolynomial.X 0 +
      MvPolynomial.C (liftAt φ num den).derivative
  set f2 : JetPolys2 (SeedFrac F) :=
    MvPolynomial.C H_F * MvPolynomial.X 2 + MvPolynomial.C H_F.derivative * MvPolynomial.X 1 +
      MvPolynomial.C (hasse2 H_F) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 (liftAt φ num den))
  -- Expand RHS via `Q.as_sum`
  have hmap_as_sum : mapSourceRing φ Q =
      ∑ e ∈ Q.support, MvPolynomial.monomial e ((Q.coeff e).map (MvPolynomial.map φ)) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro e _
    simp [mapSourceRing]
  rw [hmap_as_sum, map_sum, Finset.mul_sum]
  unfold clearedFwd2
  rw [map_sum]
  apply Finset.sum_congr rfl; intro e he
  have hq : e 0 + e 1 + e 2 ≤ Dcap := hQ e he
  have hy0 : MvPolynomial.map (Polynomial.mapRingHom (seedEmbed φ))
      (MvPolynomial.C (Polynomial.C den) * (MvPolynomial.C (H_param.map MvPolynomial.C) * MvPolynomial.X 0) +
        MvPolynomial.C num) = MvPolynomial.C (Polynomial.C dF) * f0 := by
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
      Polynomial.map_C, hH_map, hnum_map, f0, dF]
    ring
  have hy1 : MvPolynomial.map (Polynomial.mapRingHom (seedEmbed φ))
      (MvPolynomial.C (Polynomial.C den) * (MvPolynomial.C (H_param.map MvPolynomial.C) * MvPolynomial.X 1 +
        MvPolynomial.C (H_param.map MvPolynomial.C).derivative * MvPolynomial.X 0) +
        MvPolynomial.C num.derivative) = MvPolynomial.C (Polynomial.C dF) * f1 := by
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
      Polynomial.map_C, ← Polynomial.derivative_map, hH_map, hnum_deriv, f1, dF]
    ring
  have hy2 : MvPolynomial.map (Polynomial.mapRingHom (seedEmbed φ))
      (MvPolynomial.C (Polynomial.C den) * (MvPolynomial.C (H_param.map MvPolynomial.C) * MvPolynomial.X 2 +
        MvPolynomial.C (H_param.map MvPolynomial.C).derivative * MvPolynomial.X 1 +
        MvPolynomial.C (hasse2 (H_param.map MvPolynomial.C)) * MvPolynomial.X 0) +
        MvPolynomial.C (hasse2 num)) = MvPolynomial.C (Polynomial.C dF) * f2 := by
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
      Polynomial.map_C, ← Polynomial.derivative_map, ← hasse2_map, hH_map, hnum_hasse2, f2, dF]
    ring
  have hrhs_mon : forward2Gen (H_param.map φ) (liftAt φ num den)
      (MvPolynomial.monomial e ((Q.coeff e).map (MvPolynomial.map φ))) =
      MvPolynomial.C ((Q.coeff e).map (seedEmbed φ)) * f0 ^ (e 0) * f1 ^ (e 1) * f2 ^ (e 2) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
    have hC : forward2Gen (H_param.map φ) (liftAt φ num den)
        (MvPolynomial.C ((Q.coeff e).map (MvPolynomial.map φ))) =
        MvPolynomial.C ((Q.coeff e).map (seedEmbed φ)) := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
      rfl
    have hX0 : forward2Gen (H_param.map φ) (liftAt φ num den) (MvPolynomial.X 0) = f0 := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = f0
      rw [MvPolynomial.eval₂Hom_X']; rfl
    have hX1 : forward2Gen (H_param.map φ) (liftAt φ num den) (MvPolynomial.X 1) = f1 := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = f1
      rw [MvPolynomial.eval₂Hom_X']; rfl
    have hX2 : forward2Gen (H_param.map φ) (liftAt φ num den) (MvPolynomial.X 2) = f2 := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = f2
      rw [MvPolynomial.eval₂Hom_X']; rfl
    rw [hC, hX0, hX1, hX2]; ring
  rw [hrhs_mon]
  simp only [map_mul, map_pow, hy0, hy1, hy2, MvPolynomial.map_C, Polynomial.coe_mapRingHom,
    Polynomial.map_C, map_pow (seedEmbed φ)]
  have hpow : (MvPolynomial.C (Polynomial.C (seedEmbed φ den)) : JetPolys2 (SeedFrac F)) ^ (Dcap - (e 0 + e 1 + e 2)) *
      (MvPolynomial.C (Polynomial.C (seedEmbed φ den))) ^ (e 0) *
      (MvPolynomial.C (Polynomial.C (seedEmbed φ den))) ^ (e 1) *
      (MvPolynomial.C (Polynomial.C (seedEmbed φ den))) ^ (e 2) =
      MvPolynomial.C (Polynomial.C (seedEmbed φ den)) ^ Dcap := by
    have hexp : Dcap - (e 0 + e 1 + e 2) + e 0 + e 1 + e 2 = Dcap := by omega
    rw [← pow_add, ← pow_add, ← pow_add, hexp]
  rw [mul_pow, mul_pow, mul_pow, ← hpow]; ring

private lemma taylor_eq_comp {R : Type*} [CommRing R] (a : R) (f : Polynomial R) :
    Polynomial.taylor a f = f.comp (Polynomial.X + Polynomial.C a) := by
  induction f using Polynomial.induction_on' with
  | add f1 f2 h1 h2 => rw [map_add, Polynomial.add_comp, h1, h2]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply, map_mul, map_pow,
      Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply, Polynomial.taylor_C,
      Polynomial.taylor_X, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]

/-- Translate `X ↦ X + C α` on `TrueSource2 F`. -/
def shiftXGen {F : Type} [Field F] (α : F) : TrueSource2 F →ₐ[F] TrueSource2 F :=
  MvPolynomial.mapAlgHom (R := F)
    ((Polynomial.taylorAlgHom (R := Seed F) (MvPolynomial.C α)).restrictScalars F)

lemma shiftXGen_comp_neg {F : Type} [Field F] (α : F) (P : TrueSource2 F) :
    shiftXGen (-α) (shiftXGen α P) = P := by
  apply MvPolynomial.ext; intro e
  change Polynomial.taylor (MvPolynomial.C (-α)) (Polynomial.taylor (MvPolynomial.C α) (P.coeff e)) = P.coeff e
  rw [Polynomial.taylor_taylor, ← map_add, neg_add_cancel, map_zero, Polynomial.taylor_zero]

lemma shiftXGen_sourceHasse2Gen {F : Type} [Field F] (α : F) (i : Fin 2) (r : ℕ) (P : TrueSource2 F) :
    shiftXGen α (sourceHasse2Gen i r P) = sourceHasse2Gen i r (shiftXGen α P) := by
  apply MvPolynomial.ext; intro e
  have h1 : (shiftXGen α (sourceHasse2Gen i r P)).coeff e =
      Polynomial.taylor (MvPolynomial.C α) ((sourceHasse2Gen i r P).coeff e) := rfl
  have h2 : (shiftXGen α P).coeff e = Polynomial.taylor (MvPolynomial.C α) (P.coeff e) := rfl
  rw [h1]
  apply Polynomial.ext; intro a
  rw [coeff_sourceHasse2Gen, h2]
  have htay (q : Polynomial (Seed F)) :
      (Polynomial.taylor (MvPolynomial.C α) q).coeff a =
        ∑ k ∈ q.support, if a ≤ k then (k.choose a : F) • (α ^ (k - a) • q.coeff k) else 0 := by
    conv_lhs => rw [q.as_sum_support, map_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl; intro k _
    have hmon : Polynomial.taylor (MvPolynomial.C α) (Polynomial.monomial k (q.coeff k)) =
        Polynomial.C (q.coeff k) * (Polynomial.X + Polynomial.C (MvPolynomial.C α)) ^ k := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply, map_mul, map_pow,
        Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply, Polynomial.taylor_C,
        Polynomial.taylor_X]
    rw [hmon, Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
    by_cases hak : a ≤ k
    · rw [if_pos hak, Finset.sum_eq_single a]
      · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
          Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
          ← map_pow MvPolynomial.C, ← MvPolynomial.C_eq_natCast,
          MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring
      · intro j _ hja
        rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
          Polynomial.coeff_X_pow_mul']
        split_ifs with hja'
        · rw [Polynomial.coeff_C, if_neg (by omega)]
        · rfl
      · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
    · rw [if_neg hak]
      have h0 : ∑ x ∈ Finset.range (k + 1),
          ((Polynomial.X : Polynomial (Seed F)) ^ x * Polynomial.C (MvPolynomial.C α) ^ (k - x) *
            ((k.choose x : ℕ) : Polynomial (Seed F))).coeff a = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        rw [Finset.mem_range] at hj
        rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
          Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
      rw [h0, mul_zero]
  have hsub : ((sourceHasse2Gen i r P).coeff e).support ⊆ (P.coeff e).support := by
    intro k hk
    rw [Polynomial.mem_support_iff, coeff_sourceHasse2Gen] at hk
    exact Polynomial.mem_support_iff.mpr fun h0 => hk (by rw [h0, map_zero])
  rw [htay, htay, map_sum]
  rw [Finset.sum_subset hsub (fun k _ hnot => by
    have h0 : ((sourceHasse2Gen i r P).coeff e).coeff k = 0 := Polynomial.notMem_support_iff.mp hnot
    simp [h0])]
  apply Finset.sum_congr rfl; intro k _
  split_ifs with hak
  · rw [map_smul, map_smul, coeff_sourceHasse2Gen]
  · rw [map_zero]

/-- Truncate `X`-degree to `< Lpole` on `TrueSource2 F`. -/
def modXGen {F : Type} [Field F] (Lpole : ℕ) : TrueSource2 F →ₗ[F] TrueSource2 F where
  toFun P := ∑ e ∈ P.support, MvPolynomial.monomial e
    (∑ a ∈ (P.coeff e).support.filter (· < Lpole), Polynomial.monomial a ((P.coeff e).coeff a))
  map_add' P Q := by
    classical
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    have hraw (X0 : TrueSource2 F) :
        ((∑ d ∈ X0.support, MvPolynomial.monomial d
          (∑ b ∈ (X0.coeff d).support.filter (· < Lpole),
            Polynomial.monomial b ((X0.coeff d).coeff b))).coeff e).coeff a =
        if a < Lpole then (X0.coeff e).coeff a else 0 := by
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases he : e ∈ X0.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
          by_cases ha : a ∈ (X0.coeff e).support.filter (· < Lpole)
          · rw [Finset.sum_eq_single a]
            · simp [(Finset.mem_filter.mp ha).2]
            · intro b _ hba; simp [Polynomial.coeff_monomial, hba]
            · intro h'; exact (h' ha).elim
          · rw [Finset.sum_eq_zero]
            · simp only [Finset.mem_filter, Polynomial.mem_support_iff, not_and] at ha
              split_ifs with hlt
              · by_contra hnz; exact ha (Ne.symm hnz) hlt
              · rfl
            · intro b hb; simp [Polynomial.coeff_monomial, show b ≠ a from fun h => ha (h ▸ hb)]
        · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
        · intro h'; exact (h' he).elim
      · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero, ite_self]
        intro d hd; simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)]
    rw [MvPolynomial.coeff_add, Polynomial.coeff_add, hraw, hraw, hraw, MvPolynomial.coeff_add,
      Polynomial.coeff_add]
    split_ifs <;> simp
  map_smul' c P := by
    classical
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    have hraw (X0 : TrueSource2 F) :
        ((∑ d ∈ X0.support, MvPolynomial.monomial d
          (∑ b ∈ (X0.coeff d).support.filter (· < Lpole),
            Polynomial.monomial b ((X0.coeff d).coeff b))).coeff e).coeff a =
        if a < Lpole then (X0.coeff e).coeff a else 0 := by
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases he : e ∈ X0.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
          by_cases ha : a ∈ (X0.coeff e).support.filter (· < Lpole)
          · rw [Finset.sum_eq_single a]
            · simp [(Finset.mem_filter.mp ha).2]
            · intro b _ hba; simp [Polynomial.coeff_monomial, hba]
            · intro h'; exact (h' ha).elim
          · rw [Finset.sum_eq_zero]
            · simp only [Finset.mem_filter, Polynomial.mem_support_iff, not_and] at ha
              split_ifs with hlt
              · by_contra hnz; exact ha (Ne.symm hnz) hlt
              · rfl
            · intro b hb; simp [Polynomial.coeff_monomial, show b ≠ a from fun h => ha (h ▸ hb)]
        · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
        · intro h'; exact (h' he).elim
      · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero, ite_self]
        intro d hd; simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)]
    change ((∑ d ∈ (c • P).support, MvPolynomial.monomial d
        (∑ b ∈ ((c • P).coeff d).support.filter (· < Lpole),
          Polynomial.monomial b (((c • P).coeff d).coeff b))).coeff e).coeff a =
      ((c • ∑ d ∈ P.support, MvPolynomial.monomial d
        (∑ b ∈ (P.coeff d).support.filter (· < Lpole),
          Polynomial.monomial b ((P.coeff d).coeff b))).coeff e).coeff a
    rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, hraw, hraw, MvPolynomial.coeff_smul,
      Polynomial.coeff_smul]
    split_ifs <;> simp

lemma coeff_modXGen {F : Type} [Field F] (Lpole : ℕ) (P : TrueSource2 F) (e : Fin 3 →₀ ℕ) (a : ℕ) :
    ((modXGen Lpole P).coeff e).coeff a = if a < Lpole then (P.coeff e).coeff a else 0 := by
  classical
  change ((∑ d ∈ P.support, MvPolynomial.monomial d
    (∑ b ∈ (P.coeff d).support.filter (· < Lpole),
      Polynomial.monomial b ((P.coeff d).coeff b))).coeff e).coeff a = _
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
      by_cases ha : a ∈ (P.coeff e).support.filter (· < Lpole)
      · rw [Finset.sum_eq_single a]
        · simp [(Finset.mem_filter.mp ha).2]
        · intro b _ hba; simp [Polynomial.coeff_monomial, hba]
        · intro h'; exact (h' ha).elim
      · rw [Finset.sum_eq_zero]
        · simp only [Finset.mem_filter, Polynomial.mem_support_iff, not_and] at ha
          split_ifs with hlt
          · by_contra hnz; exact ha (Ne.symm hnz) hlt
          · rfl
        · intro b hb; simp [Polynomial.coeff_monomial, show b ≠ a from fun h => ha (h ▸ hb)]
    · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
    · intro h'; exact (h' he).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero, ite_self]
    intro d hd; simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)]

lemma modXGen_sourceHasse2Gen {F : Type} [Field F] (Lpole : ℕ) (i : Fin 2) (r : ℕ)
    (P : TrueSource2 F) :
    modXGen Lpole (sourceHasse2Gen i r P) = sourceHasse2Gen i r (modXGen Lpole P) := by
  apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
  rw [coeff_modXGen, coeff_sourceHasse2Gen, coeff_sourceHasse2Gen, coeff_modXGen]
  split_ifs <;> simp

lemma dvd_sub_modXGen {F : Type} [Field F] (Lpole : ℕ) (P : TrueSource2 F) :
    (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed F)) : TrueSource2 F) ∣
      (P - modXGen Lpole P) := by
  classical
  refine ⟨∑ e ∈ P.support, MvPolynomial.monomial e
    (∑ a ∈ (P.coeff e).support.filter (Lpole ≤ ·),
      Polynomial.monomial (a - Lpole) ((P.coeff e).coeff a)), ?_⟩
  apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
  rw [MvPolynomial.coeff_sub, Polynomial.coeff_sub, coeff_modXGen, MvPolynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', MvPolynomial.coeff_sum]
  by_cases hlt : a < Lpole
  · rw [if_pos hlt, sub_self, if_neg (by omega)]
  · rw [if_neg hlt, sub_zero, if_pos (by omega)]
    rw [Polynomial.finsetSum_coeff]
    by_cases he : e ∈ P.support
    · rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
        by_cases ha : a ∈ (P.coeff e).support
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b hb hba
            have hbl := (Finset.mem_filter.mp hb).2
            rw [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg (by omega)]
          · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨ha, by omega⟩)).elim
        · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp ha]
          intro b hb
          have hbl := (Finset.mem_filter.mp hb).2
          have hba : b ≠ a := fun h => ha (h ▸ (Finset.mem_filter.mp hb).1)
          rw [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg (by omega)]
      · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
      · intro h'; exact (h' he).elim
    · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]
      intro d hd; simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)]

/-- Key local-to-global pole transfer lemma: if `H_g = (X - C α) * U` and `lift_g.eval (inc α) = res`,
then `X^Lpole ∣ forward2Gen X (C res) (shiftXGen α Q)` implies `(X - C (inc α))^Lpole ∣ forward2Gen H_g lift_g Q`. -/
lemma forward2Gen_factor_shift {F : Type} [Field F] (α : F) (Lpole : ℕ)
    (H_g : Polynomial F) (lift_g : Polynomial (SeedFrac F)) (res : SeedFrac F)
    (hH_root : H_g.eval α = 0)
    (hlift_val : lift_g.eval (algebraMap F (SeedFrac F) α) = res)
    (Q : TrueSource2 F)
    (hker : (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (SeedFrac F)) : JetPolys2 (SeedFrac F)) ∣
      forward2Gen Polynomial.X (Polynomial.C res) (shiftXGen α Q)) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ Lpole :
        Polynomial (SeedFrac F)) : JetPolys2 (SeedFrac F)) ∣
      forward2Gen H_g lift_g Q := by
  let inc : F →+* SeedFrac F := algebraMap F (SeedFrac F)
  -- Shift `H_g` and `lift_g` by `X ↦ X + C α`!
  let H_sh : Polynomial F := Polynomial.taylor α H_g
  obtain ⟨U_sh, hU_sh⟩ : Polynomial.X ∣ H_sh := by
    rw [Polynomial.X_dvd_iff]; simpa [H_sh, Polynomial.taylor_coeff_zero] using hH_root
  let lift_sh : Polynomial (SeedFrac F) := Polynomial.taylor (inc α) lift_g
  obtain ⟨Q_sh, hQ_sh⟩ : Polynomial.X ∣ lift_sh - Polynomial.C res := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero]
    simpa [lift_sh, Polynomial.taylor_coeff_zero] using sub_eq_zero.mpr hlift_val
  have hlift_eq : lift_sh = Polynomial.C res + Polynomial.X * Q_sh := by
    rw [← hQ_sh]; ring
  let U_F : Polynomial (SeedFrac F) := U_sh.map inc
  have hH_F : H_sh.map inc = Polynomial.X * U_F := by
    rw [hU_sh, Polynomial.map_mul, Polynomial.map_X]
  -- Step 1: Forward algebra hom `Φ` maps `forward2Gen X (C res)` to `forward2Gen H_sh lift_sh`!
  let Φ : JetPolys2 (SeedFrac F) →ₐ[Polynomial (SeedFrac F)] JetPolys2 (SeedFrac F) :=
    MvPolynomial.aeval
      ![MvPolynomial.C U_F * MvPolynomial.X 0 + MvPolynomial.C Q_sh,
        MvPolynomial.C U_F * MvPolynomial.X 1 + MvPolynomial.C U_F.derivative * MvPolynomial.X 0 +
          MvPolynomial.C Q_sh.derivative,
        MvPolynomial.C U_F * MvPolynomial.X 2 + MvPolynomial.C U_F.derivative * MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 U_F) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 Q_sh)]
  have hΦ_C (p : Polynomial (SeedFrac F)) : Φ (MvPolynomial.C p) = MvPolynomial.C p := Φ.commutes p
  have hΦ_X0 : Φ (MvPolynomial.X 0) = MvPolynomial.C U_F * MvPolynomial.X 0 + MvPolynomial.C Q_sh := by
    simp [Φ]
  have hΦ_X1 : Φ (MvPolynomial.X 1) = MvPolynomial.C U_F * MvPolynomial.X 1 +
      MvPolynomial.C U_F.derivative * MvPolynomial.X 0 + MvPolynomial.C Q_sh.derivative := by
    simp [Φ]
  have hΦ_X2 : Φ (MvPolynomial.X 2) = MvPolynomial.C U_F * MvPolynomial.X 2 +
      MvPolynomial.C U_F.derivative * MvPolynomial.X 1 +
      MvPolynomial.C (hasse2 U_F) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 Q_sh) := by
    simp [Φ]
  have hΦ_comp : Φ.toRingHom.comp (forward2Gen Polynomial.X (Polynomial.C res)).toRingHom =
      (forward2Gen H_sh lift_sh).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
        AlgHom.toRingHom_eq_coe]
      have h1 : forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.C p) =
          MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      have h2 : forward2Gen H_sh lift_sh (MvPolynomial.C p) =
          MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      change Φ (forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.C p)) =
        forward2Gen H_sh lift_sh (MvPolynomial.C p)
      rw [h1, h2, hΦ_C]
    · intro j
      have hH_deriv : (H_sh.map inc).derivative = U_F + Polynomial.X * U_F.derivative := by
        rw [hH_F, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
      have hH_hasse2 : hasse2 (H_sh.map inc) = U_F.derivative + Polynomial.X * hasse2 U_F := by
        rw [hH_F, hasse2_mul, Polynomial.derivative_X, hasse2_X, one_mul, zero_mul, add_zero]; ring
      have hl_deriv : lift_sh.derivative = Q_sh + Polynomial.X * Q_sh.derivative := by
        rw [hlift_eq, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
          Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
      have hl_hasse2 : hasse2 lift_sh = Q_sh.derivative + Polynomial.X * hasse2 Q_sh := by
        rw [hlift_eq, hasse2_add, hasse2_C, zero_add, hasse2_mul, Polynomial.derivative_X,
          hasse2_X, one_mul, zero_mul, add_zero]; ring
      change Φ (forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X j)) =
        forward2Gen H_sh lift_sh (MvPolynomial.X j)
      fin_cases j
      · change Φ (forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 0)) =
          forward2Gen H_sh lift_sh (MvPolynomial.X 0)
        have h1 : forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 0) =
            MvPolynomial.C Polynomial.X * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C res) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']
          simp [Polynomial.map_X]
        have h2 : forward2Gen H_sh lift_sh (MvPolynomial.X 0) =
            MvPolynomial.C (H_sh.map inc) * MvPolynomial.X 0 + MvPolynomial.C lift_sh := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [h1, h2, map_add, map_mul, hΦ_C, hΦ_C, hΦ_X0, hH_F, hlift_eq, map_add MvPolynomial.C,
          map_mul MvPolynomial.C, map_mul MvPolynomial.C]; ring
      · change Φ (forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 1)) =
          forward2Gen H_sh lift_sh (MvPolynomial.X 1)
        have h1 : forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 1) =
            MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0 := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']
          simp [Polynomial.map_X, Polynomial.derivative_X, Polynomial.derivative_C]
        have h2 : forward2Gen H_sh lift_sh (MvPolynomial.X 1) =
            MvPolynomial.C (H_sh.map inc) * MvPolynomial.X 1 +
              MvPolynomial.C (H_sh.map inc).derivative * MvPolynomial.X 0 + MvPolynomial.C lift_sh.derivative := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [h1, h2, map_add, map_mul, hΦ_C, hΦ_X1, hΦ_X0, hH_deriv, hH_F, hl_deriv]
        simp only [map_add MvPolynomial.C, map_mul MvPolynomial.C]; ring
      · change Φ (forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 2)) =
          forward2Gen H_sh lift_sh (MvPolynomial.X 2)
        have h1 : forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 2) =
            MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1 := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']
          simp [Polynomial.map_X, Polynomial.derivative_X, hasse2_X, hasse2_C]
        have h2 : forward2Gen H_sh lift_sh (MvPolynomial.X 2) =
            MvPolynomial.C (H_sh.map inc) * MvPolynomial.X 2 +
              MvPolynomial.C (H_sh.map inc).derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 (H_sh.map inc)) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift_sh) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [h1, h2, map_add, map_mul, hΦ_C, hΦ_X2, hΦ_X1, hH_deriv, hH_hasse2, hH_F, hl_hasse2]
        simp only [map_add MvPolynomial.C, map_mul MvPolynomial.C]; ring
  have hdvd_sh : (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (SeedFrac F)) : JetPolys2 (SeedFrac F)) ∣
      forward2Gen H_sh lift_sh (shiftXGen α Q) := by
    have h1 := map_dvd Φ.toRingHom hker
    have hΦ_Xpow : Φ.toRingHom (MvPolynomial.C (Polynomial.X ^ Lpole)) = MvPolynomial.C (Polynomial.X ^ Lpole) :=
      Φ.commutes _
    rw [hΦ_Xpow] at h1
    change _ ∣ (Φ.toRingHom.comp (forward2Gen Polynomial.X (Polynomial.C res)).toRingHom) (shiftXGen α Q) at h1
    rw [hΦ_comp] at h1
    exact h1
  -- Step 2: Unshift by `X ↦ X - C (inc α)` on `JetPolys2 (SeedFrac F)`!
  let unshift : JetPolys2 (SeedFrac F) →+* JetPolys2 (SeedFrac F) :=
    MvPolynomial.map (Polynomial.taylorAlgHom (R := SeedFrac F) (-(inc α))).toRingHom
  have hunshift_comp : unshift.comp ((forward2Gen H_sh lift_sh).toRingHom.comp (shiftXGen α).toRingHom) =
      (forward2Gen H_g lift_g).toRingHom := by
    have htay_deriv (f : Polynomial (SeedFrac F)) (a : SeedFrac F) :
        (Polynomial.taylor a f).derivative = Polynomial.taylor a f.derivative := by
      rw [taylor_eq_comp, taylor_eq_comp, Polynomial.derivative_comp,
        Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul]
    have htay_hasse2 (f : Polynomial (SeedFrac F)) (a : SeedFrac F) :
        hasse2 (Polynomial.taylor a f) = Polynomial.taylor a (hasse2 f) := by
      have hpow : ∀ n : ℕ, hasse2 ((Polynomial.X + Polynomial.C a) ^ n) =
          Polynomial.taylor a (hasse2 (Polynomial.X ^ n)) := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero, pow_zero, show (1 : Polynomial (SeedFrac F)) = Polynomial.C 1 from (map_one _).symm,
            hasse2_C, map_zero]
        | succ k ih =>
          rw [pow_succ, hasse2_mul, ih, Polynomial.derivative_pow, Polynomial.derivative_add,
            Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one,
            show hasse2 (Polynomial.X + Polynomial.C a) = 0 from by rw [hasse2_add, hasse2_X, hasse2_C, add_zero],
            mul_zero, zero_add]
          rw [pow_succ, hasse2_mul, hasse2_X, mul_zero, zero_add, Polynomial.derivative_X, mul_one,
            Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
          simp only [← Polynomial.taylorAlgHom_apply, map_add, map_mul, map_pow, map_one]
          simp only [Polynomial.taylorAlgHom_apply, Polynomial.taylor_X, Polynomial.taylor_C]; ring
      induction f using Polynomial.induction_on' with
      | add f1 f2 h1 h2 => simp only [map_add, hasse2_add, h1, h2]
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply, map_mul, map_pow,
          Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply, Polynomial.taylor_C,
          Polynomial.taylor_X, hasse2_mul, hasse2_C, Polynomial.derivative_C, zero_mul, zero_mul,
          add_zero, add_zero, hasse2_mul, hasse2_C, Polynomial.derivative_C, zero_mul, zero_mul,
          add_zero, add_zero, ← Polynomial.taylorAlgHom_apply, map_mul,
          Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply, Polynomial.taylor_C, hpow k]
    have hH_un : Polynomial.taylor (-(inc α)) (H_sh.map inc) = H_g.map inc := by
      have hmap_tay : H_sh.map inc = Polynomial.taylor (inc α) (H_g.map inc) := by
        dsimp only [H_sh]
        rw [taylor_eq_comp, taylor_eq_comp, Polynomial.map_comp,
          Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      rw [hmap_tay, Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
    have hlift_un : Polynomial.taylor (-(inc α)) lift_sh = lift_g := by
      rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
    have hun_C (p : Polynomial (SeedFrac F)) :
        unshift (MvPolynomial.C p) = MvPolynomial.C (Polynomial.taylor (-(inc α)) p) := by
      dsimp only [unshift]
      rw [MvPolynomial.map_C]
      apply congrArg MvPolynomial.C
      change Polynomial.taylorAlgHom (-(inc α)) p = _
      rw [Polynomial.taylorAlgHom_apply]
    have hun_X (j : Fin 3) : unshift (MvPolynomial.X j) = MvPolynomial.X j :=
      MvPolynomial.map_X _ _
    apply MvPolynomial.ringHom_ext
    · intro p
      have hsh : shiftXGen α (MvPolynomial.C p) = MvPolynomial.C (Polynomial.taylor (MvPolynomial.C α) p) := by
        simp [shiftXGen, Polynomial.taylorAlgHom_apply]
      have hf1 : forward2Gen H_sh lift_sh (MvPolynomial.C (Polynomial.taylor (MvPolynomial.C α) p)) =
          MvPolynomial.C ((Polynomial.taylor (MvPolynomial.C α) p).map (algebraMap (Seed F) (SeedFrac F))) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      have hf2 : forward2Gen H_g lift_g (MvPolynomial.C p) =
          MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      change unshift (forward2Gen H_sh lift_sh (shiftXGen α (MvPolynomial.C p))) =
        forward2Gen H_g lift_g (MvPolynomial.C p)
      rw [hsh, hf1, hf2, hun_C]
      apply congrArg MvPolynomial.C
      have hmap_tay : (Polynomial.taylor (MvPolynomial.C α) p).map (algebraMap (Seed F) (SeedFrac F)) =
          Polynomial.taylor (inc α) (p.map (algebraMap (Seed F) (SeedFrac F))) := by
        rw [taylor_eq_comp, taylor_eq_comp, Polynomial.map_comp,
          Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
        congr 2
      rw [hmap_tay, Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
    · intro j
      have hshX : shiftXGen α (MvPolynomial.X j) = MvPolynomial.X j := MvPolynomial.map_X _ _
      change unshift (forward2Gen H_sh lift_sh (shiftXGen α (MvPolynomial.X j))) =
        forward2Gen H_g lift_g (MvPolynomial.X j)
      rw [hshX]
      fin_cases j
      · change unshift (forward2Gen H_sh lift_sh (MvPolynomial.X 0)) =
          forward2Gen H_g lift_g (MvPolynomial.X 0)
        have h1 : forward2Gen H_sh lift_sh (MvPolynomial.X 0) =
            MvPolynomial.C (H_sh.map inc) * MvPolynomial.X 0 + MvPolynomial.C lift_sh := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        have h2 : forward2Gen H_g lift_g (MvPolynomial.X 0) =
            MvPolynomial.C (H_g.map inc) * MvPolynomial.X 0 + MvPolynomial.C lift_g := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [h1, h2, map_add, map_mul, hun_C, hun_C, hun_X, hH_un, hlift_un]
      · change unshift (forward2Gen H_sh lift_sh (MvPolynomial.X 1)) =
          forward2Gen H_g lift_g (MvPolynomial.X 1)
        have h1 : forward2Gen H_sh lift_sh (MvPolynomial.X 1) =
            MvPolynomial.C (H_sh.map inc) * MvPolynomial.X 1 +
              MvPolynomial.C (H_sh.map inc).derivative * MvPolynomial.X 0 + MvPolynomial.C lift_sh.derivative := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        have h2 : forward2Gen H_g lift_g (MvPolynomial.X 1) =
            MvPolynomial.C (H_g.map inc) * MvPolynomial.X 1 +
              MvPolynomial.C (H_g.map inc).derivative * MvPolynomial.X 0 + MvPolynomial.C lift_g.derivative := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [h1, h2, map_add, map_add, map_mul, map_mul, hun_C, hun_C, hun_C, hun_X, hun_X,
          ← htay_deriv, ← htay_deriv, hH_un, hlift_un]
      · change unshift (forward2Gen H_sh lift_sh (MvPolynomial.X 2)) =
          forward2Gen H_g lift_g (MvPolynomial.X 2)
        have h1 : forward2Gen H_sh lift_sh (MvPolynomial.X 2) =
            MvPolynomial.C (H_sh.map inc) * MvPolynomial.X 2 +
              MvPolynomial.C (H_sh.map inc).derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 (H_sh.map inc)) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift_sh) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        have h2 : forward2Gen H_g lift_g (MvPolynomial.X 2) =
            MvPolynomial.C (H_g.map inc) * MvPolynomial.X 2 +
              MvPolynomial.C (H_g.map inc).derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 (H_g.map inc)) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift_g) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [h1, h2, map_add, map_add, map_add, map_mul, map_mul, map_mul, hun_C, hun_C, hun_C,
          hun_C, hun_X, hun_X, hun_X, ← htay_deriv, ← htay_hasse2, ← htay_hasse2, hH_un, hlift_un]
  have hfinal := map_dvd unshift hdvd_sh
  have hun_Xpow : unshift (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (SeedFrac F))) =
      MvPolynomial.C ((Polynomial.X - Polynomial.C (inc α)) ^ Lpole) := by
    dsimp only [unshift]
    rw [MvPolynomial.map_C]
    apply congrArg MvPolynomial.C
    change (Polynomial.taylorAlgHom (R := SeedFrac F) (-(inc α))) (Polynomial.X ^ Lpole) = _
    rw [map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylor_X, map_neg, sub_eq_add_neg]
  rw [hun_Xpow] at hfinal
  change _ ∣ (unshift.comp ((forward2Gen H_sh lift_sh).toRingHom.comp (shiftXGen α).toRingHom)) Q at hfinal
  rw [hunshift_comp] at hfinal
  exact hfinal

/-- `genericBlock D i` splits into `h` distinct simple roots over `GenericField`. -/
lemma genericBlock_splits_simple {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p)
    (D : PoleData h) (i : Fin 2) :
    ∃ α : Fin h → GenericField, Function.Injective α ∧
      genericBlock D i = ∏ t : Fin h, (Polynomial.X - Polynomial.C (α t)) ∧
      ∀ t : Fin h, (genericBlock D i).eval (α t) = 0 := by
  classical
  let H := genericBlock D i
  have hmonic : H.Monic := (movingBlock_degree hlo D i).monic.map _
  have hdeg : H.natDegree = h :=
    ((movingBlock_degree hlo D i).monic.natDegree_map _).trans (movingBlock_degree hlo D i).natDegree_eq
  have hsep : H.Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed GenericField GenericField H H.derivative).mpr
    intro α
    by_cases he : H.eval α = 0
    · exact Or.inr (deriv_eval_ne_zero hlo hhi D i he)
    · exact Or.inl (by simpa using he)
  let s := H.roots.toFinset
  have hcard : Fintype.card s = h := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← (IsAlgClosed.splits H).natDegree_eq_card_roots, hdeg]
  let e : Fin h ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let α : Fin h → GenericField := fun t => (e t).val
  have hroot (t : Fin h) : H.eval (α t) = 0 :=
    (Polynomial.mem_roots hmonic.ne_zero).mp (Multiset.mem_toFinset.mp (e t).property)
  refine ⟨α, Subtype.val_injective.comp e.injective, ?_, hroot⟩
  rw [e.prod_comp (fun x => Polynomial.X - Polynomial.C x.val)]
  rw [Finset.prod_coe_sort s (fun x => Polynomial.X - Polynomial.C x)]
  have hs : s.val = H.roots := (Multiset.toFinset_val _).trans (Polynomial.nodup_roots hsep).dedup
  simpa only [Finset.prod, hs] using (IsAlgClosed.splits H).eq_prod_roots_of_monic hmonic

/-- Single-block generic evaluation center equals `residue i (-a) b c`. -/
lemma generic_centre_single {h : ℕ} (hlo : 0 < h) (D : PoleData h) (Crt : CRTLift D)
    (i : Fin 2) (α : GenericField)
    (hr : (genericBlock D i).eval α = 0)
    (hb : ((D.constant i).map constGeneric).eval α ≠ 0) :
    (liftAt genericPoint (blockLift hlo D Crt i).num (blockLift hlo D Crt i).den).eval
        (algebraMap GenericField (SeedFrac GenericField) α) =
      residue i (-((D.offset i).map constGeneric).eval α)
        (((D.constant i).map constGeneric).eval α)
        (((D.slope i).map constGeneric).eval α) := by
  let B : ∀ j : Fin 2, BlockLift D Crt j := fun j => blockLift hlo D Crt j
  have hsum := generic_centre B i α hr hb
  rw [sum_other _ i, Polynomial.eval_add] at hsum
  have hoth0 : (liftAt genericPoint (B (otherBlock i)).num (B (otherBlock i)).den).eval
      (algebraMap GenericField (SeedFrac GenericField) α) = 0 := by
    let ev := Polynomial.eval₂RingHom (seedEmbed genericPoint)
      (algebraMap GenericField (SeedFrac GenericField) α)
    have hcomp : (seedEmbed genericPoint).comp MvPolynomial.C =
        (algebraMap GenericField (SeedFrac GenericField)).comp genericPoint := by
      apply RingHom.ext; intro x
      simp only [RingHom.comp_apply, seedEmbed, MvPolynomial.map_C]
      rw [IsScalarTower.algebraMap_apply GenericField (Seed GenericField) (SeedFrac GenericField),
        MvPolynomial.algebraMap_eq]
    have hzero : ev (K1_14_1_7_3.familyBlock D i) = 0 := by
      change ((movingBlock D i).map MvPolynomial.C).eval₂ (seedEmbed genericPoint) _ = 0
      rw [← Polynomial.eval_map, Polynomial.map_map, hcomp, ← Polynomial.map_map,
        Polynomial.eval_map_apply, hr, map_zero]
    have hnot : ev (B (otherBlock i)).num = 0 := by
      have he := map_dvd ev (B (otherBlock i)).other_dvd
      rw [other_invol, hzero, zero_dvd_iff] at he; exact he
    rw [liftAt, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map]
    change _ * ev (B (otherBlock i)).num = 0
    rw [hnot, mul_zero]
  simpa [B, hoth0] using hsum

set_option maxSynthPendingDepth 16 in
private lemma linearEquiv_finrank_eq_of_injective {F : Type} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [Module.Finite F V] [Module.Finite F W]
    (f : V →ₗ[F] W) (hinj : Function.Injective f) (hdim : Module.finrank F V = Module.finrank F W) :
    Function.Bijective f :=
  ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim |>.mp hinj⟩

set_option maxSynthPendingDepth 16 in
private lemma finrank_ker_add_rank_matrix {F : Type} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    A.rank + Module.finrank F (LinearMap.ker A.mulVecLin) = n := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  exact h

set_option maxSynthPendingDepth 16 in
/-- **Generalized Coalescing Single-Slice Pole Codimension Bound (`singleSlice_pole_codim_le_of_simple`):**
Given any simple-pole kernel lower bound `K_low` over `GenericField`, transfers it via coalescing
deformation to arbitrary repeated poles of degree `h < K1.p`. -/
theorem singleSlice_pole_codim_le_of_simple
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : PoleData h) (Crt : CRTLift D)
    (i : Fin 2) (B Lpole Dcap w t u g K_low : ℕ)
    (hK : ∀ (a b c' : GenericField), b ≠ 0 →
      K_low ≤ Module.finrank GenericField (SimplePoleKer GenericField i B Lpole Dcap w t u g a b c')) :
    Module.finrank L (SingleSeedSlice L i B (h * Lpole) Dcap w t u) ≤
      h * ((B + 1) * Lpole * triCount Dcap w t u - K_low) +
      Module.finrank L
        (SingleSeedSlice L i B (h * Lpole) Dcap w t u ⊓
          singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) := by
  classical
  have hoth_ne : otherBlock i ≠ i := by fin_cases i <;> decide
  let BL : BlockLift D Crt i := blockLift hlo D Crt i
  let H_param : Polynomial Parameter := movingBlock D i
  let H_seed : Polynomial (Seed Parameter) := H_param.map MvPolynomial.C
  have hH_seed_monic : (H_seed ^ Lpole).Monic :=
    (((movingBlock_degree hlo D i).monic).map MvPolynomial.C).pow Lpole
  -- Common basis index set for `SingleSeedSlice F i B (h * Lpole) Dcap w t u` across ANY field `F`!
  let BasisIdx : Finset ((Fin 3 →₀ ℕ) × ℕ × ℕ) :=
    (triSupportFinset Dcap w t u) ×ˢ ((Finset.range (h * Lpole)) ×ˢ (Finset.range (B + 1)))
  let basisParam (col : BasisIdx) : TrueSource2 Parameter :=
    MvPolynomial.monomial col.1.1
      (Polynomial.monomial col.1.2.1 (MvPolynomial.monomial (Finsupp.single i col.1.2.2) (1 : Parameter)))
  let basisField (F : Type) [Field F] (col : BasisIdx) : TrueSource2 F :=
    MvPolynomial.monomial col.1.1
      (Polynomial.monomial col.1.2.1 (MvPolynomial.monomial (Finsupp.single i col.1.2.2) (1 : F)))
  have hmap_basis (F : Type) [Field F] (φ : Parameter →+* F) (col : BasisIdx) :
      mapSourceRing φ (basisParam col) = basisField F col := by
    simp [mapSourceRing, basisParam, basisField]
  let outParam (r : Fin (g + 1)) (col : BasisIdx) : TrueSource2 Parameter :=
    modPolySource (H_seed ^ Lpole) (clearedFwd2 Dcap H_seed BL.num BL.den (sourceHasse2Ring i r.1 (basisParam col)))
  let RowIdx : Finset (Fin (g + 1) × (Fin 3 →₀ ℕ) × ℕ × Exponent) :=
    Finset.univ.biUnion fun r : Fin (g + 1) =>
      Finset.univ.biUnion fun col : BasisIdx =>
        (outParam r col).support.biUnion fun e =>
          ((outParam r col).coeff e).support.biUnion fun a =>
            (((outParam r col).coeff e).coeff a).support.image fun s => (r, e, a, s)
  let eCol : BasisIdx ≃ Fin BasisIdx.card := Fintype.equivFinOfCardEq (Fintype.card_coe BasisIdx)
  let eRow : RowIdx ≃ Fin RowIdx.card := Fintype.equivFinOfCardEq (Fintype.card_coe RowIdx)
  let M : Matrix (Fin RowIdx.card) (Fin BasisIdx.card) Parameter :=
    Matrix.of fun row col =>
      let r0 := (eRow.symm row).1
      sourceCoeff2 (outParam r0.1 (eCol.symm col)) r0.2.1 r0.2.2.1 r0.2.2.2
  -- Key specialization correspondence for ANY field `F` and `φ : Parameter →+* F` with `map φ BL.den ≠ 0`!
  have hker_iff (F : Type) [Field F] (φ : Parameter →+* F) (hden : MvPolynomial.map φ BL.den ≠ 0)
      (v : Fin BasisIdx.card → F) :
      (M.map φ).mulVecLin v = 0 ↔
        ∀ r ≤ g,
          (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole) : JetPolys2 (SeedFrac F)) ∣
            forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den)
              (sourceHasse2Gen i r (∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col))) := by
    set P_F : TrueSource2 F := ∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col)
    set H_F : Polynomial (Seed F) := H_seed.map (MvPolynomial.map φ)
    have hH_F_monic : (H_F ^ Lpole).Monic := by
      have hm := hH_seed_monic.map (MvPolynomial.map φ)
      rwa [Polynomial.map_pow] at hm
    -- Compute `outF r := ∑ col, v col • mapSourceRing φ (outParam r (eCol.symm col))`!
    have hmulVec_iff : (M.map φ).mulVecLin v = 0 ↔
        ∀ r : Fin (g + 1),
          ∑ col : Fin BasisIdx.card, v col • mapSourceRing φ (outParam r (eCol.symm col)) = 0 := by
      constructor
      · intro hv r
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
        change sourceCoeff2 (∑ col, v col • mapSourceRing φ (outParam r (eCol.symm col))) e a s = 0
        simp only [sourceCoeff2, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          Polynomial.finsetSum_coeff, Polynomial.coeff_smul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases hmem : (r, e, a, s) ∈ RowIdx
        · have hrow := congrFun hv (eRow ⟨(r, e, a, s), hmem⟩)
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Pi.zero_apply, M, Matrix.of_apply, Equiv.symm_apply_apply] at hrow
          rw [← hrow]
          apply Finset.sum_congr rfl; intro col _
          change v col * sourceCoeff2 (mapSourceRing φ (outParam r (eCol.symm col))) e a s =
            φ (sourceCoeff2 (outParam r (eCol.symm col)) e a s) * v col
          rw [coeff_mapSourceRing]; ring
        · apply Finset.sum_eq_zero; intro col _
          have h0 : sourceCoeff2 (outParam r (eCol.symm col)) e a s = 0 := by
            by_contra hnz
            apply hmem
            simp only [RowIdx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            refine ⟨r, eCol.symm col, e, MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [sourceCoeff2, h]),
              a, Polynomial.mem_support_iff.mpr fun h => hnz (by simp [sourceCoeff2, h]),
              s, MvPolynomial.mem_support_iff.mpr hnz, rfl⟩
          rw [show (((mapSourceRing φ (outParam r (eCol.symm col))).coeff e).coeff a).coeff s =
              sourceCoeff2 (mapSourceRing φ (outParam r (eCol.symm col))) e a s from rfl,
            coeff_mapSourceRing, h0, map_zero, mul_zero]
      · intro hsum
        funext row
        have hval := congrArg (fun X0 : TrueSource2 F =>
          sourceCoeff2 X0 (eRow.symm row).1.2.1 (eRow.symm row).1.2.2.1 (eRow.symm row).1.2.2.2)
          (hsum (eRow.symm row).1.1)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Pi.zero_apply, M, Matrix.of_apply]
        simp only [sourceCoeff2, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul] at hval
        rw [show (((0 : TrueSource2 F).coeff _).coeff _).coeff _ = 0 from by simp] at hval
        rw [← hval]
        apply Finset.sum_congr rfl; intro col _
        change φ (sourceCoeff2 (outParam (eRow.symm row).1.1 (eCol.symm col)) _ _ _) * v col =
          v col * sourceCoeff2 (mapSourceRing φ (outParam (eRow.symm row).1.1 (eCol.symm col))) _ _ _
        rw [coeff_mapSourceRing]; ring
    rw [hmulVec_iff]
    -- Relate `∑ col, v col • mapSourceRing φ (outParam r (eCol.symm col)) = 0` to divisibility of `forward2Gen`!
    have hstep (r : Fin (g + 1)) :
        (∑ col : Fin BasisIdx.card, v col • mapSourceRing φ (outParam r (eCol.symm col)) = 0) ↔
          (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole) : JetPolys2 (SeedFrac F)) ∣
            forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F) := by
      let toJet : TrueSource2 F →+* JetPolys2 (SeedFrac F) :=
        MvPolynomial.map (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F)))
      have htoJet_inj : Function.Injective toJet :=
        MvPolynomial.map_injective _ (Polynomial.map_injective _ (IsFractionRing.injective (Seed F) (SeedFrac F)))
      have hH_jet : (H_F ^ Lpole).map (algebraMap (Seed F) (SeedFrac F)) =
          ((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole := by
        rw [Polynomial.map_pow]
        congr 1
        simp only [H_F, H_seed, Polynomial.map_map]
        apply congrArg (fun ψ : Parameter →+* SeedFrac F => H_param.map ψ)
        apply RingHom.ext; intro x
        simp only [RingHom.comp_apply, MvPolynomial.map_C]
        rw [IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
      -- Compute `toJet` of each `clearedFwd2` term via `map_clearedFwd2_eq`!
      have hterm_jet (col : Fin BasisIdx.card) :
          toJet (mapSourceRing φ (clearedFwd2 Dcap H_seed BL.num BL.den
              (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))))) =
            MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) *
              forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den)
                (sourceHasse2Gen i r.1 (basisField F (eCol.symm col))) := by
        have hcomp : toJet.comp (mapSourceRing φ) = MvPolynomial.map (Polynomial.mapRingHom (seedEmbed φ)) := by
          apply MvPolynomial.ringHom_ext
          · intro p
            simp only [RingHom.comp_apply, toJet, mapSourceRing, MvPolynomial.map_C,
              Polynomial.coe_mapRingHom, Polynomial.map_map]; rfl
          · intro j; simp [toJet, mapSourceRing]
        rw [← RingHom.comp_apply, hcomp, map_clearedFwd2_eq φ Dcap H_param BL.num BL.den hden]
        · rw [map_sourceHasse2Ring, hmap_basis, sourceHasse2Ring_eq_gen]
        · intro e he
          have hmem := (eCol.symm col).2
          simp only [BasisIdx, Finset.mem_product, mem_triSupportFinset, TriSupport] at hmem
          by_cases heq : e = (eCol.symm col).1.1
          · subst heq; exact hmem.1.1
          · exfalso
            have h0 : (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))).coeff e = 0 := by
              apply Polynomial.ext; intro a
              rw [coeff_sourceHasse2Ring]
              have : (basisParam (eCol.symm col)).coeff e = 0 := by
                simp [basisParam, MvPolynomial.coeff_monomial, Ne.symm heq]
              rw [this, Polynomial.coeff_zero, map_zero]
            exact MvPolynomial.mem_support_iff.mp he h0
      have hsum_mod :
          ∑ col : Fin BasisIdx.card, v col • mapSourceRing φ (outParam r (eCol.symm col)) =
            modPolySource (H_F ^ Lpole)
              (∑ col : Fin BasisIdx.card,
                v col • mapSourceRing φ (clearedFwd2 Dcap H_seed BL.num BL.den
                  (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))))) := by
        have hmod_sum : ∀ (S : Finset (Fin BasisIdx.card)) (f : Fin BasisIdx.card → TrueSource2 F),
            modPolySource (H_F ^ Lpole) (∑ x ∈ S, f x) = ∑ x ∈ S, modPolySource (H_F ^ Lpole) (f x) := by
          intro S f; induction S using Finset.induction_on with
          | empty => simp [modPolySource]
          | insert x S hx ih => rw [Finset.sum_insert hx, modPolySource_add _ hH_F_monic, ih, Finset.sum_insert hx]
        rw [hmod_sum]
        apply Finset.sum_congr rfl; intro col _
        rw [modPolySource_smul _ hH_F_monic]
        congr 1
        dsimp only [outParam]
        rw [map_modPolySource φ (H_seed ^ Lpole) hH_seed_monic, Polynomial.map_pow]
      set W_F : TrueSource2 F :=
        ∑ col : Fin BasisIdx.card,
          v col • mapSourceRing φ (clearedFwd2 Dcap H_seed BL.num BL.den
            (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))))
      have hW_jet : toJet W_F =
          MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) *
            forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F) := by
        have hsmul_toJet (c : F) (X0 : TrueSource2 F) : toJet (c • X0) = c • toJet X0 := by
          apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
          simp only [toJet, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
            MvPolynomial.coeff_smul, Polynomial.coeff_smul]
          rw [MvPolynomial.smul_eq_C_mul, map_mul, Algebra.smul_def]
          congr 1
        dsimp only [W_F, P_F]
        rw [map_sum, map_sum, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro col _
        rw [hsmul_toJet, hterm_jet, map_smul, map_smul, mul_smul_comm]
      rw [hsum_mod]
      have hdF_ne : seedEmbed φ BL.den ^ Dcap ≠ 0 :=
        pow_ne_zero Dcap (seedEmbed_ne_zero φ hden)
      constructor
      · intro hmod0
        have hdvd_W : (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole) :
            JetPolys2 (SeedFrac F)) ∣ toJet W_F := by
          have hcoeff : ∀ e, ((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole ∣ (toJet W_F).coeff e := by
            intro e
            have he0 : W_F.coeff e %ₘ (H_F ^ Lpole) = 0 := by
              have := congrArg (fun X0 : TrueSource2 F => X0.coeff e) hmod0
              rwa [coeff_modPolySource _ hH_F_monic, AddMonoidAlgebra.coeff_zero] at this
            have hd := (Polynomial.modByMonic_eq_zero_iff_dvd hH_F_monic).mp he0
            have hm := map_dvd (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))) hd
            simpa only [toJet, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, hH_jet] using hm
          let Hp := ((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole
          have hHp_monic : Hp.Monic := (((movingBlock_degree hlo D i).monic.map φ).map _).pow Lpole
          refine ⟨∑ e ∈ (toJet W_F).support, MvPolynomial.monomial e ((toJet W_F).coeff e /ₘ Hp), ?_⟩
          apply MvPolynomial.ext; intro e
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
          split_ifs with he
          · have hrem := (Polynomial.modByMonic_eq_zero_iff_dvd hHp_monic).mpr (hcoeff e)
            have hdiv := Polynomial.modByMonic_add_div ((toJet W_F).coeff e) Hp
            rw [hrem, zero_add] at hdiv; exact hdiv.symm
          · simp [show (toJet W_F).coeff e = 0 by simpa using he]
        rw [hW_jet] at hdvd_W
        obtain ⟨Q0, hQ0⟩ := hdvd_W
        refine ⟨MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) * Q0, ?_⟩
        have hmul := congrArg (fun X0 : JetPolys2 (SeedFrac F) =>
          MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) * X0) hQ0
        have hinv : (MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) : JetPolys2 (SeedFrac F)) *
            MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) = 1 := by
          rw [← map_mul MvPolynomial.C, ← map_mul Polynomial.C, inv_mul_cancel₀ hdF_ne, map_one, map_one]
        calc forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F)
            = 1 * forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F) := (one_mul _).symm
          _ = MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) *
                (MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) *
                  forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F)) := by
              rw [← mul_assoc, hinv]
          _ = MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) *
                (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole) * Q0) := hmul
          _ = _ := by ring
      · intro hdvd
        apply MvPolynomial.ext; intro e
        rw [coeff_modPolySource _ hH_F_monic, show (0 : TrueSource2 F).coeff e = 0 from by simp]
        apply Polynomial.map_injective (algebraMap (Seed F) (SeedFrac F))
          (IsFractionRing.injective (Seed F) (SeedFrac F))
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hH_F_monic, hH_jet]
        have hHp_monic : (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole).Monic :=
          (((movingBlock_degree hlo D i).monic.map φ).map _).pow Lpole
        apply (Polynomial.modByMonic_eq_zero_iff_dvd hHp_monic).mpr
        have hd2 : (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole) :
            JetPolys2 (SeedFrac F)) ∣ toJet W_F := by
          rw [hW_jet]; exact dvd_mul_of_dvd_right hdvd _
        obtain ⟨Q0, hQ0⟩ := hd2
        have hc := congrArg (fun X0 : JetPolys2 (SeedFrac F) => X0.coeff e) hQ0
        rw [MvPolynomial.coeff_C_mul] at hc
        change ((toJet W_F).coeff e) = _ at hc
        change _ ∣ (toJet W_F).coeff e
        rw [hc]; exact dvd_mul_right _ _
    constructor
    · intro h r hr; exact (hstep ⟨r, by omega⟩).mp (h ⟨r, by omega⟩)
    · intro h r; exact (hstep r).mpr (h r.1 (by omega))
  -- Step 1: Identify `SingleSeedSlice F i B (h * Lpole) Dcap w t u` with `Fin BasisIdx.card → F`!
  let toSlice (F : Type) [Field F] : (Fin BasisIdx.card → F) →ₗ[F] SingleSeedSlice F i B (h * Lpole) Dcap w t u :=
    { toFun := fun v => ⟨∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col), by
        refine Submodule.sum_mem _ fun col _ => Submodule.smul_mem _ _ ?_
        intro e a s hne
        have hx := (eCol.symm col).2
        simp only [BasisIdx, Finset.mem_product, mem_triSupportFinset, Finset.mem_range] at hx
        simp only [sourceCoeff2, basisField, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h1
        · subst h1
          rw [Polynomial.coeff_monomial, Finsupp.single_apply] at hne
          split_ifs at hne with h2
          · subst h2
            rw [MvPolynomial.coeff_monomial] at hne
            split_ifs at hne with h3
            · subst h3; exact ⟨hx.1, hx.2.1, by simp; omega, Finsupp.single_eq_of_ne hoth_ne⟩
            · exact (hne rfl).elim
          · simp at hne
        · simp at hne⟩
      map_add' := fun v1 v2 => by
        apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply Subtype.ext; simp [Finset.smul_sum, smul_smul] }
  have htoSlice_inj (F : Type) [Field F] : Function.Injective (toSlice F) := by
    intro v1 v2 hv
    funext col
    have hval := congrArg (fun P : SingleSeedSlice F i B (h * Lpole) Dcap w t u =>
      sourceCoeff2 P.1 (eCol.symm col).1.1 (eCol.symm col).1.2.1
        (Finsupp.single i (eCol.symm col).1.2.2)) hv
    have hcoeff (v : Fin BasisIdx.card → F) :
        sourceCoeff2 (toSlice F v).1 (eCol.symm col).1.1 (eCol.symm col).1.2.1
          (Finsupp.single i (eCol.symm col).1.2.2) = v col := by
      simp only [toSlice, LinearMap.coe_mk, AddHom.coe_mk, sourceCoeff2, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
      rw [Finset.sum_eq_single col]
      · simp [basisField]
      · intro col' _ hne
        by_cases h1 : (eCol.symm col').1.1 = (eCol.symm col).1.1
        · by_cases h2 : (eCol.symm col').1.2.1 = (eCol.symm col).1.2.1
          · have h3 : Finsupp.single i (eCol.symm col').1.2.2 ≠ Finsupp.single i (eCol.symm col).1.2.2 := by
              intro heq
              have h3' := congrArg (fun f : Exponent => f i) heq
              simp only [Finsupp.single_eq_same] at h3'
              exact hne (eCol.symm.injective (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3'))))
            simp [basisField, h1, h2, h3]
          · simp [basisField, h1, h2]
        · simp [basisField, h1]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hcoeff v1, hcoeff v2] at hval; exact hval
  have hBasis_card : BasisIdx.card = (B + 1) * (h * Lpole) * triCount Dcap w t u := by
    simp only [BasisIdx, Finset.card_product, card_triSupportFinset, Finset.card_range]; ring
  have htoSlice_bij (F : Type) [Field F] : Function.Bijective (toSlice F) := by
    haveI : Module.Finite F (SingleSeedSlice F i B (h * Lpole) Dcap w t u) :=
      (singleSeedSlice_finite_and_finrank F i B (h * Lpole) Dcap w t u).1
    refine ⟨htoSlice_inj F, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (htoSlice_inj F), Module.finrank_fin_fun,
      (singleSeedSlice_finite_and_finrank F i B (h * Lpole) Dcap w t u).2, hBasis_card]
  -- Step 2: At `specialPoint : Parameter →+* L`, `ker (M.map specialPoint)` embeds into `SingleSeedSlice L ⊓ singleBlockPoleSpace`!
  have hspec_ker : Module.finrank L (LinearMap.ker (M.map specialPoint).mulVecLin) ≤
      Module.finrank L (SingleSeedSlice L i B (h * Lpole) Dcap w t u ⊓
        singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) := by
    haveI : Module.Finite L (SingleSeedSlice L i B (h * Lpole) Dcap w t u) :=
      (singleSeedSlice_finite_and_finrank L i B (h * Lpole) Dcap w t u).1
    haveI : Module.Finite L (SingleSeedSlice L i B (h * Lpole) Dcap w t u ⊓
        singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    let incl : LinearMap.ker (M.map specialPoint).mulVecLin →ₗ[L]
        (SingleSeedSlice L i B (h * Lpole) Dcap w t u ⊓
          singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
      { toFun := fun v => ⟨(toSlice L v.1).1, (toSlice L v.1).2, fun r hr => by
          have hv := (hker_iff L specialPoint BL.specialDen v.1).mp (LinearMap.mem_ker.mp v.2) r hr
          rw [movingBlock_spec, BL.specialLift, ← sourceHasse2_eq_gen] at hv
          exact hv⟩
        map_add' := fun x y => by
          apply Subtype.ext
          change (toSlice L (x.1 + y.1)).1 = (toSlice L x.1).1 + (toSlice L y.1).1
          rw [map_add]; rfl
        map_smul' := fun c x => by
          apply Subtype.ext
          change (toSlice L (c • x.1)).1 = c • (toSlice L x.1).1
          rw [map_smul]; rfl }
    have hinj : Function.Injective incl := fun x y hxy =>
      Subtype.ext (htoSlice_inj L (Subtype.ext (congrArg
        (fun z : (SingleSeedSlice L i B (h * Lpole) Dcap w t u ⊓
          singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) => (z : Source2)) hxy)))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  -- Step 3: At `genericPoint : Parameter →+* GenericField`, CRT onto `h` simple poles gives lower bound on `ker (M.map genericPoint)`!
  have hgen_ker : h * K_low ≤
      Module.finrank GenericField (LinearMap.ker (M.map genericPoint).mulVecLin) := by
    obtain ⟨α, hα_inj, hα_prod, hα_root⟩ := genericBlock_splits_simple hlo hhi D i
    -- CRT linear map `SingleSeedSlice GenericField ... (h * Lpole) → (Fin h → SingleSeedSlice GenericField ... Lpole)`!
    let crtMap : SingleSeedSlice GenericField i B (h * Lpole) Dcap w t u →ₗ[GenericField]
        (Fin h → SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
      LinearMap.pi fun t_idx =>
        { toFun := fun P => ⟨modXGen Lpole (shiftXGen (α t_idx) P.1), fun e a s hnz => by
            simp only [sourceCoeff2, coeff_modXGen] at hnz
            split_ifs at hnz with hlt
            · -- Check `e`, `s` preserved by `shiftXGen`!
              have hne_coeff : (((shiftXGen (α t_idx) P.1).coeff e).coeff a).coeff s ≠ 0 := hnz
              have hP_supp : TriSupport Dcap w t u e ∧ s i ≤ B ∧ s (otherBlock i) = 0 := by
                have hP_e : ∃ b, sourceCoeff2 P.1 e b s ≠ 0 := by
                  by_contra h0; push Not at h0
                  apply hne_coeff
                  have hzero : ((Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)).coeff a).coeff s = 0 := by
                    rw [(P.1.coeff e).as_sum_support, map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
                    apply Finset.sum_eq_zero; intro b _
                    have hmon : Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b ((P.1.coeff e).coeff b)) =
                        Polynomial.C ((P.1.coeff e).coeff b) * (Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx))) ^ b := by
                      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                        map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                        Polynomial.taylor_C, Polynomial.taylor_X]
                    rw [hmon, Polynomial.coeff_C_mul]
                    have hc_const : ∃ c0 : GenericField,
                        (((Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx) : Seed GenericField)) ^ b).coeff a) =
                          MvPolynomial.C c0 := by
                      rw [add_pow, Polynomial.finsetSum_coeff]
                      by_cases hab : a ≤ b
                      · refine ⟨(b.choose a : GenericField) * (α t_idx) ^ (b - a), ?_⟩
                        rw [Finset.sum_eq_single a]
                        · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                            Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                            ← map_pow MvPolynomial.C, ← MvPolynomial.C_eq_natCast, ← map_mul MvPolynomial.C]; ring_nf
                        · intro j _ hja
                          rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                            Polynomial.coeff_X_pow_mul']
                          split_ifs with hja'
                          · rw [Polynomial.coeff_C, if_neg (by omega)]
                          · rfl
                        · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                      · refine ⟨0, ?_⟩
                        rw [map_zero]; apply Finset.sum_eq_zero; intro j hj
                        rw [Finset.mem_range] at hj
                        rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                          Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
                    obtain ⟨c0, hc0⟩ := hc_const
                    rw [hc0, mul_comm, MvPolynomial.coeff_C_mul, show ((P.1.coeff e).coeff b).coeff s = 0 from h0 b, mul_zero]
                  exact hzero
                obtain ⟨b, hb⟩ := hP_e
                have hp := P.2 e b s hb
                exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
              exact ⟨hP_supp.1, hlt, hP_supp.2.1, hP_supp.2.2⟩
            · simp at hnz⟩
          map_add' := fun P Q => by apply Subtype.ext; simp [map_add]
          map_smul' := fun c P => by apply Subtype.ext; simp [map_smul] }
    -- Prove `crtMap` is injective (hence bijective by equal finrank)!
    have hcrt_inj : Function.Injective crtMap := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      apply Subtype.ext
      apply MvPolynomial.ext; intro e
      apply Polynomial.ext; intro a
      apply MvPolynomial.ext; intro s
      change sourceCoeff2 P.1 e a s = 0
      -- Define univariate polynomial `f : Polynomial GenericField` extracting `(e, s)` slice of `P.1`!
      let f : Polynomial GenericField := (P.1.coeff e).map (MvPolynomial.eval₂Hom (RingHom.id GenericField) fun _ => 0)
      -- Even simpler: directly extract coefficient `s` of each `Seed GenericField` coeff of `P.1.coeff e`!
      let coeffS : Polynomial (Seed GenericField) →ₗ[GenericField] Polynomial GenericField :=
        { toFun := fun q => ∑ b ∈ q.support, Polynomial.monomial b ((q.coeff b).coeff s)
          map_add' := fun q1 q2 => by
            apply Polynomial.ext; intro b
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Polynomial.coeff_add]
            rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
            by_cases h1 : b ∈ q1.support <;> by_cases h2 : b ∈ q2.support <;> by_cases h12 : b ∈ (q1 + q2).support <;>
              simp_all [Polynomial.notMem_support_iff]
            have h0 := congrArg (fun p : Seed GenericField => p.coeff s) h12
            simpa [MvPolynomial.coeff_add] using h0.symm
          map_smul' := fun c q => by
            apply Polynomial.ext; intro b
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
              Polynomial.coeff_smul, RingHom.id_apply, smul_eq_mul]
            rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
            by_cases h1 : b ∈ q.support <;> by_cases h2 : b ∈ (c • q).support <;>
              simp_all [Polynomial.notMem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] }
      have hcoeffS_coeff (q : Polynomial (Seed GenericField)) (b : ℕ) :
          (coeffS q).coeff b = (q.coeff b).coeff s := by
        simp only [coeffS, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
        split_ifs with hb
        · rfl
        · rw [Polynomial.notMem_support_iff.mp hb]; simp
      set q0 : Polynomial GenericField := coeffS (P.1.coeff e)
      -- `q0` has `natDegree < h * Lpole` (or `q0 = 0`)!
      have hq0_deg : ∀ b, h * Lpole ≤ b → q0.coeff b = 0 := by
        intro b hb
        rw [hcoeffS_coeff]
        by_contra hnz
        exact not_lt_of_ge hb (P.2 e b s hnz).2.1
      -- For every `t_idx : Fin h`, `(X - C (α t_idx))^Lpole ∣ q0`!
      have hdvd_each : ∀ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole ∣ q0 := by
        intro t_idx
        have ht0 := congrFun hP t_idx
        have hmod0 : modXGen Lpole (shiftXGen (α t_idx) P.1) = 0 := congrArg Subtype.val ht0
        have htay_q0 : ∀ k < Lpole, (Polynomial.taylor (α t_idx) q0).coeff k = 0 := by
          intro k hk
          have hck := congrArg (fun X0 : TrueSource2 GenericField => ((X0.coeff e).coeff k).coeff s) hmod0
          simp only [coeff_modXGen, if_pos hk] at hck
          have h00 : (((0 : TrueSource2 GenericField).coeff e).coeff k).coeff s = 0 := by simp
          rw [h00] at hck
          -- Show `(Polynomial.taylor (α t_idx) q0).coeff k = (((shiftXGen (α t_idx) P.1).coeff e).coeff k).coeff s`!
          have heq : (Polynomial.taylor (α t_idx) q0).coeff k =
              ((Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)).coeff k).coeff s := by
            have hcoeffS_tay : coeffS (Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)) =
                Polynomial.taylor (α t_idx) q0 := by
              -- Both are `GenericField`-linear in `P.1.coeff e`; check on `Polynomial.monomial b v`!
              have hmon (b : ℕ) (v : Seed GenericField) :
                  coeffS (Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b v)) =
                    Polynomial.taylor (α t_idx) (coeffS (Polynomial.monomial b v)) := by
                apply Polynomial.ext; intro j
                rw [hcoeffS_coeff]
                have hm1 : Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b v) =
                    Polynomial.C v * (Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx))) ^ b := by
                  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                    map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                    Polynomial.taylor_C, Polynomial.taylor_X]
                have hm2 : coeffS (Polynomial.monomial b v) = Polynomial.monomial b (v.coeff s) := by
                  apply Polynomial.ext; intro l
                  rw [hcoeffS_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
                  by_cases hbl : b = l <;> simp [hbl]
                have hm3 : Polynomial.taylor (α t_idx) (Polynomial.monomial b (v.coeff s)) =
                    Polynomial.C (v.coeff s) * (Polynomial.X + Polynomial.C (α t_idx)) ^ b := by
                  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                    map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                    Polynomial.taylor_C, Polynomial.taylor_X]
                rw [hm1, hm2, hm3, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                  add_pow, add_pow, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
                by_cases hjb : j ≤ b
                · rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
                  · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                      ← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                      ← map_pow MvPolynomial.C, ← MvPolynomial.C_eq_natCast, ← map_mul MvPolynomial.C,
                      mul_comm v, MvPolynomial.coeff_C_mul]; ring
                  · intro l _ hlj
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul']
                    split_ifs <;> [rw [Polynomial.coeff_C, if_neg (by omega)]; rfl]
                  · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                  · intro l _ hlj
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul']
                    split_ifs <;> [rw [Polynomial.coeff_C, if_neg (by omega)]; rfl]
                  · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
                  · simp
                  · intro l hl; rw [Finset.mem_range] at hl
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
                  · intro l hl; rw [Finset.mem_range] at hl
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
              conv_lhs => rw [(P.1.coeff e).as_sum_support, map_sum, map_sum]
              conv_rhs => rw [show q0 = coeffS (P.1.coeff e) from rfl, (P.1.coeff e).as_sum_support, map_sum, map_sum]
              exact Finset.sum_congr rfl fun b _ => hmon b _
            rw [← hcoeffS_tay, hcoeffS_coeff]
          rw [heq]; exact hck
        have hdvd_X : Polynomial.X ^ Lpole ∣ Polynomial.taylor (α t_idx) q0 := by
          rw [Polynomial.X_pow_dvd_iff]; exact htay_q0
        have h1 := map_dvd (Polynomial.taylorAlgHom (R := GenericField) (-(α t_idx))).toRingHom hdvd_X
        simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.taylorAlgHom_apply,
          map_pow, Polynomial.taylor_X, map_neg, sub_eq_add_neg, Polynomial.taylor_taylor,
          neg_add_cancel, Polynomial.taylor_zero] using h1
      -- Product of pairwise coprime `(X - C (α t))^Lpole` divides `q0`!
      have hdvd_prod : (∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole) ∣ q0 := by
        apply Finset.prod_dvd_of_coprime
        · intro t1 _ t2 _ hne
          apply IsCoprime.pow
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (hα_inj h))))
        · intro t_idx _; exact hdvd_each t_idx
      have hpow_prod : ∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole =
          (∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx))) ^ Lpole := Finset.prod_pow _ _ _
      rw [hpow_prod, ← hα_prod] at hdvd_prod
      have hq0_zero : q0 = 0 := by
        by_contra hqne
        have hdeg_le : ((genericBlock D i) ^ Lpole).natDegree ≤ q0.natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd_prod hqne
        have hdeg_H : ((genericBlock D i) ^ Lpole).natDegree = h * Lpole := by
          rw [Polynomial.natDegree_pow, ((movingBlock_degree hlo D i).monic.natDegree_map _).trans
            (movingBlock_degree hlo D i).natDegree_eq, mul_comm]
        have hlt : q0.natDegree < h * Lpole := by
          by_contra hge; push Not at hge
          exact Polynomial.leadingCoeff_ne_zero.mpr hqne (hq0_deg q0.natDegree hge)
        omega
      have hc := congrArg (fun f : Polynomial GenericField => f.coeff a) hq0_zero
      rwa [hcoeffS_coeff, Polynomial.coeff_zero] at hc
    -- `crtMap` is bijective!
    have hcrt_bij : Function.Bijective crtMap := by
      haveI : Module.Finite GenericField (SingleSeedSlice GenericField i B (h * Lpole) Dcap w t u) :=
        (singleSeedSlice_finite_and_finrank GenericField i B (h * Lpole) Dcap w t u).1
      haveI : Module.Finite GenericField (SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
        (singleSeedSlice_finite_and_finrank GenericField i B Lpole Dcap w t u).1
      apply linearEquiv_finrank_eq_of_injective crtMap hcrt_inj
      rw [(singleSeedSlice_finite_and_finrank GenericField i B (h * Lpole) Dcap w t u).2,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, (singleSeedSlice_finite_and_finrank GenericField i B Lpole Dcap w t u).2]
      ring
    -- Define the product of simple-pole kernels `K_prod ≤ (Fin h → SingleSeedSlice GenericField ... Lpole)`!
    let K_at (t_idx : Fin h) : Submodule GenericField (SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
      SimplePoleKer GenericField i B Lpole Dcap w t u g
        (-((D.offset i).map constGeneric).eval (α t_idx))
        (((D.constant i).map constGeneric).eval (α t_idx))
        (((D.slope i).map constGeneric).eval (α t_idx))
    let K_prod : Submodule GenericField (Fin h → SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
      Submodule.pi Set.univ fun t_idx => K_at t_idx
    -- Pull `K_prod` back via `crtEquiv.symm` and `toSliceEquiv.symm` into `ker (M.map genericPoint)`!
    let crtEquiv := LinearEquiv.ofBijective crtMap hcrt_bij
    let sliceEquiv := LinearEquiv.ofBijective (toSlice GenericField) (htoSlice_bij GenericField)
    let K_pre : Submodule GenericField (Fin BasisIdx.card → GenericField) :=
      K_prod.comap (crtEquiv.toLinearMap.comp sliceEquiv.toLinearMap)
    have hK_le : K_pre ≤ LinearMap.ker (M.map genericPoint).mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, hker_iff GenericField genericPoint (generic_den BL.specialDen) v]
      intro r hr
      set P_F := (toSlice GenericField v).1
      -- Show `(X - C (inc (α t_idx)))^Lpole` divides `forward2Gen (genericBlock D i) lift_g (sourceHasse2Gen i r P_F)` for each `t_idx`!
      have hdvd_t (t_idx : Fin h) :
          (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap GenericField (SeedFrac GenericField) (α t_idx))) ^ Lpole :
              Polynomial (SeedFrac GenericField)) : JetPolys2 (SeedFrac GenericField)) ∣
            forward2Gen (genericBlock D i) (liftAt genericPoint BL.num BL.den) (sourceHasse2Gen i r P_F) := by
        have hker_mod := hv t_idx (Set.mem_univ _) r hr
        -- `hker_mod : C (X^Lpole) ∣ forward2Gen X (C res_t) (sourceHasse2Gen i r (modXGen Lpole (shiftXGen (α t_idx) P_F)))`
        have hker_full : (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (SeedFrac GenericField)) :
              JetPolys2 (SeedFrac GenericField)) ∣
            forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (shiftXGen (α t_idx) (sourceHasse2Gen i r P_F)) := by
          rw [shiftXGen_sourceHasse2Gen]
          have hsub := dvd_sub_modXGen Lpole (shiftXGen (α t_idx) P_F)
          -- `sourceHasse2Gen i r` preserves divisibility by `C (X^Lpole)`!
          have hsub_hasse : (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed GenericField)) :
                TrueSource2 GenericField) ∣
              (sourceHasse2Gen i r (shiftXGen (α t_idx) P_F) -
                sourceHasse2Gen i r (modXGen Lpole (shiftXGen (α t_idx) P_F))) := by
            rw [← map_sub]
            obtain ⟨W0, hW0⟩ := hsub
            refine ⟨sourceHasse2Gen i r W0, ?_⟩
            apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
            rw [coeff_sourceHasse2Gen, hW0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
              Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
            split_ifs
            · rw [coeff_sourceHasse2Gen]
            · rw [map_zero]
          have hsub_fwd := map_dvd (forward2Gen Polynomial.X
            (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
              (((D.constant i).map constGeneric).eval (α t_idx))
              (((D.slope i).map constGeneric).eval (α t_idx))))).toRingHom hsub_hasse
          have hC_X : forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed GenericField))) =
              MvPolynomial.C (Polynomial.X ^ Lpole) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _
            rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom,
              Polynomial.map_pow, Polynomial.map_X]
          change forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed GenericField))) ∣
            forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (sourceHasse2Gen i r (shiftXGen (α t_idx) P_F) -
                sourceHasse2Gen i r (modXGen Lpole (shiftXGen (α t_idx) P_F))) at hsub_fwd
          rw [hC_X, map_sub] at hsub_fwd
          have hcrt_val : ((crtEquiv.toLinearMap.comp sliceEquiv.toLinearMap) v t_idx).1 =
              modXGen Lpole (shiftXGen (α t_idx) P_F) := rfl
          rw [hcrt_val] at hker_mod
          have hadd := dvd_add hsub_fwd hker_mod
          simpa [sub_add_cancel] using hadd
        exact forward2Gen_factor_shift (α t_idx) Lpole (genericBlock D i)
          (liftAt genericPoint BL.num BL.den)
          (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
            (((D.constant i).map constGeneric).eval (α t_idx))
            (((D.slope i).map constGeneric).eval (α t_idx)))
          (hα_root t_idx)
          (generic_centre_single hlo D Crt i (α t_idx) (hα_root t_idx)
            (constant_eval_ne_zero hlo D i (hα_root t_idx)))
          (sourceHasse2Gen i r P_F) hker_full
      -- Combine pairwise coprime factors `(X - C (inc (α t_idx)))^Lpole` into `(genericBlock D i).map inc ^ Lpole`!
      have hprod_map : ((genericBlock D i).map (algebraMap GenericField (SeedFrac GenericField))) ^ Lpole =
          ∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (algebraMap GenericField (SeedFrac GenericField) (α t_idx))) ^ Lpole := by
        rw [hα_prod, Polynomial.map_prod, ← Finset.prod_pow]
        apply Finset.prod_congr rfl; intro t_idx _
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change (MvPolynomial.C (((genericBlock D i).map (algebraMap GenericField (SeedFrac GenericField))) ^ Lpole)) ∣ _
      rw [hprod_map, map_prod]
      apply Finset.prod_dvd_of_coprime
      · intro t1 _ t2 _ hne
        have hne' : algebraMap GenericField (SeedFrac GenericField) (α t1) ≠
            algebraMap GenericField (SeedFrac GenericField) (α t2) :=
          fun h => hne (hα_inj ((algebraMap GenericField (SeedFrac GenericField)).injective h))
        exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne'))).pow.map MvPolynomial.C
      · intro t_idx _; exact hdvd_t t_idx
    -- Lower bound `finrank K_pre = finrank K_prod = ∑ t, finrank (K_at t)`!
    haveI : Module.Finite GenericField (SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
      (singleSeedSlice_finite_and_finrank GenericField i B Lpole Dcap w t u).1
    haveI : Module.Finite GenericField (Fin h → SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
      Module.Finite.pi
    have hK_dim : Module.finrank GenericField K_pre = Module.finrank GenericField K_prod := by
      let eAll := sliceEquiv.trans crtEquiv
      let eqvPre : K_pre ≃ₗ[GenericField] K_prod :=
        { toFun := fun x => ⟨eAll x.1, x.2⟩
          invFun := fun y => ⟨eAll.symm y.1, by
            change eAll (eAll.symm y.1) ∈ K_prod
            simpa using y.2⟩
          left_inv := fun x => Subtype.ext (eAll.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eAll.apply_symm_apply y.1)
          map_add' := fun x y => Subtype.ext (map_add eAll x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul eAll c x.1) }
      exact eqvPre.finrank_eq
    have hKprod_dim : Module.finrank GenericField K_prod =
        ∑ t_idx : Fin h, Module.finrank GenericField (K_at t_idx) := by
      let eqv : K_prod ≃ₗ[GenericField] (∀ t_idx : Fin h, K_at t_idx) :=
        { toFun := fun x t_idx => ⟨x.1 t_idx, x.2 t_idx (Set.mem_univ _)⟩
          invFun := fun f => ⟨fun t_idx => (f t_idx).1, fun t_idx _ => (f t_idx).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have : ∀ t_idx : Fin h, Module.Finite GenericField (K_at t_idx) := fun t_idx =>
        Module.Finite.of_injective (K_at t_idx).subtype Subtype.val_injective
      rw [eqv.finrank_eq, Module.finrank_pi_fintype]
    have hsum_ge : h * K_low ≤
        ∑ t_idx : Fin h, Module.finrank GenericField (K_at t_idx) := by
      calc h * K_low
          = ∑ _t_idx : Fin h, K_low := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ t_idx : Fin h, Module.finrank GenericField (K_at t_idx) :=
            Finset.sum_le_sum fun t_idx _ =>
              hK _ _ _ (constant_eval_ne_zero hlo D i (hα_root t_idx))
    have hle_ker : Module.finrank GenericField K_pre ≤
        Module.finrank GenericField (LinearMap.ker (M.map genericPoint).mulVecLin) :=
      Submodule.finrank_mono hK_le
    omega
  -- Step 4: Combine via `K1_14_1_7.specialization_rank_le M` and rank-nullity!
  have hrank_le : (M.map specialPoint).rank ≤ (M.map genericPoint).rank :=
    K1_14_1_7.specialization_rank_le M
  have hspec_rn := finrank_ker_add_rank_matrix (M.map specialPoint)
  have hgen_rn := finrank_ker_add_rank_matrix (M.map genericPoint)
  have hslice_dim := (singleSeedSlice_finite_and_finrank L i B (h * Lpole) Dcap w t u).2
  have hle_sub : K_low ≤ (B + 1) * Lpole * triCount Dcap w t u := by
    have h1 : h * K_low ≤ h * ((B + 1) * Lpole * triCount Dcap w t u) := by
      have : BasisIdx.card = h * ((B + 1) * Lpole * triCount Dcap w t u) := by rw [hBasis_card]; ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 hlo
  have hmul_sub : h * ((B + 1) * Lpole * triCount Dcap w t u - K_low) =
      BasisIdx.card - h * K_low := by
    rw [Nat.mul_sub, hBasis_card]; congr 1; ring
  omega

set_option maxSynthPendingDepth 16 in
/-- **Coalescing Single-Slice Pole Codimension Bound (`singleSlice_pole_codim_le`):**
Inside `SingleSeedSlice L i B (h * Lpole) Dcap w t u`, imposing `singleBlockPoleSpace Crt i Lpole g`
drops `L`-dimension by at most `h * ((B + 1) * Lpole * triCount - ((B + 1) * pluckerU - pluckerG))`. -/
theorem singleSlice_pole_codim_le
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : PoleData h) (Crt : CRTLift D)
    (i : Fin 2) (B Lpole Dcap w t u g : ℕ) :
    Module.finrank L (SingleSeedSlice L i B (h * Lpole) Dcap w t u) ≤
      h * ((B + 1) * Lpole * triCount Dcap w t u -
        ((B + 1) * pluckerU Dcap w t u Lpole g - pluckerG Dcap w t u Lpole g)) +
      Module.finrank L
        (SingleSeedSlice L i B (h * Lpole) Dcap w t u ⊓
          singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
  singleSlice_pole_codim_le_of_simple hlo hhi D Crt i B Lpole Dcap w t u g
    ((B + 1) * pluckerU Dcap w t u Lpole g - pluckerG Dcap w t u Lpole g)
    (fun a b c' hb => simple_pole_kernel_finrank_ge GenericField i B Lpole Dcap w t u g a b c' hb)

/-! ### 3. Global Single-Block Pole Codimension, Ambient Dimension, Donor Existence, and Vanishing -/

set_option maxSynthPendingDepth 16 in
theorem singleBlockPole_codim_le_of_simple
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : PoleData h) (Crt : CRTLift D)
    (i : Fin 2) (Lpole Dcap w t u g A₀ A₁ : ℕ)
    {U : Submodule L Source2} [Module.Finite L U]
    (hU : U ≤ TriRectAmbient Dcap w t u A₀ A₁)
    (z : ℕ)
    (lower : ∀ a b c' : GenericField, b ≠ 0 → z ≤ Module.finrank GenericField
      (SimplePoleKer GenericField i (if i = 0 then A₀ else A₁) Lpole Dcap w t u g a b c')) :
    let A_act := if i = 0 then A₀ else A₁
    let A_oth := if i = 0 then A₁ else A₀
    Module.finrank L U ≤
      (A_oth + 1) * h * ((A_act + 1) * Lpole * triCount Dcap w t u -
        z) +
      Module.finrank L (U ⊓ singleBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) := by
  classical
  dsimp only
  set A_act := if i = 0 then A₀ else A₁
  set A_oth := if i = 0 then A₁ else A₀
  have hrect_bounds (s : Exponent) (hs : RectParam A₀ A₁ s) : s i ≤ A_act ∧ s (otherBlock i) ≤ A_oth := by
    fin_cases i
    · simpa [A_act, A_oth, otherBlock, RectParam] using hs
    · simp only [A_act, A_oth, otherBlock, RectParam] at hs ⊢; exact ⟨hs.2, hs.1⟩
  let H_pow : Polynomial SeedPoly := ((D.block i).map MvPolynomial.C) ^ Lpole
  have hH_pow_monic : H_pow.Monic := ((D.monic i).map MvPolynomial.C).pow Lpole
  have hH_pow_deg : H_pow.natDegree = h * Lpole := by
    rw [Polynomial.natDegree_pow, ((D.monic i).natDegree_map MvPolynomial.C).trans (D.degree i), mul_comm]
  let Slice := SingleSeedSlice L i A_act (h * Lpole) Dcap w t u
  let KerSlice : Submodule L Slice :=
    (Slice ⊓ singleBlockPoleSpace Crt i Lpole g : Submodule L Source2).comap Slice.subtype
  -- For each `m : Fin (A_oth + 1)`, map `U` into `Slice ⧸ KerSlice` via `modPolySource H_pow ∘ otherSlice i m`!
  let sliceMap (m : Fin (A_oth + 1)) : U →ₗ[L] Slice :=
    { toFun := fun P => ⟨modPolySource H_pow (otherSlice i m.1 P.1), fun e a s hnz => by
        rw [sourceCoeff2, coeff_modPolySource H_pow hH_pow_monic] at hnz
        have ha : a < h * Lpole := by
          by_contra hge; push Not at hge
          apply hnz
          have hlt := Polynomial.degree_modByMonic_lt ((otherSlice i m.1 P.1).coeff e) hH_pow_monic
          have h0 : ((otherSlice i m.1 P.1).coeff e %ₘ H_pow).coeff a = 0 := by
            by_cases hm0 : (otherSlice i m.1 P.1).coeff e %ₘ H_pow = 0
            · simp [hm0]
            · apply Polynomial.coeff_eq_zero_of_natDegree_lt
              rw [Polynomial.degree_eq_natDegree hm0, Polynomial.degree_eq_natDegree hH_pow_monic.ne_zero,
                hH_pow_deg] at hlt
              have hlt' : ((otherSlice i m.1 P.1).coeff e %ₘ H_pow).natDegree < h * Lpole := by
                exact_mod_cast hlt
              omega
          rw [h0, MvPolynomial.coeff_zero]; rfl
        -- Also check `e` and `s` are supported inside `TriSupport`, `s i ≤ A_act`, `s (otherBlock i) = 0`!
        have hP_e : TriSupport Dcap w t u e := by
          by_contra hnot
          apply hnz
          have he0 : (otherSlice i m.1 P.1).coeff e = 0 := by
            apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro u0
            change coeffAt2 (otherSlice i m.1 P.1) e b u0 = 0
            rw [coeffAt2_otherSlice]
            split_ifs
            · exact hU P.2 e b _ (fun hc => hnot hc.1)
            · rfl
          rw [he0, Polynomial.zero_modByMonic, Polynomial.coeff_zero, MvPolynomial.coeff_zero]; rfl
        have hs_ok : s i ≤ A_act ∧ s (otherBlock i) = 0 := by
          -- Every coeff of `H_pow` is a scalar `MvPolynomial.C _`, so `%ₘ H_pow` preserves the `SeedPoly`-coeff subspace!
          by_contra hnot
          apply hnz
          have hzero_coeff (q : Polynomial SeedPoly) (hq : ∀ b, (q.coeff b).coeff s = 0) :
              ((q %ₘ H_pow).coeff a).coeff s = 0 := by
            -- `q %ₘ H_pow = q - H_pow * (q /ₘ H_pow)`: induct on `q.natDegree` or apply `coeffS`!
            let evS : Polynomial SeedPoly →ₗ[L] Polynomial L :=
              { toFun := fun r => ∑ b ∈ r.support, Polynomial.monomial b ((r.coeff b).coeff s)
                map_add' := fun r1 r2 => by
                  apply Polynomial.ext; intro b
                  have hterm (r : Polynomial SeedPoly) :
                      (∑ x ∈ r.support, Polynomial.monomial x ((r.coeff x).coeff s)).coeff b = (r.coeff b).coeff s := by
                    rw [Polynomial.finsetSum_coeff]
                    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
                    rw [Finset.sum_ite_eq']
                    split_ifs with hb
                    · rfl
                    · rw [Polynomial.notMem_support_iff.mp hb, show (0 : SeedPoly).coeff s = 0 from by simp]
                  rw [Polynomial.coeff_add, hterm (r1 + r2), hterm r1, hterm r2,
                    Polynomial.coeff_add, MvPolynomial.coeff_add]
                map_smul' := fun c r => by
                  apply Polynomial.ext; intro b
                  have hterm (q0 : Polynomial SeedPoly) :
                      (∑ x ∈ q0.support, Polynomial.monomial x ((q0.coeff x).coeff s)).coeff b = (q0.coeff b).coeff s := by
                    rw [Polynomial.finsetSum_coeff]
                    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
                    rw [Finset.sum_ite_eq']
                    split_ifs with hb
                    · rfl
                    · rw [Polynomial.notMem_support_iff.mp hb, show (0 : SeedPoly).coeff s = 0 from by simp]
                  rw [RingHom.id_apply, Polynomial.coeff_smul, hterm (c • r), hterm r,
                    Polynomial.coeff_smul, MvPolynomial.coeff_smul] }
            have hevS_coeff (r : Polynomial SeedPoly) (b : ℕ) : (evS r).coeff b = (r.coeff b).coeff s := by
              simp only [evS, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
                Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
              split_ifs with hb
              · rfl
              · rw [Polynomial.notMem_support_iff.mp hb, MvPolynomial.coeff_zero]; rfl
            have hevS_mul (pL : Polynomial L) (r : Polynomial SeedPoly) :
                evS (pL.map MvPolynomial.C * r) = pL * evS r := by
              apply Polynomial.ext; intro b
              rw [hevS_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, MvPolynomial.coeff_sum]
              apply Finset.sum_congr rfl; rintro ⟨b1, b2⟩ _
              rw [Polynomial.coeff_map, MvPolynomial.coeff_C_mul, hevS_coeff]
            have hdiv := Polynomial.modByMonic_add_div q H_pow
            have hev_div := congrArg evS hdiv
            have hH_eq : H_pow = (D.block i ^ Lpole).map MvPolynomial.C := by
              simp [H_pow, Polynomial.map_pow]
            have hmul_div : evS (H_pow * (q /ₘ H_pow)) = D.block i ^ Lpole * evS (q /ₘ H_pow) := by
              rw [hH_eq, hevS_mul]
            rw [map_add, hmul_div] at hev_div
            have hq0 : evS q = 0 := by apply Polynomial.ext; intro b; rw [hevS_coeff, hq b, Polynomial.coeff_zero]
            rw [hq0] at hev_div
            have hdvd : D.block i ^ Lpole ∣ evS (q %ₘ H_pow) :=
              ⟨-(evS (q /ₘ H_pow)), by linear_combination hev_div⟩
            have hdeg_lt : (evS (q %ₘ H_pow)).degree < (D.block i ^ Lpole).degree := by
              by_cases hz : evS (q %ₘ H_pow) = 0
              · rw [hz, Polynomial.degree_zero,
                  Polynomial.degree_eq_natDegree (pow_ne_zero _ (D.monic i).ne_zero)]
                exact WithBot.bot_lt_coe _
              · rw [Polynomial.degree_eq_natDegree hz,
                  Polynomial.degree_eq_natDegree (pow_ne_zero _ (D.monic i).ne_zero),
                  Polynomial.natDegree_pow, D.degree i]
                have hlt' : (evS (q %ₘ H_pow)).natDegree < h * Lpole := by
                  by_contra hge; push Not at hge
                  have hlc := Polynomial.leadingCoeff_ne_zero.mpr hz
                  rw [Polynomial.leadingCoeff, hevS_coeff] at hlc
                  have hltm := Polynomial.degree_modByMonic_lt q hH_pow_monic
                  by_cases hm0 : q %ₘ H_pow = 0
                  · simp [hm0] at hlc
                  · rw [Polynomial.degree_eq_natDegree hm0,
                      Polynomial.degree_eq_natDegree hH_pow_monic.ne_zero, hH_pow_deg] at hltm
                    have hlt_nat : (q %ₘ H_pow).natDegree < h * Lpole := by exact_mod_cast hltm
                    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), MvPolynomial.coeff_zero] at hlc
                    exact hlc rfl
                have hcomm : h * Lpole = Lpole * h := mul_comm _ _
                exact_mod_cast (by omega : (evS (q %ₘ H_pow)).natDegree < Lpole * h)
            have hrem0 : evS (q %ₘ H_pow) = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt
            simpa [hevS_coeff] using congrArg (fun r : Polynomial L => r.coeff a) hrem0
          apply hzero_coeff
          intro b
          change coeffAt2 (otherSlice i m.1 P.1) e b s = 0
          rw [coeffAt2_otherSlice]
          split_ifs with hs0
          · apply hU P.2 e b (s + Finsupp.single (otherBlock i) m.1)
            intro hc
            have hbd := hrect_bounds _ hc.2
            have hsi : (s + Finsupp.single (otherBlock i) m.1) i = s i := by
              have hne : i ≠ otherBlock i := by fin_cases i <;> decide
              simp [Finsupp.single_eq_of_ne hne]
            rw [hsi] at hbd
            exact hnot ⟨hbd.1, hs0⟩
          · rfl
        exact ⟨hP_e, ha, hs_ok.1, hs_ok.2⟩⟩
      map_add' := fun P Q => by
        apply Subtype.ext
        change modPolySource H_pow (otherSlice i m.1 (P.1 + Q.1)) =
          modPolySource H_pow (otherSlice i m.1 P.1) + modPolySource H_pow (otherSlice i m.1 Q.1)
        rw [map_add, modPolySource_add _ hH_pow_monic]
      map_smul' := fun c P => by
        apply Subtype.ext
        change modPolySource H_pow (otherSlice i m.1 (c • P.1)) =
          c • modPolySource H_pow (otherSlice i m.1 P.1)
        rw [map_smul, modPolySource_smul _ hH_pow_monic] }
  let Φ : U →ₗ[L] (Fin (A_oth + 1) → Slice ⧸ KerSlice) :=
    LinearMap.pi fun m => KerSlice.mkQ.comp (sliceMap m)
  -- `ker Φ` embeds into `U ⊓ singleBlockPoleSliceSpace Crt i Lpole g`!
  have hker_le : Module.finrank L (LinearMap.ker Φ) ≤
      Module.finrank L (U ⊓ singleBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) := by
    haveI : Module.Finite L (U ⊓ singleBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    let incl : LinearMap.ker Φ →ₗ[L]
        (U ⊓ singleBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, fun m => by
          by_cases hm : m ≤ A_oth
          · have hq0 := congrFun (LinearMap.mem_ker.mp x.2) ⟨m, by omega⟩
            have hmem : sliceMap ⟨m, by omega⟩ x.1 ∈ KerSlice := (Submodule.Quotient.mk_eq_zero _).mp hq0
            have hmod_pole : modPolySource H_pow (otherSlice i m x.1.1) ∈ singleBlockPoleSpace Crt i Lpole g :=
              hmem.2
            -- `otherSlice i m x.1.1 - modPolySource H_pow (otherSlice i m x.1.1)` is divisible by `C H_pow`!
            intro r hr
            have hdiff_dvd : (MvPolynomial.C H_pow : Source2) ∣
                (otherSlice i m x.1.1 - modPolySource H_pow (otherSlice i m x.1.1)) := by
              refine ⟨∑ e ∈ (otherSlice i m x.1.1).support,
                MvPolynomial.monomial e (((otherSlice i m x.1.1).coeff e) /ₘ H_pow), ?_⟩
              apply MvPolynomial.ext; intro e
              rw [MvPolynomial.coeff_sub, coeff_modPolySource H_pow hH_pow_monic,
                MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
              simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
              split_ifs with he
              · have hdiv := Polynomial.modByMonic_add_div ((otherSlice i m x.1.1).coeff e) H_pow
                linear_combination -hdiv
              · have hz : (otherSlice i m x.1.1).coeff e = 0 := by simpa using he
                rw [hz, Polynomial.zero_modByMonic, sub_zero, mul_zero]
            have hdiff_hasse : (MvPolynomial.C H_pow : Source2) ∣
                (sourceHasse2 i r (otherSlice i m x.1.1) -
                  sourceHasse2 i r (modPolySource H_pow (otherSlice i m x.1.1))) := by
              rw [← map_sub]
              obtain ⟨Q0, hQ0⟩ := hdiff_dvd
              refine ⟨sourceHasse2 i r Q0, ?_⟩
              apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
              rw [sourceHasse2_eq_gen, sourceHasse2_eq_gen, coeff_sourceHasse2Gen, hQ0,
                MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
                show H_pow = (D.block i ^ Lpole).map MvPolynomial.C from by simp [H_pow, Polynomial.map_pow],
                Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
              apply Finset.sum_congr rfl; rintro ⟨a1, a2⟩ _
              rw [Polynomial.coeff_map, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
                map_smul, coeff_sourceHasse2Gen]
            have hdiff_fwd := map_dvd (forward2Gen (D.block i) (singleLift i Crt)).toRingHom hdiff_hasse
            have hC_H : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C H_pow) =
                MvPolynomial.C (((D.block i).map (algebraMap L SeedField)) ^ Lpole) := by
              change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C H_pow) = _
              rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom]
              congr 1; simp only [H_pow, Polynomial.map_pow, Polynomial.map_map]
              congr 1
            change forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C H_pow) ∣ _ at hdiff_fwd
            rw [hC_H, map_sub] at hdiff_fwd
            simpa [sub_add_cancel] using dvd_add hdiff_fwd (hmod_pole r hr)
          · -- For `m > A_oth`, `otherSlice i m x.1.1 = 0`!
            have hzero : otherSlice i m x.1.1 = 0 := by
              apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
              change coeffAt2 (otherSlice i m x.1.1) e a s = 0
              rw [coeffAt2_otherSlice]
              split_ifs with hs0
              · apply hU x.1.2 e a (s + Finsupp.single (otherBlock i) m)
                intro hc
                have hbd := (hrect_bounds _ hc.2).2
                simp [hs0] at hbd; omega
              · rfl
            rw [hzero]; exact Submodule.zero_mem _⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun z : (U ⊓ singleBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) => (z : Source2)) hxy))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  -- Bound `finrank (Slice ⧸ KerSlice)` via `singleSlice_pole_codim_le`!
  haveI : Module.Finite L Slice := (singleSeedSlice_finite_and_finrank L i A_act (h * Lpole) Dcap w t u).1
  have hquot_le : Module.finrank L (Slice ⧸ KerSlice) ≤
      h * ((A_act + 1) * Lpole * triCount Dcap w t u -
        z) := by
    have hadd := Submodule.finrank_quotient_add_finrank KerSlice
    have hker_eq : Module.finrank L KerSlice =
        Module.finrank L (Slice ⊓ singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) := by
      let eqv : KerSlice ≃ₗ[L] (Slice ⊓ singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact eqv.finrank_eq
    have hcodim : Module.finrank L Slice ≤
        h * ((A_act + 1) * Lpole * triCount Dcap w t u -
          z) +
        Module.finrank L (Slice ⊓ singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
      singleSlice_pole_codim_le_of_simple hlo hhi D Crt i A_act Lpole Dcap w t u g z lower
    rw [hker_eq] at hadd
    omega
  haveI : Module.Finite L (Slice ⧸ KerSlice) := Module.Finite.of_surjective KerSlice.mkQ (Submodule.mkQ_surjective _)
  have htarget : Module.finrank L (Fin (A_oth + 1) → Slice ⧸ KerSlice) ≤
      (A_oth + 1) * h * ((A_act + 1) * Lpole * triCount Dcap w t u -
        z) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_assoc]
    exact Nat.mul_le_mul_left (A_oth + 1) hquot_le
  have hnull := Φ.finrank_range_add_finrank_ker
  have hrange := (LinearMap.range Φ).finrank_le.trans htarget
  omega

set_option maxSynthPendingDepth 16 in
/-- **Global Single-Block Pole Codimension Bound (`singleBlockPole_codim_le`):**
For any finite-dimensional `U ≤ TriRectAmbient Dcap w t u A₀ A₁`, imposing
`singleBlockPoleSliceSpace Crt i Lpole g` drops `L`-dimension by at most
`(A_oth + 1) * h * ((A_act + 1) * Lpole * triCount - ((A_act + 1) * pluckerU - pluckerG))`. -/
theorem singleBlockPole_codim_le
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : PoleData h) (Crt : CRTLift D)
    (i : Fin 2) (Lpole Dcap w t u g A₀ A₁ : ℕ)
    {U : Submodule L Source2} [Module.Finite L U]
    (hU : U ≤ TriRectAmbient Dcap w t u A₀ A₁) :
    let A_act := if i = 0 then A₀ else A₁
    let A_oth := if i = 0 then A₁ else A₀
    Module.finrank L U ≤
      (A_oth + 1) * h * ((A_act + 1) * Lpole * triCount Dcap w t u -
        ((A_act + 1) * pluckerU Dcap w t u Lpole g - pluckerG Dcap w t u Lpole g)) +
      Module.finrank L (U ⊓ singleBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) := by
  let A_act := if i = 0 then A₀ else A₁
  exact singleBlockPole_codim_le_of_simple hlo hhi D Crt i Lpole Dcap w t u g A₀ A₁ hU
    ((A_act + 1) * pluckerU Dcap w t u Lpole g - pluckerG Dcap w t u Lpole g)
    (fun a b c' hb => simple_pole_kernel_finrank_ge GenericField i A_act Lpole Dcap w t u g a b c' hb)

/-- Strict weighted eligibility predicate for rectangular order-2 jet polynomials. -/
def triWeightedEligible (D w t u A₀ A₁ k W : ℕ) (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) : Prop :=
  TriSupport D w t u e ∧ RectParam A₀ A₁ s ∧ a + grade2 e * k < W + jetOrder2 e

instance instDecidableTriWeightedEligible (D w t u A₀ A₁ k W : ℕ) (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) :
    Decidable (triWeightedEligible D w t u A₀ A₁ k W e a s) := by
  unfold triWeightedEligible; infer_instance

/-- Weighted ambient `L`-subspace of `Source2`. -/
def TriWeightedAmbient (D w t u A₀ A₁ k W : ℕ) : Submodule L Source2 where
  carrier := {P | ∀ e a s, ¬ triWeightedEligible D w t u A₀ A₁ k W e a s → coeffAt2 P e a s = 0}
  zero_mem' := fun _ _ _ _ => Koala6971.Order2.coeffAt2_zero ..
  add_mem' := fun {P Q} hP hQ e a s hne => by
    rw [Koala6971.Order2.coeffAt2_add, hP e a s hne, hQ e a s hne, add_zero]
  smul_mem' := fun c {P} hP e a s hne => by
    rw [Koala6971.Order2.coeffAt2_smul, hP e a s hne, mul_zero]

lemma triWeightedAmbient_le_rect (D w t u A₀ A₁ k W : ℕ) :
    TriWeightedAmbient D w t u A₀ A₁ k W ≤ TriRectAmbient D w t u A₀ A₁ :=
  fun _ hP e a s hnot => hP e a s fun hel => hnot ⟨hel.1, hel.2.1⟩

set_option maxSynthPendingDepth 16 in
lemma triWeightedAmbient_finite_and_finrank (D w t u A₀ A₁ k W : ℕ) :
    Module.Finite L (TriWeightedAmbient D w t u A₀ A₁ k W) ∧
      ((A₀ + 1) * (A₁ + 1) : ℤ) *
        ((W : ℤ) * triCount D w t u - (k : ℤ) * triDegreeSum D w t u + triIndexSum D w t u) ≤
      (Module.finrank L (TriWeightedAmbient D w t u A₀ A₁ k W) : ℤ) := by
  classical
  let RectSet : Finset Exponent :=
    ((Finset.range (A₀ + 1)) ×ˢ (Finset.range (A₁ + 1))).map
      ⟨fun p => Finsupp.equivFunOnFinite.symm ![p.1, p.2], by
        intro p₁ p₂ h
        have h0 := congrArg (fun f : Exponent => f 0) h
        have h1 := congrArg (fun f : Exponent => f 1) h
        ext <;> simpa using (by first | exact h0 | exact h1)⟩
  have hRect_mem (s : Exponent) : s ∈ RectSet ↔ RectParam A₀ A₁ s := by
    simp only [RectSet, Finset.mem_map, Finset.mem_product, Finset.mem_range,
      Function.Embedding.coeFn_mk, RectParam]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; simp; omega
    · rintro ⟨h0, h1⟩; refine ⟨(s 0, s 1), ⟨by omega, by omega⟩, ?_⟩
      ext j; fin_cases j <;> simp
  let IdxSet : Finset ((Fin 3 →₀ ℕ) × ℕ × Exponent) :=
    (triSupportFinset D w t u).biUnion fun e =>
      (Finset.range (W + jetOrder2 e - grade2 e * k)).biUnion fun a =>
        RectSet.image fun s => (e, a, s)
  have hIdx_mem (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) :
      (e, a, s) ∈ IdxSet ↔ triWeightedEligible D w t u A₀ A₁ k W e a s := by
    simp only [IdxSet, Finset.mem_biUnion, Finset.mem_image, mem_triSupportFinset, Finset.mem_range,
      hRect_mem, triWeightedEligible]
    constructor
    · rintro ⟨e', he', a', ha', s', hs', h⟩
      rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨he', hs', by omega⟩
    · rintro ⟨he, hs, hlt⟩
      exact ⟨e, he, a, by omega, s, hs, rfl⟩
  let bFun : IdxSet → TriWeightedAmbient D w t u A₀ A₁ k W := fun x =>
    ⟨MvPolynomial.monomial x.1.1 (Polynomial.monomial x.1.2.1 (MvPolynomial.monomial x.1.2.2 (1 : L))),
      fun e a s hnot => by
        simp only [coeffAt2, MvPolynomial.coeff_monomial]
        split_ifs with h1
        · subst h1; rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          split_ifs with h2
          · subst h2; rw [MvPolynomial.coeff_monomial]
            split_ifs with h3
            · subst h3; exfalso; exact hnot ((hIdx_mem _ _ _).mp x.2)
            · rfl
          · simp
        · simp⟩
  have hli : LinearIndependent L bFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have hval := congrArg (fun P : TriWeightedAmbient D w t u A₀ A₁ k W =>
      coeffAt2 P.1 x.1.1 x.1.2.1 x.1.2.2) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, coeffAt2,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_smul, MvPolynomial.coeff_zero, Polynomial.coeff_zero, smul_eq_mul] at hval
    rw [Finset.sum_eq_single x] at hval
    · simpa [bFun] using hval
    · intro y _ hyx
      by_cases h1 : y.1.1 = x.1.1
      · by_cases h2 : y.1.2.1 = x.1.2.1
        · have h3 : y.1.2.2 ≠ x.1.2.2 := fun h => hyx (Subtype.ext (Prod.ext h1 (Prod.ext h2 h)))
          simp [bFun, h1, h2, h3]
        · simp [bFun, h1, h2]
      · simp [bFun, h1]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hsp : Submodule.span L (Set.range bFun) = ⊤ := by
    rw [eq_top_iff]; intro P _
    have hPsum : P = ∑ e ∈ P.1.support, ∑ a ∈ (P.1.coeff e).support,
        ∑ s ∈ ((P.1.coeff e).coeff a).support,
          if hmem : (e, a, s) ∈ IdxSet then coeffAt2 P.1 e a s • bFun ⟨(e, a, s), hmem⟩ else 0 := by
      apply Subtype.ext; apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
      change coeffAt2 P.1 e a s =
        ((((∑ e' ∈ P.1.support, ∑ a' ∈ (P.1.coeff e').support,
          ∑ s' ∈ ((P.1.coeff e').coeff a').support,
            if hmem : (e', a', s') ∈ IdxSet then coeffAt2 P.1 e' a' s' • bFun ⟨(e', a', s'), hmem⟩ else 0 :
            TriWeightedAmbient D w t u A₀ A₁ k W).1).coeff e).coeff a).coeff s
      simp only [Submodule.coe_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases hnz : coeffAt2 P.1 e a s = 0
      · rw [hnz, eq_comm]
        refine Finset.sum_eq_zero fun e' _ => Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun s' _ => ?_
        split_ifs with hmem
        · by_cases he : e' = e
          · subst he; by_cases ha : a' = a
            · subst ha; by_cases hs : s' = s
              · subst hs; simp [hnz]
              · simp [bFun, hs]
            · simp [bFun, ha]
          · simp [bFun, he]
        · simp
      · have hs : s ∈ ((P.1.coeff e).coeff a).support := MvPolynomial.mem_support_iff.mpr hnz
        have ha : a ∈ (P.1.coeff e).support := Polynomial.mem_support_iff.mpr fun h => hnz (by simp [coeffAt2, h])
        have he : e ∈ P.1.support := MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [coeffAt2, h])
        have hel : (e, a, s) ∈ IdxSet := (hIdx_mem e a s).mpr (by by_contra hnot; exact hnz (P.2 e a s hnot))
        rw [Finset.sum_eq_single e]
        · rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single s]
            · simp [bFun, hel]
            · intro s' _ hs'; split_ifs <;> simp [bFun, hs']
            · intro h'; exact (h' hs).elim
          · intro a' _ ha'; refine Finset.sum_eq_zero fun s' _ => ?_; split_ifs <;> simp [bFun, ha']
          · intro h'; exact (h' ha).elim
        · intro e' _ he'; refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun s' _ => ?_
          split_ifs <;> simp [bFun, he']
        · intro h'; exact (h' he).elim
    rw [hPsum]
    refine Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => ?_
    split_ifs with hmem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩)
    · exact Submodule.zero_mem _
  let B_basis := Module.Basis.mk hli (le_of_eq hsp.symm)
  have hfin : Module.Finite L (TriWeightedAmbient D w t u A₀ A₁ k W) := Module.Finite.of_basis B_basis
  have hdim : Module.finrank L (TriWeightedAmbient D w t u A₀ A₁ k W) = IdxSet.card := by
    rw [Module.finrank_eq_card_basis B_basis, Fintype.card_coe]
  -- Compute `IdxSet.card = (A₀ + 1) * (A₁ + 1) * ∑ e, (W + jetOrder2 e - grade2 e * k)`!
  have hcard : IdxSet.card =
      (A₀ + 1) * (A₁ + 1) * ∑ e ∈ triSupportFinset D w t u, (W + jetOrder2 e - grade2 e * k) := by
    unfold IdxSet
    rw [Finset.card_biUnion]
    · have hinner (e : Fin 3 →₀ ℕ) :
          ((Finset.range (W + jetOrder2 e - grade2 e * k)).biUnion fun a => RectSet.image fun s => (e, a, s)).card =
          (A₀ + 1) * (A₁ + 1) * (W + jetOrder2 e - grade2 e * k) := by
        rw [Finset.card_biUnion]
        · have hterm (a : ℕ) : (RectSet.image fun s => (e, a, s)).card = (A₀ + 1) * (A₁ + 1) := by
            rw [Finset.card_image_of_injective _ (fun s1 s2 h => by simpa using h)]
            simp [RectSet]
          rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
        · intro a1 _ a2 _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro x h1 h2; simp only [Finset.mem_image] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
          exact hne (congrArg (fun z : (Fin 3 →₀ ℕ) × ℕ × Exponent => z.2.1) heq).symm
      rw [Finset.sum_congr rfl (fun e _ => hinner e), ← Finset.mul_sum]
    · intro e1 _ e2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro x h1 h2; simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, heq⟩ := h2
      exact hne (congrArg Prod.fst heq).symm
  refine ⟨hfin, ?_⟩
  rw [hdim, hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum]
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_ge :
      ∑ e ∈ triSupportFinset D w t u, ((W : ℤ) + (jetOrder2 e : ℤ) - (grade2 e : ℤ) * (k : ℤ)) ≤
      ∑ e ∈ triSupportFinset D w t u, (((W + jetOrder2 e - grade2 e * k : ℕ) : ℤ)) :=
    Finset.sum_le_sum fun e _ => by omega
  refine le_trans ?_ hsum_ge
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← Finset.sum_mul, grade2, jetOrder2]
  have h1 := congrArg (Nat.cast (R := ℤ)) (card_triSupportFinset D w t u)
  have h2 := congrArg (Nat.cast (R := ℤ)) (sum_deg_triSupportFinset D w t u)
  have h3 := congrArg (Nat.cast (R := ℤ)) (sum_idx_triSupportFinset D w t u)
  push_cast at h1 h2 h3 ⊢
  rw [nsmul_eq_mul, h1, h2, h3]; ring_nf; exact le_rfl

lemma sourceHasse2_mem_triWeightedAmbient {D w t u A₀ A₁ k W : ℕ} (i : Fin 2) (r : ℕ)
    {P : Source2} (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) :
    sourceHasse2 i r P ∈ TriWeightedAmbient D w t u A₀ A₁ k W := by
  intro e a s hnot
  rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq]
  have hnot' : ¬ triWeightedEligible D w t u A₀ A₁ k W e a (s + Finsupp.single i r) := by
    intro hel
    apply hnot
    refine ⟨hel.1, ?_, hel.2.2⟩
    have hr := hel.2.1
    unfold RectParam at hr ⊢
    fin_cases i <;> simp at hr <;> omega
  rw [show ((P.coeff e).coeff a).coeff (s + Finsupp.single i r) = coeffAt2 P e a (s + Finsupp.single i r) from rfl,
    hP e a _ hnot', mul_zero]

lemma evalAt2_natDegree_lt_of_triWeighted {D w t u A₀ A₁ k W : ℕ} (hk : 2 ≤ k) (hW : 0 < W)
    {P : Source2} (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W)
    (z : K) (S : Polynomial K) (hdeg : (liftPoly S).natDegree ≤ k) :
    (evalAt2 P z S).natDegree < W := by
  classical
  unfold evalAt2
  rw [P.as_sum, map_sum]
  have hterm : ∀ e ∈ P.support,
      ((MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
        ![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)])
        (MvPolynomial.monomial e (P.coeff e))).natDegree < W := by
    intro e _
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    simp only [Polynomial.coe_mapRingHom, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    by_cases hbase0 : (P.coeff e).map (evalSeedAt z) = 0
    · simp [hbase0, hW]
    · have hbase_deg : ((P.coeff e).map (evalSeedAt z)).natDegree + grade2 e * k < W + jetOrder2 e := by
        set d0 := ((P.coeff e).map (evalSeedAt z)).natDegree
        have hnz : ((P.coeff e).map (evalSeedAt z)).coeff d0 ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr hbase0
        rw [Polynomial.coeff_map] at hnz
        have hne : (P.coeff e).coeff d0 ≠ 0 := fun h => hnz (by rw [h, map_zero])
        have hmem_s : ((P.coeff e).coeff d0).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
        obtain ⟨s, hs⟩ := hmem_s
        have hel : triWeightedEligible D w t u A₀ A₁ k W e d0 s := by
          by_contra hnot; exact MvPolynomial.mem_support_iff.mp hs (hP e d0 s hnot)
        exact hel.2.2
      set fS : Polynomial L := liftPoly S
      have h1 : fS.derivative.natDegree ≤ k - 1 :=
        (Polynomial.natDegree_derivative_le fS).trans (Nat.sub_le_sub_right hdeg 1)
      have h2 : (hasse2 fS).natDegree ≤ k - 2 :=
        (hasse2_natDegree_le fS).trans (Nat.sub_le_sub_right hdeg 2)
      have hprod : (fS ^ e 0 * fS.derivative ^ e 1 * (hasse2 fS) ^ e 2).natDegree ≤
          grade2 e * k - jetOrder2 e := by
        have hm1 : (fS ^ e 0 * fS.derivative ^ e 1 * (hasse2 fS) ^ e 2).natDegree ≤
            (fS ^ e 0 * fS.derivative ^ e 1).natDegree + ((hasse2 fS) ^ e 2).natDegree :=
          Polynomial.natDegree_mul_le
        have hm2 : (fS ^ e 0 * fS.derivative ^ e 1).natDegree ≤
            (fS ^ e 0).natDegree + (fS.derivative ^ e 1).natDegree :=
          Polynomial.natDegree_mul_le
        have hp0 : (fS ^ e 0).natDegree ≤ e 0 * fS.natDegree := Polynomial.natDegree_pow_le
        have hp1 : (fS.derivative ^ e 1).natDegree ≤ e 1 * fS.derivative.natDegree := Polynomial.natDegree_pow_le
        have hp2 : ((hasse2 fS) ^ e 2).natDegree ≤ e 2 * (hasse2 fS).natDegree := Polynomial.natDegree_pow_le
        have hd0 : e 0 * fS.natDegree ≤ e 0 * k := Nat.mul_le_mul_left _ hdeg
        have hd1 : e 1 * fS.derivative.natDegree ≤ e 1 * (k - 1) := Nat.mul_le_mul_left _ h1
        have hd2 : e 2 * (hasse2 fS).natDegree ≤ e 2 * (k - 2) := Nat.mul_le_mul_left _ h2
        have hsum_eq : e 0 * k + e 1 * (k - 1) + e 2 * (k - 2) = grade2 e * k - jetOrder2 e := by
          unfold grade2 jetOrder2
          set a0 := e 0; set a1 := e 1; set a2 := e 2
          have hge : a1 + 2 * a2 ≤ (a0 + a1 + a2) * k := by nlinarith
          zify [hk, show 1 ≤ k by omega, hge]; ring
        omega
      have hge_jk : jetOrder2 e ≤ grade2 e * k := by unfold grade2 jetOrder2; nlinarith
      have hmul_last : (((P.coeff e).map (evalSeedAt z)) * (fS ^ e 0 * fS.derivative ^ e 1 *
          (hasse2 fS) ^ e 2)).natDegree ≤
          ((P.coeff e).map (evalSeedAt z)).natDegree +
          (fS ^ e 0 * fS.derivative ^ e 1 * (hasse2 fS) ^ e 2).natDegree :=
        Polynomial.natDegree_mul_le
      omega
  have hsum_le := Polynomial.natDegree_sum_le P.support
    (fun e => (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
      ![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)]) (MvPolynomial.monomial e (P.coeff e)))
  refine lt_of_le_of_lt hsum_le ?_
  rw [Finset.fold_max_lt]
  exact ⟨hW, fun e he => hterm e he⟩

/-- Single-block pole specialization: `P ∈ singleBlockPoleSpace Crt i Lpole g` and `MarkResidues D z S`
imply `(D.block i)^Lpole ∣ evalAt2 (sourceHasse2 i r P) z S` for all `r ≤ g`. -/
theorem evalAt2_single_pole {h Lpole g : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) {P : Source2} (hP : P ∈ singleBlockPoleSpace Crt i Lpole g)
    {z : K} {S : Polynomial K} (hres : MarkResidues D z S) (r : ℕ) (hr : r ≤ g) :
    (D.block i) ^ Lpole ∣ evalAt2 (sourceHasse2 i r P) z S := by
  set P0 : Source2 := sourceHasse2 i r P
  have hP0 : (MvPolynomial.C (((D.block i).map (algebraMap L SeedField)) ^ Lpole) : RawSource2) ∣
      forward2Gen (D.block i) (singleLift i Crt) P0 := hP r hr
  have hdvd : (Crt.denominator i).eval (seedPair z i) ≠ 0 :=
    Crt.regular i (seedPair z i) (hres i).1
  let evSingle : Polynomial L :=
    ((Crt.denominator i).eval (seedPair z i))⁻¹ •
      (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))
  have hcong : D.block i ∣ liftPoly S - evSingle := by
    have hi := (hres i).2
    have hcop := (hres i).1
    have hcr : D.block i ∣ residueAt D i (seedPair z i) *
        (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i)) +
        Polynomial.C ((Crt.denominator i).eval (seedPair z i) * seedPair z i) * D.offset i := by
      obtain ⟨q, hq⟩ := Crt.congruence i
      refine ⟨q.map (Polynomial.evalRingHom (seedPair z i)), ?_⟩
      have h1 := congrArg (Polynomial.map (Polynomial.evalRingHom (seedPair z i))) hq
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_C] at h1
      have hfix : (Polynomial.evalRingHom (seedPair z i)).comp Polynomial.C = RingHom.id L := by
        ext a; simp
      simpa [residueAt, hfix] using h1
    have hscaled : D.block i ∣ residueAt D i (seedPair z i) *
        (Polynomial.C ((Crt.denominator i).eval (seedPair z i)) * liftPoly S -
          (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) := by
      have hmul := dvd_mul_of_dvd_right hi (Polynomial.C ((Crt.denominator i).eval (seedPair z i)))
      have hsub := dvd_sub hmul hcr
      have hring : residueAt D i (seedPair z i) *
          (Polynomial.C ((Crt.denominator i).eval (seedPair z i)) * liftPoly S -
            (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) =
          Polynomial.C ((Crt.denominator i).eval (seedPair z i)) *
            (residueAt D i (seedPair z i) * liftPoly S + Polynomial.C (seedPair z i) * D.offset i) -
          (residueAt D i (seedPair z i) * (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i)) +
            Polynomial.C ((Crt.denominator i).eval (seedPair z i) * seedPair z i) * D.offset i) := by
        rw [map_mul]; ring
      rw [hring]; exact hsub
    have hmuli := hcop.symm.dvd_of_dvd_mul_left hscaled
    have hinv := dvd_mul_of_dvd_right hmuli (Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹)
    have heq : liftPoly S - evSingle =
        Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹ *
          (Polynomial.C ((Crt.denominator i).eval (seedPair z i)) * liftPoly S -
            (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) := by
      dsimp only [evSingle]
      rw [Polynomial.smul_eq_C_mul, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdvd,
        map_one, one_mul]
    rw [heq]; exact hinv
  obtain ⟨Q, hQ⟩ := hcong
  have hsL : liftPoly S = D.block i * Q + evSingle := by rw [← hQ, sub_add_cancel]
  -- Local ring `Rz` of fractions with nonzero denominator at `seedPair z`.
  let Rz : Subring SeedField :=
    { carrier := {x | ∃ a b : SeedPoly, evalSeedAt z b ≠ 0 ∧
        x = algebraMap SeedPoly SeedField a / algebraMap SeedPoly SeedField b}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂,
          by rw [map_mul, map_mul]; ring⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
          hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
          hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb₁', hb₂']
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩ }
  have hspec_wd (a₁ b₁ a₂ b₂ : SeedPoly) (hb₁ : evalSeedAt z b₁ ≠ 0) (hb₂ : evalSeedAt z b₂ ≠ 0)
      (heq : algebraMap SeedPoly SeedField a₁ / algebraMap SeedPoly SeedField b₁ =
        algebraMap SeedPoly SeedField a₂ / algebraMap SeedPoly SeedField b₂) :
      evalSeedAt z a₁ / evalSeedAt z b₁ = evalSeedAt z a₂ / evalSeedAt z b₂ := by
    have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
      hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
      hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hmul : algebraMap SeedPoly SeedField (a₁ * b₂) = algebraMap SeedPoly SeedField (a₂ * b₁) := by
      rw [map_mul, map_mul]; exact (div_eq_div_iff hb₁' hb₂').mp heq
    have hpoly : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective SeedPoly SeedField hmul
    have hev : evalSeedAt z a₁ * evalSeedAt z b₂ = evalSeedAt z a₂ * evalSeedAt z b₁ := by
      simpa [map_mul] using congrArg (evalSeedAt z) hpoly
    exact (div_eq_div_iff hb₁ hb₂).mpr hev
  let specZ : Rz →+* L :=
    { toFun := fun x => evalSeedAt z x.2.choose / evalSeedAt z x.2.choose_spec.choose
      map_one' := by
        have h := hspec_wd _ _ 1 1 (one_mem Rz).choose_spec.choose_spec.1 (by simp)
          ((one_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
        simpa using h
      map_mul' := fun x y => by
        have h := hspec_wd _ _ (x.2.choose * y.2.choose)
          (x.2.choose_spec.choose * y.2.choose_spec.choose)
          (mul_mem x.2 y.2).choose_spec.choose_spec.1
          (by rw [map_mul]; exact mul_ne_zero x.2.choose_spec.choose_spec.1 y.2.choose_spec.choose_spec.1)
          ((mul_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
            have hx := x.2.choose_spec.choose_spec.2
            have hy := y.2.choose_spec.choose_spec.2
            calc (x : SeedField) * (y : SeedField)
                = (algebraMap SeedPoly SeedField x.2.choose / algebraMap SeedPoly SeedField x.2.choose_spec.choose) *
                  (algebraMap SeedPoly SeedField y.2.choose / algebraMap SeedPoly SeedField y.2.choose_spec.choose) :=
                    congrArg₂ (· * ·) hx hy
              _ = _ := by rw [map_mul, map_mul]; ring))
        simpa [map_mul, div_mul_div_comm] using h
      map_zero' := by
        have h := hspec_wd _ _ 0 1 (zero_mem Rz).choose_spec.choose_spec.1 (by simp)
          ((zero_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
        simpa using h
      map_add' := fun x y => by
        have hb₁ := x.2.choose_spec.choose_spec.1
        have hb₂ := y.2.choose_spec.choose_spec.1
        have hb₁' : algebraMap SeedPoly SeedField x.2.choose_spec.choose ≠ 0 := fun h =>
          hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have hb₂' : algebraMap SeedPoly SeedField y.2.choose_spec.choose ≠ 0 := fun h =>
          hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have h := hspec_wd _ _
          (x.2.choose * y.2.choose_spec.choose + y.2.choose * x.2.choose_spec.choose)
          (x.2.choose_spec.choose * y.2.choose_spec.choose)
          (add_mem x.2 y.2).choose_spec.choose_spec.1
          (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂)
          ((add_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
            have hx := x.2.choose_spec.choose_spec.2
            have hy := y.2.choose_spec.choose_spec.2
            calc (x : SeedField) + (y : SeedField)
                = (algebraMap SeedPoly SeedField x.2.choose / algebraMap SeedPoly SeedField x.2.choose_spec.choose) +
                  (algebraMap SeedPoly SeedField y.2.choose / algebraMap SeedPoly SeedField y.2.choose_spec.choose) :=
                    congrArg₂ (· + ·) hx hy
              _ = _ := by rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb₁', hb₂']))
        rw [h, map_add, map_mul, map_mul, map_mul]; field_simp [hb₁, hb₂] }
  let toRzSeed : SeedPoly →+* Rz :=
    { toFun := fun a => ⟨algebraMap SeedPoly SeedField a, ⟨a, 1, by simp, by simp⟩⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun _ _ => by apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun _ _ => by apply Subtype.ext; simp }
  let toRzL : L →+* Rz := toRzSeed.comp MvPolynomial.C
  have hspec_alg (a : SeedPoly) : specZ (toRzSeed a) = evalSeedAt z a := by
    have h := hspec_wd _ _ a 1 (toRzSeed a).2.choose_spec.choose_spec.1 (by simp)
      ((toRzSeed a).2.choose_spec.choose_spec.2.symm.trans (by simp [toRzSeed]))
    change evalSeedAt z _ / evalSeedAt z _ = evalSeedAt z a
    simpa using h
  have hspec_L (c : L) : specZ (toRzL c) = c := by
    simpa [toRzL, evalSeedAt] using hspec_alg (MvPolynomial.C c)
  have hden_mem : (seedInField i (Crt.denominator i))⁻¹ ∈ Rz := by
    refine ⟨1, (Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i), ?_, ?_⟩
    · rw [evalSeedAt, Polynomial.hom_eval₂]
      have h1 : (MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C = RingHom.id L := by
        ext c; simp
      have h2 : (MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i : SeedPoly) = seedPair z i := by
        simp
      rw [h1, h2]; exact hdvd
    · rw [map_one, one_div]; congr 1
      rw [seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hcomp : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField := by
        ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
      rw [hcomp]
  let HRz : Polynomial Rz := (D.block i).map toRzL
  let liftRz : Polynomial Rz :=
    (⟨(seedInField i (Crt.denominator i))⁻¹, hden_mem⟩ : Rz) •
      (Crt.numerator i).map (Polynomial.eval₂RingHom toRzL (toRzSeed (MvPolynomial.X i)))
  have hHRz_map : HRz.map Rz.subtype = (D.block i).map (algebraMap L SeedField) := by
    rw [Polynomial.map_map]
    apply congrArg (fun φ : L →+* SeedField => (D.block i).map φ)
    ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
  have hHRz_spec : HRz.map specZ = D.block i := by
    rw [Polynomial.map_map, show specZ.comp toRzL = RingHom.id L from RingHom.ext hspec_L, Polynomial.map_id]
  have hliftRz_map : liftRz.map Rz.subtype = singleLift i Crt := by
    simp only [liftRz, singleLift, Polynomial.map_smul, Polynomial.map_map]
    congr 1
    exact congrArg (fun φ : Polynomial L →+* SeedField => (Crt.numerator i).map φ) (RingHom.ext fun f => by
      change Rz.subtype (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i))) = seedInField i f
      rw [Polynomial.hom_eval₂, seedInField, Polynomial.aeval_def]; rfl)
  have hliftRz_spec : liftRz.map specZ = evSingle := by
    simp only [liftRz, evSingle, Polynomial.map_smul, Polynomial.map_map]
    congr 1
    · have hsf : seedInField i (Crt.denominator i) =
          algebraMap SeedPoly SeedField ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) := by
        rw [seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomp : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField := by
          ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
        rw [hcomp]
      have hev : evalSeedAt z ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
          (Crt.denominator i).eval (seedPair z i) := by
        rw [evalSeedAt, Polynomial.hom_eval₂]
        have h1 : (MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C = RingHom.id L := by
          ext c; simp
        have h2 : (MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i : SeedPoly) = seedPair z i := by
          simp
        rw [h1, h2]; rfl
      have h1 := hspec_wd _ _ 1 ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i))
        hden_mem.choose_spec.choose_spec.1 (by rw [hev]; exact hdvd)
        (hden_mem.choose_spec.choose_spec.2.symm.trans (by rw [hsf, map_one, one_div]))
      change evalSeedAt z _ / evalSeedAt z _ = _
      simpa [hev] using h1
    · exact congrArg (fun φ : Polynomial L →+* L => (Crt.numerator i).map φ) (RingHom.ext fun f => by
        change specZ (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i))) = f.eval (seedPair z i)
        rw [Polynomial.hom_eval₂]
        have h1 : specZ.comp toRzL = RingHom.id L := RingHom.ext hspec_L
        have h2 : specZ (toRzSeed (MvPolynomial.X i)) = seedPair z i := by
          simpa [toRzSeed, evalSeedAt] using hspec_alg (MvPolynomial.X i)
        rw [h1, h2]; rfl)
  let PRz : MvPolynomial (Fin 3) (Polynomial Rz) :=
    forward2Raw HRz liftRz (MvPolynomial.map (Polynomial.mapRingHom toRzSeed) P0)
  have hPRz_map : MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) PRz =
      forward2Gen (D.block i) (singleLift i Crt) P0 := by
    have hhom : ((MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)).comp
          ((forward2Raw HRz liftRz).toRingHom.comp (MvPolynomial.map (Polynomial.mapRingHom toRzSeed)))) =
        (forward2Gen (D.block i) (singleLift i Crt)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro p
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
            (forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p))) =
          forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C p)
        have h1 : forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p)) =
            MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p) := by
          unfold forward2Raw; rw [MvPolynomial.aeval_C]; rfl
        have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C p) =
            MvPolynomial.C (p.map (algebraMap SeedPoly SeedField)) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
        rw [h1, h2, MvPolynomial.map_C]
        congr 1; simp only [Polynomial.coe_mapRingHom, Polynomial.map_map]; rfl
      · intro j
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X]
        change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
            (forward2Raw HRz liftRz (MvPolynomial.X j)) =
          forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X j)
        fin_cases j
        · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 0)) =
            forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 0)
          have h1 : forward2Raw HRz liftRz (MvPolynomial.X 0) =
              MvPolynomial.C HRz * MvPolynomial.X 0 + MvPolynomial.C liftRz := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 0) =
              MvPolynomial.C ((D.block i).map (algebraMap L SeedField)) * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift i Crt) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
            Polynomial.coe_mapRingHom, hHRz_map, hliftRz_map]
        · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 1)) =
            forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 1)
          have h1 : forward2Raw HRz liftRz (MvPolynomial.X 1) =
              MvPolynomial.C HRz * MvPolynomial.X 1 + MvPolynomial.C HRz.derivative * MvPolynomial.X 0 +
                MvPolynomial.C liftRz.derivative := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 1) =
              MvPolynomial.C ((D.block i).map (algebraMap L SeedField)) * MvPolynomial.X 1 +
                MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift i Crt).derivative := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
            MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
            ← Polynomial.derivative_map, ← Polynomial.derivative_map, hHRz_map, hliftRz_map]
        · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 2)) =
            forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 2)
          have h1 : forward2Raw HRz liftRz (MvPolynomial.X 2) =
              MvPolynomial.C HRz * MvPolynomial.X 2 + MvPolynomial.C HRz.derivative * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 HRz) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 liftRz) := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 2) =
              MvPolynomial.C ((D.block i).map (algebraMap L SeedField)) * MvPolynomial.X 2 +
                MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 ((D.block i).map (algebraMap L SeedField))) * MvPolynomial.X 0 +
                MvPolynomial.C (hasse2 (singleLift i Crt)) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_add, map_add, map_mul, map_mul, map_mul, MvPolynomial.map_C,
            MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
            MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
            ← Polynomial.derivative_map, ← hasse2_map, ← hasse2_map, hHRz_map, hliftRz_map]
    exact RingHom.congr_fun hhom P0
  have hHRz_monic : (HRz ^ Lpole).Monic := ((D.monic i).map toRzL).pow Lpole
  have hdvd_Rz : MvPolynomial.C (HRz ^ Lpole) ∣ PRz := by
    have hcoeff : ∀ e, HRz ^ Lpole ∣ PRz.coeff e := by
      intro e
      obtain ⟨W0, hW0⟩ := hP0
      have hsf : ((D.block i).map (algebraMap L SeedField)) ^ Lpole ∣ (forward2Gen (D.block i) (singleLift i Crt) P0).coeff e := by
        rw [hW0, MvPolynomial.coeff_C_mul]; exact dvd_mul_right _ _
      rw [← hPRz_map, MvPolynomial.coeff_map] at hsf
      have hrem : (PRz.coeff e) %ₘ (HRz ^ Lpole) = 0 := by
        apply Polynomial.map_injective Rz.subtype Subtype.val_injective
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hHRz_monic, Polynomial.map_pow, hHRz_map]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd (((D.monic i).map (algebraMap L SeedField)).pow Lpole)).mpr hsf
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mp hrem
    refine ⟨∑ e ∈ PRz.support, MvPolynomial.monomial e ((PRz.coeff e) /ₘ (HRz ^ Lpole)), ?_⟩
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with he
    · have hd := (Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mpr (hcoeff e)
      have hdiv := Polynomial.modByMonic_add_div (PRz.coeff e) (HRz ^ Lpole)
      rw [hd, zero_add] at hdiv; exact hdiv.symm
    · simp [show PRz.coeff e = 0 by simpa using he]
  let evQ : MvPolynomial (Fin 3) (Polynomial Rz) →+* Polynomial L :=
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom specZ) ![Q, Q.derivative, hasse2 Q]
  have hevQ_PRz : evQ PRz = evalAt2 P0 z S := by
    have hhom : evQ.comp ((forward2Raw HRz liftRz).toRingHom.comp
          (MvPolynomial.map (Polynomial.mapRingHom toRzSeed))) =
        MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)] := by
      apply MvPolynomial.ringHom_ext
      · intro f
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        have h1 : forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f)) =
            MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f) := by
          unfold forward2Raw; rw [MvPolynomial.aeval_C]; rfl
        change evQ (forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f))) =
          MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
            ![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)] (MvPolynomial.C f)
        rw [h1, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom,
          Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom, Polynomial.map_map]
        exact congrArg (fun φ : SeedPoly →+* L => f.map φ) (RingHom.ext fun a => hspec_alg a)
      · intro j
        fin_cases j
        · simp [forward2Raw, evQ, hHRz_spec, hliftRz_spec, hsL]
        · simp [forward2Raw, evQ, ← Polynomial.derivative_map, hHRz_spec, hliftRz_spec, hsL,
            Polynomial.derivative_add, Polynomial.derivative_mul]; ring
        · simp [forward2Raw, evQ, ← Polynomial.derivative_map, ← hasse2_map, hHRz_spec,
            hliftRz_spec, hsL, hasse2_add, hasse2_mul]
    exact RingHom.congr_fun hhom P0
  rw [← hevQ_PRz]
  have hd := map_dvd evQ hdvd_Rz
  simpa [evQ, Polynomial.map_pow, hHRz_spec] using hd

/-! ### 4. Main Donor Existence & Vanishing Theorems (`exists_one_pole_donor`, `exists_two_pole_donor`) -/

set_option maxSynthPendingDepth 16 in
/-- **1-Pole Donor Existence (Theorem 25.P, `l = 1`):**
If `(A + 1) * (S * T * triCount - k * triDegreeSum + triIndexSum - |I| * triRank S) +
h * ((A + 1) * pluckerU - pluckerG) > 0`, there exists a nonzero polynomial in
`TriWeightedAmbient D w t u A 0 k (S * T + h * (D + w)) ⊓ physical2 word S ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g`. -/
theorem exists_one_pole_donor
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w t u g A : ℕ)
    (hpos : 0 < ((A + 1 : ℤ) * ((S : ℤ) * T * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g))) :
    ∃ P : Source2, P ≠ 0 ∧
      P ∈ TriWeightedAmbient D w t u A 0 k (S * T + h * (D + w)) ∧
      P ∈ physical2 word S ∧
      P ∈ singleBlockPoleSliceSpace Crt 0 (D + w) g := by
  let Amb := TriWeightedAmbient D w t u A 0 k (S * T + h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A 0 k (S * T + h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb ⊓ physical2 word S
  have hcodim1 := triPhysical_codim_le (S := S) (triWeightedAmbient_le_rect D w t u A 0 k (S * T + h * (D + w))) word
  haveI : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ TriRectAmbient D w t u A 0 :=
    inf_le_left.trans (triWeightedAmbient_le_rect D w t u A 0 k (S * T + h * (D + w)))
  have hcodim2 := singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A 0 hU1_le
  simp only [↓reduceIte, zero_add, one_mul] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  have hU2_pos : 0 < Module.finrank L U2 := by
    set P0 := (A + 1) * pluckerU D w t u (D + w) g
    set G0 := pluckerG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := simple_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      haveI := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    have hsub_le : ((M0 - (P0 - G0) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) := by
      have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
      have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
      rw [← hP0, ← hM0]; omega
    have h1 : (Module.finrank L Amb : ℤ) ≤
        (Fintype.card I : ℤ) * ((A + 1 : ℤ) * triRank S D w t u) +
        (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by
      have hc1 : (Module.finrank L Amb : ℤ) ≤
          (Fintype.card I : ℤ) * ((A + 1 : ℤ) * 1 * triRank S D w t u) + (Module.finrank L U1 : ℤ) := by
        exact_mod_cast hcodim1
      have hc2 : (Module.finrank L U1 : ℤ) ≤
          (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
            ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
          (Module.finrank L U2 : ℤ) := by
        exact_mod_cast hcodim2
      linarith
    have h2 : (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        (h : ℤ) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
      mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg h)
    have hdim_Amb' : ((A + 1 : ℤ) * (((S : ℤ) * T + (h : ℤ) * (D + w)) * triCount D w t u -
        (k : ℤ) * triDegreeSum D w t u + triIndexSum D w t u)) ≤ (Module.finrank L Amb : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, zero_add, mul_one] using hdim_Amb
    have hpos_U2 : (0 : ℤ) < (Module.finrank L U2 : ℤ) := by linarith
    exact_mod_cast hpos_U2
  have hnt : Nontrivial U2 := Module.nontrivial_of_finrank_pos hU2_pos
  obtain ⟨⟨P, hP⟩, hne⟩ := exists_ne (0 : U2)
  exact ⟨P, fun h0 => hne (Subtype.ext h0), hP.1.1, hP.1.2, hP.2⟩

set_option maxSynthPendingDepth 16 in
/-- **2-Pole Donor Existence (Theorem 25.P, `l = 2`):**
If `(A + 1) * (S * T * triCount - k * triDegreeSum + triIndexSum - |I| * triRank S) +
2 * h * ((A + 1) * pluckerU - pluckerG) > 0`, there exists a nonzero polynomial in
`TriWeightedAmbient D w t u A A k (S * T + 2 * h * (D + w)) ⊓ physical2 word S ⊓
singleBlockPoleSliceSpace Crt 0 (D + w) g ⊓ singleBlockPoleSliceSpace Crt 1 (D + w) g`. -/
theorem exists_two_pole_donor
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w t u g A : ℕ)
    (hpos : 0 < ((A + 1 : ℤ) * ((S : ℤ) * T * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      2 * (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g))) :
    ∃ P : Source2, P ≠ 0 ∧
      P ∈ TriWeightedAmbient D w t u A A k (S * T + 2 * h * (D + w)) ∧
      P ∈ physical2 word S ∧
      P ∈ singleBlockPoleSliceSpace Crt 0 (D + w) g ∧
      P ∈ singleBlockPoleSliceSpace Crt 1 (D + w) g := by
  let Amb := TriWeightedAmbient D w t u A A k (S * T + 2 * h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A A k (S * T + 2 * h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb ⊓ physical2 word S
  have hcodim1 := triPhysical_codim_le (S := S) (triWeightedAmbient_le_rect D w t u A A k (S * T + 2 * h * (D + w))) word
  haveI : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ TriRectAmbient D w t u A A :=
    inf_le_left.trans (triWeightedAmbient_le_rect D w t u A A k (S * T + 2 * h * (D + w)))
  have hcodim2 := singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A A hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  haveI : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ TriRectAmbient D w t u A A := inf_le_left.trans hU1_le
  have hcodim3 := singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D + w) D w t u g A A hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let U3 : Submodule L Source2 := U2 ⊓ singleBlockPoleSliceSpace Crt 1 (D + w) g
  have hU3_pos : 0 < Module.finrank L U3 := by
    set P0 := (A + 1) * pluckerU D w t u (D + w) g
    set G0 := pluckerG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := simple_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      haveI := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    have hsub_le : ((M0 - (P0 - G0) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) := by
      have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
      have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
      rw [← hP0, ← hM0]; omega
    have hmul_pos : (0 : ℤ) < (A + 1 : ℤ) *
        ((A + 1 : ℤ) * ((S : ℤ) * T * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
          triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
        2 * (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
      mul_pos (by positivity) hpos
    have hc1 : (Module.finrank L Amb : ℤ) ≤
        (Fintype.card I : ℤ) * (((A + 1 : ℤ) * (A + 1 : ℤ)) * triRank S D w t u) + (Module.finrank L U1 : ℤ) := by
      exact_mod_cast hcodim1
    have hc2 : (Module.finrank L U1 : ℤ) ≤
        ((A + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by
      exact_mod_cast hcodim2
    have hc3 : (Module.finrank L U2 : ℤ) ≤
        ((A + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
        (Module.finrank L U3 : ℤ) := by
      exact_mod_cast hcodim3
    have h2 : 2 * ((A + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        2 * ((A + 1 : ℤ) * (h : ℤ)) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
      mul_le_mul_of_nonneg_left hsub_le (by positivity)
    have hdim_Amb' : ((A + 1 : ℤ) * (A + 1 : ℤ)) *
        (((S : ℤ) * T + 2 * (h : ℤ) * (D + w)) * triCount D w t u -
          (k : ℤ) * triDegreeSum D w t u + triIndexSum D w t u) ≤ (Module.finrank L Amb : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hdim_Amb
    have hpos_U3 : (0 : ℤ) < (Module.finrank L U3 : ℤ) := by linarith
    exact_mod_cast hpos_U3
  have hnt : Nontrivial U3 := Module.nontrivial_of_finrank_pos hU3_pos
  obtain ⟨⟨P, hP⟩, hne⟩ := exists_ne (0 : U3)
  exact ⟨P, fun h0 => hne (Subtype.ext h0), hP.1.1.1, hP.1.1.2, hP.1.2, hP.2⟩

/-- Evaluation vanishing of a 1-pole donor and all its active Hasse shifts `r ≤ g`. -/
theorem evalAt2_zero_of_one_pole
    {h S T k D w t u g A : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole) (word : I → L)
    (hk : 2 ≤ k) (hW : 0 < S * T + h * (D + w))
    (hnode : ∀ j, (Dpole.block 0).eval (nodeL j) ≠ 0)
    {P : Source2}
    (hAmb : P ∈ TriWeightedAmbient D w t u A 0 k (S * T + h * (D + w)))
    (hPhys : P ∈ physical2 word S)
    (hPole : P ∈ singleBlockPoleSliceSpace Crt 0 (D + w) g)
    (z : K) (Spoly : Polynomial K) (hres : MarkResidues Dpole z Spoly)
    (hdeg : (liftPoly Spoly).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly Spoly).eval (nodeL j) = word j)
    (r : ℕ) (hr : r ≤ g) :
    evalAt2 (sourceHasse2 0 r P) z Spoly = 0 := by
  set Q := sourceHasse2 0 r P
  have hQdeg := evalAt2_natDegree_lt_of_triWeighted hk hW (sourceHasse2_mem_triWeightedAmbient 0 r hAmb) z Spoly hdeg
  have hQpole := evalAt2_single_pole Crt 0 (mem_singleBlockPoleSpace_of_sliceSpace Crt 0 (D + w) g hPole) hres r hr
  have hQhit : ∀ j ∈ hits, (Polynomial.X - Polynomial.C (nodeL j)) ^ S ∣ evalAt2 Q z Spoly :=
    fun j hj => evalAt2_contact (mem_physical2_sourceHasse2 word S 0 r hPhys) z Spoly j (hhits j hj)
  by_contra hne
  change evalAt2 Q z Spoly ≠ 0 at hne
  obtain ⟨R0, hR0⟩ := hQpole
  have hR0_ne : R0 ≠ 0 := fun h => hne (by rw [hR0, h, mul_zero])
  have hR0_deg : R0.natDegree < S * T := by
    rw [hR0, Polynomial.natDegree_mul (pow_ne_zero _ (Dpole.monic 0).ne_zero) hR0_ne,
      Polynomial.natDegree_pow, Dpole.degree 0] at hQdeg
    have hcomm : (D + w) * h = h * (D + w) := mul_comm _ _
    omega
  have hroot (j : I) : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (Dpole.block 0) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
      rw [Polynomial.dvd_iff_isRoot]; exact hnode j)
  have hcontacts (j : I) (hj : j ∈ hits) : (Polynomial.X - Polynomial.C (nodeL j)) ^ S ∣ R0 :=
    (hroot j).pow.dvd_of_dvd_mul_left (hR0 ▸ hQhit j hj)
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  exact hR0_ne (K1_11.eq_zero_of_many_contacts hits nodeL hinj S R0 hcontacts
    (hR0_deg.trans_le (Nat.mul_le_mul_left S hcard)))

/-- Evaluation vanishing of a 2-pole donor and all its mixed Hasse shifts `r0 ≤ g, r1 ≤ g`. -/
theorem evalAt2_zero_of_two_pole
    {h S T k D w t u g A : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole) (word : I → L)
    (hk : 2 ≤ k) (hW : 0 < S * T + 2 * h * (D + w))
    (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    {P : Source2}
    (hAmb : P ∈ TriWeightedAmbient D w t u A A k (S * T + 2 * h * (D + w)))
    (hPhys : P ∈ physical2 word S)
    (hPole0 : P ∈ singleBlockPoleSliceSpace Crt 0 (D + w) g)
    (hPole1 : P ∈ singleBlockPoleSliceSpace Crt 1 (D + w) g)
    (z : K) (Spoly : Polynomial K) (hres : MarkResidues Dpole z Spoly)
    (hdeg : (liftPoly Spoly).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly Spoly).eval (nodeL j) = word j)
    (r0 r1 : ℕ) (hr0 : r0 ≤ g) (hr1 : r1 ≤ g) :
    evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 P)) z Spoly = 0 := by
  set Q := sourceHasse2 1 r1 (sourceHasse2 0 r0 P)
  have hQdeg := evalAt2_natDegree_lt_of_triWeighted hk hW
    (sourceHasse2_mem_triWeightedAmbient 1 r1 (sourceHasse2_mem_triWeightedAmbient 0 r0 hAmb)) z Spoly hdeg
  have hQphys : Q ∈ physical2 word S :=
    mem_physical2_sourceHasse2 word S 1 r1 (mem_physical2_sourceHasse2 word S 0 r0 hPhys)
  have hQhit : ∀ j ∈ hits, (Polynomial.X - Polynomial.C (nodeL j)) ^ S ∣ evalAt2 Q z Spoly :=
    fun j hj => evalAt2_contact hQphys z Spoly j (hhits j hj)
  have hQpole0 : (Dpole.block 0) ^ (D + w) ∣ evalAt2 Q z Spoly := by
    have hP0' : sourceHasse2 1 r1 P ∈ singleBlockPoleSliceSpace Crt 0 (D + w) g :=
      sourceHasse2_other_mem_singleBlockPoleSliceSpace Crt 0 (D + w) g r1 hPole0
    have hcomm : Q = sourceHasse2 0 r0 (sourceHasse2 1 r1 P) := sourceHasse2_comm 1 0 r1 r0 P
    rw [hcomm]
    exact evalAt2_single_pole Crt 0 (mem_singleBlockPoleSpace_of_sliceSpace Crt 0 (D + w) g hP0') hres r0 hr0
  have hQpole1 : (Dpole.block 1) ^ (D + w) ∣ evalAt2 Q z Spoly := by
    have hP1' : sourceHasse2 0 r0 P ∈ singleBlockPoleSliceSpace Crt 1 (D + w) g :=
      sourceHasse2_other_mem_singleBlockPoleSliceSpace Crt 1 (D + w) g r0 hPole1
    exact evalAt2_single_pole Crt 1 (mem_singleBlockPoleSpace_of_sliceSpace Crt 1 (D + w) g hP1') hres r1 hr1
  have hQpole : (poleProduct Dpole) ^ (D + w) ∣ evalAt2 Q z Spoly := by
    rw [poleProduct, mul_pow]
    exact (Dpole.coprime.pow (m := D + w) (n := D + w)).mul_dvd hQpole0 hQpole1
  by_contra hne
  obtain ⟨R0, hR0⟩ := hQpole
  have hR0_ne : R0 ≠ 0 := fun h => hne (by rw [hR0, h, mul_zero])
  have hmonic : (poleProduct Dpole).Monic := (Dpole.monic 0).mul (Dpole.monic 1)
  have hDdeg : (poleProduct Dpole).natDegree = 2 * h := by
    rw [poleProduct, Polynomial.natDegree_mul (Dpole.monic 0).ne_zero (Dpole.monic 1).ne_zero,
      Dpole.degree 0, Dpole.degree 1]; omega
  have hR0_deg : R0.natDegree < S * T := by
    rw [hR0, Polynomial.natDegree_mul (pow_ne_zero _ hmonic.ne_zero) hR0_ne,
      Polynomial.natDegree_pow, hDdeg] at hQdeg
    have hcomm : (D + w) * (2 * h) = 2 * h * (D + w) := by ring
    omega
  have hroot (j : I) : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (poleProduct Dpole) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
      rw [Polynomial.dvd_iff_isRoot]
      simpa [Polynomial.IsRoot, poleProduct] using mul_ne_zero (hnode 0 j) (hnode 1 j))
  have hcontacts (j : I) (hj : j ∈ hits) : (Polynomial.X - Polynomial.C (nodeL j)) ^ S ∣ R0 :=
    (hroot j).pow.dvd_of_dvd_mul_left (hR0 ▸ hQhit j hj)
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  exact hR0_ne (K1_11.eq_zero_of_many_contacts hits nodeL hinj S R0 hcontacts
    (hR0_deg.trans_le (Nat.mul_le_mul_left S hcard)))

/-- Postgraph Frobenius specialization `z₀ ↦ Z, z₁ ↦ Z^p` on `SeedPoly` and `Source2`. -/
def postgraphSeed : SeedPoly →+* Polynomial L :=
  (MvPolynomial.aeval ![Polynomial.X, (Polynomial.X : Polynomial L) ^ K1.p]).toRingHom

def postgraph2 : Source2 →+* MvPolynomial (Fin 3) (Polynomial (Polynomial L)) :=
  MvPolynomial.map (Polynomial.mapRingHom postgraphSeed)

lemma postgraphSeed_ne_zero {q : SeedPoly} (hq : q ≠ 0)
    (hdeg0 : ∀ s, q.coeff s ≠ 0 → s 0 < K1.p) :
    postgraphSeed q ≠ 0 := by
  classical
  have hsupp : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  obtain ⟨s0, hs0⟩ := hsupp
  intro hzero
  have hc := congrArg (fun f : Polynomial L => f.coeff (s0 0 + K1.p * s0 1)) hzero
  rw [Polynomial.coeff_zero] at hc
  have hpost : (postgraphSeed q).coeff (s0 0 + K1.p * s0 1) = q.coeff s0 := by
    have hmon (s : Exponent) : postgraphSeed (MvPolynomial.monomial s (q.coeff s)) =
        Polynomial.C (q.coeff s) * Polynomial.X ^ (s 0 + K1.p * s 1) := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_two, map_mul, map_pow, map_pow]
      change MvPolynomial.aeval ![Polynomial.X, (Polynomial.X : Polynomial L) ^ K1.p] (MvPolynomial.C (q.coeff s)) *
          (MvPolynomial.aeval ![Polynomial.X, (Polynomial.X : Polynomial L) ^ K1.p] (MvPolynomial.X 0) ^ s 0 *
            MvPolynomial.aeval ![Polynomial.X, (Polynomial.X : Polynomial L) ^ K1.p] (MvPolynomial.X 1) ^ s 1) = _
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, ← pow_mul, ← pow_add]
      rfl
    conv_lhs => rw [q.as_sum, map_sum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single s0]
    · rw [hmon s0, Polynomial.coeff_C_mul_X_pow]; simp
    · intro s hs hne
      rw [hmon s, Polynomial.coeff_C_mul_X_pow]
      have hne_exp : s0 0 + K1.p * s0 1 ≠ s 0 + K1.p * s 1 := by
        intro heq
        have hlt0 := hdeg0 s0 (MvPolynomial.mem_support_iff.mp hs0)
        have hlt := hdeg0 s (MvPolynomial.mem_support_iff.mp hs)
        have h1 : s0 1 = s 1 := by
          have hd0 := congrArg (· / K1.p) heq
          have hp_pos : 0 < K1.p := by decide
          rw [Nat.add_mul_div_left _ _ hp_pos, Nat.add_mul_div_left _ _ hp_pos,
            Nat.div_eq_of_lt hlt0, Nat.div_eq_of_lt hlt, zero_add, zero_add] at hd0
          exact hd0
        rw [h1] at heq
        have h0 : s0 0 = s 0 := by omega
        apply hne; ext j; fin_cases j <;> [exact h0.symm; exact h1.symm]
      simp [hne_exp]
    · intro h'; exact (h' hs0).elim
  rw [hpost] at hc
  exact MvPolynomial.mem_support_iff.mp hs0 hc

/-- Any nonzero `P ∈ TriRectAmbient D w t u A₀ A₁` with `A₀ < K1.p` has nonzero postgraph image! -/
theorem postgraph2_ne_zero {D w t u A₀ A₁ : ℕ} (hA : A₀ < K1.p)
    {P : Source2} (hP_ne : P ≠ 0) (hP : P ∈ TriRectAmbient D w t u A₀ A₁) :
    postgraph2 P ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hP_ne
  obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
  intro hzero
  have h1 := congrArg (fun X0 : MvPolynomial (Fin 3) (Polynomial (Polynomial L)) => (X0.coeff e).coeff a) hzero
  simp only [postgraph2, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    MvPolynomial.coeff_zero, Polynomial.coeff_zero] at h1
  have hne_a : (P.coeff e).coeff a ≠ 0 := by simpa using Polynomial.mem_support_iff.mp ha
  apply postgraphSeed_ne_zero hne_a _ h1
  intro s hs
  have hel : TriSupport D w t u e ∧ RectParam A₀ A₁ s := by
    by_contra hnot; exact hs (hP e a s hnot)
  have hr := hel.2.1
  omega

end

end Koala7000.Plucker
