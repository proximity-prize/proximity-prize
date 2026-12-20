import ProximityPrize.SubmissionLower.Plucker25P

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Local Algebraic Foundations for the Adaptive 1-Pole Quotient (`Anchor25QLocal.lean`)

Provides the characteristic-free algebraic building blocks for Theorem 25.Q:
1. One-pole subring `IsOnePole`, isomorphism `toPoly4 / ofPoly4` with `MvPolynomial (Fin 4) (Polynomial L)`,
   primitivity `IsPrimitiveX`, Gauss's lemma `gauss_lemma_onePole`, and additive top-weight equality
   `max_weight_mul_onePole` yielding `cofactor_mem_triWeightedAmbient`.
2. Local uniformizer valuation `localVal` at ordinary nodes (`e = 1`) and marked roots (`e >= 1`),
   cleared inverse jet identity (`localVal_le`), exact `t^{e+2}` chain rule for `thetaZ = sourceHasse2 0 1 θ`
   (`localVal_thetaZ_ord`, `localVal_thetaZ_pole`), and local evaluation divisibility `evalAt2_div_of_local_fwd`.
3. Triangular forward determinant theorem over any field `F` (without Smith Normal Form):
   - Lower rank bound `P * triCount - e * triDegreeSum <= finrank (range T_P)` for arbitrary precision `P`,
   - Exact rank `e * (L * triCount - triDegreeSum)` for `P = e * L` (`D + w <= L`),
   - Homogeneous layer-`q` kernel and `g = 0` simple-pole kernel bound
     `(B + 1) * triDegreeSum - triDegSqSum <= finrank (SimplePoleKer ... (g = 0))`.
-/

namespace Koala7000.Anchor25Q

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient)
open scoped Polynomial BigOperators

private lemma jetMon3_zero (a b c : ℕ) : jetMon3 a b c 0 = a := rfl
private lemma jetMon3_one (a b c : ℕ) : jetMon3 a b c 1 = b := rfl
private lemma jetMon3_two (a b c : ℕ) : jetMon3 a b c 2 = c := rfl

/-! ### 1. One-Pole Subring, `toPoly4 / ofPoly4`, Primitivity, Gauss's Lemma, and Additive Top Weight -/

/-- A polynomial in `Source2` is 1-pole if variable `z₁` (`Fin 2` index `1`) never appears. -/
def IsOnePole (P : Source2) : Prop :=
  ∀ e a s, coeffAt2 P e a s ≠ 0 → s 1 = 0

lemma isOnePole_zero : IsOnePole 0 := by
  intro e a s h; simp [coeffAt2] at h

lemma isOnePole_add {P Q : Source2} (hP : IsOnePole P) (hQ : IsOnePole Q) :
    IsOnePole (P + Q) := by
  intro e a s h
  simp only [coeffAt2, MvPolynomial.coeff_add, Polynomial.coeff_add] at h
  by_cases hp : coeffAt2 P e a s = 0
  · exact hQ e a s (by
      intro hq
      rw [coeffAt2] at hp hq
      exact h (by rw [hp, hq, add_zero]))
  · exact hP e a s hp

lemma isOnePole_neg {P : Source2} (hP : IsOnePole P) : IsOnePole (-P) := by
  intro e a s h
  apply hP e a s
  simp only [coeffAt2, MvPolynomial.coeff_neg, Polynomial.coeff_neg, neg_ne_zero] at h
  exact h

lemma isOnePole_smul {P : Source2} (c : L) (hP : IsOnePole P) : IsOnePole (c • P) := by
  intro e a s h
  apply hP e a s
  simp only [coeffAt2, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul] at h
  exact right_ne_zero_of_mul h

lemma isOnePole_of_rect {D w t u A : ℕ} {P : Source2} (hP : P ∈ TriRectAmbient D w t u A 0) :
    IsOnePole P := by
  intro e a s hnz
  by_contra hs1
  apply hnz
  have := hP e a s (fun hc => hs1 (Nat.le_zero.mp hc.2.2))
  exact this

lemma isOnePole_sourceHasse2_zero {P : Source2} (r : ℕ) (hP : IsOnePole P) :
    IsOnePole (sourceHasse2 0 r P) := by
  intro e a s hnz
  rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq] at hnz
  have h0 := right_ne_zero_of_mul hnz
  have hs := hP e a (s + Finsupp.single 0 r) h0
  simpa using hs

/-- Map `SeedPoly →+* MvPolynomial (Fin 4) (Polynomial L)` sending `z₀ ↦ X 3`, `z₁ ↦ 0`. -/
def seedToPoly4 : SeedPoly →+* MvPolynomial (Fin 4) (Polynomial L) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C) ![MvPolynomial.X 3, 0]

/-- Map `Source2 →+* MvPolynomial (Fin 4) (Polynomial L)` viewing `z₀` as `X 3` and `(Y, Z, E)` as `X 0, X 1, X 2`. -/
def toPoly4 : Source2 →+* MvPolynomial (Fin 4) (Polynomial L) :=
  MvPolynomial.eval₂Hom
    (Polynomial.eval₂RingHom seedToPoly4 (MvPolynomial.C Polynomial.X))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

/-- Inverse map `MvPolynomial (Fin 4) (Polynomial L) →+* Source2`. -/
def ofPoly4 : MvPolynomial (Fin 4) (Polynomial L) →+* Source2 :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (Polynomial.mapRingHom MvPolynomial.C))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
      MvPolynomial.C (Polynomial.C (MvPolynomial.X 0))]

lemma isOnePole_mul {P Q : Source2} (hP : IsOnePole P) (hQ : IsOnePole Q) :
    IsOnePole (P * Q) := by
  classical
  intro e a s hnz
  change (((P * Q).coeff e).coeff a).coeff s ≠ 0 at hnz
  rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum] at hnz
  obtain ⟨⟨e1, e2⟩, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum] at h1
  obtain ⟨⟨a1, a2⟩, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  rw [MvPolynomial.coeff_mul] at h2
  obtain ⟨⟨s1, s2⟩, hs12, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  rw [Finset.mem_antidiagonal] at hs12
  have hs1 : s1 1 = 0 := hP e1 a1 s1 (left_ne_zero_of_mul h3)
  have hs2 : s2 1 = 0 := hQ e2 a2 s2 (right_ne_zero_of_mul h3)
  rw [← hs12, Finsupp.add_apply, hs1, hs2]

lemma isOnePole_ofPoly4 (Q : MvPolynomial (Fin 4) (Polynomial L)) :
    IsOnePole (ofPoly4 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C f =>
    simp only [ofPoly4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom]
    intro e a s hnz
    change (((MvPolynomial.C (f.map MvPolynomial.C) : Source2).coeff e).coeff a).coeff s ≠ 0 at hnz
    rw [MvPolynomial.coeff_C] at hnz
    split_ifs at hnz with he
    · rw [Polynomial.coeff_map, MvPolynomial.coeff_C] at hnz
      split_ifs at hnz with hs
      · rw [← hs]; simp
      · exact (hnz rfl).elim
    · simp at hnz
  | add p q hp hq => rw [map_add]; exact isOnePole_add hp hq
  | mul_X p j hp =>
    rw [map_mul]
    refine isOnePole_mul hp ?_
    fin_cases j
    · change IsOnePole (ofPoly4 (MvPolynomial.X 0))
      have hX : ofPoly4 (MvPolynomial.X 0) = (MvPolynomial.X 0 : Source2) := by
        simp [ofPoly4]
      rw [hX]
      intro e a s hnz
      change (((MvPolynomial.X 0 : Source2).coeff e).coeff a).coeff s ≠ 0 at hnz
      rw [MvPolynomial.coeff_X'] at hnz
      split_ifs at hnz with he
      · rw [Polynomial.coeff_one] at hnz
        split_ifs at hnz with ha
        · rw [MvPolynomial.coeff_one] at hnz
          split_ifs at hnz with hs
          · rw [← hs]; simp
          · exact (hnz rfl).elim
        · simp at hnz
      · simp at hnz
    · change IsOnePole (ofPoly4 (MvPolynomial.X 1))
      have hX : ofPoly4 (MvPolynomial.X 1) = (MvPolynomial.X 1 : Source2) := by
        simp [ofPoly4]
      rw [hX]
      intro e a s hnz
      change (((MvPolynomial.X 1 : Source2).coeff e).coeff a).coeff s ≠ 0 at hnz
      rw [MvPolynomial.coeff_X'] at hnz
      split_ifs at hnz with he
      · rw [Polynomial.coeff_one] at hnz
        split_ifs at hnz with ha
        · rw [MvPolynomial.coeff_one] at hnz
          split_ifs at hnz with hs
          · rw [← hs]; simp
          · exact (hnz rfl).elim
        · simp at hnz
      · simp at hnz
    · change IsOnePole (ofPoly4 (MvPolynomial.X 2))
      have hX : ofPoly4 (MvPolynomial.X 2) = (MvPolynomial.X 2 : Source2) := by
        simp [ofPoly4]
      rw [hX]
      intro e a s hnz
      change (((MvPolynomial.X 2 : Source2).coeff e).coeff a).coeff s ≠ 0 at hnz
      rw [MvPolynomial.coeff_X'] at hnz
      split_ifs at hnz with he
      · rw [Polynomial.coeff_one] at hnz
        split_ifs at hnz with ha
        · rw [MvPolynomial.coeff_one] at hnz
          split_ifs at hnz with hs
          · rw [← hs]; simp
          · exact (hnz rfl).elim
        · simp at hnz
      · simp at hnz
    · change IsOnePole (ofPoly4 (MvPolynomial.X 3))
      have hX : ofPoly4 (MvPolynomial.X 3) = MvPolynomial.C (Polynomial.C (MvPolynomial.X 0)) := by
        simp [ofPoly4]
      rw [hX]
      intro e a s hnz
      change (((MvPolynomial.C (Polynomial.C (MvPolynomial.X 0)) : Source2).coeff e).coeff a).coeff s ≠ 0 at hnz
      rw [MvPolynomial.coeff_C] at hnz
      split_ifs at hnz with he
      · rw [Polynomial.coeff_C] at hnz
        split_ifs at hnz with ha
        · rw [MvPolynomial.coeff_X'] at hnz
          split_ifs at hnz with hs
          · rw [← hs]; simp
          · exact (hnz rfl).elim
        · simp at hnz
      · simp at hnz

lemma toPoly4_ofPoly4 (Q : MvPolynomial (Fin 4) (Polynomial L)) :
    toPoly4 (ofPoly4 Q) = Q := by
  have hhom : toPoly4.comp ofPoly4 = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro f
      simp only [RingHom.comp_apply, RingHom.id_apply, ofPoly4, MvPolynomial.eval₂Hom_C,
        Polynomial.coe_mapRingHom, toPoly4]
      induction f using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
      | monomial k c =>
        rw [Polynomial.map_monomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
        simp only [seedToPoly4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← map_pow, ← map_mul]
        congr 1; rw [Polynomial.C_mul_X_pow_eq_monomial]
    · intro j
      fin_cases j <;> simp [ofPoly4, toPoly4, seedToPoly4]
  exact RingHom.congr_fun hhom Q

lemma ofPoly4_toPoly4 {P : Source2} (hP : IsOnePole P) :
    ofPoly4 (toPoly4 P) = P := by
  classical
  have hmon (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) (c : L) (hs : s 1 = 0) :
      ofPoly4 (toPoly4 (MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s c)))) =
        MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s c)) := by
    have hs_eq : s = Finsupp.single (0 : Fin 2) (s 0) := by
      ext j; fin_cases j <;> simp [hs]
    rw [hs_eq]
    have hsrc : MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (s 0)) c)) =
        MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) *
          MvPolynomial.C (Polynomial.X ^ a) *
          MvPolynomial.C (Polynomial.C (MvPolynomial.X 0)) ^ (s 0) *
          MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 := by
      have h1 : (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (s 0)) c : SeedPoly) =
          MvPolynomial.C c * MvPolynomial.X 0 ^ s 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
      have h2 : (Polynomial.monomial a (MvPolynomial.C c * MvPolynomial.X 0 ^ s 0) : Polynomial SeedPoly) =
          Polynomial.C (MvPolynomial.C c) * Polynomial.X ^ a * Polynomial.C (MvPolynomial.X 0) ^ s 0 := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; ring
      rw [h1, h2, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
      simp only [map_mul, map_pow]; ring
    rw [hsrc]
    simp only [map_mul, map_pow]
    have hC1 : ofPoly4 (toPoly4 (MvPolynomial.C (Polynomial.C (MvPolynomial.C c)))) =
        MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) := by
      simp [toPoly4, seedToPoly4, ofPoly4]
    have hX : ofPoly4 (toPoly4 (MvPolynomial.C (Polynomial.X : Polynomial SeedPoly))) =
        MvPolynomial.C (Polynomial.X : Polynomial SeedPoly) := by
      simp [toPoly4, ofPoly4]
    have hZ0 : ofPoly4 (toPoly4 (MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 : SeedPoly)))) =
        MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 : SeedPoly)) := by
      simp [toPoly4, seedToPoly4, ofPoly4]
    have hY0 : ofPoly4 (toPoly4 (MvPolynomial.X 0 : Source2)) = MvPolynomial.X 0 := by
      simp [toPoly4, ofPoly4]
    have hY1 : ofPoly4 (toPoly4 (MvPolynomial.X 1 : Source2)) = MvPolynomial.X 1 := by
      simp [toPoly4, ofPoly4]
    have hY2 : ofPoly4 (toPoly4 (MvPolynomial.X 2 : Source2)) = MvPolynomial.X 2 := by
      simp [toPoly4, ofPoly4]
    rw [hC1, hX, hZ0, hY0, hY1, hY2]
  have hPsum : P = ∑ e ∈ P.support, ∑ a ∈ (P.coeff e).support, ∑ s ∈ ((P.coeff e).coeff a).support,
      MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s (coeffAt2 P e a s))) := by
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_sum]
    by_cases he : e ∈ P.support
    · rw [Finset.sum_eq_single e]
      · apply Polynomial.ext; intro a
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        by_cases ha : a ∈ (P.coeff e).support
        · rw [Finset.sum_eq_single a]
          · apply MvPolynomial.ext; intro s
            rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
            by_cases hs : s ∈ ((P.coeff e).coeff a).support
            · rw [Finset.sum_eq_single s]
              · simp [coeffAt2]
              · intro s' _ hs'; simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, hs']
              · intro h'; exact (h' hs).elim
            · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hs]
              intro s' hs'; simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial,
                show s' ≠ s from fun h => hs (h ▸ hs')]
          · intro a' _ ha'
            rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
            exact Finset.sum_eq_zero fun _ _ => by simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, ha']
          · intro h'; exact (h' ha).elim
        · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp ha]
          intro a' ha'
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          exact Finset.sum_eq_zero fun _ _ => by
            simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial,
              show a' ≠ a from fun h => ha (h ▸ ha')]
      · intro e' _ he'
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun _ _ => by
          rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero fun _ _ => by simp [MvPolynomial.coeff_monomial, he']
      · intro h'; exact (h' he).elim
    · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he]
      intro e' he'
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun _ _ => by
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun _ _ => by
          simp [MvPolynomial.coeff_monomial, show e' ≠ e from fun h => he (h ▸ he')]
  conv_lhs => rw [hPsum]
  rw [map_sum, map_sum]
  conv_rhs => rw [hPsum]
  apply Finset.sum_congr rfl; intro e _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl; intro s hs
  exact hmon e a s (coeffAt2 P e a s) (hP e a s (MvPolynomial.mem_support_iff.mp hs))

lemma toPoly4_eq_zero_iff {P : Source2} (hP : IsOnePole P) :
    toPoly4 P = 0 ↔ P = 0 :=
  ⟨fun h => by rw [← ofPoly4_toPoly4 hP, h, map_zero], fun h => by rw [h, map_zero]⟩

lemma coeff_toPoly4 {P : Source2} (hP : IsOnePole P) (m : Fin 4 →₀ ℕ) (a : ℕ) :
    ((toPoly4 P).coeff m).coeff a =
      coeffAt2 P (jetMon3 (m 0) (m 1) (m 2)) a (Finsupp.single 0 (m 3)) := by
  classical
  have hrec : P = ofPoly4 (toPoly4 P) := (ofPoly4_toPoly4 hP).symm
  conv_rhs => rw [hrec]
  set Q := toPoly4 P
  have hQ : Q = ∑ d ∈ Q.support, ∑ b ∈ (Q.coeff d).support,
      MvPolynomial.monomial d (Polynomial.monomial b ((Q.coeff d).coeff b)) := by
    apply MvPolynomial.ext; intro d
    rw [MvPolynomial.coeff_sum]
    by_cases hd : d ∈ Q.support
    · rw [Finset.sum_eq_single d]
      · apply Polynomial.ext; intro b
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        by_cases hb : b ∈ (Q.coeff d).support
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, hb']
          · intro h'; exact (h' hb).elim
        · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hb]
          intro b' hb'; simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial,
            show b' ≠ b from fun h => hb (h ▸ hb')]
      · intro d' _ hd'
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun _ _ => by simp [MvPolynomial.coeff_monomial, hd']
      · intro h'; exact (h' hd).elim
    · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hd]
      intro d' hd'
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun _ _ => by
        simp [MvPolynomial.coeff_monomial, show d' ≠ d from fun h => hd (h ▸ hd')]
  have hofMon (d : Fin 4 →₀ ℕ) (b : ℕ) (c : L) :
      ofPoly4 (MvPolynomial.monomial d (Polynomial.monomial b c)) =
        MvPolynomial.monomial (jetMon3 (d 0) (d 1) (d 2))
          (Polynomial.monomial b (MvPolynomial.monomial (Finsupp.single 0 (d 3)) c)) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_four]
    simp only [ofPoly4, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_monomial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have h1 : (MvPolynomial.monomial (jetMon3 (d 0) (d 1) (d 2))
        (Polynomial.monomial b (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (d 3)) c)) : Source2) =
        MvPolynomial.C (Polynomial.monomial b (MvPolynomial.C c)) *
          MvPolynomial.C (Polynomial.C (MvPolynomial.X 0)) ^ d 3 *
          MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 := by
      have ha : (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (d 3)) c : SeedPoly) =
          MvPolynomial.C c * MvPolynomial.X 0 ^ d 3 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
      have hb : (Polynomial.monomial b (MvPolynomial.C c * MvPolynomial.X 0 ^ d 3) : Polynomial SeedPoly) =
          Polynomial.monomial b (MvPolynomial.C c) * Polynomial.C (MvPolynomial.X 0) ^ d 3 := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul, map_pow]; ring
      rw [ha, hb, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
      simp only [jetMon3_zero, jetMon3_one, jetMon3_two, map_mul, map_pow]
      ring
    rw [h1]; ring
  conv_rhs => rw [hQ, map_sum]
  change ((Q.coeff m).coeff a) =
    (((∑ d ∈ Q.support, ofPoly4 (∑ b ∈ (Q.coeff d).support,
      MvPolynomial.monomial d (Polynomial.monomial b ((Q.coeff d).coeff b)))).coeff
        (jetMon3 (m 0) (m 1) (m 2))).coeff a).coeff (Finsupp.single 0 (m 3))
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  have hterm (d : Fin 4 →₀ ℕ) :
      (((ofPoly4 (∑ b ∈ (Q.coeff d).support,
        MvPolynomial.monomial d (Polynomial.monomial b ((Q.coeff d).coeff b)))).coeff
          (jetMon3 (m 0) (m 1) (m 2))).coeff a).coeff (Finsupp.single 0 (m 3)) =
      if d = m then (Q.coeff m).coeff a else 0 := by
    rw [map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    have hinner (b : ℕ) :
        (((ofPoly4 (MvPolynomial.monomial d (Polynomial.monomial b ((Q.coeff d).coeff b)))).coeff
          (jetMon3 (m 0) (m 1) (m 2))).coeff a).coeff (Finsupp.single 0 (m 3)) =
        if d = m ∧ b = a then (Q.coeff d).coeff b else 0 := by
      rw [hofMon, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply, if_pos h2.2, MvPolynomial.coeff_monomial,
          if_pos (by rw [h2.1])]
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with hba
        · rw [MvPolynomial.coeff_monomial]
          split_ifs with hd3
          · exfalso; apply h2; refine ⟨?_, hba⟩
            ext j; fin_cases j
            · exact congrArg (fun f : Fin 3 →₀ ℕ => f 0) h1
            · exact congrArg (fun f : Fin 3 →₀ ℕ => f 1) h1
            · exact congrArg (fun f : Fin 3 →₀ ℕ => f 2) h1
            · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hd3
          · rfl
        · simp
      · exfalso; apply h1; rw [h2.1]
      · simp
    rw [Finset.sum_congr rfl (fun b _ => hinner b)]
    split_ifs with hdm
    · subst hdm
      by_cases ha : a ∈ (Q.coeff d).support
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro h'; exact (h' ha).elim
      · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp ha]
        intro b hb; simp [show b ≠ a from fun h => ha (h ▸ hb)]
    · exact Finset.sum_eq_zero fun b _ => by simp [hdm]
  rw [Finset.sum_congr rfl (fun d _ => hterm d)]
  by_cases hm : m ∈ Q.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro d _ hdm; simp [hdm]
    · intro h'; exact (h' hm).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hm, Polynomial.coeff_zero]
    intro d hd; simp [show d ≠ m from fun h => hm (h ▸ hd)]

/-- Primitivity in `L[X][Y, Z, E, z₀]`: nonzero and no irreducible `q ∈ Polynomial L` divides `toPoly4 θ`. -/
def IsPrimitiveX (θ : Source2) : Prop :=
  θ ≠ 0 ∧ ∀ q : Polynomial L, Irreducible q → ¬ (MvPolynomial.C q : MvPolynomial (Fin 4) (Polynomial L)) ∣ toPoly4 θ

/-- **Gauss's Lemma for `IsOnePole` polynomials:**
If `θ` is primitive in `L[X]` and `θ ∣ M` over `K_X = FractionRing (Polynomial L)`,
then `M = θ * Q` for some `IsOnePole Q` in `Source2`. -/
theorem gauss_lemma_onePole {θ M : Source2} (hθ1 : IsOnePole θ) (hM1 : IsOnePole M)
    (hprim : IsPrimitiveX θ)
    (hdvd : MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
      MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 M)) :
    ∃ Q : Source2, IsOnePole Q ∧ M = θ * Q := by
  classical
  let Kx := FractionRing (Polynomial L)
  let inc : Polynomial L →+* Kx := algebraMap (Polynomial L) Kx
  obtain ⟨Q_frac, hQ_frac⟩ := hdvd
  -- Clear denominators of all coefficients of `Q_frac`!
  have hclear : ∀ S : Finset (Fin 4 →₀ ℕ),
      ∃ (d : Polynomial L) (Q0 : MvPolynomial (Fin 4) (Polynomial L)),
        d ≠ 0 ∧ ∀ m ∈ S, inc d * Q_frac.coeff m = inc (Q0.coeff m) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, 0, one_ne_zero, fun _ hm => by simp at hm⟩
    | @insert m0 S hm0 ih =>
      obtain ⟨d1, Q1, hd1, h1⟩ := ih
      obtain ⟨a0, b0, hb0_mem, hq0⟩ := IsFractionRing.div_surjective (A := Polynomial L) (Q_frac.coeff m0)
      have hb0 : b0 ≠ 0 := nonZeroDivisors.ne_zero hb0_mem
      refine ⟨d1 * b0, MvPolynomial.C b0 * Q1 +
          MvPolynomial.monomial m0 (d1 * a0 - b0 * Q1.coeff m0),
        mul_ne_zero hd1 hb0, ?_⟩
      intro m hm
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | hmS
      · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
          if_pos rfl, map_add, map_sub, map_mul, map_mul, map_mul, ← hq0]
        have hb0' : inc b0 ≠ 0 := fun h => hb0 (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
        dsimp only [inc, Kx] at hb0' ⊢
        field_simp [hb0']; ring
      · have hne : m0 ≠ m := fun h => hm0 (h ▸ hmS)
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
          if_neg hne, add_zero, map_mul, map_mul, mul_right_comm, h1 m hmS, mul_comm]
  obtain ⟨d, Q0_raw, hd_ne, hQ0_raw⟩ := hclear Q_frac.support
  let Q0 : MvPolynomial (Fin 4) (Polynomial L) :=
    ∑ m ∈ Q_frac.support, MvPolynomial.monomial m (Q0_raw.coeff m)
  have hQ0_coeff (m : Fin 4 →₀ ℕ) : inc d * Q_frac.coeff m = inc (Q0.coeff m) := by
    dsimp only [Q0]; rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with hm
    · exact hQ0_raw m (MvPolynomial.mem_support_iff.mpr hm)
    · rw [not_not.mp hm, mul_zero, map_zero]
  have hQ_clear : MvPolynomial.C d * toPoly4 M = toPoly4 θ * Q0 := by
    have hinj : Function.Injective (MvPolynomial.map inc : MvPolynomial (Fin 4) (Polynomial L) →+* MvPolynomial (Fin 4) Kx) :=
      MvPolynomial.map_injective inc (IsFractionRing.injective (Polynomial L) Kx)
    apply hinj
    rw [map_mul, map_mul, MvPolynomial.map_C, hQ_frac]
    have hQ0_eq : MvPolynomial.map inc Q0 = MvPolynomial.C (inc d) * Q_frac := by
      apply MvPolynomial.ext; intro m
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
      exact (hQ0_coeff m).symm
    rw [hQ0_eq]; ring
  -- Now cancel `d` by strong induction on `d.natDegree`!
  have hcancel : ∀ n : ℕ, ∀ (d0 : Polynomial L) (Q1 : MvPolynomial (Fin 4) (Polynomial L)),
      d0 ≠ 0 → d0.natDegree ≤ n → MvPolynomial.C d0 * toPoly4 M = toPoly4 θ * Q1 →
      ∃ Q2 : MvPolynomial (Fin 4) (Polynomial L), toPoly4 M = toPoly4 θ * Q2 := by
    intro n
    induction n with
    | zero =>
      intro d0 Q1 hd0 hdeg heq
      have hconst : d0 = Polynomial.C (d0.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
      have hc0 : d0.coeff 0 ≠ 0 := fun h => hd0 (by rw [hconst, h, map_zero])
      refine ⟨MvPolynomial.C (Polynomial.C (d0.coeff 0)⁻¹) * Q1, ?_⟩
      have hmul := congrArg (MvPolynomial.C (Polynomial.C (d0.coeff 0)⁻¹) * ·) heq
      have hinv_d0 : Polynomial.C (d0.coeff 0)⁻¹ * d0 = 1 := by
        conv_lhs => arg 2; rw [hconst]
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      rw [← mul_assoc, ← map_mul, hinv_d0, map_one, one_mul] at hmul
      rw [hmul]; ring
    | succ n ih =>
      intro d0 Q1 hd0 hdeg heq
      by_cases h0 : d0.natDegree = 0
      · exact ih d0 Q1 hd0 (by omega) heq
      · obtain ⟨q, hq_irr, hq_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero h0)
        obtain ⟨d1, hd1⟩ := hq_dvd
        have hd1_ne : d1 ≠ 0 := fun h => hd0 (by rw [hd1, h, mul_zero])
        have hq_ne : q ≠ 0 := hq_irr.ne_zero
        -- Work in the quotient field `Fq := Polynomial L ⧸ Ideal.span {q}`!
        haveI hmax : (Ideal.span {q} : Ideal (Polynomial L)).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible hq_irr
        let mk : Polynomial L →+* Polynomial L ⧸ Ideal.span {q} := Ideal.Quotient.mk _
        have hprod0 : MvPolynomial.map mk (toPoly4 θ) * MvPolynomial.map mk Q1 = 0 := by
          rw [← map_mul, ← heq, map_mul, MvPolynomial.map_C, hd1, map_mul]
          have hq0 : mk q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton q))
          rw [hq0, zero_mul, map_zero, zero_mul]
        have hθ_nz : MvPolynomial.map mk (toPoly4 θ) ≠ 0 := by
          intro hz
          apply hprim.2 q hq_irr
          refine ⟨∑ m ∈ (toPoly4 θ).support, MvPolynomial.monomial m ((toPoly4 θ).coeff m / q), ?_⟩
          apply MvPolynomial.ext; intro m
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
          split_ifs with hm
          · have hqm : mk ((toPoly4 θ).coeff m) = 0 := by
              have := congrArg (fun p : MvPolynomial (Fin 4) (Polynomial L ⧸ Ideal.span {q}) => p.coeff m) hz
              simpa [MvPolynomial.coeff_map] using this
            have hdvd_m : q ∣ (toPoly4 θ).coeff m := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqm)
            exact (EuclideanDomain.mul_div_cancel' hq_ne hdvd_m).symm
          · rw [mul_zero]; exact (not_not.mp hm)
        have hQ1_zero : MvPolynomial.map mk Q1 = 0 :=
          (mul_eq_zero.mp hprod0).resolve_left hθ_nz
        -- Hence `C q ∣ Q1`!
        have hq_dvd_Q1 : MvPolynomial.C q ∣ Q1 := by
          refine ⟨∑ m ∈ Q1.support, MvPolynomial.monomial m (Q1.coeff m / q), ?_⟩
          apply MvPolynomial.ext; intro m
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
          split_ifs with hm
          · have hqm : mk (Q1.coeff m) = 0 := by
              have := congrArg (fun p : MvPolynomial (Fin 4) (Polynomial L ⧸ Ideal.span {q}) => p.coeff m) hQ1_zero
              simpa [MvPolynomial.coeff_map] using this
            have hdvd_m : q ∣ Q1.coeff m := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqm)
            exact (EuclideanDomain.mul_div_cancel' hq_ne hdvd_m).symm
          · rw [mul_zero]; exact (not_not.mp hm)
        obtain ⟨Q2, hQ2⟩ := hq_dvd_Q1
        have heq2 : MvPolynomial.C d1 * toPoly4 M = toPoly4 θ * Q2 := by
          have h1 : MvPolynomial.C q * (MvPolynomial.C d1 * toPoly4 M) =
              MvPolynomial.C q * (toPoly4 θ * Q2) := by
            calc MvPolynomial.C q * (MvPolynomial.C d1 * toPoly4 M)
                = MvPolynomial.C (q * d1) * toPoly4 M := by rw [map_mul, mul_assoc]
              _ = toPoly4 θ * (MvPolynomial.C q * Q2) := by rw [← hd1, ← hQ2, heq]
              _ = MvPolynomial.C q * (toPoly4 θ * Q2) := by ring
          exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hq_ne) h1
        have hq_deg : 0 < q.natDegree := by
          by_contra hq0
          have hconst : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
          have hc0 : q.coeff 0 ≠ 0 := fun h => hq_ne (by rw [hconst, h, map_zero])
          exact hq_irr.not_isUnit (hconst ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
        have hd1_deg : d1.natDegree ≤ n := by
          have := Polynomial.natDegree_mul hq_ne hd1_ne
          rw [← hd1] at this; omega
        exact ih d1 Q2 hd1_ne hd1_deg heq2
  obtain ⟨Q2, hQ2⟩ := hcancel d.natDegree d Q0 hd_ne le_rfl hQ_clear
  refine ⟨ofPoly4 Q2, isOnePole_ofPoly4 Q2, ?_⟩
  rw [← ofPoly4_toPoly4 hM1, hQ2, map_mul, ofPoly4_toPoly4 hθ1]

/-! #### Additive Top-Weight Lemma & Cofactor Ambient Membership -/

/-- Flatten a 1-pole polynomial into `MvPolynomial (Fin 5) L`:
indices `0, 1, 2` are `Y, Z, E`, index `3` is `z₀`, index `4` is `X`. -/
def toPoly5 : Source2 →+* MvPolynomial (Fin 5) L :=
  (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 4))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3]).comp toPoly4

lemma coeff_toPoly5 {P : Source2} (hP : IsOnePole P) (m : Fin 5 →₀ ℕ) :
    (toPoly5 P).coeff m =
      coeffAt2 P (jetMon3 (m 0) (m 1) (m 2)) (m 4) (Finsupp.single 0 (m 3)) := by
  classical
  let m4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
  have hm4_eq : ((toPoly4 P).coeff m4).coeff (m 4) =
      coeffAt2 P (jetMon3 (m 0) (m 1) (m 2)) (m 4) (Finsupp.single 0 (m 3)) := by
    simpa [m4] using coeff_toPoly4 hP m4 (m 4)
  rw [← hm4_eq]
  set Q := toPoly4 P
  change (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 4))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3] Q).coeff m =
    (Q.coeff m4).coeff (m 4)
  let Φ : MvPolynomial (Fin 4) (Polynomial L) →+* MvPolynomial (Fin 5) L :=
    MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 4))
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3]
  have hmon (d : Fin 4 →₀ ℕ) (f : Polynomial L) :
      (Φ (MvPolynomial.monomial d f)).coeff m = if d = m4 then f.coeff (m 4) else 0 := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, MvPolynomial.coeff_add, hp, hq]; split_ifs <;> simp
    | monomial b c =>
      have h1 : Φ (MvPolynomial.monomial d (Polynomial.monomial b c)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2, d 3, b]) c := by
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four]
        simp only [Φ, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
        simp only [mul_one]
        apply congrArg (fun u => MvPolynomial.monomial u c)
        ext j; fin_cases j <;> simp
      rw [h1, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hdm : d = m4
      · by_cases hbm : b = m 4
        · have hA : Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2, d 3, b] = m := by
            ext j; fin_cases j
            · simpa [m4] using congrArg (fun f : Fin 4 →₀ ℕ => f 0) hdm
            · simpa [m4] using congrArg (fun f : Fin 4 →₀ ℕ => f 1) hdm
            · simpa [m4] using congrArg (fun f : Fin 4 →₀ ℕ => f 2) hdm
            · simpa [m4] using congrArg (fun f : Fin 4 →₀ ℕ => f 3) hdm
            · exact hbm
          rw [if_pos hA, if_pos hdm, if_pos hbm]
        · have hA : Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2, d 3, b] ≠ m := by
            intro h; exact hbm (by simpa using congrArg (fun f : Fin 5 →₀ ℕ => f 4) h)
          rw [if_neg hA, if_pos hdm, if_neg hbm]
      · have hA : Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2, d 3, b] ≠ m := by
          intro h; apply hdm; ext j; fin_cases j
          · simpa [m4] using congrArg (fun f : Fin 5 →₀ ℕ => f 0) h
          · simpa [m4] using congrArg (fun f : Fin 5 →₀ ℕ => f 1) h
          · simpa [m4] using congrArg (fun f : Fin 5 →₀ ℕ => f 2) h
          · simpa [m4] using congrArg (fun f : Fin 5 →₀ ℕ => f 3) h
        rw [if_neg hA, if_neg hdm]
  conv_lhs => rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_congr rfl (fun d _ => hmon d (Q.coeff d))]
  by_cases hm : m4 ∈ Q.support
  · rw [Finset.sum_eq_single m4]
    · simp
    · intro d _ hdm; simp [hdm]
    · intro h'; exact (h' hm).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hm, Polynomial.coeff_zero]
    intro d hd; simp [show d ≠ m4 from fun h => hm (h ▸ hd)]

/-- **Universal Additive Top-Weight Equality on `MvPolynomial σ L`:**
For any additive functional `φ : (σ →₀ ℕ) → ℤ` and nonzero `P, Q`,
`max_{m ∈ (P * Q).support} φ m = max_{m ∈ P.support} φ m + max_{m ∈ Q.support} φ m`. -/
theorem max_weight_mul {σ : Type*} [DecidableEq σ] (φ : (σ →₀ ℕ) → ℤ)
    (hφ : ∀ a b, φ (a + b) = φ a + φ b)
    {P Q : MvPolynomial σ L} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).support.sup' (MvPolynomial.support_nonempty.mpr (mul_ne_zero hP hQ)) φ =
      P.support.sup' (MvPolynomial.support_nonempty.mpr hP) φ +
        Q.support.sup' (MvPolynomial.support_nonempty.mpr hQ) φ := by
  classical
  set hPs := MvPolynomial.support_nonempty.mpr hP
  set hQs := MvPolynomial.support_nonempty.mpr hQ
  set hPQs := MvPolynomial.support_nonempty.mpr (mul_ne_zero hP hQ)
  set MP := P.support.sup' hPs φ
  set MQ := Q.support.sup' hQs φ
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro m hm
    have hmem := MvPolynomial.support_mul P Q hm
    rw [Finset.mem_add] at hmem
    obtain ⟨a, ha, b, hb, rfl⟩ := hmem
    rw [hφ]
    exact add_le_add (Finset.le_sup' φ ha) (Finset.le_sup' φ hb)
  · let Ptop : MvPolynomial σ L :=
      ∑ a ∈ P.support.filter (fun a => φ a = MP), MvPolynomial.monomial a (P.coeff a)
    let Qtop : MvPolynomial σ L :=
      ∑ b ∈ Q.support.filter (fun b => φ b = MQ), MvPolynomial.monomial b (Q.coeff b)
    have hPtop_coeff (a : σ →₀ ℕ) : Ptop.coeff a = if φ a = MP then P.coeff a else 0 := by
      dsimp only [Ptop]; rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter,
        MvPolynomial.mem_support_iff]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 h1.2).elim
      · by_contra hne; exact h1 ⟨fun h => hne h.symm, h2⟩
      · rfl
    have hQtop_coeff (b : σ →₀ ℕ) : Qtop.coeff b = if φ b = MQ then Q.coeff b else 0 := by
      dsimp only [Qtop]; rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter,
        MvPolynomial.mem_support_iff]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 h1.2).elim
      · by_contra hne; exact h1 ⟨fun h => hne h.symm, h2⟩
      · rfl
    have hPtop_ne : Ptop ≠ 0 := by
      obtain ⟨a0, ha0, hφa0⟩ := Finset.exists_mem_eq_sup' hPs φ
      intro hz
      have hc := congrArg (fun p : MvPolynomial σ L => p.coeff a0) hz
      rw [hPtop_coeff, if_pos hφa0.symm, MvPolynomial.coeff_zero] at hc
      exact MvPolynomial.mem_support_iff.mp ha0 hc
    have hQtop_ne : Qtop ≠ 0 := by
      obtain ⟨b0, hb0, hφb0⟩ := Finset.exists_mem_eq_sup' hQs φ
      intro hz
      have hc := congrArg (fun p : MvPolynomial σ L => p.coeff b0) hz
      rw [hQtop_coeff, if_pos hφb0.symm, MvPolynomial.coeff_zero] at hc
      exact MvPolynomial.mem_support_iff.mp hb0 hc
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hPtop_ne hQtop_ne)
    have hm_add := MvPolynomial.support_mul Ptop Qtop hm
    rw [Finset.mem_add] at hm_add
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := hm_add
    have hφa1 : φ a1 = MP := by
      by_contra hne
      have := MvPolynomial.mem_support_iff.mp ha1
      rw [hPtop_coeff, if_neg hne] at this; exact this rfl
    have hφb1 : φ b1 = MQ := by
      by_contra hne
      have := MvPolynomial.mem_support_iff.mp hb1
      rw [hQtop_coeff, if_neg hne] at this; exact this rfl
    have hcoeff_eq : (P * Q).coeff (a1 + b1) = (Ptop * Qtop).coeff (a1 + b1) := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl; rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      rw [hPtop_coeff, hQtop_coeff]
      by_cases ha : a ∈ P.support
      · by_cases hb : b ∈ Q.support
        · have hleA : φ a ≤ MP := Finset.le_sup' φ ha
          have hleB : φ b ≤ MQ := Finset.le_sup' φ hb
          have hsum : φ a + φ b = MP + MQ := by
            rw [← hφ, hab, hφ, hφa1, hφb1]
          have hfa : φ a = MP := by omega
          have hfb : φ b = MQ := by omega
          rw [if_pos hfa, if_pos hfb]
        · rw [MvPolynomial.notMem_support_iff.mp hb]; split_ifs <;> simp
      · rw [MvPolynomial.notMem_support_iff.mp ha]; split_ifs <;> simp
    have hm_PQ : a1 + b1 ∈ (P * Q).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_eq]
      exact MvPolynomial.mem_support_iff.mp hm
    calc MP + MQ = φ (a1 + b1) := by rw [hφ, hφa1, hφb1]
      _ ≤ (P * Q).support.sup' hPQs φ := Finset.le_sup' φ hm_PQ

/-- Exact weighted degree `wt_k(θ)` for a nonzero `IsOnePole θ`. -/
def exactCaps (k : ℕ) (θ : Source2) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let P5 := toPoly5 θ
  (P5.support.sup (fun m => m 0 + m 1 + m 2),
   P5.support.sup (fun m => m 1 + 2 * m 2),
   P5.support.sup (fun m => m 2),
   P5.support.sup (fun m => m 3),
   P5.support.sup (fun m => m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2)))

lemma toPoly5_ne_zero {P : Source2} (hP1 : IsOnePole P) (hPne : P ≠ 0) : toPoly5 P ≠ 0 := by
  intro hz
  apply hPne
  apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
  change coeffAt2 P e a s = 0
  by_cases hs1 : s 1 = 0
  · let m : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, s 0, a]
    have hc := congrArg (fun p : MvPolynomial (Fin 5) L => p.coeff m) hz
    rw [coeff_toPoly5 hP1, MvPolynomial.coeff_zero] at hc
    have he : jetMon3 (m 0) (m 1) (m 2) = e := by ext j; fin_cases j <;> simp [m, jetMon3]
    have hs : Finsupp.single (0 : Fin 2) (m 3) = s := by ext j; fin_cases j <;> simp [m, hs1]
    rw [he, hs] at hc
    exact hc
  · by_contra hnz; exact hs1 (hP1 e a s hnz)

/-- **Cofactor Ambient Membership:**
If `θ` has exact caps `(d, r, h, a, H)` (at degree cap `k ≥ 2`) and `θ * Q ∈ TriWeightedAmbient D w w u A 0 k W`,
with `Q ≠ 0`, `IsOnePole θ`, `IsOnePole Q`, then `Q ∈ TriWeightedAmbient (D - d) (w - r) (w - r) (u - h) (A - a) 0 k (W - H)`. -/
theorem cofactor_mem_triWeightedAmbient {D w u A k W : ℕ} (hk : 2 ≤ k)
    {θ Q : Source2} (hθ1 : IsOnePole θ) (hθne : θ ≠ 0) (hQ1 : IsOnePole Q) (hQne : Q ≠ 0)
    (hprod : θ * Q ∈ TriWeightedAmbient D w w u A 0 k W) :
    let (d, r, h, a, H) := exactCaps k θ
    d ≤ D ∧ r ≤ w ∧ h ≤ u ∧ a ≤ A ∧ H < W ∧
    Q ∈ TriWeightedAmbient (D - d) (w - r) (w - r) (u - h) (A - a) 0 k (W - H) := by
  classical
  dsimp only [exactCaps]
  set P5 := toPoly5 θ
  set Q5 := toPoly5 Q
  have hP5 : P5 ≠ 0 := toPoly5_ne_zero hθ1 hθne
  have hQ5 : Q5 ≠ 0 := toPoly5_ne_zero hQ1 hQne
  have hPQ5 : P5 * Q5 = toPoly5 (θ * Q) := (map_mul toPoly5 θ Q).symm
  have hPQ1 : IsOnePole (θ * Q) := isOnePole_mul hθ1 hQ1
  -- Bounds on every `m ∈ (P5 * Q5).support` from `hprod`:
  have hPQ_bd : ∀ m ∈ (P5 * Q5).support,
      m 0 + m 1 + m 2 ≤ D ∧ m 1 + 2 * m 2 ≤ w ∧ m 2 ≤ u ∧ m 3 ≤ A ∧
      m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2) < W := by
    intro m hm
    rw [hPQ5, MvPolynomial.mem_support_iff, coeff_toPoly5 hPQ1] at hm
    by_contra hnot
    apply hm
    have htri := hprod (jetMon3 (m 0) (m 1) (m 2)) (m 4) (Finsupp.single 0 (m 3))
    apply htri
    rintro ⟨⟨hD, _, hu, hw⟩, ⟨hA, _⟩, hW⟩
    simp only [grade2, jetOrder2, jetMon3_zero, jetMon3_one, jetMon3_two,
      Finsupp.single_eq_same] at hD hu hw hA hW
    have hwt : m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2) < W := by
      have h12 : m 1 + 2 * m 2 ≤ k * (m 0 + m 1 + m 2) := by nlinarith
      have hkm : (m 0 + m 1 + m 2) * k = k * (m 0 + m 1 + m 2) := mul_comm _ _
      omega
    exact hnot ⟨hD, hw, hu, hA, hwt⟩
  have hsup_eq (φ : (Fin 5 →₀ ℕ) → ℕ) (hφ : ∀ x y, φ (x + y) = φ x + φ y) :
      P5.support.sup φ + Q5.support.sup φ = (P5 * Q5).support.sup φ := by
    have hZ := max_weight_mul (fun m => (φ m : ℤ)) (fun x y => by rw [hφ]; push_cast; rfl) hP5 hQ5
    have hcast (S : Finset (Fin 5 →₀ ℕ)) (hS : S.Nonempty) :
        S.sup' hS (fun m => (φ m : ℤ)) = ((S.sup φ : ℕ) : ℤ) := by
      rw [← Finset.sup'_eq_sup hS]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro m hm; exact_mod_cast Finset.le_sup' φ hm
      · obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hS φ
        rw [hmax]; exact Finset.le_sup' (fun m => (φ m : ℤ)) hm0
    rw [hcast _ (MvPolynomial.support_nonempty.mpr (mul_ne_zero hP5 hQ5)),
      hcast _ (MvPolynomial.support_nonempty.mpr hP5),
      hcast _ (MvPolynomial.support_nonempty.mpr hQ5)] at hZ
    omega
  have hd_sum := hsup_eq (fun m => m 0 + m 1 + m 2) (fun x y => by simp; ring)
  have hr_sum := hsup_eq (fun m => m 1 + 2 * m 2) (fun x y => by simp; ring)
  have hh_sum := hsup_eq (fun m => m 2) (fun x y => by simp)
  have ha_sum := hsup_eq (fun m => m 3) (fun x y => by simp)
  have hwt_sum :
      P5.support.sup (fun m => m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2)) +
      Q5.support.sup (fun m => m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2)) =
      (P5 * Q5).support.sup (fun m => m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2)) := by
    refine hsup_eq (fun m => m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2)) (fun x y => ?_)
    have hx : x 1 + 2 * x 2 ≤ k * (x 0 + x 1 + x 2) := by nlinarith
    have hy : y 1 + 2 * y 2 ≤ k * (y 0 + y 1 + y 2) := by nlinarith
    simp only [Finsupp.add_apply]
    have hmul : k * (x 0 + y 0 + (x 1 + y 1) + (x 2 + y 2)) =
        k * (x 0 + x 1 + x 2) + k * (y 0 + y 1 + y 2) := by ring
    omega
  have hne_PQ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hP5 hQ5)
  have hD_le : (P5 * Q5).support.sup (fun m => m 0 + m 1 + m 2) ≤ D :=
    Finset.sup_le fun m hm => (hPQ_bd m hm).1
  have hw_le : (P5 * Q5).support.sup (fun m => m 1 + 2 * m 2) ≤ w :=
    Finset.sup_le fun m hm => (hPQ_bd m hm).2.1
  have hu_le : (P5 * Q5).support.sup (fun m => m 2) ≤ u :=
    Finset.sup_le fun m hm => (hPQ_bd m hm).2.2.1
  have hA_le : (P5 * Q5).support.sup (fun m => m 3) ≤ A :=
    Finset.sup_le fun m hm => (hPQ_bd m hm).2.2.2.1
  have hW_lt : (P5 * Q5).support.sup (fun m => m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2)) < W := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hne_PQ (fun m => m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2))
    rw [← Finset.sup'_eq_sup hne_PQ, hmax]
    exact (hPQ_bd m0 hm0).2.2.2.2
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro e aX s hnot
  by_contra hnz
  apply hnot
  have hs1 : s 1 = 0 := hQ1 e aX s hnz
  let m : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, s 0, aX]
  have hm_mem : m ∈ Q5.support := by
    rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hQ1]
    have he : jetMon3 (m 0) (m 1) (m 2) = e := by ext j; fin_cases j <;> simp [m, jetMon3]
    have hs : Finsupp.single (0 : Fin 2) (m 3) = s := by ext j; fin_cases j <;> simp [m, hs1]
    rw [he, hs]; exact hnz
  have hmd : e 0 + e 1 + e 2 ≤ Q5.support.sup (fun m => m 0 + m 1 + m 2) :=
    Finset.le_sup (f := fun m : Fin 5 →₀ ℕ => m 0 + m 1 + m 2) hm_mem
  have hmr : e 1 + 2 * e 2 ≤ Q5.support.sup (fun m => m 1 + 2 * m 2) :=
    Finset.le_sup (f := fun m : Fin 5 →₀ ℕ => m 1 + 2 * m 2) hm_mem
  have hmh : e 2 ≤ Q5.support.sup (fun m => m 2) :=
    Finset.le_sup (f := fun m : Fin 5 →₀ ℕ => m 2) hm_mem
  have hma : s 0 ≤ Q5.support.sup (fun m => m 3) :=
    Finset.le_sup (f := fun m : Fin 5 →₀ ℕ => m 3) hm_mem
  have hmwt : aX + k * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) ≤
      Q5.support.sup (fun m => m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2)) :=
    Finset.le_sup (f := fun m : Fin 5 →₀ ℕ => m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2)) hm_mem
  have h12 : e 1 + 2 * e 2 ≤ k * (e 0 + e 1 + e 2) := by nlinarith
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  unfold grade2 jetOrder2
  have hkm : (e 0 + e 1 + e 2) * k = k * (e 0 + e 1 + e 2) := mul_comm _ _
  omega

/-- Upper bound on `finrank L (TriWeightedAmbient D2 w2 w2 u2 A2 0 k W2)` using signed lengths + positive deficit. -/
theorem triWeightedAmbient_finrank_le (D2 w2 u2 A2 k W2 : ℕ) :
    (Module.finrank L (TriWeightedAmbient D2 w2 w2 u2 A2 0 k W2) : ℤ) ≤
      ((A2 + 1 : ℕ) : ℤ) *
        ((W2 : ℤ) * triCount D2 w2 w2 u2 - (k : ℤ) * triDegreeSum D2 w2 w2 u2 + triIndexSum D2 w2 w2 u2 +
          ∑ e ∈ triSupportFinset D2 w2 w2 u2,
            max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - W2)) := by
  classical
  let len (e : Fin 3 →₀ ℕ) : ℕ :=
    ((W2 : ℤ) + (e 1 + 2 * e 2 : ℕ) - (k : ℤ) * (e 0 + e 1 + e 2 : ℕ)).toNat
  let Idx := (e : {e // e ∈ triSupportFinset D2 w2 w2 u2}) × Fin (len e.1) × Fin (A2 + 1)
  let basis (idx : Idx) : Source2 :=
    MvPolynomial.monomial idx.1.1 (Polynomial.monomial idx.2.1.1 (MvPolynomial.monomial (Finsupp.single 0 idx.2.2.1) 1))
  have hle : TriWeightedAmbient D2 w2 w2 u2 A2 0 k W2 ≤ Submodule.span L (Set.range basis) := by
    intro P hP
    have hPsum : P = ∑ e ∈ P.support, ∑ a ∈ (P.coeff e).support, ∑ s ∈ ((P.coeff e).coeff a).support,
        (coeffAt2 P e a s) • MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s 1)) := by
      apply MvPolynomial.ext; intro e
      rw [MvPolynomial.coeff_sum]
      by_cases he : e ∈ P.support
      · rw [Finset.sum_eq_single e]
        · apply Polynomial.ext; intro a
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          by_cases ha : a ∈ (P.coeff e).support
          · rw [Finset.sum_eq_single a]
            · apply MvPolynomial.ext; intro s
              rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
              by_cases hs : s ∈ ((P.coeff e).coeff a).support
              · rw [Finset.sum_eq_single s]
                · simp [coeffAt2]
                · intro s' _ hs'; simp [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, hs']
                · intro h'; exact (h' hs).elim
              · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hs]
                intro s' hs'; simp [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial,
                  show s' ≠ s from fun h => hs (h ▸ hs')]
            · intro a' _ ha'
              rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
              exact Finset.sum_eq_zero fun _ _ => by
                simp [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, ha']
            · intro h'; exact (h' ha).elim
          · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp ha]
            intro a' ha'
            rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
            exact Finset.sum_eq_zero fun _ _ => by
              simp [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial,
                show a' ≠ a from fun h => ha (h ▸ ha')]
        · intro e' _ he'
          rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero fun _ _ => by
            rw [MvPolynomial.coeff_sum]
            exact Finset.sum_eq_zero fun _ _ => by
              simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, he']
        · intro h'; exact (h' he).elim
      · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he]
        intro e' he'
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun _ _ => by
          rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero fun _ _ => by
            simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, show e' ≠ e from fun h => he (h ▸ he')]
    rw [hPsum]
    refine Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun s hs => ?_
    have hnz : coeffAt2 P e a s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hc : TriSupport D2 w2 w2 u2 e ∧ RectParam A2 0 s ∧ a + grade2 e * k < W2 + jetOrder2 e := by
      by_contra hnot; exact hnz (hP e a s hnot)
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have ha_lt : a < len e := by
      unfold len
      have hW := hc.2.2
      unfold grade2 jetOrder2 at hW
      have hWZ : (a : ℤ) + (k : ℤ) * ((e 0 + e 1 + e 2 : ℕ) : ℤ) < (W2 : ℤ) + ((e 1 + 2 * e 2 : ℕ) : ℤ) := by
        have h1 : ((a + (e 0 + e 1 + e 2) * k : ℕ) : ℤ) < ((W2 + (e 1 + 2 * e 2) : ℕ) : ℤ) := by exact_mod_cast hW
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, mul_comm] at h1
        exact h1
      omega
    have hs_eq : s = Finsupp.single (0 : Fin 2) (s 0) := by
      ext j; fin_cases j <;> simp [Nat.le_zero.mp hc.2.1.2]
    refine ⟨⟨⟨e, mem_triSupportFinset.mpr hc.1⟩, ⟨a, ha_lt⟩, ⟨s 0, by have := hc.2.1.1; omega⟩⟩, ?_⟩
    dsimp only [basis]; rw [← hs_eq]
  have hrange_eq : Set.range basis = ((Finset.univ.image basis : Finset Source2) : Set Source2) := by
    ext x; simp
  have hdim_le : Module.finrank L (TriWeightedAmbient D2 w2 w2 u2 A2 0 k W2) ≤ Fintype.card Idx := by
    rw [hrange_eq] at hle
    exact (Submodule.finrank_mono hle).trans
      ((finrank_span_le_card _).trans (by simpa using (Finset.card_image_le (s := (Finset.univ : Finset Idx)) (f := basis))))
  have hcard : Fintype.card Idx = (A2 + 1) * ∑ e ∈ triSupportFinset D2 w2 w2 u2, len e := by
    simp only [Idx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Finset.univ_eq_attach]
    rw [Finset.mul_sum, Finset.sum_attach (triSupportFinset D2 w2 w2 u2) (fun e => len e * (A2 + 1))]
    apply Finset.sum_congr rfl; intro e _; ring
  have hcast_le : (Module.finrank L (TriWeightedAmbient D2 w2 w2 u2 A2 0 k W2) : ℤ) ≤
      ((A2 + 1 : ℕ) : ℤ) * ∑ e ∈ triSupportFinset D2 w2 w2 u2, (len e : ℤ) := by
    have h1 : (Module.finrank L (TriWeightedAmbient D2 w2 w2 u2 A2 0 k W2) : ℤ) ≤ (Fintype.card Idx : ℤ) :=
      Nat.cast_le.mpr hdim_le
    rw [hcard, Nat.cast_mul, Nat.cast_sum] at h1
    exact h1
  have hsum_eq : ∑ e ∈ triSupportFinset D2 w2 w2 u2, (len e : ℤ) =
      (W2 : ℤ) * triCount D2 w2 w2 u2 - (k : ℤ) * triDegreeSum D2 w2 w2 u2 + triIndexSum D2 w2 w2 u2 +
        ∑ e ∈ triSupportFinset D2 w2 w2 u2,
          max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - W2) := by
    have hterm : ∀ e ∈ triSupportFinset D2 w2 w2 u2,
        (len e : ℤ) = ((W2 : ℤ) - (k : ℤ) * (e 0 + e 1 + e 2) + (e 1 + 2 * e 2)) +
          max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - W2) := by
      intro e _
      dsimp only [len]
      set val : ℤ := (W2 : ℤ) + ((e 1 + 2 * e 2 : ℕ) : ℤ) - (k : ℤ) * ((e 0 + e 1 + e 2 : ℕ) : ℤ)
      have hX1 : ((W2 : ℤ) - (k : ℤ) * ((e 0 : ℤ) + e 1 + e 2) + ((e 1 : ℤ) + 2 * e 2)) = val := by
        dsimp only [val]; push_cast; ring
      have hX2 : ((k : ℤ) * ((e 0 : ℤ) + e 1 + e 2) - ((e 1 : ℤ) + 2 * e 2) - W2) = -val := by
        dsimp only [val]; push_cast; ring
      rw [hX1, hX2]; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [card_triSupportFinset]
    have hd : (∑ e ∈ triSupportFinset D2 w2 w2 u2, ((e 0 : ℤ) + e 1 + e 2)) = triDegreeSum D2 w2 w2 u2 := by
      rw [← sum_deg_triSupportFinset]; push_cast; rfl
    have hi : (∑ e ∈ triSupportFinset D2 w2 w2 u2, (e 1 : ℤ)) +
        2 * (∑ e ∈ triSupportFinset D2 w2 w2 u2, (e 2 : ℤ)) = triIndexSum D2 w2 w2 u2 := by
      rw [← sum_idx_triSupportFinset, Finset.mul_sum, ← Finset.sum_add_distrib]; push_cast; rfl
    rw [hd, hi]; ring
  rw [hsum_eq] at hcast_le
  exact hcast_le

/-! ### 2. Local Uniformizer Valuation, Cleared Inverse Jet Identity, and `θ_z` Chain Rule -/

/-- Exact `(X - α)`-valuation of `forward2Gen ((X - C α)^e) lift θ` over `SeedField`. -/
def localVal (α : L) (e : ℕ) (lift : Polynomial SeedField) (θ : Source2) : ℕ := by
  classical
  let F := forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift θ
  exact if hF : F = 0 then 0
  else F.support.inf' (MvPolynomial.support_nonempty.mpr hF)
    (fun m => (F.coeff m).rootMultiplicity (algebraMap L SeedField α))

lemma t_pow_dvd_forward2Gen_iff (α : L) (e : ℕ) (lift : Polynomial SeedField) (θ : Source2)
    (hF : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift θ ≠ 0) (v : ℕ) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ v) : RawSource2) ∣
      forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift θ ↔ v ≤ localVal α e lift θ := by
  set F := forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift θ
  set t : Polynomial SeedField := Polynomial.X - Polynomial.C (algebraMap L SeedField α)
  have ht_monic : (t ^ v).Monic := (Polynomial.monic_X_sub_C _).pow v
  unfold localVal; rw [dif_neg hF]
  constructor
  · rintro ⟨G, hG⟩
    rw [Finset.le_inf'_iff]
    intro m hm
    have hcoeff_ne : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hdvd_m : t ^ v ∣ F.coeff m := ⟨G.coeff m, by rw [hG, MvPolynomial.coeff_C_mul]⟩
    exact (Polynomial.le_rootMultiplicity_iff hcoeff_ne).mpr hdvd_m
  · intro hv
    refine ⟨∑ m ∈ F.support, MvPolynomial.monomial m (F.coeff m /ₘ (t ^ v)), ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hm
    · have hv_le : v ≤ (F.coeff m).rootMultiplicity (algebraMap L SeedField α) :=
        hv.trans (Finset.inf'_le _ hm)
      have hdvd_m : t ^ v ∣ F.coeff m := (Polynomial.le_rootMultiplicity_iff (MvPolynomial.mem_support_iff.mp hm)).mp hv_le
      have hmod : F.coeff m %ₘ (t ^ v) = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd ht_monic).mpr hdvd_m
      have hdiv := Polynomial.modByMonic_add_div (F.coeff m) (t ^ v)
      rw [hmod, zero_add] at hdiv; exact hdiv.symm
    · rw [mul_zero]; exact MvPolynomial.notMem_support_iff.mp hm

/-- Jet translation automorphism `(q₀, q₁, q₂) ↦ (q₀ + Δ, q₁ + Δ', q₂ + hasse2 Δ)` on `JetPolys2 F`. -/
def shiftJetAut {F : Type} [Field F] (Δ : Polynomial F) :
    JetPolys2 F →ₐ[Polynomial F] JetPolys2 F :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0 + MvPolynomial.C Δ,
      MvPolynomial.X 1 + MvPolynomial.C Δ.derivative,
      MvPolynomial.X 2 + MvPolynomial.C (hasse2 Δ)]

lemma shiftJetAut_comp {F : Type} [Field F] (Δ₁ Δ₂ : Polynomial F) (P : JetPolys2 F) :
    shiftJetAut Δ₁ (shiftJetAut Δ₂ P) = shiftJetAut (Δ₁ + Δ₂) P := by
  have hhom : (shiftJetAut Δ₁).comp (shiftJetAut Δ₂) = shiftJetAut (Δ₁ + Δ₂) := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j
    · simp [shiftJetAut, map_add]; ring
    · simp [shiftJetAut, Polynomial.derivative_add, map_add]; ring
    · simp [shiftJetAut, hasse2_add, map_add]; ring
  exact AlgHom.congr_fun hhom P

lemma shiftJetAut_zero {F : Type} [Field F] (P : JetPolys2 F) :
    shiftJetAut (0 : Polynomial F) P = P := by
  have hhom : shiftJetAut (0 : Polynomial F) = AlgHom.id (Polynomial F) (JetPolys2 F) := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j <;> simp [shiftJetAut, hasse2]
  exact AlgHom.congr_fun hhom P

lemma forward2Gen_shift_lift {F : Type} [Field F] (H : Polynomial F)
    (lift₁ lift₂ Δ : Polynomial (SeedFrac F))
    (hdiff : lift₁ = lift₂ + H.map (algebraMap F (SeedFrac F)) * Δ) (P : TrueSource2 F) :
    forward2Gen H lift₁ P = shiftJetAut Δ (forward2Gen H lift₂ P) := by
  have hhom : (forward2Gen H lift₁).toRingHom = (shiftJetAut Δ).toRingHom.comp (forward2Gen H lift₂).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      change forward2Gen H lift₁ (MvPolynomial.C p) = shiftJetAut Δ (forward2Gen H lift₂ (MvPolynomial.C p))
      have h1 : forward2Gen H lift₁ (MvPolynomial.C p) = MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      have h2 : forward2Gen H lift₂ (MvPolynomial.C p) = MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      rw [h1, h2]; unfold shiftJetAut; rw [MvPolynomial.aeval_C]; rfl
    · intro j
      fin_cases j
      · dsimp only
        change forward2Gen H lift₁ (MvPolynomial.X 0) = shiftJetAut Δ (forward2Gen H lift₂ (MvPolynomial.X 0))
        have h1 : forward2Gen H lift₁ (MvPolynomial.X 0) =
            MvPolynomial.C (H.map (algebraMap F (SeedFrac F))) * MvPolynomial.X 0 + MvPolynomial.C lift₁ := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        have h2 : forward2Gen H lift₂ (MvPolynomial.X 0) =
            MvPolynomial.C (H.map (algebraMap F (SeedFrac F))) * MvPolynomial.X 0 + MvPolynomial.C lift₂ := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [h1, h2, hdiff]
        simp only [shiftJetAut, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero]
        ring
      · dsimp only
        change forward2Gen H lift₁ (MvPolynomial.X 1) = shiftJetAut Δ (forward2Gen H lift₂ (MvPolynomial.X 1))
        have h1 : forward2Gen H lift₁ (MvPolynomial.X 1) =
            MvPolynomial.C (H.map (algebraMap F (SeedFrac F))) * MvPolynomial.X 1 +
            MvPolynomial.C (H.map (algebraMap F (SeedFrac F))).derivative * MvPolynomial.X 0 +
            MvPolynomial.C lift₁.derivative := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        have h2 : forward2Gen H lift₂ (MvPolynomial.X 1) =
            MvPolynomial.C (H.map (algebraMap F (SeedFrac F))) * MvPolynomial.X 1 +
            MvPolynomial.C (H.map (algebraMap F (SeedFrac F))).derivative * MvPolynomial.X 0 +
            MvPolynomial.C lift₂.derivative := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [h1, h2, hdiff]
        simp only [shiftJetAut, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Polynomial.derivative_add, Polynomial.derivative_mul]
        ring
      · dsimp only
        change forward2Gen H lift₁ (MvPolynomial.X 2) = shiftJetAut Δ (forward2Gen H lift₂ (MvPolynomial.X 2))
        have h1 : forward2Gen H lift₁ (MvPolynomial.X 2) =
            MvPolynomial.C (H.map (algebraMap F (SeedFrac F))) * MvPolynomial.X 2 +
            MvPolynomial.C (H.map (algebraMap F (SeedFrac F))).derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 (H.map (algebraMap F (SeedFrac F)))) * MvPolynomial.X 0 +
            MvPolynomial.C (hasse2 lift₁) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        have h2 : forward2Gen H lift₂ (MvPolynomial.X 2) =
            MvPolynomial.C (H.map (algebraMap F (SeedFrac F))) * MvPolynomial.X 2 +
            MvPolynomial.C (H.map (algebraMap F (SeedFrac F))).derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 (H.map (algebraMap F (SeedFrac F)))) * MvPolynomial.X 0 +
            MvPolynomial.C (hasse2 lift₂) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [h1, h2, hdiff]
        simp only [shiftJetAut, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hasse2_add, hasse2_mul]
        ring
  exact RingHom.congr_fun hhom P

lemma shiftJetAut_dvd_iff {F : Type} [Field F] (Δ g : Polynomial F) (P : JetPolys2 F) :
    MvPolynomial.C g ∣ shiftJetAut Δ P ↔ MvPolynomial.C g ∣ P := by
  constructor
  · intro h
    have h1 := map_dvd (shiftJetAut (-Δ)).toRingHom h
    change shiftJetAut (-Δ) (MvPolynomial.C g) ∣ shiftJetAut (-Δ) (shiftJetAut Δ P) at h1
    rw [shiftJetAut_comp, neg_add_cancel, shiftJetAut_zero] at h1
    simpa [shiftJetAut] using h1
  · intro h
    have h1 := map_dvd (shiftJetAut Δ).toRingHom h
    simpa [shiftJetAut] using h1

lemma localVal_eq_of_lift_congr (α : L) (e : ℕ) (lift₁ lift₂ : Polynomial SeedField)
    (hcongr : (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ e ∣ lift₁ - lift₂)
    (θ : Source2) :
    localVal α e lift₁ θ = localVal α e lift₂ θ := by
  obtain ⟨Δ, hΔ⟩ := hcongr
  have hdiff : lift₁ = lift₂ + ((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField) * Δ := by
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact eq_add_of_sub_eq' hΔ
  have heq := forward2Gen_shift_lift ((Polynomial.X - Polynomial.C α) ^ e) lift₁ lift₂ Δ hdiff θ
  by_cases h2 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift₂ θ = 0
  · have h1 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift₁ θ = 0 := by rw [heq, h2, map_zero]
    unfold localVal; rw [dif_pos h1, dif_pos h2]
  · have h1 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift₁ θ ≠ 0 := fun h => h2 (by
      have := congrArg (shiftJetAut (-Δ)) h
      rw [heq, shiftJetAut_comp, neg_add_cancel, shiftJetAut_zero, map_zero] at this; exact this)
    apply le_antisymm
    · rw [← t_pow_dvd_forward2Gen_iff α e lift₂ θ h2, ← shiftJetAut_dvd_iff Δ, ← heq,
        t_pow_dvd_forward2Gen_iff α e lift₁ θ h1]
    · rw [← t_pow_dvd_forward2Gen_iff α e lift₁ θ h1, heq, shiftJetAut_dvd_iff Δ,
        t_pow_dvd_forward2Gen_iff α e lift₂ θ h2]

/-! #### Exact Algebraic Identities for `(t^e)'` and `hasse2 (t^e)` and Cleared Inverse Map -/

lemma xSubC_mul_deriv_pow {F : Type} [Field F] (a : F) (e : ℕ) :
    (Polynomial.X - Polynomial.C a) * ((Polynomial.X - Polynomial.C a) ^ e).derivative =
      Polynomial.C (e : F) * (Polynomial.X - Polynomial.C a) ^ e := by
  cases e with
  | zero => simp
  | succ e =>
    rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel, pow_succ]
    ring

lemma xSubC_sq_mul_hasse2_pow {F : Type} [Field F] (a : F) (e : ℕ) :
    (Polynomial.X - Polynomial.C a) ^ 2 * hasse2 ((Polynomial.X - Polynomial.C a) ^ e) =
      Polynomial.C ((e.choose 2 : ℕ) : F) * (Polynomial.X - Polynomial.C a) ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, show hasse2 (1 : Polynomial F) = 0 from by rw [← map_one Polynomial.C, hasse2_C],
      mul_zero, Nat.choose_zero_succ, Nat.cast_zero, map_zero, zero_mul]
  | succ e ih =>
    rw [show (Polynomial.X - Polynomial.C a) ^ (e + 1) = (Polynomial.X - Polynomial.C a) ^ e * (Polynomial.X - Polynomial.C a) from pow_succ _ e,
      hasse2_mul]
    have h1 : hasse2 (Polynomial.X - Polynomial.C a) = 0 := by
      rw [sub_eq_add_neg, hasse2_add, hasse2_X, ← map_neg, hasse2_C, add_zero]
    have hd : (Polynomial.X - Polynomial.C a).derivative = 1 := by simp
    rw [h1, hd, mul_zero, zero_add, mul_one, mul_add]
    have h2 : (Polynomial.X - Polynomial.C a) ^ 2 *
        (hasse2 ((Polynomial.X - Polynomial.C a) ^ e) * (Polynomial.X - Polynomial.C a)) =
        Polynomial.C ((e.choose 2 : ℕ) : F) * ((Polynomial.X - Polynomial.C a) ^ e * (Polynomial.X - Polynomial.C a)) := by
      calc _ = ((Polynomial.X - Polynomial.C a) ^ 2 * hasse2 ((Polynomial.X - Polynomial.C a) ^ e)) *
              (Polynomial.X - Polynomial.C a) := by ring
        _ = _ := by rw [ih]; ring
    have h3 : (Polynomial.X - Polynomial.C a) ^ 2 * ((Polynomial.X - Polynomial.C a) ^ e).derivative =
        Polynomial.C (e : F) * ((Polynomial.X - Polynomial.C a) ^ e * (Polynomial.X - Polynomial.C a)) := by
      calc _ = (Polynomial.X - Polynomial.C a) *
              ((Polynomial.X - Polynomial.C a) * ((Polynomial.X - Polynomial.C a) ^ e).derivative) := by ring
        _ = (Polynomial.X - Polynomial.C a) * (Polynomial.C (e : F) * (Polynomial.X - Polynomial.C a) ^ e) := by
              rw [xSubC_mul_deriv_pow]
        _ = _ := by ring
    rw [h2, h3, ← add_mul, ← map_add]
    congr 1; apply congrArg Polynomial.C
    have hch : e + e.choose 2 = (e + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [← Nat.cast_add, hch]

lemma choose_add_choose_succ_two (e : ℕ) : e.choose 2 + (e + 1).choose 2 = e * e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : (e + 1).choose 2 = e + e.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have h2 : (e + 1 + 1).choose 2 = (e + 1) + (e + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have hsq : (e + 1) * (e + 1) = e * e + 2 * e + 1 := by ring
    omega

/-- Cleared inverse jet map on `JetPolys2 F` for modulus `t^e = (X - a)^e` and lift `c`:
maps every monomial `m` with `grade2 m ≤ d, jetOrder2 m ≤ r` by multiplying by `t^{e*d + r - (e*grade2 m + jetOrder2 m)}`
and substituting `(t^e q₀, t^{e+1} q₁, t^{e+2} q₂) ↦ (Y - c, t(Z - c') - e(Y - c), t²(E - c^[2]) - et(Z - c') + C(e+1,2)(Y - c))`. -/
def clearedInvJet {F : Type} [Field F] (a : F) (e d r : ℕ) (lift : Polynomial F)
    (G : JetPolys2 F) : JetPolys2 F :=
  let t : Polynomial F := Polynomial.X - Polynomial.C a
  let y0 : JetPolys2 F := MvPolynomial.X 0 - MvPolynomial.C lift
  let y1 : JetPolys2 F := MvPolynomial.C t * (MvPolynomial.X 1 - MvPolynomial.C lift.derivative) -
      MvPolynomial.C (Polynomial.C (e : F)) * y0
  let y2 : JetPolys2 F := MvPolynomial.C (t ^ 2) * (MvPolynomial.X 2 - MvPolynomial.C (hasse2 lift)) -
      MvPolynomial.C (Polynomial.C (e : F) * t) * (MvPolynomial.X 1 - MvPolynomial.C lift.derivative) +
      MvPolynomial.C (Polynomial.C (((e + 1).choose 2 : ℕ) : F)) * y0
  ∑ m ∈ G.support,
    MvPolynomial.C (t ^ (e * d + r - (e * grade2 m + jetOrder2 m))) *
      MvPolynomial.C (G.coeff m) * y0 ^ m 0 * y1 ^ m 1 * y2 ^ m 2

lemma clearedInvJet_comp_forward2Gen {F : Type} [Field F] (a : F) (e d r : ℕ)
    (lift : Polynomial (SeedFrac F)) (P : TrueSource2 F)
    (hP : ∀ m ∈ P.support, grade2 m ≤ d ∧ jetOrder2 m ≤ r) :
    let t : Polynomial (SeedFrac F) := Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) a)
    clearedInvJet (algebraMap F (SeedFrac F) a) e d r lift
        (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift P) =
      MvPolynomial.C (t ^ (e * d + r)) *
        MvPolynomial.map (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))) P := by
  classical
  let t : Polynomial (SeedFrac F) := Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) a)
  let y0 : JetPolys2 (SeedFrac F) := MvPolynomial.X 0 - MvPolynomial.C lift
  let y1 : JetPolys2 (SeedFrac F) := MvPolynomial.C t * (MvPolynomial.X 1 - MvPolynomial.C lift.derivative) -
      MvPolynomial.C (Polynomial.C (e : SeedFrac F)) * y0
  let y2 : JetPolys2 (SeedFrac F) := MvPolynomial.C (t ^ 2) * (MvPolynomial.X 2 - MvPolynomial.C (hasse2 lift)) -
      MvPolynomial.C (Polynomial.C (e : SeedFrac F) * t) * (MvPolynomial.X 1 - MvPolynomial.C lift.derivative) +
      MvPolynomial.C (Polynomial.C (((e + 1).choose 2 : ℕ) : SeedFrac F)) * y0
  let KF := FractionRing (Polynomial (SeedFrac F))
  let incP : Polynomial (SeedFrac F) →+* KF := algebraMap (Polynomial (SeedFrac F)) KF
  have ht_ne : t ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have ht_inc : incP t ≠ 0 := fun h => ht_ne (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  let invEval : JetPolys2 (SeedFrac F) →+* MvPolynomial (Fin 3) KF :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp incP)
      ![MvPolynomial.C ((incP t) ^ e)⁻¹ * MvPolynomial.map incP y0,
        MvPolynomial.C ((incP t) ^ (e + 1))⁻¹ * MvPolynomial.map incP y1,
        MvPolynomial.C ((incP t) ^ (e + 2))⁻¹ * MvPolynomial.map incP y2]
  have hcomp_id : invEval.comp (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift).toRingHom =
      (MvPolynomial.map incP).comp (MvPolynomial.map (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F)))) := by
    have hH_eq : ((Polynomial.X - Polynomial.C a) ^ e).map (algebraMap F (SeedFrac F)) = t ^ e := by
      simp [t]
    apply MvPolynomial.ringHom_ext
    · intro f
      change invEval (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.C f)) =
        MvPolynomial.map incP (MvPolynomial.map (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))) (MvPolynomial.C f))
      have h1 : forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.C f) =
          MvPolynomial.C (f.map (algebraMap (Seed F) (SeedFrac F))) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C f) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      rw [h1, MvPolynomial.map_C, MvPolynomial.map_C]
      simp only [invEval, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom]
    · intro j
      fin_cases j
      · dsimp only
        change invEval (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 0)) =
          MvPolynomial.map incP (MvPolynomial.map (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))) (MvPolynomial.X 0))
        rw [MvPolynomial.map_X, MvPolynomial.map_X]
        have hf0 : forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 0) =
            MvPolynomial.C (t ^ e) * MvPolynomial.X 0 + MvPolynomial.C lift := by
          rw [← hH_eq]; change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [hf0]
        simp only [invEval, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero, RingHom.comp_apply]
        have hcanc : MvPolynomial.C (incP (t ^ e)) * MvPolynomial.C ((incP t) ^ e)⁻¹ = (1 : MvPolynomial (Fin 3) KF) := by
          rw [map_pow incP, ← map_mul MvPolynomial.C, mul_inv_cancel₀ (pow_ne_zero e ht_inc), map_one]
        calc _ = (MvPolynomial.C (incP (t ^ e)) * MvPolynomial.C ((incP t) ^ e)⁻¹) * MvPolynomial.map incP y0 + MvPolynomial.C (incP lift) := by ring
          _ = MvPolynomial.map incP y0 + MvPolynomial.C (incP lift) := by rw [hcanc, one_mul]
          _ = MvPolynomial.X 0 := by simp only [y0, map_sub, MvPolynomial.map_X, MvPolynomial.map_C]; ring
      · dsimp only
        change invEval (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 1)) =
          MvPolynomial.map incP (MvPolynomial.map (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))) (MvPolynomial.X 1))
        rw [MvPolynomial.map_X, MvPolynomial.map_X]
        have hf1 : forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 1) =
            MvPolynomial.C (t ^ e) * MvPolynomial.X 1 + MvPolynomial.C (t ^ e).derivative * MvPolynomial.X 0 +
            MvPolynomial.C lift.derivative := by
          rw [← hH_eq]; change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [hf1]
        simp only [invEval, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply]
        have hte' : incP (t ^ e).derivative = incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e * (incP t)⁻¹ := by
          have h := congrArg incP (xSubC_mul_deriv_pow (algebraMap F (SeedFrac F) a) e)
          rw [map_mul incP, map_mul incP, map_pow incP] at h
          have h1 : incP (t ^ e).derivative * incP t = incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e := by
            linear_combination h
          field_simp [ht_inc]; exact h1
        have hte : incP (t ^ e) = incP t ^ e := map_pow incP t e
        simp only [y1, y0, map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, hte, hte']
        have h1 : MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t ^ (e + 1))⁻¹ * MvPolynomial.C (incP t) =
            (1 : MvPolynomial (Fin 3) KF) := by
          rw [← map_mul, ← map_mul, pow_succ]; field_simp [ht_inc]; rw [map_one]
        have h2 : (MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t ^ (e + 1))⁻¹ * MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F))) : MvPolynomial (Fin 3) KF) =
            MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e * (incP t)⁻¹) * MvPolynomial.C (incP t ^ e)⁻¹ := by
          rw [← map_mul, ← map_mul, ← map_mul, pow_succ]; congr 1; field_simp [ht_inc]
        set X0 : MvPolynomial (Fin 3) KF := MvPolynomial.X 0
        set X1 : MvPolynomial (Fin 3) KF := MvPolynomial.X 1
        set c0 : MvPolynomial (Fin 3) KF := MvPolynomial.C (incP lift)
        set c1 : MvPolynomial (Fin 3) KF := MvPolynomial.C (incP lift.derivative)
        have hte'_C : (MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e * (incP t)⁻¹) : MvPolynomial (Fin 3) KF) =
            MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F))) * MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t)⁻¹ := by
          rw [map_mul, map_mul]
        calc _ = (MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t ^ (e + 1))⁻¹ * MvPolynomial.C (incP t)) * (X1 - c1) -
              (MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t ^ (e + 1))⁻¹ * MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F)))) * (X0 - c0) +
              (MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e * (incP t)⁻¹) * MvPolynomial.C (incP t ^ e)⁻¹) * (X0 - c0) + c1 := by
                rw [hte'_C]; ring
          _ = X1 := by rw [h1, h2]; ring
      · dsimp only
        change invEval (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 2)) =
          MvPolynomial.map incP (MvPolynomial.map (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))) (MvPolynomial.X 2))
        rw [MvPolynomial.map_X, MvPolynomial.map_X]
        have hf2 : forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 2) =
            MvPolynomial.C (t ^ e) * MvPolynomial.X 2 + MvPolynomial.C (t ^ e).derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 (t ^ e)) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift) := by
          rw [← hH_eq]; change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [hf2]
        simp only [invEval, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, RingHom.comp_apply]
        have hte' : incP (t ^ e).derivative = incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e * (incP t)⁻¹ := by
          have h := congrArg incP (xSubC_mul_deriv_pow (algebraMap F (SeedFrac F) a) e)
          rw [map_mul incP, map_mul incP, map_pow incP] at h
          have h1 : incP (t ^ e).derivative * incP t = incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e := by
            linear_combination h
          field_simp [ht_inc]; exact h1
        have hte2 : incP (hasse2 (t ^ e)) = incP (Polynomial.C ((e.choose 2 : ℕ) : SeedFrac F)) * incP t ^ e * ((incP t) ^ 2)⁻¹ := by
          have h := congrArg incP (xSubC_sq_mul_hasse2_pow (algebraMap F (SeedFrac F) a) e)
          rw [map_mul incP, map_mul incP, map_pow incP, map_pow incP] at h
          have h1 : incP (hasse2 (t ^ e)) * incP t ^ 2 = incP (Polynomial.C ((e.choose 2 : ℕ) : SeedFrac F)) * incP t ^ e := by
            linear_combination h
          field_simp [ht_inc]; exact h1
        have hte : incP (t ^ e) = incP t ^ e := map_pow incP t e
        simp only [y2, y1, y0, map_add, map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, hte, hte', hte2]
        have hA : MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t ^ (e + 2))⁻¹ * MvPolynomial.C (incP (t ^ 2)) =
            (1 : MvPolynomial (Fin 3) KF) := by
          rw [map_pow incP t 2, ← map_mul MvPolynomial.C, ← map_mul MvPolynomial.C, pow_add]
          field_simp [ht_inc]; rw [map_one]
        have hB : (MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t ^ (e + 2))⁻¹ * MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F) * t)) : MvPolynomial (Fin 3) KF) =
            MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e * (incP t)⁻¹) * MvPolynomial.C (incP t ^ (e + 1))⁻¹ * MvPolynomial.C (incP t) := by
          rw [← map_mul MvPolynomial.C, ← map_mul MvPolynomial.C, ← map_mul MvPolynomial.C, ← map_mul MvPolynomial.C,
            map_mul incP, pow_add, pow_succ]
          congr 1; field_simp [ht_inc]; rw [pow_succ]; ring
        have hC : MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t ^ (e + 2))⁻¹ *
              MvPolynomial.C (incP (Polynomial.C (((e + 1).choose 2 : ℕ) : SeedFrac F))) -
            MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e * (incP t)⁻¹) * MvPolynomial.C (incP t ^ (e + 1))⁻¹ *
              MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F))) +
            MvPolynomial.C (incP (Polynomial.C ((e.choose 2 : ℕ) : SeedFrac F)) * incP t ^ e * (incP t ^ 2)⁻¹) *
              MvPolynomial.C (incP t ^ e)⁻¹ = (0 : MvPolynomial (Fin 3) KF) := by
          rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_add, ← map_zero MvPolynomial.C]
          congr 1
          have hch : (incP (Polynomial.C ((e.choose 2 : ℕ) : SeedFrac F)) +
              incP (Polynomial.C (((e + 1).choose 2 : ℕ) : SeedFrac F))) =
              incP (Polynomial.C (e : SeedFrac F)) * incP (Polynomial.C (e : SeedFrac F)) := by
            rw [← map_add, ← map_add, ← map_mul, ← map_mul]
            congr 1; congr 1; rw [← Nat.cast_add, ← Nat.cast_mul, choose_add_choose_succ_two]
          rw [pow_add, pow_succ]; field_simp [ht_inc]
          linear_combination incP t * incP t ^ e * hch
        set X0 : MvPolynomial (Fin 3) KF := MvPolynomial.X 0
        set X1 : MvPolynomial (Fin 3) KF := MvPolynomial.X 1
        set X2 : MvPolynomial (Fin 3) KF := MvPolynomial.X 2
        set c0 : MvPolynomial (Fin 3) KF := MvPolynomial.C (incP lift)
        set c1 : MvPolynomial (Fin 3) KF := MvPolynomial.C (incP lift.derivative)
        set c2 : MvPolynomial (Fin 3) KF := MvPolynomial.C (incP (hasse2 lift))
        have hte'_C : (MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e * (incP t)⁻¹) : MvPolynomial (Fin 3) KF) =
            MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F))) * MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t)⁻¹ := by
          rw [map_mul, map_mul]
        have hte2_C : (MvPolynomial.C (incP (Polynomial.C ((e.choose 2 : ℕ) : SeedFrac F)) * incP t ^ e * (incP t ^ 2)⁻¹) : MvPolynomial (Fin 3) KF) =
            MvPolynomial.C (incP (Polynomial.C ((e.choose 2 : ℕ) : SeedFrac F))) * MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t ^ 2)⁻¹ := by
          rw [map_mul, map_mul]
        have het_C : (MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F) * t)) : MvPolynomial (Fin 3) KF) =
            MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F))) * MvPolynomial.C (incP t) := by
          rw [map_mul, map_mul]
        calc _ = (MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t ^ (e + 2))⁻¹ * MvPolynomial.C (incP (t ^ 2))) * (X2 - c2) +
              (MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e * (incP t)⁻¹) * MvPolynomial.C (incP t ^ (e + 1))⁻¹ * MvPolynomial.C (incP t) -
               MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t ^ (e + 2))⁻¹ * MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F) * t))) * (X1 - c1) +
              (MvPolynomial.C (incP t ^ e) * MvPolynomial.C (incP t ^ (e + 2))⁻¹ *
                MvPolynomial.C (incP (Polynomial.C (((e + 1).choose 2 : ℕ) : SeedFrac F))) -
               MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F)) * incP t ^ e * (incP t)⁻¹) * MvPolynomial.C (incP t ^ (e + 1))⁻¹ *
                MvPolynomial.C (incP (Polynomial.C (e : SeedFrac F))) +
               MvPolynomial.C (incP (Polynomial.C ((e.choose 2 : ℕ) : SeedFrac F)) * incP t ^ e * (incP t ^ 2)⁻¹) *
                MvPolynomial.C (incP t ^ e)⁻¹) * (X0 - c0) + c2 := by rw [hte'_C, hte2_C, het_C]; ring
          _ = X2 := by rw [hA, hB, sub_self, hC]; ring
  -- Also `forward2Gen` preserves `grade2 ≤ d ∧ jetOrder2 ≤ r`!
  set G := forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift P
  have hG_supp : ∀ m ∈ G.support, grade2 m ≤ d ∧ jetOrder2 m ≤ r := by
    have hmon_bd (m0 : Fin 3 →₀ ℕ) (f : Polynomial (Seed F)) (hm0 : grade2 m0 ≤ d ∧ jetOrder2 m0 ≤ r) :
        ∀ m ∈ (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.monomial m0 f)).support,
          grade2 m ≤ d ∧ jetOrder2 m ≤ r := by
      have hexp : forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.monomial m0 f) =
          MvPolynomial.C (f.map (algebraMap (Seed F) (SeedFrac F))) *
            (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 0)) ^ m0 0 *
            (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 1)) ^ m0 1 *
            (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 2)) ^ m0 2 := by
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
        have hfC : forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.C f) =
            MvPolynomial.C (f.map (algebraMap (Seed F) (SeedFrac F))) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C f) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
        simp only [map_mul, map_pow, hfC]; ring
      -- Each factor `X 0, X 1, X 2` has `(grade2, jetOrder2)` bounded by `(1, 0), (1, 1), (1, 2)`!
      have hmul_bd (A B : JetPolys2 (SeedFrac F)) (dA rA dB rB : ℕ)
          (hA : ∀ m ∈ A.support, grade2 m ≤ dA ∧ jetOrder2 m ≤ rA)
          (hB : ∀ m ∈ B.support, grade2 m ≤ dB ∧ jetOrder2 m ≤ rB) :
          ∀ m ∈ (A * B).support, grade2 m ≤ dA + dB ∧ jetOrder2 m ≤ rA + rB := by
        intro m hm
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul A B hm)
        have h1 := hA u hu; have h2 := hB v hv
        unfold grade2 jetOrder2 at h1 h2 ⊢; simp; omega
      have hpow_bd (A : JetPolys2 (SeedFrac F)) (dA rA k : ℕ)
          (hA : ∀ m ∈ A.support, grade2 m ≤ dA ∧ jetOrder2 m ≤ rA) :
          ∀ m ∈ (A ^ k).support, grade2 m ≤ k * dA ∧ jetOrder2 m ≤ k * rA := by
        induction k with
        | zero =>
          intro m hm; rw [pow_zero] at hm
          have h0 : m = 0 := by
            by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)])
          subst h0; simp [grade2, jetOrder2]
        | succ k ih =>
          rw [pow_succ]; intro m hm
          have := hmul_bd _ _ _ _ _ _ ih hA m hm
          constructor <;> nlinarith
      have hC_bd (q : Polynomial (SeedFrac F)) : ∀ m ∈ (MvPolynomial.C q : JetPolys2 (SeedFrac F)).support, grade2 m ≤ 0 ∧ jetOrder2 m ≤ 0 := by
        intro m hm
        have h0 : m = 0 := by
          by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
        subst h0; simp [grade2, jetOrder2]
      have hX_bd (j : Fin 3) : ∀ m ∈ (MvPolynomial.X j : JetPolys2 (SeedFrac F)).support,
          grade2 m ≤ 1 ∧ jetOrder2 m ≤ j.1 := by
        intro m hm
        have h0 : m = Finsupp.single j 1 := by
          by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
        subst h0; fin_cases j <;> simp [grade2, jetOrder2]
      have hadd_bd (A B : JetPolys2 (SeedFrac F)) (d0 r0 : ℕ)
          (hA : ∀ m ∈ A.support, grade2 m ≤ d0 ∧ jetOrder2 m ≤ r0)
          (hB : ∀ m ∈ B.support, grade2 m ≤ d0 ∧ jetOrder2 m ≤ r0) :
          ∀ m ∈ (A + B).support, grade2 m ≤ d0 ∧ jetOrder2 m ≤ r0 := by
        intro m hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
        · exact hA m h
        · exact hB m h
      have hCX_bd (q : Polynomial (SeedFrac F)) (j : Fin 3) (r0 : ℕ) (hj : j.1 ≤ r0) :
          ∀ m ∈ (MvPolynomial.C q * MvPolynomial.X j : JetPolys2 (SeedFrac F)).support, grade2 m ≤ 1 ∧ jetOrder2 m ≤ r0 := by
        intro m hm
        have := hmul_bd _ _ 0 0 1 j.1 (hC_bd q) (hX_bd j) m hm
        omega
      have hfX0 : forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 0) =
          MvPolynomial.C (((Polynomial.X - Polynomial.C a) ^ e).map (algebraMap F (SeedFrac F))) * MvPolynomial.X 0 + MvPolynomial.C lift := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
      have hfX1 : forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 1) =
          MvPolynomial.C (((Polynomial.X - Polynomial.C a) ^ e).map (algebraMap F (SeedFrac F))) * MvPolynomial.X 1 +
          MvPolynomial.C (((Polynomial.X - Polynomial.C a) ^ e).map (algebraMap F (SeedFrac F))).derivative * MvPolynomial.X 0 +
          MvPolynomial.C lift.derivative := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
      have hfX2 : forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 2) =
          MvPolynomial.C (((Polynomial.X - Polynomial.C a) ^ e).map (algebraMap F (SeedFrac F))) * MvPolynomial.X 2 +
          MvPolynomial.C (((Polynomial.X - Polynomial.C a) ^ e).map (algebraMap F (SeedFrac F))).derivative * MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 (((Polynomial.X - Polynomial.C a) ^ e).map (algebraMap F (SeedFrac F)))) * MvPolynomial.X 0 +
          MvPolynomial.C (hasse2 lift) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
      have h0_bd : ∀ m ∈ (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 0)).support,
          grade2 m ≤ 1 ∧ jetOrder2 m ≤ 0 := by
        rw [hfX0]
        exact hadd_bd _ _ 1 0 (hCX_bd _ 0 0 le_rfl) (fun m hm => by have := hC_bd _ m hm; omega)
      have h1_bd : ∀ m ∈ (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 1)).support,
          grade2 m ≤ 1 ∧ jetOrder2 m ≤ 1 := by
        rw [hfX1]
        exact hadd_bd _ _ 1 1 (hadd_bd _ _ 1 1 (hCX_bd _ 1 1 le_rfl) (hCX_bd _ 0 1 (by decide)))
          (fun m hm => by have := hC_bd _ m hm; omega)
      have h2_bd : ∀ m ∈ (forward2Gen ((Polynomial.X - Polynomial.C a) ^ e) lift (MvPolynomial.X 2)).support,
          grade2 m ≤ 1 ∧ jetOrder2 m ≤ 2 := by
        rw [hfX2]
        exact hadd_bd _ _ 1 2 (hadd_bd _ _ 1 2 (hadd_bd _ _ 1 2 (hCX_bd _ 2 2 le_rfl) (hCX_bd _ 1 2 (by decide)))
          (hCX_bd _ 0 2 (by decide))) (fun m hm => by have := hC_bd _ m hm; omega)
      rw [hexp]
      intro m hm
      have hb := hmul_bd _ _ (0 + m0 0 * 1 + m0 1 * 1) (0 + m0 0 * 0 + m0 1 * 1) (m0 2 * 1) (m0 2 * 2)
        (hmul_bd _ _ (0 + m0 0 * 1) (0 + m0 0 * 0) (m0 1 * 1) (m0 1 * 1)
          (hmul_bd _ _ 0 0 (m0 0 * 1) (m0 0 * 0) (hC_bd _) (hpow_bd _ 1 0 (m0 0) h0_bd))
          (hpow_bd _ 1 1 (m0 1) h1_bd))
        (hpow_bd _ 1 2 (m0 2) h2_bd) m hm
      unfold grade2 jetOrder2 at hm0
      omega
    intro m hm
    dsimp only [G] at hm
    rw [P.as_sum, map_sum] at hm
    obtain ⟨m0, hm0, hm'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    exact hmon_bd m0 (P.coeff m0) (hP m0 hm0) m hm'
  -- Now compare images under the injective map `MvPolynomial.map incP`!
  apply MvPolynomial.map_injective incP (IsFractionRing.injective (Polynomial (SeedFrac F)) KF)
  rw [map_mul, MvPolynomial.map_C]
  have hid := RingHom.congr_fun hcomp_id P
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe] at hid
  rw [← hid]
  unfold clearedInvJet
  rw [map_sum]
  change _ = MvPolynomial.C (incP (t ^ (e * d + r))) * invEval G
  conv_rhs => rw [G.as_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m hm
  have hm_bd := hG_supp m hm
  have hle : e * grade2 m + jetOrder2 m ≤ e * d + r := by nlinarith
  have hm_sum : e * m 0 + (e + 1) * m 1 + (e + 2) * m 2 = e * grade2 m + jetOrder2 m := by
    unfold grade2 jetOrder2; ring
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
  conv_rhs =>
    simp only [invEval, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      map_mul, map_pow]
  change (MvPolynomial.map incP) (MvPolynomial.C (t ^ (e * d + r - (e * grade2 m + jetOrder2 m))) *
      MvPolynomial.C (G.coeff m) * y0 ^ m 0 * y1 ^ m 1) * (MvPolynomial.map incP) (y2 ^ m 2) = _
  rw [map_mul, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
    map_pow (MvPolynomial.map incP) y0, map_pow (MvPolynomial.map incP) y1, map_pow (MvPolynomial.map incP) y2]
  have hpow_inv : (MvPolynomial.C (incP (t ^ (e * d + r - (e * grade2 m + jetOrder2 m)))) : MvPolynomial (Fin 3) KF) =
      MvPolynomial.C (incP t) ^ (e * d + r) *
        (MvPolynomial.C ((incP t) ^ e)⁻¹ ^ m 0 * MvPolynomial.C ((incP t) ^ (e + 1))⁻¹ ^ m 1 *
          MvPolynomial.C ((incP t) ^ (e + 2))⁻¹ ^ m 2) := by
    simp only [← map_pow MvPolynomial.C, ← map_mul MvPolynomial.C]
    congr 1; rw [map_pow incP t]
    have hexp : e * d + r = (e * d + r - (e * grade2 m + jetOrder2 m)) +
        (e * m 0 + (e + 1) * m 1 + (e + 2) * m 2) := by omega
    conv_rhs => rw [hexp]
    rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    rw [show incP t ^ (e * d + r - (e * grade2 m + jetOrder2 m)) *
          ((incP t ^ e) ^ m 0 * (incP t ^ (e + 1)) ^ m 1 * (incP t ^ (e + 2)) ^ m 2) *
          ((incP t ^ e)⁻¹ ^ m 0 * (incP t ^ (e + 1))⁻¹ ^ m 1 * (incP t ^ (e + 2))⁻¹ ^ m 2) =
        incP t ^ (e * d + r - (e * grade2 m + jetOrder2 m)) *
          ((incP t ^ e * (incP t ^ e)⁻¹) ^ m 0 *
           (incP t ^ (e + 1) * (incP t ^ (e + 1))⁻¹) ^ m 1 *
           (incP t ^ (e + 2) * (incP t ^ (e + 2))⁻¹) ^ m 2) by
      simp only [mul_pow]; ring]
    simp only [mul_inv_cancel₀ (pow_ne_zero _ ht_inc), one_pow, mul_one]
  rw [mul_pow, mul_pow, mul_pow, hpow_inv]; ring

/-- `forward2Gen ((X - C α)^e) lift` is injective on `Source2`. -/
theorem forward2Gen_pow_injective (α : L) (e : ℕ) (lift : Polynomial SeedField) :
    Function.Injective (forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  let d := P.support.sup grade2
  let r := P.support.sup jetOrder2
  have h := clearedInvJet_comp_forward2Gen α e d r lift P
    (fun m hm => ⟨Finset.le_sup (f := grade2) hm, Finset.le_sup (f := jetOrder2) hm⟩)
  rw [hP] at h
  have h0 : clearedInvJet (algebraMap L SeedField α) e d r lift 0 = 0 := by simp [clearedInvJet]
  rw [h0] at h
  have ht_ne : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * d + r)) :
      RawSource2) ≠ 0 :=
    MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  have hmap0 : MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField)) P = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left ht_ne
  exact MvPolynomial.map_injective _ (Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField))
    (hmap0.trans (map_zero _).symm)

/-- **Valuation Upper Bound (`localVal_le`):**
For primitive `θ` (`IsOnePole θ`, `IsPrimitiveX θ`) with `grade2 ≤ d` and `jetOrder2 ≤ r`,
`localVal α e lift θ ≤ e * d + r`. -/
theorem localVal_le (α : L) (e d r : ℕ) (lift : Polynomial SeedField)
    {θ : Source2} (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (hθ_bd : ∀ m ∈ θ.support, grade2 m ≤ d ∧ jetOrder2 m ≤ r) :
    localVal α e lift θ ≤ e * d + r := by
  by_contra hgt; push Not at hgt
  set F := forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift θ
  have hF_ne : F ≠ 0 := fun h => hprim.1 (forward2Gen_pow_injective α e lift (h.trans (map_zero _).symm))
  have hdvd : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (localVal α e lift θ)) :
      RawSource2) ∣ F :=
    (t_pow_dvd_forward2Gen_iff α e lift θ hF_ne _).mpr le_rfl
  obtain ⟨G, hG⟩ := hdvd
  set t : Polynomial SeedField := Polynomial.X - Polynomial.C (algebraMap L SeedField α)
  have hinv : clearedInvJet (algebraMap L SeedField α) e d r lift F =
      MvPolynomial.C (t ^ (e * d + r)) *
        MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField)) θ :=
    clearedInvJet_comp_forward2Gen α e d r lift θ hθ_bd
  -- Pull `t^(localVal)` out of `clearedInvJet`!
  have hpull : clearedInvJet (algebraMap L SeedField α) e d r lift (MvPolynomial.C (t ^ localVal α e lift θ) * G) =
      MvPolynomial.C (t ^ localVal α e lift θ) * clearedInvJet (algebraMap L SeedField α) e d r lift G := by
    unfold clearedInvJet
    rw [Finset.mul_sum]
    have hsupp : (MvPolynomial.C (t ^ localVal α e lift θ) * G).support = G.support := by
      ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, mul_ne_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _), h⟩⟩
    rw [hsupp]
    apply Finset.sum_congr rfl; intro m _
    rw [MvPolynomial.coeff_C_mul, map_mul]; ring
  rw [hG, hpull] at hinv
  have hsplit : t ^ localVal α e lift θ = t ^ (e * d + r) * t ^ (localVal α e lift θ - (e * d + r)) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [hsplit, map_mul, mul_assoc] at hinv
  have hcancel : MvPolynomial.C (t ^ (localVal α e lift θ - (e * d + r))) *
      clearedInvJet (algebraMap L SeedField α) e d r lift G =
      MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField)) θ :=
    mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))) hinv
  have ht_dvd_θ : MvPolynomial.C t ∣ MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField)) θ := by
    rw [← hcancel]
    exact dvd_mul_of_dvd_left (_root_.map_dvd MvPolynomial.C (dvd_pow_self t (by omega))) _
  -- Hence `X - C α` divides `toPoly4 θ`, contradicting `hprim`!
  apply hprim.2 (Polynomial.X - Polynomial.C α) (Polynomial.irreducible_X_sub_C α)
  refine ⟨∑ m ∈ (toPoly4 θ).support, MvPolynomial.monomial m ((toPoly4 θ).coeff m /ₘ (Polynomial.X - Polynomial.C α)), ?_⟩
  apply MvPolynomial.ext; intro m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · have hdvd_m : (Polynomial.X - Polynomial.C α) ∣ (toPoly4 θ).coeff m := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      obtain ⟨U, hU⟩ := ht_dvd_θ
      have hcoeff_e := congrArg (fun p : RawSource2 => p.coeff (jetMon3 (m 0) (m 1) (m 2))) hU
      rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, MvPolynomial.coeff_C_mul] at hcoeff_e
      have hev := congrArg (Polynomial.eval (algebraMap L SeedField α)) hcoeff_e
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at hev
      -- Compare coefficient of `z₀^(m 3)`!
      have hev_seed : (θ.coeff (jetMon3 (m 0) (m 1) (m 2))).eval (MvPolynomial.C α) = 0 := by
        apply IsFractionRing.injective SeedPoly SeedField
        rw [map_zero (algebraMap SeedPoly SeedField), ← hev, Polynomial.eval_map,
          show (algebraMap L SeedField) α = (algebraMap SeedPoly SeedField) (MvPolynomial.C α) from
            (IsScalarTower.algebraMap_apply L SeedPoly SeedField α).symm,
          Polynomial.eval₂_at_apply]
      have hcs := congrArg (fun p : SeedPoly => p.coeff (Finsupp.single (0 : Fin 2) (m 3))) hev_seed
      rw [MvPolynomial.coeff_zero] at hcs
      have hsum_eval : ((θ.coeff (jetMon3 (m 0) (m 1) (m 2))).eval (MvPolynomial.C α)).coeff (Finsupp.single 0 (m 3)) =
          ((toPoly4 θ).coeff m).eval α := by
        rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
          MvPolynomial.coeff_sum]
        have hsupp_sub : ((toPoly4 θ).coeff m).support ⊆ (θ.coeff (jetMon3 (m 0) (m 1) (m 2))).support := by
          intro a ha
          rw [Polynomial.mem_support_iff, coeff_toPoly4 hθ1] at ha
          exact Polynomial.mem_support_iff.mpr fun h => ha (by simp [coeffAt2, h])
        rw [Finset.sum_subset hsupp_sub (fun a _ hnot => by
          rw [Polynomial.notMem_support_iff.mp hnot, zero_mul])]
        apply Finset.sum_congr rfl; intro a _
        rw [← map_pow MvPolynomial.C, mul_comm, MvPolynomial.coeff_C_mul, coeff_toPoly4 hθ1, coeffAt2, mul_comm]
      rw [← hsum_eval]; exact hcs
    have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_sub_C α)).mpr hdvd_m
    have hdiv := Polynomial.modByMonic_add_div ((toPoly4 θ).coeff m) (Polynomial.X - Polynomial.C α)
    rw [hmod, zero_add] at hdiv; exact hdiv.symm
  · rw [mul_zero]; exact MvPolynomial.notMem_support_iff.mp hm

/-! #### `θ_z = sourceHasse2 0 1 θ` Nonvanishing, Coprimality, and Exact Chain Rule -/

lemma sourceHasse2_zero_one_eq_pderiv (P : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) :
    ((sourceHasse2 0 1 P).coeff e).coeff a = MvPolynomial.pderiv 0 ((P.coeff e).coeff a) := by
  apply MvPolynomial.ext; intro s
  change coeffAt2 (sourceHasse2 0 1 P) e a s = (MvPolynomial.pderiv 0 ((P.coeff e).coeff a)).coeff s
  rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq, MvPolynomial.coeff_pderiv, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one, mul_comm]

lemma thetaZ_ne_zero {θ : Source2} (hθ1 : IsOnePole θ)
    (ha_pos : 0 < (exactCaps 2 θ).2.2.2.1) (ha_lt : (exactCaps 2 θ).2.2.2.1 < K1.p) :
    sourceHasse2 0 1 θ ≠ 0 := by
  classical
  have hP5_ne : toPoly5 θ ≠ 0 := by
    intro h0; simp [exactCaps, h0] at ha_pos
  have hne := MvPolynomial.support_nonempty.mpr hP5_ne
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun m : Fin 5 →₀ ℕ => m 3)
  have hm3 : m0 3 = (exactCaps 2 θ).2.2.2.1 := by
    simpa [exactCaps, Finset.sup'_eq_sup hne] using hmax.symm
  intro hz
  have hc := congrArg (fun P => coeffAt2 P (jetMon3 (m0 0) (m0 1) (m0 2)) (m0 4) (Finsupp.single 0 (m0 3 - 1))) hz
  rw [show coeffAt2 0 _ _ _ = 0 from by simp [coeffAt2], coeffAt2_sourceHasse2, seedCoeff_coeff_eq] at hc
  have hadd : Finsupp.single (0 : Fin 2) (m0 3 - 1) + Finsupp.single (0 : Fin 2) 1 = Finsupp.single 0 (m0 3) := by
    rw [← Finsupp.single_add]; congr 1; omega
  have hch : (Finsupp.single (0 : Fin 2) (m0 3 - 1) 0 + 1).choose 1 = m0 3 := by
    simp only [Finsupp.single_eq_same, Nat.choose_one_right]; omega
  rw [hadd, hch] at hc
  have hne_coeff : coeffAt2 θ (jetMon3 (m0 0) (m0 1) (m0 2)) (m0 4) (Finsupp.single 0 (m0 3)) ≠ 0 := by
    rw [← coeff_toPoly5 hθ1]; exact MvPolynomial.mem_support_iff.mp hm0
  have hchar : (m0 3 : L) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff L K1.p] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  exact mul_ne_zero hchar hne_coeff hc

lemma thetaZ_not_dvd {θ : Source2} (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (ha_pos : 0 < (exactCaps 2 θ).2.2.2.1) (ha_lt : (exactCaps 2 θ).2.2.2.1 < K1.p) :
    ¬ MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
      MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 (sourceHasse2 0 1 θ)) := by
  intro hdvd
  obtain ⟨Q, hQ1, hQ⟩ := gauss_lemma_onePole hθ1 (isOnePole_sourceHasse2_zero 1 hθ1) hprim hdvd
  have hQne : Q ≠ 0 := fun h0 => thetaZ_ne_zero hθ1 ha_pos ha_lt (by rw [hQ, h0, mul_zero])
  have hP5 := toPoly5_ne_zero hθ1 hprim.1
  have hQ5 := toPoly5_ne_zero hQ1 hQne
  have hsum := max_weight_mul (fun m : Fin 5 →₀ ℕ => (m 3 : ℤ)) (fun a b => by simp) hP5 hQ5
  have hne_tz := MvPolynomial.support_nonempty.mpr (toPoly5_ne_zero (isOnePole_sourceHasse2_zero 1 hθ1) (thetaZ_ne_zero hθ1 ha_pos ha_lt))
  have hPQ_eq : toPoly5 θ * toPoly5 Q = toPoly5 (sourceHasse2 0 1 θ) := by rw [← map_mul, ← hQ]
  have hsup_eq : (toPoly5 (sourceHasse2 0 1 θ)).support.sup' hne_tz (fun m : Fin 5 →₀ ℕ => (m 3 : ℤ)) =
      (toPoly5 θ).support.sup' (MvPolynomial.support_nonempty.mpr hP5) (fun m : Fin 5 →₀ ℕ => (m 3 : ℤ)) +
      (toPoly5 Q).support.sup' (MvPolynomial.support_nonempty.mpr hQ5) (fun m : Fin 5 →₀ ℕ => (m 3 : ℤ)) := by
    rw [← hsum]
    congr 1
    exact congrArg MvPolynomial.support hPQ_eq.symm
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_tz (fun m : Fin 5 →₀ ℕ => (m 3 : ℤ))
  have hm_nz : coeffAt2 (sourceHasse2 0 1 θ) (jetMon3 (m 0) (m 1) (m 2)) (m 4) (Finsupp.single 0 (m 3)) ≠ 0 := by
    rw [← coeff_toPoly5 (isOnePole_sourceHasse2_zero 1 hθ1)]; exact MvPolynomial.mem_support_iff.mp hm
  rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq] at hm_nz
  have hm1_nz : coeffAt2 θ (jetMon3 (m 0) (m 1) (m 2)) (m 4) (Finsupp.single 0 (m 3 + 1)) ≠ 0 := by
    have := right_ne_zero_of_mul hm_nz
    rwa [← Finsupp.single_add] at this
  let m' : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3 + 1, m 4]
  have hm'_mem : m' ∈ (toPoly5 θ).support := by
    rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hθ1]
    have he : jetMon3 (m' 0) (m' 1) (m' 2) = jetMon3 (m 0) (m 1) (m 2) := by
      ext j; fin_cases j <;> simp [m', jetMon3]
    rw [he]; exact hm1_nz
  have hle_θ : ((m 3 + 1 : ℕ) : ℤ) ≤ (toPoly5 θ).support.sup' (MvPolynomial.support_nonempty.mpr hP5) (fun u => (u 3 : ℤ)) :=
    Finset.le_sup' (fun u : Fin 5 →₀ ℕ => (u 3 : ℤ)) hm'_mem
  have hnn_Q : (0 : ℤ) ≤ (toPoly5 Q).support.sup' (MvPolynomial.support_nonempty.mpr hQ5) (fun u => (u 3 : ℤ)) := by
    obtain ⟨u0, hu0⟩ := MvPolynomial.support_nonempty.mpr hQ5
    exact le_trans (Nat.cast_nonneg _) (Finset.le_sup' (fun u : Fin 5 →₀ ℕ => (u 3 : ℤ)) hu0)
  have heq_m : ((m 3 : ℕ) : ℤ) = (toPoly5 (sourceHasse2 0 1 θ)).support.sup' hne_tz (fun u => (u 3 : ℤ)) := hmax.symm
  omega

private lemma seedField_rep (x : SeedField) :
    ∃ a b : SeedPoly, b ≠ 0 ∧ x = algebraMap SeedPoly SeedField a / algebraMap SeedPoly SeedField b := by
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := SeedPoly) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb_mem, hab.symm⟩

private lemma pderiv0Field_wd (a₁ b₁ a₂ b₂ : SeedPoly) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : algebraMap SeedPoly SeedField a₁ / algebraMap SeedPoly SeedField b₁ =
      algebraMap SeedPoly SeedField a₂ / algebraMap SeedPoly SeedField b₂) :
    (algebraMap SeedPoly SeedField (MvPolynomial.pderiv 0 a₁ * b₁ - a₁ * MvPolynomial.pderiv 0 b₁)) /
      (algebraMap SeedPoly SeedField (b₁ * b₁)) =
    (algebraMap SeedPoly SeedField (MvPolynomial.pderiv 0 a₂ * b₂ - a₂ * MvPolynomial.pderiv 0 b₂)) /
      (algebraMap SeedPoly SeedField (b₂ * b₂)) := by
  have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h => hb₁ (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h => hb₂ (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hpoly : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective SeedPoly SeedField (by
    rw [map_mul (algebraMap SeedPoly SeedField), map_mul (algebraMap SeedPoly SeedField)]
    exact (div_eq_div_iff hb₁' hb₂').mp heq)
  have hder := congrArg (MvPolynomial.pderiv (R := L) (0 : Fin 2)) hpoly
  simp only [Derivation.leibniz, smul_eq_mul] at hder
  rw [div_eq_div_iff (by rw [map_mul]; exact mul_ne_zero hb₁' hb₁') (by rw [map_mul]; exact mul_ne_zero hb₂' hb₂')]
  rw [← map_mul, ← map_mul]; congr 1
  linear_combination (b₁ * b₂) * hder - (MvPolynomial.pderiv 0 b₁ * b₂ + b₁ * MvPolynomial.pderiv 0 b₂) * hpoly

private def pderiv0FieldFun (x : SeedField) : SeedField :=
  let a := (seedField_rep x).choose
  let b := (seedField_rep x).choose_spec.choose
  algebraMap SeedPoly SeedField (MvPolynomial.pderiv 0 a * b - a * MvPolynomial.pderiv 0 b) /
    algebraMap SeedPoly SeedField (b * b)

private lemma pderiv0FieldFun_div (a b : SeedPoly) (hb : b ≠ 0) :
    pderiv0FieldFun (algebraMap SeedPoly SeedField a / algebraMap SeedPoly SeedField b) =
      algebraMap SeedPoly SeedField (MvPolynomial.pderiv 0 a * b - a * MvPolynomial.pderiv 0 b) /
        algebraMap SeedPoly SeedField (b * b) :=
  pderiv0Field_wd _ _ a b (seedField_rep _).choose_spec.choose_spec.1 hb (seedField_rep _).choose_spec.choose_spec.2.symm

/-- Derivation `∂/∂z₀` on `SeedField = FractionRing SeedPoly` via quotient rule. -/
def pderiv0Field : Derivation L SeedField SeedField where
  toFun := pderiv0FieldFun
  map_add' x y := by
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := seedField_rep x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := seedField_rep y
    have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h => hb₁ (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h => hb₂ (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    have hsum : algebraMap SeedPoly SeedField a₁ / algebraMap SeedPoly SeedField b₁ +
        algebraMap SeedPoly SeedField a₂ / algebraMap SeedPoly SeedField b₂ =
        algebraMap SeedPoly SeedField (a₁ * b₂ + a₂ * b₁) / algebraMap SeedPoly SeedField (b₁ * b₂) := by
      rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb₁', hb₂']
    rw [hsum, pderiv0FieldFun_div _ _ (mul_ne_zero hb₁ hb₂), pderiv0FieldFun_div a₁ b₁ hb₁, pderiv0FieldFun_div a₂ b₂ hb₂]
    simp only [map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul]
    field_simp [hb₁', hb₂']; ring
  map_smul' c x := by
    obtain ⟨a, b, hb, rfl⟩ := seedField_rep x
    have hsm : c • (algebraMap SeedPoly SeedField a / algebraMap SeedPoly SeedField b) =
        algebraMap SeedPoly SeedField (c • a) / algebraMap SeedPoly SeedField b := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_div_assoc]; rfl
    rw [hsm, pderiv0FieldFun_div _ b hb, pderiv0FieldFun_div a b hb]
    have hpd : MvPolynomial.pderiv (R := L) (0 : Fin 2) (c • a) = c • MvPolynomial.pderiv (R := L) (0 : Fin 2) a :=
      LinearMap.map_smul (MvPolynomial.pderiv (R := L) (0 : Fin 2)).toLinearMap c a
    rw [hpd, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_sub, map_sub]
    dsimp only [SeedPoly] at *
    simp only [map_mul, ← IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L) SeedField, RingHom.id_apply]
    ring
  map_one_eq_zero' := by
    change pderiv0FieldFun 1 = 0
    have h1 : (1 : SeedField) = algebraMap SeedPoly SeedField 1 / algebraMap SeedPoly SeedField 1 := by simp
    rw [h1, pderiv0FieldFun_div 1 1 one_ne_zero]; simp
  leibniz' x y := by
    change pderiv0FieldFun (x * y) = x • pderiv0FieldFun y + y • pderiv0FieldFun x
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := seedField_rep x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := seedField_rep y
    have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h => hb₁ (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h => hb₂ (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    have hmul : (algebraMap SeedPoly SeedField a₁ / algebraMap SeedPoly SeedField b₁) *
        (algebraMap SeedPoly SeedField a₂ / algebraMap SeedPoly SeedField b₂) =
        algebraMap SeedPoly SeedField (a₁ * a₂) / algebraMap SeedPoly SeedField (b₁ * b₂) := by
      rw [map_mul, map_mul]; ring
    rw [hmul, pderiv0FieldFun_div _ _ (mul_ne_zero hb₁ hb₂), pderiv0FieldFun_div a₁ b₁ hb₁, pderiv0FieldFun_div a₂ b₂ hb₂]
    simp only [smul_eq_mul, map_sub, map_mul, map_add, Derivation.leibniz]
    field_simp [hb₁', hb₂']; ring

lemma pderiv0Field_algebraMap (f : SeedPoly) :
    pderiv0Field (algebraMap SeedPoly SeedField f) = algebraMap SeedPoly SeedField (MvPolynomial.pderiv 0 f) := by
  change pderiv0FieldFun (algebraMap SeedPoly SeedField f) = _
  have h1 : algebraMap SeedPoly SeedField f = algebraMap SeedPoly SeedField f / algebraMap SeedPoly SeedField 1 := by simp
  rw [h1, pderiv0FieldFun_div f 1 one_ne_zero]
  simp

/-! #### Exact `t^{e+2}` Chain Rule on `forward2Gen` -/

/-- Apply `pderiv0Field` coefficientwise to `Polynomial SeedField`. -/
def pderiv0Poly (f : Polynomial SeedField) : Polynomial SeedField :=
  ∑ a ∈ f.support, Polynomial.monomial a (pderiv0Field (f.coeff a))

/-- Apply `pderiv0Poly` coefficientwise to `RawSource2 = MvPolynomial (Fin 3) (Polynomial SeedField)`. -/
def pderiv0Raw (F : RawSource2) : RawSource2 :=
  ∑ m ∈ F.support, MvPolynomial.monomial m (pderiv0Poly (F.coeff m))

lemma coeff_pderiv0Poly (f : Polynomial SeedField) (a : ℕ) :
    (pderiv0Poly f).coeff a = pderiv0Field (f.coeff a) := by
  classical
  unfold pderiv0Poly; rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with ha
  · rfl
  · rw [not_not.mp ha, map_zero]

lemma pderiv0Poly_add (f g : Polynomial SeedField) :
    pderiv0Poly (f + g) = pderiv0Poly f + pderiv0Poly g := by
  apply Polynomial.ext; intro a; simp [coeff_pderiv0Poly]

lemma pderiv0Poly_mul (f g : Polynomial SeedField) :
    pderiv0Poly (f * g) = pderiv0Poly f * g + f * pderiv0Poly g := by
  apply Polynomial.ext; intro a
  rw [coeff_pderiv0Poly, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul,
    map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; rintro ⟨i, j⟩ _
  rw [Derivation.leibniz, coeff_pderiv0Poly, coeff_pderiv0Poly, smul_eq_mul, smul_eq_mul]; ring

lemma pderiv0Poly_C_const (c : L) :
    pderiv0Poly (Polynomial.C (algebraMap L SeedField c)) = 0 := by
  apply Polynomial.ext; intro a
  rw [coeff_pderiv0Poly, Polynomial.coeff_C, Polynomial.coeff_zero]
  split_ifs
  · exact pderiv0Field.map_algebraMap c
  · exact map_zero _

lemma pderiv0Poly_X_sub_C (α : L) :
    pderiv0Poly (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) = 0 := by
  apply Polynomial.ext; intro a
  rw [coeff_pderiv0Poly, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero]
  split_ifs <;> simp [pderiv0Field.map_algebraMap]

lemma pderiv0Poly_deriv (f : Polynomial SeedField) :
    pderiv0Poly f.derivative = (pderiv0Poly f).derivative := by
  apply Polynomial.ext; intro a
  rw [coeff_pderiv0Poly, Polynomial.coeff_derivative, Polynomial.coeff_derivative, coeff_pderiv0Poly,
    ← Nat.cast_add_one]
  rw [show (f.coeff (a + 1) * ((a + 1 : ℕ) : SeedField)) = ((a + 1 : ℕ) : L) • f.coeff (a + 1) by
    rw [Algebra.smul_def, map_natCast, mul_comm]]
  rw [pderiv0Field.map_smul, Algebra.smul_def, map_natCast, mul_comm]

lemma pderiv0Poly_hasse2 (f : Polynomial SeedField) :
    pderiv0Poly (hasse2 f) = hasse2 (pderiv0Poly f) := by
  apply Polynomial.ext; intro a
  rw [coeff_pderiv0Poly]
  have hcoeff : ∀ (g : Polynomial SeedField) (n : ℕ),
      (hasse2 g).coeff n = (((n + 2).choose 2 : ℕ) : L) • g.coeff (n + 2) := by
    intro g n
    induction g using Polynomial.induction_on' with
    | add p q hp hq => rw [hasse2_add, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add, smul_add]
    | monomial k c =>
      have hmon : hasse2 (Polynomial.monomial k c) =
          Polynomial.monomial (k - 2) ((((k.choose 2 : ℕ) : L)) • c) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, hasse2_mul, hasse2_C, Polynomial.derivative_C,
          zero_mul, zero_mul, add_zero, add_zero]
        have hXp : ∀ m : ℕ, hasse2 ((Polynomial.X : Polynomial SeedField) ^ m) =
            Polynomial.monomial (m - 2) (((m.choose 2 : ℕ) : SeedField)) := by
          intro m
          induction m with
          | zero =>
            rw [pow_zero, show hasse2 (1 : Polynomial SeedField) = 0 from by rw [← map_one Polynomial.C, hasse2_C]]
            simp
          | succ m ihm =>
            rw [pow_succ, hasse2_mul, hasse2_X, mul_zero, zero_add, Polynomial.derivative_X, mul_one, ihm,
              Polynomial.derivative_X_pow]
            cases m with
            | zero => simp
            | succ m =>
              cases m with
              | zero => simp
              | succ m =>
                rw [show m + 1 + 1 - 2 = m by omega, show m + 1 + 1 + 1 - 2 = m + 1 by omega,
                  show m + 1 + 1 - 1 = m + 1 by omega]
                rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
                have hch : (m + 2).choose 2 + (m + 2) = (m + 3).choose 2 := by
                  rw [Nat.choose_succ_succ (m + 2) 1, Nat.choose_one_right, add_comm]
                have hcast : (((m + 2).choose 2 : ℕ) : SeedField) + ((m + 2 : ℕ) : SeedField) =
                    (((m + 3).choose 2 : ℕ) : SeedField) := by rw [← Nat.cast_add, hch]
                calc Polynomial.C ((m + 1 + 1 : ℕ) : SeedField) * Polynomial.X ^ (m + 1) +
                      Polynomial.C (((m + 1 + 1).choose 2 : ℕ) : SeedField) * Polynomial.X ^ m * Polynomial.X
                    = (Polynomial.C (((m + 2).choose 2 : ℕ) : SeedField) + Polynomial.C ((m + 2 : ℕ) : SeedField)) *
                        Polynomial.X ^ (m + 1) := by rw [pow_succ]; ring
                  _ = Polynomial.C (((m + 3).choose 2 : ℕ) : SeedField) * Polynomial.X ^ (m + 1) := by
                        rw [← map_add, hcast]
        rw [hXp k, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          Algebra.smul_def, map_natCast, map_mul, map_natCast, Polynomial.C_eq_natCast]
        ring
      rw [hmon, Polynomial.coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · subst h2; rfl
      · cases k with
        | zero => simp [Nat.choose]
        | succ k => cases k with
          | zero => simp [Nat.choose]
          | succ k => omega
      · exfalso; apply h1; omega
      · simp
  rw [hcoeff f a, hcoeff (pderiv0Poly f) a, pderiv0Field.map_smul, coeff_pderiv0Poly]

lemma coeff_pderiv0Raw (F : RawSource2) (m : Fin 3 →₀ ℕ) :
    (pderiv0Raw F).coeff m = pderiv0Poly (F.coeff m) := by
  classical
  unfold pderiv0Raw; rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hm
  · rfl
  · rw [not_not.mp hm]; apply Polynomial.ext; intro a; simp [coeff_pderiv0Poly]

lemma pderiv0Raw_add (F G : RawSource2) : pderiv0Raw (F + G) = pderiv0Raw F + pderiv0Raw G := by
  apply MvPolynomial.ext; intro m; rw [MvPolynomial.coeff_add, coeff_pderiv0Raw, coeff_pderiv0Raw,
    coeff_pderiv0Raw, MvPolynomial.coeff_add, pderiv0Poly_add]

lemma pderiv0Raw_mul (F G : RawSource2) :
    pderiv0Raw (F * G) = pderiv0Raw F * G + F * pderiv0Raw G := by
  apply MvPolynomial.ext; intro m
  rw [coeff_pderiv0Raw, MvPolynomial.coeff_add, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
    MvPolynomial.coeff_mul]
  have hsum_p : ∀ (S : Finset ((Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ))) (f : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) → Polynomial SeedField),
      pderiv0Poly (∑ x ∈ S, f x) = ∑ x ∈ S, pderiv0Poly (f x) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => apply Polynomial.ext; intro a; simp [coeff_pderiv0Poly]
    | insert x S hx ih => rw [Finset.sum_insert hx, pderiv0Poly_add, ih, Finset.sum_insert hx]
  rw [hsum_p, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; rintro ⟨u, v⟩ _
  rw [pderiv0Poly_mul, coeff_pderiv0Raw, coeff_pderiv0Raw]

lemma pderiv0Raw_X (j : Fin 3) : pderiv0Raw (MvPolynomial.X j) = 0 := by
  apply MvPolynomial.ext; intro m
  rw [coeff_pderiv0Raw, MvPolynomial.coeff_X', show (0 : RawSource2).coeff m = 0 from rfl]
  apply Polynomial.ext; intro a; rw [coeff_pderiv0Poly, Polynomial.coeff_zero]
  split_ifs
  · rw [Polynomial.coeff_one]; split_ifs <;> simp [pderiv0Field.map_one_eq_zero]
  · simp

lemma pderiv0Raw_C (f : Polynomial SeedField) :
    pderiv0Raw (MvPolynomial.C f) = MvPolynomial.C (pderiv0Poly f) := by
  apply MvPolynomial.ext; intro m
  rw [coeff_pderiv0Raw, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs
  · rfl
  · apply Polynomial.ext; intro a; simp [coeff_pderiv0Poly]

lemma pderiv0Raw_dvd_of_t_pow_dvd (α : L) (v : ℕ) (F : RawSource2)
    (hdvd : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ v) : RawSource2) ∣ F) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ v) : RawSource2) ∣ pderiv0Raw F := by
  obtain ⟨G, rfl⟩ := hdvd
  rw [pderiv0Raw_mul, pderiv0Raw_C]
  have htp : pderiv0Poly ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ v) = 0 := by
    induction v with
    | zero => apply Polynomial.ext; intro a; rw [pow_zero, coeff_pderiv0Poly, Polynomial.coeff_one, Polynomial.coeff_zero]; split_ifs <;> simp
    | succ v ih => rw [pow_succ, pderiv0Poly_mul, ih, pderiv0Poly_X_sub_C, zero_mul, mul_zero, add_zero]
  rw [htp, map_zero, zero_mul, zero_add]
  exact dvd_mul_right _ _

/-- **Exact Algebraic `t^{e+2}` Chain Rule:**
For `t = X - α` and ANY `lift : Polynomial SeedField` and `P : Source2`,
`t^{e+2} * forward2Gen(t^e, lift)(sourceHasse2 0 1 P)` is an explicit `RawSource2`-linear combination
of `pderiv0Raw F`, `pderiv 0 F`, `pderiv 1 F`, `pderiv 2 F` where `F = forward2Gen(t^e, lift)(P)`. -/
theorem chain_rule_thetaZ (α : L) (e : ℕ) (lift : Polynomial SeedField) (P : Source2) :
    let t : Polynomial SeedField := Polynomial.X - Polynomial.C (algebraMap L SeedField α)
    let F : RawSource2 := forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift P
    MvPolynomial.C (t ^ (e + 2)) * forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift (sourceHasse2 0 1 P) =
      MvPolynomial.C (t ^ (e + 2)) * pderiv0Raw F -
      MvPolynomial.C (pderiv0Poly lift) *
        (MvPolynomial.C (t ^ 2) * MvPolynomial.pderiv 0 F -
         MvPolynomial.C (Polynomial.C (e : SeedField) * t) * MvPolynomial.pderiv 1 F +
         MvPolynomial.C (Polynomial.C (((e + 1).choose 2 : ℕ) : SeedField)) * MvPolynomial.pderiv 2 F) -
      MvPolynomial.C (pderiv0Poly lift.derivative) *
        (MvPolynomial.C (t ^ 2) * MvPolynomial.pderiv 1 F -
         MvPolynomial.C (Polynomial.C (e : SeedField) * t) * MvPolynomial.pderiv 2 F) -
      MvPolynomial.C (pderiv0Poly (hasse2 lift)) * (MvPolynomial.C (t ^ 2) * MvPolynomial.pderiv 2 F) := by
  classical
  dsimp only
  set t : Polynomial SeedField := Polynomial.X - Polynomial.C (algebraMap L SeedField α)
  let fwd := forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift
  have hH_eq : ((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField) = t ^ e := by
    simp [t]
  -- Define the RHS operator `Φ(F)` as an additive derivation on `RawSource2`!
  let Φ (F : RawSource2) : RawSource2 :=
    MvPolynomial.C (t ^ (e + 2)) * pderiv0Raw F -
    MvPolynomial.C (pderiv0Poly lift) *
      (MvPolynomial.C (t ^ 2) * MvPolynomial.pderiv 0 F -
       MvPolynomial.C (Polynomial.C (e : SeedField) * t) * MvPolynomial.pderiv 1 F +
       MvPolynomial.C (Polynomial.C (((e + 1).choose 2 : ℕ) : SeedField)) * MvPolynomial.pderiv 2 F) -
    MvPolynomial.C (pderiv0Poly lift.derivative) *
      (MvPolynomial.C (t ^ 2) * MvPolynomial.pderiv 1 F -
       MvPolynomial.C (Polynomial.C (e : SeedField) * t) * MvPolynomial.pderiv 2 F) -
    MvPolynomial.C (pderiv0Poly (hasse2 lift)) * (MvPolynomial.C (t ^ 2) * MvPolynomial.pderiv 2 F)
  have hΦ_add (F G : RawSource2) : Φ (F + G) = Φ F + Φ G := by
    dsimp only [Φ]; simp only [pderiv0Raw_add, map_add]; ring
  have hΦ_mul (F G : RawSource2) : Φ (F * G) = Φ F * G + F * Φ G := by
    dsimp only [Φ]
    simp only [pderiv0Raw_mul, Derivation.leibniz, smul_eq_mul]; ring
  have hsource_mul (A B : Source2) :
      sourceHasse2 0 1 (A * B) = sourceHasse2 0 1 A * B + A * sourceHasse2 0 1 B := by
    apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro a
    rw [MvPolynomial.coeff_add, Polynomial.coeff_add, sourceHasse2_zero_one_eq_pderiv,
      MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
      Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
      map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; rintro ⟨u, v⟩ _
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; rintro ⟨i, j⟩ _
    rw [Derivation.leibniz, sourceHasse2_zero_one_eq_pderiv, sourceHasse2_zero_one_eq_pderiv,
      smul_eq_mul, smul_eq_mul]; ring
  -- Check by induction on `P : Source2`!
  change MvPolynomial.C (t ^ (e + 2)) * fwd (sourceHasse2 0 1 P) = Φ (fwd P)
  induction P using MvPolynomial.induction_on with
  | C f =>
    have hLHS : sourceHasse2 0 1 (MvPolynomial.C f) =
        MvPolynomial.C (∑ a ∈ f.support, Polynomial.monomial a (MvPolynomial.pderiv 0 (f.coeff a))) := by
      apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro a
      rw [sourceHasse2_zero_one_eq_pderiv, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
      split_ifs
      · rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Polynomial.mem_support_iff]
        split_ifs with ha
        · rfl
        · rw [not_not.mp ha, map_zero]
      · simp
    have hfwdC (g : Polynomial SeedPoly) : fwd (MvPolynomial.C g) =
        MvPolynomial.C (g.map (algebraMap SeedPoly SeedField)) := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C g) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
    rw [hLHS, hfwdC, hfwdC]
    dsimp only [Φ]
    simp only [pderiv0Raw_C, MvPolynomial.pderiv_C, mul_zero, sub_self, add_zero]
    rw [show ∀ x : RawSource2, x - 0 - 0 - 0 = x from fun x => by ring]
    congr 1; congr 1
    apply Polynomial.ext; intro a
    rw [Polynomial.coeff_map, coeff_pderiv0Poly, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Polynomial.mem_support_iff]
    split_ifs with ha
    · exact (pderiv0Field_algebraMap (f.coeff a)).symm
    · rw [not_not.mp ha, map_zero, map_zero]
  | add A B hA hB =>
    rw [map_add, map_add, map_add, mul_add, hΦ_add, hA, hB]
  | mul_X A j hA =>
    have hXj_zero : sourceHasse2 0 1 (MvPolynomial.X j) = 0 := by
      apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro a
      rw [sourceHasse2_zero_one_eq_pderiv, show ((0 : Source2).coeff m).coeff a = 0 from by simp,
        MvPolynomial.coeff_X']
      split_ifs
      · rw [Polynomial.coeff_one]; split_ifs <;> simp
      · simp
    have hΦ_Xj : Φ (fwd (MvPolynomial.X j)) = 0 := by
      have hte0 : ∀ k : ℕ, pderiv0Poly (t ^ k) = 0 := by
        intro k
        induction k with
        | zero => apply Polynomial.ext; intro a; rw [pow_zero, coeff_pderiv0Poly, Polynomial.coeff_one, Polynomial.coeff_zero]; split_ifs <;> simp
        | succ k ih => rw [pow_succ, pderiv0Poly_mul, ih, pderiv0Poly_X_sub_C, zero_mul, mul_zero, add_zero]
      have hte0e : pderiv0Poly (t ^ e) = 0 := hte0 e
      have hte1 : pderiv0Poly (t ^ e).derivative = 0 := by rw [pderiv0Poly_deriv, hte0e, Polynomial.derivative_zero]
      have hte2 : pderiv0Poly (hasse2 (t ^ e)) = 0 := by rw [pderiv0Poly_hasse2, hte0e]; simp [hasse2]
      fin_cases j
      · change Φ (fwd (MvPolynomial.X 0)) = 0
        have hx0 : fwd (MvPolynomial.X 0) = MvPolynomial.C (t ^ e) * MvPolynomial.X 0 + MvPolynomial.C lift := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; simp [hH_eq]
        rw [hx0]; dsimp only [Φ]
        simp only [pderiv0Raw_add, pderiv0Raw_mul, pderiv0Raw_C, pderiv0Raw_X, hte0e, map_zero,
          zero_mul, mul_zero, zero_add, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X, smul_eq_mul]
        norm_num [pow_add]; ring
      · change Φ (fwd (MvPolynomial.X 1)) = 0
        have hx1 : fwd (MvPolynomial.X 1) = MvPolynomial.C (t ^ e) * MvPolynomial.X 1 +
            MvPolynomial.C (t ^ e).derivative * MvPolynomial.X 0 + MvPolynomial.C lift.derivative := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; simp [hH_eq]
        rw [hx1]; dsimp only [Φ]
        simp only [pderiv0Raw_add, pderiv0Raw_mul, pderiv0Raw_C, pderiv0Raw_X, hte0e, hte1, map_zero,
          zero_mul, mul_zero, zero_add, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X, smul_eq_mul]
        norm_num
        have hmul1 : t ^ 2 * (t ^ e).derivative - Polynomial.C (e : SeedField) * t * t ^ e = 0 := by
          have := xSubC_mul_deriv_pow (algebraMap L SeedField α) e
          calc t ^ 2 * (t ^ e).derivative - Polynomial.C (e : SeedField) * t * t ^ e
              = t * (t * (t ^ e).derivative - Polynomial.C (e : SeedField) * t ^ e) := by ring
            _ = t * 0 := by rw [this, sub_self]
            _ = 0 := mul_zero _
        have hmul1C : MvPolynomial.C (t ^ 2) * MvPolynomial.C (t ^ e).derivative -
            MvPolynomial.C (Polynomial.C (e : SeedField) * t) * MvPolynomial.C (t ^ e) = (0 : RawSource2) := by
          rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← MvPolynomial.C_sub, hmul1, map_zero]
        simp only [map_pow, map_mul, Polynomial.C_eq_natCast, map_natCast] at hmul1C
        linear_combination -(MvPolynomial.C (pderiv0Poly lift)) * hmul1C
      · change Φ (fwd (MvPolynomial.X 2)) = 0
        have hx2 : fwd (MvPolynomial.X 2) = MvPolynomial.C (t ^ e) * MvPolynomial.X 2 +
            MvPolynomial.C (t ^ e).derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 (t ^ e)) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; simp [hH_eq]
        rw [hx2]; dsimp only [Φ]
        simp only [pderiv0Raw_add, pderiv0Raw_mul, pderiv0Raw_C, pderiv0Raw_X, hte0e, hte1, hte2, map_zero,
          zero_mul, mul_zero, zero_add, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X, smul_eq_mul]
        norm_num
        have hmul1C : MvPolynomial.C (t ^ 2) * MvPolynomial.C (t ^ e).derivative -
            MvPolynomial.C (Polynomial.C (e : SeedField) * t) * MvPolynomial.C (t ^ e) = (0 : RawSource2) := by
          rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← MvPolynomial.C_sub]
          have := xSubC_mul_deriv_pow (algebraMap L SeedField α) e
          have : t ^ 2 * (t ^ e).derivative - Polynomial.C (e : SeedField) * t * t ^ e = 0 := by
            calc _ = t * (t * (t ^ e).derivative - Polynomial.C (e : SeedField) * t ^ e) := by ring
              _ = 0 := by rw [this, sub_self, mul_zero]
          rw [this, map_zero]
        have hmul2C : MvPolynomial.C (t ^ 2) * MvPolynomial.C (hasse2 (t ^ e)) -
            MvPolynomial.C (Polynomial.C (e : SeedField) * t) * MvPolynomial.C (t ^ e).derivative +
            MvPolynomial.C (Polynomial.C (((e + 1).choose 2 : ℕ) : SeedField)) * MvPolynomial.C (t ^ e) = (0 : RawSource2) := by
          rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul,
            ← MvPolynomial.C_sub, ← MvPolynomial.C_add]
          have h1 := xSubC_mul_deriv_pow (algebraMap L SeedField α) e
          have h2 := xSubC_sq_mul_hasse2_pow (algebraMap L SeedField α) e
          have hch : (((e.choose 2 : ℕ) : SeedField) + (((e + 1).choose 2 : ℕ) : SeedField)) =
              (e : SeedField) * (e : SeedField) := by
            rw [← Nat.cast_add, ← Nat.cast_mul, choose_add_choose_succ_two]
          have h0 : t ^ 2 * hasse2 (t ^ e) - Polynomial.C (e : SeedField) * t * (t ^ e).derivative +
              Polynomial.C (((e + 1).choose 2 : ℕ) : SeedField) * t ^ e = 0 := by
            calc _ = Polynomial.C ((e.choose 2 : ℕ) : SeedField) * t ^ e -
                    Polynomial.C (e : SeedField) * (t * (t ^ e).derivative) +
                    Polynomial.C (((e + 1).choose 2 : ℕ) : SeedField) * t ^ e := by rw [h2]; ring
              _ = Polynomial.C (((e.choose 2 : ℕ) : SeedField) + (((e + 1).choose 2 : ℕ) : SeedField) -
                    (e : SeedField) * (e : SeedField)) * t ^ e := by rw [h1]; simp only [map_sub, map_add, map_mul]; ring
              _ = 0 := by rw [hch, sub_self, map_zero, zero_mul]
          rw [h0, map_zero]
        simp only [map_pow, map_mul, Polynomial.C_eq_natCast, map_natCast] at hmul1C hmul2C
        linear_combination -(MvPolynomial.C (pderiv0Poly lift)) * hmul2C -
          (MvPolynomial.C (pderiv0Poly lift.derivative)) * hmul1C
    rw [hsource_mul, hXj_zero, mul_zero, add_zero, map_mul, map_mul, ← mul_assoc, hA, hΦ_mul, hΦ_Xj, mul_zero, add_zero]

lemma localVal_thetaZ_pole (α : L) (e : ℕ) (lift : Polynomial SeedField) (θ : Source2)
    (hθz : sourceHasse2 0 1 θ ≠ 0) :
    localVal α e lift θ - (e + 2) ≤ localVal α e lift (sourceHasse2 0 1 θ) := by
  set F := forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift θ
  set Fz := forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift (sourceHasse2 0 1 θ)
  have hFz_ne : Fz ≠ 0 := fun h => hθz (forward2Gen_pow_injective α e lift (h.trans (map_zero _).symm))
  by_cases hF : F = 0
  · unfold localVal; rw [dif_pos hF]; omega
  · set t : Polynomial SeedField := Polynomial.X - Polynomial.C (algebraMap L SeedField α)
    set ν := localVal α e lift θ
    have hdvdF : (MvPolynomial.C (t ^ ν) : RawSource2) ∣ F :=
      (t_pow_dvd_forward2Gen_iff α e lift θ hF ν).mpr le_rfl
    have hpd0 : (MvPolynomial.C (t ^ ν) : RawSource2) ∣ pderiv0Raw F := pderiv0Raw_dvd_of_t_pow_dvd α ν F hdvdF
    have hpdj (j : Fin 3) : (MvPolynomial.C (t ^ ν) : RawSource2) ∣ MvPolynomial.pderiv j F := by
      obtain ⟨G, hG⟩ := hdvdF
      rw [hG, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
      exact dvd_mul_right _ _
    have hcr := chain_rule_thetaZ α e lift θ
    have hdvd_lhs : (MvPolynomial.C (t ^ ν) : RawSource2) ∣ MvPolynomial.C (t ^ (e + 2)) * Fz := by
      change (MvPolynomial.C (t ^ ν) : RawSource2) ∣
        MvPolynomial.C (t ^ (e + 2)) * forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift (sourceHasse2 0 1 θ)
      rw [hcr]
      have hdvd_sub : ∀ {x y : RawSource2}, (MvPolynomial.C (t ^ ν) : RawSource2) ∣ x →
          (MvPolynomial.C (t ^ ν) : RawSource2) ∣ y → (MvPolynomial.C (t ^ ν) : RawSource2) ∣ x - y := by
        rintro x y ⟨u1, rfl⟩ ⟨u2, rfl⟩; exact ⟨u1 - u2, by ring⟩
      have h1 : (MvPolynomial.C (t ^ ν) : RawSource2) ∣ MvPolynomial.C (t ^ (e + 2)) * pderiv0Raw F :=
        dvd_mul_of_dvd_right hpd0 _
      have h2a : (MvPolynomial.C (t ^ ν) : RawSource2) ∣
          MvPolynomial.C (t ^ 2) * MvPolynomial.pderiv 0 F -
          MvPolynomial.C (Polynomial.C (e : SeedField) * t) * MvPolynomial.pderiv 1 F :=
        hdvd_sub (dvd_mul_of_dvd_right (hpdj 0) _) (dvd_mul_of_dvd_right (hpdj 1) _)
      have h2 : (MvPolynomial.C (t ^ ν) : RawSource2) ∣
          MvPolynomial.C (pderiv0Poly lift) *
            (MvPolynomial.C (t ^ 2) * MvPolynomial.pderiv 0 F -
             MvPolynomial.C (Polynomial.C (e : SeedField) * t) * MvPolynomial.pderiv 1 F +
             MvPolynomial.C (Polynomial.C (((e + 1).choose 2 : ℕ) : SeedField)) * MvPolynomial.pderiv 2 F) :=
        dvd_mul_of_dvd_right (dvd_add h2a (dvd_mul_of_dvd_right (hpdj 2) _)) _
      have h3 : (MvPolynomial.C (t ^ ν) : RawSource2) ∣
          MvPolynomial.C (pderiv0Poly lift.derivative) *
            (MvPolynomial.C (t ^ 2) * MvPolynomial.pderiv 1 F -
             MvPolynomial.C (Polynomial.C (e : SeedField) * t) * MvPolynomial.pderiv 2 F) :=
        dvd_mul_of_dvd_right (hdvd_sub (dvd_mul_of_dvd_right (hpdj 1) _)
          (dvd_mul_of_dvd_right (hpdj 2) _)) _
      have h4 : (MvPolynomial.C (t ^ ν) : RawSource2) ∣
          MvPolynomial.C (pderiv0Poly (hasse2 lift)) * (MvPolynomial.C (t ^ 2) * MvPolynomial.pderiv 2 F) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hpdj 2) _) _
      exact hdvd_sub (hdvd_sub (hdvd_sub h1 h2) h3) h4
    rw [← t_pow_dvd_forward2Gen_iff α e lift (sourceHasse2 0 1 θ) hFz_ne]
    by_cases hle : ν ≤ e + 2
    · rw [Nat.sub_eq_zero_of_le hle, pow_zero, map_one]; exact one_dvd _
    · obtain ⟨U, hU⟩ := hdvd_lhs
      have hsplit : t ^ ν = t ^ (e + 2) * t ^ (ν - (e + 2)) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hsplit, map_mul, mul_assoc] at hU
      refine ⟨U, mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))) hU⟩

lemma localVal_thetaZ_ord (α w : L) (θ : Source2) (hθz : sourceHasse2 0 1 θ ≠ 0) :
    localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ ≤
      localVal α 1 (Polynomial.C (algebraMap L SeedField w)) (sourceHasse2 0 1 θ) := by
  set lift : Polynomial SeedField := Polynomial.C (algebraMap L SeedField w)
  set F := forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) lift θ
  set Fz := forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) lift (sourceHasse2 0 1 θ)
  have hFz_ne : Fz ≠ 0 := fun h => hθz (forward2Gen_pow_injective α 1 lift (h.trans (map_zero _).symm))
  by_cases hF : F = 0
  · unfold localVal; rw [dif_pos hF]; omega
  · have hl0 : pderiv0Poly lift = 0 := pderiv0Poly_C_const w
    have hl1 : pderiv0Poly lift.derivative = 0 := by rw [Polynomial.derivative_C]; apply Polynomial.ext; intro a; simp [coeff_pderiv0Poly]
    have hl2 : pderiv0Poly (hasse2 lift) = 0 := by rw [hasse2_C]; apply Polynomial.ext; intro a; simp [coeff_pderiv0Poly]
    have hcr := chain_rule_thetaZ α 1 lift θ
    dsimp only at hcr
    simp only [hl0, hl1, hl2, map_zero, zero_mul] at hcr
    have hcr' : MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (1 + 2)) * Fz =
        MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (1 + 2)) * pderiv0Raw F := by
      linear_combination hcr
    have hFeq : Fz = pderiv0Raw F :=
      mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (pow_ne_zero (1 + 2) (Polynomial.X_sub_C_ne_zero _))) hcr'
    rw [← t_pow_dvd_forward2Gen_iff α 1 lift (sourceHasse2 0 1 θ) hFz_ne]
    change MvPolynomial.C _ ∣ Fz
    rw [hFeq]
    exact pderiv0Raw_dvd_of_t_pow_dvd α _ F ((t_pow_dvd_forward2Gen_iff α 1 lift θ hF _).mpr le_rfl)

/-! #### Generalized Local Evaluation Divisibility (`evalAt2_div_of_local_fwd`) -/

/-- If `P : Source2` satisfies `(X - α)^N ∣ forward2Gen ((X - α)^e) (singleLift 0 Crt) P`
and `(X - α)^e ∣ Dpole.block 0`, then at every retained `(z, S)` with `MarkResidues Dpole z S`,
`(X - α)^N ∣ evalAt2 P z S`. -/
theorem evalAt2_div_of_local_pole {h e N : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (α : L) (hdvdB : (Polynomial.X - Polynomial.C α) ^ e ∣ Dpole.block 0)
    {P : Source2}
    (hP : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ N) : RawSource2) ∣
      forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) P)
    {z : K} {S : Polynomial K} (hres : MarkResidues Dpole z S) :
    (Polynomial.X - Polynomial.C α) ^ N ∣ evalAt2 P z S := by
  have hdvd_den : (Crt.denominator 0).eval (seedPair z 0) ≠ 0 :=
    Crt.regular 0 (seedPair z 0) (hres 0).1
  let evSingle : Polynomial L :=
    ((Crt.denominator 0).eval (seedPair z 0))⁻¹ •
      (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0))
  have hcongB : Dpole.block 0 ∣ liftPoly S - evSingle := by
    have hi := (hres 0).2
    have hcop := (hres 0).1
    have hcr : Dpole.block 0 ∣ residueAt Dpole 0 (seedPair z 0) *
        (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0)) +
        Polynomial.C ((Crt.denominator 0).eval (seedPair z 0) * seedPair z 0) * Dpole.offset 0 := by
      obtain ⟨q, hq⟩ := Crt.congruence 0
      refine ⟨q.map (Polynomial.evalRingHom (seedPair z 0)), ?_⟩
      have h1 := congrArg (Polynomial.map (Polynomial.evalRingHom (seedPair z 0))) hq
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_C] at h1
      have hfix : (Polynomial.evalRingHom (seedPair z 0)).comp Polynomial.C = RingHom.id L := by ext a; simp
      simpa [residueAt, hfix] using h1
    have hscaled : Dpole.block 0 ∣ residueAt Dpole 0 (seedPair z 0) *
        (Polynomial.C ((Crt.denominator 0).eval (seedPair z 0)) * liftPoly S -
          (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0))) := by
      have hmul := dvd_mul_of_dvd_right hi (Polynomial.C ((Crt.denominator 0).eval (seedPair z 0)))
      have hsub := dvd_sub hmul hcr
      have hring : residueAt Dpole 0 (seedPair z 0) *
          (Polynomial.C ((Crt.denominator 0).eval (seedPair z 0)) * liftPoly S -
            (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0))) =
          Polynomial.C ((Crt.denominator 0).eval (seedPair z 0)) *
            (residueAt Dpole 0 (seedPair z 0) * liftPoly S + Polynomial.C (seedPair z 0) * Dpole.offset 0) -
          (residueAt Dpole 0 (seedPair z 0) * (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0)) +
            Polynomial.C ((Crt.denominator 0).eval (seedPair z 0) * seedPair z 0) * Dpole.offset 0) := by
        rw [map_mul]; ring
      rw [hring]; exact hsub
    have hmuli := hcop.symm.dvd_of_dvd_mul_left hscaled
    have hinv := dvd_mul_of_dvd_right hmuli (Polynomial.C ((Crt.denominator 0).eval (seedPair z 0))⁻¹)
    have heq : liftPoly S - evSingle =
        Polynomial.C ((Crt.denominator 0).eval (seedPair z 0))⁻¹ *
          (Polynomial.C ((Crt.denominator 0).eval (seedPair z 0)) * liftPoly S -
            (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0))) := by
      dsimp only [evSingle]
      rw [Polynomial.smul_eq_C_mul, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdvd_den, map_one, one_mul]
    rw [heq]; exact hinv
  obtain ⟨Q, hQ⟩ := hdvdB.trans hcongB
  have hsL : liftPoly S = (Polynomial.X - Polynomial.C α) ^ e * Q + evSingle := by
    rw [← hQ, sub_add_cancel]
  -- Local ring `Rz` of fractions regular at `seedPair z`:
  let Rz : Subring SeedField :=
    { carrier := {x | ∃ a b : SeedPoly, evalSeedAt z b ≠ 0 ∧
        x = algebraMap SeedPoly SeedField a / algebraMap SeedPoly SeedField b}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, by rw [map_mul, map_mul]; ring⟩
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
      neg_mem' := by rintro _ ⟨a, b, hb, rfl⟩; exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩ }
  have hspec_wd (a₁ b₁ a₂ b₂ : SeedPoly) (hb₁ : evalSeedAt z b₁ ≠ 0) (hb₂ : evalSeedAt z b₂ ≠ 0)
      (heq : algebraMap SeedPoly SeedField a₁ / algebraMap SeedPoly SeedField b₁ =
        algebraMap SeedPoly SeedField a₂ / algebraMap SeedPoly SeedField b₂) :
      evalSeedAt z a₁ / evalSeedAt z b₁ = evalSeedAt z a₂ / evalSeedAt z b₂ := by
    have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
      hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
      hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hpoly : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective SeedPoly SeedField (by
      rw [map_mul, map_mul]; exact (div_eq_div_iff hb₁' hb₂').mp heq)
    have hev : evalSeedAt z a₁ * evalSeedAt z b₂ = evalSeedAt z a₂ * evalSeedAt z b₁ := by
      simpa [map_mul] using congrArg (evalSeedAt z) hpoly
    exact (div_eq_div_iff hb₁ hb₂).mpr hev
  let specZ : Rz →+* L :=
    { toFun := fun x => evalSeedAt z x.2.choose / evalSeedAt z x.2.choose_spec.choose
      map_one' := by
        simpa using hspec_wd _ _ 1 1 (one_mem Rz).choose_spec.choose_spec.1 (by simp)
          ((one_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
      map_mul' := fun x y => by
        simpa [map_mul, div_mul_div_comm] using hspec_wd _ _ (x.2.choose * y.2.choose)
          (x.2.choose_spec.choose * y.2.choose_spec.choose)
          (mul_mem x.2 y.2).choose_spec.choose_spec.1
          (by rw [map_mul]; exact mul_ne_zero x.2.choose_spec.choose_spec.1 y.2.choose_spec.choose_spec.1)
          ((mul_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
            have hx := x.2.choose_spec.choose_spec.2; have hy := y.2.choose_spec.choose_spec.2
            calc (x : SeedField) * (y : SeedField) = _ := congrArg₂ (· * ·) hx hy
              _ = _ := by rw [map_mul, map_mul]; ring))
      map_zero' := by
        simpa using hspec_wd _ _ 0 1 (zero_mem Rz).choose_spec.choose_spec.1 (by simp)
          ((zero_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
      map_add' := fun x y => by
        have hb₁ := x.2.choose_spec.choose_spec.1; have hb₂ := y.2.choose_spec.choose_spec.1
        have hb₁' : algebraMap SeedPoly SeedField x.2.choose_spec.choose ≠ 0 := fun h =>
          hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have hb₂' : algebraMap SeedPoly SeedField y.2.choose_spec.choose ≠ 0 := fun h =>
          hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have h := hspec_wd _ _
          (x.2.choose * y.2.choose_spec.choose + y.2.choose * x.2.choose_spec.choose)
          (x.2.choose_spec.choose * y.2.choose_spec.choose)
          (add_mem x.2 y.2).choose_spec.choose_spec.1 (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂)
          ((add_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
            have hx := x.2.choose_spec.choose_spec.2; have hy := y.2.choose_spec.choose_spec.2
            calc (x : SeedField) + (y : SeedField) = _ := congrArg₂ (· + ·) hx hy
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
  have hspec_L (c : L) : specZ (toRzL c) = c := by simpa [toRzL, evalSeedAt] using hspec_alg (MvPolynomial.C c)
  have hden_mem : (seedInField 0 (Crt.denominator 0))⁻¹ ∈ Rz := by
    refine ⟨1, (Crt.denominator 0).eval₂ MvPolynomial.C (MvPolynomial.X 0), ?_, ?_⟩
    · rw [evalSeedAt, Polynomial.hom_eval₂]
      have h1 : (MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C = RingHom.id L := by ext c; simp
      have h2 : (MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X 0 : SeedPoly) = seedPair z 0 := by simp
      rw [h1, h2]; exact hdvd_den
    · rw [map_one, one_div]; congr 1
      rw [seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hcomp : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField := by
        ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
      rw [hcomp]
  let tRz : Polynomial Rz := Polynomial.X - Polynomial.C (toRzL α)
  let HRz : Polynomial Rz := tRz ^ e
  let liftRz : Polynomial Rz :=
    (⟨(seedInField 0 (Crt.denominator 0))⁻¹, hden_mem⟩ : Rz) •
      (Crt.numerator 0).map (Polynomial.eval₂RingHom toRzL (toRzSeed (MvPolynomial.X 0)))
  have htRz_map : tRz.map Rz.subtype = Polynomial.X - Polynomial.C (algebraMap L SeedField α) := by
    simp only [tRz, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact congrArg (fun c => Polynomial.X - Polynomial.C c)
      (IsScalarTower.algebraMap_apply L SeedPoly SeedField α).symm
  have hHRz_map : HRz.map Rz.subtype = ((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField) := by
    rw [Polynomial.map_pow, htRz_map, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have htRz_spec : tRz.map specZ = Polynomial.X - Polynomial.C α := by
    simp [tRz, hspec_L]
  have hHRz_spec : HRz.map specZ = (Polynomial.X - Polynomial.C α) ^ e := by
    rw [Polynomial.map_pow, htRz_spec]
  have hliftRz_map : liftRz.map Rz.subtype = singleLift 0 Crt := by
    simp only [liftRz, singleLift, Polynomial.map_smul, Polynomial.map_map]
    congr 1
    exact congrArg (fun φ : Polynomial L →+* SeedField => (Crt.numerator 0).map φ) (RingHom.ext fun f => by
      change Rz.subtype (f.eval₂ toRzL (toRzSeed (MvPolynomial.X 0))) = seedInField 0 f
      rw [Polynomial.hom_eval₂, seedInField, Polynomial.aeval_def]; rfl)
  have hliftRz_spec : liftRz.map specZ = evSingle := by
    simp only [liftRz, evSingle, Polynomial.map_smul, Polynomial.map_map]
    congr 1
    · have hsf : seedInField 0 (Crt.denominator 0) =
          algebraMap SeedPoly SeedField ((Crt.denominator 0).eval₂ MvPolynomial.C (MvPolynomial.X 0)) := by
        rw [seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomp : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField := by
          ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
        rw [hcomp]
      have hev : evalSeedAt z ((Crt.denominator 0).eval₂ MvPolynomial.C (MvPolynomial.X 0)) =
          (Crt.denominator 0).eval (seedPair z 0) := by
        rw [evalSeedAt, Polynomial.hom_eval₂]
        have h1 : (MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C = RingHom.id L := by ext c; simp
        have h2 : (MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X 0 : SeedPoly) = seedPair z 0 := by simp
        rw [h1, h2]; rfl
      have h1 := hspec_wd _ _ 1 ((Crt.denominator 0).eval₂ MvPolynomial.C (MvPolynomial.X 0))
        hden_mem.choose_spec.choose_spec.1 (by rw [hev]; exact hdvd_den)
        (hden_mem.choose_spec.choose_spec.2.symm.trans (by rw [hsf, map_one, one_div]))
      change evalSeedAt z _ / evalSeedAt z _ = _
      simpa [hev] using h1
    · exact congrArg (fun φ : Polynomial L →+* L => (Crt.numerator 0).map φ) (RingHom.ext fun f => by
        change specZ (f.eval₂ toRzL (toRzSeed (MvPolynomial.X 0))) = f.eval (seedPair z 0)
        rw [Polynomial.hom_eval₂]
        have h1 : specZ.comp toRzL = RingHom.id L := RingHom.ext hspec_L
        have h2 : specZ (toRzSeed (MvPolynomial.X 0)) = seedPair z 0 := by
          simpa [toRzSeed, evalSeedAt] using hspec_alg (MvPolynomial.X 0)
        rw [h1, h2]; rfl)
  let PRz : MvPolynomial (Fin 3) (Polynomial Rz) :=
    forward2Raw HRz liftRz (MvPolynomial.map (Polynomial.mapRingHom toRzSeed) P)
  have hPRz_map : MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) PRz =
      forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) P := by
    have hhom : ((MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)).comp
          ((forward2Raw HRz liftRz).toRingHom.comp (MvPolynomial.map (Polynomial.mapRingHom toRzSeed)))) =
        (forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro f
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        change MvPolynomial.map _ (forward2Raw HRz liftRz (MvPolynomial.C _)) =
          forward2Gen _ _ (MvPolynomial.C f)
        have h1 : forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f)) =
            MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f) := by unfold forward2Raw; rw [MvPolynomial.aeval_C]; rfl
        have h2 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) (MvPolynomial.C f) =
            MvPolynomial.C (f.map (algebraMap SeedPoly SeedField)) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C f) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
        rw [h1, h2, MvPolynomial.map_C]; congr 1; simp only [Polynomial.coe_mapRingHom, Polynomial.map_map]; rfl
      · intro j
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X]
        change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X j)) =
          forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) (MvPolynomial.X j)
        fin_cases j
        · dsimp only
          change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 0)) =
            forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) (MvPolynomial.X 0)
          have h1 : forward2Raw HRz liftRz (MvPolynomial.X 0) =
              MvPolynomial.C HRz * MvPolynomial.X 0 + MvPolynomial.C liftRz := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) (MvPolynomial.X 0) =
              MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)) * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift 0 Crt) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
            Polynomial.coe_mapRingHom, hHRz_map, hliftRz_map]
        · dsimp only
          change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 1)) =
            forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) (MvPolynomial.X 1)
          have h1 : forward2Raw HRz liftRz (MvPolynomial.X 1) =
              MvPolynomial.C HRz * MvPolynomial.X 1 + MvPolynomial.C HRz.derivative * MvPolynomial.X 0 +
                MvPolynomial.C liftRz.derivative := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) (MvPolynomial.X 1) =
              MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)) * MvPolynomial.X 1 +
                MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)).derivative * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift 0 Crt).derivative := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
            MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
            ← Polynomial.derivative_map, ← Polynomial.derivative_map, hHRz_map, hliftRz_map]
        · dsimp only
          change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 2)) =
            forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) (MvPolynomial.X 2)
          have h1 : forward2Raw HRz liftRz (MvPolynomial.X 2) =
              MvPolynomial.C HRz * MvPolynomial.X 2 + MvPolynomial.C HRz.derivative * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 HRz) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 liftRz) := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) (MvPolynomial.X 2) =
              MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)) * MvPolynomial.X 2 +
                MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)).derivative * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField))) * MvPolynomial.X 0 +
                MvPolynomial.C (hasse2 (singleLift 0 Crt)) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_add, map_add, map_mul, map_mul, map_mul, MvPolynomial.map_C,
            MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
            MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
            ← Polynomial.derivative_map, ← hasse2_map, ← hasse2_map, hHRz_map, hliftRz_map]
    exact RingHom.congr_fun hhom P
  have htN_monic : (tRz ^ N).Monic := (Polynomial.monic_X_sub_C _).pow N
  have hdvd_Rz : MvPolynomial.C (tRz ^ N) ∣ PRz := by
    have hcoeff : ∀ m, tRz ^ N ∣ PRz.coeff m := by
      intro m
      obtain ⟨W0, hW0⟩ := hP
      have hsf : (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ N ∣
          (forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) P).coeff m := by
        rw [hW0, MvPolynomial.coeff_C_mul]; exact dvd_mul_right _ _
      rw [← hPRz_map, MvPolynomial.coeff_map] at hsf
      have hrem : (PRz.coeff m) %ₘ (tRz ^ N) = 0 := by
        apply Polynomial.map_injective Rz.subtype Subtype.val_injective
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ htN_monic, Polynomial.map_pow, htRz_map]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd ((Polynomial.monic_X_sub_C _).pow N)).mpr hsf
      exact (Polynomial.modByMonic_eq_zero_iff_dvd htN_monic).mp hrem
    refine ⟨∑ m ∈ PRz.support, MvPolynomial.monomial m (PRz.coeff m /ₘ (tRz ^ N)), ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with hm
    · have hd := (Polynomial.modByMonic_eq_zero_iff_dvd htN_monic).mpr (hcoeff m)
      have hdiv := Polynomial.modByMonic_add_div (PRz.coeff m) (tRz ^ N)
      rw [hd, zero_add] at hdiv; exact hdiv.symm
    · simp [show PRz.coeff m = 0 by simpa using hm]
  let evQ : MvPolynomial (Fin 3) (Polynomial Rz) →+* Polynomial L :=
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom specZ) ![Q, Q.derivative, hasse2 Q]
  have hevQ_PRz : evQ PRz = evalAt2 P z S := by
    have hhom : evQ.comp ((forward2Raw HRz liftRz).toRingHom.comp
          (MvPolynomial.map (Polynomial.mapRingHom toRzSeed))) =
        MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)] := by
      apply MvPolynomial.ringHom_ext
      · intro f
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        have h1 : forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f)) =
            MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f) := by unfold forward2Raw; rw [MvPolynomial.aeval_C]; rfl
        change evQ (forward2Raw HRz liftRz (MvPolynomial.C _)) = _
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
    exact RingHom.congr_fun hhom P
  rw [← hevQ_PRz]
  simpa [evQ, Polynomial.map_pow, htRz_spec] using map_dvd evQ hdvd_Rz

/-- Ordinary-node evaluation divisibility: if `(X - α)^N ∣ forward2Gen (X - α) (C w) P`
and `(liftPoly S).eval α = w`, then `(X - α)^N ∣ evalAt2 P z S`. -/
theorem evalAt2_div_of_local_ord {N : ℕ} (α w : L) {P : Source2}
    (hP : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ N) : RawSource2) ∣
      forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) P)
    {z : K} {S : Polynomial K} (hhit : (liftPoly S).eval α = w) :
    (Polynomial.X - Polynomial.C α) ^ N ∣ evalAt2 P z S := by
  have hdvd1 : (Polynomial.X - Polynomial.C α) ∣ liftPoly S - Polynomial.C w := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hhit, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd1
  have hsL : liftPoly S = (Polynomial.X - Polynomial.C α) * Q + Polynomial.C w := by rw [← hQ, sub_add_cancel]
  let P_L : MvPolynomial (Fin 3) (Polynomial L) :=
    forward2Raw (Polynomial.X - Polynomial.C α) (Polynomial.C w)
      (MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)) P)
  have hP_ev : MvPolynomial.eval₂Hom (RingHom.id (Polynomial L)) ![Q, Q.derivative, hasse2 Q] P_L =
      evalAt2 P z S := by
    have hhom : (MvPolynomial.eval₂Hom (RingHom.id (Polynomial L)) ![Q, Q.derivative, hasse2 Q]).comp
          ((forward2Raw (Polynomial.X - Polynomial.C α) (Polynomial.C w)).toRingHom.comp
            (MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)))) =
        MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)] := by
      apply MvPolynomial.ringHom_ext
      · intro f
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        have h1 : forward2Raw (Polynomial.X - Polynomial.C α) (Polynomial.C w)
            (MvPolynomial.C ((Polynomial.mapRingHom (evalSeedAt z)) f)) =
            MvPolynomial.C ((Polynomial.mapRingHom (evalSeedAt z)) f) := by
          unfold forward2Raw; rw [MvPolynomial.aeval_C]; rfl
        change MvPolynomial.eval₂Hom _ _ (forward2Raw _ _ _) = _
        rw [h1, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]; rfl
      · intro j; fin_cases j
        · simp [forward2Raw, hsL]
        · simp [forward2Raw, hsL, Polynomial.derivative_add, Polynomial.derivative_mul]; ring
        · simp [forward2Raw, hsL, hasse2_add, hasse2_mul, hasse2_C, hasse2_X,
            show hasse2 (Polynomial.X - Polynomial.C α) = 0 from by
              rw [sub_eq_add_neg, hasse2_add, hasse2_X, ← map_neg, hasse2_C, add_zero]]
    exact RingHom.congr_fun hhom P
  -- Directly specialize `P` from `SeedPoly` to `L` via `evalSeedAt z`!
  let P_seed : MvPolynomial (Fin 3) (Polynomial SeedPoly) :=
    forward2Raw (Polynomial.X - Polynomial.C (MvPolynomial.C α)) (Polynomial.C (MvPolynomial.C w)) P
  have hPseed_map : MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField)) P_seed =
      forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) P := by
    have hH_eq : ((Polynomial.X - Polynomial.C α) ^ 1).map (algebraMap L SeedField) =
        (Polynomial.X - Polynomial.C (MvPolynomial.C α)).map (algebraMap SeedPoly SeedField) := by
      simp [IsScalarTower.algebraMap_apply L SeedPoly SeedField]
    have hW_eq : (Polynomial.C (MvPolynomial.C w) : Polynomial SeedPoly).map (algebraMap SeedPoly SeedField) =
        Polynomial.C (algebraMap L SeedField w) := by
      simp [IsScalarTower.algebraMap_apply L SeedPoly SeedField]
    have hhom : (MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField))).comp
          (forward2Raw (Polynomial.X - Polynomial.C (MvPolynomial.C α)) (Polynomial.C (MvPolynomial.C w))).toRingHom =
        (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro f
        change MvPolynomial.map _ (forward2Raw _ _ (MvPolynomial.C f)) = forward2Gen _ _ (MvPolynomial.C f)
        have h1 : forward2Raw (Polynomial.X - Polynomial.C (MvPolynomial.C α)) (Polynomial.C (MvPolynomial.C w)) (MvPolynomial.C f) = MvPolynomial.C f := by
          unfold forward2Raw; rw [MvPolynomial.aeval_C]; rfl
        have h2 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) (MvPolynomial.C f) =
            MvPolynomial.C (f.map (algebraMap SeedPoly SeedField)) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C f) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
        rw [h1, h2, MvPolynomial.map_C]; rfl
      · intro j
        change MvPolynomial.map _ (forward2Raw (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly)
          (Polynomial.C (MvPolynomial.C w) : Polynomial SeedPoly) (MvPolynomial.X j)) =
          forward2Gen _ _ (MvPolynomial.X j)
        fin_cases j
        · change MvPolynomial.map _ (forward2Raw (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly)
            (Polynomial.C (MvPolynomial.C w) : Polynomial SeedPoly) (MvPolynomial.X 0)) =
            forward2Gen _ _ (MvPolynomial.X 0)
          have h1 : forward2Raw (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly)
              (Polynomial.C (MvPolynomial.C w) : Polynomial SeedPoly) (MvPolynomial.X 0) =
              MvPolynomial.C (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly) * MvPolynomial.X 0 +
              MvPolynomial.C (Polynomial.C (MvPolynomial.C w) : Polynomial SeedPoly) := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) (MvPolynomial.X 0) =
              MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ 1).map (algebraMap L SeedField)) * MvPolynomial.X 0 +
                MvPolynomial.C (Polynomial.C (algebraMap L SeedField w)) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
            Polynomial.coe_mapRingHom, hH_eq, hW_eq]
        · change MvPolynomial.map _ (forward2Raw (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly)
            (Polynomial.C (MvPolynomial.C w) : Polynomial SeedPoly) (MvPolynomial.X 1)) =
            forward2Gen _ _ (MvPolynomial.X 1)
          have h1 : forward2Raw (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly)
              (Polynomial.C (MvPolynomial.C w) : Polynomial SeedPoly) (MvPolynomial.X 1) =
              MvPolynomial.C (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly) * MvPolynomial.X 1 +
              MvPolynomial.C (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly).derivative * MvPolynomial.X 0 +
              MvPolynomial.C (Polynomial.C (MvPolynomial.C w) : Polynomial SeedPoly).derivative := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) (MvPolynomial.X 1) =
              MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ 1).map (algebraMap L SeedField)) * MvPolynomial.X 1 +
              MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ 1).map (algebraMap L SeedField)).derivative * MvPolynomial.X 0 +
              MvPolynomial.C (Polynomial.C (algebraMap L SeedField w)).derivative := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
            MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
            ← Polynomial.derivative_map, ← Polynomial.derivative_map, hH_eq, hW_eq]
        · change MvPolynomial.map _ (forward2Raw (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly)
            (Polynomial.C (MvPolynomial.C w) : Polynomial SeedPoly) (MvPolynomial.X 2)) =
            forward2Gen _ _ (MvPolynomial.X 2)
          have h1 : forward2Raw (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly)
              (Polynomial.C (MvPolynomial.C w) : Polynomial SeedPoly) (MvPolynomial.X 2) =
              MvPolynomial.C (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly) * MvPolynomial.X 2 +
              MvPolynomial.C (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly).derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 (Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly)) * MvPolynomial.X 0 +
              MvPolynomial.C (hasse2 (Polynomial.C (MvPolynomial.C w) : Polynomial SeedPoly)) := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) (MvPolynomial.X 2) =
              MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ 1).map (algebraMap L SeedField)) * MvPolynomial.X 2 +
              MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ 1).map (algebraMap L SeedField)).derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 (((Polynomial.X - Polynomial.C α) ^ 1).map (algebraMap L SeedField))) * MvPolynomial.X 0 +
              MvPolynomial.C (hasse2 (Polynomial.C (algebraMap L SeedField w))) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_add, map_add, map_mul, map_mul, map_mul, MvPolynomial.map_C,
            MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
            MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
            ← Polynomial.derivative_map, ← hasse2_map, ← hasse2_map, hH_eq, hW_eq]
    exact RingHom.congr_fun hhom P
  have hPseed_eval : MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)) P_seed = P_L := by
    have hhom : (MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z))).comp
          (forward2Raw (Polynomial.X - Polynomial.C (MvPolynomial.C α)) (Polynomial.C (MvPolynomial.C w))).toRingHom =
        (forward2Raw (Polynomial.X - Polynomial.C α) (Polynomial.C w)).toRingHom.comp
          (MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z))) := by
      apply MvPolynomial.ringHom_ext
      · intro f; simp [forward2Raw]
      · intro j; fin_cases j
        · simp [forward2Raw, evalSeedAt]
        · simp [forward2Raw, evalSeedAt, ← Polynomial.derivative_map]
        · simp [forward2Raw, evalSeedAt, ← Polynomial.derivative_map, ← hasse2_map]
    exact RingHom.congr_fun hhom P
  have hmonic : ((Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly) ^ N).Monic :=
    (Polynomial.monic_X_sub_C _).pow N
  have hdvd_seed : MvPolynomial.C ((Polynomial.X - Polynomial.C (MvPolynomial.C α) : Polynomial SeedPoly) ^ N) ∣ P_seed := by
    have hcoeff : ∀ m, (Polynomial.X - Polynomial.C (MvPolynomial.C α)) ^ N ∣ P_seed.coeff m := by
      intro m
      obtain ⟨W0, hW0⟩ := hP
      have hsf : (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ N ∣ (P_seed.coeff m).map (algebraMap SeedPoly SeedField) := by
        rw [← hPseed_map] at hW0
        have := congrArg (fun p : RawSource2 => p.coeff m) hW0
        rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, MvPolynomial.coeff_C_mul] at this
        exact ⟨W0.coeff m, this⟩
      have hrem : (P_seed.coeff m) %ₘ ((Polynomial.X - Polynomial.C (MvPolynomial.C α)) ^ N) = 0 := by
        apply Polynomial.map_injective (algebraMap SeedPoly SeedField) (IsFractionRing.injective SeedPoly SeedField)
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hmonic, Polynomial.map_pow,
          Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        have hcomp : algebraMap SeedPoly SeedField (MvPolynomial.C α) = algebraMap L SeedField α :=
          (IsScalarTower.algebraMap_apply L SeedPoly SeedField α).symm
        rw [hcomp]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd ((Polynomial.monic_X_sub_C _).pow N)).mpr hsf
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).mp hrem
    refine ⟨∑ m ∈ P_seed.support, MvPolynomial.monomial m (P_seed.coeff m /ₘ ((Polynomial.X - Polynomial.C (MvPolynomial.C α)) ^ N)), ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with hm
    · have hd := (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).mpr (hcoeff m)
      have hdiv := Polynomial.modByMonic_add_div (P_seed.coeff m) ((Polynomial.X - Polynomial.C (MvPolynomial.C α)) ^ N)
      rw [hd, zero_add] at hdiv; exact hdiv.symm
    · simp [show P_seed.coeff m = 0 by simpa using hm]
  have hdvd_L : MvPolynomial.C ((Polynomial.X - Polynomial.C α) ^ N) ∣ P_L := by
    rw [← hPseed_eval]
    simpa [evalSeedAt, Polynomial.map_pow] using map_dvd (MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z))) hdvd_seed
  rw [← hP_ev]
  simpa using map_dvd (MvPolynomial.eval₂Hom (RingHom.id (Polynomial L)) ![Q, Q.derivative, hasse2 Q]) hdvd_L

/-! ### 3. Triangular Forward Determinant Theorem (No Smith Normal Form!) and `g = 0` Kernel Bound -/

section TriangularDet

variable (F : Type) [Field F]

/-- Uncentered forward substitution on `LocalJet F = MvPolynomial (Fin 3) (Polynomial F)`
for modulus `X^e` and polynomial lift `c : Polynomial F`. -/
def fwdLocal (e : ℕ) (c : Polynomial F) : LocalJet F →ₐ[Polynomial F] LocalJet F :=
  MvPolynomial.aeval
    ![MvPolynomial.C (Polynomial.X ^ e) * MvPolynomial.X 0 + MvPolynomial.C c,
      MvPolynomial.C (Polynomial.X ^ e) * MvPolynomial.X 1 +
        MvPolynomial.C ((Polynomial.X ^ e : Polynomial F).derivative) * MvPolynomial.X 0 +
        MvPolynomial.C c.derivative,
      MvPolynomial.C (Polynomial.X ^ e) * MvPolynomial.X 2 +
        MvPolynomial.C ((Polynomial.X ^ e : Polynomial F).derivative) * MvPolynomial.X 1 +
        MvPolynomial.C (hasse2 (Polynomial.X ^ e : Polynomial F)) * MvPolynomial.X 0 +
        MvPolynomial.C (hasse2 c)]

lemma fwdLocal_eq_comp_shift (e : ℕ) (c : Polynomial F) (P : LocalJet F) :
    fwdLocal F e c P = fwdLocal F e 0 (shiftJetAut c P) := by
  have hhom : fwdLocal F e c = (fwdLocal F e 0).comp (shiftJetAut c) := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j <;> simp [fwdLocal, shiftJetAut, hasse2]
  exact AlgHom.congr_fun hhom P

/-- Support-preserving property: for `S ⊆ TriSupport D w w u` downward-closed in `jetOrder2` and `e 2`
(in particular `TriSupport D w w u` or its fixed-degree-`q` layer), `fwdLocal F e 0` preserves `S`
and is lower-triangular with respect to `jetOrder2` with diagonal `(X^e)^{grade2 m}`! -/
lemma fwdLocal_zero_monomial_tri (e : ℕ) (m : Fin 3 →₀ ℕ) :
    ∃ R : LocalJet F,
      fwdLocal F e 0 (MvPolynomial.monomial m 1) =
        MvPolynomial.monomial m (Polynomial.X ^ (e * grade2 m)) + R ∧
      ∀ m' ∈ R.support, grade2 m' = grade2 m ∧ jetOrder2 m' < jetOrder2 m ∧ m' 2 ≤ m 2 := by
  classical
  -- Prove by induction on `(m 0, m 1, m 2)` via multiplying the 3 coordinate images!
  have hcoord0 : fwdLocal F e 0 (MvPolynomial.X 0) = MvPolynomial.C (Polynomial.X ^ e) * MvPolynomial.X 0 := by
    simp [fwdLocal]
  have hcoord1 : fwdLocal F e 0 (MvPolynomial.X 1) =
      MvPolynomial.C (Polynomial.X ^ e) * MvPolynomial.X 1 +
      MvPolynomial.C ((Polynomial.X ^ e : Polynomial F).derivative) * MvPolynomial.X 0 := by
    simp [fwdLocal]
  have hcoord2 : fwdLocal F e 0 (MvPolynomial.X 2) =
      MvPolynomial.C (Polynomial.X ^ e) * MvPolynomial.X 2 +
      MvPolynomial.C ((Polynomial.X ^ e : Polynomial F).derivative) * MvPolynomial.X 1 +
      MvPolynomial.C (hasse2 (Polynomial.X ^ e : Polynomial F)) * MvPolynomial.X 0 := by
    simp [fwdLocal, hasse2]
  have hstep (A B : LocalJet F) (mA mB : Fin 3 →₀ ℕ) (pA pB : Polynomial F)
      (hA : ∀ d ∈ A.support, grade2 d = grade2 mA ∧ jetOrder2 d < jetOrder2 mA ∧ d 2 ≤ mA 2)
      (hB : ∀ d ∈ B.support, grade2 d = grade2 mB ∧ jetOrder2 d < jetOrder2 mB ∧ d 2 ≤ mB 2) :
      ∃ R : LocalJet F,
        (MvPolynomial.monomial mA pA + A) * (MvPolynomial.monomial mB pB + B) =
          MvPolynomial.monomial (mA + mB) (pA * pB) + R ∧
        ∀ d ∈ R.support, grade2 d = grade2 (mA + mB) ∧ jetOrder2 d < jetOrder2 (mA + mB) ∧ d 2 ≤ (mA + mB) 2 := by
    refine ⟨MvPolynomial.monomial mA pA * B + A * MvPolynomial.monomial mB pB + A * B, ?_, ?_⟩
    · rw [← MvPolynomial.monomial_mul_monomial]; ring
    · intro d hd
      have hg_add (u v : Fin 3 →₀ ℕ) : grade2 (u + v) = grade2 u + grade2 v := by unfold grade2; simp; ring
      have hj_add (u v : Fin 3 →₀ ℕ) : jetOrder2 (u + v) = jetOrder2 u + jetOrder2 v := by unfold jetOrder2; simp; ring
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h12 | h3
      · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
          have hu' : u = mA := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
          subst hu'; have := hB v hv; rw [hg_add, hj_add, hg_add, hj_add]; simp; omega
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
          have hv' : v = mB := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hv (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
          subst hv'; have := hA u hu; rw [hg_add, hj_add, hg_add, hj_add]; simp; omega
      · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h3)
        have h1 := hA u hu; have h2 := hB v hv
        rw [hg_add, hj_add, hg_add, hj_add]; simp; omega
  have hpow (k : ℕ) (m0 : Fin 3 →₀ ℕ) (p0 : Polynomial F) (R0 : LocalJet F)
      (hR0 : ∀ d ∈ R0.support, grade2 d = grade2 m0 ∧ jetOrder2 d < jetOrder2 m0 ∧ d 2 ≤ m0 2) :
      ∃ R : LocalJet F,
        (MvPolynomial.monomial m0 p0 + R0) ^ k = MvPolynomial.monomial (k • m0) (p0 ^ k) + R ∧
        ∀ d ∈ R.support, grade2 d = grade2 (k • m0) ∧ jetOrder2 d < jetOrder2 (k • m0) ∧ d 2 ≤ (k • m0) 2 := by
    induction k with
    | zero => exact ⟨0, by simp, fun _ h => by simp at h⟩
    | succ k ih =>
      obtain ⟨Rk, hRk_eq, hRk⟩ := ih
      rw [pow_succ, hRk_eq]
      obtain ⟨R', hR'_eq, hR'⟩ := hstep Rk R0 (k • m0) m0 (p0 ^ k) p0 hRk hR0
      exact ⟨R', by rw [hR'_eq, succ_nsmul, pow_succ], by simpa [succ_nsmul] using hR'⟩
  have hm0 : ∃ R, (fwdLocal F e 0 (MvPolynomial.X 0)) ^ m 0 =
      MvPolynomial.monomial (m 0 • Finsupp.single (0 : Fin 3) 1) ((Polynomial.X ^ e) ^ m 0) + R ∧
      ∀ d ∈ R.support, grade2 d = grade2 (m 0 • Finsupp.single (0 : Fin 3) 1) ∧
        jetOrder2 d < jetOrder2 (m 0 • Finsupp.single (0 : Fin 3) 1) ∧ d 2 ≤ (m 0 • Finsupp.single (0 : Fin 3) 1) 2 := by
    have hx : fwdLocal F e 0 (MvPolynomial.X 0) = MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1) (Polynomial.X ^ e) + 0 := by
      rw [hcoord0, add_zero, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    rw [hx]; exact hpow (m 0) (Finsupp.single (0 : Fin 3) 1) (Polynomial.X ^ e) 0 (fun _ h => by simp at h)
  have hm1 : ∃ R, (fwdLocal F e 0 (MvPolynomial.X 1)) ^ m 1 =
      MvPolynomial.monomial (m 1 • Finsupp.single (1 : Fin 3) 1) ((Polynomial.X ^ e) ^ m 1) + R ∧
      ∀ d ∈ R.support, grade2 d = grade2 (m 1 • Finsupp.single (1 : Fin 3) 1) ∧
        jetOrder2 d < jetOrder2 (m 1 • Finsupp.single (1 : Fin 3) 1) ∧ d 2 ≤ (m 1 • Finsupp.single (1 : Fin 3) 1) 2 := by
    have hx : fwdLocal F e 0 (MvPolynomial.X 1) = MvPolynomial.monomial (Finsupp.single (1 : Fin 3) 1) (Polynomial.X ^ e) +
        MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1) ((Polynomial.X ^ e : Polynomial F).derivative) := by
      rw [hcoord1, MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]
    rw [hx]; refine hpow (m 1) (Finsupp.single (1 : Fin 3) 1) (Polynomial.X ^ e) _ fun d hd => ?_
    have hd0 : d = Finsupp.single (0 : Fin 3) 1 := by
      by_contra hne; exact MvPolynomial.mem_support_iff.mp hd (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
    subst hd0; simp [grade2, jetOrder2]
  have hm2 : ∃ R, (fwdLocal F e 0 (MvPolynomial.X 2)) ^ m 2 =
      MvPolynomial.monomial (m 2 • Finsupp.single (2 : Fin 3) 1) ((Polynomial.X ^ e) ^ m 2) + R ∧
      ∀ d ∈ R.support, grade2 d = grade2 (m 2 • Finsupp.single (2 : Fin 3) 1) ∧
        jetOrder2 d < jetOrder2 (m 2 • Finsupp.single (2 : Fin 3) 1) ∧ d 2 ≤ (m 2 • Finsupp.single (2 : Fin 3) 1) 2 := by
    have hx : fwdLocal F e 0 (MvPolynomial.X 2) = MvPolynomial.monomial (Finsupp.single (2 : Fin 3) 1) (Polynomial.X ^ e) +
        (MvPolynomial.monomial (Finsupp.single (1 : Fin 3) 1) ((Polynomial.X ^ e : Polynomial F).derivative) +
         MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1) (hasse2 (Polynomial.X ^ e : Polynomial F))) := by
      rw [hcoord2, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial,
        MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]; ring
    rw [hx]; refine hpow (m 2) (Finsupp.single (2 : Fin 3) 1) (Polynomial.X ^ e) _ fun d hd => ?_
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
    · have hd1 : d = Finsupp.single (1 : Fin 3) 1 := by
        by_contra hne; exact MvPolynomial.mem_support_iff.mp h1 (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
      subst hd1; simp [grade2, jetOrder2]
    · have hd0 : d = Finsupp.single (0 : Fin 3) 1 := by
        by_contra hne; exact MvPolynomial.mem_support_iff.mp h2 (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
      subst hd0; simp [grade2, jetOrder2]
  obtain ⟨R0, hR0_eq, hR0⟩ := hm0
  obtain ⟨R1, hR1_eq, hR1⟩ := hm1
  obtain ⟨R2, hR2_eq, hR2⟩ := hm2
  obtain ⟨R01, hR01_eq, hR01⟩ := hstep R0 R1 _ _ _ _ hR0 hR1
  obtain ⟨R012, hR012_eq, hR012⟩ := hstep R01 R2 _ _ _ _ hR01 hR2
  have hm_sum : m 0 • Finsupp.single (0 : Fin 3) 1 + m 1 • Finsupp.single 1 1 + m 2 • Finsupp.single 2 1 = m := by
    ext j; fin_cases j <;> simp
  have hpow_sum : (Polynomial.X ^ e : Polynomial F) ^ m 0 * (Polynomial.X ^ e) ^ m 1 * (Polynomial.X ^ e) ^ m 2 =
      Polynomial.X ^ (e * grade2 m) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; unfold grade2; ring
  have hmon_eq : fwdLocal F e 0 (MvPolynomial.monomial m 1) =
      (fwdLocal F e 0 (MvPolynomial.X 0)) ^ m 0 * (fwdLocal F e 0 (MvPolynomial.X 1)) ^ m 1 *
        (fwdLocal F e 0 (MvPolynomial.X 2)) ^ m 2 := by
    rw [MvPolynomial.monomial_eq, map_mul, map_one, map_one, one_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
  refine ⟨R012, ?_, ?_⟩
  · rw [hmon_eq, hR0_eq, hR1_eq, hR2_eq, hR01_eq, hR012_eq, hm_sum, hpow_sum]
  · rw [hm_sum] at hR012; exact hR012

/-- **No-SNF Triangular Cokernel & Truncated Kernel Theorem:**
Let `ι` be a `Fintype` with strict order weight `key : ι → ℕ` and diagonal exponents `deg : ι → ℕ`.
If `T : (ι → Polynomial F) →ₗ[Polynomial F] (ι → Polynomial F)` satisfies
`(T (Pi.single i 1)) i = X ^ (deg i)` and `(T (Pi.single i 1)) j = 0` whenever `key i < key j`
(or `j ≠ i ∧ key i ≤ key j`), then:
1. `T` is injective;
2. `Module.finrank F ((ι → Polynomial F) ⧸ LinearMap.range T) = ∑ i, deg i`;
3. For EVERY `P : ℕ`, the truncated map `T_P` mod `X^P` has `finrank F (ker T_P) ≤ ∑ i, deg i`,
   hence `P * Fintype.card ι - ∑ i, deg i ≤ finrank F (range T_P)`;
4. If moreover `∀ v, (fun i => X^P * v i) ∈ LinearMap.range T`, then `finrank F (ker T_P) = ∑ i, deg i`. -/
theorem triangular_poly_map_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (key deg : ι → ℕ)
    (T : (ι → Polynomial F) →ₗ[Polynomial F] (ι → Polynomial F))
    (hdiag : ∀ i, T (Pi.single i 1) i = Polynomial.X ^ deg i)
    (hlower : ∀ i j, j ≠ i → key i ≤ key j → T (Pi.single i 1) j = 0) :
    Function.Injective T ∧
    (∀ P : ℕ,
      let modP (v : ι → Polynomial F) : ι → Fin P → F := fun i a => (v i).coeff a.1
      let TP : (ι → Fin P → F) →ₗ[F] (ι → Fin P → F) :=
        { toFun := fun v => modP (T (fun i => ∑ a : Fin P, Polynomial.monomial a.1 (v i a)))
          map_add' := fun u v => by
            ext i a
            have hfun : (fun i => ∑ a : Fin P, Polynomial.monomial a.1 ((u + v) i a)) =
                (fun i => ∑ a : Fin P, Polynomial.monomial a.1 (u i a)) + (fun i => ∑ a : Fin P, Polynomial.monomial a.1 (v i a)) := by
              funext j; simp only [Pi.add_apply, map_add (Polynomial.monomial _), Finset.sum_add_distrib]
            dsimp only [modP]; rw [hfun, map_add, Pi.add_apply, Polynomial.coeff_add]; rfl
          map_smul' := fun c v => by
            ext i a
            have hfun : (fun i => ∑ a : Fin P, Polynomial.monomial a.1 ((c • v) i a)) =
                Polynomial.C c • (fun i => ∑ a : Fin P, Polynomial.monomial a.1 (v i a)) := by
              funext j; simp only [Pi.smul_apply, Finset.mul_sum, Polynomial.C_mul_monomial, smul_eq_mul]
            dsimp only [modP]; rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]; rfl }
      Module.finrank F (LinearMap.ker TP) ≤ ∑ i : ι, deg i ∧
      ((∀ w : ι → Polynomial F, (fun i => Polynomial.X ^ P * w i) ∈ LinearMap.range T) →
        Module.finrank F (LinearMap.ker TP) = ∑ i : ι, deg i)) := by
  classical
  -- Step 0: Component formula `(T v) j = X^(deg j) * v j + ∑_{key i > key j} v i * (T (single i 1) j)`!
  have hT_expand (v : ι → Polynomial F) (j : ι) :
      T v j = Polynomial.X ^ deg j * v j +
        ∑ i ∈ Finset.univ.filter (fun i => key j < key i), v i * T (Pi.single i 1) j := by
    have hv : v = ∑ i : ι, v i • Pi.single i (1 : Polynomial F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp_rw [map_smul]
    rw [Finset.sum_apply]
    have hsplit : ∑ i : ι, (v i • T (Pi.single i 1)) j =
        (v j • T (Pi.single j 1)) j + ∑ i ∈ Finset.univ.erase j, (v i • T (Pi.single i 1)) j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [hsplit]
    congr 1
    · simp [hdiag j, mul_comm]
    · symm
      refine Finset.sum_subset (fun i hi => by
        rw [Finset.mem_filter] at hi; rw [Finset.mem_erase]; exact ⟨by intro heq; subst heq; omega, Finset.mem_univ i⟩)
        (fun i hi hnot => ?_)
      rw [Finset.mem_erase] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      simp [hlower i j hi.1.symm hnot]
  -- Step 1: Injectivity of `T` by strong downward induction on `key i`!
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let Kmax := Finset.univ.sup key
    suffices ∀ m : ℕ, ∀ i : ι, Kmax - key i ≤ m → v i = 0 by
      funext i; exact this (Kmax - key i) i le_rfl
    intro m
    induction m with
    | zero =>
      intro i hi
      have hmax : ∀ k : ι, ¬ (key i < key k) := fun k hk => by
        have hk_le : key k ≤ Kmax := Finset.le_sup (f := key) (Finset.mem_univ k)
        omega
      have hj := congrFun hv i
      rw [hT_expand v i, Pi.zero_apply] at hj
      have hfilt : Finset.univ.filter (fun k => key i < key k) = ∅ := by
        ext k; simp [hmax k]
      rw [hfilt, Finset.sum_empty, add_zero] at hj
      exact (mul_eq_zero.mp hj).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
    | succ m ih =>
      intro i hi
      have hj := congrFun hv i
      rw [hT_expand v i, Pi.zero_apply] at hj
      have hsum0 : ∑ k ∈ Finset.univ.filter (fun k => key i < key k), v k * T (Pi.single k 1) i = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_filter] at hk
        have hk_le : key k ≤ Kmax := Finset.le_sup (f := key) (Finset.mem_univ k)
        rw [ih k (by omega), zero_mul]
      rw [hsum0, add_zero] at hj
      exact (mul_eq_zero.mp hj).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  -- Step 2: Explicit basis `{(i, a) : a < deg i}` of `Coker := (ι → Polynomial F) ⧸ (range T).restrictScalars F`!
  let RngF : Submodule F (ι → Polynomial F) := (LinearMap.range T).restrictScalars F
  let Coker := (ι → Polynomial F) ⧸ RngF
  let CIdx := Σ i : ι, Fin (deg i)
  let cVec (p : CIdx) : Coker :=
    Submodule.Quotient.mk (Pi.single p.1 (Polynomial.monomial p.2.1 (1 : F)))
  have hcVec_li : LinearIndependent F cVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : (∑ p : CIdx, c p • (Pi.single p.1 (Polynomial.monomial p.2.1 (1 : F)) : ι → Polynomial F)) ∈ LinearMap.range T := by
      have hq : Submodule.Quotient.mk (p := RngF) (∑ p : CIdx, c p • (Pi.single p.1 (Polynomial.monomial p.2.1 (1 : F)) : ι → Polynomial F)) = 0 := by
        rw [← Submodule.mkQ_apply RngF, map_sum]
        simp_rw [map_smul, Submodule.mkQ_apply]
        exact hc
      exact (Submodule.Quotient.mk_eq_zero RngF).mp hq
    obtain ⟨v, hv⟩ := hmem
    -- Show `v = 0` AND `c = 0` simultaneously by downward induction on `key i`!
    let Kmax := Finset.univ.sup key
    have hdown : ∀ m : ℕ, ∀ i : ι, Kmax - key i ≤ m →
        v i = 0 ∧ ∀ a : Fin (deg i), c ⟨i, a⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro i hi
        have hfilt : Finset.univ.filter (fun k => key i < key k) = ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have : key k ≤ Kmax := Finset.le_sup (f := key) (Finset.mem_univ k)
          omega
        have hcomp := congrFun hv i
        rw [hT_expand v i, hfilt, Finset.sum_empty, add_zero] at hcomp
        have hrhs : (∑ p : CIdx, c p • (Pi.single p.1 (Polynomial.monomial p.2.1 (1 : F)) : ι → Polynomial F)) i =
            ∑ a : Fin (deg i), Polynomial.monomial a.1 (c ⟨i, a⟩) := by
          rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
          · apply Finset.sum_congr rfl; intro a _
            simp [Pi.single_apply, Polynomial.smul_monomial]
          · intro j _ hji
            apply Finset.sum_eq_zero; intro a _; simp [Pi.single_apply, hji]
          · intro h'; exact (h' (Finset.mem_univ i)).elim
        rw [hrhs] at hcomp
        have hvi0 : v i = 0 := by
          by_contra hne
          have hdeg_lhs : deg i ≤ (Polynomial.X ^ deg i * v i).natDegree := by
            rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hne, Polynomial.natDegree_X_pow]
            omega
          have hdeg_rhs : (∑ a : Fin (deg i), Polynomial.monomial a.1 (c ⟨i, a⟩)).natDegree < deg i := by
            have hne_rhs : (∑ a : Fin (deg i), Polynomial.monomial a.1 (c ⟨i, a⟩)) ≠ 0 := by
              rw [← hcomp]; exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hne
            have hpos : 0 < deg i := by
              by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
              apply hne_rhs; apply Finset.sum_eq_zero; intro a _; exact (Nat.not_lt_zero a.1 (h0 ▸ a.2)).elim
            refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
            rw [Finset.fold_max_lt]
            exact ⟨hpos, fun a _ => lt_of_le_of_lt (Polynomial.natDegree_monomial_le (c ⟨i, a⟩)) a.2⟩
          rw [hcomp] at hdeg_lhs; omega
        refine ⟨hvi0, fun a => ?_⟩
        rw [hvi0, mul_zero] at hcomp
        have hca := congrArg (fun f : Polynomial F => f.coeff a.1) hcomp.symm
        rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hca
        rw [Finset.sum_eq_single a] at hca
        · simpa using hca
        · intro b _ hba; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hba]
        · intro h'; exact (h' (Finset.mem_univ a)).elim
      | succ m ih =>
        intro i hi
        have hcomp := congrFun hv i
        rw [hT_expand v i] at hcomp
        have hsum0 : ∑ k ∈ Finset.univ.filter (fun k => key i < key k), v k * T (Pi.single k 1) i = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          rw [Finset.mem_filter] at hk
          have hk_le : key k ≤ Kmax := Finset.le_sup (f := key) (Finset.mem_univ k)
          rw [(ih k (by omega)).1, zero_mul]
        rw [hsum0, add_zero] at hcomp
        have hrhs : (∑ p : CIdx, c p • (Pi.single p.1 (Polynomial.monomial p.2.1 (1 : F)) : ι → Polynomial F)) i =
            ∑ a : Fin (deg i), Polynomial.monomial a.1 (c ⟨i, a⟩) := by
          rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
          · apply Finset.sum_congr rfl; intro a _
            simp [Pi.single_apply, Polynomial.smul_monomial]
          · intro j _ hji
            apply Finset.sum_eq_zero; intro a _; simp [Pi.single_apply, hji]
          · intro h'; exact (h' (Finset.mem_univ i)).elim
        rw [hrhs] at hcomp
        have hvi0 : v i = 0 := by
          by_contra hne
          have hdeg_lhs : deg i ≤ (Polynomial.X ^ deg i * v i).natDegree := by
            rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hne, Polynomial.natDegree_X_pow]
            omega
          have hdeg_rhs : (∑ a : Fin (deg i), Polynomial.monomial a.1 (c ⟨i, a⟩)).natDegree < deg i := by
            have hne_rhs : (∑ a : Fin (deg i), Polynomial.monomial a.1 (c ⟨i, a⟩)) ≠ 0 := by
              rw [← hcomp]; exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hne
            have hpos : 0 < deg i := by
              by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
              apply hne_rhs; apply Finset.sum_eq_zero; intro a _; exact (Nat.not_lt_zero a.1 (h0 ▸ a.2)).elim
            refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
            rw [Finset.fold_max_lt]
            exact ⟨hpos, fun a _ => lt_of_le_of_lt (Polynomial.natDegree_monomial_le (c ⟨i, a⟩)) a.2⟩
          rw [hcomp] at hdeg_lhs; omega
        refine ⟨hvi0, fun a => ?_⟩
        rw [hvi0, mul_zero] at hcomp
        have hca := congrArg (fun f : Polynomial F => f.coeff a.1) hcomp.symm
        rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hca
        rw [Finset.sum_eq_single a] at hca
        · simpa using hca
        · intro b _ hba; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hba]
        · intro h'; exact (h' (Finset.mem_univ a)).elim
    intro p; exact (hdown (Kmax - key p.1) p.1 le_rfl).2 p.2
  have hcVec_span : ⊤ ≤ Submodule.span F (Set.range cVec) := by
    intro q _
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective RngF q
    -- Reduce `w` modulo `range T` by downward induction on `key i`!
    let Kmax := Finset.univ.sup key
    suffices ∀ m : ℕ, ∀ w0 : ι → Polynomial F,
        (∀ i : ι, Kmax - key i < m → (w0 i).natDegree < deg i ∨ w0 i = 0) →
        Submodule.Quotient.mk (p := RngF) w0 ∈ Submodule.span F (Set.range cVec) by
      exact this 0 w (fun _ h => by omega)
    intro m
    -- Induction on `Kmax + 1 - m`:
    suffices ∀ rem : ℕ, ∀ w0 : ι → Polynomial F,
        (∀ i : ι, rem ≤ key i → ∀ a, deg i ≤ a → (w0 i).coeff a = 0) →
        Submodule.Quotient.mk (p := RngF) w0 ∈ Submodule.span F (Set.range cVec) by
      intro w0 _
      exact this (Kmax + 1) w0 (fun i hi => by
        have : key i ≤ Kmax := Finset.le_sup (f := key) (Finset.mem_univ i)
        omega)
    intro rem
    induction rem with
    | zero =>
      intro w0 hw0
      have hw_eq : w0 = ∑ p : CIdx, ((w0 p.1).coeff p.2.1) • (Pi.single p.1 (Polynomial.monomial p.2.1 (1 : F)) : ι → Polynomial F) := by
        funext i; apply Polynomial.ext; intro a
        rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
        · rw [Polynomial.finsetSum_coeff]
          by_cases ha : a < deg i
          · rw [Finset.sum_eq_single ⟨a, ha⟩]
            · simp [Pi.single_apply, Polynomial.coeff_smul]
            · intro b _ hba; simp [Pi.single_apply, Polynomial.coeff_smul, Polynomial.coeff_monomial,
                show b.1 ≠ a from fun h => hba (Fin.ext h)]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · rw [hw0 i (Nat.zero_le _) a (by omega)]
            symm; apply Finset.sum_eq_zero; intro b _
            simp [Pi.single_apply, Polynomial.coeff_smul, Polynomial.coeff_monomial, show b.1 ≠ a by omega]
        · intro j _ hji
          apply Finset.sum_eq_zero; intro b _; simp [Pi.single_apply, hji]
        · intro h'; exact (h' (Finset.mem_univ i)).elim
      rw [hw_eq, ← Submodule.mkQ_apply RngF, map_sum]
      refine Submodule.sum_mem _ fun p _ => ?_
      rw [map_smul, Submodule.mkQ_apply]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    | succ rem ih =>
      intro w0 hw0
      -- Subtract `T (∑_{key i = rem} (w0 i /ₘ X^(deg i)) • single i 1)` from `w0`!
      let qvec : ι → Polynomial F := fun i =>
        if key i = rem then w0 i /ₘ (Polynomial.X ^ deg i) else 0
      let w1 : ι → Polynomial F := w0 - T qvec
      have hmk : Submodule.Quotient.mk (p := RngF) w0 = Submodule.Quotient.mk (p := RngF) w1 := by
        rw [Submodule.Quotient.eq]; show w0 - w1 ∈ LinearMap.range T
        exact ⟨qvec, by dsimp only [w1]; abel⟩
      rw [hmk]
      apply ih w1
      intro i hi a ha
      have hT_i := hT_expand qvec i
      have hsum0 : ∑ k ∈ Finset.univ.filter (fun k => key i < key k), qvec k * T (Pi.single k 1) i = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_filter] at hk
        have hkne : key k ≠ rem := by omega
        simp [qvec, hkne]
      rw [hsum0, add_zero] at hT_i
      dsimp only [w1]
      rw [Pi.sub_apply, hT_i]
      by_cases hkeq : key i = rem
      · simp only [qvec, hkeq, ↓reduceIte]
        have hdiv := Polynomial.modByMonic_add_div (w0 i) (Polynomial.X ^ deg i)
        have hsub : w0 i - Polynomial.X ^ deg i * (w0 i /ₘ Polynomial.X ^ deg i) =
            w0 i %ₘ Polynomial.X ^ deg i := (eq_sub_of_add_eq hdiv).symm
        rw [hsub]
        by_cases hdi : deg i = 0
        · rw [hdi, pow_zero, Polynomial.modByMonic_one, Polynomial.coeff_zero]
        · exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
            (Polynomial.degree_modByMonic_lt (w0 i) (Polynomial.monic_X_pow (deg i)))
            (by rw [Polynomial.degree_X_pow]; exact_mod_cast ha))
      · simp only [qvec, hkeq, ↓reduceIte, mul_zero, sub_zero]
        exact hw0 i (by omega) a ha
  let bCoker : Module.Basis CIdx F Coker := Module.Basis.mk hcVec_li hcVec_span
  have hCoker_fin : Module.Finite F Coker := Module.Finite.of_basis bCoker
  have hCoker_dim : Module.finrank F Coker = ∑ i : ι, deg i := by
    rw [Module.finrank_eq_card_basis bCoker, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  -- Step 3: For any `P`, embed `ker TP` injectively into `Coker` via `v ↦ [T(ṽ) / X^P]`!
  refine ⟨hT_inj, fun P => ?_⟩
  dsimp only
  let liftP (v : ι → Fin P → F) : ι → Polynomial F :=
    fun i => ∑ a : Fin P, Polynomial.monomial a.1 (v i a)
  let modP (v : ι → Polynomial F) : ι → Fin P → F := fun i a => (v i).coeff a.1
  let TP : (ι → Fin P → F) →ₗ[F] (ι → Fin P → F) :=
    { toFun := fun v => modP (T (liftP v))
      map_add' := fun u v => by
        ext i a
        have hfun : (fun i => ∑ a : Fin P, Polynomial.monomial a.1 ((u + v) i a)) =
            (fun i => ∑ a : Fin P, Polynomial.monomial a.1 (u i a)) + (fun i => ∑ a : Fin P, Polynomial.monomial a.1 (v i a)) := by
          funext j; simp only [Pi.add_apply, map_add (Polynomial.monomial _), Finset.sum_add_distrib]
        simp only [modP, liftP, hfun, map_add, Pi.add_apply, Polynomial.coeff_add]
      map_smul' := fun c v => by
        ext i a
        have hfun : (fun i => ∑ a : Fin P, Polynomial.monomial a.1 ((c • v) i a)) =
            Polynomial.C c • (fun i => ∑ a : Fin P, Polynomial.monomial a.1 (v i a)) := by
          ext j; simp only [Pi.smul_apply, Polynomial.smul_eq_C_mul, Finset.mul_sum,
            Polynomial.C_mul_monomial, smul_eq_mul]
        simp only [modP, liftP, hfun, map_smul, Pi.smul_apply, Polynomial.smul_eq_C_mul,
          Polynomial.coeff_C_mul, RingHom.id_apply, smul_eq_mul] }
  let divXP (f : Polynomial F) : Polynomial F := f /ₘ (Polynomial.X ^ P)
  have hdivXP_mul (f : Polynomial F) (h0 : ∀ a < P, f.coeff a = 0) :
      Polynomial.X ^ P * divXP f = f := by
    have hdvd : Polynomial.X ^ P ∣ f := by
      rw [Polynomial.X_pow_dvd_iff]; exact h0
    have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow P)).mpr hdvd
    have hdiv := Polynomial.modByMonic_add_div f (Polynomial.X ^ P)
    rw [hmod, zero_add] at hdiv; exact hdiv
  let emb : LinearMap.ker TP →ₗ[F] Coker :=
    { toFun := fun v => Submodule.Quotient.mk (fun i => divXP (T (liftP v.1) i))
      map_add' := fun u v => by
        rw [← Submodule.mkQ_apply RngF, ← Submodule.mkQ_apply RngF, ← Submodule.mkQ_apply RngF, ← map_add]
        congr 1; funext i
        have hu : ∀ a < P, (T (liftP u.1) i).coeff a = 0 := fun a ha => by
          have := congrFun (congrFun (LinearMap.mem_ker.mp u.2) i) ⟨a, ha⟩; exact this
        have hv : ∀ a < P, (T (liftP v.1) i).coeff a = 0 := fun a ha => by
          have := congrFun (congrFun (LinearMap.mem_ker.mp v.2) i) ⟨a, ha⟩; exact this
        have huv : ∀ a < P, (T (liftP (u.1 + v.1)) i).coeff a = 0 := fun a ha => by
          have := congrFun (congrFun (LinearMap.mem_ker.mp (u + v).2) i) ⟨a, ha⟩; exact this
        have hlift : liftP (u.1 + v.1) = liftP u.1 + liftP v.1 := by
          funext j; simp only [liftP, Pi.add_apply, map_add (Polynomial.monomial _), Finset.sum_add_distrib]
        apply mul_left_cancel₀ (pow_ne_zero P (Polynomial.X_ne_zero (R := F)))
        change Polynomial.X ^ P * divXP (T (liftP (u.1 + v.1)) i) =
          Polynomial.X ^ P * (divXP (T (liftP u.1) i) + divXP (T (liftP v.1) i))
        rw [mul_add, hdivXP_mul _ hu, hdivXP_mul _ hv, hdivXP_mul _ huv, hlift, map_add, Pi.add_apply]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← Submodule.mkQ_apply RngF, ← Submodule.mkQ_apply RngF, ← map_smul]
        congr 1; funext i
        have hv : ∀ a < P, (T (liftP v.1) i).coeff a = 0 := fun a ha => by
          have := congrFun (congrFun (LinearMap.mem_ker.mp v.2) i) ⟨a, ha⟩; exact this
        have hcv : ∀ a < P, (T (liftP (c • v.1)) i).coeff a = 0 := fun a ha => by
          have := congrFun (congrFun (LinearMap.mem_ker.mp (c • v).2) i) ⟨a, ha⟩; exact this
        have hlift : liftP (c • v.1) = Polynomial.C c • liftP v.1 := by
          funext j; simp [liftP, Finset.mul_sum, Polynomial.C_mul_monomial]
        apply mul_left_cancel₀ (pow_ne_zero P (Polynomial.X_ne_zero (R := F)))
        change Polynomial.X ^ P * divXP (T (liftP (c • v.1)) i) =
          Polynomial.X ^ P * (c • divXP (T (liftP v.1) i))
        rw [hdivXP_mul _ hcv, hlift, map_smul, Pi.smul_apply, smul_eq_mul,
          Polynomial.smul_eq_C_mul, ← mul_left_comm, hdivXP_mul _ hv] }
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hmem : (fun i => divXP (T (liftP v.1) i)) ∈ LinearMap.range T :=
      (Submodule.Quotient.mk_eq_zero RngF).mp hv
    obtain ⟨u, hu⟩ := hmem
    have hv_zero : ∀ i, ∀ a < P, (T (liftP v.1) i).coeff a = 0 := fun i a ha => by
      have := congrFun (congrFun (LinearMap.mem_ker.mp v.2) i) ⟨a, ha⟩; exact this
    have hTeq : T (liftP v.1) = T ((Polynomial.X : Polynomial F) ^ P • u) := by
      rw [map_smul]; ext i
      rw [Pi.smul_apply, smul_eq_mul, congrFun hu i, hdivXP_mul _ (hv_zero i)]
    have hle_eq : liftP v.1 = (Polynomial.X : Polynomial F) ^ P • u := hT_inj hTeq
    apply Subtype.ext; ext i a
    have hc := congrArg (fun f : Polynomial F => f.coeff a.1) (congrFun hle_eq i)
    rw [Pi.smul_apply, smul_eq_mul, Polynomial.coeff_X_pow_mul', if_neg (by omega)] at hc
    change v.1 i a = 0
    rw [← hc]
    dsimp only [liftP]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hba]
    · intro h'; exact (h' (Finset.mem_univ a)).elim
  constructor
  · exact (LinearMap.finrank_le_finrank_of_injective hemb_inj).trans_eq hCoker_dim
  · intro hsurj
    have hemb_surj : Function.Surjective emb := by
      intro q
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective RngF q
      obtain ⟨u, hu⟩ := hsurj w
      -- Take `v := modP u`, so `u = liftP v + X^P • u_hi`!
      let v : ι → Fin P → F := modP u
      let u_hi : ι → Polynomial F := fun i => u i /ₘ (Polynomial.X ^ P)
      have hu_split : u = liftP v + (Polynomial.X : Polynomial F) ^ P • u_hi := by
        funext i; apply Polynomial.ext; intro a
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        have hdiv := Polynomial.modByMonic_add_div (u i) (Polynomial.X ^ P)
        have hlift_i : liftP v i = u i %ₘ Polynomial.X ^ P := by
          apply Polynomial.ext; intro b
          dsimp only [liftP, v, modP]; rw [Polynomial.finsetSum_coeff]
          by_cases hb : b < P
          · rw [Finset.sum_eq_single ⟨b, hb⟩]
            · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
              have hc_div := congrArg (fun f : Polynomial F => f.coeff b) hdiv
              rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_neg (by omega), add_zero] at hc_div
              exact hc_div.symm
            · intro b' _ hb'; simp [Polynomial.coeff_monomial, show b'.1 ≠ b from fun h => hb' (Fin.ext h)]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · rw [Finset.sum_eq_zero (fun b' _ => by simp [Polynomial.coeff_monomial, show b'.1 ≠ b by omega])]
            by_cases hP0 : P = 0
            · rw [hP0, pow_zero, Polynomial.modByMonic_one, Polynomial.coeff_zero]
            · symm; exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
                (Polynomial.degree_modByMonic_lt (u i) (Polynomial.monic_X_pow P))
                (by rw [Polynomial.degree_X_pow]; exact_mod_cast (show P ≤ b by omega)))
        rw [hlift_i]
        have := congrArg (fun f : Polynomial F => f.coeff a) hdiv
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at this
        exact this.symm
      have hv_ker : v ∈ LinearMap.ker TP := by
        rw [LinearMap.mem_ker]; ext i a
        have hTsplit : T (liftP v) = (fun j => Polynomial.X ^ P * (w j - T u_hi j)) := by
          have := congrArg T hu_split
          rw [hu, map_add, map_smul] at this
          funext j; have hj := congrFun this j
          rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
          linear_combination -hj
        change (T (liftP v) i).coeff a.1 = 0
        rw [hTsplit, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
      refine ⟨⟨v, hv_ker⟩, ?_⟩
      change Submodule.Quotient.mk (fun i => divXP (T (liftP v) i)) = Submodule.Quotient.mk w
      rw [Submodule.Quotient.eq]; show (fun i => divXP (T (liftP v) i)) - w ∈ LinearMap.range T
      refine ⟨-u_hi, ?_⟩
      rw [map_neg]; funext i
      have hv_zero : ∀ a < P, (T (liftP v) i).coeff a = 0 := fun a ha => by
        have := congrFun (congrFun (LinearMap.mem_ker.mp hv_ker) i) ⟨a, ha⟩; exact this
      apply mul_left_cancel₀ (pow_ne_zero P (Polynomial.X_ne_zero (R := F)))
      rw [Pi.sub_apply, Pi.neg_apply, mul_sub, hdivXP_mul _ hv_zero]
      have hTsplit := congrFun (congrArg T hu_split) i
      rw [hu, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hTsplit
      linear_combination hTsplit
    exact (LinearEquiv.ofBijective emb ⟨hemb_inj, hemb_surj⟩).finrank_eq.trans hCoker_dim

/-- Exact `g = 0` homogeneous layer-`q` kernel dimension:
for `L ≥ e * D + w` and `q ≤ D`, the kernel of `fwdLocal F e 0` mod `X^L` on the fixed-degree-`q`
layer of `TriSupport D w w u` has exact `F`-dimension `e * q * triLayerCount q w w u`! -/
theorem layer_g0_kernel_finrank_eq (e D w u L q : ℕ) (hq : q ≤ D) (hL : e * D + w ≤ L) :
    let LayerQ := (triSupportFinset D w w u).filter (fun m => grade2 m = q)
    let modL (v : LayerQ → Polynomial F) : LayerQ → Fin L → F := fun m a => (v m).coeff a.1
    let fromVec (v : LayerQ → Polynomial F) : LocalJet F :=
      ∑ m : LayerQ, MvPolynomial.monomial m.1 (v m)
    let toVec (P : LocalJet F) : LayerQ → Polynomial F := fun m => P.coeff m.1
    let Tq : (LayerQ → Polynomial F) →ₗ[Polynomial F] (LayerQ → Polynomial F) :=
      { toFun := fun v => toVec (fwdLocal F e 0 (fromVec v))
        map_add' := fun u v => by
          ext m
          have h1 : fromVec (u + v) = fromVec u + fromVec v := by
            simp only [fromVec, Pi.add_apply, map_add, Finset.sum_add_distrib]
          simp [toVec, h1, map_add]
        map_smul' := fun c v => by
          ext m
          have h1 : fromVec (c • v) = MvPolynomial.C c * fromVec v := by
            simp only [fromVec, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul_monomial]
          simp [toVec, h1, map_mul, MvPolynomial.coeff_C_mul] }
    let TqL : (LayerQ → Fin L → F) →ₗ[F] (LayerQ → Fin L → F) :=
      { toFun := fun v => modL (Tq (fun m => ∑ a : Fin L, Polynomial.monomial a.1 (v m a)))
        map_add' := fun u v => by
          ext m a
          have hfun : (fun m => ∑ a : Fin L, Polynomial.monomial a.1 ((u + v) m a)) =
              (fun m => ∑ a : Fin L, Polynomial.monomial a.1 (u m a)) +
              (fun m => ∑ a : Fin L, Polynomial.monomial a.1 (v m a)) := by
            funext k; simp only [Pi.add_apply, map_add (Polynomial.monomial _), Finset.sum_add_distrib]
          dsimp only [modL]; rw [hfun, map_add, Pi.add_apply, Polynomial.coeff_add]; rfl
        map_smul' := fun c v => by
          ext m a
          have hfun : (fun m => ∑ a : Fin L, Polynomial.monomial a.1 ((c • v) m a)) =
              Polynomial.C c • (fun m => ∑ a : Fin L, Polynomial.monomial a.1 (v m a)) := by
            funext k; simp [Finset.mul_sum, Polynomial.C_mul_monomial]
          dsimp only [modL]; rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]; rfl }
    (∀ v : LayerQ → Polynomial F, ∀ m' ∈ (fwdLocal F e 0 (fromVec v)).support, m' ∈ LayerQ) ∧
    Module.finrank F (LinearMap.ker TqL) = e * q * triLayerCount q w w u := by
  classical
  dsimp only
  set LayerQ := (triSupportFinset D w w u).filter (fun m => grade2 m = q)
  let fromVec (v : LayerQ → Polynomial F) : LocalJet F := ∑ m : LayerQ, MvPolynomial.monomial m.1 (v m)
  let toVec (P : LocalJet F) : LayerQ → Polynomial F := fun m => P.coeff m.1
  have hpres_mon (m : LayerQ) : ∀ m' ∈ (fwdLocal F e 0 (MvPolynomial.monomial m.1 (1 : Polynomial F))).support,
      m' ∈ LayerQ := by
    obtain ⟨R, hR_eq, hR⟩ := fwdLocal_zero_monomial_tri F e m.1
    rw [hR_eq]
    intro m' hm'
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h1 | h2
    · have hmeq : m' = m.1 := by
        by_contra hne; exact MvPolynomial.mem_support_iff.mp h1 (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
      subst hmeq; exact m.2
    · have h1 := hR m' h2
      have hm_mem := Finset.mem_filter.mp m.2
      have hm_tri := mem_triSupportFinset.mp hm_mem.1
      rw [Finset.mem_filter, mem_triSupportFinset]
      unfold TriSupport at hm_tri ⊢
      unfold grade2 jetOrder2 at h1
      unfold grade2 at hm_mem ⊢
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
  have hpres (v : LayerQ → Polynomial F) : ∀ m' ∈ (fwdLocal F e 0 (fromVec v)).support, m' ∈ LayerQ := by
    intro m' hm'
    dsimp only [fromVec] at hm'; rw [map_sum] at hm'
    obtain ⟨m, _, hm1⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
    rw [show MvPolynomial.monomial m.1 (v m) = MvPolynomial.C (v m) * MvPolynomial.monomial m.1 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one], map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq] at hm1
    have hsub : (MvPolynomial.C (v m) * fwdLocal F e 0 (MvPolynomial.monomial m.1 1)).support ⊆
        (fwdLocal F e 0 (MvPolynomial.monomial m.1 1)).support := by
      intro d hd; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hd)
    exact hpres_mon m m' (hsub hm1)
  refine ⟨hpres, ?_⟩
  let Tq : (LayerQ → Polynomial F) →ₗ[Polynomial F] (LayerQ → Polynomial F) :=
    { toFun := fun v => toVec (fwdLocal F e 0 (fromVec v))
      map_add' := fun u v => by
        ext m
        have h1 : fromVec (u + v) = fromVec u + fromVec v := by
          simp only [fromVec, Pi.add_apply, map_add, Finset.sum_add_distrib]
        simp [toVec, h1, map_add]
      map_smul' := fun c v => by
        ext m
        have h1 : fromVec (c • v) = MvPolynomial.C c * fromVec v := by
          simp only [fromVec, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul_monomial]
        simp [toVec, h1, map_mul, MvPolynomial.coeff_C_mul] }
  have hTq_single (i : LayerQ) : fromVec (Pi.single i 1) = MvPolynomial.monomial i.1 1 := by
    dsimp only [fromVec]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_apply, hji]
    · intro h'; exact (h' (Finset.mem_univ i)).elim
  have hdiag (i : LayerQ) : Tq (Pi.single i 1) i = Polynomial.X ^ (e * q) := by
    dsimp only [Tq, LinearMap.coe_mk, AddHom.coe_mk, toVec]
    rw [hTq_single i]
    obtain ⟨R, hR_eq, hR⟩ := fwdLocal_zero_monomial_tri F e i.1
    have hiq : grade2 i.1 = q := (Finset.mem_filter.mp i.2).2
    rw [hR_eq, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, hiq]
    have hR0 : R.coeff i.1 = 0 := by
      by_contra hne
      have := (hR i.1 (MvPolynomial.mem_support_iff.mpr hne)).2.1
      omega
    rw [hR0, add_zero]
  have hlower (i j : LayerQ) (hne : j ≠ i) (hle : jetOrder2 i.1 ≤ jetOrder2 j.1) :
      Tq (Pi.single i 1) j = 0 := by
    dsimp only [Tq, LinearMap.coe_mk, AddHom.coe_mk, toVec]
    rw [hTq_single i]
    obtain ⟨R, hR_eq, hR⟩ := fwdLocal_zero_monomial_tri F e i.1
    rw [hR_eq, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      if_neg (fun h => hne (Subtype.ext h.symm)), zero_add]
    by_contra hnz
    have := (hR j.1 (MvPolynomial.mem_support_iff.mpr hnz)).2.1
    omega
  have hbound := (triangular_poly_map_bounds F (fun m : LayerQ => jetOrder2 m.1) (fun _ => e * q) Tq hdiag hlower).2 L
  have hsurj : ∀ w0 : LayerQ → Polynomial F, (fun m => Polynomial.X ^ L * w0 m) ∈ LinearMap.range Tq := by
    intro w0
    let W := fromVec w0
    let y0 : LocalJet F := MvPolynomial.X 0
    let y1 : LocalJet F := MvPolynomial.C Polynomial.X * MvPolynomial.X 1 - MvPolynomial.C (Polynomial.C (e : F)) * MvPolynomial.X 0
    let y2 : LocalJet F := MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 -
        MvPolynomial.C (Polynomial.C (e : F) * Polynomial.X) * MvPolynomial.X 1 +
        MvPolynomial.C (Polynomial.C (((e + 1).choose 2 : ℕ) : F)) * MvPolynomial.X 0
    let U : LocalJet F := ∑ m ∈ W.support,
      MvPolynomial.C (Polynomial.X ^ (L - (e * grade2 m + jetOrder2 m))) *
        MvPolynomial.C (W.coeff m) * y0 ^ m 0 * y1 ^ m 1 * y2 ^ m 2
    -- Every `m' ∈ U.support` lies in `LayerQ`!
    have hU_mem : ∀ m' ∈ U.support, m' ∈ LayerQ := by
      have hterm_mem (m : Fin 3 →₀ ℕ) (hm : m ∈ LayerQ) :
          ∀ m' ∈ (MvPolynomial.C (Polynomial.X ^ (L - (e * grade2 m + jetOrder2 m))) *
              MvPolynomial.C (W.coeff m) * y0 ^ m 0 * y1 ^ m 1 * y2 ^ m 2).support,
            m' ∈ LayerQ := by
        -- `y0, y1, y2` preserve `grade2 = 1` and never increase `jetOrder2` or `e 2`!
        have hm_f := Finset.mem_filter.mp hm
        have hm_tri := mem_triSupportFinset.mp hm_f.1
        have hmul (A B : LocalJet F) (gA jA uA gB jB uB : ℕ)
            (hA : ∀ d ∈ A.support, grade2 d = gA ∧ jetOrder2 d ≤ jA ∧ d 2 ≤ uA)
            (hB : ∀ d ∈ B.support, grade2 d = gB ∧ jetOrder2 d ≤ jB ∧ d 2 ≤ uB) :
            ∀ d ∈ (A * B).support, grade2 d = gA + gB ∧ jetOrder2 d ≤ jA + jB ∧ d 2 ≤ uA + uB := by
          intro d hd
          obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul A B hd)
          have h1 := hA a ha; have h2 := hB b hb
          unfold grade2 jetOrder2 at h1 h2 ⊢; simp; omega
        have hpow (A : LocalJet F) (gA jA uA k : ℕ)
            (hA : ∀ d ∈ A.support, grade2 d = gA ∧ jetOrder2 d ≤ jA ∧ d 2 ≤ uA) :
            ∀ d ∈ (A ^ k).support, grade2 d = k * gA ∧ jetOrder2 d ≤ k * jA ∧ d 2 ≤ k * uA := by
          induction k with
          | zero =>
            intro d hd; rw [pow_zero] at hd
            have h0 : d = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hd (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)])
            subst h0; simp [grade2, jetOrder2]
          | succ k ih =>
            rw [pow_succ]; intro d hd
            have := hmul _ _ _ _ _ _ _ _ ih hA d hd
            refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
        have hC (p : Polynomial F) : ∀ d ∈ (MvPolynomial.C p : LocalJet F).support, grade2 d = 0 ∧ jetOrder2 d ≤ 0 ∧ d 2 ≤ 0 := by
          intro d hd
          have h0 : d = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hd (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
          subst h0; simp [grade2, jetOrder2]
        have hX (j : Fin 3) : ∀ d ∈ (MvPolynomial.X j : LocalJet F).support,
            grade2 d = 1 ∧ jetOrder2 d ≤ j.1 ∧ d 2 ≤ if j = 2 then 1 else 0 := by
          intro d hd
          have h0 : d = Finsupp.single j 1 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hd (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
          subst h0; fin_cases j <;> simp [grade2, jetOrder2]
        have hadd (A B : LocalJet F) (g0 j0 u0 : ℕ)
            (hA : ∀ d ∈ A.support, grade2 d = g0 ∧ jetOrder2 d ≤ j0 ∧ d 2 ≤ u0)
            (hB : ∀ d ∈ B.support, grade2 d = g0 ∧ jetOrder2 d ≤ j0 ∧ d 2 ≤ u0) :
            ∀ d ∈ (A + B).support, grade2 d = g0 ∧ jetOrder2 d ≤ j0 ∧ d 2 ≤ u0 := by
          intro d hd; rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h <;> [exact hA d h; exact hB d h]
        have hsub (A B : LocalJet F) (g0 j0 u0 : ℕ)
            (hA : ∀ d ∈ A.support, grade2 d = g0 ∧ jetOrder2 d ≤ j0 ∧ d 2 ≤ u0)
            (hB : ∀ d ∈ B.support, grade2 d = g0 ∧ jetOrder2 d ≤ j0 ∧ d 2 ≤ u0) :
            ∀ d ∈ (A - B).support, grade2 d = g0 ∧ jetOrder2 d ≤ j0 ∧ d 2 ≤ u0 := by
          rw [sub_eq_add_neg]; exact hadd A (-B) g0 j0 u0 hA (fun d hd => hB d (by simpa using hd))
        have hy0 : ∀ d ∈ y0.support, grade2 d = 1 ∧ jetOrder2 d ≤ 0 ∧ d 2 ≤ 0 := fun d hd => by simpa using hX 0 d hd
        have hy1 : ∀ d ∈ y1.support, grade2 d = 1 ∧ jetOrder2 d ≤ 1 ∧ d 2 ≤ 0 :=
          hsub _ _ 1 1 0 (fun d hd => by have := hmul _ _ 0 0 0 1 1 0 (hC _) (fun d' h' => by simpa using hX 1 d' h') d hd; omega)
            (fun d hd => by have := hmul _ _ 0 0 0 1 0 0 (hC _) hy0 d hd; omega)
        have hy2 : ∀ d ∈ y2.support, grade2 d = 1 ∧ jetOrder2 d ≤ 2 ∧ d 2 ≤ 1 :=
          hadd _ _ 1 2 1 (hsub _ _ 1 2 1
            (fun d hd => by have := hmul _ _ 0 0 0 1 2 1 (hC _) (fun d' h' => by simpa using hX 2 d' h') d hd; omega)
            (fun d hd => by have := hmul _ _ 0 0 0 1 1 0 (hC _) (fun d' h' => by simpa using hX 1 d' h') d hd; omega))
            (fun d hd => by have := hmul _ _ 0 0 0 1 0 0 (hC _) hy0 d hd; omega)
        intro m' hm'
        have hb := hmul _ _ (0 + 0 + m 0 * 1 + m 1 * 1) (0 + 0 + m 0 * 0 + m 1 * 1) (0 + 0 + m 0 * 0 + m 1 * 0)
          (m 2 * 1) (m 2 * 2) (m 2 * 1)
          (hmul _ _ (0 + 0 + m 0 * 1) (0 + 0 + m 0 * 0) (0 + 0 + m 0 * 0) (m 1 * 1) (m 1 * 1) (m 1 * 0)
            (hmul _ _ (0 + 0) (0 + 0) (0 + 0) (m 0 * 1) (m 0 * 0) (m 0 * 0)
              (hmul _ _ 0 0 0 0 0 0 (hC _) (hC _)) (hpow _ 1 0 0 (m 0) hy0))
            (hpow _ 1 1 0 (m 1) hy1))
          (hpow _ 1 2 1 (m 2) hy2) m' hm'
        rw [Finset.mem_filter, mem_triSupportFinset]
        unfold TriSupport at hm_tri ⊢
        unfold grade2 jetOrder2 at hb
        unfold grade2 at hm_f ⊢
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
      intro m' hm'
      obtain ⟨m, hmW, hm'1⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
      have hm_lay : m ∈ LayerQ := by
        by_contra hnot
        have : W.coeff m = 0 := by
          dsimp only [W, fromVec]; rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero fun k _ => by simp [MvPolynomial.coeff_monomial, show k.1 ≠ m from fun h => hnot (h ▸ k.2)]
        exact MvPolynomial.mem_support_iff.mp hmW this
      exact hterm_mem m hm_lay m' hm'1
    have hfwd_U : fwdLocal F e 0 U = MvPolynomial.C (Polynomial.X ^ L) * W := by
      have hd1 : (MvPolynomial.C Polynomial.X : LocalJet F) * MvPolynomial.C (Polynomial.X ^ e).derivative =
          MvPolynomial.C (Polynomial.C (e : F)) * MvPolynomial.C (Polynomial.X ^ e) := by
        rw [← map_mul, ← map_mul]; simpa using congrArg (MvPolynomial.C : Polynomial F →+* LocalJet F) (xSubC_mul_deriv_pow (0 : F) e)
      have hd2 : (MvPolynomial.C Polynomial.X : LocalJet F)^2 * MvPolynomial.C (hasse2 (Polynomial.X ^ e)) =
          MvPolynomial.C (Polynomial.C ((e.choose 2 : ℕ) : F)) * MvPolynomial.C (Polynomial.X ^ e) := by
        rw [← map_pow, ← map_mul, ← map_mul]; simpa using congrArg (MvPolynomial.C : Polynomial F →+* LocalJet F) (xSubC_sq_mul_hasse2_pow (0 : F) e)
      have hch : (MvPolynomial.C (Polynomial.C ((e.choose 2 : ℕ) : F)) : LocalJet F) +
          MvPolynomial.C (Polynomial.C (((e+1).choose 2 : ℕ) : F)) =
          MvPolynomial.C (Polynomial.C (e : F)) * MvPolynomial.C (Polynomial.C (e : F)) := by
        rw [← map_add, ← map_add, ← map_mul, ← map_mul]
        congr 2; rw [← Nat.cast_add, ← Nat.cast_mul, choose_add_choose_succ_two]
      have hf0 : fwdLocal F e 0 y0 = MvPolynomial.C (Polynomial.X ^ e) * MvPolynomial.X 0 := by simp [fwdLocal, y0]
      have hf1 : fwdLocal F e 0 y1 = MvPolynomial.C (Polynomial.X ^ (e+1)) * MvPolynomial.X 1 := by
        simp only [y1, map_sub, map_mul, fwdLocal, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_zero, add_zero, pow_succ, MvPolynomial.algebraMap_eq]
        linear_combination MvPolynomial.X 0 * hd1
      have hf2 : fwdLocal F e 0 y2 = MvPolynomial.C (Polynomial.X ^ (e+2)) * MvPolynomial.X 2 := by
        have h0 : hasse2 (0 : Polynomial F) = 0 := by simpa using hasse2_C (0 : F)
        simp only [y2, map_add, map_sub, map_mul, fwdLocal, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, map_zero, add_zero, pow_succ, pow_zero, map_one, MvPolynomial.algebraMap_eq, h0]
        linear_combination MvPolynomial.X 1 * MvPolynomial.C Polynomial.X * hd1 +
          MvPolynomial.X 0 * hd2 +
          MvPolynomial.X 0 * MvPolynomial.C (Polynomial.X ^ e) * hch -
          MvPolynomial.X 0 * MvPolynomial.C (Polynomial.C (e : F)) * hd1
      have hfwdC (p : Polynomial F) : fwdLocal F e 0 (MvPolynomial.C p) = MvPolynomial.C p := by
        simp [fwdLocal]
      dsimp only [U]; rw [map_sum]
      conv_rhs => rw [W.as_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hmW
      have hm_lay : m ∈ LayerQ := by
        by_contra hnot
        have : W.coeff m = 0 := by
          dsimp only [W, fromVec]; rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero fun k _ => by simp [MvPolynomial.coeff_monomial, show k.1 ≠ m from fun h => hnot (h ▸ k.2)]
        exact MvPolynomial.mem_support_iff.mp hmW this
      have hm_tri := mem_triSupportFinset.mp (Finset.mem_filter.mp hm_lay).1
      have hle : e * grade2 m + jetOrder2 m ≤ L := by
        have ha : e * grade2 m ≤ e * D := Nat.mul_le_mul_left e hm_tri.1
        have hb : jetOrder2 m ≤ w := hm_tri.2.2.2
        omega
      rw [map_mul, map_mul, map_mul, map_mul, hfwdC, hfwdC,
        map_pow (fwdLocal F e 0), map_pow (fwdLocal F e 0), map_pow (fwdLocal F e 0), hf0, hf1, hf2]
      rw [mul_pow, mul_pow, mul_pow, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_three]
      have hpow_eq : MvPolynomial.C (Polynomial.X ^ (L - (e * grade2 m + jetOrder2 m))) *
          (MvPolynomial.C (Polynomial.X ^ e) ^ m 0 * MvPolynomial.C (Polynomial.X ^ (e+1)) ^ m 1 *
            MvPolynomial.C (Polynomial.X ^ (e+2)) ^ m 2) = (MvPolynomial.C (Polynomial.X ^ L) : LocalJet F) := by
        simp only [← map_pow MvPolynomial.C, ← map_mul MvPolynomial.C]
        congr 1; rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        rw [show e * m 0 + (e+1) * m 1 + (e+2) * m 2 = e * grade2 m + jetOrder2 m by
          unfold grade2 jetOrder2; ring]
        exact Nat.sub_add_cancel hle
      calc (MvPolynomial.C (Polynomial.X ^ (L - (e * grade2 m + jetOrder2 m))) : LocalJet F) * MvPolynomial.C (W.coeff m) *
              (MvPolynomial.C (Polynomial.X ^ e) ^ m 0 * MvPolynomial.X 0 ^ m 0) *
              (MvPolynomial.C (Polynomial.X ^ (e+1)) ^ m 1 * MvPolynomial.X 1 ^ m 1) *
              (MvPolynomial.C (Polynomial.X ^ (e+2)) ^ m 2 * MvPolynomial.X 2 ^ m 2)
          = (MvPolynomial.C (Polynomial.X ^ (L - (e * grade2 m + jetOrder2 m))) *
              (MvPolynomial.C (Polynomial.X ^ e) ^ m 0 * MvPolynomial.C (Polynomial.X ^ (e+1)) ^ m 1 *
                MvPolynomial.C (Polynomial.X ^ (e+2)) ^ m 2)) *
              (MvPolynomial.C (W.coeff m) * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2)) := by ring
        _ = MvPolynomial.C (Polynomial.X ^ L) *
              (MvPolynomial.C (W.coeff m) * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2)) := by
              rw [hpow_eq]
    refine ⟨toVec U, ?_⟩
    have hfrom_U : fromVec (toVec U) = U := by
      apply MvPolynomial.ext; intro m
      dsimp only [fromVec, toVec]; rw [MvPolynomial.coeff_sum]
      by_cases hm : m ∈ LayerQ
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro k _ hk; simp [MvPolynomial.coeff_monomial, show k.1 ≠ m from fun h => hk (Subtype.ext h)]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero (fun k _ => by simp [MvPolynomial.coeff_monomial, show k.1 ≠ m from fun h => hm (h ▸ k.2)])]
        symm; by_contra hnz; exact hm (hU_mem m (MvPolynomial.mem_support_iff.mpr hnz))
    funext m
    change (fwdLocal F e 0 (fromVec (toVec U))).coeff m.1 = Polynomial.X ^ L * w0 m
    rw [hfrom_U, hfwd_U, MvPolynomial.coeff_C_mul]
    congr 1
    dsimp only [W, fromVec]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [MvPolynomial.coeff_monomial, show k.1 ≠ m.1 from fun h => hk (Subtype.ext h)]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hker_eq := hbound.2 hsurj
  rw [hker_eq, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  congr 1
  -- `LayerQ.card = triLayerCount q w w u`!
  have hcard : LayerQ.card = triLayerCount q w w u := by
    have hbi : LayerQ =
        (Finset.range (min (min q w) (min (w / 2) u) + 1)).biUnion fun i =>
          (Finset.range (min (min q w - i) (w - 2 * i) + 1)).image fun e1 =>
            jetMon3 (q - e1 - i) e1 i := by
      ext m
      simp only [LayerQ, Finset.mem_filter, mem_triSupportFinset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_image, TriSupport, grade2]
      constructor
      · rintro ⟨⟨hD, ht, hu, hw⟩, hq_eq⟩
        refine ⟨m 2, by omega, m 1, by omega, ?_⟩
        ext s; fin_cases s <;> simp [jetMon3] <;> omega
      · rintro ⟨i, hi, e1, he1, rfl⟩
        simp only [jetMon3_zero, jetMon3_one, jetMon3_two]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    rw [hbi, Finset.card_biUnion]
    · unfold triLayerCount
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg (fun g : Fin 3 →₀ ℕ => g 1) h),
        Finset.card_range]
    · intro i1 _ i2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
      have heq2 : i1 = i2 := by
        have h := congrArg (fun g : Fin 3 →₀ ℕ => g 2) heq
        simpa [jetMon3_two] using h.symm
      exact hne heq2
  exact hcard

/-- **Simple-Pole `g = 0` Kernel Lower Bound (`simple_g0_kernel_finrank_ge`):**
For `D + w ≤ L` and `D ≤ B`, over ANY field `F` and ANY `a, b, c' : F` with `b ≠ 0`,
`(B + 1) * triDegreeSum D w w u - triDegSqSum D w w u ≤ Module.finrank F (SimplePoleKer F i B L D w w u 0 a b c')`. -/
theorem simple_g0_kernel_finrank_ge (i : Fin 2) (B L D w u : ℕ)
    (hL : D + w ≤ L) (hDB : D ≤ B) (a b c' : F) (hb : b ≠ 0) :
    (B + 1) * triDegreeSum D w w u - triDegSqSum D w w u ≤
      Module.finrank F (SimplePoleKer F i B L D w w u 0 a b c') := by
  classical
  have hoth_ne : otherBlock i ≠ i := by fin_cases i <;> decide
  let lin : Seed F := MvPolynomial.C b + MvPolynomial.C c' * MvPolynomial.X i
  let numZ : Seed F := MvPolynomial.C a * MvPolynomial.X i
  have hlin_ne : lin ≠ 0 := by
    intro h; have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : F))) h
    simp [lin] at this; exact hb this
  -- Homogeneous clearing map `clearHomog`: substitutes `Y ↦ lin * Y - numZ, Z ↦ lin * Z, E ↦ lin * E`!
  let clearHomog : LocalJet F →+* TrueSource2 F :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom MvPolynomial.C))
      ![MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 - MvPolynomial.C (Polynomial.C numZ),
        MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1,
        MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2]
  -- For each `q ≤ D`, build a basis `V_q : Fin (q * triLayerCount q w w u) → LocalJet F` of the layer-`q` kernel!
  have hlayer (q : ℕ) (hq : q ≤ D) :
      ∃ (V : Fin (q * triLayerCount q w w u) → LocalJet F),
        LinearIndependent F V ∧
        (∀ j, ∀ m ∈ (V j).support, TriSupport D w w u m ∧ grade2 m = q ∧
          ∀ aX ∈ ((V j).coeff m).support, aX < L) ∧
        (∀ j, MvPolynomial.C (Polynomial.X ^ L) ∣ fwdLocal F 1 0 (V j)) := by
    have hLres := layer_g0_kernel_finrank_eq F 1 D w u L q hq (by omega)
    simp only [one_mul] at hLres
    set LayerQ := (triSupportFinset D w w u).filter (fun m => grade2 m = q)
    let modL (v : LayerQ → Polynomial F) : LayerQ → Fin L → F := fun m a => (v m).coeff a.1
    let fromVec (v : LayerQ → Polynomial F) : LocalJet F := ∑ m : LayerQ, MvPolynomial.monomial m.1 (v m)
    let toVec (P : LocalJet F) : LayerQ → Polynomial F := fun m => P.coeff m.1
    let Tq : (LayerQ → Polynomial F) →ₗ[Polynomial F] (LayerQ → Polynomial F) :=
      { toFun := fun v => toVec (fwdLocal F 1 0 (fromVec v))
        map_add' := fun u v => by
          ext m
          have h1 : fromVec (u + v) = fromVec u + fromVec v := by
            simp only [fromVec, Pi.add_apply, map_add, Finset.sum_add_distrib]
          simp [toVec, h1, map_add]
        map_smul' := fun c v => by
          ext m
          have h1 : fromVec (c • v) = MvPolynomial.C c * fromVec v := by
            simp only [fromVec, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul_monomial]
          simp [toVec, h1, map_mul, MvPolynomial.coeff_C_mul] }
    let TqL : (LayerQ → Fin L → F) →ₗ[F] (LayerQ → Fin L → F) :=
      { toFun := fun v => modL (Tq (fun m => ∑ a : Fin L, Polynomial.monomial a.1 (v m a)))
        map_add' := fun u v => by
          ext m a
          have hfun : (fun m => ∑ a : Fin L, Polynomial.monomial a.1 ((u + v) m a)) =
              (fun m => ∑ a : Fin L, Polynomial.monomial a.1 (u m a)) +
              (fun m => ∑ a : Fin L, Polynomial.monomial a.1 (v m a)) := by
            funext k; simp only [Pi.add_apply, map_add (Polynomial.monomial _), Finset.sum_add_distrib]
          dsimp only [modL]; rw [hfun, map_add, Pi.add_apply, Polynomial.coeff_add]; rfl
        map_smul' := fun c v => by
          ext m a
          have hfun : (fun m => ∑ a : Fin L, Polynomial.monomial a.1 ((c • v) m a)) =
              Polynomial.C c • (fun m => ∑ a : Fin L, Polynomial.monomial a.1 (v m a)) := by
            funext k; simp [Finset.mul_sum, Polynomial.C_mul_monomial]
          dsimp only [modL]; rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]; rfl }
    have hdim : Module.finrank F (LinearMap.ker TqL) = q * triLayerCount q w w u := hLres.2
    let b := Module.finBasisOfFinrankEq F (LinearMap.ker TqL) hdim
    let toJet : (LayerQ → Fin L → F) →ₗ[F] LocalJet F :=
      { toFun := fun v => fromVec (fun m => ∑ a : Fin L, Polynomial.monomial a.1 (v m a))
        map_add' := fun u v => by
          dsimp only [fromVec]; rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro m _
          simp only [Pi.add_apply, ← map_add (MvPolynomial.monomial m.1), ← Finset.sum_add_distrib,
            map_add (Polynomial.monomial _)]
        map_smul' := fun c v => by
          dsimp only [fromVec]; rw [Finset.smul_sum]
          apply Finset.sum_congr rfl; intro m _
          rw [RingHom.id_apply]
          apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro k
          simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, Polynomial.coeff_smul,
            Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Pi.smul_apply, smul_eq_mul]
          split_ifs
          · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            simp only [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs <;> simp
          · simp }
    have htoJet_inj : Function.Injective toJet := by
      rw [injective_iff_map_eq_zero]
      intro v hv; ext m a
      have hc := congrArg (fun P : LocalJet F => (P.coeff m.1).coeff a.1) hv
      rw [show ((0 : LocalJet F).coeff m.1).coeff a.1 = 0 from by simp] at hc
      change v m a = 0
      rw [← hc]; dsimp only [toJet, LinearMap.coe_mk, AddHom.coe_mk, fromVec]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
        · simp
        · intro b' _ hb'; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hb']
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro k _ hk; simp [MvPolynomial.coeff_monomial, show k.1 ≠ m.1 from fun h => hk (Subtype.ext h)]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    refine ⟨fun j => toJet (b j).1, ?_, ?_, ?_⟩
    · exact b.linearIndependent.map' (toJet.comp (LinearMap.ker TqL).subtype) (by
        rw [LinearMap.ker_eq_bot]; exact htoJet_inj.comp Subtype.val_injective)
    · intro j m hm
      have hm_lay : m ∈ LayerQ := by
        by_contra hnot
        have : (toJet (b j).1).coeff m = 0 := by
          dsimp only [toJet, LinearMap.coe_mk, AddHom.coe_mk, fromVec]; rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero fun k _ => by simp [MvPolynomial.coeff_monomial, show k.1 ≠ m from fun h => hnot (h ▸ k.2)]
        exact MvPolynomial.mem_support_iff.mp hm this
      have hm_f := Finset.mem_filter.mp hm_lay
      refine ⟨mem_triSupportFinset.mp hm_f.1, hm_f.2, fun aX haX => ?_⟩
      by_contra hge
      have h0 : ((toJet (b j).1).coeff m).coeff aX = 0 := by
        dsimp only [toJet, LinearMap.coe_mk, AddHom.coe_mk, fromVec]
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨m, hm_lay⟩]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
          exact Finset.sum_eq_zero fun a' _ => by simp [Polynomial.coeff_monomial, show a'.1 ≠ aX by omega]
        · intro k _ hk; simp [MvPolynomial.coeff_monomial, show k.1 ≠ m from fun h => hk (Subtype.ext h)]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      exact Polynomial.mem_support_iff.mp haX h0
    · intro j
      have hker := LinearMap.mem_ker.mp (b j).2
      have hpres := hLres.1 (fun m => ∑ a : Fin L, Polynomial.monomial a.1 ((b j).1 m a))
      set Q := fwdLocal F 1 0 (toJet (b j).1)
      have hcoeff_dvd (m : Fin 3 →₀ ℕ) : Polynomial.X ^ L ∣ Q.coeff m := by
        rw [Polynomial.X_pow_dvd_iff]; intro aX haX
        by_cases hm : m ∈ LayerQ
        · exact congrFun (congrFun hker ⟨m, hm⟩) ⟨aX, haX⟩
        · have : Q.coeff m = 0 := by
            by_contra hnz; exact hm (hpres m (MvPolynomial.mem_support_iff.mpr hnz))
          rw [this, Polynomial.coeff_zero]
      refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m /ₘ (Polynomial.X ^ L)), ?_⟩
      apply MvPolynomial.ext; intro m
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
      split_ifs with hm
      · have hd := (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow L)).mpr (hcoeff_dvd m)
        have hdiv := Polynomial.modByMonic_add_div (Q.coeff m) (Polynomial.X ^ L)
        rw [hd, zero_add] at hdiv; exact hdiv.symm
      · simp [show Q.coeff m = 0 by simpa using hm]
  choose V hV_li hV_supp hV_ker using hlayer
  -- Build the shifted elements `z_i^s * clearHomog (V q hq j)` for `q : Fin (D + 1)`, `s : Fin (B + 1 - q)`, `j : Fin (q * c_q)`!
  let ShiftIdx := Σ q : Fin (D + 1), Fin (B + 1 - q.1) × Fin (q.1 * triLayerCount q.1 w w u)
  let elemRaw (idx : ShiftIdx) : TrueSource2 F :=
    MvPolynomial.C (Polynomial.C (MvPolynomial.X i ^ idx.2.1.1)) *
      clearHomog (V idx.1.1 (by omega) idx.2.2)
  -- Key property 1: `elemRaw idx ∈ SingleSeedSlice F i B L D w w u`!
  have helem_slice (idx : ShiftIdx) : elemRaw idx ∈ SingleSeedSlice F i B L D w w u := by
    set q := idx.1.1
    set s0 := idx.2.1.1
    set V0 := V q (by omega) idx.2.2
    have hV0 := hV_supp q (by omega) idx.2.2
    -- Prove for every monomial `m ∈ V0.support` that `clearHomog (monomial m (V0.coeff m))` lies in `SingleSeedSlice ... q`!
    have hclear_mem : clearHomog V0 ∈ SingleSeedSlice F i q L D w w u := by
      rw [V0.as_sum, map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hm_s := hV0 m hm
      have hmon : clearHomog (MvPolynomial.monomial m (V0.coeff m)) =
          MvPolynomial.C ((V0.coeff m).map MvPolynomial.C) *
            (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 - MvPolynomial.C (Polynomial.C numZ)) ^ m 0 *
            (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
            (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2 := by
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
        simp only [clearHomog, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
          Polynomial.coe_mapRingHom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_mul, map_pow]
        ring
      rw [hmon, sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Submodule.sum_mem _ fun k hk => ?_
      rw [Finset.mem_range] at hk
      intro e aX sv hnz
      -- Check the single monomial term has `e = jetMon3 k (m 1) (m 2)`, `aX < L`, `sv i ≤ q`, `sv (otherBlock i) = 0`!
      set term : TrueSource2 F :=
        MvPolynomial.C ((V0.coeff m).map MvPolynomial.C) *
          ((MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0) ^ k *
            (-MvPolynomial.C (Polynomial.C numZ)) ^ (m 0 - k) * ((m 0).choose k : TrueSource2 F)) *
          (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
          (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2
      have hterm_eq : term = MvPolynomial.monomial (jetMon3 k (m 1) (m 2))
          (Polynomial.C (lin ^ (k + m 1 + m 2) * (-numZ) ^ (m 0 - k) * ((m 0).choose k : Seed F)) *
            (V0.coeff m).map MvPolynomial.C) := by
        dsimp only [term]
        rw [mul_pow, mul_pow, mul_pow, ← map_neg, ← map_neg, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
        simp only [jetMon3_zero, jetMon3_one, jetMon3_two, map_mul, map_pow, map_natCast]
        have hpow_lin : (MvPolynomial.C (Polynomial.C lin) : TrueSource2 F) ^ k * MvPolynomial.C (Polynomial.C lin) ^ m 1 *
            MvPolynomial.C (Polynomial.C lin) ^ m 2 = MvPolynomial.C (Polynomial.C lin) ^ (k + m 1 + m 2) := by
          rw [pow_add, pow_add]
        linear_combination (MvPolynomial.C ((V0.coeff m).map MvPolynomial.C) *
          MvPolynomial.C (Polynomial.C (-numZ)) ^ (m 0 - k) * ((m 0).choose k : TrueSource2 F) *
          MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) * hpow_lin
      rw [hterm_eq] at hnz
      change (((MvPolynomial.monomial (jetMon3 k (m 1) (m 2)) _ : TrueSource2 F).coeff e).coeff aX).coeff sv ≠ 0 at hnz
      rw [MvPolynomial.coeff_monomial] at hnz
      split_ifs at hnz with he
      · subst he
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm, MvPolynomial.C_mul',
          MvPolynomial.coeff_smul, smul_eq_mul] at hnz
        have hcoeff_ne : ((V0.coeff m).coeff aX) ≠ 0 := left_ne_zero_of_mul hnz
        have hseed_ne : (lin ^ (k + m 1 + m 2) * (-numZ) ^ (m 0 - k) * ((m 0).choose k : Seed F)).coeff sv ≠ 0 :=
          right_ne_zero_of_mul hnz
        have hlin_deg : ∀ u ∈ lin.support, u i ≤ 1 ∧ u (otherBlock i) = 0 := by
          intro u hu
          rcases Finset.mem_union.mp (MvPolynomial.support_add hu) with h1 | h2
          · have : u = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp h1 (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
            subst this; simp
          · obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
            have hu1_eq : u1 = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu1 (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
            have hu2_eq : u2 = Finsupp.single i 1 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu2 (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
            subst hu1_eq; subst hu2_eq; simp [Finsupp.single_eq_of_ne hoth_ne]
        have hnum_deg : ∀ u ∈ (-numZ).support, u i ≤ 1 ∧ u (otherBlock i) = 0 := by
          intro u hu; rw [MvPolynomial.support_neg] at hu
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
          have h1 : u1 = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu1 (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
          have h2 : u2 = Finsupp.single i 1 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu2 (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
          subst h1; subst h2; simp [Finsupp.single_eq_of_ne hoth_ne]
        have hpow_deg (p : Seed F) (n : ℕ) (hp : ∀ u ∈ p.support, u i ≤ 1 ∧ u (otherBlock i) = 0) :
            ∀ u ∈ (p ^ n).support, u i ≤ n ∧ u (otherBlock i) = 0 := by
          induction n with
          | zero =>
            intro u hu; rw [pow_zero] at hu
            have : u = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)])
            subst this; simp
          | succ n ihn =>
            rw [pow_succ]; intro u hu
            obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
            have h1 := ihn u1 hu1; have h2 := hp u2 hu2; simp; omega
        have hsv_supp : sv ∈ (lin ^ (k + m 1 + m 2) * (-numZ) ^ (m 0 - k) * ((m 0).choose k : Seed F)).support :=
          MvPolynomial.mem_support_iff.mpr hseed_ne
        obtain ⟨u12, hu12, u3, hu3, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hsv_supp)
        obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu12)
        have h3 : u3 = 0 := by
          by_contra hne
          exact MvPolynomial.mem_support_iff.mp hu3 (by rw [← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
        have h1 := hpow_deg lin (k + m 1 + m 2) hlin_deg u1 hu1
        have h2 := hpow_deg (-numZ) (m 0 - k) hnum_deg u2 hu2
        have htri_e : TriSupport D w w u (jetMon3 k (m 1) (m 2)) := by
          have := hm_s.1; unfold TriSupport at this ⊢; simp only [jetMon3_zero, jetMon3_one, jetMon3_two]; omega
        have hq_eq : grade2 m = q := hm_s.2.1
        unfold grade2 at hq_eq
        refine ⟨htri_e, hm_s.2.2 aX (Polynomial.mem_support_iff.mpr hcoeff_ne), ?_, ?_⟩
        · simp [h3]; omega
        · simp [h3]; omega
      · simp at hnz
    -- Multiply by `X i ^ s0` (shifts `sv i` by `+ s0 ≤ B` since `s0 ≤ B - q`)!
    intro e aX sv hnz
    dsimp only [elemRaw, sourceCoeff2] at hnz
    rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial_mul'] at hnz
    split_ifs at hnz with hle
    · rw [one_mul] at hnz
      have h0 := hclear_mem e aX (sv - Finsupp.single i s0) hnz
      have hs_i : sv i = (sv - Finsupp.single i s0) i + s0 := by
        have := hle i; simp at this ⊢; omega
      have hs_oth : sv (otherBlock i) = (sv - Finsupp.single i s0) (otherBlock i) := by
        simp [Finsupp.single_eq_of_ne hoth_ne]
      exact ⟨h0.1, h0.2.1, by have := idx.2.1.2; omega, by omega⟩
    · exact (hnz rfl).elim
  -- Key property 2: `elemRaw idx` lies in `SimplePoleKer ... (g = 0)` by 3-line homogeneity!
  have helem_ker (idx : ShiftIdx) : (⟨elemRaw idx, helem_slice idx⟩ : SingleSeedSlice F i B L D w w u) ∈
      SimplePoleKer F i B L D w w u 0 a b c' := by
    intro r hr
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    -- `sourceHasse2Gen i 0 P = P`!
    have hhasse0 : sourceHasse2Gen i 0 (elemRaw idx) = elemRaw idx := by
      have hsc0 : ∀ P : Seed F, K1_14_1_3.seedCoeff i 0 P = P := by
        intro P
        change (K1_14_1_3.translation i P).coeff 0 = P
        rw [Polynomial.coeff_zero_eq_eval_zero]
        have hhom : (Polynomial.evalRingHom (0 : Seed F)).comp (K1_14_1_3.translation i).toRingHom = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [K1_14_1_3.translation]
          · intro j; simp [K1_14_1_3.translation]; split_ifs <;> simp
        exact RingHom.congr_fun hhom P
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX
      rw [coeff_sourceHasse2Gen]
      exact hsc0 (((elemRaw idx).coeff e).coeff aX)
    rw [hhasse0]
    set q := idx.1.1
    set V0 := V q (by omega) idx.2.2
    have hV0_hom : ∀ m ∈ V0.support, grade2 m = q := fun m hm => (hV_supp q (by omega) idx.2.2 m hm).2.1
    -- Compute `forward2Gen X (C (residue i a b c')) (clearHomog V0)`!
    let SF := SeedFrac F
    let incF : F →+* SF := algebraMap F SF
    let linSF : SF := algebraMap (Seed F) SF lin
    have hres_eq : linSF * residue i a b c' = algebraMap (Seed F) SF numZ := by
      have hlinSF : linSF = incF b + incF c' * algebraMap (Seed F) SF (MvPolynomial.X i) := by
        simp [linSF, lin, incF, IsScalarTower.algebraMap_apply F (Seed F) SF]
      have hnumSF : algebraMap (Seed F) SF numZ = incF a * algebraMap (Seed F) SF (MvPolynomial.X i) := by
        simp [numZ, incF, IsScalarTower.algebraMap_apply F (Seed F) SF]
      have hlinSF_ne : linSF ≠ 0 := fun h => hlin_ne (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
      unfold residue
      change linSF * (incF a * algebraMap (Seed F) SF (MvPolynomial.X i) /
        (incF b + incF c' * algebraMap (Seed F) SF (MvPolynomial.X i))) = _
      rw [← hlinSF, ← hnumSF, mul_div_cancel₀ _ hlinSF_ne]
    have hfwd_clear : forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (clearHomog V0) =
        MvPolynomial.C (Polynomial.C (linSF ^ q)) *
          MvPolynomial.map (Polynomial.mapRingHom incF) (fwdLocal F 1 0 V0) := by
      have hfC (g : Polynomial (Seed F)) : forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (MvPolynomial.C g) =
          MvPolynomial.C (g.map (algebraMap (Seed F) SF)) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C g) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      have hfX0 : forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (MvPolynomial.X 0) =
          MvPolynomial.C Polynomial.X * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C (residue i a b c')) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; simp
      have hfX1 : forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (MvPolynomial.X 1) =
          MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0 := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; simp
      have hfX2 : forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (MvPolynomial.X 2) =
          MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1 := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']
        simp [hasse2_X, hasse2_C]
      have hfwd_X0 : forward2Gen Polynomial.X (Polynomial.C (residue i a b c'))
          (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 - MvPolynomial.C (Polynomial.C numZ)) =
          MvPolynomial.C (Polynomial.C linSF) * (MvPolynomial.C Polynomial.X * MvPolynomial.X 0) := by
        rw [map_sub, map_mul, hfC, hfC, hfX0, Polynomial.map_C, Polynomial.map_C]
        change MvPolynomial.C (Polynomial.C linSF) * (MvPolynomial.C Polynomial.X * MvPolynomial.X 0 +
            MvPolynomial.C (Polynomial.C (residue i a b c'))) -
            MvPolynomial.C (Polynomial.C (algebraMap (Seed F) SF numZ)) = _
        have hmul : MvPolynomial.C (Polynomial.C linSF) * MvPolynomial.C (Polynomial.C (residue i a b c')) =
            (MvPolynomial.C (Polynomial.C (algebraMap (Seed F) SF numZ)) : JetPolys2 SF) := by
          rw [← map_mul MvPolynomial.C, ← map_mul Polynomial.C, hres_eq]
        linear_combination hmul
      have hfwd_X1 : forward2Gen Polynomial.X (Polynomial.C (residue i a b c'))
          (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) =
          MvPolynomial.C (Polynomial.C linSF) * (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0) := by
        rw [map_mul, hfC, hfX1, Polynomial.map_C]
      have hfwd_X2 : forward2Gen Polynomial.X (Polynomial.C (residue i a b c'))
          (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) =
          MvPolynomial.C (Polynomial.C linSF) * (MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1) := by
        rw [map_mul, hfC, hfX2, Polynomial.map_C]
      rw [V0.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      have hqm : m 0 + m 1 + m 2 = q := hV0_hom m hm
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_mul,
        Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
      have h0_hasse : hasse2 (0 : Polynomial F) = 0 := by simpa using hasse2_C (0 : F)
      simp only [clearHomog, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
        Polynomial.coe_mapRingHom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, map_pow, hfwd_X0, hfwd_X1, hfwd_X2,
        fwdLocal, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, pow_one,
        Polynomial.derivative_X, hasse2_X, h0_hasse, map_one, one_mul, map_zero, zero_mul, add_zero,
        MvPolynomial.map_C, MvPolynomial.map_X, Polynomial.map_X]
      have hC_match : forward2Gen Polynomial.X (Polynomial.C (residue i a b c'))
          (MvPolynomial.C ((V0.coeff m).map MvPolynomial.C)) =
          MvPolynomial.C ((V0.coeff m).map incF) := by
        rw [hfC, Polynomial.map_map]; rfl
      rw [hC_match, mul_pow (MvPolynomial.C (Polynomial.C linSF)),
        mul_pow (MvPolynomial.C (Polynomial.C linSF)),
        mul_pow (MvPolynomial.C (Polynomial.C linSF))]
      have hlin_q : (MvPolynomial.C (Polynomial.C linSF) : JetPolys2 (SeedFrac F)) ^ m 0 *
          MvPolynomial.C (Polynomial.C linSF) ^ m 1 *
          MvPolynomial.C (Polynomial.C linSF) ^ m 2 = MvPolynomial.C (Polynomial.C linSF) ^ q := by
        rw [← pow_add, ← pow_add, hqm]
      linear_combination
        (MvPolynomial.C ((V0.coeff m).map incF) * (MvPolynomial.C Polynomial.X * MvPolynomial.X 0) ^ m 0 *
          (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0) ^ m 1 *
          (MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1) ^ m 2) * hlin_q
    dsimp only [elemRaw]
    rw [map_mul, hfwd_clear]
    have hVker := hV_ker q (by omega) idx.2.2
    have hmap_dvd := map_dvd (MvPolynomial.map (Polynomial.mapRingHom incF)) hVker
    simp only [MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X] at hmap_dvd
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hmap_dvd _) _
  -- Key property 3: `F`-linear independence of `elemRaw` by downward induction on top jet degree `q`!
  have hli_raw : LinearIndependent F elemRaw := by
    intro g1 g2 h12
    have hg : Finsupp.linearCombination F elemRaw (g1 - g2) = 0 := by
      rw [map_sub, h12, sub_self]
    have hrel : ∑ k : ShiftIdx, (g1 - g2) k • elemRaw k = 0 := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hg
    set coeff : ShiftIdx → F := fun k => (g1 - g2) k
    suffices ∀ idx : ShiftIdx, coeff idx = 0 by
      ext idx; exact sub_eq_zero.mp (this idx)
    -- Extract the top-jet-degree part of `clearHomog V0` (degree `q` part is literally `lin^q * V0`!)
    have htop_coeff (q : ℕ) (hq : q ≤ D) (j : Fin (q * triLayerCount q w w u))
        (e : Fin 3 →₀ ℕ) (he : grade2 e ≥ q) (aX : ℕ) :
        (((clearHomog (V q hq j)).coeff e).coeff aX) =
          if grade2 e = q then (((V q hq j).coeff e).coeff aX) • lin ^ q else 0 := by
      set V0 := V q hq j
      have hV0 := hV_supp q hq j
      rw [V0.as_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      have hterm (m : Fin 3 →₀ ℕ) (hm : m ∈ V0.support) :
          (((clearHomog (MvPolynomial.monomial m (V0.coeff m))).coeff e).coeff aX) =
            if m = e then ((V0.coeff m).coeff aX) • lin ^ q else 0 := by
        have hqm : grade2 m = q := (hV0 m hm).2.1
        have hmon : clearHomog (MvPolynomial.monomial m (V0.coeff m)) =
            MvPolynomial.C ((V0.coeff m).map MvPolynomial.C) *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 - MvPolynomial.C (Polynomial.C numZ)) ^ m 0 *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2 := by
          rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro l; simp), Fin.prod_univ_three]
          simp only [clearHomog, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
            Polynomial.coe_mapRingHom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, map_mul, map_pow]; ring
        rw [hmon, sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
          MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        have hk_term (k : ℕ) (hk : k ∈ Finset.range (m 0 + 1)) :
            (((MvPolynomial.C ((V0.coeff m).map MvPolynomial.C) *
              ((MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0) ^ k *
                (-MvPolynomial.C (Polynomial.C numZ)) ^ (m 0 - k) * ((m 0).choose k : TrueSource2 F)) *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2).coeff e).coeff aX) =
            if k = m 0 ∧ m = e then ((V0.coeff m).coeff aX) • lin ^ q else 0 := by
          rw [Finset.mem_range] at hk
          have hrew : MvPolynomial.C ((V0.coeff m).map MvPolynomial.C) *
              ((MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0) ^ k *
                (-MvPolynomial.C (Polynomial.C numZ)) ^ (m 0 - k) * ((m 0).choose k : TrueSource2 F)) *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2 =
              MvPolynomial.monomial (jetMon3 k (m 1) (m 2))
                (Polynomial.C (lin ^ (k + m 1 + m 2) * (-numZ) ^ (m 0 - k) * ((m 0).choose k : Seed F)) *
                  (V0.coeff m).map MvPolynomial.C) := by
            rw [mul_pow, mul_pow, mul_pow, ← map_neg, ← map_neg, MvPolynomial.monomial_eq,
              Finsupp.prod_fintype _ _ (by intro l; simp), Fin.prod_univ_three]
            simp only [jetMon3_zero, jetMon3_one, jetMon3_two, map_mul, map_pow, map_natCast]
            have hpow_lin : (MvPolynomial.C (Polynomial.C lin) : TrueSource2 F) ^ k * MvPolynomial.C (Polynomial.C lin) ^ m 1 *
                MvPolynomial.C (Polynomial.C lin) ^ m 2 = MvPolynomial.C (Polynomial.C lin) ^ (k + m 1 + m 2) := by
              rw [pow_add, pow_add]
            linear_combination (MvPolynomial.C ((V0.coeff m).map MvPolynomial.C) *
              MvPolynomial.C (Polynomial.C (-numZ)) ^ (m 0 - k) * ((m 0).choose k : TrueSource2 F) *
              MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) * hpow_lin
          rw [hrew, MvPolynomial.coeff_monomial]
          split_ifs with hje hcond hcond
          · have hkeq : k = m 0 := hcond.1
            have hmeq : m = e := hcond.2
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, hkeq, Nat.sub_self, pow_zero, mul_one,
              Nat.choose_self, Nat.cast_one, mul_one, show m 0 + m 1 + m 2 = q from hqm,
              mul_comm, MvPolynomial.C_mul']
          · exfalso; apply hcond
            have h1 : e 0 = k := by rw [← hje]; rfl
            have h2 : e 1 = m 1 := by rw [← hje]; rfl
            have h3 : e 2 = m 2 := by rw [← hje]; rfl
            unfold grade2 at he hqm
            have hkeq : k = m 0 := by omega
            refine ⟨hkeq, ?_⟩
            ext l; fin_cases l <;> simp [h1, h2, h3, hkeq]
          · exfalso; apply hje; rw [hcond.1, ← hcond.2]; ext l; fin_cases l <;> simp [jetMon3]
          · simp
        rw [Finset.sum_congr rfl hk_term]
        by_cases hme : m = e
        · rw [Finset.sum_eq_single (m 0)]
          · simp [hme]
          · intro k _ hk; simp [hk]
          · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
        · rw [if_neg hme]; exact Finset.sum_eq_zero fun k _ => by simp [hme]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with heq
      · by_cases he_mem : e ∈ V0.support
        · rw [Finset.sum_eq_single e]
          · simp
          · intro m _ hm; simp [hm]
          · intro h'; exact (h' he_mem).elim
        · rw [Finset.sum_eq_zero (fun m hm => by simp [show m ≠ e from fun h => he_mem (h ▸ hm)])]
          simp [MvPolynomial.notMem_support_iff.mp he_mem]
      · exact Finset.sum_eq_zero fun m hm => by
          rw [if_neg (fun h => heq (by rw [← h]; exact (hV0 m hm).2.1))]
    -- Strong downward induction on `D - q`!
    suffices ∀ step : ℕ, ∀ q : Fin (D + 1), D - q.1 ≤ step →
        ∀ s j, coeff ⟨q, s, j⟩ = 0 by
      intro idx; exact this (D - idx.1.1) idx.1 le_rfl idx.2.1 idx.2.2
    intro step
    induction step with
    | zero =>
      intro q hq
      have hqD : q.1 = D := by omega
      -- Extract `grade2 e = q.1` part of `hrel`:
      have hslice (e : Fin 3 →₀ ℕ) (he : grade2 e = q.1) (aX : ℕ) :
          lin ^ q.1 * ∑ j : Fin (q.1 * triLayerCount q.1 w w u),
            (((V q.1 (by omega) j).coeff e).coeff aX) •
              (∑ s : Fin (B + 1 - q.1), coeff ⟨q, s, j⟩ • (MvPolynomial.X i : Seed F) ^ s.1) = 0 := by
        have h0 := congrArg (fun P : TrueSource2 F => (P.coeff e).coeff aX) hrel
        rw [MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero, MvPolynomial.coeff_sum,
          Polynomial.finsetSum_coeff, Fintype.sum_sigma] at h0
        rw [Finset.sum_eq_single q] at h0
        · rw [← h0, Finset.mul_sum, Fintype.sum_prod_type_right]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.smul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _
          dsimp only [elemRaw, coeff]
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, htop_coeff q.1 (by omega) j e (by omega) aX, if_pos he,
            mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_comm (((V q.1 (by omega) j).coeff e).coeff aX),
            mul_comm (lin ^ q.1)]
        · intro q' _ hq'
          apply Finset.sum_eq_zero; intro sj _
          dsimp only [elemRaw]
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, htop_coeff q'.1 (by omega) sj.2 e (by omega) aX,
            if_neg (by intro h; apply hq'; exact Fin.ext (by omega)), mul_zero, smul_zero]
        · intro h'; exact (h' (Finset.mem_univ q)).elim
      have hlin_pow_ne : lin ^ q.1 ≠ 0 := pow_ne_zero _ hlin_ne
      have hsum_s (s : Fin (B + 1 - q.1)) :
          ∑ j : Fin (q.1 * triLayerCount q.1 w w u), coeff ⟨q, s, j⟩ • V q.1 (by omega) j = 0 := by
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX
        rw [MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        by_cases he : grade2 e = q.1
        · have h0 := (mul_eq_zero.mp (hslice e he aX)).resolve_left hlin_pow_ne
          have hc := congrArg (fun p : Seed F => p.coeff (Finsupp.single i s.1)) h0
          rw [MvPolynomial.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hc
          rw [← hc]
          apply Finset.sum_congr rfl; intro j _
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul,
            smul_eq_mul, MvPolynomial.coeff_sum, mul_comm]
          congr 1
          rw [Finset.sum_eq_single s]
          · rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
              if_pos rfl, smul_eq_mul, mul_one]
          · intro s' _ hs'
            rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
              if_neg (fun h => hs' (Fin.ext (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f i) h))),
              smul_zero]
          · intro h'; exact (h' (Finset.mem_univ s)).elim
        · apply Finset.sum_eq_zero; intro j _
          have h0 : (V q.1 (by omega) j).coeff e = 0 := by
            by_contra hnz; exact he (hV_supp q.1 (by omega) j e (MvPolynomial.mem_support_iff.mpr hnz)).2.1
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, h0, Polynomial.coeff_zero, smul_zero]
      intro s j
      have h0 : Finsupp.equivFunOnFinite.symm (fun j' => coeff ⟨q, s, j'⟩) = 0 :=
        hV_li q.1 (by omega) (by
          rw [map_zero, Finsupp.linearCombination_apply]
          simpa [Finsupp.sum_fintype] using hsum_s s)
      exact congrArg (fun f : Fin (q.1 * triLayerCount q.1 w w u) →₀ F => f j) h0
    | succ step ih =>
      intro q hq
      have hslice (e : Fin 3 →₀ ℕ) (he : grade2 e = q.1) (aX : ℕ) :
          lin ^ q.1 * ∑ j : Fin (q.1 * triLayerCount q.1 w w u),
            (((V q.1 (by omega) j).coeff e).coeff aX) •
              (∑ s : Fin (B + 1 - q.1), coeff ⟨q, s, j⟩ • (MvPolynomial.X i : Seed F) ^ s.1) = 0 := by
        have h0 := congrArg (fun P : TrueSource2 F => (P.coeff e).coeff aX) hrel
        rw [MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero, MvPolynomial.coeff_sum,
          Polynomial.finsetSum_coeff, Fintype.sum_sigma] at h0
        rw [Finset.sum_eq_single q] at h0
        · rw [← h0, Finset.mul_sum, Fintype.sum_prod_type_right]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.smul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _
          dsimp only [elemRaw, coeff]
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, htop_coeff q.1 (by omega) j e (by omega) aX, if_pos he,
            mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_comm (((V q.1 (by omega) j).coeff e).coeff aX),
            mul_comm (lin ^ q.1)]
        · intro q' _ hq'
          apply Finset.sum_eq_zero; intro sj _
          by_cases hgt : q.1 < q'.1
          · change (((coeff ⟨q', sj.1, sj.2⟩ • elemRaw ⟨q', sj⟩).coeff e).coeff aX) = 0
            rw [ih q' (by omega) sj.1 sj.2, zero_smul, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
          · dsimp only [elemRaw]
            rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_C_mul,
              Polynomial.coeff_C_mul, htop_coeff q'.1 (by omega) sj.2 e (by omega) aX,
              if_neg (by intro h; apply hq'; exact Fin.ext (by omega)), mul_zero, smul_zero]
        · intro h'; exact (h' (Finset.mem_univ q)).elim
      have hlin_pow_ne : lin ^ q.1 ≠ 0 := pow_ne_zero _ hlin_ne
      have hsum_s (s : Fin (B + 1 - q.1)) :
          ∑ j : Fin (q.1 * triLayerCount q.1 w w u), coeff ⟨q, s, j⟩ • V q.1 (by omega) j = 0 := by
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX
        rw [MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        by_cases he : grade2 e = q.1
        · have h0 := (mul_eq_zero.mp (hslice e he aX)).resolve_left hlin_pow_ne
          have hc := congrArg (fun p : Seed F => p.coeff (Finsupp.single i s.1)) h0
          rw [MvPolynomial.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hc
          rw [← hc]
          apply Finset.sum_congr rfl; intro j _
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul,
            smul_eq_mul, MvPolynomial.coeff_sum, mul_comm]
          congr 1
          rw [Finset.sum_eq_single s]
          · rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
              if_pos rfl, smul_eq_mul, mul_one]
          · intro s' _ hs'
            rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
              if_neg (fun h => hs' (Fin.ext (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f i) h))),
              smul_zero]
          · intro h'; exact (h' (Finset.mem_univ s)).elim
        · apply Finset.sum_eq_zero; intro j _
          have h0 : (V q.1 (by omega) j).coeff e = 0 := by
            by_contra hnz; exact he (hV_supp q.1 (by omega) j e (MvPolynomial.mem_support_iff.mpr hnz)).2.1
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, h0, Polynomial.coeff_zero, smul_zero]
      intro s j
      have h0 : Finsupp.equivFunOnFinite.symm (fun j' => coeff ⟨q, s, j'⟩) = 0 :=
        hV_li q.1 (by omega) (by
          rw [map_zero, Finsupp.linearCombination_apply]
          simpa [Finsupp.sum_fintype] using hsum_s s)
      exact congrArg (fun f : Fin (q.1 * triLayerCount q.1 w w u) →₀ F => f j) h0
  -- Conclude `Fintype.card ShiftIdx ≤ finrank (SimplePoleKer ...)`!
  let elemKer (idx : ShiftIdx) : SimplePoleKer F i B L D w w u 0 a b c' :=
    ⟨⟨elemRaw idx, helem_slice idx⟩, helem_ker idx⟩
  let toAmb : SimplePoleKer F i B L D w w u 0 a b c' →ₗ[F] TrueSource2 F :=
    (SingleSeedSlice F i B L D w w u).subtype.comp (SimplePoleKer F i B L D w w u 0 a b c').subtype
  have hli_ker : LinearIndependent F elemKer := hli_raw.of_comp toAmb
  haveI : Module.Finite F (SimplePoleKer F i B L D w w u 0 a b c') := by
    let CoordIdx := triSupportFinset D w w u × Fin L × Fin (B + 1)
    let evalCoord : SingleSeedSlice F i B L D w w u →ₗ[F] (CoordIdx → F) :=
      { toFun := fun P idx => ((P.1.coeff idx.1.1).coeff idx.2.1.1).coeff (Finsupp.single i idx.2.2.1)
        map_add' := fun P Q => by funext idx; simp
        map_smul' := fun c P => by
          funext idx; simp [smul_eq_mul] }
    have heval_inj : Function.Injective evalCoord := by
      intro P Q hPQ
      apply Subtype.ext; apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
      by_cases hcond : TriSupport D w w u m ∧ aX < L ∧ sv i ≤ B ∧ sv (otherBlock i) = 0
      · rcases hcond with ⟨hm, ha, hsi, hsoth⟩
        have hsv : sv = Finsupp.single i (sv i) := by
          ext j; by_cases hj : j = i
          · subst hj; simp
          · have hjo : j = otherBlock i := by fin_cases i <;> fin_cases j <;> simp_all [otherBlock]
            subst hjo; rw [Finsupp.single_eq_of_ne hoth_ne]; exact hsoth
        rw [hsv]
        exact congrFun hPQ ⟨⟨m, mem_triSupportFinset.mpr hm⟩, ⟨aX, ha⟩, ⟨sv i, Nat.lt_succ_of_le hsi⟩⟩
      · have hP0 : ((P.1.coeff m).coeff aX).coeff sv = 0 := by
          by_contra hnz
          have hmem := P.2 m aX sv hnz
          exact hcond ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩
        have hQ0 : ((Q.1.coeff m).coeff aX).coeff sv = 0 := by
          by_contra hnz
          have hmem := Q.2 m aX sv hnz
          exact hcond ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩
        rw [hP0, hQ0]
    exact Module.Finite.of_injective
      (evalCoord.comp (SimplePoleKer F i B L D w w u 0 a b c').subtype)
      (heval_inj.comp Subtype.val_injective)
  have hcard_le : Fintype.card ShiftIdx ≤ Module.finrank F (SimplePoleKer F i B L D w w u 0 a b c') :=
    hli_ker.fintype_card_le_finrank
  have hcard_eq : Fintype.card ShiftIdx = (B + 1) * triDegreeSum D w w u - triDegSqSum D w w u := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun q => (B + 1 - q) * (q * triLayerCount q w w u))]
    have hadd : (∑ q ∈ Finset.range (D + 1), (B + 1 - q) * (q * triLayerCount q w w u)) +
        triDegSqSum D w w u = (B + 1) * triDegreeSum D w w u := by
      unfold triDegSqSum triDegreeSum
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q hq
      rw [Finset.mem_range] at hq
      have hqB : q ≤ B + 1 := by omega
      have hsub : (B + 1 - q) * (q * triLayerCount q w w u) + q * q * triLayerCount q w w u =
          ((B + 1 - q) + q) * (q * triLayerCount q w w u) := by ring
      rw [hsub, Nat.sub_add_cancel hqB]
    omega
  omega

end TriangularDet

end
end Koala7000.Anchor25Q
