import ProximityPrize.SubmissionBinaryLower.ScalarListCore6410
import ProximityPrize.SubmissionBinaryLower.ScalarListDeg23_6410
import ProximityPrize.SubmissionBinaryLower.UniformProtocol6407
import ProximityPrize.SubmissionBinaryLower.SpatialVariation6407
import ProximityPrize.SubmissionBinaryLower.StrictDensity6407
import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.Band1bComplement6410
import ProximityPrize.SubmissionBinaryLower.HighWeight6410
import ProximityPrize.SubmissionBinaryLower.SmallGateKerD6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ
  PjZ CjZ BjZ degZ_PjZ_le degZ_CjZ_le degZ_BjZ_le
  degZ_prod_poly_le degZ_mul_poly_le card_evalZ_poly_eq_zero_le
  makeEscapeUZ makeEscapeUZ_ne_zero makeEscapeUZ_natDegree_le makeEscapeUZ_degZ_le triEval_makeEscapeUZ)
open B6407HardScalarResidual (fits)
open B6407NativeLabelAssembly
open B6407Table4Common
open B6407TerminalResultant (planeMap planeValue)
open BCHKSSubstitutionVanish B6407TangentInterpolation
open B6407LabelFibre
open B6407GradedTailBox (InBox)
open B6407MixedTotal (three)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-! ### Part 5: Scalar helpers, Grouped Alphabet (`≤ 11354`), Escape & `strict_scalar_6410` -/

theorem scalar_mixed_le_five {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) :
    mixed 1 f.F ≤ 5 := by
  have zero : wYZ 0 f.F = 0 := by rw [lift]; exact B6402ScalarLift.constant_height F₀
  have coeff : ∀ k j i, (((f.F.coeff k).coeff j).coeff i).natDegree ≤ 0 :=
    natDegree_Z_le_of_wYZ zero.le
  rw [mixed_le_iff]
  intro k j i hne
  have hkj : f.F.coeff k ≠ 0 := fun h0 => hne (by simp [h0])
  have hk : k ≤ 1 := (Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
  have hja : (f.F.coeff k).coeff j ≠ 0 := fun h0 => hne (by simp [h0])
  have hj : j ≤ 5 := (Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
  have hdeg0 := coeff k j i
  have h4 : k = 1 → j ≤ 4 := by
    intro hk1; subst hk1
    exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.quartic.le
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · omega
  · have := h4 rfl; omega

theorem scalar_wYZ_le_192 {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) :
    wYZ 1 f.F ≤ 192 := by
  have h5 := scalar_mixed_le_five f lift
  rw [wYZ_le_iff]
  intro k j i hne
  have h := (mixed_le_iff 1 5 f.F).mp h5 k j i hne
  omega

private theorem stationary_of_cLiftZ {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) :
    B6407StationaryQuartic.Stationary f := by
  have zero : wYZ 0 f.F = 0 := by rw [lift]; exact B6402ScalarLift.constant_height F₀
  have hconst : ∀ j a, (((f.F.coeff 1).coeff j).coeff a).natDegree = 0 := fun j a =>
    Nat.eq_zero_of_le_zero (natDegree_Z_le_of_wYZ zero.le 1 j a)
  have hsp1 (j : ℕ) : B6407SeedResidue.spatial 2 1 ((f.F.coeff 1).coeff j) = 0 := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro a
    change (B6407SeedResidue.spatial 2 1 ((f.F.coeff 1).coeff j)).coeff a = (0 : Polynomial K[X]).coeff a
    rw [B6407SeedResidue.coeff_spatial, Polynomial.coeff_zero]
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
    change (B6407SeedResidue.residue 2 1 (((f.F.coeff 1).coeff j).coeff a)).coeff m = (0 : K[X]).coeff m
    rw [B6407SeedResidue.coeff_residue, Polynomial.coeff_zero]
    split_ifs with hm
    · have hm_pos : 0 < m := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hconst j a]; exact hm_pos)
    · rfl
  intro r s
  change B6407QuarticResidue.minor 2 r.val s.val (f.F.coeff 1) = 0
  unfold B6407QuarticResidue.minor B6407QuarticResidue.minorCoeff B6407QuarticResidue.quadratic
  fin_cases r <;> fin_cases s <;> simp [hsp1]

theorem grouped_alphabet_scalar_6410 {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀)
    (big : 90002 ≤ B6410GroupedAlphabet.twiceCharge f)
    (S : Finset (K[X])) (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (many : ∀ P ∈ S, A ≤ (fits u P).card)
    (roots : ∀ P ∈ S, evalContact F₀ P = 0) :
    S.card ≤ 11354 := by
  classical
  have Hcap : mixed 1 f.F ≤ 106 * 1 := (scalar_mixed_le_five f lift).trans (by decide)
  obtain ⟨E, F, B, half, sE, sF, sB, cF, charge⟩ :=
    B6410GroupedAlphabet.select (B6407LabelAlphabet.exceptions f) (B6407BetaMarked.finiteOnes f)
      (B6407LabelAlphabet.forced f) big
  have two (i : I) (hi : i ∈ E) : f.k i = 2 := (Finset.mem_filter.mp (sE hi)).2.1
  have eex (i : I) (hi : i ∈ E) : exceptional f i := (Finset.mem_filter.mp (sE hi)).2.2
  have one (i : I) (hi : i ∈ F) : f.k i = 1 ∧ exceptional f i := by
    have p := sF hi
    change i ∈ Finset.univ.filter (fun j => f.k j = 1 ∧ exceptional f j) at p
    exact (Finset.mem_filter.mp p).2
  have three_mem (i : I) (hi : i ∈ B) : f.k i = 3 := (Finset.mem_filter.mp (sB hi)).2
  have bex (i : I) (hi : i ∈ B) : exceptional f i := order_three_exceptional f i (three_mem i hi)
  have ef : Disjoint E F := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (2 : ℕ) ≠ 1) ((two i e).symm.trans (one i h).1)
  have eb : Disjoint E B := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (2 : ℕ) ≠ 3) ((two i e).symm.trans (three_mem i h))
  have fb : Disjoint F B := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (1 : ℕ) ≠ 3) ((one i e).1.symm.trans (three_mem i h))
  let tails := E ∪ F
  have tex (i : I) (hi : i ∈ tails) : exceptional f i :=
    (Finset.mem_union.mp hi).elim (eex i) (fun h => (one i h).2)
  choose tail tdegree tlead tform twitness using fun i : tails => ordinate_alternative f i.1 (tex i.1 i.2)
  let Tfun (i : I) : Polynomial K[X] := if h : i ∈ tails then tail ⟨i, h⟩ else 1
  have lookup (i : I) (h : i ∈ tails) : Tfun i = tail ⟨i, h⟩ := dite_eq_left h
  have tn (i : I) (hi : i ∈ tails) : Tfun i ≠ 0 := by
    rw [lookup i hi]; apply Polynomial.leadingCoeff_ne_zero.mp
    rw [tlead ⟨i, hi⟩]; exact leading_ne f i (tex i hi)
  have tb (i : I) (hi : i ∈ tails) : InBox (Tfun i) (B6410GroupedAlphabet.degreeCap E i) (106 * 1) := by
    rw [lookup i hi]
    refine ⟨?_, tail_seed_cap f i Hcap (tex i hi) _ (tform ⟨i, hi⟩)⟩
    by_cases e : i ∈ E
    · simpa [B6410GroupedAlphabet.degreeCap, e, two i e] using tdegree ⟨i, hi⟩
    · have ff : i ∈ F := (Finset.mem_union.mp hi).resolve_left e
      simpa [B6410GroupedAlphabet.degreeCap, e, (one i ff).1] using tdegree ⟨i, hi⟩
  have seedRoom : 1 * B6410GroupedAlphabet.dG ≤ B6410GroupedAlphabet.seedG 1 := by decide
  have width (i : I) (_ : i ∈ tails) : B6410GroupedAlphabet.degreeCap E i * B6410GroupedAlphabet.tailDepth E i ≤ B6410GroupedAlphabet.dG := by
    unfold B6410GroupedAlphabet.degreeCap B6410GroupedAlphabet.tailDepth; split_ifs <;> decide
  have heightRoom (i : I) (_ : i ∈ tails) : 106 * 1 * B6410GroupedAlphabet.tailDepth E i ≤ B6410GroupedAlphabet.seedG 1 := by
    unfold B6410GroupedAlphabet.tailDepth; split_ifs <;> decide +kernel
  have fee := B6410GroupedAlphabet.dimension BinaryLargeGap.index_card 1 (Or.inl rfl) E F B ef eb fb half cF charge
  obtain ⟨G, Gn, Gd, Gz, Gspace, _, Gord, Gjet⟩ :=
    B6407GroupedTail.interpolate BinaryIRSProfile.domain (linePow u (fun _ => 0) 1)
      (B6407HybridP64.linePow_natDegree_le _ _ _) (B6410GroupedAlphabet.primary E F B) tails Tfun
      (B6410GroupedAlphabet.degreeCap E) (B6410GroupedAlphabet.tailDepth E) tn tb
      (by decide : 1048575 * B6410GroupedAlphabet.dG ≤ B6410GroupedAlphabet.WG) seedRoom width heightRoom fee
  let sites := tails ∪ B
  let Ebad := sites.biUnion fun i => (leading f i).roots.toFinset
  have hEbad : Ebad.card ≤ 90002 * (106 * 1) := by
    calc Ebad.card
        ≤ ∑ i ∈ sites, (leading f i).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ sites, (106 * 1) := by
          apply Finset.sum_le_sum; intro i hi
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (leading_seed_cap f Hcap i))
      _ = sites.card * (106 * 1) := by simp
      _ ≤ 90002 * (106 * 1) := Nat.mul_le_mul_right _
          ((Finset.card_union_le tails B).trans ((Nat.add_le_add_right (Finset.card_union_le E F) _).trans
            (by rcases charge with h | ⟨he, hh, hb⟩ <;> omega)))
  have hroom : Ebad.card + B6410GroupedAlphabet.seedG 1 < Fintype.card K := by
    rw [BF64.card_ext3]
    exact (Nat.add_le_add_right hEbad _).trans_lt (by norm_num)
  have tailLoad : 1100 * 45001 ≤ (∑ i ∈ tails, B6410GroupedAlphabet.tailDepth E i) + 3300 * B.card := by
    change 1100 * 45001 ≤ (∑ i ∈ E ∪ F, B6410GroupedAlphabet.tailDepth E i) + 3300 * B.card
    rw [Finset.sum_union ef]
    have ee : (∑ i ∈ E, B6410GroupedAlphabet.tailDepth E i) = 1100 * E.card := by
      rw [show 1100 * E.card = ∑ _i ∈ E, 1100 by simp [nsmul_eq_mul, Nat.mul_comm]]
      exact Finset.sum_congr rfl fun i h => by simp [B6410GroupedAlphabet.tailDepth, h]
    have ff : (∑ i ∈ F, B6410GroupedAlphabet.tailDepth E i) = 550 * F.card := by
      rw [show 550 * F.card = ∑ _i ∈ F, 550 by simp [nsmul_eq_mul, Nat.mul_comm]]
      apply Finset.sum_congr rfl; intro i hi
      have n : i ∉ E := fun h => Finset.disjoint_left.mp ef h hi
      simp [B6410GroupedAlphabet.tailDepth, n]
    rw [ee, ff]
    rcases charge with h | ⟨he, hh, hb⟩ <;> omega
  have hvan : ∀ z ∉ Ebad, ∀ P ∈ S, triEval G z P = 0 := by
    intro z hz P hP
    have safe (i : I) (hi : i ∈ sites) : (leading f i).eval z ≠ 0 := by
      intro h0
      have hex : exceptional f i := (Finset.mem_union.mp hi).elim (tex i) (bex i)
      exact hz (Finset.mem_biUnion.mpr ⟨i, hi,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (leading_ne f i hex)).mpr h0)⟩)
    have vanz : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, evalZContact_cLiftZ]; exact roots P hP
    have on (i : I) (hi : i ∈ fits u P) :
        P.eval (BinaryIRSProfile.domain i) = (linePow u (fun _ => 0) 1 i).eval z := by
      rw [eval_linePow]; simpa using (Finset.mem_filter.mp hi).2
    have bfit : B ⊆ fits u P := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using order_three_fits f i (three_mem i hi) z (safe i (Finset.mem_union_right _ hi)) P vanz
    have miss (i : I) (hi : i ∈ tails) (no : i ∉ fits u P) :
        ((Tfun i).map (evalRingHom z)).eval (P.eval (BinaryIRSProfile.domain i) - (linePow u (fun _ => 0) 1 i).eval z) = 0 := by
      rw [lookup i hi, eval_linePow]
      rcases (twitness ⟨i, hi⟩ z (safe i (Finset.mem_union_left _ hi))).2 P vanz with matchFit | bad
      · exact False.elim (no (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using matchFit⟩))
      · exact bad
    have load : B6410GroupedAlphabet.WG < B6410GroupedAlphabet.mG * (fits u P).card +
        (∑ i ∈ tails, B6410GroupedAlphabet.tailDepth E i) + 3300 * B.card := by
      rw [add_assoc]
      exact (by decide : B6410GroupedAlphabet.WG < B6410GroupedAlphabet.mG * A + 1100 * 45001).trans_le
        (Nat.add_le_add (Nat.mul_le_mul_left B6410GroupedAlphabet.mG (many P hP)) tailLoad)
    exact B6407GroupedTail.capture BinaryIRSProfile.domain (linePow u (fun _ => 0) 1) G z P
      B6410GroupedAlphabet.mG 3300 B6410GroupedAlphabet.WG (fits u P) tails B bfit Tfun
      (B6410GroupedAlphabet.tailDepth E) on Gord Gjet miss (Gspace z P (deg P hP)) load
  exact (B6402ScalarEquation.count G Gn (B6410GroupedAlphabet.seedG 1) Gz Ebad hroom S hvan).trans Gd

private lemma syzygy_prop_of_minor_ne_zero' {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    {P1 C1 B1 P2 C2 B2 p1 c1 b1 p2 c2 b2 : R}
    (h11 : p1 * P1 + c1 * C1 + b1 * B1 = 0) (h12 : p1 * P2 + c1 * C2 + b1 * B2 = 0)
    (h21 : p2 * P1 + c2 * C1 + b2 * B1 = 0) (h22 : p2 * P2 + c2 * C2 + b2 * B2 = 0)
    (hΔ : C1 * B2 + C2 * B1 ≠ 0) :
    p1 * c2 = p2 * c1 ∧ p1 * b2 = p2 * b1 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  have hc1 : c1 * (C1 * B2 + C2 * B1) = p1 * (P1 * B2 + P2 * B1) := by
    linear_combination B2 * h11 + B1 * h12 - (p1 * (P1 * B2 + P2 * B1) + b1 * B1 * B2) * h2
  have hc2 : c2 * (C1 * B2 + C2 * B1) = p2 * (P1 * B2 + P2 * B1) := by
    linear_combination B2 * h21 + B1 * h22 - (p2 * (P1 * B2 + P2 * B1) + b2 * B1 * B2) * h2
  have hb1 : b1 * (C1 * B2 + C2 * B1) = p1 * (P1 * C2 + P2 * C1) := by
    linear_combination C2 * h11 + C1 * h12 - (p1 * (P1 * C2 + P2 * C1) + c1 * C1 * C2) * h2
  have hb2 : b2 * (C1 * B2 + C2 * B1) = p2 * (P1 * C2 + P2 * C1) := by
    linear_combination C2 * h21 + C1 * h22 - (p2 * (P1 * C2 + P2 * C1) + c2 * C1 * C2) * h2
  constructor
  · apply mul_right_cancel₀ hΔ
    calc p1 * c2 * (C1 * B2 + C2 * B1) = p1 * (c2 * (C1 * B2 + C2 * B1)) := by ring
      _ = p1 * (p2 * (P1 * B2 + P2 * B1)) := by rw [hc2]
      _ = p2 * (p1 * (P1 * B2 + P2 * B1)) := by ring
      _ = p2 * (c1 * (C1 * B2 + C2 * B1)) := by rw [← hc1]
      _ = p2 * c1 * (C1 * B2 + C2 * B1) := by ring
  · apply mul_right_cancel₀ hΔ
    calc p1 * b2 * (C1 * B2 + C2 * B1) = p1 * (b2 * (C1 * B2 + C2 * B1)) := by ring
      _ = p1 * (p2 * (P1 * C2 + P2 * C1)) := by rw [hb2]
      _ = p2 * (p1 * (P1 * C2 + P2 * C1)) := by ring
      _ = p2 * (b1 * (C1 * B2 + C2 * B1)) := by rw [← hb1]
      _ = p2 * b1 * (C1 * B2 + C2 * B1) := by ring

private lemma char2_det3_cofactor_syzygy' {R : Type*} [CommRing R] [CharP R 2]
    (P0 P1 P2 C0 C1 C2 B0 B1 B2 : R)
    (hdet : P0 * C1 * B2 + C0 * B1 * P2 + B0 * P1 * C2 + P2 * C1 * B0 + C2 * B1 * P0 + B2 * P1 * C0 = 0) :
    let P : Fin 3 → R := ![P0, P1, P2]
    let C : Fin 3 → R := ![C0, C1, C2]
    let B : Fin 3 → R := ![B0, B1, B2]
    ∀ r1 r2 j : Fin 3,
      (C r1 * B r2 + C r2 * B r1) * P j +
      (P r1 * B r2 + P r2 * B r1) * C j +
      (P r1 * C r2 + P r2 * C r1) * B j = 0 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  intro P C B r1 r2 j
  by_cases h12 : r1 = r2
  · subst h12; simp only [CharTwo.add_self_eq_zero, zero_mul]
  · by_cases hj1 : j = r1
    · rw [hj1]; linear_combination (P r1 * C r1 * B r2 + P r1 * C r2 * B r1 + P r2 * C r1 * B r1) * h2
    · by_cases hj2 : j = r2
      · rw [hj2]; linear_combination (P r2 * C r1 * B r2 + P r2 * C r2 * B r1 + P r1 * C r2 * B r2) * h2
      · fin_cases r1 <;> fin_cases r2 <;> fin_cases j <;>
          try (exfalso; first | exact h12 rfl | exact hj1 rfl | exact hj2 rfl)
        all_goals (dsimp [P, C, B]; linear_combination hdet)

private lemma char2_det3_eq_sum' {R : Type*} [CommRing R] [CharP R 2] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det =
      M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 +
      M 2 0 * M 1 1 * M 0 2 + M 2 1 * M 1 2 * M 0 0 + M 2 2 * M 1 0 * M 0 1 := by
  rw [Matrix.det_fin_three]
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination -(M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 + M 0 2 * M 1 1 * M 2 0) * h2

private theorem native_minor_exists' (D : KerD45Data)
    (load : 2 * D.W_F - 6 * wY + 2 < ∑ i ∈ D.Az, 2 * D.k i) :
    ∃ j : Fin 3, D.Cj j * D.Bj 2 + D.Cj 2 * D.Bj j ≠ 0 := by
  by_contra! h
  have h2ne : D.Bj 2 ≠ 0 ∨ D.Cj 2 ≠ 0 := by
    by_contra! hall; apply D.g2_ne_zero; unfold KerD45Data.gj
    rw [hall.1, hall.2, Polynomial.zero_comp, mul_zero, add_zero]
  let g := EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
  have hg_ne : g ≠ 0 := fun hz => h2ne.elim (fun x => x (EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
    (fun x => x (EuclideanDomain.gcd_eq_zero_iff.mp hz).2)
  obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_left (D.Bj 2) (D.Cj 2)
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right (D.Bj 2) (D.Cj 2)
  have ne : c ≠ 0 ∨ b ≠ 0 := by
    rcases h2ne with hB | hC
    · left; intro z; exact hB (by rw [hc, z, mul_zero])
    · right; intro z; exact hC (by rw [hb, z, mul_zero])
  have cop : ∀ d : K[X], d ∣ c → d ∣ b → IsUnit d := by
    intro d dc db
    have d1 : g * d ∣ D.Bj 2 := by rw [hc]; exact mul_dvd_mul_left g dc
    have d2 : g * d ∣ D.Cj 2 := by rw [hb]; exact mul_dvd_mul_left g db
    obtain ⟨v, hv⟩ := EuclideanDomain.dvd_gcd d1 d2
    exact isUnit_iff_exists_inv.mpr ⟨v, mul_left_cancel₀ hg_ne (by
      calc g * (d * v) = g * d * v := by ring
        _ = g := hv.symm
        _ = g * 1 := (mul_one g).symm)⟩
  have syz : ∀ j : Fin 3, c * D.Cj j + b * D.Bj j = 0 := by
    intro j; apply mul_left_cancel₀ hg_ne; rw [mul_zero]
    calc _ = (g * c) * D.Cj j + (g * b) * D.Bj j := by ring
      _ = D.Cj j * D.Bj 2 + D.Cj 2 * D.Bj j := by rw [← hc, ← hb]; ring
      _ = 0 := h j
  exact B6407QuarticPencil.zero_first_impossible D load ne cop syz

private theorem escape_equation_of_large {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (seed : wYZ q f.F ≤ 1902) (upper : f.WF < 5872020)
    (S : Finset K) (hSbig : 5706 < S.card) (P : K → K[X]) (Az : K → Finset I)
    (d : ∀ z ∈ S, NativeAt f z (P z) (Az z))
    (detLoad : 3 * f.WF - 8 * wY + 1 < 2 * (∑ i : I, KerD45Data.detOrd (f.k i)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 22000) :
    ∃ (Q : BiPoly (Polynomial K)) (E₀ : Finset K),
      Q ≠ 0 ∧ Q.natDegree ≤ 1 ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 3804) ∧
      E₀.card ≤ 3804 ∧
      ∀ z (hz : z ∈ S), z ∉ E₀ → EscapeUZero (d z hz).D → triEval Q z (P z) = 0 := by
  classical
  let MZ : Matrix (Fin 3) (Fin 3) (K[X][X]) := Matrix.of fun j c =>
    match c with
    | ⟨0, _⟩ => PjZ f.fc j
    | ⟨1, _⟩ => CjZ f.fc j
    | ⟨2, _⟩ => BjZ f.fc j
  have cc : ∀ e : KerDIdx wY f.WF 1, (f.fc e).natDegree ≤ 1902 := by
    intro e
    by_cases nz : f.fc e = 0
    · simp [nz]
    have h := coord_wYZ_le_of_wYZ_ne (by decide : 0 < wY) f.fc
      (show wYZ q (∑ e, cC (f.fc e) * kerDBasisPoly e.1) ≤ 1902 by rw [← f.eq]; exact seed) e nz
    omega
  have pmap (z : K) (hz : z ∈ S) (j : Fin 3) := map_PjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have cmap (z : K) (hz : z ∈ S) (j : Fin 3) := map_CjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have bmap (z : K) (hz : z ∈ S) (j : Fin 3) := map_BjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have mmap (z : K) (hz : z ∈ S) : MZ.det.map (evalRingHom z) = (d z hz).D.detM := by
    rw [← Polynomial.coe_mapRingHom, RingHom.map_det (mapRingHom (evalRingHom z)) MZ]
    unfold KerD45Data.detM KerD45Data.coeffMat
    congr 1; apply Matrix.ext; intro i j
    fin_cases j
    · exact pmap z hz i
    · exact cmap z hz i
    · exact bmap z hz i
  have allDet (z : K) (hz : z ∈ S) : (d z hz).D.detM = 0 := by
    apply B6407QuarticPencil.det_excess; rwa [(d z hz).weight, (d z hz).orders]
  have detZ : MZ.det = 0 := by
    by_contra det
    have cap (a : ℕ) : (MZ.det.coeff a).natDegree ≤ 3 * 1902 := by
      rw [Matrix.det_apply, finsetSum_coeff]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
      dsimp only [Function.comp_apply]
      have sm (v : ℤˣ) (p : K[X][X]) : ((v • p).coeff a).natDegree ≤ (p.coeff a).natDegree := by
        rw [Units.smul_def]; rcases Int.units_eq_one_or v with rfl | rfl <;> simp
      refine (sm _ _).trans ?_
      refine (degZ_prod_poly_le Finset.univ (fun i => MZ (σ i) i) 1902 (fun i _ b => ?_) a).trans (by simp)
      dsimp only [MZ, Matrix.of_apply]
      fin_cases i
      · exact degZ_PjZ_le f.fc cc _ b
      · exact degZ_CjZ_le f.fc cc _ b
      · exact degZ_BjZ_le f.fc cc _ b
    have cnt := card_evalZ_poly_eq_zero_le MZ.det det cap S
    have same : (S.filter fun z => MZ.det.map (evalRingHom z) = 0) = S := by
      ext z; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hz; exact (mmap z hz).trans (allDet z hz)
    rw [same] at cnt; omega
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have rep : 2 * (d z₀ hz₀).D.W_F - 6 * wY + 2 < ∑ i ∈ (d z₀ hz₀).D.Az, 2 * (d z₀ hz₀).D.k i := by
    apply fit_load_of_low_gap
    · rw [(d z₀ hz₀).weight]; exact upper
    · rw [(d z₀ hz₀).weight, (d z₀ hz₀).orders, (d z₀ hz₀).fitSet]; exact gap z₀ hz₀
  obtain ⟨r₁, minor⟩ := native_minor_exists' (d z₀ hz₀).D rep
  let pZ := CjZ f.fc r₁ * BjZ f.fc 2 + CjZ f.fc 2 * BjZ f.fc r₁
  let cZ := PjZ f.fc r₁ * BjZ f.fc 2 + PjZ f.fc 2 * BjZ f.fc r₁
  let bZ := PjZ f.fc r₁ * CjZ f.fc 2 + PjZ f.fc 2 * CjZ f.fc r₁
  have map_p (z : K) (hz : z ∈ S) : pZ.map (evalRingHom z) =
      (d z hz).D.Cj r₁ * (d z hz).D.Bj 2 + (d z hz).D.Cj 2 * (d z hz).D.Bj r₁ := by
    simp only [pZ, Polynomial.map_add, Polynomial.map_mul, cmap z hz, bmap z hz]
  have pn : pZ ≠ 0 := fun z => by
    have e := map_p z₀ hz₀; rw [z, Polynomial.map_zero] at e; exact minor e.symm
  have pb (i : ℕ) : (pZ.coeff i).natDegree ≤ 2 * 1902 := by
    unfold pZ; rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_CjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_CjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
  have cb (i : ℕ) : (cZ.coeff i).natDegree ≤ 2 * 1902 := by
    unfold cZ; rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
  have bb (i : ℕ) : (bZ.coeff i).natDegree ≤ 2 * 1902 := by
    unfold bZ; rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_CjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_CjZ_le f.fc cc r₁) i))
  have syz (j : Fin 3) : pZ * PjZ f.fc j + cZ * CjZ f.fc j + bZ * BjZ f.fc j = 0 := by
    have sum := char2_det3_eq_sum' MZ; rw [detZ] at sum
    have h := char2_det3_cofactor_syzygy'
      (PjZ f.fc 0) (PjZ f.fc 1) (PjZ f.fc 2)
      (CjZ f.fc 0) (CjZ f.fc 1) (CjZ f.fc 2)
      (BjZ f.fc 0) (BjZ f.fc 1) (BjZ f.fc 2) (by simpa [MZ] using sum.symm) r₁ 2
    have pe (i : Fin 3) : (![PjZ f.fc 0, PjZ f.fc 1, PjZ f.fc 2] : Fin 3 → _) i = PjZ f.fc i := by fin_cases i <;> rfl
    have ce (i : Fin 3) : (![CjZ f.fc 0, CjZ f.fc 1, CjZ f.fc 2] : Fin 3 → _) i = CjZ f.fc i := by fin_cases i <;> rfl
    have be (i : Fin 3) : (![BjZ f.fc 0, BjZ f.fc 1, BjZ f.fc 2] : Fin 3 → _) i = BjZ f.fc i := by fin_cases i <;> rfl
    simpa [pZ, cZ, bZ, pe, ce, be] using h j
  let Q := makeEscapeUZ pZ cZ bZ
  let E₀ := S.filter fun z => pZ.map (evalRingHom z) = 0
  have ep : E₀.card ≤ 3804 := card_evalZ_poly_eq_zero_le pZ pn pb S
  refine ⟨Q, E₀, makeEscapeUZ_ne_zero pn, makeEscapeUZ_natDegree_le pZ cZ bZ,
    makeEscapeUZ_degZ_le pb cb bb, ep, ?_⟩
  intro z hz out es
  obtain ⟨p, c, b, pne, _, s, zero⟩ := es
  have pzn : pZ.map (evalRingHom z) ≠ 0 := fun h => out (Finset.mem_filter.mpr ⟨hz, h⟩)
  change triEval (makeEscapeUZ pZ cZ bZ) z (P z) = 0
  rw [triEval_makeEscapeUZ]
  have ms (j : Fin 3) : pZ.map (evalRingHom z) * (d z hz).D.Pj j +
      cZ.map (evalRingHom z) * (d z hz).D.Cj j + bZ.map (evalRingHom z) * (d z hz).D.Bj j = 0 := by
    have h := congrArg (Polynomial.map (evalRingHom z)) (syz j)
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_zero, pmap z hz, cmap z hz, bmap z hz] using h
  have ⟨cp, bp⟩ := syzygy_prop_of_minor_ne_zero' (ms r₁) (ms 2) (s r₁) (s 2) (by rwa [map_p z hz] at pzn)
  have n : p.comp (X ^ 2) ≠ 0 := fun e => pne ((comp_X_sq_eq_zero_iff _).mp e)
  apply mul_left_cancel₀ n; rw [mul_zero]
  have c2 : (pZ.map (evalRingHom z)).comp (X ^ 2) * c.comp (X ^ 2) =
      p.comp (X ^ 2) * (cZ.map (evalRingHom z)).comp (X ^ 2) := by rw [← mul_comp, ← mul_comp, cp]
  have b2 : (pZ.map (evalRingHom z)).comp (X ^ 2) * b.comp (X ^ 2) =
      p.comp (X ^ 2) * (bZ.map (evalRingHom z)).comp (X ^ 2) := by rw [← mul_comp, ← mul_comp, bp]
  have e : p.comp (X ^ 2) * P z + b.comp (X ^ 2) + X * c.comp (X ^ 2) = 0 := by
    rw [← (d z hz).message]; exact zero
  linear_combination (pZ.map (evalRingHom z)).comp (X ^ 2) * e - b2 - X * c2

theorem scalar_order_three_fits {u : I → K} {F₀ : ContactPoly K} (f : Model u (fun _ => 0) 1)
    (lift : f.F = cLiftZ F₀) (i : I) (h3 : f.k i = 3)
    (P : K[X]) (root : evalContact F₀ P = 0) : P.eval (BinaryIRSProfile.domain i) = u i := by
  have hex : exceptional f i := order_three_exceptional f i h3
  have hne : leading f i ≠ 0 := leading_ne f i hex
  have hdeg : (leading f i).natDegree ≤ 106 * 1 :=
    leading_seed_cap f ((scalar_mixed_le_five f lift).trans (by decide)) i
  have hlt : (leading f i).roots.toFinset.card < Fintype.card K := by
    rw [BF64.card_ext3]
    exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)).trans_lt (by norm_num)
  obtain ⟨z, hz⟩ : ∃ z : K, z ∉ (leading f i).roots.toFinset := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (show (Finset.univ : Finset K) ⊆ (leading f i).roots.toFinset from fun x _ => hall x)
    rw [Finset.card_univ] at this; omega
  have hsafe : (leading f i).eval z ≠ 0 := fun h0 =>
    hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0))
  have hvan : evalContact (evalZContact f.F z) P = 0 := by rw [lift, evalZContact_cLiftZ]; exact root
  simpa using order_three_fits f i h3 z hsafe P hvan

def LowFits6410 (u : I → K) (P : K[X]) : Prop := (fits u P).card < 1483000

private theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner (i : α) : ∑ j ∈ s, (f i - f j) ^ 2 =
      (s.card : ℤ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
    have h1 (j : α) : (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℤ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    rw [show (∑ x ∈ s, 2 * f x) = 2 * ∑ x ∈ s, f x by rw [← Finset.mul_sum]]
    ring
  linarith

theorem high_list_johnson (u : I → K) (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY) (many : ∀ P ∈ S, 1483000 ≤ (fits u P).card) :
    S.card ≤ 3402 := by
  classical
  by_cases h0 : S.card = 0
  · omega
  have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero h0
  let m (i : I) : ℕ := (S.filter fun P => P.eval (BinaryIRSProfile.domain i) = u i).card
  have hsum_m : ∑ i : I, m i = ∑ P ∈ S, (fits u P).card := by
    simp only [m, fits, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hT_ge : 1483000 * S.card ≤ ∑ i : I, m i := by
    rw [hsum_m]
    calc 1483000 * S.card = ∑ _P ∈ S, 1483000 := by simp [Nat.mul_comm]
      _ ≤ ∑ P ∈ S, (fits u P).card := Finset.sum_le_sum many
  have hpair_each (P Q : K[X]) (hP : P ∈ S) (hQ : Q ∈ S) (hne : P ≠ Q) :
      (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i ∧
        Q.eval (BinaryIRSProfile.domain i) = u i).card ≤ wY := by
    have hDne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hDdeg : (P - Q).natDegree ≤ wY :=
      (Polynomial.natDegree_sub_le P Q).trans (max_le (deg P hP) (deg Q hQ))
    let F := Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i ∧
      Q.eval (BinaryIRSProfile.domain i) = u i
    have himg : F.image BinaryIRSProfile.domain ⊆ (P - Q).roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have ⟨hp, hq⟩ := (Finset.mem_filter.mp hi).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hDne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hp, hq, sub_self]
    calc F.card = (F.image BinaryIRSProfile.domain).card :=
          (Finset.card_image_of_injective F BinaryIRSProfile.domain.injective).symm
      _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card himg
      _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P - Q).natDegree := Polynomial.card_roots' _
      _ ≤ wY := hDdeg
  have hpair_sum : ∑ i : I, m i * (m i - 1) ≤ S.card * (S.card - 1) * wY := by
    let offDiag := S.offDiag
    have h1 (i : I) : m i * (m i - 1) =
        (offDiag.filter fun pq => pq.1.eval (BinaryIRSProfile.domain i) = u i ∧
          pq.2.eval (BinaryIRSProfile.domain i) = u i).card := by
      let Fi := S.filter fun P => P.eval (BinaryIRSProfile.domain i) = u i
      have hcard : Fi.offDiag.card = m i * m i - m i := Finset.offDiag_card (s := Fi)
      have heq : Fi.offDiag = offDiag.filter fun pq =>
          pq.1.eval (BinaryIRSProfile.domain i) = u i ∧ pq.2.eval (BinaryIRSProfile.domain i) = u i := by
        ext ⟨P, Q⟩
        simp only [Fi, offDiag, Finset.mem_offDiag, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hP, hp⟩, ⟨hQ, hq⟩, hne⟩; exact ⟨⟨hP, hQ, hne⟩, hp, hq⟩
        · rintro ⟨⟨hP, hQ, hne⟩, hp, hq⟩; exact ⟨⟨hP, hp⟩, ⟨hQ, hq⟩, hne⟩
      rw [← heq, hcard, Nat.mul_sub_one]
    simp_rw [h1]
    have hswap : (∑ i : I, (offDiag.filter fun pq =>
          pq.1.eval (BinaryIRSProfile.domain i) = u i ∧ pq.2.eval (BinaryIRSProfile.domain i) = u i).card) =
        ∑ pq ∈ offDiag, (Finset.univ.filter fun i : I =>
          pq.1.eval (BinaryIRSProfile.domain i) = u i ∧ pq.2.eval (BinaryIRSProfile.domain i) = u i).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hswap]
    calc ∑ pq ∈ offDiag, (Finset.univ.filter fun i : I =>
            pq.1.eval (BinaryIRSProfile.domain i) = u i ∧ pq.2.eval (BinaryIRSProfile.domain i) = u i).card
        ≤ ∑ _pq ∈ offDiag, wY := Finset.sum_le_sum fun pq hpq => by
          obtain ⟨h1', h2', hne⟩ := Finset.mem_offDiag.mp hpq
          exact hpair_each pq.1 pq.2 h1' h2' hne
      _ = offDiag.card * wY := by simp
      _ = S.card * (S.card - 1) * wY := by rw [Finset.offDiag_card (s := S), Nat.mul_sub_one]
  have hCS : ((∑ i : I, (m i : ℤ)) ^ 2) ≤ (Fintype.card I : ℤ) * ∑ i : I, (m i : ℤ) ^ 2 := by
    simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (Finset.univ : Finset I) (fun i => (m i : ℤ))
  have hsq (i : I) : (m i : ℤ) ^ 2 = ((m i * (m i - 1) : ℕ) : ℤ) + (m i : ℤ) := by
    cases hmi : m i with
    | zero => simp
    | succ k => push_cast; ring
  have hsum_sq : ∑ i : I, (m i : ℤ) ^ 2 =
      ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) + (∑ i : I, (m i : ℤ)) := by
    simp_rw [hsq, Finset.sum_add_distrib, Nat.cast_sum]
  rw [hsum_sq, BinaryIRSProfile.card_index] at hCS
  let T : ℤ := ∑ i : I, (m i : ℤ)
  let L : ℤ := (S.card : ℤ)
  have hCS' : T ^ 2 ≤ 2097152 * (((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) + T) := by
    simpa only [T, Nat.cast_ofNat] using hCS
  have hT_geZ : 1483000 * L ≤ T := by
    have h1 : ((1483000 * S.card : ℕ) : ℤ) ≤ ((∑ i : I, m i : ℕ) : ℤ) := by exact_mod_cast hT_ge
    simpa only [T, L, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using h1
  have hpairZ : ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) ≤ L * (L - 1) * 1048575 := by
    have h1 : ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) ≤ ((S.card * (S.card - 1) * wY : ℕ) : ℤ) := by
      exact_mod_cast hpair_sum
    have hsub : ((S.card - 1 : ℕ) : ℤ) = L - 1 := by dsimp [L]; omega
    have h2 : ((S.card * (S.card - 1) * wY : ℕ) : ℤ) = L * (L - 1) * 1048575 := by
      push_cast [wY]; rw [hsub]
    exact h1.trans_eq h2
  have hLZ : 1 ≤ L := by dsimp [L]; exact_mod_cast hS1
  have hmono : (1483000 * L) ^ 2 - 2097152 * (1483000 * L) ≤ T ^ 2 - 2097152 * T := by
    have hdiff : T ^ 2 - 2097152 * T - ((1483000 * L) ^ 2 - 2097152 * (1483000 * L)) =
        (T - 1483000 * L) * (T + 1483000 * L - 2097152) := by ring
    have hpos1 : 0 ≤ T - 1483000 * L := by linarith only [hT_geZ]
    have hpos2 : 0 ≤ T + 1483000 * L - 2097152 := by linarith only [hT_geZ, hLZ]
    nlinarith only [hdiff, hpos1, hpos2]
  have hquad : (1483000 * L) ^ 2 - 2097152 * (1483000 * L) ≤ 2097152 * (L * (L - 1) * 1048575) := by
    linarith only [hCS', hpairZ, hmono]
  have hfin : L ≤ 3402 := by nlinarith only [hquad, hLZ]
  dsimp [L] at hfin
  exact_mod_cast hfin

theorem strict_scalar_6410 :
    B6407Density.StrictScalarOnAt 5_000_000_000_000 LowFits6410 := by
  classical
  intro u F₀ f lift lo hiRat res S deg many roots gap dense shell
  by_cases profile : f.WF = 5504986 ∧ ∀ i, f.k i = 2
  · rw [B6407UniformFamily.scalar_empty_at_weight F₀ f lift profile.2 profile.1 res S deg many roots,
      Finset.card_empty]; omega
  by_cases spatial : B6407SpatialStationary.SpatialStationary f
  · rw [B6407SpatialStationary.spatial_scalar_empty u F₀ f lift lo hiRat res spatial S deg many roots gap,
      Finset.card_empty]; omega
  by_cases bigCharge : 90002 ≤ B6410GroupedAlphabet.twiceCharge f
  · exact (grouped_alphabet_scalar_6410 f lift bigCharge S deg many roots).trans (by decide)
  have hcharge_lt : B6407LabelAlphabet.charge f < 45001 := by
    unfold B6407LabelAlphabet.charge
    unfold B6410GroupedAlphabet.twiceCharge at bigCharge
    omega
  have hi : f.WF < 5872020 := by
    have hwQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY]
    have hmul : (f.WF : ℚ) * 5 < 28 * (wY : ℚ) := by
      have := (div_lt_div_iff₀ hwQ (by norm_num : (0 : ℚ) < 5)).mp hiRat; linarith
    have hnat : f.WF * 5 < 28 * wY := by exact_mod_cast hmul
    have hw : wY = 1048575 := rfl; omega
  by_cases hhighW : 5540541 ≤ f.WF
  · have kcap (i : I) : f.k i ≤ 3 :=
      BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
    have hncap : (three f).card ≤ 15000 := by
      have h3 : (three f).card = (B6407LabelAlphabet.forced f).card := by unfold three B6407LabelAlphabet.forced; congr 1
      unfold B6410GroupedAlphabet.twiceCharge at bigCharge; omega
    have hforced (P : K[X]) (hP : P ∈ S) : three f ⊆ fits u P := by
      intro i hi3
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        scalar_order_three_fits f lift i (Finset.mem_filter.mp hi3).2 P (roots P hP)⟩
    have hht106 : mixed 1 f.F ≤ 106 * 1 := (scalar_mixed_le_five f lift).trans (by decide)
    exact (B6410HighWeight.scalar f lift kcap (B6410Band1b.mixed_lower f) hht106
      hncap hhighW hi.le S deg roots many hforced).trans (by decide)
  have hwf_cap : f.WF ≤ 5540540 := by omega
  have seed : wYZ 1 f.F ≤ 1902 := (scalar_wYZ_le_192 f lift).trans (by decide)
  have ht : mixed 1 f.F < 40 * 1 := (scalar_mixed_le_five f lift).trans_lt (by norm_num)
  have ht106 : mixed 1 f.F < 106 * 1 := ht.trans_le (by decide)
  have window : ResidualWindow f :=
    ⟨lo, hi, hwf_cap, seed, ht, profile, stationary_of_cLiftZ f lift, spatial, hcharge_lt⟩
  by_contra hbig
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 5_000_000_000_001 ≤ S.card by omega)
  let M : ℕ := 6_000_000_000_000_000_000
  have hroomK : T.card * M ≤ Fintype.card K := by rw [hTcard, BF64.card_ext3]; norm_num [M]
  obtain ⟨B, P_map, hBcard, hBconst⟩ := exists_disjoint_blocks T M hroomK
  let Sz : Finset K := T.biUnion B
  let Az : K → Finset I := fun z => fits u (P_map z)
  have hmemT (z : K) (hz : z ∈ Sz) : P_map z ∈ T := by
    obtain ⟨P, hP, hzB⟩ := Finset.mem_biUnion.mp hz; rwa [hBconst P hP z hzB]
  have hmemS (z : K) (hz : z ∈ Sz) : P_map z ∈ S := hTsub (hmemT z hz)
  have hpd (z : K) (hz : z ∈ Sz) : (P_map z).natDegree ≤ wY := deg _ (hmemS z hz)
  have hvan (z : K) (hz : z ∈ Sz) : evalContact (evalZContact f.F z) (P_map z) = 0 := by
    rw [lift, evalZContact_cLiftZ]; exact roots _ (hmemS z hz)
  have hpa (z : K) (hz : z ∈ Sz) : A ≤ (Az z).card := many _ (hmemS z hz)
  have hagree (z : K) (_ : z ∈ Sz) (i : I) :
      i ∈ Az z ↔ (P_map z).eval (BinaryIRSProfile.domain i) = u i + z ^ 1 * 0 := by simp [Az, fits]
  have hgapz (z : K) (hz : z ∈ Sz) : G_val f.WF f.k (Az z) < 22000 := gap _ (hmemS z hz)
  have hdensez (z : K) (hz : z ∈ Sz) : 2 * (f.WF : ℤ) - 6 * wY + 2 < B6407Density.density f.k (Az z) :=
    dense _ (hmemS z hz)
  have hlowfit (z : K) (hz : z ∈ Sz) : (Az z).card < 1483000 :=
    shell _ (hmemS z hz)
  obtain ⟨E_ret, hEret_card, hsupply⟩ :=
    retained_supply (Or.inl rfl) f lo hi.le seed ht106.le Sz P_map Az hpd hvan hpa hagree
  let B1 (P : K[X]) : Finset K := B P \ E_ret
  have hS1eq : T.biUnion B1 = Sz \ E_ret := by
    ext z; simp only [B1, Sz, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨P, hP, hzB, hzE⟩; exact ⟨⟨P, hP, hzB⟩, hzE⟩
    · rintro ⟨⟨P, hP, hzB⟩, hzE⟩; exact ⟨P, hP, hzB, hzE⟩
  let bud6410 : ℕ := 5_000_000_000_000_000_000 * 1 - 500_000_000 * 1
  have hB1size (P : K[X]) (hP : P ∈ T) : bud6410 < (B1 P).card := by
    have h1 : (B P).card ≤ (B1 P).card + E_ret.card := Finset.card_le_card_sdiff_add_card
    have h2 := hBcard P hP
    unfold bud6410 M at *; omega
  obtain ⟨P1, hP1⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨z1, hz1B1⟩ := Finset.card_pos.mp (by have := hB1size P1 hP1; omega : 0 < (B1 P1).card)
  have hz1S1 : z1 ∈ Sz \ E_ret := hS1eq ▸ Finset.mem_biUnion.mpr ⟨P1, hP1, hz1B1⟩
  have hz1Sz : z1 ∈ Sz := (Finset.mem_sdiff.mp hz1S1).1
  let d1 : NativeAt f z1 (P_map z1) (Az z1) := Classical.choice (hsupply z1 hz1S1)
  have low1 : LowRepresentative d1 :=
    make_low_representative window d1 (hlowfit z1 hz1Sz) (hgapz z1 hz1Sz) (hdensez z1 hz1Sz)
  rcases B6410SmallGate.strong_gates_or_payment_6410 (Or.inl rfl) f window (Sz \ E_ret) P_map Az
      hsupply (fun z hz => hgapz z (Finset.mem_sdiff.mp hz).1) z1 d1 low1 with paid | ⟨geometry, derivativeGate, plane6410⟩
  · rw [← hS1eq] at paid
    have hbudK : bud6410 < Fintype.card K := by rw [BF64.card_ext3]; unfold bud6410; norm_num
    have hbound := scalar_card_of_family_payment hbudK T B1 hB1size P_map
      (fun P hP z hz => hBconst P hP z (Finset.mem_sdiff.mp hz).1) Az paid
    unfold bud6410 at hbound; omega
  · let D (z : K) (hz : z ∈ Sz \ E_ret) := Classical.choice (hsupply z hz)
    have hS1big : 5706 < (Sz \ E_ret).card := by
      have hsub : B1 P1 ⊆ Sz \ E_ret := by rw [← hS1eq]; exact Finset.subset_biUnion_of_mem B1 hP1
      have := hB1size P1 hP1; have := Finset.card_le_card hsub; unfold bud6410 at *; omega
    obtain ⟨Q_esc, E₀, hQesc_ne, hQesc_deg, hQesc_H, hE0_card, hEsc_van⟩ :=
      escape_equation_of_large f seed hi (Sz \ E_ret) hS1big P_map Az D geometry.determinant
        (fun z hz => hgapz z (Finset.mem_sdiff.mp hz).1)
    obtain ⟨den, ED, red, hED_card, stays⟩ := stable_denominator_small f hwf_cap ht106
    obtain ⟨EJ, hEJ_card, cleanJet⟩ := B6407LowTangent.stable_lower_jets f ht106.le
    obtain ⟨EM, hEM_card, cleanMid⟩ := stable_middle f ht106.le
    let E_bad : Finset K := E_ret ∪ (ED ∪ (EJ ∪ (EM ∪ E₀)))
    have hEbad_card : E_bad.card ≤ 2_100_000_000 := by
      have h1 := (Finset.card_union_le E_ret _).trans
        (Nat.add_le_add_left ((Finset.card_union_le ED _).trans
          (Nat.add_le_add_left ((Finset.card_union_le EJ _).trans
            (Nat.add_le_add_left (Finset.card_union_le EM E₀) EJ.card)) ED.card)) E_ret.card)
      change E_bad.card ≤ _ at h1; omega
    let E₁ : Finset K := (Sz \ E_ret).filter fun z => triEval Q_esc z (P_map z) = 0
    let T_esc : Finset (K[X]) := T.filter fun P => 3804 < (B P ∩ E₁).card
    have hTesc_le : T_esc.card ≤ 1 := by
      have hsub : T_esc ⊆ T.filter fun P => ∃ Tz : Finset K, 3804 < Tz.card ∧ ∀ z ∈ Tz, triEval Q_esc z P = 0 := by
        intro P hP; obtain ⟨hPT, hcnt⟩ := Finset.mem_filter.mp hP
        refine Finset.mem_filter.mpr ⟨hPT, B P ∩ E₁, hcnt, ?_⟩
        intro z hz; rw [← hBconst P hPT z (Finset.mem_inter.mp hz).1]
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
      exact (Finset.card_le_card hsub).trans
        (scalar_card_of_single_Q Q_esc 1 3804 hQesc_ne hQesc_deg hQesc_H (by rw [BF64.card_ext3]; norm_num) T)
    let T' : Finset (K[X]) := T \ T_esc
    have hT'card : 5_000_000_000_000 ≤ T'.card := by
      have h1 := Finset.card_le_card_sdiff_add_card (s := T) (t := T_esc)
      change T.card ≤ T'.card + T_esc.card at h1; omega
    let U_P (P : K[X]) : Finset K := (B P \ E_bad) \ E₁
    let capJet : ℕ := 5_000_000_000_000_000_000 * 1 - 500_000_000 * 1 - escapeReserve 1 - denominatorReserve 1
    have hUP_size (P : K[X]) (hP : P ∈ T') : capJet < (U_P P).card := by
      have hPT : P ∈ T := (Finset.mem_sdiff.mp hP).1
      have hPnot : P ∉ T_esc := (Finset.mem_sdiff.mp hP).2
      have hE1le : (B P ∩ E₁).card ≤ 3804 := by
        by_contra hgt; push Not at hgt; exact hPnot (Finset.mem_filter.mpr ⟨hPT, hgt⟩)
      have hsubB : B P ⊆ U_P P ∪ (E_bad ∪ (B P ∩ E₁)) := by
        intro z hz
        by_cases h1 : z ∈ E_bad
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
        · by_cases h2 : z ∈ E₁
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz, h1⟩, h2⟩)
      have hc := (Finset.card_le_card hsubB).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      have hb := hBcard P hPT
      unfold capJet escapeReserve denominatorReserve M at *; omega
    let U : Finset K := T'.biUnion U_P
    have hU_sub_S1 : U ⊆ Sz \ E_ret := by
      intro z hz; obtain ⟨P, hP, hzU⟩ := Finset.mem_biUnion.mp hz
      have hPT : P ∈ T := (Finset.mem_sdiff.mp hP).1
      have hzB : z ∈ B P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).1
      have hzNotBad : z ∉ E_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hPT, hzB⟩, fun h => hzNotBad (Finset.mem_union_left _ h)⟩
    have hU_not_ED (z : K) (hz : z ∈ U) : z ∉ ED := by
      obtain ⟨P, _, hzU⟩ := Finset.mem_biUnion.mp hz
      have hzNotBad : z ∉ E_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
      exact fun h => hzNotBad (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have hU_not_EJ (z : K) (hz : z ∈ U) : z ∉ EJ := by
      obtain ⟨P, _, hzU⟩ := Finset.mem_biUnion.mp hz
      have hzNotBad : z ∉ E_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
      exact fun h => hzNotBad (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
    have hU_not_EM (z : K) (hz : z ∈ U) : z ∉ EM := by
      obtain ⟨P, _, hzU⟩ := Finset.mem_biUnion.mp hz
      have hzNotBad : z ∉ E_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
      exact fun h => hzNotBad (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))))
    have hU_not_E0 (z : K) (hz : z ∈ U) : z ∉ E₀ := by
      obtain ⟨P, _, hzU⟩ := Finset.mem_biUnion.mp hz
      have hzNotBad : z ∉ E_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
      exact fun h => hzNotBad (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))))
    have hU_not_E1 (z : K) (hz : z ∈ U) : z ∉ E₁ := by
      obtain ⟨P, _, hzU⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_sdiff.mp hzU).2
    obtain ⟨P2, hP2⟩ := Finset.card_pos.mp (by omega : 0 < T'.card)
    obtain ⟨z2, hz2U_P⟩ := Finset.card_pos.mp (by have := hUP_size P2 hP2; omega : 0 < (U_P P2).card)
    have hz2U : z2 ∈ U := Finset.mem_biUnion.mpr ⟨P2, hP2, hz2U_P⟩
    have hz2S1 : z2 ∈ Sz \ E_ret := hU_sub_S1 hz2U
    have hz2Sz : z2 ∈ Sz := (Finset.mem_sdiff.mp hz2S1).1
    let r := D z2 hz2S1
    have rLow := make_low_representative window r (hlowfit z2 hz2Sz) (hgapz z2 hz2Sz) (hdensez z2 hz2Sz)
    have dt : 3 * r.D.W_F - 8 * wY + 1 < 2 * (∑ i : I, KerD45Data.detOrd (r.D.k i)) := by
      rw [r.weight, r.orders]; exact geometry.determinant
    have ft : 2 * r.D.W_F - 6 * wY + 2 < ∑ i ∈ r.D.Az, 2 * r.D.k i :=
      fit_load_of_low_gap r.D (r.weight.symm ▸ window.upper)
        (by rw [r.weight, r.orders, r.fitSet]; exact hgapz z2 hz2Sz)
    have hnoEsc : ¬EscapeUZero r.D := fun hEsc =>
      hU_not_E1 z2 hz2U (Finset.mem_filter.mpr ⟨hz2S1, hEsc_van z2 hz2S1 (hU_not_E0 z2 hz2U) hEsc⟩)
    obtain ⟨s⟩ := (native_plane_or_escape r.D dt ft).resolve_left hnoEsc
    have cap (i : I) : f.k i ≤ 3 := r.orders ▸ rLow.orderCap i
    have cs := B6407GateOrdinary.same_counts r cap
    have ft₄ : 7 * r.D.W_F + 2097152 + 8 < 8 * (r.D.n2 + r.D.n3) + 23 * wY := by
      rw [r.weight, cs.2.2.1, cs.2.2.2]; exact geometry.fourth
    obtain ⟨R, T_nf, normal⟩ := B6407NativePlace.native_fourth_normal_form_of_profile s ft₄
    have affineLoad : r.D.W_F + 1 - 5 * wY + 2 * (r.D.n0 + r.D.n1) < 433774 := by
      rw [r.weight, cs.1, cs.2.1]; have pl := geometry.plane; norm_num [wY]; omega
    have paidU : FamilyPayment u (fun _ => 0) 1 U P_map Az capJet :=
      B6407NativeLabelAssembly.native_jet_pricing (Or.inl rfl) f window geometry derivativeGate plane6410
        U P_map Az (fun z hz => hsupply z (hU_sub_S1 hz))
        (fun z hz => hgapz z (Finset.mem_sdiff.mp (hU_sub_S1 hz)).1)
        (fun z hz => hdensez z (Finset.mem_sdiff.mp (hU_sub_S1 hz)).1)
        z2 hz2U r rLow s R T_nf normal
        (fun bn => B6407NativePlace.native_wronskian_square_roots bn affineLoad)
        den red (fun z hz d => stays z (hU_not_ED z hz) (P_map z) (Az z) d)
        (cleanJet z2 (hU_not_EJ z2 hz2U)) (cleanMid z2 (hU_not_EM z2 hz2U))
    have hcapK : capJet < Fintype.card K := by
      rw [BF64.card_ext3]; unfold capJet escapeReserve denominatorReserve; norm_num
    have hbound := scalar_card_of_family_payment hcapK T' U_P hUP_size P_map
      (fun P hP z hz => hBconst P (Finset.mem_sdiff.mp hP).1 z
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1) Az paidU
    unfold capJet escapeReserve denominatorReserve at hbound
    omega

end ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
