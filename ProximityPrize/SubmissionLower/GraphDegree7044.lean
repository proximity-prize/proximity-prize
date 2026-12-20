import ProximityPrize.SubmissionLower.GraphProjection7044
import ProximityPrize.SubmissionLower.WeightedBezout7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Graph

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (OfDim sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal positiveDiagonal_apply)
open Low48BentCycle (diagonalExponents mixedDegree)
open Koala6971.Order2 (Source2 hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (toGeo5 ext5 ext5_colon ext5_sup_span LengthAt4 DimLE4 OfDim4
  dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open Koala7000.StaticSurface
open scoped Polynomial BigOperators Pointwise

noncomputable section


open Koala7014.CascadePair

open scoped Classical

def wt (J C : Ideal Poly4) : ℕ :=
  if h : J.IsMinimalPrime C then if (2 : ℕ∞) ≤ LengthAt4 J C h.isPrime then 2 else 1 else 1

def mix (P : Cap4) : ℤ := 3 * J4 P + 2 * M4 P P ray3

lemma budget_eq (P : Cap4) (k : ℕ) :
    I4 (P,0) (tilt P) (high P) (scaleClass4 k (high P)) = (k : ℤ) * mix P := by
  simp only [I4, tilt, high, scaleClass4, addCap4, scaleCap4, mix, M4, J4, J4Z, M4Z, cap4Z, ray3]
  push_cast
  ring

lemma sum_degrees {P : Cap4} {R : Poly4} {j : ℕ}
    (hCh : Chamber4 P) (hu : 1 ≤ P.2.2.1)
    (hi : Irreducible R) (hcap : HasCap4 R (P,0))
    (hn : ¬ R ∣ rel R) (ha : (active R).IsPrime) (hs : S R ∉ active R)
    (hd : raised R j ∉ active R) :
    ∑ C ∈ (locus R j).minimalPrimesFinset, (wt (locus R j) C : ℚ) * curveDeg4 C (high P)
      ≤ (↑(j+2 : ℕ) : ℚ) * (mix P : ℚ) := by
  classical
  let T := (locus R j).minimalPrimesFinset
  let cs : Fin 4 → Class4 := ![high P,scaleClass4 (j+2) (high P),unitClass4,unitClass4]
  have hc : ∀ i, Chamber4 (cs i).1 := fun i => by
    fin_cases i
    · exact hCh
    · exact chamber4_scale hCh (j+2)
    · exact chamber4_unit
    · exact chamber4_unit
  have hcov : CoversCoords4 cs :=
    ⟨⟨2,le_rfl⟩,⟨2,le_rfl,by change 1 ≤ (2 : ℕ); decide,le_rfl⟩,⟨2,le_rfl,le_rfl,by change 1 ≤ (2 : ℕ); decide,le_rfl⟩,⟨2,le_rfl⟩⟩
  have hm := active_min ha hs
  obtain ⟨hd2,hnd⟩ := minimalPrime_pair_dim2 hi hn hm
  have hdiv := divisorBound4_poly4 hcov (active R) {0} 1 ha (by decide) (by simpa using hd2)
    (raised R j) (by simpa [cs] using cap_raised hCh hu hcap j) hd T id (wt (locus R j))
    (Set.injOn_id _) (fun C hC => by
      have hCm : (locus R j).IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp hC
      refine ⟨hCm,?_⟩
      dsimp only [wt]; rw [dite_eq_left hCm]
      split_ifs with h2
      · exact h2
      · exact one_le_lengthAt4 hCm)
  have he : ∑ C ∈ T, (wt (locus R j) C : ℚ) * mixedDeg4 cs C {0} =
      ∑ C ∈ T, (wt (locus R j) C : ℚ) * curveDeg4 C (high P) := by
    refine Finset.sum_congr rfl fun C hC => ?_
    have hCm := Ideal.mem_minimalPrimesFinset.mp hC
    have hdimC := (minimalPrime_surfCut_dim1 ha hd2 hnd hd hCm).1
    rw [mixedDeg4_curve_eq_curveDeg4_at hdimC hc (i := 0) (by
      simp only [cs, Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false, leClass4, leCap4,
        addClass4, addCap4, unitClass4, unitCap4, scaleClass4, scaleCap4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩)]
    rfl
  simp only [id_eq] at hdiv
  rw [he, show insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0,1} by decide] at hdiv
  have hsurf := sum_surfs_mixedDeg4_le_I4 (x := (P,0)) (y := tilt P)
    (E0 := high P) (E1 := scaleClass4 (j+2) (high P))
    hCh (chamber4_add hCh chamber4_J0) hCh (chamber4_scale hCh (j+2)) hi hn
    hcap (cap_rel hcap) {active R} (by simpa using hm)
  rw [Finset.sum_singleton, budget_eq] at hsurf
  exact hdiv.trans (hsurf.trans (by push_cast; exact le_rfl))


end
end Koala7044.Graph
