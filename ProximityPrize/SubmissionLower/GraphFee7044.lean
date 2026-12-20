import ProximityPrize.SubmissionLower.GraphSurface7044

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

def tariff (k : ℕ) (Q : Class4) (i : Fin 5) : ℕ :=
  (5*Cstat k + 3*((k+1)*k)) * (M4 (eAxis i).1 Q.1 Q.1).toNat +
    (2*((k+1)*k)) * (M4 (eAxis i).1 Q.1 ray3).toNat

lemma axes_bound (P : Class4) (Q R : Cap4) : (M4 P.1 Q R : ℚ) ≤
    ∑ i : Fin 5, ((M4 (eAxis i).1 Q R).toNat : ℚ) * (coord5 P i : ℚ) := by
  have hlin : M4 P.1 Q R =
      ∑ i : Fin 5, M4 (eAxis i).1 Q R * (coord5 P i : ℤ) := by
    rw [Fin.sum_univ_five]
    unfold M4 M4Z cap4Z eAxis coord5
    dsimp
    ring
  rw [hlin,Int.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Int.cast_mul,Int.cast_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Int.self_le_toNat _

lemma table_bound {k K : ℕ} (hk : k ≤ K) (hk' : Cstat k ≤ Cstat K)
    {P Q : Class4} (hp : Chamber4 P.1) (hq : Chamber4 Q.1) (hpq : leCap4 P.1 Q.1) :
    total P.1 k ≤ ∑ i : Fin 5, (tariff K Q i : ℚ) * (coord5 P i : ℚ) := by
  have hj : (J4 P.1 : ℚ) ≤ ∑ i : Fin 5,
      ((M4 (eAxis i).1 Q.1 Q.1).toNat : ℚ) * (coord5 P i : ℚ) := by
    rw [← M4_diag]
    exact le_trans (by exact_mod_cast M4_mono hp hp hp hq hp hq (leCap4_refl _) hpq hpq)
      (axes_bound P _ _)
  have hm : (M4 P.1 P.1 ray3 : ℚ) ≤ ∑ i : Fin 5,
      ((M4 (eAxis i).1 Q.1 ray3).toNat : ℚ) * (coord5 P i : ℚ) :=
    le_trans (by exact_mod_cast M4_mono hp hp hp hq chamber4_ray3 chamber4_ray3 (leCap4_refl _) hpq (leCap4_refl _)) (axes_bound P _ _)
  have hJ : (0:ℚ) ≤ J4 P.1 := by exact_mod_cast J4_nonneg hp
  have hM : (0:ℚ) ≤ M4 P.1 P.1 ray3 := by exact_mod_cast M4_nonneg hp hp chamber4_ray3
  have hs : k.succ * k ≤ K.succ * K := Nat.mul_le_mul (Nat.succ_le_succ hk) hk
  have ha := Nat.add_le_add (Nat.mul_le_mul_left 5 hk') (Nat.mul_le_mul_left 3 hs)
  have hb := Nat.mul_le_mul_left 2 hs
  let A := fun k : ℕ => 5*Cstat k + 3*((k+1)*k)
  let B' := fun k : ℕ => 2*((k+1)*k)
  have ha' : (A k : ℚ) ≤ (A K : ℚ) := by exact_mod_cast ha
  have hb' : (B' k : ℚ) ≤ (B' K : ℚ) := by exact_mod_cast hb
  have ht : total P.1 k = (A k : ℚ) * J4 P.1 + (B' k : ℚ) * M4 P.1 P.1 ray3 := by
    unfold total mix
    dsimp only [A,B']
    push_cast
    ring
  rw [ht]
  refine le_trans (add_le_add (mul_le_mul ha' hj hJ (Nat.cast_nonneg _))
    (mul_le_mul hb' hm hM (Nat.cast_nonneg _))) ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [tariff,A,B',Nat.cast_add,Nat.cast_mul,mul_assoc,add_mul]


end
end Koala7044.Graph
