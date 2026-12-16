import ProximityPrize.SubmissionLower.TopModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

namespace Research6966.TopSlope
open Polynomial Finset
open K1_14 (Jet L Shape FX)
open K1_14_1 (SeedPoly SeedField Source RawSource PoleData CRTLift centerEval jetConstant
  atPhysical rawBlock forward poleProduct nodeL seedWeight coeffAt)
open K1_14_1_4 (doubleMap evalRaw centerBase)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (rectEvaluated rectComplete)
open scoped Polynomial
noncomputable section
open K1_14_2_2_2_1 (jetDegree_mul jetDegree_le)
open PhysicalPrimitiveCoeffs (rawCoeff)
open K1_14_1_4 (Bounded)
open RawPhysicalDegree (weight weight_product bounded_iff)

def depth (F : Source) := jetDegree (centerEval F)

theorem depth_iff (F : Source) (N : ℕ) :
    depth F ≤ N ↔ ∀ j i, (F.coeff j).coeff i ≠ 0 → i+j ≤ N := by
  unfold depth
  rw [jetDegree_le]
  simp only [K1_14_1_4.centerEval_apply, doubleMap,coe_mapRingHom,coeff_map,
    map_ne_zero_iff _ PadeRawField.center_injective]

theorem depth_mul {F Q : Source} (nf : F ≠ 0) (nq : Q ≠ 0) :
    depth (F*Q) = depth F + depth Q := by
  unfold depth
  rw [map_mul,jetDegree_mul ((map_ne_zero_iff _ faithful).mpr nf)
    ((map_ne_zero_iff _ faithful).mpr nq)]

theorem depth_origin {F : Source} {G : Jet} (gn : G ≠ 0)
    (assoc : Associated (centerEval F) G) : depth F = jetDegree G := by
  have le {P Q : Jet} (nq : Q ≠ 0) (d : P ∣ Q) : jetDegree P ≤ jetDegree Q := by
    obtain ⟨R,rfl⟩ := d
    rw [jetDegree_mul (left_ne_zero_of_mul nq) (right_ne_zero_of_mul nq)]
    omega
  exact le_antisymm (le gn assoc.dvd) (le (assoc.ne_zero_iff.mpr gn) assoc.dvd')

theorem lead_depth {F : Source} (nf : F ≠ 0) :
    F.leadingCoeff.natDegree + F.natDegree ≤ depth F :=
  (depth_iff F _).mp le_rfl _ _ (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nf))

def height (h : ℕ) (F : Source) :=
  weight (131071+h) (131070+h) (doubleMap rawCoeff F)

theorem height_iff (h : ℕ) (F : Source) (W : ℕ) :
    height h F ≤ W ↔ Bounded (131071+h) (131070+h) W F := by
  unfold height
  rw [← bounded_iff]
  unfold Bounded
  simp only [doubleMap,rawCoeff,coe_mapRingHom,coeff_map,
    map_ne_zero_iff _ (IsFractionRing.injective SeedPoly SeedField)]

theorem height_mul (h : ℕ) {F Q : Source} (nf : F ≠ 0) (nq : Q ≠ 0) :
    height h (F*Q) = height h F + height h Q := by
  have inj : Function.Injective (doubleMap rawCoeff) :=
    map_injective _ (map_injective _ (map_injective _ (IsFractionRing.injective SeedPoly SeedField)))
  unfold height
  rw [map_mul,weight_product _ _ ((map_ne_zero_iff _ inj).mpr nf)
    ((map_ne_zero_iff _ inj).mpr nq)]

theorem leading_weight (h : ℕ) {F : Source} (nf : F ≠ 0) :
    weight (131071+h) (131070+h) (C (F.leadingCoeff.map rawCoeff)) +
       (131070+h)*F.natDegree ≤ height h F := by
  let u := 131071+h
  let v := 131070+h
  have bound : Bounded u v (height h F) F := (height_iff h F _).mp le_rfl
  have lim : v*F.natDegree ≤ height h F := by
    have h0 := bound F.natDegree F.leadingCoeff.natDegree
       F.leadingCoeff.leadingCoeff.natDegree
       (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nf)))
    omega
  apply Nat.add_le_of_le_sub lim
  apply (bounded_iff ..).mp
  intro j i n hn
  have j0 : j = 0 := by
    by_contra h'
    simp only [coeff_C,ite_eq_right h',coeff_zero,ne_eq,not_true_eq_false] at hn
  subst j
  simp only [coeff_C_zero,coeff_map,rawCoeff,coe_mapRingHom,
    map_ne_zero_iff _ (IsFractionRing.injective SeedPoly SeedField)] at hn
  have eq := bound F.natDegree i n hn
  simp only [mul_zero,add_zero]
  exact Nat.le_sub_of_add_le eq

end
end Research6966.TopSlope
