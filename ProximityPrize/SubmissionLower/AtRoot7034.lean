import ProximityPrize.SubmissionLower.Clear7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4 hasseZ4_zero σB σB_jetPoint_fixed)
open Koala7000.Cascade26A (prime_not_dvd_hasse pow_dvd_of_forall_hasseZ4_dvd exactClass4)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
open scoped Pointwise

open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt
  otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add
  hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2 physical2
  evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedEligible)
open Koala7000.Anchor25Q (localVal t_pow_dvd_forward2Gen_iff IsPrimitiveX IsOnePole toPoly4 ofPoly4
  isOnePole_ofPoly4 toPoly4_ofPoly4 ofPoly4_toPoly4 gauss_lemma_onePole)
open scoped Polynomial

open Koala7000.Anchor25Q (toPoly5 coeff_toPoly5 coeff_toPoly4 toPoly5_ne_zero)

open Koala7000.Plucker (triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank)


def lin (α : L) : PA := Polynomial.X - Polynomial.C (MvPolynomial.C α)
def rt (α : L) : Source2 := MvPolynomial.C (lin α)
def line (α : L) : Polynomial L := Polynomial.X - Polynomial.C α
def shear (α : L) (e : ℕ) := tw (lin α ^ e) 0

lemma rt_prime (α : L) : Prime (rt α) :=
  (MvPolynomial.prime_C_iff _).mpr (Polynomial.prime_X_sub_C _)
lemma line_prime (α : L) : Prime (line α) := Polynomial.prime_X_sub_C _
lemma lin_map (α : L) (z : K) : (lin α).map (evalSeedAt z) = line α := by
  simp [lin,line,evalSeedAt]

def value (z : K) (U T : Polynomial L) : Source2 →+* Polynomial L :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z)) ![U,U.derivative,T]

@[simp] lemma value_C (z : K) (U T : Polynomial L) (l : PA) :
    value z U T (MvPolynomial.C l) = l.map (evalSeedAt z) :=
  MvPolynomial.eval₂Hom_C _ _ _
@[simp] lemma value_y (z : K) (U T : Polynomial L) : value z U T yr = U :=
  MvPolynomial.eval₂Hom_X' _ _ _
@[simp] lemma value_z (z : K) (U T : Polynomial L) : value z U T zr = U.derivative :=
  MvPolynomial.eval₂Hom_X' _ _ _

lemma value_tw (z : K) (U T : Polynomial L) (l b : PA) (Q : Source2) :
    value z U T (tw l b Q) =
    value z (l.map (evalSeedAt z) * U + b.map (evalSeedAt z)) 0 Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    refine congrArg (fun u => value z (l.map (evalSeedAt z) * U + b.map (evalSeedAt z)) 0 p * u) ?_
    fin_cases i
    · change value _ _ _ (tw _ _ yr) = value _ _ _ yr
      simp
    · change value _ _ _ (tw _ _ zr) = value _ _ _ zr
      simp only [tw_z,map_add,map_mul,value_C,value_y,value_z,
        Polynomial.derivative_mul,Polynomial.derivative_map]
      ring
    · simp [tw,value]

lemma shear_dvd {α : L} {e n : ℕ} {l b : PA} {Q : Source2} {z : K} {S : Polynomial K}
    (hd : line α ^ e ∣ l.map (evalSeedAt z) * liftPoly S + b.map (evalSeedAt z))
    (hv : rt α ^ n ∣ shear α e Q) :
    line α ^ n ∣ evalAt2 (tw l b Q) z S := by
  obtain ⟨U,hU⟩ := hd
  have h := _root_.map_dvd (value z U 0) hv
  rw [map_pow,rt,value_C,lin_map,shear,value_tw,Polynomial.map_pow,lin_map,
    Polynomial.map_zero,add_zero] at h
  change line α ^ n ∣ value z (liftPoly S) (hasse2 (liftPoly S)) (tw l b Q)
  rw [value_tw,hU]
  exact h

structure AtNode (α : L) (e : ℕ) (l b : PA) (z : K) (S : Polynomial K) : Prop where
  unit : ¬line α ∣ l.map (evalSeedAt z)
  hit : line α ^ e ∣ l.map (evalSeedAt z) * liftPoly S + b.map (evalSeedAt z)

lemma AtNode.extract {α : L} {e n : ℕ} {l b : PA} {z : K} {S : Polynomial K}
    (h : AtNode α e l b z S) {P : Source2} {x : Box} (hp : P ∈ Rect x)
    (hval : rt α ^ n ∣ shear α e (encode x l b P)) : line α ^ n ∣ evalAt2 P z S := by
  have hh := shear_dvd h.hit hval
  rw [tw_encode l b hp,Koala6971.Order2.evalAt2_mul,← map_pow,Koala6971.Order2.evalAt2_C,
    Polynomial.map_pow] at hh
  exact (line_prime α).pow_dvd_of_dvd_mul_left _ (fun h' => h.unit ((line_prime α).dvd_of_dvd_pow h')) hh



lemma AtNode.extract_mod {α : L} {e n : ℕ} {l b : PA} {z : K} {S : Polynomial K}
    (h : AtNode α e l b z S) {P Q R : Source2} {x y : Box} (hp : P ∈ Rect x)
    (hq : Q ∈ Rect y) (hz : evalAt2 P z S = 0)
    (hval : rt α ^ n ∣ shear α e (encode y l b Q - encode x l b P * R)) :
    line α ^ n ∣ evalAt2 Q z S := by
  have hh := shear_dvd h.hit hval
  rw [map_sub,map_mul,tw_encode l b hp,tw_encode l b hq] at hh
  change _ ∣ value z (liftPoly S) (hasse2 (liftPoly S)) _ at hh
  change value z (liftPoly S) (hasse2 (liftPoly S)) P = 0 at hz
  rw [map_sub,map_mul,map_mul,map_mul,hz,mul_zero,zero_mul,sub_zero,map_pow,value_C] at hh
  exact (line_prime α).pow_dvd_of_dvd_mul_left _ (fun h' => h.unit ((line_prime α).dvd_of_dvd_pow h')) hh



end
end Koala7034
