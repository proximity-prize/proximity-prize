import ProximityPrize.SubmissionLower.TopMeasure
import ProximityPrize.SubmissionLower.TopScalar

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
open PhysicalPrimitiveCoeffs (rawCoeff phys)
open K1_14_1_4 (Bounded bounded_mono bounded_add bounded_mul bounded_pow
  bounded_y bounded_jetConstant bounded_sum rawBlock_monic rawBlock_degree)
open RawPhysicalDegree (weight weight_product bounded_iff)

theorem product_pole {h : ℕ} {D : PoleData h} {Crt : CRTLift D}
    {γ : SeedField[X]} {F Q R : Source} {M : RawSource} (n : ℕ)
    (q : jetConstant (rawBlock D ^ n) ∣ forward Crt (F*Q))
    (model : forward Crt F = jetConstant γ * M) (prim : M.IsPrimitive)
    (g : jetConstant γ ∣ forward Crt R) :
    jetConstant (rawBlock D ^ n) ∣ forward Crt (R*Q) := by
  have rel : IsRelPrime (jetConstant (rawBlock D ^ n) : RawSource) M := by
    intro G₀ hX hM
    have xn := C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero n (rawBlock_monic D).ne_zero))
    have h0 : G₀.natDegree = 0 := Nat.eq_zero_of_le_zero
      ((natDegree_le_of_dvd hX xn).trans (by simp [jetConstant]))
    rw [eq_C_of_natDegree_eq_zero h0] at hM ⊢
    exact isUnit_C.mpr (prim _ hM)
  rw [map_mul,model,mul_right_comm] at q
  rw [map_mul]
  exact dvd_trans (rel.dvd_of_dvd_mul_right q) (mul_dvd_mul_right g _)

def evalLead (F : Source) (z : Fin 2 → L) : L[X][X] :=
  F.leadingCoeff.map (mapRingHom (MvPolynomial.eval z))

def scalarRow (A : L[X][X]) : Source := C (A.map (mapRingHom MvPolynomial.C))

def repair (F : Source) (z : Fin 2 → L) (U : L[X]) : Source :=
  scalarRow (C U * (evalLead F z)^2)

theorem repair_eq (F : Source) (z : Fin 2 → L) (U : L[X]) :
    repair F z U = jetConstant (phys U) * (scalarRow (evalLead F z))^2 := by
  simp only [repair,scalarRow,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,map_mul,map_pow]
  rfl

theorem scalar_ne {A : L[X][X]} (ha : A ≠ 0) : scalarRow A ≠ 0 := by
  have inj : Function.Injective (mapRingHom (MvPolynomial.C : L →+* SeedPoly)) :=
    map_injective _ (MvPolynomial.C_injective _ _)
  exact C_ne_zero.mpr ((map_ne_zero_iff (mapRingHom (mapRingHom MvPolynomial.C))
    (map_injective _ inj)).mpr ha)

theorem repair_ne {F : Source} {z : Fin 2 → L} {U : L[X]} (ne : evalLead F z ≠ 0) (un : U ≠ 0) :
    repair F z U ≠ 0 := scalar_ne (mul_ne_zero (C_ne_zero.mpr un) (pow_ne_zero _ ne))

theorem repair_depth {F : Source} (nf : F ≠ 0) (z : Fin 2 → L) (U : L[X])
    (hs : depth F ≤ 2*F.natDegree) : depth (repair F z U) ≤ depth F := by
  let V := C U * (evalLead F z)^2
  have ha := lead_depth nf
  have hb : (evalLead F z).natDegree ≤ F.leadingCoeff.natDegree := natDegree_map_le
  have hc : V.natDegree ≤ depth F := by
    unfold V
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_C,natDegree_pow]
    omega
  apply (depth_iff _ _).mpr
  intro j i hn
  change ((C (V.map (mapRingHom MvPolynomial.C)) : Source).coeff j).coeff i ≠ 0 at hn
  have j0 : j = 0 := by by_contra h; simp [coeff_C,h] at hn
  subst j
  rw [coeff_C_zero] at hn
  exact (le_natDegree_of_ne_zero hn).trans (natDegree_map_le.trans hc)

end
end Research6966.TopSlope
