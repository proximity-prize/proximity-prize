import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
import ProximityPrize.SubmissionLower.Elim110
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 24
namespace Oct86.Physical110
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Seeds Shape)
open K1_14_1
open Research6966
open Research6966.PhysicalPrimitiveCoeffs (phys)
open scoped Polynomial
local notation (priority := high) "X" => Polynomial.X
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open Research6966.PadeNativeQuotient (axis axis_le axis_mul)
open K1_14_1_4 (centerBase doubleMap)
open KoalaRect (rectComplete rectEvaluated seedSupport)

open Lower6960.PrefixRows (Common)

theorem diagonal {h : ℕ} {D : PoleData h} {Crt : CRTLift D}
    {s : Shape} {word : I → L} {W : ℕ} {U : Fin 2 → ℕ}
    (mem : ∃ J ∈ rectEvaluated Crt word s W U, J ≠ 0) {G : Jet}
    (common : Common (rectEvaluated Crt word s W U) G)
    (diag : jetDegree G = G.natDegree) (hi : h≤2720)
    (T : HelperPhysicalModel.Model Crt G) :
    245800 * G.natDegree ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) T.raw := by
  obtain ⟨irr,pos,_,al⟩ := common
  obtain ⟨P,pr,rel,deg,bd,dvd⟩ := Native110.native_prime_divides_rectComplete Crt word s W U
    irr.prime pos diag rfl (fun R mr _ => al _ (Submodule.subset_span (Set.mem_image_of_mem centerEval mr)))
  rw [←deg] at pos bd ⊢
  obtain ⟨R,rm,rn,lt⟩ := minimum mem
  obtain ⟨Q,rfl⟩ := dvd R rm rn
  have qn := right_ne_zero_of_mul rn
  obtain ⟨cost,pole⟩ := Tri110.bills T P pr pos bd rel (131071-h)
  by_contra hb
  have lim : ((P.coeff P.natDegree).coeff 0).natDegree + 4*h*P.natDegree ≤
         (131070+h) * P.natDegree := by
    have th := Nat.mul_le_mul_right P.natDegree hi
    have cut : (131071-h-1) * P.natDegree + h * P.natDegree = 131070 * P.natDegree := by
      rw [←Nat.add_mul, show 131071-h-1+h=131070 by omega]
    rw [Nat.add_mul]
    rw [Nat.mul_assoc] at cost ⊢
    omega
  obtain ⟨R',m,n,l⟩ := cheaper rm pr.ne_zero qn pos bd (pole Q _ rm.1.2) lim
  exact (not_le_of_gt l) (lt R' m n)

theorem extra {h : ℕ} {D : PoleData h} {Crt : CRTLift D}
    {s : Shape} {word : I → L} {W : ℕ} {U : Fin 2 → ℕ}
    (mem : ∃ J ∈ rectEvaluated Crt word s W U, J ≠ 0) {G : Jet}
    (common : Common (rectEvaluated Crt word s W U) G) (hi : h≤2720)
    (T : HelperPhysicalModel.Model Crt G) :
    245800 ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) T.raw ∧
    (2 ≤ G.natDegree → 380000 ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) T.raw) := by
  have nz := common.1.ne_zero
  have pos := common.2.1
  have coeff : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have cap := (jetDegree_le G _).1 le_rfl _ _ coeff
  by_cases diag : jetDegree G = G.natDegree
  · have := diagonal mem common diag hi T
    omega
  have wt := HelperWeightCap.weight_lower T nz (131071-h) (by omega)
  have low := Nat.mul_le_mul_right (jetDegree G) (show 128351 ≤ 131071-h by omega)
  omega

end
end Oct86.Physical110


