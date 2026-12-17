import ProximityPrize.SubmissionLower.Coeff110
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

def Compact (s : Shape) (U : Fin 2 → ℕ) (Q : Jet) : Prop :=
  jetDegree Q ≤ s.B ∧ Q.natDegree ≤ s.J ∧ seedDegree Q ≤ s.U ∧ ∀ z, axis Q z ≤ U z

theorem compact_of_mem {h : ℕ} {D : PoleData h} {Crt : CRTLift D}
    {s : Shape} {word : I → L} {W : ℕ} {U : Fin 2 → ℕ}
    {P : Source} (mem : P ∈ rectComplete Crt word s W U) :
    Compact s U (centerEval P) := by
  have em : centerEval P ∈ rectEvaluated Crt word s W U :=
    Submodule.subset_span (Set.mem_image_of_mem centerEval mem)
  have shp := evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U em)
  refine ⟨(jetDegree_le _ _).mpr (fun j i hz => (shp j i hz).1),?_,(seedDegree_le _ _).mpr ?_,?_⟩
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j lt
    apply Polynomial.ext
    intro i
    by_contra hbad
    rw [Polynomial.coeff_zero] at hbad
    exact (not_le_of_gt lt) (shp j i hbad).2.1
  · intro j i
    by_cases hz : ((centerEval P).coeff j).coeff i = 0
    · simp [hz]
    exact (shp j i hz).2.2
  · intro z
    exact (axis_le _ _ _).mpr (fun j i => KoalaRect.rectEvaluated_axis Crt word em j i z)

theorem compact_div {s : Shape} {U : Fin 2 → ℕ} {P Q : Source}
    (pn : P ≠ 0) (qn : Q ≠ 0) (mem : Compact s U (centerEval (P*Q))) :
    Compact s U (centerEval Q) := by
  have pp := center_nz pn
  have qq := center_nz qn
  rw [map_mul] at mem
  obtain ⟨a,b,c,d⟩ := mem
  rw [jetDegree_mul pp qq] at a
  rw [natDegree_mul pp qq] at b
  rw [seedDegree_mul pp qq] at c
  refine ⟨by omega,by omega,by omega,fun z => ?_⟩
  specialize d z
  rw [axis_mul pp qq] at d
  omega

theorem compact_mono {s : Shape} {U : Fin 2 → ℕ} {Q : Source}
    (p : L[X]) (mem : Compact s U (centerEval Q)) :
    Compact s U (centerEval (jetConstant (phys p) * Q)) := by
  rw [map_mul]
  let R := centerEval (jetConstant (phys p))
  by_cases rn : R = 0
  · rw [show centerEval (jetConstant (phys p))=0 from rn,zero_mul]
    refine ⟨(jetDegree_le _ _).mpr ?_,by simp,(seedDegree_le _ _).mpr ?_, ?_⟩
    · simp
    · simp
    intro z
    exact (axis_le _ _ _).mpr (by simp)
  by_cases qn : centerEval Q = 0
  · rw [qn,mul_zero,←qn]
    exact mem
  have eq : R = C (C (MvPolynomial.C (algebraMap L[X] FX p))) := by
    change (C (C (phys p))).map (mapRingHom centerBase) = _
    rw [Polynomial.map_C,coe_mapRingHom,Polynomial.map_C,PhysicalPrimitiveCoeffs.physical_only]
  have jd : jetDegree R ≤ 0 := by
    rw [eq,K1_14_2_2_2_1.jetDegree_C];simp
  have sd : seedDegree R ≤ 0 := by
    rw [eq,K1_14_2_2_2_1.seedDegree_seed];simp
  have bd : R.natDegree = 0 := by simp [eq]
  have ax (z) : axis R z ≤ 0 := by
    apply (axis_le _ _ _).mpr
    intro j i
    rw [eq,coeff_C]
    split <;> simp only [coeff_C,Polynomial.coeff_zero]
    · split <;> simp
    simp
  change Compact s U (R*centerEval Q)
  unfold Compact
  rw [jetDegree_mul rn qn,natDegree_mul rn qn,seedDegree_mul rn qn]
  obtain ⟨a,b,c,d⟩ := mem
  refine ⟨by omega,by omega,by omega,fun z => ?_⟩
  rw [axis_mul rn qn]
  have := ax z
  specialize d z
  omega

end
end Oct86.Physical110

