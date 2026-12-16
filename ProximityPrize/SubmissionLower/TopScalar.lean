import ProximityPrize.SubmissionLower.Oct86Aux
import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap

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
open PhysicalPrimitiveCoeffs (phys rawCoeff)

theorem scalar_origin {k K : Type} [Field k] [IsAlgClosed k] [Field K]
    (f : k →+* K) {p : k[X]} (pn : p ≠ 0) {γ : K[X]} (gn : γ ≠ 0)
    (dv : γ ∣ p.map f) :
    ∃ g : k[X], g.Monic ∧ γ = C γ.leadingCoeff * (g.map f) ∧ g ∣ p := by
  classical
  have spl := IsAlgClosed.splits p
  have fac := (spl.map f).of_dvd ((map_ne_zero_iff (mapRingHom f)
    (map_injective _ f.injective)).mpr pn) dv
  have descend (s : Multiset K) (hs : ∀ z ∈ s, z ∈ f.range) :
      ∃ g : k[X], g.Monic ∧ g.map f = (s.map fun x => Polynomial.X - C x).prod := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1,monic_one,by simp⟩
    | cons z s ih =>
      obtain ⟨a,ha⟩ := hs z (by simp)
      obtain ⟨g,gm,eg⟩ := ih (fun x hx => hs x (by simp [hx]))
      refine ⟨(Polynomial.X-C a)*g,(monic_X_sub_C a).mul gm,?_⟩
      rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,ha,eg]
      simp
  obtain ⟨g,gm,eg⟩ := descend γ.roots (by
    intro z hz
    apply spl.mem_range_of_isRoot pn (i:=f)
    exact dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr ((mem_roots gn).mp hz)) dv))
  have eq : γ = C γ.leadingCoeff * g.map f := by
    rw [eg]; exact fac.eq_prod_roots
  refine ⟨g,gm,eq,(map_dvd_map' f).mp ?_⟩
  exact dvd_trans (show g.map f ∣ γ from ⟨C γ.leadingCoeff,by rw [mul_comm];exact eq⟩) dv

theorem scalar_map {g : L[X]} (z : Fin 2 → L) : (phys g).map (MvPolynomial.eval z) = g := by
  change (g.map MvPolynomial.C).map _ = _
  rw [Polynomial.map_map]
  have h : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id L := by ext a; simp
  rw [h,Polynomial.map_id]

theorem raw_map (g : L[X]) :
    rawCoeff (phys g) = g.map (algebraMap L SeedField) := by
  change (g.map MvPolynomial.C).map _ = _
  rw [Polynomial.map_map]
  rfl

theorem scalar_dvd {g : L[X]} (gm : g.Monic) (z : Fin 2 → L)
    {q : SeedPoly[X]} (h : g.map (algebraMap L SeedField) ∣ rawCoeff q) :
    g ∣ q.map (MvPolynomial.eval z) := by
  rw [← raw_map] at h
  have p : phys g ∣ q := (Polynomial.map_dvd_map (algebraMap SeedPoly SeedField)
    (IsFractionRing.injective SeedPoly SeedField) (gm.map MvPolynomial.C)).mp h
  simpa only [coe_mapRingHom,scalar_map] using map_dvd (mapRingHom (MvPolynomial.eval z)) p

theorem scalar_nonzero {C₀ : SeedPoly[X][X]} (hn : C₀ ≠ 0) :
    ∃ z : Fin 2 → L, C₀.map (mapRingHom (MvPolynomial.eval z)) ≠ 0 := by
  by_contra! h
  apply hn
  apply AddMonoidAlgebra.ext; ext i : 1; apply AddMonoidAlgebra.ext; ext j : 1
  apply MvPolynomial.funext
  intro z
  have h' := congrArg (fun g : L[X][X] => (g.coeff i).coeff j) (h z)
  simpa only [coeff_map,coe_mapRingHom,coeff_zero,map_zero] using h'

end
end Research6966.TopSlope
