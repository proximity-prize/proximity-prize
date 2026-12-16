import ProximityPrize.SubmissionLower.TopRepair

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
open K1_14_1_4 (rawBlock_monic rawBlock_degree bounded_jetConstant)
open RawPhysicalDegree (weight weight_product bounded_iff)
open PhysicalPrimitiveCoeffs (phys rawCoeff)

private theorem charge_eq {h : ℕ} {D : PoleData h} {a : ℕ} {γ : SeedField[X]}
    (ny : γ ≠ 0) {g U : L[X]} (gm : g.Monic)
    (fac : γ = C γ.leadingCoeff * g.map (algebraMap L SeedField))
    (rel : poleProduct D ^ (2*a) = g*U) (un : U ≠ 0) :
    U.natDegree + γ.natDegree = 4*h*a := by
  have eq := congrArg Polynomial.natDegree rel
  have pg : (poleProduct D).natDegree = 2*h := by
    rw [poleProduct,(D.monic 0).natDegree_mul (D.monic 1),D.degree,D.degree,two_mul]
  rw [natDegree_pow,pg,natDegree_mul gm.ne_zero un] at eq
  have dg : γ.natDegree = g.natDegree := by
    calc
      _ = (C γ.leadingCoeff * g.map (algebraMap L SeedField)).natDegree := congrArg _ fac
      _ = _ := by rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr ny),gm.natDegree_map]
  rw [dg,Nat.add_comm,←eq];ring

private theorem balance {h a b w T c r x y : ℕ}
    (cap : w + 4*h*a ≤ 2*b*(131070+h))
    (ax : x+(131070+h)*b ≤ T)
    (bx : x+(131070+h)*b ≤ c+w)
    (cx : r ≤ y + 2*x)
    (col : y+c = 4*h*a) : r ≤ T := by
  rw [show 2*b*(131070+h) = 2*((131070+h)*b) by ring] at cap
  omega

theorem charge (h : ℕ) (hi : h ≤ 2619) {D : PoleData h} {Crt : CRTLift D}
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) {F : Source} (nf : F ≠ 0)
    {γ : SeedField[X]} (ny : γ ≠ 0)
    (model : forward Crt F = jetConstant γ * M.raw)
    {g U : L[X]} (gm : g.Monic)
    (fac : γ = C γ.leadingCoeff * g.map (algebraMap L SeedField))
    (rel : poleProduct D ^ (2*depth F) = g*U) (un : U ≠ 0) (z : Fin 2 → L)
    (low : weight (131071-h) (131071-h-1) M.raw + 4*h*depth F ≤
         2*F.natDegree*(131070+h)) :
    height h (repair F z U) ≤ height h F := by
  have fw := transformed_budget hi (Crt:=Crt) nf
  have ne : (jetConstant γ : RawSource) ≠ 0 := C_ne_zero.mpr (C_ne_zero.mpr ny)
  rw [model,weight_product _ _ ne M.primitive.ne_zero] at fw
  have reduced : weight (131071-h) (131071-h-1) (jetConstant γ) ≤ γ.natDegree :=
    (bounded_iff ..).mp (bounded_jetConstant le_rfl)
  exact balance low (leading_weight h nf) (fw.trans (Nat.add_le_add_right reduced _))
    (repair_height h F z U) (charge_eq ny gm fac rel un)

theorem find_repair {h : ℕ} (hi : h ≤ 2619) {D : PoleData h} {Crt : CRTLift D}
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (ng : G ≠ 0)
    {F : Source} (pr : Prime F) (assoc : Associated (centerEval F) G)
    (pos : 0 < F.natDegree) (ds : F.natDegree = G.natDegree)
    (low : weight (131071-h) (131071-h-1) M.raw + 4*h*jetDegree G ≤
         2*G.natDegree*(131070+h)) :
    ∃ (z : Fin 2 → L) (U : L[X]) (γ : SeedField[X]), repair F z U ≠ 0 ∧
      height h (repair F z U) ≤ height h F ∧
      forward Crt F = jetConstant γ * M.raw ∧ jetConstant γ ∣ forward Crt (repair F z U) := by
  obtain ⟨γ,ny,img⟩ := model_image M assoc
  have dg := gamma_dvd M ng pr pos ny img
  rw [← depth_origin ng assoc,rawBlock, ← Polynomial.map_pow] at dg
  have dn : poleProduct D ^ (2*depth F) ≠ 0 :=
    pow_ne_zero _ ((D.monic 0).mul (D.monic 1)).ne_zero
  obtain ⟨g,gm,fac,U,rel⟩ := scalar_origin _ dn ny dg
  have un := right_ne_zero_of_mul (rel ▸ dn)
  obtain ⟨z,zn⟩ := scalar_nonzero (leadingCoeff_ne_zero.mpr pr.ne_zero)
  refine ⟨z,U,γ,repair_ne zn un,?_,img,?_⟩
  · apply charge h hi M pr.ne_zero ny img gm fac rel un z
    rwa [depth_origin ng assoc,ds]
  · exact repair_pole pr.ne_zero ny (show jetConstant γ ∣ forward Crt F from ⟨M.raw,img⟩) gm fac z rel

end
end Research6966.TopSlope
