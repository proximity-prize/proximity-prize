import ProximityPrize.SubmissionLower.Oct86Pole
import ProximityPrize.SubmissionLower.Mix87Charge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxSynthPendingDepth 22
set_option backward.isDefEq.respectTransparency false
namespace Research6966.Mix87Oct
open PadeBankRank (fibre rows)
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Module
open K1_14 (FX Seeds Jet Shape)
open K1_14_3 (SeedClosure SeedField fibreRow Surface Parent)
open K1_14_1 (CRTLift PoleData)
open PadeRank (Plane)
noncomputable section

private abbrev E := SeedClosure

private def seed : Seeds →ₐ[FX] E :=
  IsScalarTower.toAlgHom FX Seeds E

private theorem seed_eq : seed.toRingHom=K1_14_3.seedGeneric := by
  apply RingHom.ext
  exact IsScalarTower.algebraMap_apply Seeds SeedField E

private theorem fibre_inj : Function.Injective fibre :=
  map_injective _ (map_injective _ ((algebraMap SeedField E).injective.comp
    (IsFractionRing.injective Seeds SeedField)))

private def axes (t:ℕ) (U : Fin 2 → ℕ) (i:Oct86.Index t U) : E :=
  seed (MvPolynomial.monomial (Oct86.expo i) (1:FX))

def slots (t:ℕ) (U:Fin 2→ℕ) : Submodule FX E := Submodule.span FX (Set.range (axes t U))

instance (t:ℕ) (U:Fin 2→ℕ) : FiniteDimensional FX (slots t U) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem slot_count (t:ℕ) (U:Fin 2→ℕ) : finrank FX (slots t U)≤Oct86.area t U := by
  classical
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card,←Oct86.idx_card]
  exact Fintype.card_range_le _

theorem seed_in_slots {t:ℕ} {U:Fin 2→ℕ} {p:Seeds} (cap:∀ z,p.degreeOf z≤U z) (lim:p.totalDegree≤t) : seed p∈slots t U := by
  classical
  have expand := congrArg seed (MvPolynomial.as_sum p)
  rw [map_sum] at expand
  rw [expand]
  apply Submodule.sum_mem
  intro e he
  have ht:K1_14_1.seedWeight e≤t:=(MvPolynomial.le_totalDegree he).trans lim
  rw [K1_14_1_5.seedWeight_eq] at ht
  obtain ⟨i,eq⟩:=Oct86.exists_idx (U:=U) e
    (fun z=>(MvPolynomial.le_degreeOf_of_mem_support z he).trans (cap z)) ht
  have member : axes t U i∈slots t U:=Submodule.subset_span ⟨i,rfl⟩
  have mul := (slots t U).smul_mem (p.coeff e) member
  change (p.coeff e) • seed.toLinearMap (MvPolynomial.monomial _ 1) ∈ _ at mul
  rwa [←LinearMap.map_smul,MvPolynomial.smul_monomial,smul_eq_mul,mul_one,eq] at mul

/-- The native axis rectangle is charged only once per independent generic jet. -/
theorem bank_dimension {h} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→K1_14.L)
    (s:Shape) (W:ℕ) (U:Fin 2→ℕ) : finrank FX (KoalaRect.rectEvaluated Crt word s W U) ≤
      finrank E (rows Crt word s W U) * Oct86.area s.U U := by
  classical
  let V:=KoalaRect.rectEvaluated Crt word s W U
  let H:=rows Crt word s W U
  by_cases finite:FiniteDimensional FX ↥V
  · let f:↥V→ₗ[FX]H := (fibre.comp V.subtype).codRestrict (H.restrictScalars FX)
      (fun x=>Submodule.subset_span ⟨x.val,x.property,rfl⟩)
    let L:Plane E →ₗ[E] (ℕ×ℕ→E) := LinearMap.pi (fun t=>
      (Polynomial.lcoeff E t.2).comp ((Polynomial.lcoeff E[X] t.1).restrictScalars E))
    have inject:Function.Injective L := by
      intro x y eq
      ext j i
      exact congrFun eq (j,i)
    apply le_trans (BoundaryRank.slots_times_rank (slots s.U U) _ H V rfl (L.comp H.subtype) f
      (inject.comp Subtype.val_injective) (fun _ _ eq=>Subtype.ext (fibre_inj (congrArg Subtype.val eq))) ?_)
    · exact Nat.mul_le_mul_left _ (slot_count s.U U)
    · intro x t
      change ((fibreRow x.val).coeff t.1).coeff t.2 ∈ slots s.U U
      simp only [fibreRow,coeff_map,coe_mapRingHom]
      rw [←seed_eq]
      apply seed_in_slots (KoalaRect.rectEvaluated_axis Crt word x.property t.1 t.2)
      by_cases z: (x.val.coeff t.1).coeff t.2=0
      · simp [z]
      exact (K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U x.property) t.1 t.2 z).2.2
  · rw [show finrank FX (KoalaRect.rectEvaluated Crt word s W U)=0 from Module.finrank_of_not_finite finite]
    exact Nat.zero_le _


end
end Research6966.Mix87Oct
