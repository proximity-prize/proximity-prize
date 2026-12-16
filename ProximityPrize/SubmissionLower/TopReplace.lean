import ProximityPrize.SubmissionLower.TopProduct
import ProximityPrize.SubmissionLower.TopAmbient
import ProximityPrize.SubmissionLower.TopNode
import ProximityPrize.SubmissionLower.TopSeed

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
open PhysicalPrimitiveCoeffs (phys)

private theorem repair_node (F Q : Source) (x r : L) (z : Fin 2 → L) (U : L[X]) (m : ℕ)
    (ok : ∀ a i j e, a + 2*i < m → coeffAt (atPhysical x r (F*Q)) j i a e = 0) :
    ∀ a i j e, a + 2*i < m → coeffAt (atPhysical x r (repair F z U * Q)) j i a e = 0 := by
  rw [repair_eq,scalarRow,evalLead,Polynomial.map_map]
  have eq : (mapRingHom (MvPolynomial.C : L →+* SeedPoly)).comp (mapRingHom (MvPolynomial.eval z)) =
      mapRingHom (MvPolynomial.C.comp (MvPolynomial.eval z)) := by
    apply RingHom.ext;intro p
    rw [RingHom.comp_apply,coe_mapRingHom,coe_mapRingHom,coe_mapRingHom,Polynomial.map_map]
  rw [eq,← map_pow]
  exact preserve_node F Q F.natDegree x r z U m ok

theorem decrease {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L}
    {s : Shape} {W : ℕ} {u : Fin 2 → ℕ} {F Q : Source}
    (hn : F*Q ≠ 0) (inside : F*Q ∈ rectComplete Crt word s W u)
    (hs : depth F ≤ 2*F.natDegree) (pos : 0 < F.natDegree)
    (z : Fin 2 → L) (U : L[X]) (hnr : repair F z U ≠ 0)
    (hw : height h (repair F z U) ≤ height h F)
    {γ : SeedField[X]} {M : RawSource} (model : forward Crt F = jetConstant γ * M)
    (prim : M.IsPrimitive) (g : jetConstant γ ∣ forward Crt (repair F z U)) :
    (repair F z U)*Q ∈ rectComplete Crt word s W u ∧
    (repair F z U)*Q ≠ 0 ∧ (repair F z U * Q).natDegree < (F*Q).natDegree := by
  have nf := left_ne_zero_of_mul hn
  have nq := right_ne_zero_of_mul hn
  have zero : (repair F z U).natDegree = 0 := natDegree_C _
  have hlt : (repair F z U * Q).natDegree < (F*Q).natDegree := by
    rw [natDegree_mul hnr nq,natDegree_mul nf nq,zero]
    omega
  refine ⟨?_,mul_ne_zero hnr nq,hlt⟩
  obtain ⟨hd,js,ht⟩ := ambient_bound hn inside.1.1.1
  have ds : depth (repair F z U*Q) ≤ s.B := by
    rw [depth_mul hnr nq]
    rw [depth_mul nf nq] at hd
    exact (Nat.add_le_add_right (repair_depth nf z U hs) _).trans hd
  have hs' : height h (repair F z U * Q) ≤ W+(s.B+s.J)*(2*h) := by
    rw [height_mul h hnr nq]
    rw [height_mul h nf nq] at ht
    exact (Nat.add_le_add_right hw _).trans ht
  have hz : ∀ j i a e, coeffAt (repair F z U * Q) j i a e ≠ 0 →
      seedWeight e ≤ s.U ∧ ∀ t, e t ≤ u t :=
    preserve_seed hn inside (C U * (evalLead F z)^2)
  refine ⟨⟨⟨ambient_of_bound ds (hlt.le.trans js) hs' (fun j i a e ne => (hz j i a e ne).1),?_⟩,
    product_pole _ inside.1.2 model prim g⟩,fun j i a e ne => (hz j i a e ne).2⟩
  intro t
  exact repair_node F Q (nodeL t) (word t) z U s.m (inside.1.1.2 t)

theorem find_row {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L}
    {s : Shape} {W : ℕ} {u : Fin 2 → ℕ}
    (nz : ∃ Q ∈ rectEvaluated Crt word s W u, Q ≠ 0) :
    ∃ P : Source, P ∈ rectComplete Crt word s W u ∧ P ≠ 0 ∧
      ∀ R ∈ rectComplete Crt word s W u, R ≠ 0 → P.natDegree ≤ R.natDegree := by
  classical
  have hne : ∃ P ∈ rectComplete Crt word s W u, P ≠ 0 := by
    obtain ⟨Q,hQ,qne⟩ := nz
    by_contra! none
    have zero : rectEvaluated Crt word s W u ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨P,mem,rfl⟩
      rw [none _ mem,map_zero]
      exact Submodule.zero_mem _
    exact qne (by simpa using zero hQ)
  have hex : ∃ n, ∃ P ∈ rectComplete Crt word s W u, P ≠ 0 ∧ P.natDegree = n := by
    obtain ⟨P,mem,ne⟩ := hne
    exact ⟨_,P,mem,ne,rfl⟩
  obtain ⟨P,mem,ne,eq⟩ := Nat.find_spec hex
  exact ⟨P,mem,ne,fun R hR rn => eq.trans_le (Nat.find_min' hex ⟨R,hR,rn,rfl⟩)⟩

end
end Research6966.TopSlope
