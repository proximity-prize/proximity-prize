import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.R6966ProofPadeCutoff

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace Research6966.Leaf86Select
open Finset Polynomial
open K1_14 (Equation)
open K1_14_3 (Surface Parent SeedField SeedClosure ProjectedProduct)
open scoped Classical
noncomputable section

theorem lift_two {S:Finset Surface} {G:Pade.Row SeedField} (s o:Finset Pade.Native.Sep)
    (v:Pade.Native.Sep→Pade.Native.Sep) (dis:Disjoint s o)
    (hits:∀ z∈s,Pade.Native.sheets S z (v z) ∧ (G.map (algebraMap SeedField Pade.Native.Sep)).err v z=0)
    (miss:∀ z∈o,Pade.Native.sheets S z (v z) ∧ (G.map (algebraMap SeedField Pade.Native.Sep)).err v z≠0) :
    ∃ ys off : Finset SeedClosure, ∃ w : SeedClosure→SeedClosure,
      ys.card=s.card ∧ off.card=o.card ∧ Disjoint ys off ∧
      (∀ z∈ys,(∃ q∈S,K1_14_3.OnSeedFibre q z (w z)) ∧ (G.map (algebraMap SeedField SeedClosure)).err w z=0) ∧
      (∀ z∈off,(∃ q∈S,K1_14_3.OnSeedFibre q z (w z)) ∧ (G.map (algebraMap SeedField SeedClosure)).err w z≠0) := by
  classical
  let emb : Pade.Native.Sep →+* SeedClosure := (separableClosure SeedField SeedClosure).val.toRingHom
  let velocity (z : SeedClosure) := if H : ∃ y, emb y = z then emb (v H.choose) else 0
  have atPoint (y:Pade.Native.Sep) : velocity (emb y) = emb (v y) := by
    have H : ∃ z, emb z = emb y := ⟨y, rfl⟩
    simp only [velocity, dite_eq_left H, emb.injective H.choose_spec]
  have lift (z : Pade.Native.Sep) :
      (G.map (algebraMap SeedField SeedClosure)).err velocity (emb z) =
        emb ((G.map (algebraMap SeedField Pade.Native.Sep)).err v z) := by
    have lifted (Q : Polynomial SeedField) :
        emb ((Q.map (algebraMap SeedField Pade.Native.Sep)).eval z) =
          (Q.map (algebraMap SeedField SeedClosure)).eval (emb z) := by
      rw [eval_map, eval_map]
      exact (Polynomial.aeval_algHom_apply (separableClosure SeedField SeedClosure).val z Q).symm
    simp only [Pade.Row.err, Pade.Row.map, atPoint, map_sub, map_mul, lifted]
  refine ⟨s.image emb,o.image emb,velocity,card_image_of_injective _ emb.injective,
    card_image_of_injective _ emb.injective,?_,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro z hz ho
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp ho
    exact Finset.disjoint_left.mp dis hx (emb.injective eq ▸ hy)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [lift,atPoint,(hits z hz).2,map_zero]
    exact ⟨(Pade.Native.sheets_iff S z (v z)).mp (hits z hz).1,rfl⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [lift,atPoint]
    exact ⟨(Pade.Native.sheets_iff S z (v z)).mp (miss z hz).1,
      (map_ne_zero_iff emb emb.injective).mpr (miss z hz).2⟩

theorem select {e a off : ℕ} (S : Finset Surface) (has : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) {f : Equation} (whole : ProjectedProduct S f) (degree : e ≤ f.natDegree)
    {G : Pade.Row SeedField} (grade : G.graphDegree = a)
    (control : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (off + a)) :
    ∃ n:ℕ, e-off≤n ∧ n≤e ∧ ∀ x y:ℕ, x≤n → y≤e-n →
      ∃ s o : Finset SeedClosure, ∃ v : SeedClosure→SeedClosure,
      s.card=x ∧ o.card=y ∧ Disjoint s o ∧
      (∀ z∈s,(∃ q∈S,K1_14_3.OnSeedFibre q z (v z)) ∧ (G.map (algebraMap SeedField SeedClosure)).err v z=0) ∧
      (∀ z∈o,(∃ q∈S,K1_14_3.OnSeedFibre q z (v z)) ∧ (G.map (algebraMap SeedField SeedClosure)).err v z≠0) := by
  classical
  obtain ⟨f', T, v, pr, size, sheets⟩ := Pade.Native.projected_sheets S has geo
  let on := T.filter (fun y => (G.map (algebraMap SeedField Pade.Native.Sep)).err v y = 0)
  let away := T \ on
  have bad : ∀ y∈away,Pade.Native.sheets S y (v y) ∧
      (G.map (algebraMap SeedField Pade.Native.Sep)).err v y ≠ 0 := by
    intro y hy
    obtain ⟨mem, no⟩ := mem_sdiff.mp hy
    exact ⟨sheets y mem, fun zero => no (mem_filter.mpr ⟨mem, zero⟩)⟩
  have miss := control away v bad
  rw [Pade.Row.degree_map, grade] at miss
  have total : on.card + away.card = T.card := by
    rw [Nat.add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have sz : e ≤ T.card := degree.trans_eq ((NearTerminal.same_degree whole pr).trans size.symm)
  refine ⟨min e on.card,by omega,by omega,?_⟩
  intro x y hx hy
  obtain ⟨s,sub,ns⟩ := exists_subset_card_eq (show x ≤ on.card by omega)
  obtain ⟨o,other,no⟩ := exists_subset_card_eq (show y ≤ away.card by omega)
  have dis : Disjoint s o := Finset.disjoint_left.mpr fun _ hz ho =>
    (mem_sdiff.mp (other ho)).2 (sub hz)
  rw [←ns,←no]
  apply lift_two s o v dis _ (fun z hz => bad z (other hz))
  intro z hz
  obtain ⟨mem,good⟩ := mem_filter.mp (sub hz)
  exact ⟨sheets z mem,good⟩

end
end Research6966.Leaf86Select
