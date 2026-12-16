import ProximityPrize.SubmissionLower.Leaf86Select

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace Research6966.Mix86
open Finset Polynomial
open K1_14 (Equation Shape L)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedField SeedClosure ProjectedProduct)
open scoped Classical
noncomputable section


theorem select6990 {bound e a c:ℕ} (parents:Finset Surface)
    (nonempty:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    {f:Equation} (prod:ProjectedProduct parents f) (deg:e≤f.natDegree) (gap:c≤e)
    (G:Pade.Row SeedField) (gp:G.primitive) (grade:G.graphDegree=a)
    (coarse:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents) c)
    (fail : ¬ Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents) bound) :
    ∃ n:ℕ, e-c+a≤n ∧ n+bound<e+a ∧ ∀ x y:ℕ, x≤n → y≤e-n →
      ∃ s o : Finset SeedClosure, ∃ v : SeedClosure→SeedClosure,
      s.card=x ∧ o.card=y ∧ Disjoint s o ∧
      (∀ z∈s,(∃ q∈parents,K1_14_3.OnSeedFibre q z (v z)) ∧ (G.map (algebraMap SeedField SeedClosure)).err v z=0) ∧
      (∀ z∈o,(∃ q∈parents,K1_14_3.OnSeedFibre q z (v z)) ∧ (G.map (algebraMap SeedField SeedClosure)).err v z≠0) := by
  classical
  unfold Pade.Controls at fail
  push Not at fail
  obtain ⟨B,w,bad,hOver⟩ := fail
  have bsize := coarse B w bad
  obtain ⟨f',T,slope,pf,sz,pts⟩ := Pade.Native.projected_sheets parents nonempty geo
  have cover : e ≤ T.card := deg.trans_eq ((NearTerminal.same_degree prod pf).trans sz.symm)
  obtain ⟨kept,sub,ny⟩ := exists_subset_card_eq (show e-B.card ≤ (T \ B).card by
    have parts := card_sdiff_add_card_inter T B
    have overlap : (T ∩ B).card ≤ B.card := card_le_card inter_subset_right
    omega)
  have dis : Disjoint B kept := Finset.disjoint_left.mpr fun _ hb hy => (mem_sdiff.mp (sub hy)).2 hb
  let U := B ∪ kept
  let v (y:Pade.Native.Sep) := if y∈B then w y else slope y
  have tot : U.card = e := by
    dsimp only [U]
    rw [card_union_of_disjoint dis,ny]
    omega
  have point : ∀ y∈U,Pade.Native.sheets parents y (v y) := by
    intro y hy
    by_cases h : y∈B
    · simpa only [v,ite_eq_left h] using (bad y h).1
    · have hy' := (mem_union.mp hy).resolve_left h
      simpa only [v,ite_eq_right h] using pts y (mem_sdiff.mp (sub hy')).1
  let on := U.filter (fun y => (G.map (algebraMap SeedField Pade.Native.Sep)).err v y=0)
  let away := U \ on
  have off : ∀ y∈away,Pade.Native.sheets parents y (v y) ∧
      (G.map (algebraMap SeedField Pade.Native.Sep)).err v y≠0 := by
    intro y hy
    obtain ⟨mem,no⟩ := mem_sdiff.mp hy
    exact ⟨point y mem,fun zero => no (mem_filter.mpr ⟨mem,zero⟩)⟩
  have retain : B.card ≤ away.card := by
    apply card_le_card
    intro y hy
    refine mem_sdiff.mpr ⟨mem_union_left _ hy,?_⟩
    intro fit
    have zero := (mem_filter.mp fit).2
    have eq : v y = w y := ite_eq_left hy
    apply (bad y hy).2
    simpa only [Pade.Row.err,eq] using zero
  have limit := coarse away v off
  rw [Pade.Row.degree_map] at limit hOver
  have size : away.card + on.card = U.card := card_sdiff_add_card_eq_card (filter_subset _ _)

  refine ⟨on.card,by omega,by omega,?_⟩
  intro x y hx hy
  obtain ⟨s,sub,ns⟩ := exists_subset_card_eq (show x ≤ on.card by omega)
  obtain ⟨o,other,no⟩ := exists_subset_card_eq (show y ≤ away.card by omega)
  have dis : Disjoint s o := Finset.disjoint_left.mpr fun _ hz ho =>
    (mem_sdiff.mp (other ho)).2 (sub hz)
  rw [←ns,←no]
  apply Leaf86Select.lift_two s o v dis _ (fun z hz => off z (other hz))
  intro z hz
  obtain ⟨mem,good⟩ := mem_filter.mp (sub hz)
  exact ⟨point z mem,good⟩

end
#print axioms select6990
end Research6966.Mix86
