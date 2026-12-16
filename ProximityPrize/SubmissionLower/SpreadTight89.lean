import ProximityPrize.SubmissionLower.Mix86Refine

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


theorem tighten90 {e a c k:ℕ} (minK:a≤k) (parents:Finset Surface)
    (nonempty:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    {f:Equation} (prod:ProjectedProduct parents f) (deg:e≤f.natDegree) (gap:c≤e)
    (cases:∀ z:ℕ,k<z → z≤c → Blocked parents e a z)
    (G:Pade.Row SeedField) (gp:G.primitive) (grade:G.graphDegree=a)
    (coarse:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents) c) :
    Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents) k := by
  classical
  intro B w bad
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
  rw [Pade.Row.degree_map] at limit ⊢
  have size : away.card + on.card = U.card := card_sdiff_add_card_eq_card (filter_subset _ _)

  by_contra fail
  have block := cases (away.card+a) (by omega) (by omega)
  have meet : Disjoint on away := Finset.disjoint_left.mpr fun _ hy hn => (mem_sdiff.mp hn).2 hy
  have hits : ∀ y∈on,Pade.Native.sheets parents y (v y) ∧
      (G.map (algebraMap SeedField Pade.Native.Sep)).err v y=0 := by
    intro y hy
    obtain ⟨mem,yes⟩ := mem_filter.mp hy
    exact ⟨point y mem,yes⟩
  obtain ⟨ys,out,u,sn,onum,apart,good,miss⟩ := Leaf86Select.lift_two on away v meet hits off
  exact block (G.map (algebraMap SeedField SeedClosure))
    ((G.primitive_map _).mpr gp) ((Pade.Row.degree_map _ G).trans grade)
    ys out u (by omega) (by omega) apart good miss


end
end Research6966.Mix86
