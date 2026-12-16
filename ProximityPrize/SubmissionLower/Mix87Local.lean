import ProximityPrize.SubmissionLower.Mix86Refine

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace Research6966.Mix87
open Finset Polynomial
open K1_14 (Equation Seeds)
open K1_14_3 (Surface Parent SeedField SeedClosure ProjectedProduct)
open scoped Classical
noncomputable section

private theorem lift_local {S:Finset Surface} {G:Pade.Row Pade.Native.Sep} (s o:Finset Pade.Native.Sep)
    (v:Pade.Native.Sep→Pade.Native.Sep) (dis:Disjoint s o)
    (hits:∀ z∈s,Pade.Native.sheets S z (v z) ∧ G.err v z=0)
    (miss:∀ z∈o,Pade.Native.sheets S z (v z) ∧ G.err v z≠0) :
    ∃ ys off : Finset SeedClosure, ∃ w : SeedClosure→SeedClosure,
      ys.card=s.card ∧ off.card=o.card ∧ Disjoint ys off ∧
      (∀ z∈ys,(∃ q∈S,K1_14_3.OnSeedFibre q z (w z)) ∧ (G.map ((separableClosure SeedField SeedClosure).val.toRingHom)).err w z=0) ∧
      (∀ z∈off,(∃ q∈S,K1_14_3.OnSeedFibre q z (w z)) ∧ (G.map ((separableClosure SeedField SeedClosure).val.toRingHom)).err w z≠0) := by
  classical
  let emb : Pade.Native.Sep →+* SeedClosure := (separableClosure SeedField SeedClosure).val.toRingHom
  let velocity (z : SeedClosure) := if H : ∃ y, emb y = z then emb (v H.choose) else 0
  have atPoint (y:Pade.Native.Sep) : velocity (emb y) = emb (v y) := by
    have H : ∃ z, emb z = emb y := ⟨y, rfl⟩
    simp only [velocity, dite_eq_left H, emb.injective H.choose_spec]
  have lift (z : Pade.Native.Sep) :
      (G.map ((separableClosure SeedField SeedClosure).val.toRingHom)).err velocity (emb z) =
        emb (G.err v z) := by
    simp only [Pade.Row.err,Pade.Row.map,atPoint,map_sub,map_mul,eval_map_apply,emb]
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


theorem classify {e c amax:ℕ} (parents:Finset Surface) (nonempty:parents.Nonempty)
    (geo:∀ q∈parents,Parent q) {f:Equation} (whole:ProjectedProduct parents f)
    (deg:e≤f.natDegree) (large:2≤e) (gap:2*c<e)
    (cases:∀ a z:ℕ,1≤a → a≤z → z≤(e+1)/2 → (amax<a ∨ c<z) → Mix86.Blocked parents e a z) :
    ∃ G:Pade.Row SeedField, G.primitive ∧ G.graphDegree≤amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents) c := by
  classical
  let emb:K1_14.L→+*SeedField := ((algebraMap Seeds SeedField).comp MvPolynomial.C).comp
    (algebraMap K1_14.L K1_14.FX)
  have : Infinite SeedField:=Infinite.of_injective emb emb.injective
  have : Infinite Pade.Native.Sep := Infinite.of_injective (algebraMap SeedField Pade.Native.Sep)
    (algebraMap SeedField Pade.Native.Sep).injective
  have initial : ∃ (s:Finset Pade.Native.Sep) (v:Pade.Native.Sep→Pade.Native.Sep),
      s.card=e ∧ ∀y∈s,Pade.Native.sheets parents y (v y) := by
    obtain ⟨f',T,slope,pf,sz,pts⟩:=Pade.Native.projected_sheets parents nonempty geo
    have cover : e ≤ T.card := deg.trans_eq ((NearTerminal.same_degree whole pf).trans sz.symm)
    obtain ⟨s,sub,n⟩:=exists_subset_card_eq cover
    exact ⟨s,slope,n,fun y hy=>pts y (sub hy)⟩
  obtain ⟨R,rp,degree,ctrl⟩ := Pade.global_of_local (Pade.Native.sheets parents) e c amax gap initial (by
    intro s v se allSheets
    obtain ⟨l,lp,upper,⟨G,t,gp,sub,gdeg,kept,gh⟩,_⟩ :=
      Pade.interpolation_alternatives s v (by omega)
    have outside : Pade.misses G v s ⊆ s\t := by
      intro x hx
      obtain ⟨xs,no⟩:=mem_filter.mp hx
      exact mem_sdiff.mpr ⟨xs,fun xt=>no (gh x xt)⟩
    have bound:=card_le_card outside
    have sum:=card_sdiff_add_card_eq_card sub
    refine ⟨G,gp,?_⟩
    let bad := Pade.misses G v s
    let good := s \ bad
    have inc : bad ⊆ s := filter_subset _ _
    have count : good.card + bad.card = s.card := card_sdiff_add_card_eq_card inc
    have dis : Disjoint good bad := Finset.disjoint_left.mpr fun _ hy hn => (mem_sdiff.mp hy).2 hn
    have pos : 1≤G.graphDegree := by unfold Pade.Row.graphDegree; omega
    by_contra fail
    have above : amax<G.graphDegree ∨ c<bad.card+G.graphDegree := by dsimp [bad]; omega
    have maxz : bad.card+G.graphDegree ≤ (e+1)/2 := by dsimp [bad]; omega
    have block := cases G.graphDegree (bad.card+G.graphDegree) pos (by omega) maxz above
    have hits : ∀ y∈good,Pade.Native.sheets parents y (v y) ∧ G.err v y=0 := by
      intro y hy
      obtain ⟨mem,yes⟩:=mem_sdiff.mp hy
      exact ⟨allSheets _ mem, Classical.byContradiction fun no => yes (mem_filter.mpr ⟨mem,no⟩)⟩
    have miss : ∀ y∈bad,Pade.Native.sheets parents y (v y) ∧ G.err v y≠0 := by
      intro y hy
      obtain ⟨mem,no⟩:=mem_filter.mp hy
      exact ⟨allSheets _ mem,no⟩
    obtain ⟨ys,out,u,sn,onum,apart,yes,no⟩ := lift_local good bad v dis hits miss
    let h := (separableClosure SeedField SeedClosure).val.toRingHom
    exact block (G.map h) ((G.primitive_map _).mpr gp) (Pade.Row.degree_map _ G)
      ys out u (by omega) (by omega) apart yes no)
  obtain ⟨G,gp,size,gc⟩:=Pade.descend_control (K:=SeedField) (Pade.Native.sheets parents) e c gap initial
    (fun σ _ _ h=>Pade.Native.stable parents σ h) rp ctrl
  exact ⟨G,gp,size.le.trans degree,gc⟩

end
end Research6966.Mix87
