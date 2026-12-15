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

def Blocked (parents:Finset Surface) (e a z:ℕ) : Prop :=
  ∀ (G:Pade.Row SeedClosure), G.primitive → G.graphDegree=a →
    ∀ (ys off:Finset SeedClosure)(v:SeedClosure→SeedClosure),
      ys.card=e-z+a → off.card=z-a → Disjoint ys off →
      (∀ y∈ys,(∃q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ G.err v y=0) →
      (∀ y∈off,(∃q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ G.err v y≠0) → False

theorem blocked_of_excluded {h A e:ℕ} (hp:0<h) (hl:h≤131070) (hc:h<K1.p) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (top:0<s.m*A) (small:s.m*A<K1.p)
    (hbox:U 0+U 1≤s.U) (bs:s.B<K1.p) (width:s.B*(131071-h)≤s.m*A)
    {nodes moment:ℕ} (nodeCap:P1_7_1.nodeRows s≤nodes) (poleCap:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    {f:K1_14.Equation} (prod:ProjectedProduct parents f) (ep:0<e) (deg:e≤f.natDegree)
    {a z n:ℕ} (le:n≤e-z+a) (ex:PadeCutoff.excluded A h e a n s U nodes moment) :
    Blocked parents e a z := by
  intro G gp ga ys off v count _ _ hits _
  obtain ⟨kept,sub,ny⟩ := exists_subset_card_eq (show n ≤ ys.card by omega)
  have no := PadeCutoff.not_excluded hp hl hc Crt word U fits top small hbox bs width
    nodeCap poleCap geo pass prod ep deg kept v gp (fun y hy => hits y (sub hy))
  rw [ny,ga] at no
  exact no ex

private theorem extend_cases {e c amax c' amax':ℕ}
    (parents:Finset Surface) (nonempty:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    {f:Equation} (prod:ProjectedProduct parents f) (deg:e≤f.natDegree) (gap:2*c'<e)
    (cases:∀ a z:ℕ,1≤a → a≤amax' → a≤z → z≤c' → (amax<a ∨ c<z) → Blocked parents e a z)
    (G:Pade.Row SeedField) (gp:G.primitive) (small:G.graphDegree≤amax')
    (coarse:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents) c')
    (B:Finset Pade.Native.Sep) (w:Pade.Native.Sep→Pade.Native.Sep)
    (bad:∀ y∈B,Pade.Native.sheets parents y (w y) ∧ (G.map (algebraMap SeedField Pade.Native.Sep)).err w y≠0) :
    G.graphDegree≤amax ∧ B.card+(G.map (algebraMap SeedField Pade.Native.Sep)).graphDegree≤c := by
  classical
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
  have ap : 1≤G.graphDegree := by unfold Pade.Row.graphDegree; omega
  by_contra fail
  have issue : amax<G.graphDegree ∨ c<away.card+G.graphDegree := by omega
  have block := cases G.graphDegree (away.card+G.graphDegree) ap small (by omega) limit issue
  have meet : Disjoint on away := Finset.disjoint_left.mpr fun _ hy hn => (mem_sdiff.mp hn).2 hy
  have hits : ∀ y∈on,Pade.Native.sheets parents y (v y) ∧
      (G.map (algebraMap SeedField Pade.Native.Sep)).err v y=0 := by
    intro y hy
    obtain ⟨mem,yes⟩ := mem_filter.mp hy
    exact ⟨point y mem,yes⟩
  obtain ⟨ys,out,u,sn,onum,apart,good,miss⟩ := Leaf86Select.lift_two on away v meet hits off
  exact block (G.map (algebraMap SeedField SeedClosure))
    ((G.primitive_map _).mpr gp) (Pade.Row.degree_map _ G)
    ys out u (by omega) (by omega) apart good miss

theorem counted_packet {h A e c amax c' amax':ℕ} (hp:0<h) (hl:h≤131070) (hc:h<K1.p) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (top:0<s.m*A) (small:s.m*A<K1.p)
    (hbox:U 0+U 1≤s.U) (bs:s.B<K1.p) (width:s.B*(131071-h)≤s.m*A)
    {nodes moment:ℕ} (nodeCap:P1_7_1.nodeRows s≤nodes) (poleCap:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    (parents:Finset Surface) (nonempty:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q) (large:2≤e) (gap:2*c'<e)
    (partialPrice:∀ a,amax'<a → a≤c' → PadeCutoff.excluded A h e a (e-c'+a) s U nodes moment)
    (full:∀ a,e+1-(e+1)/2≤a → a≤e-c' → PadeCutoff.excluded A h e a e s U nodes moment)
    (cases:∀ {f:K1_14.Equation},ProjectedProduct parents f → e≤f.natDegree →
      ∀ a z:ℕ,1≤a → a≤amax' → a≤z → z≤c' → (amax<a ∨ c<z) → Blocked parents e a z) :
    ∃ f:K1_14.Equation, ProjectedProduct parents f ∧
      (f.natDegree<e ∨ ∃ G:Pade.Row K1_14_3.SeedField,G.primitive ∧
        G.graphDegree≤amax ∧ Pade.Controls (G.map (algebraMap _ Pade.Native.Sep))
          (Pade.Native.sheets parents) c) := by
  classical
  obtain ⟨f,prod,coarse⟩ := PadeCutoff.counted_packet hp hl hc Crt word U fits top small hbox bs
    width nodeCap poleCap parents nonempty geo pass large gap partialPrice full
  refine ⟨f,prod,?_⟩
  by_cases low : f.natDegree<e
  · exact Or.inl low
  obtain ⟨G,gp,size,control⟩ := coarse.resolve_left low
  have high : e≤f.natDegree := Nat.le_of_not_gt low
  have localize := extend_cases parents nonempty geo prod high gap (cases prod high) G gp size control
  refine Or.inr ⟨G,gp,?_,?_⟩
  · exact (localize ∅ (fun _=>0) (by simp)).1
  · exact fun B w bad => (localize B w bad).2

end
end Research6966.Mix86
