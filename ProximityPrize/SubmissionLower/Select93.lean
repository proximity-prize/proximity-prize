/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Rows93
import ProximityPrize.SubmissionLower.JointCompat93
import ProximityPrize.SubmissionLower.Leaf86Select

/- Select a smaller family of on and off contacts using the certified
staircase. Sheet transport adapts Select6990 via gunjoh001's Leaf86Select,
8991a39f (Apache-2.0). Codex GPT-6 math lane. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace Research6966.Five93
open Finset Polynomial
open K1 (K I)
open K1_14 (Equation L graphEval atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedField SeedClosure ProjectedProduct)
open K1_14_4 (seedDegree)
open Koala6993.Middle93 (grade93 content93 LocalWidth93 joint93)
open scoped Classical
noncomputable section

private theorem selectSheets {bound e a c:ℕ} (parents:Finset Surface)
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

def contentRow : ℕ → List ℕ
  | 40 => [0,7, 8, 9, 10, 11, 12, 13]
  | 41 => [0,8, 9, 10, 11, 12, 13, 11]
  | 42 => [0,9, 10, 11, 12, 13, 13, 10]
  | 43 => [0,10, 11, 12, 13, 14, 11, 9]
  | 44 => [0,11, 12, 13, 14, 13, 11, 9]
  | 45 => [0,12, 13, 14, 15, 12, 10, 8]
  | 46 => [0,13, 14, 15, 15, 12, 9, 8]
  | 47 => [0,14, 15, 16, 14, 11, 9, 8]
  | 48 => [0,15, 16, 17, 13, 11, 9, 7]
  | 49 => [0,16, 17, 16, 13, 10, 9, 7]
  | 50 => [0,17, 18, 16, 12, 10, 8, 7]
  | 51 => [0,18, 19, 15, 12, 10, 8, 7]
  | 52 => [0,19, 19, 14, 11, 9, 8, 7]
  | 53 => [0,20, 18, 14, 11, 9, 8, 7]
  | 54 => [0,21, 17, 14, 11, 9, 8, 6]
  | 55 => [0,24, 17, 13, 11, 9, 7, 6, 7, 8]
  | _ => []

def limit (e a:ℕ) : ℕ := (contentRow e).getD a 0
def top (_e:ℕ) := 6
def fits (a n o:ℕ) : Bool :=
  (stairs a).any fun p => Nat.ble p.1 n && Nat.ble p.2 o

def Check (e:ℕ) : Prop :=
  ∀ a:Fin 10, 1≤a.val → a.val≤grade93 e →
    (a.val≤limit e a.val+1 ∧ limit e a.val≤24 ∧
      (a.val≤limit e a.val → a.val≤top e)) ∧
    ∀ n:Fin 56, e-content93 e a.val+a.val ≤ n.val →
      n.val+limit e a.val<e+a.val → fits a.val n.val (e-n.val)=true

private theorem check40 : Check 40 := by unfold Check; decide +kernel
private theorem check41 : Check 41 := by unfold Check; decide +kernel
private theorem check42 : Check 42 := by unfold Check; decide +kernel
private theorem check43 : Check 43 := by unfold Check; decide +kernel
private theorem check44 : Check 44 := by unfold Check; decide +kernel
private theorem check45 : Check 45 := by unfold Check; decide +kernel
private theorem check46 : Check 46 := by unfold Check; decide +kernel
private theorem check47 : Check 47 := by unfold Check; decide +kernel
private theorem check48 : Check 48 := by unfold Check; decide +kernel
private theorem check49 : Check 49 := by unfold Check; decide +kernel
private theorem check50 : Check 50 := by unfold Check; decide +kernel
private theorem check51 : Check 51 := by unfold Check; decide +kernel
private theorem check52 : Check 52 := by unfold Check; decide +kernel
private theorem check53 : Check 53 := by unfold Check; decide +kernel
private theorem check54 : Check 54 := by unfold Check; decide +kernel
private theorem check55 : Check 55 := by unfold Check; decide +kernel

theorem checked {e:ℕ} (left:40≤e) (right:e≤55) : Check e := by
  interval_cases e
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55

theorem refine93 {h:ℕ} (lo:2412≤h) (hi:h≤2669)
    {Dta:PoleData h} (Crt:CRTLift Dta) (word:I→L)
    {parents:Finset Surface} (live:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179506 Research6966.AxisNarrow93.envelope q)
    {f:Equation} (pr:ProjectedProduct parents f) {e:ℕ} (left:40≤e) (right:e≤55)
    (deg:e≤f.natDegree) (G:Pade.Row SeedField) (gp:G.primitive) (cap:G.graphDegree≤grade93 e)
    (coarse:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
      (content93 e G.graphDegree)) :
    G.graphDegree ≤ top e ∧ limit e G.graphDegree ≤ 24 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep))
        (Pade.Native.sheets parents) (limit e G.graphDegree) := by
  have ap:1≤G.graphDegree := (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..)
  have small:G.graphDegree≤9:=cap.trans (by unfold grade93;split <;> decide)
  have tests:=checked left right ⟨G.graphDegree,by omega⟩ ap cap
  have limits : G.graphDegree≤limit e G.graphDegree+1 ∧ limit e G.graphDegree≤24 ∧
      (G.graphDegree≤limit e G.graphDegree → G.graphDegree≤top e) := tests.1
  have gap : content93 e G.graphDegree ≤ e := by unfold content93; split <;> omega
  have sharp : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep))
      (Pade.Native.sheets parents) (limit e G.graphDegree) := by
    by_contra bad
    obtain ⟨n,low,high,take⟩ := selectSheets parents live geo pr deg gap G gp rfl coarse bad
    have ok : fits G.graphDegree n (e-n)=true := tests.2 ⟨n,by omega⟩ low high
    unfold fits at ok
    obtain ⟨p,mem,both⟩:=List.any_eq_true.mp ok
    simp only [Bool.and_eq_true,Nat.ble_eq] at both
    obtain ⟨mode,paid⟩:=realized ap small p mem
    obtain ⟨s,o,v,ns,no,dis,hit,away⟩:=take p.1 p.2 both.1 both.2
    have noPair:=blocked lo hi Crt word (envelope:=Research6966.AxisNarrow93.envelope)
      (by unfold TerminalBanks.inside; decide) geo pass pr (by omega) paid
    exact noPair (G.map (algebraMap SeedField SeedClosure))
      ((G.primitive_map _).mpr gp) (by rw [Pade.Row.degree_map]) s o v ns no dis hit away
  have base:=sharp ∅ (fun _=>0) (by simp)
  rw [Pade.Row.degree_map,card_empty,zero_add] at base
  exact ⟨limits.2.2 base,limits.2.1,sharp⟩

/-- All projected degrees. The high branch uses just 55 of the sheets. -/
theorem packet93 {mx:ℕ} {u:P1.Words} {del:Finset I} {M:P1.ModelAt mx u del}
    {Γ:Finset K} {F:P1.FamilyAt 179506 M Γ} {D:PoleData M.overhead.toNat} (Crt:CRTLift D)
    (word:I→L) (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2669)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179506 Research6966.AxisNarrow93.envelope q)
    (localW:LocalWidth93 parents)
    {f:Equation} (pr:ProjectedProduct parents f)
    (sc:seedDegree f≤60000) {T:Finset K} (sub:T⊆Γ)
    (roots:∀ z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0) :
    T.card+152700000000000000≤274740684965377448 ∨
    (40≤f.natDegree ∧ ∃ G:Pade.Row SeedField,G.primitive ∧ G.graphDegree≤top (min f.natDegree 55) ∧
      limit (min f.natDegree 55) G.graphDegree ≤ 24 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
        (limit (min f.natDegree 55) G.graphDegree)) := by
  rcases joint93 (F:=F) Crt word lo hi geo pass localW pr sc sub roots with paid|⟨dg,G,gp,cap,ctl⟩
  · exact Or.inl paid
  have live : parents.Nonempty := by
    by_contra empty
    have dvd := NativeOrdinateMass.divides_of_member (D:=1) pr (fun q h => False.elim (empty ⟨q,h⟩))
    have zero := natDegree_le_of_dvd dvd (one_ne_zero : (1:Equation) ≠ 0)
    simp only [natDegree_one] at zero
    omega
  refine Or.inr ⟨dg,G,gp,refine93 lo hi Crt word live geo pass pr
    (e:=min f.natDegree 55) (by omega) (min_le_right ..) (min_le_left ..) G gp ?_ ?_⟩
  · have eq:grade93 (min f.natDegree 55)=grade93 f.natDegree := by
      unfold grade93; split_ifs <;> omega
    rw [eq]; exact cap
  · have eq:content93 (min f.natDegree 55) G.graphDegree=content93 f.natDegree G.graphDegree := by
      unfold content93; split_ifs <;> omega
    rw [eq]
    exact ctl

#print axioms checked
#print axioms refine93
#print axioms packet93
end
end Research6966.Five93
