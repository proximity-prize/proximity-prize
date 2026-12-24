-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary037

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- DobbyTightGeometry71 -/
section
section Z6969Source2537
set_option autoImplicit true
section Merged_R6960MainGeometryFee
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarDobbyTightMainGeometry
open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient ODE)
open K1_14_2_2 (mass mass_mono ODECaps)
open K1_14_3 (Surface Parent)
open P1_7_4 (ODEGuard Mass massQ dotQ dotQ_mono_mass massQ_mono dotQ_scale_add)
open HighCore82268JointRank (fixed_fee_linear)
open FarDobbyTightRescueGeometry (Model Family OnMark OnSurface SurfacePass word curveMarks mem_curveMarks
  curve_tariff rated_curve_count fixedFee lambda mu tau)
open Lower6960.FarDobbyTightRescueGeometry (fixedFee_eq)
open scoped Classical BigOperators
def Initial.rankMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>∃ J∈ini.rankExit,OnMark R.family J γ)
theorem Initial.rank_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) (hi : M.E.natDegree≤5222) :
    (ini.rankMarks.card : ℚ)≤dotQ rankWeight (massQ ini.rankExit)+rankRound := by
  let S := ini.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E,caps,roots⟩ := ini.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ initialCap k :=
    (mass_mono (subset_union_left : S⊆ini.rankExit∪ini.parents) k).trans (ini.fits k)
  have hBm : B≤mass S 2+2 := max_le (by omega) (by omega)
  have hJm : J≤mass S 1+1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB : B≤rankB := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ : J≤rankJ := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
  have hB2 : 2≤B := le_max_left _ _
  have hJ1 : 1≤J := le_max_left _ _
  have hJB : J≤B := max_le (by omega) (min_le_right _ _)
  have degree : E.natDegree≤B := by
    have top : E.coeff E.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr caps.1
    have hn : (E.coeff E.natDegree).coeff (E.coeff E.natDegree).natDegree≠0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr top
    exact (Nat.le_add_left _ _).trans ((caps.2.2 _ _ hn).trans (le_max_right _ _))
  have ocaps : ODECaps E B J := ⟨caps.1,(le_min caps.2.1 degree).trans (le_max_right _ _),
    fun j i hz => (caps.2.2 j i hz).trans (le_max_right _ _)⟩
  obtain ⟨small,cJ,cB⟩ := rank_guard
  have guard : ODEGuard B J := ⟨hB2,hJ1,hJB,hB.trans_lt small⟩
  have count : ini.rankMarks.card≤fixedFee B J :=
    FarDobbyTightRescueGeometry.fixed_count R.family hi guard E ocaps (filter_subset _ _)
      (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
  have lin := fixed_fee_linear lambda mu tau pivot (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hJB hB hJ
  have fee : (fixedFee B J : ℚ) ≤
      rankWeight 1 * J + rankWeight 2 * B + 2*lambda*pivot^2+1 := by
    rw [fixedFee_eq]
    exact lin
  have hJq : (J : ℚ)≤(mass S 1 : ℚ)+1 := by exact_mod_cast hJm
  have hBq : (B : ℚ)≤(mass S 2 : ℚ)+2 := by exact_mod_cast hBm
  have hjfee := mul_le_mul_of_nonneg_left hJq cJ
  have hbfee := mul_le_mul_of_nonneg_left hBq cB
  have hdot : dotQ rankWeight (massQ ini.rankExit) =
      rankWeight 1 * (mass S 1 : ℚ)+rankWeight 2 * (mass S 2 : ℚ) := by
    simp [dotQ,rankWeight,massQ,Fin.sum_univ_succ,S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [hdot,rankRound]
  linarith only [hjfee,hbfee]
private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ)≤q) : a≤q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)
theorem CutBooks.curve_bin_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hiM : M.E.natDegree≤5222) {i : ℕ} (hi : i<17) :
    ((curveMarks R.family (C.cover i)).card : ℚ)≤
      dotQ (lossWeight i) (massQ (ini.lost i))+((C.cover i).cost 0 : ℚ) := by
  have global : ((C.cover i).cost 0 : ℚ)≤seedLimit :=
    (single_le_sum (fun j _=>Nat.cast_nonneg (α:=ℚ) ((C.cover j).cost 0))
      (mem_range.mpr hi)).trans C.seed_bill
  have localCap : ((C.cover i).cost 0 : ℚ)≤ dotQ (cutWeight 0 i) (history i) :=
    (C.costQ hi 0).trans (dotQ_mono_mass (fun _=>Nat.cast_nonneg _)
      (fun k=>(massQ_mono sdiff_subset k).trans (ini.cap_live hi k)))
  have prime : (C.cover i).cost 0 < p := by exact_mod_cast global.trans_lt seed_limit_small
  obtain ⟨ok,degree⟩ := rate_spec hi
  have count := rated_curve_count R.family (curve_tariff R.family hiM) ok (C.cover i)
    global ((min_le_min le_rfl localCap).trans degree) prime
  calc
    _ ≤ (degreeRate i : ℚ)*((C.cover i).cost 0 : ℚ) +
          (heightRate i : ℚ)*((C.cover i).cost 1 : ℚ)+((C.cover i).cost 0 : ℚ) := count
    _ ≤ (degreeRate i : ℚ)*dotQ (cutWeight 0 i) (massQ (ini.lost i)) +
          (heightRate i : ℚ)*dotQ (cutWeight 1 i) (massQ (ini.lost i)) +
          ((C.cover i).cost 0 : ℚ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.costQ hi 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (C.costQ hi 1) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by rw [dotQ_scale_add]; rfl
def CutBooks.lossMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R} (C : CutBooks ini) :
    Finset K := ini.rankMarks ∪ (range 17).biUnion (fun i=>curveMarks R.family (C.cover i))
theorem CutBooks.loss_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hi : M.E.natDegree≤5222) : C.lossMarks.card ≤ (lossLimit).ceil.toNat := by
  apply card_round
  have cum : (C.lossMarks.card : ℚ) ≤ (ini.rankMarks.card : ℚ) +
      ∑ i∈range 17,((curveMarks R.family (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ ini.rankMarks.card +
      ∑ i∈range 17,(curveMarks R.family (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have sum_cuts := sum_le_sum (fun _ mem=>C.curve_bin_count hi (mem_range.mp mem))
    (s:=range 17)
  rw [sum_add_distrib] at sum_cuts
  have both := add_le_add (ini.rank_count hi) sum_cuts
  have joint := ini.joint_bill rankWeight lossWeight
  have seed := C.seed_bill
  have total := cum.trans both
  unfold lossLimit
  linarith only [total,joint,seed]
def Initial.seedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))
def Initial.ordinateMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)
def Initial.contentMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)
def CutBooks.paid {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K :=
  (C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks) ∪ (R.fixedMarks ∪ ini.contentMarks)
theorem CutBooks.paid_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hi : M.E.natDegree≤5222) : C.paid.card≤mainFee := by
  have combined := card_union_le
    ((C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks)) (R.fixedMarks ∪ ini.contentMarks)
  have left := card_union_le (C.lossMarks ∪ C.pointMarks) (ini.seedMarks ∪ ini.ordinateMarks)
  have cuts := card_union_le C.lossMarks C.pointMarks
  have low := card_union_le ini.seedMarks ini.ordinateMarks
  have fixed := card_union_le R.fixedMarks ini.contentMarks
  have loss := C.loss_count hi
  have points := card_round C.point_bill
  have seeds : ini.seedMarks.card ≤ initialSeedLimit := ini.seed_count
  have ordinates : ini.ordinateMarks.card ≤ initialCap 0 := ini.ordinary_count
  have content : ini.contentMarks.card ≤ contentLimit := ini.content_count
  have fixedCard := R.fixed_count hi
  unfold mainFee CutBooks.paid
  omega
theorem Rows.main_prefix {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt)
    (hi : M.E.natDegree≤5222) (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (paid : Finset K) (S : Finset Surface),
      paid.card≤30500000000000000 ∧ (∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈R.marks,γ∈paid ∨ ∃ q∈S,OnSurface F q γ := by
  obtain ⟨ini⟩ := R.initial_cover
  obtain ⟨C⟩ := ini.cutBooks noPole residues
  obtain ⟨S,geom,surface⟩ := ini.terminal_surfaces
  refine ⟨C.paid,S,(C.paid_count hi).trans main_fee_bound,geom,?_⟩
  intro γ hγ
  rcases ini.covers γ hγ with fixed | content | seed | ord | rank | ⟨J,mem,on⟩
  · exact Or.inl (mem_union_right _ (mem_union_left _ fixed))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,content⟩)))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγ,seed⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,ord⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hγ,rank⟩)))))
  · rcases ini.retained_or_lost mem with final | ⟨i,hi,lost⟩
    · exact Or.inr (surface γ hγ ⟨J,final,on⟩)
    · rcases C.covers i hi γ hγ ⟨J,lost,on⟩ with point | ⟨Q,hQ,hmark⟩
      · have mark : γ∈C.pointMarks := mem_biUnion.mpr ⟨i,mem_range.mpr hi,point⟩
        exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ mark)))
      · have mark : γ∈(range 17).biUnion (fun i=>curveMarks R.family (C.cover i)) :=
          mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks (F:=R.family) hγ hQ hmark⟩
        exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ mark))))
end Lower6960.FarDobbyTightMainGeometry
end
end Merged_R6960MainGeometryFee
section Merged_R6960MainGeometryUnion
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.FarDobbyTightMainGeometry
open Finset
open K1 (K)
open K1_14 (jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_3 (Surface Parent ProjectedProduct)
open FarDobbyTightRescueGeometry (Model Family OnSurface SurfacePass word exceptional_prefix)
open scoped Classical
def prefixCap : ℕ := 90400000000000000
theorem Rows.combined_prefix {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt)
    (lo : 1≤M.E.natDegree) (hi : M.E.natDegree≤5222)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (paid : Finset K) (S : Finset Surface),paid.card≤prefixCap ∧
      (∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈Γ,γ∈paid ∨ ∃ q∈S,OnSurface F q γ := by
  obtain ⟨main,left,fee,passing,cover⟩ := R.main_prefix hi noPole residues
  rcases R.out.kind with unit | common
  · refine ⟨main,left,fee.trans (by decide +kernel),passing,?_⟩
    intro γ hγ
    apply cover
    exact mem_filter.mpr ⟨hγ,by simp [unit,jetAt]⟩
  · obtain ⟨rescue,right,cost,retains,rescue_cover⟩ :=
      exceptional_prefix F Crt lo hi noPole residues common
    refine ⟨main∪rescue,left∪right,
      (card_union_le _ _).trans ((Nat.add_le_add fee cost).trans (by decide +kernel)),?_,?_⟩
    · intro q hq
      exact (mem_union.mp hq).elim (passing q) (retains q)
    · intro γ hγ
      let lift (paid' : Finset K) (S' : Finset Surface)
          (hp : paid'⊆main∪rescue) (hs : S'⊆left∪right)
          (on : γ∈paid' ∨ ∃ q∈S',OnSurface F q γ) :
          γ∈main∪rescue ∨ ∃ q∈left∪right,OnSurface F q γ := by
        rcases on with mark | ⟨q,hq,hmark⟩
        · exact Or.inl (hp mark)
        · exact Or.inr ⟨q,hs hq,hmark⟩
      by_cases e : jetAt R.out.exception (M.label γ) (F.scalar γ)=0
      · exact lift rescue right subset_union_right subset_union_right (rescue_cover γ hγ e)
      · exact lift main left subset_union_left subset_union_left
          (cover γ (mem_filter.mpr ⟨hγ,e⟩))
theorem combined_prefix {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.E.natDegree} (Crt : CRTLift D)
    (lo : 1≤M.E.natDegree) (hi : M.E.natDegree≤5222)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (paid : Finset K) (S : Finset Surface),paid.card≤prefixCap ∧
      (∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      (S.Nonempty → ∃ f,ProjectedProduct S f) ∧
      ∀ γ∈Γ,γ∈paid ∨ ∃ q∈S,OnSurface F q γ := by
  obtain ⟨R⟩ := rows F Crt lo hi noPole residues
  obtain ⟨paid,S,fee,geom,cover⟩ := R.combined_prefix lo hi noPole residues
  exact ⟨paid,S,fee,geom,fun hs=>K1_14_3_7.proof S hs (fun q hq=>(geom q hq).1),cover⟩
end Lower6960.FarDobbyTightMainGeometry
end
end Merged_R6960MainGeometryUnion
end Z6969Source2537
section Z7000FarGeo2
set_option autoImplicit true
namespace Research7000.FarDobbyTightTerminalCount
open Polynomial Finset
open K1 (K)
open K1_14 (Equation L atMark jetAt)
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)
open K1_14_3 (Surface Parent ProjectedProduct)
open KoalaRect (axisDegree rectGain_dt71 rectDebit rectSlots)
open KoalaRectAxes (swap)
open Lower6960
open FarDobbyTightRescueGeometry (Model Family SurfacePass terminalShape word)
open FarDobbyTightTerminal (terminalBank witness bank_checked positive)
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
private theorem reject {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : K1.I→L)
    (lo : 1≤h) (hi : h≤5222) {S : Finset Surface}
    (parents : ∀ q∈S, Parent q ∧ SurfacePass Crt w q)
    {f : Equation} (product : ProjectedProduct S f) (e : ℕ)
    (ep : 0<e) (en : e≤f.natDegree) (U d : Fin 2→ℕ)
    (box : U 0+U 1≤terminalShape.U)
    (gain : rectDebit h terminalBank.nodeRows terminalBank.poleMoment U <
      rectGain_dt71 178469 h terminalShape e U d)
    (slots : ∀ r,rectSlots U (axisDegree f) r≤rectSlots U d r) : False := by
  have width : terminalShape.B*125861≤terminalShape.m*178469 := by decide +kernel
  exact (not_le_of_gt gain) (KoalaRect.rectLoss_dt71 (h:=h) (by omega) (by omega)
    (lt_of_le_of_lt hi (by decide)) Crt w 178469 terminalShape U d (by decide) (by decide)
    box bank_checked.moment.2 width bank_checked.nodes.le bank_checked.moment.1 ep
    (fun q hq=>(parents q hq).1) (fun q hq=>(parents q hq).2.original)
    product.primitive.ne_zero en product slots)
private theorem box_guard (i : Fin 75) : (witness i.val).U 0+(witness i.val).U 1≤terminalShape.U := by
  fin_cases i <;> decide +kernel
private theorem one_sided (i : Fin 75) : (witness i.val).order 0=0 := by
  fin_cases i <;> decide +kernel
theorem degrees {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : K1.I→L)
    (lo : 1≤h) (hi : h≤5222) {S : Finset Surface}
    (parents : ∀ q∈S, Parent q ∧ SurfacePass Crt w q) {f : Equation} (product : ProjectedProduct S f) :
    f.natDegree<74 ∧ ∀ j : Fin 2, axisDegree f j<(witness f.natDegree).order 1 := by
  have rule (i : Fin 75) (ip : 0 < i.val) (e : i.val≤f.natDegree) :
      ¬(∀ r,rectSlots (witness i.val).U (axisDegree f) r≤
        rectSlots (witness i.val).U (witness i.val).order r) :=
    reject Crt w lo hi parents product i.val ip e _ _ (box_guard i) (positive lo hi i ip)
  have rev (i : Fin 75) (ip : 0 < i.val) (e : i.val≤f.natDegree) :
      ¬(∀ r,rectSlots (swap (witness i.val).U) (axisDegree f) r≤
        rectSlots (swap (witness i.val).U) (swap (witness i.val).order) r) := by
    apply reject Crt w lo hi parents product i.val ip e
    · simpa [Nat.add_comm] using box_guard i
    · rw [KoalaRectAxes.debit_swap,KoalaRectAxes.gain_swap_dt71]
      exact positive lo hi i ip
  have grade : f.natDegree<74 := by
    by_contra! big
    apply rule 74 (by decide) (by simpa using big)
    intro r
    change (_+1-r*axisDegree f 0)*(_+1-r*axisDegree f 1) ≤ (_+1-r*0)*(_+1-r*0)
    simp only [Nat.mul_zero,Nat.sub_zero]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  refine ⟨grade,?_⟩
  let i : Fin 75 := ⟨f.natDegree,by omega⟩
  let t:=witness f.natDegree
  have ip : 0 < i.val := product.positive
  have z0 : t.order 0=0 := one_sided i
  intro j
  by_contra! bad
  fin_cases j
  · apply rev i ip le_rfl
    intro r
    apply Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.mul_le_mul_left r bad) _)
    change _≤_+1-r*t.order 0
    rw [z0,Nat.mul_zero,Nat.sub_zero]; exact Nat.sub_le _ _
  · apply rule i ip le_rfl
    intro r
    apply Nat.mul_le_mul _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left r bad) _)
    change _≤_+1-r*t.order 0
    rw [z0,Nat.mul_zero,Nat.sub_zero]; exact Nat.sub_le _ _
theorem count {u deleted} (M : Model u deleted) {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.E.natDegree} (Crt : CRTLift D)
    (regular : ∀ j i,(D.block j).eval (K1_14_1.nodeL i)≠0)
    (residues : ∀ γ∈Γ,K1_14_1.MarkResidues D (M.label γ) (F.scalar γ))
    (lo : 1≤M.E.natDegree) (hi : M.E.natDegree≤5222) :
    Γ.card≤186100000000000000 := by
  classical
  have hlo : 1≤M.E.natDegree := by omega
  have hhi : M.E.natDegree≤5222 := by omega
  obtain ⟨paid,S,fee,geom,prod,cover⟩ := FarDobbyTightMainGeometry.combined_prefix F Crt hlo hhi regular residues
  by_cases surfaces : S.Nonempty
  · obtain ⟨f,project⟩ := prod surfaces
    obtain ⟨grade,axes⟩ := degrees Crt (word M) hlo hhi geom project
    let T := Γ\paid
    have sub : T⊆Γ := sdiff_subset
    have words : RetainedShortening.Word 178469 136305 M.word F.scalar T := by
      refine ⟨F.distinct.mono sub,?_,?_⟩
      · intro γ hγ
        rcases (F.mark γ (sub hγ)).scalar_degree with zero|degree
        · simp [zero]
        · change ((F.scalar γ).natDegree:ℤ)≤125861+2*M.overhead at degree
          unfold FarDobbyTightRescueGeometry.Model.overhead at degree
          omega
      · intro γ hγ
        let mark:=F.mark γ (sub hγ)
        exact ⟨mark.bad.support,mark.bad.agreement,mark.scalar_hits⟩
    have remain := FarDobbyTightRetained.count words M.label (FarDobbyTightRescueGeometry.label_injective M) f
      project.positive grade project.separable axes (by
        intro γ hγ
        obtain ⟨mem,out⟩ := mem_sdiff.mp hγ
        obtain ⟨q,hq,on⟩ := (cover γ mem).resolve_left out
        simpa only [jetAt,eval₂_C,coe_eval₂RingHom,atMark] using on _ (project.vanishes q hq))
    have sizes := card_sdiff_add_card_inter Γ paid
    have left : (Γ∩paid).card≤paid.card := card_le_card inter_subset_right
    change T.card+(Γ∩paid).card=Γ.card at sizes
    have final := Nat.add_le_add remain (left.trans fee)
    rw [sizes] at final
    exact final.trans (by decide +kernel)
  · have contain : Γ⊆paid := by
      intro γ hγ
      exact (cover γ hγ).resolve_right (fun ⟨q,hq,_⟩=>surfaces ⟨q,hq⟩)
    exact (card_le_card contain).trans (fee.trans (by decide +kernel))
end Research7000.FarDobbyTightTerminalCount
end Z7000FarGeo2
end

/- GalePack71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Gale71
open MvPolynomial Finset Filter
open scoped Classical
abbrev J := Fin 4
abbrev Vec := J →₀ ℕ
variable {n a b c d : ℕ}
def vec (a b c d : ℕ) : Vec := Finsupp.equivFunOnFinite.symm ![a,b,c,d]
theorem deg (x : Vec) : x.degree = x 0 + x 1 + x 2 + x 3 := by
  rw [Finsupp.degree_eq_sum]
  simp [J,Fin.sum_univ_succ]
  omega
theorem wt (x : Vec) : Finsupp.weight Fin.val x = x 1+2*x 2+3*x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [J,Fin.sum_univ_succ,smul_eq_mul]
  omega
theorem eta (x : Vec) : vec (x 0) (x 1) (x 2) (x 3) = x := by
  ext i
  fin_cases i <;> rfl
def Box (n : ℕ) (x : Vec) : Prop :=
  x.degree ≤ 12*n ∧ Finsupp.weight Fin.val x ≤ 6*n
abbrev Exps (n : ℕ) := {x : Vec // Box n x}
instance : Fintype (Exps n) := by
  let f : Exps n → ↥(Finsupp.degreeLEFinset J (12*n)) :=
    fun x => ⟨x.val,Finsupp.mem_degreeLEFinset.mpr x.property.1⟩
  exact Fintype.ofInjective f (fun _ _ he => Subtype.ext (congrArg (fun y => (y.1 : Vec)) he))
end Koala73.Geometry.Gale71
end
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Gale71
open MvPolynomial Finset
open scoped Classical
variable {a b c d n : ℕ}
theorem portion (h : b+2*c+3*d ≤ 6*(n+1)) :
    ∃ r s t : ℕ, r ≤ b ∧ s ≤ c ∧ t ≤ d ∧ r+2*s+3*t ≤ 6 ∧
      b-r+2*(c-s)+3*(d-t) ≤ 6*n := by
  by_cases h₀ : b+2*c+3*d ≤ 6
  · exact ⟨b,c,d,by omega⟩
  by_cases h₁ : 2 ≤ d
  · exact ⟨0,0,2,by omega⟩
  by_cases h₂ : 3 ≤ c
  · exact ⟨0,3,0,by omega⟩
  by_cases h₃ : 6 ≤ b
  · exact ⟨6,0,0,by omega⟩
  by_cases h₄ : 1 ≤ d ∧ 3 ≤ b
  · exact ⟨3,0,1,by omega⟩
  by_cases h₅ : 2 ≤ c ∧ 2 ≤ b
  · exact ⟨2,2,0,by omega⟩
  by_cases h₆ : 1 ≤ c ∧ 4 ≤ b
  · exact ⟨4,1,0,by omega⟩
  exact ⟨0,0,1,by omega⟩
theorem split {x : Vec} (h : Box (n+1) x) :
    ∃ u v : Vec, x = u+v ∧ Box n u ∧ Box 1 v := by
  obtain ⟨hu,hv⟩ := h
  rw [deg] at hu
  rw [wt] at hv
  obtain ⟨r,s,t,hr,hs,ht,hi,hj⟩ := portion hv
  let q := min (x 0) (12-r-s-t)
  refine ⟨vec (x 0-q) (x 1-r) (x 2-s) (x 3-t),vec q r s t,?_,?_,?_⟩
  · ext i
    fin_cases i
    · change x 0 = x 0-q+q
      unfold q;omega
    · change x 1 = x 1-r+r
      omega
    · change x 2 = x 2-s+s
      omega
    · change x 3 = x 3-t+t
      omega
  · rw [Box,deg,wt]
    refine ⟨?_,hj⟩
    change x 0-q+(x 1-r)+(x 2-s)+(x 3-t) ≤ 12*n
    unfold q;omega
  · rw [Box,deg,wt]
    refine ⟨?_,hi⟩
    change q+r+s+t ≤ 12
    unfold q;omega
end Koala73.Geometry.Gale71
end
end

/- GaleMap71 -/
section
/- The affine chart proof is adapted from the 73-bit Segre modules. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Gale71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
abbrev Corners := Exps 1
def tileUnit (j : J) : Corners := ⟨Finsupp.single j 1,by
  rw [Box,Finsupp.degree_single,Finsupp.weight_single,one_smul]
  exact ⟨by decide,by have := j.isLt;change j.val < 4 at this;omega⟩⟩
def tile : MvPolynomial (Corners) k →ₐ[k] R :=
  aeval (fun a => monomial a.val 1)
def tilePoint (x : J → k) : Corners → k :=
  fun i => eval x (monomial i.val 1)
theorem tile_X (i : Corners) :
    tile («X» i : MvPolynomial (Corners) k) = monomial i.val 1 := by simp [tile]
theorem tile_unit (j : J) : tile («X» (tileUnit j) : MvPolynomial (Corners) k) = «X» j := by
  rw [tile_X]; rfl
@[simp] theorem tile_coord (x : J → k) (j : J) : tilePoint x (tileUnit j) = x j :=
  by change eval x («X» j) = _; rw [eval_X]
theorem tilePoint_inj : Function.Injective (tilePoint (k := k)) := by
  intro x y h
  exact funext fun j => by simpa using congrFun h (tileUnit j)
theorem tile_eval (x : J → k) (Q : MvPolynomial (Corners) k) :
    eval (tilePoint x) Q = eval x (tile Q) := by
  have he : (aeval (tilePoint x) : MvPolynomial (Corners) k →ₐ[k] k) = (aeval x).comp (tile (k := k)) := by
    ext i; rw [aeval_X,AlgHom.comp_apply,tile_X,aeval_eq_eval]; rfl
  simpa only [aeval_eq_eval, AlgHom.comp_apply] using DFunLike.congr_fun he Q
theorem tile_surj : Function.Surjective (tile (k := k)) := by
  have he : (tile (k := k)).comp (rename (tileUnit)) = AlgHom.id k R := by
    ext i
    rw [AlgHom.comp_apply,rename_X,tile_unit,AlgHom.id_apply]
  exact fun g => ⟨_,DFunLike.congr_fun he g⟩
theorem tile_monomial {a : J →₀ ℕ} (ha : Box n a) (c : k) :
    ∃ Q : MvPolynomial (Corners) k, Q.totalDegree ≤ n ∧ tile Q = monomial a c := by
  induction n generalizing a with
  | zero =>
    have he : a = 0 := by
      exact (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero ha.1)
    subst a
    exact ⟨C c,by simp, by simp [monomial_zero']⟩
  | succ n ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := split ha
    obtain ⟨Q,hq,he⟩ := ih hu
    refine ⟨Q * «X» ⟨v,hv⟩, (totalDegree_mul _ _).trans
      (Nat.add_le_add hq (totalDegree_X _).le),?_⟩
    rw [map_mul,tile_X,he,monomial_mul_monomial,mul_one]
theorem tile_lift {p : R} (ht : WeightCap (fun _ => 1) (12*n) p) (hw : WeightCap Fin.val (6*n) p) :
    ∃ Q : MvPolynomial Corners k, Q.totalDegree ≤ n ∧ tile Q = p := by
  choose f hf he using fun a : ↥p.support => tile_monomial (n := n) (a := a.val)
    ⟨by rw [Finsupp.degree_eq_weight_one];exact ht _ a.property, hw _ a.property⟩ (p.coeff a.val)
  refine ⟨∑ a, f a,totalDegree_finsetSum_le (fun i _ => hf i),?_⟩
  rw [map_sum]
  simp_rw [he]
  exact (sum_attach p.support (fun a => monomial a (p.coeff a))).trans (as_sum p).symm
theorem tile_weight {Q : MvPolynomial Corners k} (hq : Q.totalDegree ≤ n) {w : J → ℕ} {c : ℕ}
    (ht : ∀ j : Corners, Finsupp.weight w j.val ≤ c) :
    WeightCap w (c*n) (tile Q) := by
  rw [as_sum Q,map_sum]
  refine WeightCap.sum fun a ha => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,show tile (C (Q.coeff a)) = C (Q.coeff a) from tile.commutes _]
  apply WeightCap.scal
  have hb : Finsupp.degree a ≤ n := (le_totalDegree ha).trans hq
  rw [Finsupp.degree_eq_sum] at hb
  suffices hw : ∀ S : Finset Corners,
      WeightCap w (c*(∑ j ∈ S, a j)) (∏ j ∈ S, tile («X» j ^ a j : MvPolynomial Corners k)) from
    (hw _).mono (Nat.mul_le_mul_left _ hb)
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty,mul_zero]; exact WeightCap.one
  | @insert j S hj ih =>
    rw [sum_insert hj,prod_insert hj,map_pow,tile_X,mul_add]
    have hw : WeightCap w c (monomial j.val (1:k)) := by
      intro e he
      rw [mem_singleton.mp (support_monomial_subset he)]
      exact ht j
    exact ((hw.pow _).mono (by simp [mul_comm])).mul ih
end Koala73.Geometry.Gale71
end
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Gale71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
def torus (k : Type*) [Field k] := RingHom.ker (tile (k := k))
theorem torus_dim : dim (torus k) = Nat.card J := by
  let g : MvPolynomial (Corners) k ⧸ torus k →ₐ[k] R ⧸ (⊥ : Ideal R) :=
    Ideal.quotientMapₐ ⊥ (tile) (by
      intro p hp; exact RingHom.mem_ker.mp hp)
  have he (p) : g (Ideal.Quotient.mk (torus k) p) = Ideal.Quotient.mk ⊥ (tile p) := rfl
  rw [← natDegree_affineHilbertPolynomial_bot (k := k)]
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := tile_surj x
    exact ⟨_, he y⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [he,he,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,torus,RingHom.mem_ker,map_sub]
    exact h
theorem torus_thick (x : J → k) (N : ℕ) :
    thick (tilePoint x) N ≤ (thick x N).comap (tile) := by
  have hm : (thick (tilePoint x) 1).map (tile) ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change tile p ∈ thick x 1
    rw [thick_one,aeval_eq_eval,←tile_eval,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [← Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
  exact Ideal.pow_right_mono hm _
end Koala73.Geometry.Gale71
end
end

/- GaleShell71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
noncomputable section
namespace Koala73.Geometry.Gale71
open MvPolynomial Finset
open scoped Classical
variable {n a b c d : ℕ}
def Inner (n : ℕ) (x : Vec) : Prop :=
  x.degree + 8400 ≤ 12*n ∧ Finsupp.weight Fin.val x + 6000 ≤ 6*n
abbrev Core (n : ℕ) := {x : Vec // Inner n x}
abbrev Shell (n : ℕ) := {x : Exps n // ¬ Inner n x.val}
def outer (x : Core n) : Exps n :=
  ⟨x.val,by have := x.property;unfold Inner at this;unfold Box;omega⟩
instance : Fintype (Core n) :=
  Fintype.ofInjective outer (fun _ _ he => Subtype.ext (congrArg (fun y => (y.1 : Vec)) he))
abbrev Site (n : ℕ) := ↥(Finsupp.degreeLEFinset (Fin 3) n)
def site (a b c : ℕ) (h : a+b+c ≤ n) : Site n :=
  ⟨Finsupp.equivFunOnFinite.symm ![a,b,c],Finsupp.mem_degreeLEFinset.mpr (by
    rw [Finsupp.degree_eq_sum]
    simpa [Fin.sum_univ_succ,add_assoc] using h)⟩
def back (n : ℕ) (l : Fin 25) (x : Site n) : ℕ × ℕ × ℕ :=
  let i := x.val 0
  let j := x.val 1
  let k := x.val 2
  if l.val < 6 then (6*k+l.val,i,j)
  else if l.val < 15 then (6*(n-i-j-k)+9*k+(l.val-6),i+k,j)
  else (6*(n-i-j-k)+9*i+10*k+(l.val-15),i,j+k)
theorem triples (h : b+c ≤ n) (h₁ : a < 6*(n-b-c)+9*b+10*c) :
    ∃ l : Fin 25, ∃ x : Site n, back n l x = (a,b,c) := by
  by_cases he : a < 6*(n-b-c)
  · refine ⟨⟨a%6,by omega⟩,site b c (a/6) (by omega),?_⟩
    rw [back,ite_eq_left (by dsimp;omega)]
    change (6*(a/6)+a%6,b,c) = _
    rw [show 6*(a/6)+a%6=a by omega]
  let r := a-6*(n-b-c)
  by_cases hx : r < 9*b
  · refine ⟨⟨6+r%9,by omega⟩,site (b-r/9) c (r/9) (by omega),?_⟩
    rw [back,ite_eq_right (by dsimp;omega),ite_eq_left (by dsimp;omega)]
    change (6*(n-(b-r/9)-c-r/9)+9*(r/9)+(6+r%9-6),b-r/9+r/9,c) = _
    simp only [Prod.mk.injEq]; refine ⟨?_,?_,?_⟩
    all_goals first | trivial | omega
  let v := r-9*b
  refine ⟨⟨15+v%10,by omega⟩,site b (c-v/10) (v/10) (by omega),?_⟩
  rw [back,ite_eq_right (by dsimp;omega),ite_eq_right (by dsimp;omega)]
  change (6*(n-b-(c-v/10)-v/10)+9*b+10*(v/10)+(15+v%10-15),b,c-v/10+v/10) = _
  simp only [Prod.mk.injEq]; refine ⟨?_,?_,?_⟩
  all_goals first | trivial | omega
abbrev Code (n : ℕ) :=
  (Fin 8400 × Fin 6 × Fin 3 × Fin 2 × Site (n+6000)) ⊕
  (Fin 6000 × Fin 3 × Fin 2 × Fin 25 × Site (n+6000))
def decode (n : ℕ) : Code n → Vec
  | .inl (e,r,s,t,x) =>
    let b := 6*x.val 0+r.val
    let c := 3*x.val 1+s.val
    let d := 2*x.val 2+t.val
    vec (12*n-e.val-b-c-d) b c d
  | .inr (e,s,t,l,x) =>
    let y := back (n+6000) l x
    let c := 3*y.2.1+s.val
    let d := 2*y.2.2+t.val
    vec y.1 (6*n-e.val-2*c-3*d) c d
theorem covers {x : Vec} (h : Box n x) (he : ¬ Inner n x) :
    ∃ i : Code n, decode n i = x := by
  rw [Box,deg,wt] at h
  rw [Inner,deg,wt] at he
  by_cases hh : 12*n < x 0+x 1+x 2+x 3+8400
  · refine ⟨.inl (⟨12*n-(x 0+x 1+x 2+x 3),by omega⟩,⟨x 1%6,by omega⟩,
      ⟨x 2%3,by omega⟩,⟨x 3%2,by omega⟩,site (x 1/6) (x 2/3) (x 3/2) (by omega)),?_⟩
    change vec (12*n-(12*n-(x 0+x 1+x 2+x 3))-(6*(x 1/6)+x 1%6)-
        (3*(x 2/3)+x 2%3)-(2*(x 3/2)+x 3%2))
        (6*(x 1/6)+x 1%6) (3*(x 2/3)+x 2%3) (2*(x 3/2)+x 3%2) = x
    refine Eq.trans ?_ (eta x)
    congr 1 <;> omega
  obtain ⟨l,v,hv⟩ := triples (a:=x 0) (b:=x 2/3) (c:=x 3/2) (n:=n+6000)
    (by omega) (by omega)
  refine ⟨.inr (⟨6*n-(x 1+2*x 2+3*x 3),by omega⟩,⟨x 2%3,by omega⟩,
    ⟨x 3%2,by omega⟩,l,v),?_⟩
  simp only [decode,hv]
  refine Eq.trans ?_ (eta x)
  congr 1 <;> omega
theorem shell_card (n : ℕ) : Fintype.card (Shell n) ≤ 1202400*(n+6000+3).choose 3 := by
  choose f hf using fun x : Shell n => covers x.val.property x.property
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext ((hf x).symm.trans ((congrArg (decode n) h).trans (hf y))))
  refine (Fintype.card_le_of_injective f hi).trans ?_
  simp [Code,Site,Finsupp.card_degreeLEFinset]
  <;> omega
theorem gap (n : ℕ) : Fintype.card (Exps n) - Fintype.card (Core n) ≤
    1202400*(n+6000+3).choose 3 := by
  let e : Core n ≃ {x : Exps n // Inner n x.val} :=
    ⟨fun x => ⟨outer x,x.property⟩,fun x => ⟨x.val.val,x.property⟩,
      fun x => rfl,fun x => rfl⟩
  rw [Fintype.card_congr e,←Fintype.card_subtype_compl]
  exact shell_card n
end Koala73.Geometry.Gale71
end
end

/- GaleHilbert71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Gale71
open MvPolynomial Finset Filter Module
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {f : MvPolynomial J k} {n : ℕ}
def surface (f : R) := Ideal.comap tile (Ideal.span {f})
theorem surface_dim (hn : f ≠ 0) : dim (surface f) ≤ 3 := by
  obtain ⟨Q,rfl⟩ := tile_surj f
  have hP : (torus k).IsPrime := RingHom.ker_isPrime _
  have hne : Q ∉ torus k := fun hz => hn (RingHom.mem_ker.mp hz)
  have hu := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hP (f := Q) hne le_rfl).1
  have h₁ : torus k ≤ surface (tile Q) := by
    intro x hx
    change tile x ∈ Ideal.span {tile Q}
    rw [RingHom.mem_ker.mp hx]
    exact Ideal.zero_mem _
  have h₂ : Q ∈ surface (tile Q) := Ideal.subset_span (Set.mem_singleton _)
  have hr : dim (surface (tile Q)) ≤ dim (torus k ⊔ Ideal.span {Q}) :=
    natDegree_affineHilbertPolynomial_le_of_le
      (sup_le h₁ ((Ideal.span_singleton_le_iff_mem _).mpr h₂))
  exact (hr.trans hu).trans_eq (by change dim (torus k) - 1 = 3;rw [torus_dim];simp [J])
abbrev big (k : Type*) [Field k] (n : ℕ) := restrictSupport k {a : Vec | Box n a}
abbrev small (k : Type*) [Field k] (n : ℕ) := restrictSupport k {a : Vec | Inner n a}
theorem big_mem {p : R} (hp : p ∈ small k n)
    (ht : WeightCap (fun _ => 1) 8400 f) (hw : WeightCap Fin.val 6000 f)
    (hn : 1000 ≤ n) : p*f ∈ big k n := by
  have h : ∀ a ∈ p.support, Inner n a := fun _ ha => (mem_restrictSupport_iff k).mp hp ha
  have h₁ : WeightCap (fun _ => 1) (12*n-8400) p := by
    intro a ha
    rw [←Finsupp.degree_eq_weight_one]
    exact Nat.le_sub_of_add_le (h a ha).1
  have h₂ : WeightCap Fin.val (6*n-6000) p := fun a ha => Nat.le_sub_of_add_le (h a ha).2
  apply (mem_restrictSupport_iff k).mpr
  intro a ha
  refine ⟨?_,?_⟩
  · rw [Finsupp.degree_eq_weight_one]
    exact (h₁.mul ht a ha).trans (by omega)
  · exact (h₂.mul hw a ha).trans (by omega)
def project (f : R) (n : ℕ) : big k n →ₗ[k] R ⧸ Ideal.span {f} :=
  (Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap.comp (big k n).subtype
theorem ker_bound (hf : f ≠ 0) (ht : WeightCap (fun _ => 1) 8400 f)
    (hw : WeightCap Fin.val 6000 f) (hn : 1000 ≤ n) :
    Fintype.card (Core n) ≤ finrank k (LinearMap.ker (project f n)) := by
  let _ : Fintype {a : Vec | Box n a} := inferInstanceAs (Fintype (Exps n))
  let _ : Fintype {a : Vec | Inner n a} := inferInstanceAs (Fintype (Core n))
  let _ : Module.Finite k (big k n) := Module.Finite.of_basis (basisRestrictSupport k _)
  let g : small k n →ₗ[k] big k n :=
    ((LinearMap.mulRight k f).comp (small k n).subtype).codRestrict _ fun p =>
      big_mem p.property ht hw hn
  let j := g.codRestrict (LinearMap.ker (project f n)) fun p => by
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {f}) (p.val * f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have hi : Function.Injective j := fun _ _ h =>
    Subtype.ext (mul_right_cancel₀ hf (congrArg (fun v => v.val.val) h))
  have he : finrank k (small k n) = Fintype.card (Core n) :=
    Module.finrank_eq_card_basis (basisRestrictSupport k {a : Vec | Inner n a})
  exact he.symm.trans_le (LinearMap.finrank_le_finrank_of_injective hi)
theorem image_bound (f : R) (n : ℕ) :
    affineHilbertFunction (surface f) n ≤ finrank k (LinearMap.range (project f n)) := by
  let _ : Fintype {a : Vec | Box n a} := inferInstanceAs (Fintype (Exps n))
  let _ : Module.Finite k (big k n) := Module.Finite.of_basis (basisRestrictSupport k _)
  let V := quotientDegreeLE (surface f) n
  let g : MvPolynomial Corners k ⧸ surface f →ₐ[k] R ⧸ Ideal.span {f} :=
    Ideal.quotientMapₐ _ tile le_rfl
  have he (p) : g (Ideal.Quotient.mk (surface f) p) = Ideal.Quotient.mk _ (tile p) := rfl
  have hi : Function.Injective g := by
    intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [he,he,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,surface,Ideal.mem_comap,map_sub]
    exact h
  let j := (g.toLinearMap.comp V.subtype).codRestrict (LinearMap.range (project f n)) fun x => by
    obtain ⟨p,hp,hp'⟩ := mem_quotientDegreeLE.mp x.property
    have hb : tile p ∈ big k n := by
      apply (mem_restrictSupport_iff k).mpr
      intro a ha
      refine ⟨?_,?_⟩
      · rw [Finsupp.degree_eq_weight_one]
        exact tile_weight hp (w:=fun _ => 1) (fun j => by rw [←Finsupp.degree_eq_weight_one];exact j.property.1) a ha
      · exact tile_weight hp (w:=Fin.val) (fun j => j.property.2) a ha
    refine ⟨⟨tile p,hb⟩,?_⟩
    change Ideal.Quotient.mk _ (tile p) = g x.val
    rw [←hp',he]
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective hj
theorem surface_hf (hf : f ≠ 0) (ht : WeightCap (fun _ => 1) 8400 f)
    (hw : WeightCap Fin.val 6000 f) (hn : 1000 ≤ n) :
    affineHilbertFunction (surface f) n ≤ 1202400*(n+6000+3).choose 3 := by
  let _ : Fintype {a : Vec | Box n a} := inferInstanceAs (Fintype (Exps n))
  let _ : Module.Finite k (big k n) := Module.Finite.of_basis (basisRestrictSupport k _)
  have he : finrank k (big k n) = Fintype.card (Exps n) :=
    Module.finrank_eq_card_basis (basisRestrictSupport k {a : Vec | Box n a})
  have := (project f n).finrank_range_add_finrank_ker
  have := ker_bound hf ht hw hn
  have := image_bound f n
  have := gap n
  omega
end Koala73.Geometry.Gale71
end
end

/- GaleLocal71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Gale71
open MvPolynomial Finset Filter Module
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {f : MvPolynomial J k} {n : ℕ}
local notation "R₃" => MvPolynomial (Fin 3) k
theorem bottom (x : J → k) (n : ℕ) :
    localSize ⊥ x n = (n+4).choose 4 := by
  rw [localSize,bot_sup_eq,← (thick_equiv x n).some.finrank_eq]
  change affineHilbertFunction (⊥ : Ideal R) n = _
  rw [affineHilbertFunction_bot]
  simp [J]
theorem cut_local (x : J → k) (hx : eval x f = 0) (n : ℕ) :
    affineHilbertFunction (⊥ : Ideal R₃) (n+1) ≤ localSize (Ideal.span {f}) x (n+1) := by
  have hg : f ∈ thick x 1 := by rwa [thick_one,aeval_eq_eval]
  have h := local_step ⊥ ⊥ f x n 1 bot_le hg
  rw [bot_sup_eq,bottom,bottom,show n+1+4=n+4+1 by omega,Nat.choose_succ_succ' (n+4) 3] at h
  rw [affineHilbertFunction_bot]
  simpa using Nat.le_of_add_le_add_right h
theorem surface_local (x : J → k) (hx : eval x f = 0) (n : ℕ) :
    affineHilbertFunction (⊥ : Ideal R₃) (n+1) ≤ localSize (surface f) (tilePoint x) (n+1) := by
  let A := surface f ⊔ thick (tilePoint x) (n+1+1)
  let «Y» := Ideal.span {f} ⊔ thick x (n+1+1)
  let g : MvPolynomial Corners k ⧸ A →ₐ[k] R ⧸ «Y» :=
    Ideal.quotientMapₐ _ tile (sup_le
      (Ideal.comap_mono (show Ideal.span {f} ≤ «Y» from le_sup_left))
      ((torus_thick x _).trans (Ideal.comap_mono le_sup_right)))
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q,rfl⟩ := tile_surj p
    exact ⟨Ideal.Quotient.mk A q,rfl⟩
  exact (cut_local x hx n).trans (LinearMap.finrank_le_finrank_of_surjective (f := g.toLinearMap) hg)
theorem surface_volume {T : Finset (J → k)} (hx : ∀ x ∈ T, eval x f = 0)
    (hn : 0 < n) : T.card * affineHilbertFunction (⊥ : Ideal R₃) n ≤
      volume (surface f) (T.image tilePoint) n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [volume,sum_image tilePoint_inj.injOn]
  simpa using sum_le_sum (s := T) fun x hx' => surface_local x (hx x hx') m
end Koala73.Geometry.Gale71
end
end

/- GaleMass71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Gale71
open MvPolynomial Finset Filter Module
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {f : MvPolynomial J k} {n : ℕ}
local notation "R₃" => MvPolynomial (Fin 3) k
variable {p : ℕ → ℚ}
theorem surface_leading (hf : f ≠ 0) (ht : WeightCap (fun _ => 1) 8400 f)
    (hw : WeightCap Fin.val 6000 f) :
    (affineHilbertPolynomial (surface f)).coeff 3 ≤
      1202400 * (affineHilbertPolynomial (⊥ : Ideal R₃)).leadingCoeff := by
  let A := surface f
  let H := affineHilbertPolynomial (⊥ : Ideal R₃)
  let D := Polynomial.X + Polynomial.C (6000 : ℚ)
  let P := Polynomial.C (1202400 : ℚ) * H.comp D
  have dh : H.natDegree = 3 := by
    rw [show H = _ from rfl,natDegree_affineHilbertPolynomial_bot]
    simp
  have dd : D.natDegree = 1 := Polynomial.natDegree_X_add_C _
  have dg : (H.comp D).natDegree = 3 := by rw [Polynomial.natDegree_comp,dh,dd,mul_one]
  have hf' : P.natDegree ≤ 3 := (Polynomial.natDegree_C_mul_le _ _).trans_eq dg
  by_contra! hh
  have heq : (H.comp D).coeff 3 = H.leadingCoeff := by
    rw [←dg,Polynomial.coeff_natDegree,Polynomial.leadingCoeff_comp (by omega)]
    simp [D]
  have hl : P.coeff 3 < (affineHilbertPolynomial A).coeff 3 := by
    rw [Polynomial.coeff_C_mul,heq]
    exact hh
  obtain ⟨b,hb⟩ := eventually_atTop.1 (eventually_eval_affineHilbertPolynomial (⊥ : Ideal R₃))
  obtain ⟨n,hn,hg,hb',ht'⟩ := ((cap_lower hf' (surface_dim hf) hl).and
    ((eventually_eval_affineHilbertPolynomial A).and
      ((eventually_ge_atTop b).and (eventually_ge_atTop 1000)))).exists
  have hu := hb (n+6000) (by omega)
  have hcast : (↑(n+6000 : ℕ) : ℚ) = (n:ℚ)+6000 := by push_cast; rfl
  rw [hcast] at hu
  rw [hg,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
    show D = _ from rfl,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    show H = _ from rfl,hu] at hn
  have hc : affineHilbertFunction A n ≤ 1202400 * affineHilbertFunction (⊥ : Ideal R₃) (n+6000) := by
    rw [affineHilbertFunction_bot]
    simpa using surface_hf hf ht hw ht'
  exact hn.not_ge (by exact_mod_cast hc)
theorem surface_large {T : Finset (J → k)} (hf : f ≠ 0)
    (ha : WeightCap (fun _ => 1) 8400 f) (hw : WeightCap Fin.val 6000 f)
    (hx : ∀ x ∈ T, eval x f = 0) (hp : ∀ n, 0 < p n) (ht : p 3 * 1202400 < (T.card : ℚ)) :
    ¬ Low p (T.image tilePoint) (surface f) := by
  intro h
  obtain ⟨Q,hq,hc,he⟩ := h.at_degree (surface_dim hf)
  let H := affineHilbertPolynomial (⊥ : Ideal R₃)
  let M := Polynomial.C (T.card : ℚ) * H
  have hd : H.natDegree = 3 := by
    rw [show H = _ from rfl,natDegree_affineHilbertPolynomial_bot]
    simp
  have hm : M.natDegree ≤ 3 := (Polynomial.natDegree_C_mul_le _ _).trans_eq hd
  have hh : Q.coeff 3 < M.coeff 3 := by
    refine hc.trans_lt ?_
    rw [Polynomial.coeff_C_mul,←hd,Polynomial.coeff_natDegree,hd]
    refine (mul_le_mul_of_nonneg_left (surface_leading hf ha hw) (hp _).le).trans_lt ?_
    rw [←mul_assoc]
    exact mul_lt_mul_of_pos_right ht (leadingCoeff_affineHilbertPolynomial_pos bot_ne_top)
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (he.and ((cap_lower hq hm hh).and
    ((eventually_eval_affineHilbertPolynomial (⊥ : Ideal R₃)).and (eventually_gt_atTop 0)))).exists
  apply (not_lt_of_ge h₁)
  rw [Polynomial.eval_mul,Polynomial.eval_C,show H = _ from rfl,h₃] at h₂
  exact h₂.trans_le (by exact_mod_cast surface_volume hx h₄)
theorem surface_choose {T : Finset (J → k)} (hf : f ≠ 0)
    (ha : WeightCap (fun _ => 1) 8400 f) (hw : WeightCap Fin.val 6000 f)
    (hx : ∀ x ∈ T, eval x f = 0) (hz : p 0 = 1) (hp : ∀ n, 0 < p n)
    (ht : p 3 * 1202400 < (T.card : ℚ)) :
    ∃ P, Selected p (T.image tilePoint) P ∧ dim P ≤ 3 := by
  obtain ⟨P,hP,hd⟩ := select_under hz hp (surface_large hf ha hw hx hp ht)
  exact ⟨P,hP,hd.trans (surface_dim hf)⟩
end Koala73.Geometry.Gale71
end
end

/- GalePrime71 -/
section
/- The affine chart proof is adapted from the 73-bit Segre modules. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Gale71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
abbrev pushTile : R →ₐ[k] MvPolynomial (Corners) k := rename (tileUnit)
variable {T : Finset (J → k)} {P : Ideal (MvPolynomial (Corners) k)}
  {B : ℚ}
theorem tile_back (x : J → k) (p : R) :
    eval (tilePoint x) (pushTile p) = eval x p := by
  rw [pushTile, eval_rename]
  have he : tilePoint x ∘ tileUnit = x := by ext i; simp
  rw [he]
theorem tile_axis (h : Concentrated B (T.image (tilePoint)) P)
    (hc : 1 < B) (hd : ((12:ℕ) : ℚ) < B) (i : Corners) :
    MvPolynomial.X i - pushTile (monomial i.val (1:k)) ∈ P := by
  refine h.impose (by linarith) (t := 1) (by decide) ?_ ?_
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    rw [thick_one,aeval_eq_eval,map_sub,eval_X,tile_back]
    exact sub_self _
  · have he : (pushTile (monomial i.val (1:k))).totalDegree ≤ (12:ℕ) :=
      (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans
        (show i.val.degree ≤ 12 from i.property.1))
    rw [Nat.cast_one,mul_one]
    refine lt_of_le_of_lt (Nat.cast_le.mpr (totalDegree_sub _ _)) ?_
    rw [totalDegree_X,Nat.cast_max,Nat.cast_one]
    exact max_lt hc (lt_of_le_of_lt (Nat.cast_le.mpr he) hd)
theorem tile_mod (h : Concentrated B (T.image (tilePoint)) P)
    (hc : 1 < B) (hd : ((12:ℕ) : ℚ) < B) (Q : MvPolynomial (Corners) k) :
    Q - pushTile (tile Q) ∈ P := by
  let π := Ideal.Quotient.mkₐ k P
  have he : π = π.comp ((pushTile).comp (tile)) := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,tile_X]
    exact Ideal.Quotient.eq.mpr (tile_axis h hc hd i)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he Q)
end Koala73.Geometry.Gale71
end
end

/- ShoalSample71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Shoal71
open Geometry Geometry.Gale71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
abbrev At := J → Generic
abbrev Forms := MvPolynomial J Generic
abbrev ProductRing := MvPolynomial Corners Generic
def wt (j : J) : ℕ := if j=3 then 2000 else 1200
def rate (_ : ℕ) := 235900 * 300
def whereJet (g : Decoders) (z : K) (i : J) : Generic :=
  if i = 3 then 0 else atJet (k:=3) g z i
theorem pos (i : J) : 0 < wt i := by fin_cases i <;> decide
theorem wchar (i : J) : (wt i : Generic) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt (pos i) (by fin_cases i <;> decide : wt i < 2130706433)
    ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
theorem inj (h : Packet r g t a) : Set.InjOn (whereJet g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x (0 : J)) = toGeneric (jet g y (0 : J)) := congrFun he 0
  rw [jet0,jet0] at hv
  exact h.inj hx hy (injGeneric hv)
structure Grid (g : Decoders) (t : Finset K) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated (rate (dim P)) (T.image tilePoint) P
  projected : ∀ x ∈ T, ∃ z ∈ t, Geometry.project wt c x = whereJet g z
theorem grid (hg : Pond71 r g t a) (hs : u ⊆ t)
    (hl : 130000000000000000 ≤ u.card) :
    Nonempty (Grid g u) := by
  obtain ⟨c,T,hT,hproj⟩ := full_fibres pos wchar (u.image (whereJet g))
  rw [card_image_of_injOn ((inj hg.toPacket).mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hT
  let p : ℕ → ℚ := fun i => allowance rate i
  have hr (i : ℕ) : 0 < rate i := by unfold rate;decide
  have hp (i : ℕ) : 0 < p i := by unfold p;exact_mod_cast allowance_pos rate hr i
  have hc : allowance rate 3 * 1202400 < T.card := by
    rw [hT]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  let F := pull wt c (MvPolynomial.X 3 : Forms)
  have hF : F ≠ 0 :=
    (map_ne_zero_iff _ (pull_injective _ pos _)).mpr (X_ne_zero _)
  have h₁ : WeightCap (fun _ => 1) 8400 F :=
    WeightCap.power (a:=fun _ => 1) (t:=wt)
      ((WeightCap.var (w:=fun i => wt i * 1) 3).mono (by decide)) c
  have h₂ : WeightCap Fin.val 6000 F :=
    WeightCap.power (a:=Fin.val) (t:=wt)
      ((WeightCap.var (w:=fun i => wt i * i.val) 3).mono (by decide)) c
  have hf : ∀ x ∈ T, eval x F = 0 := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := mem_image.mp (hproj x hx)
    rw [show F = _ from rfl,eval_pull,←hx']
    rw [eval_X]; rfl
  obtain ⟨P,hcl,_⟩ := surface_choose (T:=T) (p:=p) hF h₁ h₂ hf (by simp [p,allowance]) hp
    (by unfold p;exact_mod_cast hc)
  have hv : Concentrated (rate (dim P)) (T.image tilePoint) P := by
    refine ⟨p,hp,?_,hcl⟩
    change (allowance rate (dim P - 1) : ℚ) * rate (dim P) ≤ allowance rate (dim P)
    suffices hh : allowance rate (dim P - 1) * rate (dim P) = allowance rate (dim P)
      by exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  refine ⟨⟨c,T,P,hv,?_⟩⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := mem_image.mp (hproj x hx)
  exact ⟨z,hz,he.symm⟩
end Koala73.Slices.Orbit.Shoal71
end
end

/- ShoalGrid71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Shoal71
open Geometry Geometry.Gale71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
namespace Grid
variable (V : Grid g t)
abbrev population := V.T.image (tilePoint)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, tilePoint x ∈ V.sample ∧ Geometry.project wt V.c x = whereJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Corners → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = tilePoint x ∧ Geometry.project wt V.c x = whereJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
include V in
theorem large : ((12:ℕ) : ℚ) < (rate (dim V.P) : ℚ) := by unfold rate;norm_num
include V in
theorem one_lt : 1 < (rate (dim V.P) : ℚ) := by unfold rate;norm_num
include V in
theorem pay_pos : 0 < (rate (dim V.P) : ℚ) := by unfold rate;norm_num
def floor : Ideal (Forms) := V.P.comap (pushTile)
def locus : Ideal (Forms) := downstairs wt V.c V.floor
variable {p : Forms}
theorem identity (ht : WeightCap (fun i => wt i * 1) 12000 p)
    (hi : WeightCap (fun i => wt i * i.val) 6000 p)  (hv : ∀ z ∈ V.labels, eval (whereJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := tile_lift (n:=1000)
    (WeightCap.power (a:=fun _ => 1) (t:=wt) ht V.c)
    (WeightCap.power (a:=Fin.val) (t:=wt) hi V.c)
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,tile_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt (show 1000 < rate (dim V.P) by unfold rate;decide)
  have hm' := tile_mod V.dense V.one_lt V.large Q
  rw [hq] at hm'
  change pushTile (pull wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ pos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (pushTile) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (pushTile p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (tile P),?_⟩
    exact (Ideal.Quotient.eq.mpr (tile_mod V.dense V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change pushTile (u-v) ∈ V.P
    rwa [map_sub]
theorem different (y : K) : ∃ z ∈ V.labels, g z ≠ g y := by
  by_contra! hn
  have hv : 0 < dim V.locus := V.dense.positive.trans_eq V.dim_locus.symm
  obtain ⟨i,hi⟩ := Screen.varying hv (whereJet g)
  apply hi y
  apply V.identity
  · exact ((WeightCap.var i).mono (by fin_cases i <;> decide)).sub ((WeightCap.const _).mono (by decide))
  · exact ((WeightCap.var i).mono (by fin_cases i <;> decide)).sub
      ((WeightCap.const _).mono (by decide))
  intro z hz
  have he : whereJet g z = whereJet g y := by
    funext l; simp [whereJet,atJet,jet,hn z hz]
  rw [map_sub,eval_X,eval_C,he,sub_self]
end Grid
end Koala73.Slices.Orbit.Shoal71
end
end

/- ShoalMotion71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Shoal71
open Geometry Geometry.Gale71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
open Motion
def axis : Bool → Sail.J → ℕ
  | false => fun _ => 1
  | true => Fin.val
def pace : Bool → ℕ
  | false => 6
  | true => 3
def rise : Bool → ℕ
  | false => 0
  | true => 1
abbrev top : Sail.J := 2
structure Equation (p q : Sail.Series) : Prop extends LakeCove71.Fraction 7 5 p q where
  last : (2:Sail.J) ∉ p.vars
variable {p q : Sail.Series}
namespace Equation
variable (h : Equation p q)
theorem move (i : Bool) (j : Sail.J) :
    WeightCap (axis i) (axis i j+rise i) (stride top j) := by
  rw [stride]
  split
  · refine ((WeightCap.var (w:=axis i) _).scal _).mono ?_
    cases i <;> simp [axis,rise]
  exact WeightCap.zero
theorem shift (i : Bool) {q : Sail.Series} (hc : WeightCap (axis i) n q) :
    WeightCap (axis i) (n+rise i) (along (stride top) q) := by
  apply ((hc.via (dotC_support q)).mono (Nat.le_add_right ..)).add
  apply WeightCap.sum
  intro j _
  exact hc.pd_mul j (move i j)
include h in
theorem denom (i : Bool) :
    WeightCap (axis i) (pace i - rise i) p := by
  cases i
  · exact WeightCap.of_total h.toFraction.den
  · exact h.dlo
include h in
theorem numer (i : Bool) :
    WeightCap (axis i) (axis i top + pace i) q := by
  cases i
  · exact WeightCap.of_total h.toFraction.num
  · exact h.nlo
def field (h : Equation p q) (i : Bool) : Motion (axis i) (pace i) K where
  base := p
  drift := along (stride top) p
  vector := fun j => if j=2 then q else p * stride top j
  low := (h.denom i).mono (Nat.sub_le ..)
  low' := (shift i (h.denom i)).mono (by cases i <;> decide)
  steps := by
    intro j
    split
    next he =>
      subst j
      exact h.numer i
    exact ((h.denom i).mul (move i j)).mono (by cases i <;> simp [rise,pace] <;> omega)
theorem path (h : Equation p q)
    (he : eval (Sail.jet g z) q = eval (Sail.jet g z) p * Polynomial.derivative (Sail.jet g z 2)) :
    (h.field false).Path (Sail.jet g z) := by
  constructor
  · apply LakeRidge71.along_at
    exact fun j hj => LakeCove71.move_eval g z j (fun he => h.last (he ▸ hj))
  intro j
  change eval (Sail.jet g z) (if j=2 then q else p * LakeCove71.move j) = eval (Sail.jet g z) p * _
  split
  next h₂ => subst j; exact he
  next h₂ => rw [map_mul,LakeCove71.move_eval g z j h₂]
end Equation
end Koala73.Slices.Orbit.Shoal71
end
end

/- ShoalLift71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Shoal71
open Geometry Geometry.Gale71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
theorem extend {p : Sail.Forms} {d : J → ℕ} {l : Sail.J → ℕ} (h : WeightCap l n p)
    (hw : ∀ j : Sail.J, d j.castSucc ≤ 1200 * l j) :
    WeightCap d (1200*n) (rename Fin.castSucc p) := by
  apply (h.scale 1200).substitute (rename Fin.castSucc).toRingHom
  · intro c
    change WeightCap d 0 (rename Fin.castSucc (C c))
    rw [rename_C];exact WeightCap.const _
  intro i
  change WeightCap d (1200*l i) (rename Fin.castSucc (MvPolynomial.X i))
  rw [rename_X]
  exact (WeightCap.var (w:=d) _).mono (hw i)
theorem lift_cost {p : Sail.Forms} {e f : ℕ}
    (hd : WeightCap (fun _ => 1) e p) (hi : WeightCap Fin.val f p)
    (h₁ : 1200*e ≤ 12*n) (h₂ : 1200*f ≤ 6*n) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ tile Q = pull wt c (rename Fin.castSucc p) := by
  apply tile_lift
  · apply WeightCap.power (a:=fun _ => 1) (t:=wt) _ c
    exact (extend hd (by intro j;fin_cases j <;> decide)).mono h₁
  · apply WeightCap.power (a:=Fin.val) (t:=wt) _ c
    exact (extend hi (by intro j;fin_cases j <;> decide)).mono h₂
theorem down (g : Decoders) (z : K) : whereJet g z ∘ Fin.castSucc = Sail.atJet g z := by
  funext j
  fin_cases j <;> rfl
end Koala73.Slices.Orbit.Shoal71
end
end

/- ShoalRead71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Shoal71
open Geometry Geometry.Gale71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {p q : Sail.Series}
namespace Equation
variable (h : Equation p q)
open Screen LakeScreen71
def reader (j : ℕ) : Sail.Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    Sail.gen ((h.field false).follow (MvPolynomial.X 0) j)
theorem free (j : ℕ) (i : Bool) :
    (h.field false).follow (MvPolynomial.X 0) j = (h.field i).follow (MvPolynomial.X 0) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Motion.follow,Motion.follow,ih];rfl
theorem read_cost (j : ℕ) (i : Bool) :
    WeightCap (axis i) (1+j*pace i) (h.reader j) := by
  rw [reader,h.free j i]
  exact (((h.field i).follow_bound (m:=1) ((WeightCap.var _).mono (by cases i <;> decide)) j).mapped _).scal _
theorem read_path (he : eval (Sail.jet g z) q = eval (Sail.jet g z) p * Polynomial.derivative (Sail.jet g z 2)) (j : ℕ) (hj : j ≤ 131500) :
    eval (Sail.atJet g z) (h.reader j) =
      eval (Sail.atJet g z) (Sail.gen p) ^ j * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [reader,map_mul,eval_C,Sail.to_curve,Motion.follow_apply _ (h.path he),eval_X,Sail.jet0,Sail.to_curve,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt (by decide))),map_mul,map_pow,map_mul]
  unfold field
  ring
theorem costed (c : At) (l : Slots71) :
    ∃ Q : ProductRing, Q.totalDegree ≤ width71 3000 600 l ∧
      tile Q = pull wt c (rename Fin.castSucc (pack71 (Sail.gen p) h.reader l)) := by
  cases l with
  | none =>
    exact lift_cost ((h.denom false).mapped _) ((h.denom true).mapped _) (by decide) (by decide) c
  | some l =>
    exact lift_cost (h.read_cost l.val false) (h.read_cost l.val true)
      (by simp only [pace,width71];omega) (by simp only [pace,width71];omega) c
theorem bound (h : Equation p q) (hg : Pond71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t)
    (hv : ∀ z ∈ u, eval (Sail.jet g z) q = eval (Sail.jet g z) p * Polynomial.derivative (Sail.jet g z 2))
    (hn : ∀ z ∈ u, eval (Sail.jet g z) p ≠ 0) :
    u.card < 130000000000000000 := by
  by_contra! hl
  obtain ⟨V⟩ := grid hg hs hl
  have hc : OnCurve (Sail.atJet g) g V.labels (Sail.gen p) h.reader 131500 :=
    fun z hz _ hj => h.read_path (hv z (V.sub hz)) _ hj
  choose F hf he using fun l => h.costed V.c l
  have hx (y : At) (z : K) (hy : Geometry.project wt V.c y = whereJet g z) (l : Slots71) :
      eval (tilePoint y) (F l) = coords71 (Sail.atJet g) (Sail.gen p) h.reader z l := by
    rw [tile_eval,he,eval_pull,hy,eval_rename,down]
    rfl
  have h₁ (z : K) (hz : z ∈ V.labels) : eval (Sail.atJet g z) (Sail.gen p) ≠ 0 := by
    rw [Sail.to_curve]
    exact (map_ne_zero_iff _ injGeneric).mpr (hn z (V.sub hz))
  have h₂ (y : K) : ∃ z ∈ sees (Sail.atJet g) (Sail.gen p) V.labels, g z ≠ g y := by
    obtain ⟨z,hz,hne⟩ := V.different y
    exact ⟨z,mem_filter.mpr ⟨hz,h₁ z hz⟩,hne⟩
  have h₃ (v : Corners → Generic) (hh : v ∈ V.sample) : ∃ z ∈ V.labels, ∀ l,
      eval v (F l) = coords71 (Sail.atJet g) (Sail.gen p) h.reader z l := by
    obtain ⟨z,hz,y,rfl,hy⟩ := V.labelled v hh
    exact ⟨z,hz,hx y z hy⟩
  have h₄ (z : K) (hz : z ∈ V.labels) : ∃ v ∈ V.sample, ∀ l,
      eval v (F l) = coords71 (Sail.atJet g) (Sail.gen p) h.reader z l := by
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hz).2
    exact ⟨_,hy,hx y z hy'⟩
  exact by_lift71 hg.toPacket hd hg.full (V.sub.trans hs) hc (s:=300) (by decide)
    (by decide : 3000 ≤ 10*300) (by decide : 600 ≤ 2*300) h₂ V.dense
    (by norm_num [rate]) hf h₃ h₄
end Equation
end Koala73.Slices.Orbit.Shoal71
end
end

/- SoundingsScreen71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol Screen LakeScreen71 Soundings71
open scoped Polynomial Classical _root_.Differential
variable {r : I → K} {g : Decoders} {t u : Finset K} {a m n s : ℕ}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
variable {L E R : Type} [Field L] [Field E] [_root_.Differential L]
    [CommRing R] [IsDomain R] [WfDvdMonoid R]
structure Model (U : Branch R L) (θ : L →+* E) (ρ : Generic →+* E)
    (b : E) (f : ℕ → E) where
  base : K →+* L
  time : L
  H : ℕ → L
  fixed : ∀ c, (base c)′ = 0
  clock : time′ = 1
  commute : ∀ c, ρ (baseF c) = θ (base c)
  shift : ρ (toGeneric Polynomial.X) = θ time
  nonzero : b ≠ 0
  read : ∀ l < 123300, f l = b ^ l * θ (H l)
  steps : ∀ i, i+1 < 123300 → (H i)′ = (i+1:L)*H (i+1)
  pole : U.unit (U.ρ U.A * (((H 0)′)′)′)
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ}
end Koala73.Slices.Orbit.Soundings
end
end

/- SoundingsBase71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol Screen
open scoped Polynomial Classical
abbrev Raw := MvPolynomial (Fin 3) (Polynomial K)
abbrev Four := MvPolynomial (Fin 4) (Polynomial K)
abbrev Wide := Forms (Fin 4)
def embed : Raw →+* Wide :=
  (rename Fin.castSucc).toRingHom.comp (MvPolynomial.map toGeneric)
theorem embed_injective : Function.Injective embed := by
  intro a b hab
  apply MvPolynomial.map_injective _ injGeneric
  exact rename_injective (R:=Generic) Fin.castSucc (Fin.castSucc_injective 3) hab
theorem missing (p : Raw) : (3 : Fin 4) ∉ (embed p).vars := by
  have hh := vars_rename Fin.castSucc (MvPolynomial.map toGeneric p)
  intro he
  obtain ⟨i,_,hi⟩ := mem_image.mp (hh he)
  fin_cases i <;> contradiction
variable {P : Ideal Wide} {E : Type} [Field E]
theorem no_low (hp : P.IsPrime) (hd : 3 ≤ dim P) {f : Wide}
    (hf : f ∈ P) (hs : pderiv 3 f ∉ P) {p : Raw} (he : embed p ∈ P) : p = 0 := by
  by_contra hh
  have hn := (map_ne_zero_iff _ embed_injective).mpr hh
  obtain ⟨q,hq,hiff⟩ := top_factor hp hn he (by simp;omega)
  have hz := absence hn ((hiff _).mp he) (missing p)
  obtain ⟨a,ha⟩ := (hiff _).mp hf
  apply hs
  rw [ha,pderiv_mul,pderiv_eq_zero_of_notMem_vars hz,zero_mul,zero_add]
  exact (hiff _).mpr (dvd_mul_right _ _)
theorem independent (hp : P.IsPrime) (hd : 3 ≤ dim P) {f : Wide}
    (hf : f ∈ P) (hs : pderiv 3 f ∉ P) (η : Wide →+* E) (he : ∀ a, η a = 0 ↔ a ∈ P) :
    Function.Injective (η.comp embed) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply no_low hp hd hf hs
  apply (he _).mp
  rw [map_sub,map_sub]
  exact sub_eq_zero.mpr hab
end Koala73.Slices.Orbit.Soundings
end
end

/- SoundingsFraction71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Koala73.Soundings71
open scoped Differential Classical
variable {R F : Type*} [CommRing R] [Field F]
structure Rule (R F : Type*) [CommRing R] [Field F] where
  ρ : R →+* F
  inj : Function.Injective ρ
  frac : ∀ z : F, ∃ a b, ρ b ≠ 0 ∧ ρ a = z*ρ b
  δ : R →+ F
  prod : ∀ a b, δ (a*b) = ρ a * δ b + ρ b * δ a
namespace Rule
variable (D : Rule R F)
def lifts (x y : F) := ∃ a b, D.ρ b ≠ 0 ∧ D.ρ a = x*D.ρ b ∧ D.δ a = y*D.ρ b+x*D.δ b
theorem some_lift (x : F) : ∃ y, D.lifts x y := by
  obtain ⟨a,b,hb,ha⟩ := D.frac x
  exact ⟨(D.δ a-x*D.δ b)/D.ρ b,a,b,hb,ha,by rw [div_mul_cancel₀ _ hb,sub_add_cancel]⟩
def act (x : F) := Classical.choose (D.some_lift x)
theorem realizes (x : F) : D.lifts x (D.act x) := Classical.choose_spec (D.some_lift x)
theorem unique {x y : F} (h : D.lifts x y) : D.act x = y := by
  obtain ⟨a,b,hb,ha,hd⟩ := h
  obtain ⟨c,d,hf,hc,hg⟩ := D.realizes x
  have he : c*b = a*d := D.inj (by rw [map_mul,map_mul,ha,hc];ring)
  have ht := congrArg D.δ he
  rw [D.prod,D.prod,hc,ha,hd,hg] at ht
  apply mul_right_cancel₀ (mul_ne_zero hb hf)
  linear_combination ht
theorem add (x y : F) : D.act (x+y) = D.act x + D.act y := by
  obtain ⟨a,b,hb,ha,hd⟩ := D.realizes x
  obtain ⟨c,d,hf,hc,hg⟩ := D.realizes y
  apply D.unique
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_ne_zero hb hf,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ha,hc];ring
  rw [map_add,D.prod,D.prod,D.prod,ha,hc,map_mul,hd,hg]
  ring
theorem mul (x y : F) : D.act (x*y) = x*D.act y + y*D.act x := by
  obtain ⟨a,b,hb,ha,hd⟩ := D.realizes x
  obtain ⟨c,d,hf,hc,hg⟩ := D.realizes y
  apply D.unique
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hf,?_,?_⟩
  · rw [map_mul,map_mul,ha,hc];ring
  rw [D.prod,D.prod,ha,hc,map_mul,hd,hg]
  ring
theorem extends_map (a : R) : D.act (D.ρ a) = D.δ a := by
  have he := D.prod 1 1
  rw [one_mul,map_one D.ρ,one_mul] at he
  have hh : D.δ 1 = 0 := by linear_combination -he
  exact D.unique ⟨a,1,by simp,by simp,by simp [hh]⟩
def additive : F →+ F where
  toFun := D.act
  map_zero' := by simpa using D.extends_map 0
  map_add' := D.add
def differential : Differential F :=
  ⟨Derivation.mk' D.additive.toIntLinearMap (by intro a b;exact D.mul a b)⟩
theorem formula (a : R) : letI := D.differential
    (D.ρ a)′ = D.δ a := by
  exact D.extends_map a
end Rule
end Koala73.Soundings71
end
end

/- SoundingsVector71 -/
section
set_option synthInstance.maxHeartbeats 100000
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset Soundings71
open ProximityPrize.Benchmark Koala73.Protocol Screen
open scoped Polynomial Classical _root_.Differential
variable {J : Type} [Fintype J]
local notation "Poly" => MvPolynomial J (Polynomial K)
theorem dot_scale (c : (Polynomial K)) (p : Poly) :
    dotC (C c*p) = C (Polynomial.derivative c)*p + C c * dotC p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [←map_mul,dotC_C,dotC_C,Polynomial.derivative_mul,map_add,map_mul,map_mul]
  | add p q hp hq => rw [mul_add,dotC_add,hp,hq,dotC_add];ring
  | mul_X p i hp => rw [←mul_assoc,dotC_mul_X,hp,dotC_mul_X];ring
theorem dot_product (p q : Poly) :
    dotC (p*q) = dotC p * q + p * dotC q := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [dot_scale,dotC_C]
  | add p r hp hr => rw [add_mul,dotC_add,hp,hr,dotC_add];ring
  | mul_X p i hp => rw [mul_right_comm,dotC_mul_X,hp,dotC_mul_X];ring
def drive (A : Poly) (V : J → Poly) (p : Poly) :=
  dotC p*A + ∑ i, pderiv i p * V i
theorem drive_add (A : Poly) (V : J → Poly) (p q : Poly) :
    drive A V (p+q) = drive A V p + drive A V q := by
  simp only [drive,dotC_add,add_mul,map_add,sum_add_distrib]
  ring
theorem drive_mul (A : Poly) (V : J → Poly) (p q : Poly) :
    drive A V (p*q) = p * drive A V q + q * drive A V p := by
  simp only [drive,dot_product,pderiv_mul,mul_add,mul_sum]
  rw [add_add_add_comm (p * _) (∑ i, _),←sum_add_distrib]
  congr 1
  · ring
  apply sum_congr rfl
  intro i _
  ring
theorem drive_C (A : Poly) (V : J → Poly) (c : (Polynomial K)) :
    drive A V (C c) = C (Polynomial.derivative c)*A := by simp [drive,dotC_C]
theorem drive_var (A : Poly) (V : J → Poly) (j : J) :
    drive A V (MvPolynomial.X j) = V j := by
  have hz : dotC (MvPolynomial.X j : Poly) = 0 := by
    have hh := dotC_mul_X (1:Poly) j
    rw [one_mul,←map_one (C : (Polynomial K) →+* Poly),dotC_C] at hh
    simpa using hh
  rw [drive,hz,zero_mul,zero_add,sum_eq_single j]
  · simp
  · intro i _ hi;rw [pderiv_X_of_ne hi.symm,zero_mul]
  simp
abbrev Rat := FractionRing Raw
abbrev ιR : Raw →+* Rat := algebraMap _ _
theorem inj : Function.Injective ιR := IsFractionRing.injective _ _
theorem quot (z : Rat) : ∃ a b, ιR b ≠ 0 ∧ ιR a = z*ιR b := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=Raw) z
  have hn := (map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero hb)
  exact ⟨a,b,hn,(div_eq_iff hn).mp he⟩
def rule (A : Raw) (V : Fin 3 → Raw) : Rule Raw Rat where
  ρ := ιR
  inj := inj
  frac := quot
  δ :=
    { toFun := fun p => ιR (drive A V p) / ιR A
      map_zero' := by
        have hzero := drive_C A V 0
        simp only [map_zero,zero_mul] at hzero
        change ιR (drive A V 0) / ιR A = 0
        rw [hzero,map_zero,zero_div]
      map_add' := by intro p q;rw [drive_add,map_add,add_div] }
  prod := by
    intro p q
    change ιR (drive A V (p*q)) / ιR A = ιR p * (ιR (drive A V q) / ιR A) +
      ιR q * (ιR (drive A V p) / ιR A)
    rw [drive_mul,map_add,map_mul,map_mul,add_div,mul_div_assoc,mul_div_assoc]
end Koala73.Slices.Orbit.Soundings
end
end
