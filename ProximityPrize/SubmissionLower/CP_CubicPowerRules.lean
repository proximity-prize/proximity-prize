import ProximityPrize.SubmissionLower.CP_Graph24
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.R6966ProofPadeResidualBank
set_option Elab.async false

-- merge9 module CP_OwnedSpread
section Merged_CP_OwnedSpread

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace Checkpoint.OwnedSpread

noncomputable section
open Finset Polynomial
open K1_14 (Equation L Shape)
open K1_14_1 (CRTLift PoleData)
open K1_14_3 (Parent SeedClosure SeedField Surface)
open Research6966
open Research6969.SpreadCatalogue (shape box nodes moment node_eq pole_cap)

theorem samples {e : ℕ} {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G)
    {S : Finset Surface} {H : Equation} (on : NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H)
    (geo : ∀ q∈S, Parent q) (high : e≤H.natDegree) :
    ∃ (ys : Finset SeedClosure) (slope : SeedClosure→SeedClosure), ys.card=e ∧
      ∀ y∈ys, (∃ q∈NearBook.owning N.poly S, K1_14_3.OnSeedFibre q y (slope y)) ∧
        (G.map (algebraMap SeedField SeedClosure)).err slope y=0 := by
  classical
  let owned := NearBook.owning N.poly S
  have sub : owned ⊆ S := filter_subset _ _
  have live : owned.Nonempty := by
    by_contra absent
    have vanish : ∀ q ∈ owned, C (1 : Equation) ∈ q.asIdeal := by
      intro q hq
      exact (absent ⟨q, hq⟩).elim
    have dvd := NativeOrdinateMass.divides_of_member on.1 vanish
    have degree := natDegree_le_of_dvd dvd (one_ne_zero : (1 : Equation) ≠ 0)
    rw [natDegree_one] at degree
    exact (Nat.not_lt_of_ge degree) on.1.positive
  obtain ⟨f, T, v, projected, card, sheets⟩ :=
    Pade.Native.projected_sheets owned live (fun q hq => geo q (sub hq))
  have same := NearTerminal.same_degree on.1 projected
  obtain ⟨kept, keep, keepSize⟩ := exists_subset_card_eq
    (show e ≤ T.card by rw [card, ← same]; exact high)
  let emb : Pade.Native.Sep →+* SeedClosure :=
    (separableClosure SeedField SeedClosure).val.toRingHom
  let ordinates := kept.image emb
  let slope (z : SeedClosure) :=
    if pick : ∃ y ∈ kept, emb y = z then emb (v pick.choose) else 0
  have atPoint (y : Pade.Native.Sep) (hy : y ∈ kept) : slope (emb y) = emb (v y) := by
    have pick : ∃ z ∈ kept, emb z = emb y := ⟨y, hy, rfl⟩
    simp only [slope, dite_eq_left pick, emb.injective pick.choose_spec.2]
  have size : ordinates.card = e := (card_image_of_injective _ emb.injective).trans keepSize
  have graph (y : SeedClosure) (hy : y ∈ ordinates) :
      (∃ q ∈ owned, K1_14_3.OnSeedFibre q y (slope y)) ∧
        (G.map (algebraMap SeedField SeedClosure)).err slope y = 0 := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨q, hq, fibre⟩ := (Pade.Native.sheets_iff ..).mp (sheets z (keep hz))
    refine ⟨⟨q, hq, ?_⟩, ?_⟩
    · rw [atPoint z hz]
      exact fibre
    rw [Pade.Row.err, atPoint z hz]
    exact sub_eq_zero.mpr ((NativeGraphMarks.owner_iff N fibre).mp (mem_filter.mp hq).2)
  exact ⟨ordinates,slope,size,graph⟩

theorem of_bank_excluded {h e nodeRows poleMoment : ℕ} {D : PoleData h}
    (crt : CRTLift D) (word : K1.I → L) (lo : 2295 ≤ h) (hi : h ≤ 2328)
    (bank : Shape) (fits : TerminalBanks.inside bank shape)
    (top : 0 < bank.m * 179720) (small : bank.m * 179720 < K1.p)
    (boxFit : box 0 + box 1 ≤ bank.U) (charB : bank.B < K1.p)
    (width : bank.B * (131071-h) ≤ bank.m * 179720)
    (nodeCap : P1_7_1.nodeRows bank ≤ nodeRows)
    (poleCap : P1_7_1.groupedPoleMoment bank.B bank.J ≤ poleMoment)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    {S : Finset Surface} {H : Equation}
    (on : NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass crt word 179720 shape q)
    (ep : 0 < e)
    (exclude : PadeCutoff.excluded 179720 h e G.graphDegree e bank box nodeRows poleMoment) :
    H.natDegree < e := by
  classical
  let owned := NearBook.owning N.poly S
  have sub : owned ⊆ S := filter_subset _ _
  by_contra! high
  obtain ⟨ordinates,slope,size,graph⟩ := samples N on geo high
  have permitted := PadeCutoff.not_excluded (h:=h) (A:=179720) (e:=e)
    (by omega) (by omega) (by change h < 2130706433; omega) crt word box
    fits top small boxFit charB width nodeCap poleCap
    (fun q hq => geo q (sub hq)) (fun q hq => pass q (sub hq)) on.1 ep high ordinates slope
    ((G.primitive_map (algebraMap SeedField SeedClosure)).mpr gp) graph
  rw [Pade.Row.degree_map, size] at permitted
  exact permitted exclude

theorem of_excluded {h e : ℕ} {D : PoleData h} (crt : CRTLift D) (word : K1.I → L)
    (lo : 2295 ≤ h) (hi : h ≤ 2328)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    {S : Finset Surface} {H : Equation}
    (on : NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass crt word 179720 shape q)
    (ep : 0 < e)
    (excluded : PadeCutoff.excluded 179720 h e G.graphDegree e shape box nodes moment) :
    H.natDegree < e := by
  have width : shape.B * (131071-h) ≤ shape.m * 179720 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo _)).trans (by decide)
  exact of_bank_excluded crt word lo hi shape (by unfold TerminalBanks.inside; decide)
    (by decide) (by decide) (by decide) (by decide) width node_eq.le pole_cap
    N gp on geo pass ep excluded

private theorem exclude {h e a : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2328)
    (ap : 0 < a) (ep : 0 < e)
    (full : 2 * SpreadInterval.D * SpreadInterval.maxOrder shape e < shape.m * 179720)
    (cost : SpreadInterval.costSum shape 179720 e a e 2295 2328 ≤ 1280963110) :
    PadeCutoff.excluded 179720 h e a e shape box nodes moment := by
  apply SpreadInterval.excluded (by decide) lo hi (by decide) (by decide)
    ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;> apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;> decide +kernel

private theorem cost_three :
    SpreadInterval.costSum shape 179720 93 3 93 2295 2328 ≤ 1280963110 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem cost_four :
    SpreadInterval.costSum shape 179720 40 4 40 2295 2328 ≤ 1280963110 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem cost_five :
    SpreadInterval.costSum shape 179720 28 5 28 2295 2328 ≤ 1280963110 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem cost_six :
    SpreadInterval.costSum shape 179720 24 6 24 2295 2328 ≤ 1280963110 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

/-- The projected product of the actual owning parents has fewer ordinates
than the excluded all-owned sheet count for each graph degree. -/
theorem bound {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : K1.I → L)
    (lo : 2295 ≤ h) (hi : h ≤ 2328)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    {S : Finset Surface} {H : Equation}
    (on : NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass crt word 179720 shape q) :
    (G.graphDegree = 3 → H.natDegree < 93) ∧
    (G.graphDegree = 4 → H.natDegree < 40) ∧
    (G.graphDegree = 5 → H.natDegree < 28) ∧
    (G.graphDegree = 6 → H.natDegree < 24) := by
  have close : ∀ e a : ℕ, 0 < e → 0 < a →
      2 * SpreadInterval.D * SpreadInterval.maxOrder shape e < shape.m * 179720 →
      SpreadInterval.costSum shape 179720 e a e 2295 2328 ≤ 1280963110 →
      G.graphDegree = a → H.natDegree < e := by
    intro e a ep ap full cost degree
    apply of_excluded crt word lo hi N gp on geo pass ep
    rw [degree]
    exact exclude lo hi ap ep full cost
  exact ⟨close 93 3 (by decide) (by decide) (by decide) cost_three,
    close 40 4 (by decide) (by decide) (by decide) cost_four,
    close 28 5 (by decide) (by decide) (by decide) cost_five,
    close 24 6 (by decide) (by decide) (by decide) cost_six⟩

private structure Bank where
  profile : Shape
  nodeRows : ℕ
  poleMoment : ℕ
  cutoff : ℕ
  costCap : ℕ

private def bank : Fin 4 → Bank := ![
  ⟨⟨2978,4150,900,530820⟩,794969684312064,8153520265892,83,1275868013⟩,
  ⟨⟨2950,4111,900,530820⟩,778340368384000,7909447957828,37,1257679217⟩,
  ⟨⟨2925,4076,900,530820⟩,763649241907200,7694683066018,27,1239929188⟩,
  ⟨⟨2925,4057,900,530820⟩,763649241907200,7579775322151,23,1233091374⟩]

private theorem node_rows (i : Fin 4) : P1_7_1.nodeRows (bank i).profile = (bank i).nodeRows := by
  have first : 2 * (bank i).profile.J ≤ (bank i).profile.m := by fin_cases i <;> decide
  have second : (bank i).profile.m + (bank i).profile.J ≤ (bank i).profile.B+1 := by fin_cases i <;> decide
  have rank := P1_7_1_2.six_nodeRows (bank i).profile first second
  have closed : 262144*P1_7_1_2.sixPerNode ((bank i).profile.m-2*(bank i).profile.J)
      (bank i).profile.J = 6*(bank i).nodeRows := by fin_cases i <;> decide +kernel
  rw [closed] at rank
  omega

private theorem pole_moment (i : Fin 4) :
    P1_7_1.groupedPoleMoment (bank i).profile.B (bank i).profile.J ≤ (bank i).poleMoment := by
  fin_cases i <;> exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

private theorem cost_bank (i : Fin 4) :
    SpreadInterval.costSum (bank i).profile 179720 (bank i).cutoff (i.val+3) (bank i).cutoff
      2295 2328 ≤ (bank i).costCap := by
  fin_cases i <;> exact ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem exclude_bank {h : ℕ} (i : Fin 4) (lo : 2295 ≤ h) (hi : h ≤ 2328) :
    PadeCutoff.excluded 179720 h (bank i).cutoff (i.val+3) (bank i).cutoff (bank i).profile
      box (bank i).nodeRows (bank i).poleMoment := by
  have ap : 0 < i.val+3 := by omega
  have ep : 0 < (bank i).cutoff := by fin_cases i <;> decide
  have narrow : (bank i).profile.J < SpreadInterval.D - 2328 := by fin_cases i <;> decide
  have wide : (bank i).profile.B * (SpreadInterval.D-2295) ≤ (bank i).profile.m*179720 := by
    fin_cases i <;> decide
  have order : 2 * SpreadInterval.D * SpreadInterval.maxOrder (bank i).profile (bank i).cutoff <
      (bank i).profile.m*179720 := by fin_cases i <;> decide
  apply SpreadInterval.excluded (by decide) lo hi (by decide) narrow ap ep wide order
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;> apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (cost_bank i)) _).trans_lt
  all_goals fin_cases i <;> decide +kernel

theorem bound_optimized {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : K1.I → L)
    (lo : 2295 ≤ h) (hi : h ≤ 2328)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    {S : Finset Surface} {H : Equation}
    (on : NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass crt word 179720 shape q) :
    (G.graphDegree = 3 → H.natDegree < 83) ∧
    (G.graphDegree = 4 → H.natDegree < 37) ∧
    (G.graphDegree = 5 → H.natDegree < 27) ∧
    (G.graphDegree = 6 → H.natDegree < 23) := by
  have step (i : Fin 4) (degree : G.graphDegree = i.val+3) : H.natDegree < (bank i).cutoff := by
    have fits : TerminalBanks.inside (bank i).profile shape := by unfold TerminalBanks.inside; fin_cases i <;> decide
    have top : 0 < (bank i).profile.m*179720 := by fin_cases i <;> decide
    have small : (bank i).profile.m*179720 < K1.p := by fin_cases i <;> decide
    have boxFit : box 0+box 1 ≤ (bank i).profile.U := by fin_cases i <;> decide
    have charB : (bank i).profile.B < K1.p := by fin_cases i <;> decide
    have width : (bank i).profile.B*(131071-h) ≤ (bank i).profile.m*179720 := by
      apply (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo _)).trans
      fin_cases i <;> decide
    have ep : 0 < (bank i).cutoff := by fin_cases i <;> decide
    apply of_bank_excluded crt word lo hi (bank i).profile fits top small boxFit charB width
      (node_rows i).le (pole_moment i) N gp on geo pass ep
    rw [degree]
    exact exclude_bank i lo hi
  exact ⟨step 0, step 1, step 2, step 3⟩

#print axioms of_excluded
#print axioms bound
#print axioms bound_optimized

end
end Checkpoint.OwnedSpread

end Merged_CP_OwnedSpread

-- merge9 module CP_CubicPowerRules
section Merged_CP_CubicPowerRules

set_option Elab.async false
set_option autoImplicit true

namespace Checkpoint.SharedPhysicalModel
noncomputable section
open Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift jetConstant)
open K1_14_1_4 (doubleMap evalRaw specialized)
open K1_14_3 (SeedField SeedClosure fibreRow)
open Research6966
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

private abbrev extField:=algebraMap SeedField SeedClosure

/-- Use the very same primitive physical polynomial when switching from
a native helper test to a forced-power test after passage to the seed closure. -/
theorem compatible {h} {D:PoleData h} (Crt:CRTLift D) {G:Pade.Row SeedField}
    (gp:G.primitive) (N:PadeNativeQuotient.Native G) (physical:HelperPhysicalModel.Model Crt N.poly) :
    ∃ M:PadeConcentration.Model Crt G,M.raw=physical.raw := by
  obtain ⟨basis⟩:=PadeConcentration.exists_model Crt gp
  have raw:doubleMap extField (doubleMap evalRaw physical.raw)=doubleMap PadeRawField.rawField physical.raw:=by
    ext j i
    simp only [doubleMap,coe_mapRingHom,coeff_map,PadeRawField.rawField,RingHom.comp_apply]
  have scalar (c:SeedField):doubleMap extField (jetConstant c)=jetConstant (extField c):=by
    simp only [jetConstant,doubleMap,coe_mapRingHom,Polynomial.map_C,RingHom.comp_apply]
  have fixed (c:SeedClosure):basis.transform (jetConstant c)=jetConstant c:=basis.transform.commutes c
  refine ⟨⟨physical.raw,physical.primitive,basis.transform,extField physical.c*N.scalar,
    mul_ne_zero ((map_ne_zero extField).mpr physical.unit_c) N.nonzero,?_,basis.onRows,basis.leading⟩,rfl⟩
  rw [←raw,physical.eq,map_mul,scalar,←basis.onRows,N.eq,map_mul,fixed,map_mul jetConstant,mul_assoc]

end
end Checkpoint.SharedPhysicalModel

namespace Checkpoint.PowerBox
noncomputable section
open K1_14 (Shape)
open K1_14_4 (gradeWidth)
open Research6966 Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def balanced (n:ℕ):ℕ:=n/2*(n-n/2)

private theorem near_half {x y n:ℕ} (order:x≤y) (room:x+y≤n):x*y≤balanced n:=by
  let m:=n/2
  have h:x≤m:=by dsimp [m];omega
  have hm:2*m≤n:=by dsimp [m];omega
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le h
  obtain ⟨c,hc⟩:=Nat.exists_eq_add_of_le hm
  have ht:y≤n-x:=by omega
  apply (Nat.mul_le_mul_left x ht).trans
  change x*(n-x)≤m*(n-m)
  rw [show n-x=c+d+m by omega,show n-m=c+m by omega,hd]
  nlinarith only [Nat.zero_le (d*d),Nat.zero_le (d*c)]

theorem balanced_le {x y n:ℕ} (room:x+y≤n):x*y≤balanced n:=by
  rcases le_total x y with h|h
  · exact near_half h room
  · rw [Nat.mul_comm];apply near_half h;omega

theorem seed_sum (Q:K1_14.Jet):
    K1_14_2_2_2_1.seedDegree Q ≤ PadeNativeQuotient.axis Q 0+PadeNativeQuotient.axis Q 1 := by
  let S:=K1_14_2_2_2_1.seedVariables Q
  change S.totalDegree≤S.degreeOf 0+S.degreeOf 1
  apply Finset.sup_le
  intro d hd
  change d.sum (fun _ n=>n)≤_
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]
  exact Nat.add_le_add ((MvPolynomial.degreeOf_le_iff.mp le_rfl) _ hd) ((MvPolynomial.degreeOf_le_iff.mp le_rfl) _ hd)

def boundGrade (B J W w:ℕ):ℕ:=min B ((W+J)/w)

theorem grade_le {B J W w smallW largeW j:ℕ} (positive:0<w) (step:w≤smallW)
    (top:W≤largeW) (index:j≤J):gradeWidth smallW B W j≤boundGrade B J largeW w+1-j := by
  let b:=min B ((W+j)/smallW)
  have sw:0<smallW:=positive.trans_le step
  have room:b*smallW≤W+j:=(Nat.le_div_iff_mul_le sw).mp (min_le_right ..)
  have l:b≤boundGrade B J largeW w:=le_min (min_le_left ..) ((Nat.le_div_iff_mul_le positive).mpr
    (((Nat.mul_le_mul_left b step).trans room).trans (Nat.add_le_add top index)))
  change min (B+1) ((W+j)/smallW+1)-j≤_+1-j
  have eq:min (B+1) ((W+j)/smallW+1)=b+1:=by dsimp [b];omega
  rw [eq]
  omega

def residual (step W B J e k t a wt U lower:ℕ):ℕ :=
  if t*a≤B ∧ t≤J ∧ t*wt≤W ∧ t*lower≤2*U then
    SpreadWindow.lex (boundGrade (B-t*a) (J-t) (W-t*wt) step) (J-t) e (k-t) *
       balanced (2*(U+1)-t*lower)
  else 0

theorem residual_le {step W B J e k t a wt U lower s H weight:ℕ} (axis:Fin 2→ℕ)
    (pos:0<s) (w:s≤step) (top:W≤H) (physical:weight≤wt) (seed:lower≤axis 0+axis 1) :
    PadeResidualBank.cost step W B J e k t a wt (fun _=>U) axis ≤
      residual s H B J e k t a weight U lower := by
  unfold PadeResidualBank.cost
  split
  · rename_i allowed
    obtain ⟨ba,jt,ww,axes⟩:=allowed
    have a0:t*axis 0≤U:=axes 0
    have a1:t*axis 1≤U:=axes 1
    have hs:t*lower≤t*axis 0+t*axis 1:=by simpa only [Nat.mul_add] using Nat.mul_le_mul_left t seed
    have fit:t*lower≤2*U:=by omega
    have phys:(t*weight)≤W:=(Nat.mul_le_mul_left t physical).trans ww
    rw [residual,ite_eq_left ⟨ba,jt,phys.trans top,fit⟩]
    let b:=boundGrade (B-t*a) (J-t) (H-t*weight) s
    rw [←sum_mul]
    apply Nat.mul_le_mul _ _
    · refine (sum_le_sum (fun j hj=>Nat.sub_le_sub_right (grade_le pos w
        ((Nat.sub_le_sub_right top _).trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ physical) H))
        (Nat.lt_succ_iff.mp (mem_range.mp hj))) _)).trans ?_
      exact SpreadWindow.lex_ge b (J-t) e (k-t)
    · change (U-t*axis 0+1)*(U-t*axis 1+1)≤_
      apply balanced_le
      omega
  · exact Nat.zero_le _

end
end Checkpoint.PowerBox

namespace Checkpoint.CubicPowerRules
noncomputable section
open Finset Module Polynomial
open K1 (p)
open K1_14 (Shape Equation FX L)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField SeedClosure)
open Research6966
open KoalaRect (area rectDebit rectCapacity rectPower rectEvaluated)
open PowerBox (residual grade_le boundGrade)
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

structure Case where
  bank:P1_7.Bank
  grade:ℕ
  graph:ℕ
  hits:ℕ
  weight:ℕ
  seed:ℕ
  side:ℕ
abbrev A:ℕ:=179720
abbrev Case.box (b : Case) : Fin 2 → ℕ := fun _ => b.side
abbrev Case.shape (b:Case):=b.bank.shape
abbrev Case.N (b:Case):=b.shape.m*A
abbrev Case.maxK (b:Case):=b.shape.J+b.shape.B/b.grade+1

def maxW (b:Case) (lo k:ℕ):=b.N-2*lo*(k-1)-1
def caseCost (b:Case) (lo hi k:ℕ):ℕ:=
  let W:=maxW b lo k
  let cap:=boundGrade b.shape.B b.shape.J W (131071-hi)
  let t:=Pade.layers b.graph b.hits cap b.shape.J k
  min (SpreadWindow.lex cap b.shape.J b.grade k * area b.box)
    (residual (131071-hi) W b.shape.B b.shape.J b.grade k t b.graph b.weight b.side b.seed)
def total (b:Case) (lo hi:ℕ) := HelperWindowGrouping.sumCount (fun i=>caseCost b lo hi (i+1)) b.maxK
def due (b:Case) (h fee:ℕ):=rectDebit h b.bank.nodeRows b.bank.poleMoment b.box+2*h*fee
def supply (b:Case) (h:ℕ):=area b.box*HelperWindowPrefix.volume b.N b.shape.B b.shape.J (131071-h)
def Positive (b:Case) (lo hi:ℕ):Prop:=
  due b lo (total b lo hi)<supply b lo ∧ due b hi (total b lo hi)<supply b hi
instance (b:Case) (lo hi:ℕ):Decidable (Positive b lo hi):=by unfold Positive;infer_instance

private theorem supply_eq (b:Case) {h:ℕ} (narrow:b.shape.J<131071-h):
    supply b h=area b.box*SpreadBucket.raw b.shape A h := by
  unfold supply SpreadBucket.raw
  rw [HelperWindowPrefix.volume_eq_shapeSum _ _ _ narrow]
  congr 2
  funext q j
  rw [Nat.mul_comm (131071-h)]

theorem positive_height (b:Case) {lo hi h:ℕ} (left:lo≤h) (right:h≤hi)
    (hiD:hi≤131071) (narrow:b.shape.J<131071-hi) (full:b.shape.B*(131071-lo)≤b.N)
    (cert:Positive b lo hi):due b h (total b lo hi)<area b.box*SpreadBucket.raw b.shape A h := by
  let fee:=total b lo hi
  let B:=(b.box 0+b.box 1+2)*b.bank.poleMoment+2*fee
  have charge (t:ℕ):due b t fee=area b.box*b.bank.nodeRows+t*B:=by unfold due rectDebit B;ring
  have source (t:ℕ) (l:lo≤t) (r:t≤hi):area b.box*SpreadBucket.raw b.shape A t=
      area b.box*SpreadBucket.raw b.shape A lo+(t-lo)*(area b.box*SpreadBucket.slope b.shape):=by
    rw [SpreadBucket.raw_affine l (r.trans hiD) full];ring
  obtain ⟨first,last⟩:=cert
  change due b lo fee<_ at first
  change due b hi fee<_ at last
  rw [charge,supply_eq b (narrow.trans_le (Nat.sub_le_sub_left (left.trans right) _))] at first
  rw [charge,supply_eq b narrow,source hi (left.trans right) le_rfl] at last
  rw [charge,source h left right]
  exact SpreadBucket.affine_pos left right first last

/-- The physical bank alone rules out these actual projected sheets.
The primitive polynomial, the chart, and all of the sheets are fixed
before the interpolation cutoff is chosen. -/
theorem excluded (b:Case) {lo hi h:ℕ} (hp:0<h) (left:lo≤h) (right:h≤hi) (hiD:hi<131071)
    (narrow:b.shape.J<131071-hi) (full:b.shape.B*(131071-lo)≤b.N)
    (size:b.N<p) (nonzero:0<b.N) (rank:P3_7_1.BankOK b.bank) (within:b.side+b.side≤b.shape.U)
    (ep:0<b.grade) (cert:Positive b lo hi) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {env:Shape} (fits:TerminalBanks.inside b.shape env) {parents:Finset Surface}
    (geo:∀q∈parents,Parent q) (pass:∀q∈parents,TerminalBanks.Pass Crt word A env q)
    {f:Equation} (pr:ProjectedProduct parents f) (grade:b.grade≤f.natDegree)
    {G:Pade.Row SeedField} (gp:G.primitive) (eq:G.graphDegree=b.graph) (native:PadeNativeQuotient.Native G)
    (physical:HelperPhysicalModel.Model Crt native.poly)
    (wt:b.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) physical.raw)
    (seed:b.seed≤K1_14_2_2_2_1.seedDegree native.poly)
    (ys:Finset SeedClosure) (v:SeedClosure→SeedClosure) (num:ys.card=b.hits) (many:2*b.graph-1<b.hits)
    (sheets:∀y∈ys,(∃q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧
      (G.map (algebraMap SeedField SeedClosure)).err v y=0) : False := by
  classical
  obtain ⟨M,same⟩:=SharedPhysicalModel.compatible Crt gp native physical
  let F:=fun W=>finrank FX (rectEvaluated Crt word b.shape W b.box)
  have hl:h≤131070:=by omega
  have step:0<131071-hi:=by omega
  have sw:131071-hi≤131071-h:=Nat.sub_le_sub_left right _
  have wp:0<131071-h:=step.trans_le sw
  have basis:K1_14_1.rawWidthCond h b.shape (b.N-1):=by
    intro q hq j _
    rw [Nat.sub_add_cancel nonzero]
    exact (Nat.mul_le_mul hq (Nat.sub_le_sub_left left _)).trans (full.trans (Nat.le_add_right ..))
  have floor:=KoalaRect.rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (b.N-1) b.box within
    rank.moment.2 basis rank.nodes.le rank.moment.1
  rw [Nat.sub_add_cancel nonzero] at floor
  have lex (W:ℕ) (hw:W<b.N):F W≤rectCapacity A h b.shape b.grade b.box (fun _=>0) W:=by
    apply KoalaRect.rectCutoff_finrank_le _ _ _ _ _ _ _ _ pr.primitive.ne_zero grade wp ep
    · intro P hP;exact K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word b.shape W b.box hP)
    · intro P hP;exact KoalaRect.rectEvaluated_axis Crt word hP
    · intro P hP hn;exact P0_10_1.leading_bound hp hl Crt word b.shape W P (KoalaRect.rectEvaluated_le Crt word b.shape W b.box hP) hn
    · intro P hP hn;exact KoalaRect.rectDivides hp Crt word A b.shape b.box size geo (fun q hq=>pass q hq _ fits) pr hw hP hn
    · intro z;simpa [KoalaRect.rectSlots,area] using KoalaRect.rectSlots_antitone b.box (KoalaRect.axisDegree f) (Nat.zero_le z)
  have live (W:ℕ) (hw:W<b.N) : F W≤caseCost b lo hi (rectPower A h b.shape W):=by
    let k:=rectPower A h b.shape W
    let r:=(b.N-1-W)/(2*h)
    have kr:k=r+1:=Nat.add_comm ..
    have div:r*(2*h)≤b.N-1-W:=Nat.div_mul_le_self ..
    have issued:W+2*h*r<b.N:=by rw [Nat.mul_comm (2*h) r];omega
    have rangeW:W≤maxW b lo k:=by
      unfold maxW;rw [kr,Nat.add_sub_cancel]
      have lower:=Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 left)
      omega
    let cap:=boundGrade b.shape.B b.shape.J (maxW b lo k) (131071-hi)
    apply le_min ((lex W hw).trans (SpreadWindow.rect_lex A h b.grade k W cap b.shape b.box wp ep rfl
      (fun j hj=>grade_le step sw rangeW hj)))
    have upper:min b.shape.B ((W+b.shape.J)/(131071-h))≤cap:=by
      let n:=min b.shape.B ((W+b.shape.J)/(131071-h))
      have l:n*(131071-h)≤W+b.shape.J:=(Nat.le_div_iff_mul_le wp).mp (min_le_right ..)
      exact le_min (min_le_left ..) ((Nat.le_div_iff_mul_le step).mpr
        (((Nat.mul_le_mul_left n sw).trans l).trans (Nat.add_le_add_right rangeW _)))
    have safe:r+1<p:=by have le:r≤b.N-1-W:=Nat.div_le_self ..;omega
    have ord:2*G.graphDegree-1<ys.card:=by rwa [eq,num]
    have hraw:=PadeResidualBank.concentration_rank hp hl Crt word b.box fits safe issued geo pass pr grade gp M native ys v sheets ord cap upper
    rw [eq,num,←kr,same] at hraw
    exact hraw.trans (PowerBox.residual_le _ step sw rangeW wt (seed.trans (PowerBox.seed_sum _)))
  have cap:=SpreadBucket.sum_by_order (scale:=1) (K:=b.maxK) hp F (caseCost b lo hi)
    (fun W hw _=>by simpa only [one_mul] using live W hw)
    (fun W hw far=>Nat.eq_zero_of_le_zero ((lex W hw).trans_eq (SpreadWindow.rect_zero A h b.grade W b.shape b.box wp ep far)))
  have sum_eq:(∑ k∈range b.maxK,caseCost b lo hi (k+1))=total b lo hi:=
    (HelperWindowGrouping.sumCount_eq ..).symm
  rw [one_mul,sum_eq] at cap
  change area b.box*SpreadBucket.raw b.shape A h≤rectDebit h b.bank.nodeRows b.bank.poleMoment b.box+∑ W∈range b.N,F W at floor
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _))) (positive_height b left right hiD.le narrow full cert)

end
end Checkpoint.CubicPowerRules

end Merged_CP_CubicPowerRules
