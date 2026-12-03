import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
import ProximityPrize.SubmissionLower.CP_MidJoinStockLedger
import ProximityPrize.SubmissionLower.R6966ProofPadeResidualBank
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockRows0_c77cf7ce9225d969
import ProximityPrize.SubmissionLower.CP_MidJoinStockFast
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockVariants0_d6bdb309b470ee59
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockVariants3_73eceb19aa901e8e
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockVariants6_694d5d0e5a5a9d51
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockVariants9_d72ef7138ebadc2d
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockVariants12_9c24a1b7fef7286a
import ProximityPrize.SubmissionLower.CP_MidJoinStockHelper
import ProximityPrize.SubmissionLower.CP_Batch_CubicHelperFree_1e15e2c3575bdc46
import ProximityPrize.SubmissionLower.CP_CubicContactWindows
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.R6966ProofNativeGraphExceptional
import ProximityPrize.SubmissionLower.Z6969Pack0096
import ProximityPrize.SubmissionLower.CP_LightPacketQuadRows
import ProximityPrize.SubmissionLower.CP_Batch_LightPacketRates_5267db97e8e24eda
import ProximityPrize.SubmissionLower.CP_CubicPowerRules
import ProximityPrize.SubmissionLower.CP_CubicHelperBand07
import ProximityPrize.SubmissionLower.CP_Batch_HeadLimits_307ea10b8117ff31
import ProximityPrize.SubmissionLower.CP_Batch_HelperRescueCubic27_aea8d87f220aa39f
import ProximityPrize.SubmissionLower.CP_HelperRescueGraph
import ProximityPrize.SubmissionLower.CP_HigherPinnedMain
set_option Elab.async false

-- merge9 module CP_MidJoinStockPower
section Merged_CP_MidJoinStockPower

set_option Elab.async false
set_option autoImplicit true

namespace Checkpoint.MidJoinStockPower
open Research6969

namespace SharedPhysicalModel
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
end SharedPhysicalModel

namespace PowerBox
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
end PowerBox

namespace PowerExclusion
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
abbrev A:ℕ:=179720
abbrev side:ℕ:=265410
abbrev box : Fin 2→ℕ:=fun _=>side
abbrev Case.shape (b:Case):=b.bank.shape
abbrev Case.N (b:Case):=b.shape.m*A
abbrev Case.maxK (b:Case):=b.shape.J+b.shape.B/b.grade+1

def maxW (b:Case) (lo k:ℕ):=b.N-2*lo*(k-1)-1
def caseCost (b:Case) (lo hi k:ℕ):ℕ:=
  let W:=maxW b lo k
  let cap:=boundGrade b.shape.B b.shape.J W (131071-hi)
  let t:=Pade.layers b.graph b.hits cap b.shape.J k
  min (SpreadWindow.lex cap b.shape.J b.grade k * area box)
    (residual (131071-hi) W b.shape.B b.shape.J b.grade k t b.graph b.weight side b.seed)
def total (b:Case) (lo hi:ℕ) := HelperWindowGrouping.sumCount (fun i=>caseCost b lo hi (i+1)) b.maxK
def due (b:Case) (h fee:ℕ):=rectDebit h b.bank.nodeRows b.bank.poleMoment box+2*h*fee
def supply (b:Case) (h:ℕ):=area box*HelperWindowPrefix.volume b.N b.shape.B b.shape.J (131071-h)
def Positive (b:Case) (lo hi:ℕ):Prop:=
  due b lo (total b lo hi)<supply b lo ∧ due b hi (total b lo hi)<supply b hi
instance (b:Case) (lo hi:ℕ):Decidable (Positive b lo hi):=by unfold Positive;infer_instance

private theorem supply_eq (b:Case) {h:ℕ} (narrow:b.shape.J<131071-h):
    supply b h=area box*SpreadBucket.raw b.shape A h := by
  unfold supply SpreadBucket.raw
  rw [HelperWindowPrefix.volume_eq_shapeSum _ _ _ narrow]
  congr 2
  funext q j
  rw [Nat.mul_comm (131071-h)]

theorem positive_height (b:Case) {lo hi h:ℕ} (left:lo≤h) (right:h≤hi)
    (hiD:hi≤131071) (narrow:b.shape.J<131071-hi) (full:b.shape.B*(131071-lo)≤b.N)
    (cert:Positive b lo hi):due b h (total b lo hi)<area box*SpreadBucket.raw b.shape A h := by
  let fee:=total b lo hi
  let B:=(box 0+box 1+2)*b.bank.poleMoment+2*fee
  have charge (t:ℕ):due b t fee=area box*b.bank.nodeRows+t*B:=by unfold due rectDebit B;ring
  have source (t:ℕ) (l:lo≤t) (r:t≤hi):area box*SpreadBucket.raw b.shape A t=
      area box*SpreadBucket.raw b.shape A lo+(t-lo)*(area box*SpreadBucket.slope b.shape):=by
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
    (size:b.N<p) (nonzero:0<b.N) (rank:P3_7_1.BankOK b.bank) (within:side+side≤b.shape.U)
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
  let F:=fun W=>finrank FX (rectEvaluated Crt word b.shape W box)
  have hl:h≤131070:=by omega
  have step:0<131071-hi:=by omega
  have sw:131071-hi≤131071-h:=Nat.sub_le_sub_left right _
  have wp:0<131071-h:=step.trans_le sw
  have basis:K1_14_1.rawWidthCond h b.shape (b.N-1):=by
    intro q hq j _
    rw [Nat.sub_add_cancel nonzero]
    exact (Nat.mul_le_mul hq (Nat.sub_le_sub_left left _)).trans (full.trans (Nat.le_add_right ..))
  have floor:=KoalaRect.rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (b.N-1) box within
    rank.moment.2 basis rank.nodes.le rank.moment.1
  rw [Nat.sub_add_cancel nonzero] at floor
  have lex (W:ℕ) (hw:W<b.N):F W≤rectCapacity A h b.shape b.grade box (fun _=>0) W:=by
    apply KoalaRect.rectCutoff_finrank_le _ _ _ _ _ _ _ _ pr.primitive.ne_zero grade wp ep
    · intro P hP;exact K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word b.shape W box hP)
    · intro P hP;exact KoalaRect.rectEvaluated_axis Crt word hP
    · intro P hP hn;exact P0_10_1.leading_bound hp hl Crt word b.shape W P (KoalaRect.rectEvaluated_le Crt word b.shape W box hP) hn
    · intro P hP hn;exact KoalaRect.rectDivides hp Crt word A b.shape box size geo (fun q hq=>pass q hq _ fits) pr hw hP hn
    · intro z;simpa [KoalaRect.rectSlots,area] using KoalaRect.rectSlots_antitone box (KoalaRect.axisDegree f) (Nat.zero_le z)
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
    apply le_min ((lex W hw).trans (SpreadWindow.rect_lex A h b.grade k W cap b.shape box wp ep rfl
      (fun j hj=>grade_le step sw rangeW hj)))
    have upper:min b.shape.B ((W+b.shape.J)/(131071-h))≤cap:=by
      let n:=min b.shape.B ((W+b.shape.J)/(131071-h))
      have l:n*(131071-h)≤W+b.shape.J:=(Nat.le_div_iff_mul_le wp).mp (min_le_right ..)
      exact le_min (min_le_left ..) ((Nat.le_div_iff_mul_le step).mpr
        (((Nat.mul_le_mul_left n sw).trans l).trans (Nat.add_le_add_right rangeW _)))
    have safe:r+1<p:=by have le:r≤b.N-1-W:=Nat.div_le_self ..;omega
    have ord:2*G.graphDegree-1<ys.card:=by rwa [eq,num]
    have hraw:=PadeResidualBank.concentration_rank hp hl Crt word box fits safe issued geo pass pr grade gp M native ys v sheets ord cap upper
    rw [eq,num,←kr,same] at hraw
    exact hraw.trans (PowerBox.residual_le _ step sw rangeW wt (seed.trans (PowerBox.seed_sum _)))
  have cap:=SpreadBucket.sum_by_order (scale:=1) (K:=b.maxK) hp F (caseCost b lo hi)
    (fun W hw _=>by simpa only [one_mul] using live W hw)
    (fun W hw far=>Nat.eq_zero_of_le_zero ((lex W hw).trans_eq (SpreadWindow.rect_zero A h b.grade W b.shape box wp ep far)))
  have sum_eq:(∑ k∈range b.maxK,caseCost b lo hi (k+1))=total b lo hi:=
    (HelperWindowGrouping.sumCount_eq ..).symm
  rw [one_mul,sum_eq] at cap
  change area box*SpreadBucket.raw b.shape A h≤rectDebit h b.bank.nodeRows b.bank.poleMoment box+∑ W∈range b.N,F W at floor
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _))) (positive_height b left right hiD.le narrow full cert)

end
end PowerExclusion

namespace PowerSheets
noncomputable section
open Research6966 PowerExclusion Finset Polynomial
open K1 (I)
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField SeedClosure)
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def entry (e a off lower wt:ℕ):Case:=
  ⟨⟨Research6969.SpreadCatalogue.shape,Research6969.SpreadCatalogue.nodes,Research6969.SpreadCatalogue.moment⟩,
  e,a,e-off,wt,lower⟩

theorem prohibit_on {firstHeight lastHeight e a off lower wt:ℕ} {ends:List ℕ}
    (checked:MidJoinStockWindow.Cover (Positive (entry e a off lower wt)) lastHeight firstHeight ends) (start:2433≤firstHeight) (finish:lastHeight≤2579)
    (ep:0<e) (many:2*a-1<e-off) {h} {D:PoleData h} (Crt:CRTLift D) (word:I→L)
    (lo:firstHeight≤h) (hi:h≤lastHeight) (S:Finset Surface) (has:S.Nonempty) (geo:∀q∈S,Parent q)
    (pass:∀q∈S,TerminalBanks.Pass Crt word A Research6969.SpreadCatalogue.shape q)
    {f:Equation} (whole:ProjectedProduct S f) (degree:e≤f.natDegree)
    {G:Pade.Row SeedField} (native:PadeNativeQuotient.Native G) (gp:G.primitive) (grade:G.graphDegree=a)
    (physical:HelperPhysicalModel.Model Crt native.poly)
    (weight:wt≤RawPhysicalDegree.weight (131071-h) (131071-h-1) physical.raw)
    (seed:lower≤K1_14_2_2_2_1.seedDegree native.poly)
    (control:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (off+a)) : False := by
  classical
  obtain ⟨f',T,v,pr,size,sheets⟩:=Pade.Native.projected_sheets S has geo
  let on:=T.filter (fun y=>(G.map (algebraMap SeedField Pade.Native.Sep)).err v y=0)
  let away:=T\on
  have miss:=control away v (by
    intro y hy
    obtain ⟨mem,bad⟩:=mem_sdiff.mp hy
    exact ⟨sheets y mem,fun zero=>bad (mem_filter.mpr ⟨mem,zero⟩)⟩)
  rw [Pade.Row.degree_map,grade] at miss
  have total:on.card+away.card=T.card:=by
    rw [Nat.add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have sz:e≤T.card:=degree.trans_eq ((NearTerminal.same_degree whole pr).trans size.symm)
  obtain ⟨kept,sub,keepSize⟩:=exists_subset_card_eq (show e-off≤on.card by omega)
  let emb:Pade.Native.Sep→+*SeedClosure:=(separableClosure SeedField SeedClosure).val.toRingHom
  let pts:=kept.image emb
  let velocity (z:SeedClosure):=if H:∃y∈kept,emb y=z then emb (v H.choose) else 0
  have atPoint y (hy:y∈kept):velocity (emb y)=emb (v y):=by
    have H:∃z∈kept,emb z=emb y:=⟨y,hy,rfl⟩
    simp only [velocity,dite_eq_left H,emb.injective H.choose_spec.2]
  have n:pts.card=e-off:=(card_image_of_injective _ emb.injective).trans keepSize
  let b:=entry e a off lower wt
  have rank:P3_7_1.BankOK b.bank:=⟨Research6969.SpreadCatalogue.node_eq,Research6969.SpreadCatalogue.pole_cap,
    by change 4184<K1.p;decide⟩
  obtain ⟨l,r,first,lh,hr,rhi,pos⟩:=MidJoinStockWindow.covered_from checked lo hi
  have wide : b.shape.B*(131071-l)≤b.N := by
    change 4184*(131071-l)≤3000*179720
    exact (Nat.mul_le_mul_left 4184 (Nat.sub_le_sub_left (start.trans first) _)).trans (by decide)
  have narrow:b.shape.J<131071-r:=by change 900<131071-r;omega
  have fits:TerminalBanks.inside b.shape Research6969.SpreadCatalogue.shape:=by
    change 0<3000 ∧ 4184≤4184 ∧ 900≤900 ∧ 530820≤530820
    decide
  refine PowerExclusion.excluded b (by omega) lh hr (by omega) narrow wide (by change 3000*179720<K1.p;decide)
    (by change 0<3000*179720;decide) rank (by change 265410+265410≤530820;decide)
    ep pos Crt word fits geo pass whole degree gp grade native physical weight seed pts velocity n many ?_
  intro y hy
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
  obtain ⟨tz,ok⟩:=mem_filter.mp (sub hz)
  rw [atPoint z hz]
  refine ⟨(Pade.Native.sheets_iff S z (v z)).mp (sheets z tz),?_⟩
  change (G.a.map (algebraMap SeedField SeedClosure)).eval (emb z)*velocity (emb z)-
    (G.b.map (algebraMap SeedField SeedClosure)).eval (emb z)=0
  rw [atPoint z hz]
  have lifted (Q:Polynomial SeedField):
      emb ((Q.map (algebraMap SeedField Pade.Native.Sep)).eval z)=(Q.map (algebraMap SeedField SeedClosure)).eval (emb z):=by
    rw [eval_map,eval_map]
    exact (Polynomial.aeval_algHom_apply (separableClosure SeedField SeedClosure).val z Q).symm
  have law:=congrArg emb ok
  simp only [Pade.Row.err,Pade.Row.map,map_sub,map_mul,map_zero] at law
  rwa [lifted,lifted] at law

end
end PowerSheets


namespace Receipt
open PowerExclusion PowerSheets MidJoinStockWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem pass21 : Positive (entry 23 5 4 1025 642459) 2433 2579 := by
  decide +kernel

theorem covered21 : Cover (Positive (entry 23 5 4 1025 642459)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass21, rfl⟩

private theorem pass22 : Positive (entry 23 5 4 2049 642459) 2433 2579 := by
  decide +kernel

theorem covered22 : Cover (Positive (entry 23 5 4 2049 642459)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass22, rfl⟩

private theorem pass23 : Positive (entry 23 6 3 1025 770951) 2433 2579 := by
  decide +kernel

theorem covered23 : Cover (Positive (entry 23 6 3 1025 770951)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass23, rfl⟩

private theorem pass24 : Positive (entry 23 6 3 2049 770951) 2433 2579 := by
  decide +kernel

theorem covered24 : Cover (Positive (entry 23 6 3 2049 770951)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass24, rfl⟩

private theorem pass25 : Positive (entry 23 6 3 4097 770951) 2433 2579 := by
  decide +kernel

theorem covered25 : Cover (Positive (entry 23 6 3 4097 770951)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass25, rfl⟩

private theorem pass26 : Positive (entry 23 6 3 8193 770951) 2433 2579 := by
  decide +kernel

theorem covered26 : Cover (Positive (entry 23 6 3 8193 770951)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass26, rfl⟩

private theorem pass27 : Positive (entry 23 6 3 16385 770951) 2433 2579 := by
  decide +kernel

theorem covered27 : Cover (Positive (entry 23 6 3 16385 770951)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass27, rfl⟩

private theorem pass28 : Positive (entry 23 6 3 32769 770951) 2433 2579 := by
  decide +kernel

theorem covered28 : Cover (Positive (entry 23 6 3 32769 770951)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass28, rfl⟩

private theorem pass29 : Positive (entry 25 5 4 1025 642459) 2433 2579 := by
  decide +kernel

theorem covered29 : Cover (Positive (entry 25 5 4 1025 642459)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass29, rfl⟩

private theorem pass30 : Positive (entry 25 5 4 2049 642459) 2433 2579 := by
  decide +kernel

theorem covered30 : Cover (Positive (entry 25 5 4 2049 642459)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass30, rfl⟩

private theorem pass31 : Positive (entry 50 3 7 48 385475) 2433 2579 := by
  decide +kernel

theorem covered31 : Cover (Positive (entry 50 3 7 48 385475)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass31, rfl⟩

private theorem pass32 : Positive (entry 64 1 11 169 128491) 2433 2579 := by
  decide +kernel

theorem covered32 : Cover (Positive (entry 64 1 11 169 128491)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass32, rfl⟩

private theorem pass33 : Positive (entry 64 2 10 173 256983) 2433 2579 := by
  decide +kernel

theorem covered33 : Cover (Positive (entry 64 2 10 173 256983)) 2579 2433 [2579] :=
  ⟨by decide, by decide, pass33, rfl⟩

end Receipt
#print axioms PowerSheets.prohibit_on
end Checkpoint.MidJoinStockPower

end Merged_CP_MidJoinStockPower

-- merge9 module CP_MidJoinStockCell
section Merged_CP_MidJoinStockCell

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Checkpoint.MidJoinStockCell

noncomputable section

open K1 (K I p)
open K1_14 (Jet Equation L Seeds atX atMark jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Parent SeedField Surface ProjectedProduct)
open K1_14_2_2_2_1 (seedDegree seedDegree_le)
open Research6969 Research6966
open Research6966.PadeNativeQuotient (Native)
open Checkpoint.MidJoinStockLedger
open Checkpoint.MidJoinStockWords
open Finset Polynomial
open scoped Classical Differential

abbrev target : ℕ := 274779277239088019
abbrev book : JointLedger.Book := ⟨231373953658241386,6105,131528572298280,1592972508796⟩
abbrev gradeCap : ℕ := 342
abbrev wordCap : ℕ := 133650

inductive Method where
  | excluded
  | marked
  | affine
  | surface
  | ambient
deriving DecidableEq

structure Row where
  lowerGrade : ℕ
  upperGrade : ℕ
  content : ℕ
  graph : ℕ
  lowerSeed : ℕ
  upperSeed : Option ℕ
  weight : ℕ
  sources : List (MidJoinStockBounds.Source 2433 2579)
  method : Method

def Row.off (b : Row) := b.content - b.graph
def Row.cap (b : Row) :=
  MidJoinStockBounds.run b.graph b.lowerSeed b.weight b.upperSeed b.sources ⟨b.upperGrade,book.seedMass⟩
def Row.width (b : Row) := b.upperSeed.getD 0
def Row.x (b : Row) := (2*262144*wordCap*b.width+179720-1)/179720+4
def Row.y (b : Row) :=
  let den := 179720*(179720-wordCap)
  (2*262144*wordCap*(b.graph-1)*(179720-wordCap)+(262144-wordCap)*179720+den-1)/den+4
def Row.bad (b : Row) := (2*b.graph-1)*((p+1)*b.width)
def affineFee (w : ℕ) :=
  p*w + (3*(wordCap*w)^2*(262144-wordCap)^3)/(179720-wordCap)^3

private theorem x_eq (b : Row) : Rates.seedWeight wordCap b.width = b.x := by
  unfold Rates.seedWeight MarkedAdaptive.price Row.x
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2^18)]
  have cast : (2 * ((262144 : ℕ) : ℚ) * wordCap / (179720 : ℕ) * b.width) =
      ((2 * 262144 * wordCap * b.width : ℕ) : ℚ) / ((179720 : ℕ) : ℚ) := by
    push_cast
    ring
  rw [cast, JointRouted.natCeil_div _ _ (by decide)]

private theorem y_eq (b : Row) : Rates.ordWeight wordCap (b.graph-1) = b.y := by
  unfold Rates.ordWeight MarkedAdaptive.price Row.y
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2^18)]
  have cast : (2 * ((262144 : ℕ) : ℚ) * wordCap / (179720 : ℕ) * ((b.graph-1:ℕ):ℚ) +
        ((262144-wordCap:ℕ):ℚ)/((179720-wordCap:ℕ):ℚ)) =
      ((2*262144*wordCap*(b.graph-1)*(179720-wordCap)+(262144-wordCap)*179720 : ℕ):ℚ) /
        ((179720*(179720-wordCap):ℕ):ℚ) := by
    norm_num [wordCap]
    ring
  rw [cast, JointRouted.natCeil_div _ _ (by decide)]

def Row.check (b : Row) : Prop :=
  let c := b.cap
  let pay := OrdinaryLedger.due book gradeCap b.off b.lowerGrade c.grade c.seed
  b.content<b.lowerGrade ∧ b.off<48 ∧
  match b.method with
  | .excluded => c.grade<b.lowerGrade-b.off
  | .marked => c.grade<48 ∧ pay true (c.grade^2:ℕ) 0 (JointLedger.coefficient c.grade)≤target
  | .affine => b.graph=1 ∧ b.upperSeed.isSome=true ∧ max 1 b.width<p ∧
      pay true (affineFee (max 1 b.width)) 0 0≤target
  | .surface => 2≤b.graph ∧ b.upperSeed.isSome=true ∧ (2*b.graph-1)*b.width<p ∧
      pay false b.bad (b.x^2:ℕ) (2*b.x*b.y:ℕ)≤target
  | .ambient => 2≤b.graph ∧ b.upperSeed.isSome=true ∧ (2*b.graph-1)*b.width<p ∧
      pay true (b.bad+3*b.y*b.x^2:ℕ) 0 0≤target

instance (b : Row) : Decidable b.check := by
  unfold Row.check
  cases b.method <;> infer_instance

private theorem coefficient_mono : Monotone JointLedger.coefficient := by
  intro i j h
  unfold JointLedger.coefficient
  apply Nat.mul_le_mul_right
  exact Nat.sub_le_sub_right (Nat.add_le_add (Near6969FactorPrice.rate_mono (max_le_max_left 3 h))
    (Nat.mul_le_mul_left 2 h)) _

theorem Row.proves (b : Row) (ok : b.check)
    {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K} (F : P1.FamilyAt 179720 M Γ)
    {D : PoleData M.overhead.toNat} (crt : CRTLift D) (P : Packet F crt book gradeCap)
    (lo : 2433≤M.overhead.toNat) (hi : M.overhead.toNat≤2579)
    (pr : ProjectedProduct P.parents P.projected)
    (lowerGrade : b.lowerGrade≤P.projected.natDegree) (upperGrade : P.projected.natDegree≤b.upperGrade)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (a : G.graphDegree=b.graph)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) b.content)
    (lower : b.lowerSeed≤seedDegree N.poly) (upper : ∀ v, b.upperSeed=some v→seedDegree N.poly≤v)
    (phys : HelperPhysicalModel.Model crt N.poly)
    (weight : b.weight≤RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) :
    Γ.card≤target := by
  classical
  obtain ⟨thresh,offSmall,pay⟩ := ok
  obtain ⟨H,J,seen,off,offBound,total⟩ := NearTerminal.partition P.geometry pr b.content (thresh.trans_le lowerGrade) N gp ctrl
  obtain ⟨S⟩ := OffFirst.parts F P.parents N.poly (Or.inl pr) (Or.inl seen.1) off (remaining_marks P)
  let c := b.cap
  have geo : ∀ q∈NearBook.owning N.poly P.parents, Parent q := fun q h=>P.geometry q (mem_filter.mp h).1
  have passes := fun q (h:q∈NearBook.owning N.poly P.parents)=>P.terminal q (mem_filter.mp h).1
  have ytop := NearTerminal.subset_degree (show NearBook.owning N.poly P.parents⊆P.parents from filter_subset ..) seen.1 pr
  have topDiv : H∣P.projected := NativeOrdinateMass.divides_of_member seen.1 (fun q h=>pr.vanishes q (mem_filter.mp h).1)
  have topSeed : K1_14_4.seedDegree H≤book.seedMass :=
    ((JointProjection.remainder (Or.inl pr) topDiv).2).trans P.seed_cap
  obtain ⟨gcap,vcap⟩ := MidJoinStockBounds.sound b.sources crt _ (by omega) (by omega) lo hi geo passes N gp a
    seen lower upper phys weight (⟨b.upperGrade,book.seedMass⟩:MidJoinStockBounds.Cap)
    (ytop.trans upperGrade) topSeed
  change H.natDegree≤c.grade at gcap
  change K1_14_4.seedDegree H≤c.seed at vcap
  have yg := (natDegree_le_of_dvd S.divides seen.1.primitive.ne_zero).trans gcap
  have vz := ((JointProjection.remainder (Or.inl seen.1) S.divides).2).trans vcap
  rw [a] at offBound
  have endD : 131071+M.overhead≤(wordCap:ℤ) := by change _ ≤ (133650:ℤ); omega
  have within : S.onLabels⊆Γ := S.onSub.trans sdiff_subset
  have owners : NativeAffineRows.Owned F S.onLabels (NearBook.owning N.poly P.parents) N := by
    intro z hz
    obtain ⟨q,hq,atQ⟩ := S.onSurface z hz
    exact ⟨q,hq,(mem_filter.mp hq).2,atQ⟩
  have laws : ∀ z∈S.onLabels,WordRates.law F N z :=
    fun z hz=>by obtain ⟨_,_,hit,atQ⟩:=owners z hz;exact NativeGraphMarks.mark_law N gp hit atQ
  have value (yes:b.upperSeed.isSome=true):seedDegree N.poly≤b.width :=
    upper _ (by cases hs:b.upperSeed <;>simp_all [Row.width])
  have root z (hz:z∈S.onLabels) : atMark S.onEq (M.label z) (F.scalar z)=0 := by
    simpa [atMark,Polynomial.eval_map] using S.onRoots z hz
  have spend (mode:Bool) (K₀ y z:ℤ)
      (on:(S.onLabels.card:ℤ)≤K₀+y*S.onEq.natDegree+z*K1_14_4.seedDegree S.onEq)
      (paid:OrdinaryLedger.due book gradeCap b.off b.lowerGrade c.grade c.seed mode K₀ y z ≤target) :
      Γ.card≤target := by
    have fee := invoice P N S hi (by decide) (by decide) off offBound offSmall lowerGrade yg vz mode K₀ y z (by
      have nn : (0:ℤ) ≤ (gradeCap:ℤ)^2 := sq_nonneg _
      linarith only [on,nn])
    exact_mod_cast fee.trans paid
  cases tag:b.method with
  | excluded =>
    rw [tag] at pay
    change c.grade<b.lowerGrade-(b.content-b.graph) at pay
    omega
  | marked =>
    rw [tag] at pay
    obtain ⟨legal,paid⟩ := pay
    have cap : K1_14_4.seedDegree S.onEq≤6434 := by
      have sub := (Nat.le_add_left _ _).trans_eq S.seed
      exact sub.trans (P.seed_cap.trans (by decide))
    have counted := MidJoinStockMarked.owned_count F within hi S.onEq S.primitive S.separable
      (yg.trans_lt legal) le_rfl cap root
    by_cases zero : S.onEq.natDegree=0
    · simp only [zero,ite_true] at counted
      exact spend true _ _ _ (by norm_cast; omega) paid
    · rw [ite_eq_right zero] at counted
      have move : MidJoinStockMarked.rate (max 3 S.onEq.natDegree)+(2*S.onEq.natDegree-1) =
          MidJoinStockMarked.rate (max 3 S.onEq.natDegree)+2*S.onEq.natDegree-1 := by omega
      rw [move] at counted
      have re : S.onLabels.card ≤ JointLedger.coefficient S.onEq.natDegree * K1_14_4.seedDegree S.onEq +
          (max 3 S.onEq.natDegree-1)*S.onEq.natDegree := by
        simpa [JointLedger.coefficient,Nat.mul_assoc] using counted
      have ec : S.onEq.natDegree≤gradeCap :=
        ((Nat.le_add_left ..).trans_eq S.degree).trans P.degree_cap
      have smallFactor : max 3 S.onEq.natDegree-1 ≤ gradeCap :=
        (Nat.sub_le _ _).trans (max_le (by decide : 3≤gradeCap) ec)
      have line := Nat.add_le_add
        (Nat.mul_le_mul_right (K1_14_4.seedDegree S.onEq) (coefficient_mono yg))
        (Nat.mul_le_mul smallFactor ec)
      have counted' := re.trans line
      have bill := invoice P N S hi (by decide) (by decide) off offBound offSmall lowerGrade yg vz
        true (c.grade^2:ℕ) 0 (JointLedger.coefficient c.grade) (by
          have h : (S.onLabels.card : ℤ) ≤
              JointLedger.coefficient c.grade*(K1_14_4.seedDegree S.onEq:ℤ)+gradeCap^2 := by
            rw [pow_two]
            exact_mod_cast counted'
          have nn : 0 ≤ (c.grade : ℤ)^2 := sq_nonneg _
          norm_num [gradeCap] at h ⊢
          linarith only [h,nn])
      exact_mod_cast bill.trans paid
  | affine =>
    rw [tag] at pay
    obtain ⟨lin,yes,char,paid⟩ := pay
    have cap := (seedDegree_le ..).mp ((value yes).trans (le_max_right 1 b.width))
    have bound : ∀j i,(N.poly.coeff j).coeff i∈MvPolynomial.restrictWeightAtMost (fun _=>1) (max 1 b.width) := by
      intro j i
      apply MvPolynomial.mem_restrictWeightAtMost.mpr
      intro v hv
      rw [←Finsupp.degree_eq_weight_one]
      exact (MvPolynomial.le_totalDegree hv).trans (cap j i)
    have all := NativeAffineTariff.price_floor F within N gp (a.trans lin) _ (by omega) bound char wordCap endD
      (by decide) (by decide) (by decide) (by decide) owners
    apply spend true _ _ _ _ paid
    simpa only [Int.zero_mul,Int.add_zero] using (show (S.onLabels.card:ℤ)≤(affineFee (max 1 b.width):ℤ) by exact_mod_cast all)
  | surface =>
    rw [tag] at pay
    obtain ⟨nl,yes,char,paid⟩ := pay
    have all := WordRates.on_surface F N gp (nl.trans_eq a.symm) ((seedDegree_le ..).mp (value yes))
      (a ▸ char) within endD (by decide) (by decide) (by decide) S.nz laws
      (fun z hz=>by simpa [WordRates.ev,Research6966.NonlinearMarkRows.evaluate,NativeSurfaceCount.label,atMark,K1_14.graphEval] using root z hz)
    rw [a,←x_eq b,←y_eq b] at *
    apply spend false _ _ _ _ paid
    exact_mod_cast all.trans_eq (by dsimp [Row.bad];ring)
  | ambient =>
    rw [tag] at pay
    obtain ⟨nl,yes,char,paid⟩ := pay
    have all := WordRates.ambient F N gp (nl.trans_eq a.symm) ((seedDegree_le ..).mp (value yes))
      (a ▸ char) within endD (by decide) (by decide) (by decide) laws
    rw [a,←x_eq b,←y_eq b] at *
    apply spend true _ _ _ _ paid
    simpa [Row.bad] using (show (S.onLabels.card:ℤ)≤
      ((b.bad+3*Rates.ordWeight wordCap (b.graph-1)*(Rates.seedWeight wordCap b.width)^2:ℕ):ℤ) by exact_mod_cast all)

#print axioms Row.proves

end
end Checkpoint.MidJoinStockCell

end Merged_CP_MidJoinStockCell

-- merge9 module CP_Batch_MidJoinStockBand0_9effb248bdfa8b62
section Merged_CP_Batch_MidJoinStockBand0_9effb248bdfa8b62

/- Transported from Checkpoint.MidJoinStockBand0. -/
section PackedOriginalSource









set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockBand0

open MidJoinStockCell MidJoinStockRows
open Research6966
open K1 (K I)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField ProjectedProduct)
open K1_14_2_2_2_1 (seedDegree)
open MidJoinStockLedger (Packet)
open Finset Polynomial


private def cell701 : Row :=
  ⟨22,22,9,1,0,(some 0),128491,[],.affine⟩
private theorem check701 : cell701.check := by decide +kernel

private def cell700 : Row :=
  ⟨22,22,9,1,1,(some 2),128491,[],.affine⟩
private theorem check700 : cell700.check := by decide +kernel

private def cell699 : Row :=
  ⟨22,22,9,1,3,(some 5),128491,[],.affine⟩
private theorem check699 : cell699.check := by decide +kernel

private def cell698 : Row :=
  ⟨22,22,9,1,6,(some 9),128491,[],.affine⟩
private theorem check698 : cell698.check := by decide +kernel

private def cell697 : Row :=
  ⟨22,22,9,1,10,(some 14),128491,[],.affine⟩
private theorem check697 : cell697.check := by decide +kernel

private def cell696 : Row :=
  ⟨22,22,9,1,15,(some 20),128491,[],.affine⟩
private theorem check696 : cell696.check := by decide +kernel

private def cell695 : Row :=
  ⟨22,22,9,1,21,(some 26),128491,[],.affine⟩
private theorem check695 : cell695.check := by decide +kernel

private def cell694 : Row :=
  ⟨22,22,9,1,27,(some 35),128491,[],.affine⟩
private theorem check694 : cell694.check := by decide +kernel

private def cell693 : Row :=
  ⟨22,22,9,1,36,(some 47),128491,[row136],.affine⟩
private theorem check693 : cell693.check := by decide +kernel

private def cell692 : Row :=
  ⟨22,22,9,1,48,(some 64),128491,[row138],.affine⟩
private theorem check692 : cell692.check := by decide +kernel

private def cell691 : Row :=
  ⟨22,22,9,1,65,(some 96),128491,[row139],.marked⟩
private theorem check691 : cell691.check := by decide +kernel

private def cell690 : Row :=
  ⟨22,22,9,1,97,(some 160),128491,[row140],.marked⟩
private theorem check690 : cell690.check := by decide +kernel

private def cell689 : Row :=
  ⟨22,22,9,1,161,(some 256),128491,[row141],.marked⟩
private theorem check689 : cell689.check := by decide +kernel

private def cell688 : Row :=
  ⟨22,22,9,1,257,(some 512),128491,[row142],.marked⟩
private theorem check688 : cell688.check := by decide +kernel

private def cell687 : Row :=
  ⟨22,22,9,1,513,(some 1024),128491,[row143,row144],.marked⟩
private theorem check687 : cell687.check := by decide +kernel

private def cell686 : Row :=
  ⟨22,22,9,1,1025,(some 2048),128491,[row145],.excluded⟩
private theorem check686 : cell686.check := by decide +kernel

private def cell685 : Row :=
  ⟨22,22,9,1,2049,(some 4096),128491,[row146],.excluded⟩
private theorem check685 : cell685.check := by decide +kernel

private def cell684 : Row :=
  ⟨22,22,9,1,4097,(some 8192),128491,[row147],.excluded⟩
private theorem check684 : cell684.check := by decide +kernel

private def cell683 : Row :=
  ⟨22,22,9,1,8193,(some 16384),128491,[row148],.excluded⟩
private theorem check683 : cell683.check := by decide +kernel

private def cell682 : Row :=
  ⟨22,22,9,1,16385,(some 32768),128491,[row149],.excluded⟩
private theorem check682 : cell682.check := by decide +kernel

private def cell681 : Row :=
  ⟨22,22,9,1,32769,none,128491,[row150],.excluded⟩
private theorem check681 : cell681.check := by decide +kernel

theorem graph1 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 22 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 22)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 1)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 1 (Nat.sub_le_sub_left last 131071)

  by_cases in701 : seedDegree N.poly ≤ 0
  · exact cell701.proves check701 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in701) phys
      (by change 128491 ≤ _; omega)

  by_cases in700 : seedDegree N.poly ≤ 2
  · exact cell700.proves check700 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in700) phys
      (by change 128491 ≤ _; omega)

  by_cases in699 : seedDegree N.poly ≤ 5
  · exact cell699.proves check699 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in699) phys
      (by change 128491 ≤ _; omega)

  by_cases in698 : seedDegree N.poly ≤ 9
  · exact cell698.proves check698 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in698) phys
      (by change 128491 ≤ _; omega)

  by_cases in697 : seedDegree N.poly ≤ 14
  · exact cell697.proves check697 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in697) phys
      (by change 128491 ≤ _; omega)

  by_cases in696 : seedDegree N.poly ≤ 20
  · exact cell696.proves check696 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in696) phys
      (by change 128491 ≤ _; omega)

  by_cases in695 : seedDegree N.poly ≤ 26
  · exact cell695.proves check695 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in695) phys
      (by change 128491 ≤ _; omega)

  by_cases in694 : seedDegree N.poly ≤ 35
  · exact cell694.proves check694 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in694) phys
      (by change 128491 ≤ _; omega)

  by_cases in693 : seedDegree N.poly ≤ 47
  · exact cell693.proves check693 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in693) phys
      (by change 128491 ≤ _; omega)

  by_cases in692 : seedDegree N.poly ≤ 64
  · exact cell692.proves check692 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in692) phys
      (by change 128491 ≤ _; omega)

  by_cases in691 : seedDegree N.poly ≤ 96
  · exact cell691.proves check691 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in691) phys
      (by change 128491 ≤ _; omega)

  by_cases in690 : seedDegree N.poly ≤ 160
  · exact cell690.proves check690 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in690) phys
      (by change 128491 ≤ _; omega)

  by_cases in689 : seedDegree N.poly ≤ 256
  · exact cell689.proves check689 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in689) phys
      (by change 128491 ≤ _; omega)

  by_cases in688 : seedDegree N.poly ≤ 512
  · exact cell688.proves check688 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in688) phys
      (by change 128491 ≤ _; omega)

  by_cases in687 : seedDegree N.poly ≤ 1024
  · exact cell687.proves check687 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in687) phys
      (by change 128491 ≤ _; omega)

  by_cases in686 : seedDegree N.poly ≤ 2048
  · exact cell686.proves check686 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in686) phys
      (by change 128491 ≤ _; omega)

  by_cases in685 : seedDegree N.poly ≤ 4096
  · exact cell685.proves check685 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in685) phys
      (by change 128491 ≤ _; omega)

  by_cases in684 : seedDegree N.poly ≤ 8192
  · exact cell684.proves check684 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in684) phys
      (by change 128491 ≤ _; omega)

  by_cases in683 : seedDegree N.poly ≤ 16384
  · exact cell683.proves check683 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in683) phys
      (by change 128491 ≤ _; omega)

  by_cases in682 : seedDegree N.poly ≤ 32768
  · exact cell682.proves check682 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in682) phys
      (by change 128491 ≤ _; omega)

  exact cell681.proves check681 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell681]) phys
    (by change 128491 ≤ _; omega)

private def cell722 : Row :=
  ⟨22,22,9,2,0,(some 0),256983,[],.ambient⟩
private theorem check722 : cell722.check := by decide +kernel

private def cell721 : Row :=
  ⟨22,22,9,2,1,(some 2),256983,[],.surface⟩
private theorem check721 : cell721.check := by decide +kernel

private def cell720 : Row :=
  ⟨22,22,9,2,3,(some 5),256983,[],.surface⟩
private theorem check720 : cell720.check := by decide +kernel

private def cell719 : Row :=
  ⟨22,22,9,2,6,(some 9),256983,[],.surface⟩
private theorem check719 : cell719.check := by decide +kernel

private def cell718 : Row :=
  ⟨22,22,9,2,10,(some 14),256983,[],.surface⟩
private theorem check718 : cell718.check := by decide +kernel

private def cell717 : Row :=
  ⟨22,22,9,2,15,(some 20),256983,[],.surface⟩
private theorem check717 : cell717.check := by decide +kernel

private def cell716 : Row :=
  ⟨22,22,9,2,21,(some 26),256983,[],.surface⟩
private theorem check716 : cell716.check := by decide +kernel

private def cell715 : Row :=
  ⟨22,22,9,2,27,(some 35),256983,[row153],.marked⟩
private theorem check715 : cell715.check := by decide +kernel

private def cell714 : Row :=
  ⟨22,22,9,2,36,(some 47),256983,[row158],.marked⟩
private theorem check714 : cell714.check := by decide +kernel

private def cell713 : Row :=
  ⟨22,22,9,2,48,(some 64),256983,[row162],.marked⟩
private theorem check713 : cell713.check := by decide +kernel

private def cell712 : Row :=
  ⟨22,22,9,2,65,(some 96),256983,[row169],.marked⟩
private theorem check712 : cell712.check := by decide +kernel

private def cell711 : Row :=
  ⟨22,22,9,2,97,(some 160),256983,[row172],.marked⟩
private theorem check711 : cell711.check := by decide +kernel

private def cell710 : Row :=
  ⟨22,22,9,2,161,(some 256),256983,[row175],.marked⟩
private theorem check710 : cell710.check := by decide +kernel

private def cell709 : Row :=
  ⟨22,22,9,2,257,(some 512),256983,[row176,row177],.marked⟩
private theorem check709 : cell709.check := by decide +kernel

private def cell708 : Row :=
  ⟨22,22,9,2,513,(some 1024),256983,[row178],.marked⟩
private theorem check708 : cell708.check := by decide +kernel

private def cell707 : Row :=
  ⟨22,22,9,2,1025,(some 2048),256983,[row179,row180],.marked⟩
private theorem check707 : cell707.check := by decide +kernel

private def cell706 : Row :=
  ⟨22,22,9,2,2049,(some 4096),256983,[row181],.excluded⟩
private theorem check706 : cell706.check := by decide +kernel

private def cell705 : Row :=
  ⟨22,22,9,2,4097,(some 8192),256983,[row182],.excluded⟩
private theorem check705 : cell705.check := by decide +kernel

private def cell704 : Row :=
  ⟨22,22,9,2,8193,(some 16384),256983,[row183],.excluded⟩
private theorem check704 : cell704.check := by decide +kernel

private def cell703 : Row :=
  ⟨22,22,9,2,16385,(some 32768),256983,[row184],.excluded⟩
private theorem check703 : cell703.check := by decide +kernel

private def cell702 : Row :=
  ⟨22,22,9,2,32769,none,256983,[row185],.excluded⟩
private theorem check702 : cell702.check := by decide +kernel

theorem graph2 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 22 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 22)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 2)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 2 (Nat.sub_le_sub_left last 131071)

  by_cases in722 : seedDegree N.poly ≤ 0
  · exact cell722.proves check722 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in722) phys
      (by change 256983 ≤ _; omega)

  by_cases in721 : seedDegree N.poly ≤ 2
  · exact cell721.proves check721 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in721) phys
      (by change 256983 ≤ _; omega)

  by_cases in720 : seedDegree N.poly ≤ 5
  · exact cell720.proves check720 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in720) phys
      (by change 256983 ≤ _; omega)

  by_cases in719 : seedDegree N.poly ≤ 9
  · exact cell719.proves check719 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in719) phys
      (by change 256983 ≤ _; omega)

  by_cases in718 : seedDegree N.poly ≤ 14
  · exact cell718.proves check718 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in718) phys
      (by change 256983 ≤ _; omega)

  by_cases in717 : seedDegree N.poly ≤ 20
  · exact cell717.proves check717 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in717) phys
      (by change 256983 ≤ _; omega)

  by_cases in716 : seedDegree N.poly ≤ 26
  · exact cell716.proves check716 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in716) phys
      (by change 256983 ≤ _; omega)

  by_cases in715 : seedDegree N.poly ≤ 35
  · exact cell715.proves check715 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in715) phys
      (by change 256983 ≤ _; omega)

  by_cases in714 : seedDegree N.poly ≤ 47
  · exact cell714.proves check714 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in714) phys
      (by change 256983 ≤ _; omega)

  by_cases in713 : seedDegree N.poly ≤ 64
  · exact cell713.proves check713 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in713) phys
      (by change 256983 ≤ _; omega)

  by_cases in712 : seedDegree N.poly ≤ 96
  · exact cell712.proves check712 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in712) phys
      (by change 256983 ≤ _; omega)

  by_cases in711 : seedDegree N.poly ≤ 160
  · exact cell711.proves check711 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in711) phys
      (by change 256983 ≤ _; omega)

  by_cases in710 : seedDegree N.poly ≤ 256
  · exact cell710.proves check710 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in710) phys
      (by change 256983 ≤ _; omega)

  by_cases in709 : seedDegree N.poly ≤ 512
  · exact cell709.proves check709 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in709) phys
      (by change 256983 ≤ _; omega)

  by_cases in708 : seedDegree N.poly ≤ 1024
  · exact cell708.proves check708 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in708) phys
      (by change 256983 ≤ _; omega)

  by_cases in707 : seedDegree N.poly ≤ 2048
  · exact cell707.proves check707 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in707) phys
      (by change 256983 ≤ _; omega)

  by_cases in706 : seedDegree N.poly ≤ 4096
  · exact cell706.proves check706 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in706) phys
      (by change 256983 ≤ _; omega)

  by_cases in705 : seedDegree N.poly ≤ 8192
  · exact cell705.proves check705 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in705) phys
      (by change 256983 ≤ _; omega)

  by_cases in704 : seedDegree N.poly ≤ 16384
  · exact cell704.proves check704 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in704) phys
      (by change 256983 ≤ _; omega)

  by_cases in703 : seedDegree N.poly ≤ 32768
  · exact cell703.proves check703 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in703) phys
      (by change 256983 ≤ _; omega)

  exact cell702.proves check702 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell702]) phys
    (by change 256983 ≤ _; omega)

private def cell744 : Row :=
  ⟨22,22,9,3,0,(some 0),385475,[],.ambient⟩
private theorem check744 : cell744.check := by decide +kernel

private def cell743 : Row :=
  ⟨22,22,9,3,1,(some 2),385475,[],.surface⟩
private theorem check743 : cell743.check := by decide +kernel

private def cell742 : Row :=
  ⟨22,22,9,3,3,(some 5),385475,[],.surface⟩
private theorem check742 : cell742.check := by decide +kernel

private def cell741 : Row :=
  ⟨22,22,9,3,6,(some 9),385475,[],.surface⟩
private theorem check741 : cell741.check := by decide +kernel

private def cell740 : Row :=
  ⟨22,22,9,3,10,(some 12),385475,[],.surface⟩
private theorem check740 : cell740.check := by decide +kernel

private def cell739 : Row :=
  ⟨22,22,9,3,13,(some 14),385475,[row186],.surface⟩
private theorem check739 : cell739.check := by decide +kernel

private def cell738 : Row :=
  ⟨22,22,9,3,15,(some 20),385475,[row187],.marked⟩
private theorem check738 : cell738.check := by decide +kernel

private def cell737 : Row :=
  ⟨22,22,9,3,21,(some 26),385475,[row190],.marked⟩
private theorem check737 : cell737.check := by decide +kernel

private def cell736 : Row :=
  ⟨22,22,9,3,27,(some 35),385475,[row192],.marked⟩
private theorem check736 : cell736.check := by decide +kernel

private def cell735 : Row :=
  ⟨22,22,9,3,36,(some 47),385475,[row194],.marked⟩
private theorem check735 : cell735.check := by decide +kernel

private def cell734 : Row :=
  ⟨22,22,9,3,48,(some 64),385475,[row196],.marked⟩
private theorem check734 : cell734.check := by decide +kernel

private def cell733 : Row :=
  ⟨22,22,9,3,65,(some 96),385475,[row198],.marked⟩
private theorem check733 : cell733.check := by decide +kernel

private def cell732 : Row :=
  ⟨22,22,9,3,97,(some 160),385475,[row200],.marked⟩
private theorem check732 : cell732.check := by decide +kernel

private def cell731 : Row :=
  ⟨22,22,9,3,161,(some 256),385475,[row201],.marked⟩
private theorem check731 : cell731.check := by decide +kernel

private def cell730 : Row :=
  ⟨22,22,9,3,257,(some 512),385475,[row203],.marked⟩
private theorem check730 : cell730.check := by decide +kernel

private def cell729 : Row :=
  ⟨22,22,9,3,513,(some 1024),385475,[row204],.marked⟩
private theorem check729 : cell729.check := by decide +kernel

private def cell728 : Row :=
  ⟨22,22,9,3,1025,(some 2048),385475,[row205,row206],.marked⟩
private theorem check728 : cell728.check := by decide +kernel

private def cell727 : Row :=
  ⟨22,22,9,3,2049,(some 4096),385475,[row207],.marked⟩
private theorem check727 : cell727.check := by decide +kernel

private def cell726 : Row :=
  ⟨22,22,9,3,4097,(some 8192),385475,[row208],.marked⟩
private theorem check726 : cell726.check := by decide +kernel

private def cell725 : Row :=
  ⟨22,22,9,3,8193,(some 16384),385475,[row209],.excluded⟩
private theorem check725 : cell725.check := by decide +kernel

private def cell724 : Row :=
  ⟨22,22,9,3,16385,(some 32768),385475,[row210],.excluded⟩
private theorem check724 : cell724.check := by decide +kernel

private def cell723 : Row :=
  ⟨22,22,9,3,32769,none,385475,[row211],.excluded⟩
private theorem check723 : cell723.check := by decide +kernel

theorem graph3 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 22 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 22)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 3)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 3 (Nat.sub_le_sub_left last 131071)

  by_cases in744 : seedDegree N.poly ≤ 0
  · exact cell744.proves check744 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in744) phys
      (by change 385475 ≤ _; omega)

  by_cases in743 : seedDegree N.poly ≤ 2
  · exact cell743.proves check743 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in743) phys
      (by change 385475 ≤ _; omega)

  by_cases in742 : seedDegree N.poly ≤ 5
  · exact cell742.proves check742 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in742) phys
      (by change 385475 ≤ _; omega)

  by_cases in741 : seedDegree N.poly ≤ 9
  · exact cell741.proves check741 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in741) phys
      (by change 385475 ≤ _; omega)

  by_cases in740 : seedDegree N.poly ≤ 12
  · exact cell740.proves check740 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 12 = some v at eq; exact (Option.some.inj eq) ▸ in740) phys
      (by change 385475 ≤ _; omega)

  by_cases in739 : seedDegree N.poly ≤ 14
  · exact cell739.proves check739 F crt P first last pr lower upper N gp degree ctrl
      (by change 13 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in739) phys
      (by change 385475 ≤ _; omega)

  by_cases in738 : seedDegree N.poly ≤ 20
  · exact cell738.proves check738 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in738) phys
      (by change 385475 ≤ _; omega)

  by_cases in737 : seedDegree N.poly ≤ 26
  · exact cell737.proves check737 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in737) phys
      (by change 385475 ≤ _; omega)

  by_cases in736 : seedDegree N.poly ≤ 35
  · exact cell736.proves check736 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in736) phys
      (by change 385475 ≤ _; omega)

  by_cases in735 : seedDegree N.poly ≤ 47
  · exact cell735.proves check735 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in735) phys
      (by change 385475 ≤ _; omega)

  by_cases in734 : seedDegree N.poly ≤ 64
  · exact cell734.proves check734 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in734) phys
      (by change 385475 ≤ _; omega)

  by_cases in733 : seedDegree N.poly ≤ 96
  · exact cell733.proves check733 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in733) phys
      (by change 385475 ≤ _; omega)

  by_cases in732 : seedDegree N.poly ≤ 160
  · exact cell732.proves check732 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in732) phys
      (by change 385475 ≤ _; omega)

  by_cases in731 : seedDegree N.poly ≤ 256
  · exact cell731.proves check731 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in731) phys
      (by change 385475 ≤ _; omega)

  by_cases in730 : seedDegree N.poly ≤ 512
  · exact cell730.proves check730 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in730) phys
      (by change 385475 ≤ _; omega)

  by_cases in729 : seedDegree N.poly ≤ 1024
  · exact cell729.proves check729 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in729) phys
      (by change 385475 ≤ _; omega)

  by_cases in728 : seedDegree N.poly ≤ 2048
  · exact cell728.proves check728 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in728) phys
      (by change 385475 ≤ _; omega)

  by_cases in727 : seedDegree N.poly ≤ 4096
  · exact cell727.proves check727 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in727) phys
      (by change 385475 ≤ _; omega)

  by_cases in726 : seedDegree N.poly ≤ 8192
  · exact cell726.proves check726 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in726) phys
      (by change 385475 ≤ _; omega)

  by_cases in725 : seedDegree N.poly ≤ 16384
  · exact cell725.proves check725 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in725) phys
      (by change 385475 ≤ _; omega)

  by_cases in724 : seedDegree N.poly ≤ 32768
  · exact cell724.proves check724 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in724) phys
      (by change 385475 ≤ _; omega)

  exact cell723.proves check723 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell723]) phys
    (by change 385475 ≤ _; omega)

private def cell765 : Row :=
  ⟨22,22,9,4,0,(some 0),513967,[],.ambient⟩
private theorem check765 : cell765.check := by decide +kernel

private def cell764 : Row :=
  ⟨22,22,9,4,1,(some 2),513967,[row212],.surface⟩
private theorem check764 : cell764.check := by decide +kernel

private def cell763 : Row :=
  ⟨22,22,9,4,3,(some 5),513967,[row213],.surface⟩
private theorem check763 : cell763.check := by decide +kernel

private def cell762 : Row :=
  ⟨22,22,9,4,6,(some 9),513967,[row214],.surface⟩
private theorem check762 : cell762.check := by decide +kernel

private def cell761 : Row :=
  ⟨22,22,9,4,10,(some 14),513967,[row215],.marked⟩
private theorem check761 : cell761.check := by decide +kernel

private def cell760 : Row :=
  ⟨22,22,9,4,15,(some 20),513967,[row216],.marked⟩
private theorem check760 : cell760.check := by decide +kernel

private def cell759 : Row :=
  ⟨22,22,9,4,21,(some 26),513967,[row217],.marked⟩
private theorem check759 : cell759.check := by decide +kernel

private def cell758 : Row :=
  ⟨22,22,9,4,27,(some 35),513967,[row218],.marked⟩
private theorem check758 : cell758.check := by decide +kernel

private def cell757 : Row :=
  ⟨22,22,9,4,36,(some 47),513967,[row219],.marked⟩
private theorem check757 : cell757.check := by decide +kernel

private def cell756 : Row :=
  ⟨22,22,9,4,48,(some 64),513967,[row220],.marked⟩
private theorem check756 : cell756.check := by decide +kernel

private def cell755 : Row :=
  ⟨22,22,9,4,65,(some 96),513967,[row221],.marked⟩
private theorem check755 : cell755.check := by decide +kernel

private def cell754 : Row :=
  ⟨22,22,9,4,97,(some 160),513967,[row223],.marked⟩
private theorem check754 : cell754.check := by decide +kernel

private def cell753 : Row :=
  ⟨22,22,9,4,161,(some 256),513967,[row225],.marked⟩
private theorem check753 : cell753.check := by decide +kernel

private def cell752 : Row :=
  ⟨22,22,9,4,257,(some 512),513967,[row227],.marked⟩
private theorem check752 : cell752.check := by decide +kernel

private def cell751 : Row :=
  ⟨22,22,9,4,513,(some 1024),513967,[row229],.marked⟩
private theorem check751 : cell751.check := by decide +kernel

private def cell750 : Row :=
  ⟨22,22,9,4,1025,(some 2048),513967,[row230,row231],.marked⟩
private theorem check750 : cell750.check := by decide +kernel

private def cell749 : Row :=
  ⟨22,22,9,4,2049,(some 4096),513967,[row232],.marked⟩
private theorem check749 : cell749.check := by decide +kernel

private def cell748 : Row :=
  ⟨22,22,9,4,4097,(some 8192),513967,[row233],.marked⟩
private theorem check748 : cell748.check := by decide +kernel

private def cell747 : Row :=
  ⟨22,22,9,4,8193,(some 16384),513967,[row234],.marked⟩
private theorem check747 : cell747.check := by decide +kernel

private def cell746 : Row :=
  ⟨22,22,9,4,16385,(some 32768),513967,[row235],.marked⟩
private theorem check746 : cell746.check := by decide +kernel

private def cell745 : Row :=
  ⟨22,22,9,4,32769,none,513967,[row236],.marked⟩
private theorem check745 : cell745.check := by decide +kernel

theorem graph4 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 22 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 22)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 4)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 4 (Nat.sub_le_sub_left last 131071)

  by_cases in765 : seedDegree N.poly ≤ 0
  · exact cell765.proves check765 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in765) phys
      (by change 513967 ≤ _; omega)

  by_cases in764 : seedDegree N.poly ≤ 2
  · exact cell764.proves check764 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in764) phys
      (by change 513967 ≤ _; omega)

  by_cases in763 : seedDegree N.poly ≤ 5
  · exact cell763.proves check763 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in763) phys
      (by change 513967 ≤ _; omega)

  by_cases in762 : seedDegree N.poly ≤ 9
  · exact cell762.proves check762 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in762) phys
      (by change 513967 ≤ _; omega)

  by_cases in761 : seedDegree N.poly ≤ 14
  · exact cell761.proves check761 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in761) phys
      (by change 513967 ≤ _; omega)

  by_cases in760 : seedDegree N.poly ≤ 20
  · exact cell760.proves check760 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in760) phys
      (by change 513967 ≤ _; omega)

  by_cases in759 : seedDegree N.poly ≤ 26
  · exact cell759.proves check759 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in759) phys
      (by change 513967 ≤ _; omega)

  by_cases in758 : seedDegree N.poly ≤ 35
  · exact cell758.proves check758 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in758) phys
      (by change 513967 ≤ _; omega)

  by_cases in757 : seedDegree N.poly ≤ 47
  · exact cell757.proves check757 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in757) phys
      (by change 513967 ≤ _; omega)

  by_cases in756 : seedDegree N.poly ≤ 64
  · exact cell756.proves check756 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in756) phys
      (by change 513967 ≤ _; omega)

  by_cases in755 : seedDegree N.poly ≤ 96
  · exact cell755.proves check755 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in755) phys
      (by change 513967 ≤ _; omega)

  by_cases in754 : seedDegree N.poly ≤ 160
  · exact cell754.proves check754 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in754) phys
      (by change 513967 ≤ _; omega)

  by_cases in753 : seedDegree N.poly ≤ 256
  · exact cell753.proves check753 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in753) phys
      (by change 513967 ≤ _; omega)

  by_cases in752 : seedDegree N.poly ≤ 512
  · exact cell752.proves check752 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in752) phys
      (by change 513967 ≤ _; omega)

  by_cases in751 : seedDegree N.poly ≤ 1024
  · exact cell751.proves check751 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in751) phys
      (by change 513967 ≤ _; omega)

  by_cases in750 : seedDegree N.poly ≤ 2048
  · exact cell750.proves check750 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in750) phys
      (by change 513967 ≤ _; omega)

  by_cases in749 : seedDegree N.poly ≤ 4096
  · exact cell749.proves check749 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in749) phys
      (by change 513967 ≤ _; omega)

  by_cases in748 : seedDegree N.poly ≤ 8192
  · exact cell748.proves check748 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in748) phys
      (by change 513967 ≤ _; omega)

  by_cases in747 : seedDegree N.poly ≤ 16384
  · exact cell747.proves check747 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in747) phys
      (by change 513967 ≤ _; omega)

  by_cases in746 : seedDegree N.poly ≤ 32768
  · exact cell746.proves check746 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in746) phys
      (by change 513967 ≤ _; omega)

  exact cell745.proves check745 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell745]) phys
    (by change 513967 ≤ _; omega)

private def cell787 : Row :=
  ⟨22,22,9,5,0,(some 0),642459,[],.ambient⟩
private theorem check787 : cell787.check := by decide +kernel

private def cell786 : Row :=
  ⟨22,22,9,5,1,(some 2),642459,[row237],.surface⟩
private theorem check786 : cell786.check := by decide +kernel

private def cell785 : Row :=
  ⟨22,22,9,5,3,(some 5),642459,[row238],.surface⟩
private theorem check785 : cell785.check := by decide +kernel

private def cell784 : Row :=
  ⟨22,22,9,5,6,(some 9),642459,[row239],.marked⟩
private theorem check784 : cell784.check := by decide +kernel

private def cell783 : Row :=
  ⟨22,22,9,5,10,(some 14),642459,[row240],.marked⟩
private theorem check783 : cell783.check := by decide +kernel

private def cell782 : Row :=
  ⟨22,22,9,5,15,(some 20),642459,[row241],.marked⟩
private theorem check782 : cell782.check := by decide +kernel

private def cell781 : Row :=
  ⟨22,22,9,5,21,(some 26),642459,[row242],.marked⟩
private theorem check781 : cell781.check := by decide +kernel

private def cell780 : Row :=
  ⟨22,22,9,5,27,(some 35),642459,[row243],.marked⟩
private theorem check780 : cell780.check := by decide +kernel

private def cell779 : Row :=
  ⟨22,22,9,5,36,(some 47),642459,[row244],.marked⟩
private theorem check779 : cell779.check := by decide +kernel

private def cell778 : Row :=
  ⟨22,22,9,5,48,(some 64),642459,[row245],.marked⟩
private theorem check778 : cell778.check := by decide +kernel

private def cell777 : Row :=
  ⟨22,22,9,5,65,(some 96),642459,[row246],.marked⟩
private theorem check777 : cell777.check := by decide +kernel

private def cell776 : Row :=
  ⟨22,22,9,5,97,(some 160),642459,[row247],.marked⟩
private theorem check776 : cell776.check := by decide +kernel

private def cell775 : Row :=
  ⟨22,22,9,5,161,(some 256),642459,[row248],.marked⟩
private theorem check775 : cell775.check := by decide +kernel

private def cell774 : Row :=
  ⟨22,22,9,5,257,(some 512),642459,[row249],.marked⟩
private theorem check774 : cell774.check := by decide +kernel

private def cell773 : Row :=
  ⟨22,22,9,5,513,(some 1024),642459,[row251],.marked⟩
private theorem check773 : cell773.check := by decide +kernel

private def cell772 : Row :=
  ⟨22,22,9,5,1025,(some 1536),642459,[row252],.marked⟩
private theorem check772 : cell772.check := by decide +kernel

private def cell771 : Row :=
  ⟨22,22,9,5,1537,(some 2048),642459,[],.marked⟩
private theorem check771 : cell771.check := by decide +kernel

private def cell770 : Row :=
  ⟨22,22,9,5,2049,(some 4096),642459,[],.marked⟩
private theorem check770 : cell770.check := by decide +kernel

private def cell769 : Row :=
  ⟨22,22,9,5,4097,(some 8192),642459,[row253],.marked⟩
private theorem check769 : cell769.check := by decide +kernel

private def cell768 : Row :=
  ⟨22,22,9,5,8193,(some 16384),642459,[row254],.marked⟩
private theorem check768 : cell768.check := by decide +kernel

private def cell767 : Row :=
  ⟨22,22,9,5,16385,(some 32768),642459,[row255],.marked⟩
private theorem check767 : cell767.check := by decide +kernel

private def cell766 : Row :=
  ⟨22,22,9,5,32769,none,642459,[row256],.marked⟩
private theorem check766 : cell766.check := by decide +kernel

theorem graph5 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 22 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 22)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 5)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 5 (Nat.sub_le_sub_left last 131071)

  by_cases in787 : seedDegree N.poly ≤ 0
  · exact cell787.proves check787 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in787) phys
      (by change 642459 ≤ _; omega)

  by_cases in786 : seedDegree N.poly ≤ 2
  · exact cell786.proves check786 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in786) phys
      (by change 642459 ≤ _; omega)

  by_cases in785 : seedDegree N.poly ≤ 5
  · exact cell785.proves check785 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in785) phys
      (by change 642459 ≤ _; omega)

  by_cases in784 : seedDegree N.poly ≤ 9
  · exact cell784.proves check784 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in784) phys
      (by change 642459 ≤ _; omega)

  by_cases in783 : seedDegree N.poly ≤ 14
  · exact cell783.proves check783 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in783) phys
      (by change 642459 ≤ _; omega)

  by_cases in782 : seedDegree N.poly ≤ 20
  · exact cell782.proves check782 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in782) phys
      (by change 642459 ≤ _; omega)

  by_cases in781 : seedDegree N.poly ≤ 26
  · exact cell781.proves check781 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in781) phys
      (by change 642459 ≤ _; omega)

  by_cases in780 : seedDegree N.poly ≤ 35
  · exact cell780.proves check780 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in780) phys
      (by change 642459 ≤ _; omega)

  by_cases in779 : seedDegree N.poly ≤ 47
  · exact cell779.proves check779 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in779) phys
      (by change 642459 ≤ _; omega)

  by_cases in778 : seedDegree N.poly ≤ 64
  · exact cell778.proves check778 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in778) phys
      (by change 642459 ≤ _; omega)

  by_cases in777 : seedDegree N.poly ≤ 96
  · exact cell777.proves check777 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in777) phys
      (by change 642459 ≤ _; omega)

  by_cases in776 : seedDegree N.poly ≤ 160
  · exact cell776.proves check776 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in776) phys
      (by change 642459 ≤ _; omega)

  by_cases in775 : seedDegree N.poly ≤ 256
  · exact cell775.proves check775 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in775) phys
      (by change 642459 ≤ _; omega)

  by_cases in774 : seedDegree N.poly ≤ 512
  · exact cell774.proves check774 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in774) phys
      (by change 642459 ≤ _; omega)

  by_cases in773 : seedDegree N.poly ≤ 1024
  · exact cell773.proves check773 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in773) phys
      (by change 642459 ≤ _; omega)

  by_cases in772 : seedDegree N.poly ≤ 1536
  · exact cell772.proves check772 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1536 = some v at eq; exact (Option.some.inj eq) ▸ in772) phys
      (by change 642459 ≤ _; omega)

  by_cases in771 : seedDegree N.poly ≤ 2048
  · exact cell771.proves check771 F crt P first last pr lower upper N gp degree ctrl
      (by change 1537 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in771) phys
      (by change 642459 ≤ _; omega)

  by_cases in770 : seedDegree N.poly ≤ 4096
  · exact cell770.proves check770 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in770) phys
      (by change 642459 ≤ _; omega)

  by_cases in769 : seedDegree N.poly ≤ 8192
  · exact cell769.proves check769 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in769) phys
      (by change 642459 ≤ _; omega)

  by_cases in768 : seedDegree N.poly ≤ 16384
  · exact cell768.proves check768 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in768) phys
      (by change 642459 ≤ _; omega)

  by_cases in767 : seedDegree N.poly ≤ 32768
  · exact cell767.proves check767 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in767) phys
      (by change 642459 ≤ _; omega)

  exact cell766.proves check766 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell766]) phys
    (by change 642459 ≤ _; omega)

private def cell809 : Row :=
  ⟨22,22,9,6,0,(some 0),770951,[],.ambient⟩
private theorem check809 : cell809.check := by decide +kernel

private def cell808 : Row :=
  ⟨22,22,9,6,1,(some 2),770951,[row257],.surface⟩
private theorem check808 : cell808.check := by decide +kernel

private def cell807 : Row :=
  ⟨22,22,9,6,3,(some 5),770951,[row258],.surface⟩
private theorem check807 : cell807.check := by decide +kernel

private def cell806 : Row :=
  ⟨22,22,9,6,6,(some 9),770951,[row259],.marked⟩
private theorem check806 : cell806.check := by decide +kernel

private def cell805 : Row :=
  ⟨22,22,9,6,10,(some 14),770951,[row260],.marked⟩
private theorem check805 : cell805.check := by decide +kernel

private def cell804 : Row :=
  ⟨22,22,9,6,15,(some 20),770951,[row261],.marked⟩
private theorem check804 : cell804.check := by decide +kernel

private def cell803 : Row :=
  ⟨22,22,9,6,21,(some 26),770951,[row262],.marked⟩
private theorem check803 : cell803.check := by decide +kernel

private def cell802 : Row :=
  ⟨22,22,9,6,27,(some 35),770951,[row263],.marked⟩
private theorem check802 : cell802.check := by decide +kernel

private def cell801 : Row :=
  ⟨22,22,9,6,36,(some 47),770951,[row264],.marked⟩
private theorem check801 : cell801.check := by decide +kernel

private def cell800 : Row :=
  ⟨22,22,9,6,48,(some 64),770951,[row265],.marked⟩
private theorem check800 : cell800.check := by decide +kernel

private def cell799 : Row :=
  ⟨22,22,9,6,65,(some 96),770951,[row266],.marked⟩
private theorem check799 : cell799.check := by decide +kernel

private def cell798 : Row :=
  ⟨22,22,9,6,97,(some 160),770951,[row267],.marked⟩
private theorem check798 : cell798.check := by decide +kernel

private def cell797 : Row :=
  ⟨22,22,9,6,161,(some 256),770951,[row268],.marked⟩
private theorem check797 : cell797.check := by decide +kernel

private def cell796 : Row :=
  ⟨22,22,9,6,257,(some 512),770951,[row269],.marked⟩
private theorem check796 : cell796.check := by decide +kernel

private def cell795 : Row :=
  ⟨22,22,9,6,513,(some 1024),770951,[row270],.marked⟩
private theorem check795 : cell795.check := by decide +kernel

private def cell794 : Row :=
  ⟨22,22,9,6,1025,(some 1536),770951,[row271],.marked⟩
private theorem check794 : cell794.check := by decide +kernel

private def cell793 : Row :=
  ⟨22,22,9,6,1537,(some 2048),770951,[],.marked⟩
private theorem check793 : cell793.check := by decide +kernel

private def cell792 : Row :=
  ⟨22,22,9,6,2049,(some 4096),770951,[],.marked⟩
private theorem check792 : cell792.check := by decide +kernel

private def cell791 : Row :=
  ⟨22,22,9,6,4097,(some 8192),770951,[],.marked⟩
private theorem check791 : cell791.check := by decide +kernel

private def cell790 : Row :=
  ⟨22,22,9,6,8193,(some 16384),770951,[],.marked⟩
private theorem check790 : cell790.check := by decide +kernel

private def cell789 : Row :=
  ⟨22,22,9,6,16385,(some 32768),770951,[],.marked⟩
private theorem check789 : cell789.check := by decide +kernel

private def cell788 : Row :=
  ⟨22,22,9,6,32769,none,770951,[],.marked⟩
private theorem check788 : cell788.check := by decide +kernel

theorem graph6 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 22 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 22)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 6)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 6 (Nat.sub_le_sub_left last 131071)

  by_cases in809 : seedDegree N.poly ≤ 0
  · exact cell809.proves check809 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in809) phys
      (by change 770951 ≤ _; omega)

  by_cases in808 : seedDegree N.poly ≤ 2
  · exact cell808.proves check808 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in808) phys
      (by change 770951 ≤ _; omega)

  by_cases in807 : seedDegree N.poly ≤ 5
  · exact cell807.proves check807 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in807) phys
      (by change 770951 ≤ _; omega)

  by_cases in806 : seedDegree N.poly ≤ 9
  · exact cell806.proves check806 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in806) phys
      (by change 770951 ≤ _; omega)

  by_cases in805 : seedDegree N.poly ≤ 14
  · exact cell805.proves check805 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in805) phys
      (by change 770951 ≤ _; omega)

  by_cases in804 : seedDegree N.poly ≤ 20
  · exact cell804.proves check804 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in804) phys
      (by change 770951 ≤ _; omega)

  by_cases in803 : seedDegree N.poly ≤ 26
  · exact cell803.proves check803 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in803) phys
      (by change 770951 ≤ _; omega)

  by_cases in802 : seedDegree N.poly ≤ 35
  · exact cell802.proves check802 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in802) phys
      (by change 770951 ≤ _; omega)

  by_cases in801 : seedDegree N.poly ≤ 47
  · exact cell801.proves check801 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in801) phys
      (by change 770951 ≤ _; omega)

  by_cases in800 : seedDegree N.poly ≤ 64
  · exact cell800.proves check800 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in800) phys
      (by change 770951 ≤ _; omega)

  by_cases in799 : seedDegree N.poly ≤ 96
  · exact cell799.proves check799 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in799) phys
      (by change 770951 ≤ _; omega)

  by_cases in798 : seedDegree N.poly ≤ 160
  · exact cell798.proves check798 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in798) phys
      (by change 770951 ≤ _; omega)

  by_cases in797 : seedDegree N.poly ≤ 256
  · exact cell797.proves check797 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in797) phys
      (by change 770951 ≤ _; omega)

  by_cases in796 : seedDegree N.poly ≤ 512
  · exact cell796.proves check796 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in796) phys
      (by change 770951 ≤ _; omega)

  by_cases in795 : seedDegree N.poly ≤ 1024
  · exact cell795.proves check795 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in795) phys
      (by change 770951 ≤ _; omega)

  by_cases in794 : seedDegree N.poly ≤ 1536
  · exact cell794.proves check794 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1536 = some v at eq; exact (Option.some.inj eq) ▸ in794) phys
      (by change 770951 ≤ _; omega)

  by_cases in793 : seedDegree N.poly ≤ 2048
  · exact cell793.proves check793 F crt P first last pr lower upper N gp degree ctrl
      (by change 1537 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in793) phys
      (by change 770951 ≤ _; omega)

  by_cases in792 : seedDegree N.poly ≤ 4096
  · exact cell792.proves check792 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in792) phys
      (by change 770951 ≤ _; omega)

  by_cases in791 : seedDegree N.poly ≤ 8192
  · exact cell791.proves check791 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in791) phys
      (by change 770951 ≤ _; omega)

  by_cases in790 : seedDegree N.poly ≤ 16384
  · exact cell790.proves check790 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in790) phys
      (by change 770951 ≤ _; omega)

  by_cases in789 : seedDegree N.poly ≤ 32768
  · exact cell789.proves check789 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in789) phys
      (by change 770951 ≤ _; omega)

  exact cell788.proves check788 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell788]) phys
    (by change 770951 ≤ _; omega)

end Checkpoint.MidJoinStockBand0

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockBand1. -/
section PackedOriginalSource









set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockBand1

open MidJoinStockCell MidJoinStockRows
open Research6966
open K1 (K I)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField ProjectedProduct)
open K1_14_2_2_2_1 (seedDegree)
open MidJoinStockLedger (Packet)
open Finset Polynomial


private def cell830 : Row :=
  ⟨23,24,9,1,0,(some 0),128491,[],.affine⟩
private theorem check830 : cell830.check := by decide +kernel

private def cell829 : Row :=
  ⟨23,24,9,1,1,(some 2),128491,[],.affine⟩
private theorem check829 : cell829.check := by decide +kernel

private def cell828 : Row :=
  ⟨23,24,9,1,3,(some 5),128491,[],.affine⟩
private theorem check828 : cell828.check := by decide +kernel

private def cell827 : Row :=
  ⟨23,24,9,1,6,(some 9),128491,[],.affine⟩
private theorem check827 : cell827.check := by decide +kernel

private def cell826 : Row :=
  ⟨23,24,9,1,10,(some 14),128491,[],.affine⟩
private theorem check826 : cell826.check := by decide +kernel

private def cell825 : Row :=
  ⟨23,24,9,1,15,(some 20),128491,[],.affine⟩
private theorem check825 : cell825.check := by decide +kernel

private def cell824 : Row :=
  ⟨23,24,9,1,21,(some 26),128491,[],.affine⟩
private theorem check824 : cell824.check := by decide +kernel

private def cell823 : Row :=
  ⟨23,24,9,1,27,(some 35),128491,[],.affine⟩
private theorem check823 : cell823.check := by decide +kernel

private def cell822 : Row :=
  ⟨23,24,9,1,36,(some 47),128491,[row136],.affine⟩
private theorem check822 : cell822.check := by decide +kernel

private def cell821 : Row :=
  ⟨23,24,9,1,48,(some 64),128491,[row138],.affine⟩
private theorem check821 : cell821.check := by decide +kernel

private def cell820 : Row :=
  ⟨23,24,9,1,65,(some 96),128491,[row139],.marked⟩
private theorem check820 : cell820.check := by decide +kernel

private def cell819 : Row :=
  ⟨23,24,9,1,97,(some 160),128491,[row140],.marked⟩
private theorem check819 : cell819.check := by decide +kernel

private def cell818 : Row :=
  ⟨23,24,9,1,161,(some 256),128491,[row141],.marked⟩
private theorem check818 : cell818.check := by decide +kernel

private def cell817 : Row :=
  ⟨23,24,9,1,257,(some 512),128491,[row142],.marked⟩
private theorem check817 : cell817.check := by decide +kernel

private def cell816 : Row :=
  ⟨23,24,9,1,513,(some 1024),128491,[row143,row144],.excluded⟩
private theorem check816 : cell816.check := by decide +kernel

private def cell815 : Row :=
  ⟨23,24,9,1,1025,(some 2048),128491,[row145],.excluded⟩
private theorem check815 : cell815.check := by decide +kernel

private def cell814 : Row :=
  ⟨23,24,9,1,2049,(some 4096),128491,[row146],.excluded⟩
private theorem check814 : cell814.check := by decide +kernel

private def cell813 : Row :=
  ⟨23,24,9,1,4097,(some 8192),128491,[row147],.excluded⟩
private theorem check813 : cell813.check := by decide +kernel

private def cell812 : Row :=
  ⟨23,24,9,1,8193,(some 16384),128491,[row148],.excluded⟩
private theorem check812 : cell812.check := by decide +kernel

private def cell811 : Row :=
  ⟨23,24,9,1,16385,(some 32768),128491,[row149],.excluded⟩
private theorem check811 : cell811.check := by decide +kernel

private def cell810 : Row :=
  ⟨23,24,9,1,32769,none,128491,[row150],.excluded⟩
private theorem check810 : cell810.check := by decide +kernel

theorem graph1 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 23 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 24)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 1)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 1 (Nat.sub_le_sub_left last 131071)

  by_cases in830 : seedDegree N.poly ≤ 0
  · exact cell830.proves check830 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in830) phys
      (by change 128491 ≤ _; omega)

  by_cases in829 : seedDegree N.poly ≤ 2
  · exact cell829.proves check829 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in829) phys
      (by change 128491 ≤ _; omega)

  by_cases in828 : seedDegree N.poly ≤ 5
  · exact cell828.proves check828 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in828) phys
      (by change 128491 ≤ _; omega)

  by_cases in827 : seedDegree N.poly ≤ 9
  · exact cell827.proves check827 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in827) phys
      (by change 128491 ≤ _; omega)

  by_cases in826 : seedDegree N.poly ≤ 14
  · exact cell826.proves check826 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in826) phys
      (by change 128491 ≤ _; omega)

  by_cases in825 : seedDegree N.poly ≤ 20
  · exact cell825.proves check825 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in825) phys
      (by change 128491 ≤ _; omega)

  by_cases in824 : seedDegree N.poly ≤ 26
  · exact cell824.proves check824 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in824) phys
      (by change 128491 ≤ _; omega)

  by_cases in823 : seedDegree N.poly ≤ 35
  · exact cell823.proves check823 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in823) phys
      (by change 128491 ≤ _; omega)

  by_cases in822 : seedDegree N.poly ≤ 47
  · exact cell822.proves check822 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in822) phys
      (by change 128491 ≤ _; omega)

  by_cases in821 : seedDegree N.poly ≤ 64
  · exact cell821.proves check821 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in821) phys
      (by change 128491 ≤ _; omega)

  by_cases in820 : seedDegree N.poly ≤ 96
  · exact cell820.proves check820 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in820) phys
      (by change 128491 ≤ _; omega)

  by_cases in819 : seedDegree N.poly ≤ 160
  · exact cell819.proves check819 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in819) phys
      (by change 128491 ≤ _; omega)

  by_cases in818 : seedDegree N.poly ≤ 256
  · exact cell818.proves check818 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in818) phys
      (by change 128491 ≤ _; omega)

  by_cases in817 : seedDegree N.poly ≤ 512
  · exact cell817.proves check817 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in817) phys
      (by change 128491 ≤ _; omega)

  by_cases in816 : seedDegree N.poly ≤ 1024
  · exact cell816.proves check816 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in816) phys
      (by change 128491 ≤ _; omega)

  by_cases in815 : seedDegree N.poly ≤ 2048
  · exact cell815.proves check815 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in815) phys
      (by change 128491 ≤ _; omega)

  by_cases in814 : seedDegree N.poly ≤ 4096
  · exact cell814.proves check814 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in814) phys
      (by change 128491 ≤ _; omega)

  by_cases in813 : seedDegree N.poly ≤ 8192
  · exact cell813.proves check813 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in813) phys
      (by change 128491 ≤ _; omega)

  by_cases in812 : seedDegree N.poly ≤ 16384
  · exact cell812.proves check812 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in812) phys
      (by change 128491 ≤ _; omega)

  by_cases in811 : seedDegree N.poly ≤ 32768
  · exact cell811.proves check811 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in811) phys
      (by change 128491 ≤ _; omega)

  exact cell810.proves check810 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell810]) phys
    (by change 128491 ≤ _; omega)

private def cell851 : Row :=
  ⟨23,24,9,2,0,(some 0),256983,[],.ambient⟩
private theorem check851 : cell851.check := by decide +kernel

private def cell850 : Row :=
  ⟨23,24,9,2,1,(some 2),256983,[],.surface⟩
private theorem check850 : cell850.check := by decide +kernel

private def cell849 : Row :=
  ⟨23,24,9,2,3,(some 5),256983,[],.surface⟩
private theorem check849 : cell849.check := by decide +kernel

private def cell848 : Row :=
  ⟨23,24,9,2,6,(some 9),256983,[],.surface⟩
private theorem check848 : cell848.check := by decide +kernel

private def cell847 : Row :=
  ⟨23,24,9,2,10,(some 14),256983,[],.surface⟩
private theorem check847 : cell847.check := by decide +kernel

private def cell846 : Row :=
  ⟨23,24,9,2,15,(some 20),256983,[],.surface⟩
private theorem check846 : cell846.check := by decide +kernel

private def cell845 : Row :=
  ⟨23,24,9,2,21,(some 26),256983,[],.surface⟩
private theorem check845 : cell845.check := by decide +kernel

private def cell844 : Row :=
  ⟨23,24,9,2,27,(some 35),256983,[row154],.marked⟩
private theorem check844 : cell844.check := by decide +kernel

private def cell843 : Row :=
  ⟨23,24,9,2,36,(some 47),256983,[row158],.marked⟩
private theorem check843 : cell843.check := by decide +kernel

private def cell842 : Row :=
  ⟨23,24,9,2,48,(some 64),256983,[row162],.marked⟩
private theorem check842 : cell842.check := by decide +kernel

private def cell841 : Row :=
  ⟨23,24,9,2,65,(some 96),256983,[row169],.marked⟩
private theorem check841 : cell841.check := by decide +kernel

private def cell840 : Row :=
  ⟨23,24,9,2,97,(some 160),256983,[row172],.marked⟩
private theorem check840 : cell840.check := by decide +kernel

private def cell839 : Row :=
  ⟨23,24,9,2,161,(some 256),256983,[row175],.marked⟩
private theorem check839 : cell839.check := by decide +kernel

private def cell838 : Row :=
  ⟨23,24,9,2,257,(some 512),256983,[row176,row177],.marked⟩
private theorem check838 : cell838.check := by decide +kernel

private def cell837 : Row :=
  ⟨23,24,9,2,513,(some 1024),256983,[row178],.marked⟩
private theorem check837 : cell837.check := by decide +kernel

private def cell836 : Row :=
  ⟨23,24,9,2,1025,(some 2048),256983,[row179,row180],.excluded⟩
private theorem check836 : cell836.check := by decide +kernel

private def cell835 : Row :=
  ⟨23,24,9,2,2049,(some 4096),256983,[row181],.excluded⟩
private theorem check835 : cell835.check := by decide +kernel

private def cell834 : Row :=
  ⟨23,24,9,2,4097,(some 8192),256983,[row182],.excluded⟩
private theorem check834 : cell834.check := by decide +kernel

private def cell833 : Row :=
  ⟨23,24,9,2,8193,(some 16384),256983,[row183],.excluded⟩
private theorem check833 : cell833.check := by decide +kernel

private def cell832 : Row :=
  ⟨23,24,9,2,16385,(some 32768),256983,[row184],.excluded⟩
private theorem check832 : cell832.check := by decide +kernel

private def cell831 : Row :=
  ⟨23,24,9,2,32769,none,256983,[row185],.excluded⟩
private theorem check831 : cell831.check := by decide +kernel

theorem graph2 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 23 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 24)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 2)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 2 (Nat.sub_le_sub_left last 131071)

  by_cases in851 : seedDegree N.poly ≤ 0
  · exact cell851.proves check851 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in851) phys
      (by change 256983 ≤ _; omega)

  by_cases in850 : seedDegree N.poly ≤ 2
  · exact cell850.proves check850 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in850) phys
      (by change 256983 ≤ _; omega)

  by_cases in849 : seedDegree N.poly ≤ 5
  · exact cell849.proves check849 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in849) phys
      (by change 256983 ≤ _; omega)

  by_cases in848 : seedDegree N.poly ≤ 9
  · exact cell848.proves check848 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in848) phys
      (by change 256983 ≤ _; omega)

  by_cases in847 : seedDegree N.poly ≤ 14
  · exact cell847.proves check847 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in847) phys
      (by change 256983 ≤ _; omega)

  by_cases in846 : seedDegree N.poly ≤ 20
  · exact cell846.proves check846 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in846) phys
      (by change 256983 ≤ _; omega)

  by_cases in845 : seedDegree N.poly ≤ 26
  · exact cell845.proves check845 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in845) phys
      (by change 256983 ≤ _; omega)

  by_cases in844 : seedDegree N.poly ≤ 35
  · exact cell844.proves check844 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in844) phys
      (by change 256983 ≤ _; omega)

  by_cases in843 : seedDegree N.poly ≤ 47
  · exact cell843.proves check843 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in843) phys
      (by change 256983 ≤ _; omega)

  by_cases in842 : seedDegree N.poly ≤ 64
  · exact cell842.proves check842 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in842) phys
      (by change 256983 ≤ _; omega)

  by_cases in841 : seedDegree N.poly ≤ 96
  · exact cell841.proves check841 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in841) phys
      (by change 256983 ≤ _; omega)

  by_cases in840 : seedDegree N.poly ≤ 160
  · exact cell840.proves check840 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in840) phys
      (by change 256983 ≤ _; omega)

  by_cases in839 : seedDegree N.poly ≤ 256
  · exact cell839.proves check839 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in839) phys
      (by change 256983 ≤ _; omega)

  by_cases in838 : seedDegree N.poly ≤ 512
  · exact cell838.proves check838 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in838) phys
      (by change 256983 ≤ _; omega)

  by_cases in837 : seedDegree N.poly ≤ 1024
  · exact cell837.proves check837 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in837) phys
      (by change 256983 ≤ _; omega)

  by_cases in836 : seedDegree N.poly ≤ 2048
  · exact cell836.proves check836 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in836) phys
      (by change 256983 ≤ _; omega)

  by_cases in835 : seedDegree N.poly ≤ 4096
  · exact cell835.proves check835 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in835) phys
      (by change 256983 ≤ _; omega)

  by_cases in834 : seedDegree N.poly ≤ 8192
  · exact cell834.proves check834 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in834) phys
      (by change 256983 ≤ _; omega)

  by_cases in833 : seedDegree N.poly ≤ 16384
  · exact cell833.proves check833 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in833) phys
      (by change 256983 ≤ _; omega)

  by_cases in832 : seedDegree N.poly ≤ 32768
  · exact cell832.proves check832 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in832) phys
      (by change 256983 ≤ _; omega)

  exact cell831.proves check831 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell831]) phys
    (by change 256983 ≤ _; omega)

private def cell875 : Row :=
  ⟨23,24,9,3,0,(some 0),385475,[],.ambient⟩
private theorem check875 : cell875.check := by decide +kernel

private def cell874 : Row :=
  ⟨23,24,9,3,1,(some 2),385475,[],.surface⟩
private theorem check874 : cell874.check := by decide +kernel

private def cell873 : Row :=
  ⟨23,24,9,3,3,(some 5),385475,[],.surface⟩
private theorem check873 : cell873.check := by decide +kernel

private def cell872 : Row :=
  ⟨23,24,9,3,6,(some 9),385475,[],.surface⟩
private theorem check872 : cell872.check := by decide +kernel

private def cell871 : Row :=
  ⟨23,24,9,3,10,(some 12),385475,[],.surface⟩
private theorem check871 : cell871.check := by decide +kernel

private def cell870 : Row :=
  ⟨23,24,9,3,13,(some 14),385475,[row186],.surface⟩
private theorem check870 : cell870.check := by decide +kernel

private def cell869 : Row :=
  ⟨23,24,9,3,15,(some 16),385475,[row187],.surface⟩
private theorem check869 : cell869.check := by decide +kernel

private def cell868 : Row :=
  ⟨23,24,9,3,17,(some 17),385475,[row188],.surface⟩
private theorem check868 : cell868.check := by decide +kernel

private def cell867 : Row :=
  ⟨23,24,9,3,18,(some 20),385475,[row189],.marked⟩
private theorem check867 : cell867.check := by decide +kernel

private def cell866 : Row :=
  ⟨23,24,9,3,21,(some 26),385475,[row190],.marked⟩
private theorem check866 : cell866.check := by decide +kernel

private def cell865 : Row :=
  ⟨23,24,9,3,27,(some 35),385475,[row192],.marked⟩
private theorem check865 : cell865.check := by decide +kernel

private def cell864 : Row :=
  ⟨23,24,9,3,36,(some 47),385475,[row194],.marked⟩
private theorem check864 : cell864.check := by decide +kernel

private def cell863 : Row :=
  ⟨23,24,9,3,48,(some 64),385475,[row196],.marked⟩
private theorem check863 : cell863.check := by decide +kernel

private def cell862 : Row :=
  ⟨23,24,9,3,65,(some 96),385475,[row198],.marked⟩
private theorem check862 : cell862.check := by decide +kernel

private def cell861 : Row :=
  ⟨23,24,9,3,97,(some 160),385475,[row200],.marked⟩
private theorem check861 : cell861.check := by decide +kernel

private def cell860 : Row :=
  ⟨23,24,9,3,161,(some 256),385475,[row201],.marked⟩
private theorem check860 : cell860.check := by decide +kernel

private def cell859 : Row :=
  ⟨23,24,9,3,257,(some 512),385475,[row202,row203],.marked⟩
private theorem check859 : cell859.check := by decide +kernel

private def cell858 : Row :=
  ⟨23,24,9,3,513,(some 1024),385475,[row204],.marked⟩
private theorem check858 : cell858.check := by decide +kernel

private def cell857 : Row :=
  ⟨23,24,9,3,1025,(some 2048),385475,[row205,row206],.marked⟩
private theorem check857 : cell857.check := by decide +kernel

private def cell856 : Row :=
  ⟨23,24,9,3,2049,(some 4096),385475,[row207],.marked⟩
private theorem check856 : cell856.check := by decide +kernel

private def cell855 : Row :=
  ⟨23,24,9,3,4097,(some 8192),385475,[row208],.excluded⟩
private theorem check855 : cell855.check := by decide +kernel

private def cell854 : Row :=
  ⟨23,24,9,3,8193,(some 16384),385475,[row209],.excluded⟩
private theorem check854 : cell854.check := by decide +kernel

private def cell853 : Row :=
  ⟨23,24,9,3,16385,(some 32768),385475,[row210],.excluded⟩
private theorem check853 : cell853.check := by decide +kernel

private def cell852 : Row :=
  ⟨23,24,9,3,32769,none,385475,[row211],.excluded⟩
private theorem check852 : cell852.check := by decide +kernel

theorem graph3 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 23 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 24)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 3)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 3 (Nat.sub_le_sub_left last 131071)

  by_cases in875 : seedDegree N.poly ≤ 0
  · exact cell875.proves check875 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in875) phys
      (by change 385475 ≤ _; omega)

  by_cases in874 : seedDegree N.poly ≤ 2
  · exact cell874.proves check874 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in874) phys
      (by change 385475 ≤ _; omega)

  by_cases in873 : seedDegree N.poly ≤ 5
  · exact cell873.proves check873 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in873) phys
      (by change 385475 ≤ _; omega)

  by_cases in872 : seedDegree N.poly ≤ 9
  · exact cell872.proves check872 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in872) phys
      (by change 385475 ≤ _; omega)

  by_cases in871 : seedDegree N.poly ≤ 12
  · exact cell871.proves check871 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 12 = some v at eq; exact (Option.some.inj eq) ▸ in871) phys
      (by change 385475 ≤ _; omega)

  by_cases in870 : seedDegree N.poly ≤ 14
  · exact cell870.proves check870 F crt P first last pr lower upper N gp degree ctrl
      (by change 13 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in870) phys
      (by change 385475 ≤ _; omega)

  by_cases in869 : seedDegree N.poly ≤ 16
  · exact cell869.proves check869 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16 = some v at eq; exact (Option.some.inj eq) ▸ in869) phys
      (by change 385475 ≤ _; omega)

  by_cases in868 : seedDegree N.poly ≤ 17
  · exact cell868.proves check868 F crt P first last pr lower upper N gp degree ctrl
      (by change 17 ≤ seedDegree N.poly; omega) (by intro v eq; change some 17 = some v at eq; exact (Option.some.inj eq) ▸ in868) phys
      (by change 385475 ≤ _; omega)

  by_cases in867 : seedDegree N.poly ≤ 20
  · exact cell867.proves check867 F crt P first last pr lower upper N gp degree ctrl
      (by change 18 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in867) phys
      (by change 385475 ≤ _; omega)

  by_cases in866 : seedDegree N.poly ≤ 26
  · exact cell866.proves check866 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in866) phys
      (by change 385475 ≤ _; omega)

  by_cases in865 : seedDegree N.poly ≤ 35
  · exact cell865.proves check865 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in865) phys
      (by change 385475 ≤ _; omega)

  by_cases in864 : seedDegree N.poly ≤ 47
  · exact cell864.proves check864 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in864) phys
      (by change 385475 ≤ _; omega)

  by_cases in863 : seedDegree N.poly ≤ 64
  · exact cell863.proves check863 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in863) phys
      (by change 385475 ≤ _; omega)

  by_cases in862 : seedDegree N.poly ≤ 96
  · exact cell862.proves check862 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in862) phys
      (by change 385475 ≤ _; omega)

  by_cases in861 : seedDegree N.poly ≤ 160
  · exact cell861.proves check861 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in861) phys
      (by change 385475 ≤ _; omega)

  by_cases in860 : seedDegree N.poly ≤ 256
  · exact cell860.proves check860 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in860) phys
      (by change 385475 ≤ _; omega)

  by_cases in859 : seedDegree N.poly ≤ 512
  · exact cell859.proves check859 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in859) phys
      (by change 385475 ≤ _; omega)

  by_cases in858 : seedDegree N.poly ≤ 1024
  · exact cell858.proves check858 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in858) phys
      (by change 385475 ≤ _; omega)

  by_cases in857 : seedDegree N.poly ≤ 2048
  · exact cell857.proves check857 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in857) phys
      (by change 385475 ≤ _; omega)

  by_cases in856 : seedDegree N.poly ≤ 4096
  · exact cell856.proves check856 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in856) phys
      (by change 385475 ≤ _; omega)

  by_cases in855 : seedDegree N.poly ≤ 8192
  · exact cell855.proves check855 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in855) phys
      (by change 385475 ≤ _; omega)

  by_cases in854 : seedDegree N.poly ≤ 16384
  · exact cell854.proves check854 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in854) phys
      (by change 385475 ≤ _; omega)

  by_cases in853 : seedDegree N.poly ≤ 32768
  · exact cell853.proves check853 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in853) phys
      (by change 385475 ≤ _; omega)

  exact cell852.proves check852 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell852]) phys
    (by change 385475 ≤ _; omega)

private def cell896 : Row :=
  ⟨23,24,9,4,0,(some 0),513967,[],.ambient⟩
private theorem check896 : cell896.check := by decide +kernel

private def cell895 : Row :=
  ⟨23,24,9,4,1,(some 2),513967,[row212],.surface⟩
private theorem check895 : cell895.check := by decide +kernel

private def cell894 : Row :=
  ⟨23,24,9,4,3,(some 5),513967,[row213],.surface⟩
private theorem check894 : cell894.check := by decide +kernel

private def cell893 : Row :=
  ⟨23,24,9,4,6,(some 9),513967,[row214],.surface⟩
private theorem check893 : cell893.check := by decide +kernel

private def cell892 : Row :=
  ⟨23,24,9,4,10,(some 14),513967,[row215],.marked⟩
private theorem check892 : cell892.check := by decide +kernel

private def cell891 : Row :=
  ⟨23,24,9,4,15,(some 20),513967,[row216],.marked⟩
private theorem check891 : cell891.check := by decide +kernel

private def cell890 : Row :=
  ⟨23,24,9,4,21,(some 26),513967,[row217],.marked⟩
private theorem check890 : cell890.check := by decide +kernel

private def cell889 : Row :=
  ⟨23,24,9,4,27,(some 35),513967,[row218],.marked⟩
private theorem check889 : cell889.check := by decide +kernel

private def cell888 : Row :=
  ⟨23,24,9,4,36,(some 47),513967,[row219],.marked⟩
private theorem check888 : cell888.check := by decide +kernel

private def cell887 : Row :=
  ⟨23,24,9,4,48,(some 64),513967,[row220],.marked⟩
private theorem check887 : cell887.check := by decide +kernel

private def cell886 : Row :=
  ⟨23,24,9,4,65,(some 96),513967,[row221],.marked⟩
private theorem check886 : cell886.check := by decide +kernel

private def cell885 : Row :=
  ⟨23,24,9,4,97,(some 160),513967,[row223],.marked⟩
private theorem check885 : cell885.check := by decide +kernel

private def cell884 : Row :=
  ⟨23,24,9,4,161,(some 256),513967,[row225],.marked⟩
private theorem check884 : cell884.check := by decide +kernel

private def cell883 : Row :=
  ⟨23,24,9,4,257,(some 512),513967,[row227],.marked⟩
private theorem check883 : cell883.check := by decide +kernel

private def cell882 : Row :=
  ⟨23,24,9,4,513,(some 1024),513967,[row228,row229],.marked⟩
private theorem check882 : cell882.check := by decide +kernel

private def cell881 : Row :=
  ⟨23,24,9,4,1025,(some 2048),513967,[row230,row231],.marked⟩
private theorem check881 : cell881.check := by decide +kernel

private def cell880 : Row :=
  ⟨23,24,9,4,2049,(some 4096),513967,[row232],.marked⟩
private theorem check880 : cell880.check := by decide +kernel

private def cell879 : Row :=
  ⟨23,24,9,4,4097,(some 8192),513967,[row233],.marked⟩
private theorem check879 : cell879.check := by decide +kernel

private def cell878 : Row :=
  ⟨23,24,9,4,8193,(some 16384),513967,[row234],.marked⟩
private theorem check878 : cell878.check := by decide +kernel

private def cell877 : Row :=
  ⟨23,24,9,4,16385,(some 32768),513967,[row235],.marked⟩
private theorem check877 : cell877.check := by decide +kernel

private def cell876 : Row :=
  ⟨23,24,9,4,32769,none,513967,[row236],.marked⟩
private theorem check876 : cell876.check := by decide +kernel

theorem graph4 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 23 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 24)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 4)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 4 (Nat.sub_le_sub_left last 131071)

  by_cases in896 : seedDegree N.poly ≤ 0
  · exact cell896.proves check896 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in896) phys
      (by change 513967 ≤ _; omega)

  by_cases in895 : seedDegree N.poly ≤ 2
  · exact cell895.proves check895 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in895) phys
      (by change 513967 ≤ _; omega)

  by_cases in894 : seedDegree N.poly ≤ 5
  · exact cell894.proves check894 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in894) phys
      (by change 513967 ≤ _; omega)

  by_cases in893 : seedDegree N.poly ≤ 9
  · exact cell893.proves check893 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in893) phys
      (by change 513967 ≤ _; omega)

  by_cases in892 : seedDegree N.poly ≤ 14
  · exact cell892.proves check892 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in892) phys
      (by change 513967 ≤ _; omega)

  by_cases in891 : seedDegree N.poly ≤ 20
  · exact cell891.proves check891 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in891) phys
      (by change 513967 ≤ _; omega)

  by_cases in890 : seedDegree N.poly ≤ 26
  · exact cell890.proves check890 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in890) phys
      (by change 513967 ≤ _; omega)

  by_cases in889 : seedDegree N.poly ≤ 35
  · exact cell889.proves check889 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in889) phys
      (by change 513967 ≤ _; omega)

  by_cases in888 : seedDegree N.poly ≤ 47
  · exact cell888.proves check888 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in888) phys
      (by change 513967 ≤ _; omega)

  by_cases in887 : seedDegree N.poly ≤ 64
  · exact cell887.proves check887 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in887) phys
      (by change 513967 ≤ _; omega)

  by_cases in886 : seedDegree N.poly ≤ 96
  · exact cell886.proves check886 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in886) phys
      (by change 513967 ≤ _; omega)

  by_cases in885 : seedDegree N.poly ≤ 160
  · exact cell885.proves check885 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in885) phys
      (by change 513967 ≤ _; omega)

  by_cases in884 : seedDegree N.poly ≤ 256
  · exact cell884.proves check884 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in884) phys
      (by change 513967 ≤ _; omega)

  by_cases in883 : seedDegree N.poly ≤ 512
  · exact cell883.proves check883 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in883) phys
      (by change 513967 ≤ _; omega)

  by_cases in882 : seedDegree N.poly ≤ 1024
  · exact cell882.proves check882 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in882) phys
      (by change 513967 ≤ _; omega)

  by_cases in881 : seedDegree N.poly ≤ 2048
  · exact cell881.proves check881 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in881) phys
      (by change 513967 ≤ _; omega)

  by_cases in880 : seedDegree N.poly ≤ 4096
  · exact cell880.proves check880 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in880) phys
      (by change 513967 ≤ _; omega)

  by_cases in879 : seedDegree N.poly ≤ 8192
  · exact cell879.proves check879 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in879) phys
      (by change 513967 ≤ _; omega)

  by_cases in878 : seedDegree N.poly ≤ 16384
  · exact cell878.proves check878 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in878) phys
      (by change 513967 ≤ _; omega)

  by_cases in877 : seedDegree N.poly ≤ 32768
  · exact cell877.proves check877 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in877) phys
      (by change 513967 ≤ _; omega)

  exact cell876.proves check876 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell876]) phys
    (by change 513967 ≤ _; omega)

private def cell915 : Row :=
  ⟨23,24,9,5,0,(some 0),642459,[],.ambient⟩
private theorem check915 : cell915.check := by decide +kernel

private def cell914 : Row :=
  ⟨23,24,9,5,1,(some 2),642459,[row237],.surface⟩
private theorem check914 : cell914.check := by decide +kernel

private def cell913 : Row :=
  ⟨23,24,9,5,3,(some 5),642459,[row238],.surface⟩
private theorem check913 : cell913.check := by decide +kernel

private def cell912 : Row :=
  ⟨23,24,9,5,6,(some 9),642459,[row239],.marked⟩
private theorem check912 : cell912.check := by decide +kernel

private def cell911 : Row :=
  ⟨23,24,9,5,10,(some 14),642459,[row240],.marked⟩
private theorem check911 : cell911.check := by decide +kernel

private def cell910 : Row :=
  ⟨23,24,9,5,15,(some 20),642459,[row241],.marked⟩
private theorem check910 : cell910.check := by decide +kernel

private def cell909 : Row :=
  ⟨23,24,9,5,21,(some 26),642459,[row242],.marked⟩
private theorem check909 : cell909.check := by decide +kernel

private def cell908 : Row :=
  ⟨23,24,9,5,27,(some 35),642459,[row243],.marked⟩
private theorem check908 : cell908.check := by decide +kernel

private def cell907 : Row :=
  ⟨23,24,9,5,36,(some 47),642459,[row244],.marked⟩
private theorem check907 : cell907.check := by decide +kernel

private def cell906 : Row :=
  ⟨23,24,9,5,48,(some 64),642459,[row245],.marked⟩
private theorem check906 : cell906.check := by decide +kernel

private def cell905 : Row :=
  ⟨23,24,9,5,65,(some 96),642459,[row246],.marked⟩
private theorem check905 : cell905.check := by decide +kernel

private def cell904 : Row :=
  ⟨23,24,9,5,97,(some 160),642459,[row247],.marked⟩
private theorem check904 : cell904.check := by decide +kernel

private def cell903 : Row :=
  ⟨23,24,9,5,161,(some 256),642459,[row248],.marked⟩
private theorem check903 : cell903.check := by decide +kernel

private def cell902 : Row :=
  ⟨23,24,9,5,257,(some 512),642459,[row249],.marked⟩
private theorem check902 : cell902.check := by decide +kernel

private def cell901 : Row :=
  ⟨23,24,9,5,513,(some 1024),642459,[row251],.marked⟩
private theorem check901 : cell901.check := by decide +kernel

private def cell900 : Row :=
  ⟨23,24,9,5,4097,(some 8192),642459,[row253],.marked⟩
private theorem check900 : cell900.check := by decide +kernel

private def cell899 : Row :=
  ⟨23,24,9,5,8193,(some 16384),642459,[row254],.marked⟩
private theorem check899 : cell899.check := by decide +kernel

private def cell898 : Row :=
  ⟨23,24,9,5,16385,(some 32768),642459,[row255],.marked⟩
private theorem check898 : cell898.check := by decide +kernel

private def cell897 : Row :=
  ⟨23,24,9,5,32769,none,642459,[row256],.marked⟩
private theorem check897 : cell897.check := by decide +kernel

theorem graph5 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 23 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 24)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 5)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 5 (Nat.sub_le_sub_left last 131071)

  by_cases in915 : seedDegree N.poly ≤ 0
  · exact cell915.proves check915 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in915) phys
      (by change 642459 ≤ _; omega)

  by_cases in914 : seedDegree N.poly ≤ 2
  · exact cell914.proves check914 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in914) phys
      (by change 642459 ≤ _; omega)

  by_cases in913 : seedDegree N.poly ≤ 5
  · exact cell913.proves check913 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in913) phys
      (by change 642459 ≤ _; omega)

  by_cases in912 : seedDegree N.poly ≤ 9
  · exact cell912.proves check912 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in912) phys
      (by change 642459 ≤ _; omega)

  by_cases in911 : seedDegree N.poly ≤ 14
  · exact cell911.proves check911 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in911) phys
      (by change 642459 ≤ _; omega)

  by_cases in910 : seedDegree N.poly ≤ 20
  · exact cell910.proves check910 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in910) phys
      (by change 642459 ≤ _; omega)

  by_cases in909 : seedDegree N.poly ≤ 26
  · exact cell909.proves check909 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in909) phys
      (by change 642459 ≤ _; omega)

  by_cases in908 : seedDegree N.poly ≤ 35
  · exact cell908.proves check908 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in908) phys
      (by change 642459 ≤ _; omega)

  by_cases in907 : seedDegree N.poly ≤ 47
  · exact cell907.proves check907 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in907) phys
      (by change 642459 ≤ _; omega)

  by_cases in906 : seedDegree N.poly ≤ 64
  · exact cell906.proves check906 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in906) phys
      (by change 642459 ≤ _; omega)

  by_cases in905 : seedDegree N.poly ≤ 96
  · exact cell905.proves check905 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in905) phys
      (by change 642459 ≤ _; omega)

  by_cases in904 : seedDegree N.poly ≤ 160
  · exact cell904.proves check904 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in904) phys
      (by change 642459 ≤ _; omega)

  by_cases in903 : seedDegree N.poly ≤ 256
  · exact cell903.proves check903 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in903) phys
      (by change 642459 ≤ _; omega)

  by_cases in902 : seedDegree N.poly ≤ 512
  · exact cell902.proves check902 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in902) phys
      (by change 642459 ≤ _; omega)

  by_cases in901 : seedDegree N.poly ≤ 1024
  · exact cell901.proves check901 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in901) phys
      (by change 642459 ≤ _; omega)

  by_cases in21 : seedDegree N.poly ≤ 2048
  · exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered21
      (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
      P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

  by_cases in22 : seedDegree N.poly ≤ 4096
  · exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered22
      (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
      P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

  by_cases in900 : seedDegree N.poly ≤ 8192
  · exact cell900.proves check900 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in900) phys
      (by change 642459 ≤ _; omega)

  by_cases in899 : seedDegree N.poly ≤ 16384
  · exact cell899.proves check899 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in899) phys
      (by change 642459 ≤ _; omega)

  by_cases in898 : seedDegree N.poly ≤ 32768
  · exact cell898.proves check898 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in898) phys
      (by change 642459 ≤ _; omega)

  exact cell897.proves check897 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell897]) phys
    (by change 642459 ≤ _; omega)

private def cell930 : Row :=
  ⟨23,24,9,6,0,(some 0),770951,[],.ambient⟩
private theorem check930 : cell930.check := by decide +kernel

private def cell929 : Row :=
  ⟨23,24,9,6,1,(some 2),770951,[row257],.surface⟩
private theorem check929 : cell929.check := by decide +kernel

private def cell928 : Row :=
  ⟨23,24,9,6,3,(some 5),770951,[row258],.surface⟩
private theorem check928 : cell928.check := by decide +kernel

private def cell927 : Row :=
  ⟨23,24,9,6,6,(some 9),770951,[row259],.marked⟩
private theorem check927 : cell927.check := by decide +kernel

private def cell926 : Row :=
  ⟨23,24,9,6,10,(some 14),770951,[row260],.marked⟩
private theorem check926 : cell926.check := by decide +kernel

private def cell925 : Row :=
  ⟨23,24,9,6,15,(some 20),770951,[row261],.marked⟩
private theorem check925 : cell925.check := by decide +kernel

private def cell924 : Row :=
  ⟨23,24,9,6,21,(some 26),770951,[row262],.marked⟩
private theorem check924 : cell924.check := by decide +kernel

private def cell923 : Row :=
  ⟨23,24,9,6,27,(some 35),770951,[row263],.marked⟩
private theorem check923 : cell923.check := by decide +kernel

private def cell922 : Row :=
  ⟨23,24,9,6,36,(some 47),770951,[row264],.marked⟩
private theorem check922 : cell922.check := by decide +kernel

private def cell921 : Row :=
  ⟨23,24,9,6,48,(some 64),770951,[row265],.marked⟩
private theorem check921 : cell921.check := by decide +kernel

private def cell920 : Row :=
  ⟨23,24,9,6,65,(some 96),770951,[row266],.marked⟩
private theorem check920 : cell920.check := by decide +kernel

private def cell919 : Row :=
  ⟨23,24,9,6,97,(some 160),770951,[row267],.marked⟩
private theorem check919 : cell919.check := by decide +kernel

private def cell918 : Row :=
  ⟨23,24,9,6,161,(some 256),770951,[row268],.marked⟩
private theorem check918 : cell918.check := by decide +kernel

private def cell917 : Row :=
  ⟨23,24,9,6,257,(some 512),770951,[row269],.marked⟩
private theorem check917 : cell917.check := by decide +kernel

private def cell916 : Row :=
  ⟨23,24,9,6,513,(some 1024),770951,[row270],.marked⟩
private theorem check916 : cell916.check := by decide +kernel

theorem graph6 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 23 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 24)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 6)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 6 (Nat.sub_le_sub_left last 131071)

  by_cases in930 : seedDegree N.poly ≤ 0
  · exact cell930.proves check930 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in930) phys
      (by change 770951 ≤ _; omega)

  by_cases in929 : seedDegree N.poly ≤ 2
  · exact cell929.proves check929 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in929) phys
      (by change 770951 ≤ _; omega)

  by_cases in928 : seedDegree N.poly ≤ 5
  · exact cell928.proves check928 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in928) phys
      (by change 770951 ≤ _; omega)

  by_cases in927 : seedDegree N.poly ≤ 9
  · exact cell927.proves check927 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in927) phys
      (by change 770951 ≤ _; omega)

  by_cases in926 : seedDegree N.poly ≤ 14
  · exact cell926.proves check926 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in926) phys
      (by change 770951 ≤ _; omega)

  by_cases in925 : seedDegree N.poly ≤ 20
  · exact cell925.proves check925 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in925) phys
      (by change 770951 ≤ _; omega)

  by_cases in924 : seedDegree N.poly ≤ 26
  · exact cell924.proves check924 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in924) phys
      (by change 770951 ≤ _; omega)

  by_cases in923 : seedDegree N.poly ≤ 35
  · exact cell923.proves check923 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in923) phys
      (by change 770951 ≤ _; omega)

  by_cases in922 : seedDegree N.poly ≤ 47
  · exact cell922.proves check922 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in922) phys
      (by change 770951 ≤ _; omega)

  by_cases in921 : seedDegree N.poly ≤ 64
  · exact cell921.proves check921 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in921) phys
      (by change 770951 ≤ _; omega)

  by_cases in920 : seedDegree N.poly ≤ 96
  · exact cell920.proves check920 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in920) phys
      (by change 770951 ≤ _; omega)

  by_cases in919 : seedDegree N.poly ≤ 160
  · exact cell919.proves check919 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in919) phys
      (by change 770951 ≤ _; omega)

  by_cases in918 : seedDegree N.poly ≤ 256
  · exact cell918.proves check918 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in918) phys
      (by change 770951 ≤ _; omega)

  by_cases in917 : seedDegree N.poly ≤ 512
  · exact cell917.proves check917 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in917) phys
      (by change 770951 ≤ _; omega)

  by_cases in916 : seedDegree N.poly ≤ 1024
  · exact cell916.proves check916 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in916) phys
      (by change 770951 ≤ _; omega)

  by_cases in23 : seedDegree N.poly ≤ 2048
  · exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered23
      (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
      P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

  by_cases in24 : seedDegree N.poly ≤ 4096
  · exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered24
      (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
      P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

  by_cases in25 : seedDegree N.poly ≤ 8192
  · exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered25
      (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
      P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

  by_cases in26 : seedDegree N.poly ≤ 16384
  · exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered26
      (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
      P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

  by_cases in27 : seedDegree N.poly ≤ 32768
  · exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered27
      (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
      P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

  exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered28
    (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
    P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

end Checkpoint.MidJoinStockBand1

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockBand2. -/
section PackedOriginalSource









set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockBand2

open MidJoinStockCell MidJoinStockRows
open Research6966
open K1 (K I)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField ProjectedProduct)
open K1_14_2_2_2_1 (seedDegree)
open MidJoinStockLedger (Packet)
open Finset Polynomial


private def cell951 : Row :=
  ⟨25,27,9,1,0,(some 0),128491,[],.affine⟩
private theorem check951 : cell951.check := by decide +kernel

private def cell950 : Row :=
  ⟨25,27,9,1,1,(some 2),128491,[],.affine⟩
private theorem check950 : cell950.check := by decide +kernel

private def cell949 : Row :=
  ⟨25,27,9,1,3,(some 5),128491,[],.affine⟩
private theorem check949 : cell949.check := by decide +kernel

private def cell948 : Row :=
  ⟨25,27,9,1,6,(some 9),128491,[],.affine⟩
private theorem check948 : cell948.check := by decide +kernel

private def cell947 : Row :=
  ⟨25,27,9,1,10,(some 14),128491,[],.affine⟩
private theorem check947 : cell947.check := by decide +kernel

private def cell946 : Row :=
  ⟨25,27,9,1,15,(some 20),128491,[],.affine⟩
private theorem check946 : cell946.check := by decide +kernel

private def cell945 : Row :=
  ⟨25,27,9,1,21,(some 26),128491,[],.affine⟩
private theorem check945 : cell945.check := by decide +kernel

private def cell944 : Row :=
  ⟨25,27,9,1,27,(some 35),128491,[],.affine⟩
private theorem check944 : cell944.check := by decide +kernel

private def cell943 : Row :=
  ⟨25,27,9,1,36,(some 47),128491,[row136],.affine⟩
private theorem check943 : cell943.check := by decide +kernel

private def cell942 : Row :=
  ⟨25,27,9,1,48,(some 64),128491,[row138],.affine⟩
private theorem check942 : cell942.check := by decide +kernel

private def cell941 : Row :=
  ⟨25,27,9,1,65,(some 96),128491,[row139],.affine⟩
private theorem check941 : cell941.check := by decide +kernel

private def cell940 : Row :=
  ⟨25,27,9,1,97,(some 160),128491,[row140],.marked⟩
private theorem check940 : cell940.check := by decide +kernel

private def cell939 : Row :=
  ⟨25,27,9,1,161,(some 256),128491,[row141],.marked⟩
private theorem check939 : cell939.check := by decide +kernel

private def cell938 : Row :=
  ⟨25,27,9,1,257,(some 512),128491,[row142],.excluded⟩
private theorem check938 : cell938.check := by decide +kernel

private def cell937 : Row :=
  ⟨25,27,9,1,513,(some 1024),128491,[row143,row144],.excluded⟩
private theorem check937 : cell937.check := by decide +kernel

private def cell936 : Row :=
  ⟨25,27,9,1,1025,(some 2048),128491,[row145],.excluded⟩
private theorem check936 : cell936.check := by decide +kernel

private def cell935 : Row :=
  ⟨25,27,9,1,2049,(some 4096),128491,[row146],.excluded⟩
private theorem check935 : cell935.check := by decide +kernel

private def cell934 : Row :=
  ⟨25,27,9,1,4097,(some 8192),128491,[row147],.excluded⟩
private theorem check934 : cell934.check := by decide +kernel

private def cell933 : Row :=
  ⟨25,27,9,1,8193,(some 16384),128491,[row148],.excluded⟩
private theorem check933 : cell933.check := by decide +kernel

private def cell932 : Row :=
  ⟨25,27,9,1,16385,(some 32768),128491,[row149],.excluded⟩
private theorem check932 : cell932.check := by decide +kernel

private def cell931 : Row :=
  ⟨25,27,9,1,32769,none,128491,[row150],.excluded⟩
private theorem check931 : cell931.check := by decide +kernel

theorem graph1 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 25 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 27)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 1)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 1 (Nat.sub_le_sub_left last 131071)

  by_cases in951 : seedDegree N.poly ≤ 0
  · exact cell951.proves check951 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in951) phys
      (by change 128491 ≤ _; omega)

  by_cases in950 : seedDegree N.poly ≤ 2
  · exact cell950.proves check950 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in950) phys
      (by change 128491 ≤ _; omega)

  by_cases in949 : seedDegree N.poly ≤ 5
  · exact cell949.proves check949 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in949) phys
      (by change 128491 ≤ _; omega)

  by_cases in948 : seedDegree N.poly ≤ 9
  · exact cell948.proves check948 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in948) phys
      (by change 128491 ≤ _; omega)

  by_cases in947 : seedDegree N.poly ≤ 14
  · exact cell947.proves check947 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in947) phys
      (by change 128491 ≤ _; omega)

  by_cases in946 : seedDegree N.poly ≤ 20
  · exact cell946.proves check946 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in946) phys
      (by change 128491 ≤ _; omega)

  by_cases in945 : seedDegree N.poly ≤ 26
  · exact cell945.proves check945 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in945) phys
      (by change 128491 ≤ _; omega)

  by_cases in944 : seedDegree N.poly ≤ 35
  · exact cell944.proves check944 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in944) phys
      (by change 128491 ≤ _; omega)

  by_cases in943 : seedDegree N.poly ≤ 47
  · exact cell943.proves check943 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in943) phys
      (by change 128491 ≤ _; omega)

  by_cases in942 : seedDegree N.poly ≤ 64
  · exact cell942.proves check942 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in942) phys
      (by change 128491 ≤ _; omega)

  by_cases in941 : seedDegree N.poly ≤ 96
  · exact cell941.proves check941 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in941) phys
      (by change 128491 ≤ _; omega)

  by_cases in940 : seedDegree N.poly ≤ 160
  · exact cell940.proves check940 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in940) phys
      (by change 128491 ≤ _; omega)

  by_cases in939 : seedDegree N.poly ≤ 256
  · exact cell939.proves check939 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in939) phys
      (by change 128491 ≤ _; omega)

  by_cases in938 : seedDegree N.poly ≤ 512
  · exact cell938.proves check938 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in938) phys
      (by change 128491 ≤ _; omega)

  by_cases in937 : seedDegree N.poly ≤ 1024
  · exact cell937.proves check937 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in937) phys
      (by change 128491 ≤ _; omega)

  by_cases in936 : seedDegree N.poly ≤ 2048
  · exact cell936.proves check936 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in936) phys
      (by change 128491 ≤ _; omega)

  by_cases in935 : seedDegree N.poly ≤ 4096
  · exact cell935.proves check935 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in935) phys
      (by change 128491 ≤ _; omega)

  by_cases in934 : seedDegree N.poly ≤ 8192
  · exact cell934.proves check934 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in934) phys
      (by change 128491 ≤ _; omega)

  by_cases in933 : seedDegree N.poly ≤ 16384
  · exact cell933.proves check933 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in933) phys
      (by change 128491 ≤ _; omega)

  by_cases in932 : seedDegree N.poly ≤ 32768
  · exact cell932.proves check932 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in932) phys
      (by change 128491 ≤ _; omega)

  exact cell931.proves check931 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell931]) phys
    (by change 128491 ≤ _; omega)

private def cell972 : Row :=
  ⟨25,27,9,2,0,(some 0),256983,[],.ambient⟩
private theorem check972 : cell972.check := by decide +kernel

private def cell971 : Row :=
  ⟨25,27,9,2,1,(some 2),256983,[],.surface⟩
private theorem check971 : cell971.check := by decide +kernel

private def cell970 : Row :=
  ⟨25,27,9,2,3,(some 5),256983,[],.surface⟩
private theorem check970 : cell970.check := by decide +kernel

private def cell969 : Row :=
  ⟨25,27,9,2,6,(some 9),256983,[],.surface⟩
private theorem check969 : cell969.check := by decide +kernel

private def cell968 : Row :=
  ⟨25,27,9,2,10,(some 14),256983,[],.surface⟩
private theorem check968 : cell968.check := by decide +kernel

private def cell967 : Row :=
  ⟨25,27,9,2,15,(some 20),256983,[],.surface⟩
private theorem check967 : cell967.check := by decide +kernel

private def cell966 : Row :=
  ⟨25,27,9,2,21,(some 26),256983,[],.surface⟩
private theorem check966 : cell966.check := by decide +kernel

private def cell965 : Row :=
  ⟨25,27,9,2,27,(some 35),256983,[row154],.surface⟩
private theorem check965 : cell965.check := by decide +kernel

private def cell964 : Row :=
  ⟨25,27,9,2,36,(some 47),256983,[row158],.marked⟩
private theorem check964 : cell964.check := by decide +kernel

private def cell963 : Row :=
  ⟨25,27,9,2,48,(some 64),256983,[row162],.marked⟩
private theorem check963 : cell963.check := by decide +kernel

private def cell962 : Row :=
  ⟨25,27,9,2,65,(some 96),256983,[row169],.marked⟩
private theorem check962 : cell962.check := by decide +kernel

private def cell961 : Row :=
  ⟨25,27,9,2,97,(some 160),256983,[row172],.marked⟩
private theorem check961 : cell961.check := by decide +kernel

private def cell960 : Row :=
  ⟨25,27,9,2,161,(some 256),256983,[row175],.marked⟩
private theorem check960 : cell960.check := by decide +kernel

private def cell959 : Row :=
  ⟨25,27,9,2,257,(some 512),256983,[row176,row177],.marked⟩
private theorem check959 : cell959.check := by decide +kernel

private def cell958 : Row :=
  ⟨25,27,9,2,513,(some 1024),256983,[row178],.excluded⟩
private theorem check958 : cell958.check := by decide +kernel

private def cell957 : Row :=
  ⟨25,27,9,2,1025,(some 2048),256983,[row179,row180],.excluded⟩
private theorem check957 : cell957.check := by decide +kernel

private def cell956 : Row :=
  ⟨25,27,9,2,2049,(some 4096),256983,[row181],.excluded⟩
private theorem check956 : cell956.check := by decide +kernel

private def cell955 : Row :=
  ⟨25,27,9,2,4097,(some 8192),256983,[row182],.excluded⟩
private theorem check955 : cell955.check := by decide +kernel

private def cell954 : Row :=
  ⟨25,27,9,2,8193,(some 16384),256983,[row183],.excluded⟩
private theorem check954 : cell954.check := by decide +kernel

private def cell953 : Row :=
  ⟨25,27,9,2,16385,(some 32768),256983,[row184],.excluded⟩
private theorem check953 : cell953.check := by decide +kernel

private def cell952 : Row :=
  ⟨25,27,9,2,32769,none,256983,[row185],.excluded⟩
private theorem check952 : cell952.check := by decide +kernel

theorem graph2 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 25 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 27)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 2)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 2 (Nat.sub_le_sub_left last 131071)

  by_cases in972 : seedDegree N.poly ≤ 0
  · exact cell972.proves check972 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in972) phys
      (by change 256983 ≤ _; omega)

  by_cases in971 : seedDegree N.poly ≤ 2
  · exact cell971.proves check971 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in971) phys
      (by change 256983 ≤ _; omega)

  by_cases in970 : seedDegree N.poly ≤ 5
  · exact cell970.proves check970 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in970) phys
      (by change 256983 ≤ _; omega)

  by_cases in969 : seedDegree N.poly ≤ 9
  · exact cell969.proves check969 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in969) phys
      (by change 256983 ≤ _; omega)

  by_cases in968 : seedDegree N.poly ≤ 14
  · exact cell968.proves check968 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in968) phys
      (by change 256983 ≤ _; omega)

  by_cases in967 : seedDegree N.poly ≤ 20
  · exact cell967.proves check967 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in967) phys
      (by change 256983 ≤ _; omega)

  by_cases in966 : seedDegree N.poly ≤ 26
  · exact cell966.proves check966 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in966) phys
      (by change 256983 ≤ _; omega)

  by_cases in965 : seedDegree N.poly ≤ 35
  · exact cell965.proves check965 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in965) phys
      (by change 256983 ≤ _; omega)

  by_cases in964 : seedDegree N.poly ≤ 47
  · exact cell964.proves check964 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in964) phys
      (by change 256983 ≤ _; omega)

  by_cases in963 : seedDegree N.poly ≤ 64
  · exact cell963.proves check963 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in963) phys
      (by change 256983 ≤ _; omega)

  by_cases in962 : seedDegree N.poly ≤ 96
  · exact cell962.proves check962 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in962) phys
      (by change 256983 ≤ _; omega)

  by_cases in961 : seedDegree N.poly ≤ 160
  · exact cell961.proves check961 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in961) phys
      (by change 256983 ≤ _; omega)

  by_cases in960 : seedDegree N.poly ≤ 256
  · exact cell960.proves check960 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in960) phys
      (by change 256983 ≤ _; omega)

  by_cases in959 : seedDegree N.poly ≤ 512
  · exact cell959.proves check959 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in959) phys
      (by change 256983 ≤ _; omega)

  by_cases in958 : seedDegree N.poly ≤ 1024
  · exact cell958.proves check958 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in958) phys
      (by change 256983 ≤ _; omega)

  by_cases in957 : seedDegree N.poly ≤ 2048
  · exact cell957.proves check957 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in957) phys
      (by change 256983 ≤ _; omega)

  by_cases in956 : seedDegree N.poly ≤ 4096
  · exact cell956.proves check956 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in956) phys
      (by change 256983 ≤ _; omega)

  by_cases in955 : seedDegree N.poly ≤ 8192
  · exact cell955.proves check955 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in955) phys
      (by change 256983 ≤ _; omega)

  by_cases in954 : seedDegree N.poly ≤ 16384
  · exact cell954.proves check954 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in954) phys
      (by change 256983 ≤ _; omega)

  by_cases in953 : seedDegree N.poly ≤ 32768
  · exact cell953.proves check953 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in953) phys
      (by change 256983 ≤ _; omega)

  exact cell952.proves check952 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell952]) phys
    (by change 256983 ≤ _; omega)

private def cell995 : Row :=
  ⟨25,27,9,3,0,(some 0),385475,[],.ambient⟩
private theorem check995 : cell995.check := by decide +kernel

private def cell994 : Row :=
  ⟨25,27,9,3,1,(some 2),385475,[],.surface⟩
private theorem check994 : cell994.check := by decide +kernel

private def cell993 : Row :=
  ⟨25,27,9,3,3,(some 5),385475,[],.surface⟩
private theorem check993 : cell993.check := by decide +kernel

private def cell992 : Row :=
  ⟨25,27,9,3,6,(some 9),385475,[],.surface⟩
private theorem check992 : cell992.check := by decide +kernel

private def cell991 : Row :=
  ⟨25,27,9,3,10,(some 14),385475,[],.surface⟩
private theorem check991 : cell991.check := by decide +kernel

private def cell990 : Row :=
  ⟨25,27,9,3,15,(some 16),385475,[row187],.surface⟩
private theorem check990 : cell990.check := by decide +kernel

private def cell989 : Row :=
  ⟨25,27,9,3,17,(some 17),385475,[row188],.surface⟩
private theorem check989 : cell989.check := by decide +kernel

private def cell988 : Row :=
  ⟨25,27,9,3,18,(some 20),385475,[row189],.surface⟩
private theorem check988 : cell988.check := by decide +kernel

private def cell987 : Row :=
  ⟨25,27,9,3,21,(some 26),385475,[row190],.marked⟩
private theorem check987 : cell987.check := by decide +kernel

private def cell986 : Row :=
  ⟨25,27,9,3,27,(some 35),385475,[row192],.marked⟩
private theorem check986 : cell986.check := by decide +kernel

private def cell985 : Row :=
  ⟨25,27,9,3,36,(some 47),385475,[row194],.marked⟩
private theorem check985 : cell985.check := by decide +kernel

private def cell984 : Row :=
  ⟨25,27,9,3,48,(some 64),385475,[row196],.marked⟩
private theorem check984 : cell984.check := by decide +kernel

private def cell983 : Row :=
  ⟨25,27,9,3,65,(some 96),385475,[row198],.marked⟩
private theorem check983 : cell983.check := by decide +kernel

private def cell982 : Row :=
  ⟨25,27,9,3,97,(some 160),385475,[row200],.marked⟩
private theorem check982 : cell982.check := by decide +kernel

private def cell981 : Row :=
  ⟨25,27,9,3,161,(some 256),385475,[row201],.marked⟩
private theorem check981 : cell981.check := by decide +kernel

private def cell980 : Row :=
  ⟨25,27,9,3,257,(some 512),385475,[row202,row203],.marked⟩
private theorem check980 : cell980.check := by decide +kernel

private def cell979 : Row :=
  ⟨25,27,9,3,513,(some 1024),385475,[row204],.marked⟩
private theorem check979 : cell979.check := by decide +kernel

private def cell978 : Row :=
  ⟨25,27,9,3,1025,(some 2048),385475,[row205,row206],.excluded⟩
private theorem check978 : cell978.check := by decide +kernel

private def cell977 : Row :=
  ⟨25,27,9,3,2049,(some 4096),385475,[row207],.excluded⟩
private theorem check977 : cell977.check := by decide +kernel

private def cell976 : Row :=
  ⟨25,27,9,3,4097,(some 8192),385475,[row208],.excluded⟩
private theorem check976 : cell976.check := by decide +kernel

private def cell975 : Row :=
  ⟨25,27,9,3,8193,(some 16384),385475,[row209],.excluded⟩
private theorem check975 : cell975.check := by decide +kernel

private def cell974 : Row :=
  ⟨25,27,9,3,16385,(some 32768),385475,[row210],.excluded⟩
private theorem check974 : cell974.check := by decide +kernel

private def cell973 : Row :=
  ⟨25,27,9,3,32769,none,385475,[row211],.excluded⟩
private theorem check973 : cell973.check := by decide +kernel

theorem graph3 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 25 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 27)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 3)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 3 (Nat.sub_le_sub_left last 131071)

  by_cases in995 : seedDegree N.poly ≤ 0
  · exact cell995.proves check995 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in995) phys
      (by change 385475 ≤ _; omega)

  by_cases in994 : seedDegree N.poly ≤ 2
  · exact cell994.proves check994 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in994) phys
      (by change 385475 ≤ _; omega)

  by_cases in993 : seedDegree N.poly ≤ 5
  · exact cell993.proves check993 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in993) phys
      (by change 385475 ≤ _; omega)

  by_cases in992 : seedDegree N.poly ≤ 9
  · exact cell992.proves check992 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in992) phys
      (by change 385475 ≤ _; omega)

  by_cases in991 : seedDegree N.poly ≤ 14
  · exact cell991.proves check991 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in991) phys
      (by change 385475 ≤ _; omega)

  by_cases in990 : seedDegree N.poly ≤ 16
  · exact cell990.proves check990 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16 = some v at eq; exact (Option.some.inj eq) ▸ in990) phys
      (by change 385475 ≤ _; omega)

  by_cases in989 : seedDegree N.poly ≤ 17
  · exact cell989.proves check989 F crt P first last pr lower upper N gp degree ctrl
      (by change 17 ≤ seedDegree N.poly; omega) (by intro v eq; change some 17 = some v at eq; exact (Option.some.inj eq) ▸ in989) phys
      (by change 385475 ≤ _; omega)

  by_cases in988 : seedDegree N.poly ≤ 20
  · exact cell988.proves check988 F crt P first last pr lower upper N gp degree ctrl
      (by change 18 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in988) phys
      (by change 385475 ≤ _; omega)

  by_cases in987 : seedDegree N.poly ≤ 26
  · exact cell987.proves check987 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in987) phys
      (by change 385475 ≤ _; omega)

  by_cases in986 : seedDegree N.poly ≤ 35
  · exact cell986.proves check986 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in986) phys
      (by change 385475 ≤ _; omega)

  by_cases in985 : seedDegree N.poly ≤ 47
  · exact cell985.proves check985 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in985) phys
      (by change 385475 ≤ _; omega)

  by_cases in984 : seedDegree N.poly ≤ 64
  · exact cell984.proves check984 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in984) phys
      (by change 385475 ≤ _; omega)

  by_cases in983 : seedDegree N.poly ≤ 96
  · exact cell983.proves check983 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in983) phys
      (by change 385475 ≤ _; omega)

  by_cases in982 : seedDegree N.poly ≤ 160
  · exact cell982.proves check982 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in982) phys
      (by change 385475 ≤ _; omega)

  by_cases in981 : seedDegree N.poly ≤ 256
  · exact cell981.proves check981 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in981) phys
      (by change 385475 ≤ _; omega)

  by_cases in980 : seedDegree N.poly ≤ 512
  · exact cell980.proves check980 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in980) phys
      (by change 385475 ≤ _; omega)

  by_cases in979 : seedDegree N.poly ≤ 1024
  · exact cell979.proves check979 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in979) phys
      (by change 385475 ≤ _; omega)

  by_cases in978 : seedDegree N.poly ≤ 2048
  · exact cell978.proves check978 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in978) phys
      (by change 385475 ≤ _; omega)

  by_cases in977 : seedDegree N.poly ≤ 4096
  · exact cell977.proves check977 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in977) phys
      (by change 385475 ≤ _; omega)

  by_cases in976 : seedDegree N.poly ≤ 8192
  · exact cell976.proves check976 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in976) phys
      (by change 385475 ≤ _; omega)

  by_cases in975 : seedDegree N.poly ≤ 16384
  · exact cell975.proves check975 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in975) phys
      (by change 385475 ≤ _; omega)

  by_cases in974 : seedDegree N.poly ≤ 32768
  · exact cell974.proves check974 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in974) phys
      (by change 385475 ≤ _; omega)

  exact cell973.proves check973 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell973]) phys
    (by change 385475 ≤ _; omega)

private def cell1016 : Row :=
  ⟨25,27,9,4,0,(some 0),513967,[],.ambient⟩
private theorem check1016 : cell1016.check := by decide +kernel

private def cell1015 : Row :=
  ⟨25,27,9,4,1,(some 2),513967,[row212],.surface⟩
private theorem check1015 : cell1015.check := by decide +kernel

private def cell1014 : Row :=
  ⟨25,27,9,4,3,(some 5),513967,[row213],.surface⟩
private theorem check1014 : cell1014.check := by decide +kernel

private def cell1013 : Row :=
  ⟨25,27,9,4,6,(some 9),513967,[row214],.surface⟩
private theorem check1013 : cell1013.check := by decide +kernel

private def cell1012 : Row :=
  ⟨25,27,9,4,10,(some 14),513967,[row215],.surface⟩
private theorem check1012 : cell1012.check := by decide +kernel

private def cell1011 : Row :=
  ⟨25,27,9,4,15,(some 20),513967,[row216],.marked⟩
private theorem check1011 : cell1011.check := by decide +kernel

private def cell1010 : Row :=
  ⟨25,27,9,4,21,(some 26),513967,[row217],.marked⟩
private theorem check1010 : cell1010.check := by decide +kernel

private def cell1009 : Row :=
  ⟨25,27,9,4,27,(some 35),513967,[row218],.marked⟩
private theorem check1009 : cell1009.check := by decide +kernel

private def cell1008 : Row :=
  ⟨25,27,9,4,36,(some 47),513967,[row219],.marked⟩
private theorem check1008 : cell1008.check := by decide +kernel

private def cell1007 : Row :=
  ⟨25,27,9,4,48,(some 64),513967,[row220],.marked⟩
private theorem check1007 : cell1007.check := by decide +kernel

private def cell1006 : Row :=
  ⟨25,27,9,4,65,(some 96),513967,[row221],.marked⟩
private theorem check1006 : cell1006.check := by decide +kernel

private def cell1005 : Row :=
  ⟨25,27,9,4,97,(some 160),513967,[row223],.marked⟩
private theorem check1005 : cell1005.check := by decide +kernel

private def cell1004 : Row :=
  ⟨25,27,9,4,161,(some 256),513967,[row225],.marked⟩
private theorem check1004 : cell1004.check := by decide +kernel

private def cell1003 : Row :=
  ⟨25,27,9,4,257,(some 512),513967,[row227],.marked⟩
private theorem check1003 : cell1003.check := by decide +kernel

private def cell1002 : Row :=
  ⟨25,27,9,4,513,(some 1024),513967,[row228,row229],.marked⟩
private theorem check1002 : cell1002.check := by decide +kernel

private def cell1001 : Row :=
  ⟨25,27,9,4,1025,(some 2048),513967,[row230,row231],.marked⟩
private theorem check1001 : cell1001.check := by decide +kernel

private def cell1000 : Row :=
  ⟨25,27,9,4,2049,(some 4096),513967,[row232],.excluded⟩
private theorem check1000 : cell1000.check := by decide +kernel

private def cell999 : Row :=
  ⟨25,27,9,4,4097,(some 8192),513967,[row233],.excluded⟩
private theorem check999 : cell999.check := by decide +kernel

private def cell998 : Row :=
  ⟨25,27,9,4,8193,(some 16384),513967,[row234],.excluded⟩
private theorem check998 : cell998.check := by decide +kernel

private def cell997 : Row :=
  ⟨25,27,9,4,16385,(some 32768),513967,[row235],.excluded⟩
private theorem check997 : cell997.check := by decide +kernel

private def cell996 : Row :=
  ⟨25,27,9,4,32769,none,513967,[row236],.excluded⟩
private theorem check996 : cell996.check := by decide +kernel

theorem graph4 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 25 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 27)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 4)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 4 (Nat.sub_le_sub_left last 131071)

  by_cases in1016 : seedDegree N.poly ≤ 0
  · exact cell1016.proves check1016 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1016) phys
      (by change 513967 ≤ _; omega)

  by_cases in1015 : seedDegree N.poly ≤ 2
  · exact cell1015.proves check1015 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1015) phys
      (by change 513967 ≤ _; omega)

  by_cases in1014 : seedDegree N.poly ≤ 5
  · exact cell1014.proves check1014 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1014) phys
      (by change 513967 ≤ _; omega)

  by_cases in1013 : seedDegree N.poly ≤ 9
  · exact cell1013.proves check1013 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1013) phys
      (by change 513967 ≤ _; omega)

  by_cases in1012 : seedDegree N.poly ≤ 14
  · exact cell1012.proves check1012 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1012) phys
      (by change 513967 ≤ _; omega)

  by_cases in1011 : seedDegree N.poly ≤ 20
  · exact cell1011.proves check1011 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1011) phys
      (by change 513967 ≤ _; omega)

  by_cases in1010 : seedDegree N.poly ≤ 26
  · exact cell1010.proves check1010 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1010) phys
      (by change 513967 ≤ _; omega)

  by_cases in1009 : seedDegree N.poly ≤ 35
  · exact cell1009.proves check1009 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1009) phys
      (by change 513967 ≤ _; omega)

  by_cases in1008 : seedDegree N.poly ≤ 47
  · exact cell1008.proves check1008 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1008) phys
      (by change 513967 ≤ _; omega)

  by_cases in1007 : seedDegree N.poly ≤ 64
  · exact cell1007.proves check1007 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1007) phys
      (by change 513967 ≤ _; omega)

  by_cases in1006 : seedDegree N.poly ≤ 96
  · exact cell1006.proves check1006 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1006) phys
      (by change 513967 ≤ _; omega)

  by_cases in1005 : seedDegree N.poly ≤ 160
  · exact cell1005.proves check1005 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1005) phys
      (by change 513967 ≤ _; omega)

  by_cases in1004 : seedDegree N.poly ≤ 256
  · exact cell1004.proves check1004 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1004) phys
      (by change 513967 ≤ _; omega)

  by_cases in1003 : seedDegree N.poly ≤ 512
  · exact cell1003.proves check1003 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1003) phys
      (by change 513967 ≤ _; omega)

  by_cases in1002 : seedDegree N.poly ≤ 1024
  · exact cell1002.proves check1002 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1002) phys
      (by change 513967 ≤ _; omega)

  by_cases in1001 : seedDegree N.poly ≤ 2048
  · exact cell1001.proves check1001 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1001) phys
      (by change 513967 ≤ _; omega)

  by_cases in1000 : seedDegree N.poly ≤ 4096
  · exact cell1000.proves check1000 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1000) phys
      (by change 513967 ≤ _; omega)

  by_cases in999 : seedDegree N.poly ≤ 8192
  · exact cell999.proves check999 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in999) phys
      (by change 513967 ≤ _; omega)

  by_cases in998 : seedDegree N.poly ≤ 16384
  · exact cell998.proves check998 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in998) phys
      (by change 513967 ≤ _; omega)

  by_cases in997 : seedDegree N.poly ≤ 32768
  · exact cell997.proves check997 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in997) phys
      (by change 513967 ≤ _; omega)

  exact cell996.proves check996 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell996]) phys
    (by change 513967 ≤ _; omega)

private def cell1035 : Row :=
  ⟨25,27,9,5,0,(some 0),642459,[],.ambient⟩
private theorem check1035 : cell1035.check := by decide +kernel

private def cell1034 : Row :=
  ⟨25,27,9,5,1,(some 2),642459,[row237],.surface⟩
private theorem check1034 : cell1034.check := by decide +kernel

private def cell1033 : Row :=
  ⟨25,27,9,5,3,(some 5),642459,[row238],.surface⟩
private theorem check1033 : cell1033.check := by decide +kernel

private def cell1032 : Row :=
  ⟨25,27,9,5,6,(some 9),642459,[row239],.surface⟩
private theorem check1032 : cell1032.check := by decide +kernel

private def cell1031 : Row :=
  ⟨25,27,9,5,10,(some 14),642459,[row240],.marked⟩
private theorem check1031 : cell1031.check := by decide +kernel

private def cell1030 : Row :=
  ⟨25,27,9,5,15,(some 20),642459,[row241],.marked⟩
private theorem check1030 : cell1030.check := by decide +kernel

private def cell1029 : Row :=
  ⟨25,27,9,5,21,(some 26),642459,[row242],.marked⟩
private theorem check1029 : cell1029.check := by decide +kernel

private def cell1028 : Row :=
  ⟨25,27,9,5,27,(some 35),642459,[row243],.marked⟩
private theorem check1028 : cell1028.check := by decide +kernel

private def cell1027 : Row :=
  ⟨25,27,9,5,36,(some 47),642459,[row244],.marked⟩
private theorem check1027 : cell1027.check := by decide +kernel

private def cell1026 : Row :=
  ⟨25,27,9,5,48,(some 64),642459,[row245],.marked⟩
private theorem check1026 : cell1026.check := by decide +kernel

private def cell1025 : Row :=
  ⟨25,27,9,5,65,(some 96),642459,[row246],.marked⟩
private theorem check1025 : cell1025.check := by decide +kernel

private def cell1024 : Row :=
  ⟨25,27,9,5,97,(some 160),642459,[row247],.marked⟩
private theorem check1024 : cell1024.check := by decide +kernel

private def cell1023 : Row :=
  ⟨25,27,9,5,161,(some 256),642459,[row248],.marked⟩
private theorem check1023 : cell1023.check := by decide +kernel

private def cell1022 : Row :=
  ⟨25,27,9,5,257,(some 512),642459,[row249],.marked⟩
private theorem check1022 : cell1022.check := by decide +kernel

private def cell1021 : Row :=
  ⟨25,27,9,5,513,(some 1024),642459,[row250,row251],.marked⟩
private theorem check1021 : cell1021.check := by decide +kernel

private def cell1020 : Row :=
  ⟨25,27,9,5,4097,(some 8192),642459,[row253],.marked⟩
private theorem check1020 : cell1020.check := by decide +kernel

private def cell1019 : Row :=
  ⟨25,27,9,5,8193,(some 16384),642459,[row254],.excluded⟩
private theorem check1019 : cell1019.check := by decide +kernel

private def cell1018 : Row :=
  ⟨25,27,9,5,16385,(some 32768),642459,[row255],.excluded⟩
private theorem check1018 : cell1018.check := by decide +kernel

private def cell1017 : Row :=
  ⟨25,27,9,5,32769,none,642459,[row256],.excluded⟩
private theorem check1017 : cell1017.check := by decide +kernel

theorem graph5 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 25 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 27)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 5)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 5 (Nat.sub_le_sub_left last 131071)

  by_cases in1035 : seedDegree N.poly ≤ 0
  · exact cell1035.proves check1035 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1035) phys
      (by change 642459 ≤ _; omega)

  by_cases in1034 : seedDegree N.poly ≤ 2
  · exact cell1034.proves check1034 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1034) phys
      (by change 642459 ≤ _; omega)

  by_cases in1033 : seedDegree N.poly ≤ 5
  · exact cell1033.proves check1033 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1033) phys
      (by change 642459 ≤ _; omega)

  by_cases in1032 : seedDegree N.poly ≤ 9
  · exact cell1032.proves check1032 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1032) phys
      (by change 642459 ≤ _; omega)

  by_cases in1031 : seedDegree N.poly ≤ 14
  · exact cell1031.proves check1031 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1031) phys
      (by change 642459 ≤ _; omega)

  by_cases in1030 : seedDegree N.poly ≤ 20
  · exact cell1030.proves check1030 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1030) phys
      (by change 642459 ≤ _; omega)

  by_cases in1029 : seedDegree N.poly ≤ 26
  · exact cell1029.proves check1029 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1029) phys
      (by change 642459 ≤ _; omega)

  by_cases in1028 : seedDegree N.poly ≤ 35
  · exact cell1028.proves check1028 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1028) phys
      (by change 642459 ≤ _; omega)

  by_cases in1027 : seedDegree N.poly ≤ 47
  · exact cell1027.proves check1027 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1027) phys
      (by change 642459 ≤ _; omega)

  by_cases in1026 : seedDegree N.poly ≤ 64
  · exact cell1026.proves check1026 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1026) phys
      (by change 642459 ≤ _; omega)

  by_cases in1025 : seedDegree N.poly ≤ 96
  · exact cell1025.proves check1025 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1025) phys
      (by change 642459 ≤ _; omega)

  by_cases in1024 : seedDegree N.poly ≤ 160
  · exact cell1024.proves check1024 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1024) phys
      (by change 642459 ≤ _; omega)

  by_cases in1023 : seedDegree N.poly ≤ 256
  · exact cell1023.proves check1023 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1023) phys
      (by change 642459 ≤ _; omega)

  by_cases in1022 : seedDegree N.poly ≤ 512
  · exact cell1022.proves check1022 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1022) phys
      (by change 642459 ≤ _; omega)

  by_cases in1021 : seedDegree N.poly ≤ 1024
  · exact cell1021.proves check1021 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1021) phys
      (by change 642459 ≤ _; omega)

  by_cases in29 : seedDegree N.poly ≤ 2048
  · exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered29
      (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
      P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

  by_cases in30 : seedDegree N.poly ≤ 4096
  · exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered30
      (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
      P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

  by_cases in1020 : seedDegree N.poly ≤ 8192
  · exact cell1020.proves check1020 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1020) phys
      (by change 642459 ≤ _; omega)

  by_cases in1019 : seedDegree N.poly ≤ 16384
  · exact cell1019.proves check1019 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1019) phys
      (by change 642459 ≤ _; omega)

  by_cases in1018 : seedDegree N.poly ≤ 32768
  · exact cell1018.proves check1018 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1018) phys
      (by change 642459 ≤ _; omega)

  exact cell1017.proves check1017 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1017]) phys
    (by change 642459 ≤ _; omega)

end Checkpoint.MidJoinStockBand2

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockBand3. -/
section PackedOriginalSource









set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockBand3

open MidJoinStockCell MidJoinStockRows
open Research6966
open K1 (K I)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField ProjectedProduct)
open K1_14_2_2_2_1 (seedDegree)
open MidJoinStockLedger (Packet)
open Finset Polynomial


private def cell1056 : Row :=
  ⟨28,32,9,1,0,(some 0),128491,[],.affine⟩
private theorem check1056 : cell1056.check := by decide +kernel

private def cell1055 : Row :=
  ⟨28,32,9,1,1,(some 2),128491,[],.affine⟩
private theorem check1055 : cell1055.check := by decide +kernel

private def cell1054 : Row :=
  ⟨28,32,9,1,3,(some 5),128491,[],.affine⟩
private theorem check1054 : cell1054.check := by decide +kernel

private def cell1053 : Row :=
  ⟨28,32,9,1,6,(some 9),128491,[],.affine⟩
private theorem check1053 : cell1053.check := by decide +kernel

private def cell1052 : Row :=
  ⟨28,32,9,1,10,(some 14),128491,[],.affine⟩
private theorem check1052 : cell1052.check := by decide +kernel

private def cell1051 : Row :=
  ⟨28,32,9,1,15,(some 20),128491,[],.affine⟩
private theorem check1051 : cell1051.check := by decide +kernel

private def cell1050 : Row :=
  ⟨28,32,9,1,21,(some 26),128491,[],.affine⟩
private theorem check1050 : cell1050.check := by decide +kernel

private def cell1049 : Row :=
  ⟨28,32,9,1,27,(some 35),128491,[],.affine⟩
private theorem check1049 : cell1049.check := by decide +kernel

private def cell1048 : Row :=
  ⟨28,32,9,1,36,(some 47),128491,[row136],.affine⟩
private theorem check1048 : cell1048.check := by decide +kernel

private def cell1047 : Row :=
  ⟨28,32,9,1,48,(some 64),128491,[row138],.affine⟩
private theorem check1047 : cell1047.check := by decide +kernel

private def cell1046 : Row :=
  ⟨28,32,9,1,65,(some 96),128491,[row139],.affine⟩
private theorem check1046 : cell1046.check := by decide +kernel

private def cell1045 : Row :=
  ⟨28,32,9,1,97,(some 160),128491,[row140],.marked⟩
private theorem check1045 : cell1045.check := by decide +kernel

private def cell1044 : Row :=
  ⟨28,32,9,1,161,(some 256),128491,[row141],.excluded⟩
private theorem check1044 : cell1044.check := by decide +kernel

private def cell1043 : Row :=
  ⟨28,32,9,1,257,(some 512),128491,[row142],.excluded⟩
private theorem check1043 : cell1043.check := by decide +kernel

private def cell1042 : Row :=
  ⟨28,32,9,1,513,(some 1024),128491,[row143,row144],.excluded⟩
private theorem check1042 : cell1042.check := by decide +kernel

private def cell1041 : Row :=
  ⟨28,32,9,1,1025,(some 2048),128491,[row145],.excluded⟩
private theorem check1041 : cell1041.check := by decide +kernel

private def cell1040 : Row :=
  ⟨28,32,9,1,2049,(some 4096),128491,[row146],.excluded⟩
private theorem check1040 : cell1040.check := by decide +kernel

private def cell1039 : Row :=
  ⟨28,32,9,1,4097,(some 8192),128491,[row147],.excluded⟩
private theorem check1039 : cell1039.check := by decide +kernel

private def cell1038 : Row :=
  ⟨28,32,9,1,8193,(some 16384),128491,[row148],.excluded⟩
private theorem check1038 : cell1038.check := by decide +kernel

private def cell1037 : Row :=
  ⟨28,32,9,1,16385,(some 32768),128491,[row149],.excluded⟩
private theorem check1037 : cell1037.check := by decide +kernel

private def cell1036 : Row :=
  ⟨28,32,9,1,32769,none,128491,[row150],.excluded⟩
private theorem check1036 : cell1036.check := by decide +kernel

theorem graph1 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 28 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 32)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 1)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 1 (Nat.sub_le_sub_left last 131071)

  by_cases in1056 : seedDegree N.poly ≤ 0
  · exact cell1056.proves check1056 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1056) phys
      (by change 128491 ≤ _; omega)

  by_cases in1055 : seedDegree N.poly ≤ 2
  · exact cell1055.proves check1055 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1055) phys
      (by change 128491 ≤ _; omega)

  by_cases in1054 : seedDegree N.poly ≤ 5
  · exact cell1054.proves check1054 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1054) phys
      (by change 128491 ≤ _; omega)

  by_cases in1053 : seedDegree N.poly ≤ 9
  · exact cell1053.proves check1053 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1053) phys
      (by change 128491 ≤ _; omega)

  by_cases in1052 : seedDegree N.poly ≤ 14
  · exact cell1052.proves check1052 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1052) phys
      (by change 128491 ≤ _; omega)

  by_cases in1051 : seedDegree N.poly ≤ 20
  · exact cell1051.proves check1051 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1051) phys
      (by change 128491 ≤ _; omega)

  by_cases in1050 : seedDegree N.poly ≤ 26
  · exact cell1050.proves check1050 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1050) phys
      (by change 128491 ≤ _; omega)

  by_cases in1049 : seedDegree N.poly ≤ 35
  · exact cell1049.proves check1049 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1049) phys
      (by change 128491 ≤ _; omega)

  by_cases in1048 : seedDegree N.poly ≤ 47
  · exact cell1048.proves check1048 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1048) phys
      (by change 128491 ≤ _; omega)

  by_cases in1047 : seedDegree N.poly ≤ 64
  · exact cell1047.proves check1047 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1047) phys
      (by change 128491 ≤ _; omega)

  by_cases in1046 : seedDegree N.poly ≤ 96
  · exact cell1046.proves check1046 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1046) phys
      (by change 128491 ≤ _; omega)

  by_cases in1045 : seedDegree N.poly ≤ 160
  · exact cell1045.proves check1045 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1045) phys
      (by change 128491 ≤ _; omega)

  by_cases in1044 : seedDegree N.poly ≤ 256
  · exact cell1044.proves check1044 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1044) phys
      (by change 128491 ≤ _; omega)

  by_cases in1043 : seedDegree N.poly ≤ 512
  · exact cell1043.proves check1043 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1043) phys
      (by change 128491 ≤ _; omega)

  by_cases in1042 : seedDegree N.poly ≤ 1024
  · exact cell1042.proves check1042 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1042) phys
      (by change 128491 ≤ _; omega)

  by_cases in1041 : seedDegree N.poly ≤ 2048
  · exact cell1041.proves check1041 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1041) phys
      (by change 128491 ≤ _; omega)

  by_cases in1040 : seedDegree N.poly ≤ 4096
  · exact cell1040.proves check1040 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1040) phys
      (by change 128491 ≤ _; omega)

  by_cases in1039 : seedDegree N.poly ≤ 8192
  · exact cell1039.proves check1039 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1039) phys
      (by change 128491 ≤ _; omega)

  by_cases in1038 : seedDegree N.poly ≤ 16384
  · exact cell1038.proves check1038 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1038) phys
      (by change 128491 ≤ _; omega)

  by_cases in1037 : seedDegree N.poly ≤ 32768
  · exact cell1037.proves check1037 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1037) phys
      (by change 128491 ≤ _; omega)

  exact cell1036.proves check1036 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1036]) phys
    (by change 128491 ≤ _; omega)

private def cell1077 : Row :=
  ⟨28,32,9,2,0,(some 0),256983,[],.ambient⟩
private theorem check1077 : cell1077.check := by decide +kernel

private def cell1076 : Row :=
  ⟨28,32,9,2,1,(some 2),256983,[],.surface⟩
private theorem check1076 : cell1076.check := by decide +kernel

private def cell1075 : Row :=
  ⟨28,32,9,2,3,(some 5),256983,[],.surface⟩
private theorem check1075 : cell1075.check := by decide +kernel

private def cell1074 : Row :=
  ⟨28,32,9,2,6,(some 9),256983,[],.surface⟩
private theorem check1074 : cell1074.check := by decide +kernel

private def cell1073 : Row :=
  ⟨28,32,9,2,10,(some 14),256983,[],.surface⟩
private theorem check1073 : cell1073.check := by decide +kernel

private def cell1072 : Row :=
  ⟨28,32,9,2,15,(some 20),256983,[],.surface⟩
private theorem check1072 : cell1072.check := by decide +kernel

private def cell1071 : Row :=
  ⟨28,32,9,2,21,(some 26),256983,[],.surface⟩
private theorem check1071 : cell1071.check := by decide +kernel

private def cell1070 : Row :=
  ⟨28,32,9,2,27,(some 35),256983,[row154],.surface⟩
private theorem check1070 : cell1070.check := by decide +kernel

private def cell1069 : Row :=
  ⟨28,32,9,2,36,(some 47),256983,[row158],.marked⟩
private theorem check1069 : cell1069.check := by decide +kernel

private def cell1068 : Row :=
  ⟨28,32,9,2,48,(some 64),256983,[row162],.marked⟩
private theorem check1068 : cell1068.check := by decide +kernel

private def cell1067 : Row :=
  ⟨28,32,9,2,65,(some 96),256983,[row169],.marked⟩
private theorem check1067 : cell1067.check := by decide +kernel

private def cell1066 : Row :=
  ⟨28,32,9,2,97,(some 160),256983,[row171,row172],.marked⟩
private theorem check1066 : cell1066.check := by decide +kernel

private def cell1065 : Row :=
  ⟨28,32,9,2,161,(some 256),256983,[row175],.marked⟩
private theorem check1065 : cell1065.check := by decide +kernel

private def cell1064 : Row :=
  ⟨28,32,9,2,257,(some 512),256983,[row176,row177],.excluded⟩
private theorem check1064 : cell1064.check := by decide +kernel

private def cell1063 : Row :=
  ⟨28,32,9,2,513,(some 1024),256983,[row178],.excluded⟩
private theorem check1063 : cell1063.check := by decide +kernel

private def cell1062 : Row :=
  ⟨28,32,9,2,1025,(some 2048),256983,[row179,row180],.excluded⟩
private theorem check1062 : cell1062.check := by decide +kernel

private def cell1061 : Row :=
  ⟨28,32,9,2,2049,(some 4096),256983,[row181],.excluded⟩
private theorem check1061 : cell1061.check := by decide +kernel

private def cell1060 : Row :=
  ⟨28,32,9,2,4097,(some 8192),256983,[row182],.excluded⟩
private theorem check1060 : cell1060.check := by decide +kernel

private def cell1059 : Row :=
  ⟨28,32,9,2,8193,(some 16384),256983,[row183],.excluded⟩
private theorem check1059 : cell1059.check := by decide +kernel

private def cell1058 : Row :=
  ⟨28,32,9,2,16385,(some 32768),256983,[row184],.excluded⟩
private theorem check1058 : cell1058.check := by decide +kernel

private def cell1057 : Row :=
  ⟨28,32,9,2,32769,none,256983,[row185],.excluded⟩
private theorem check1057 : cell1057.check := by decide +kernel

theorem graph2 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 28 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 32)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 2)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 2 (Nat.sub_le_sub_left last 131071)

  by_cases in1077 : seedDegree N.poly ≤ 0
  · exact cell1077.proves check1077 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1077) phys
      (by change 256983 ≤ _; omega)

  by_cases in1076 : seedDegree N.poly ≤ 2
  · exact cell1076.proves check1076 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1076) phys
      (by change 256983 ≤ _; omega)

  by_cases in1075 : seedDegree N.poly ≤ 5
  · exact cell1075.proves check1075 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1075) phys
      (by change 256983 ≤ _; omega)

  by_cases in1074 : seedDegree N.poly ≤ 9
  · exact cell1074.proves check1074 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1074) phys
      (by change 256983 ≤ _; omega)

  by_cases in1073 : seedDegree N.poly ≤ 14
  · exact cell1073.proves check1073 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1073) phys
      (by change 256983 ≤ _; omega)

  by_cases in1072 : seedDegree N.poly ≤ 20
  · exact cell1072.proves check1072 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1072) phys
      (by change 256983 ≤ _; omega)

  by_cases in1071 : seedDegree N.poly ≤ 26
  · exact cell1071.proves check1071 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1071) phys
      (by change 256983 ≤ _; omega)

  by_cases in1070 : seedDegree N.poly ≤ 35
  · exact cell1070.proves check1070 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1070) phys
      (by change 256983 ≤ _; omega)

  by_cases in1069 : seedDegree N.poly ≤ 47
  · exact cell1069.proves check1069 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1069) phys
      (by change 256983 ≤ _; omega)

  by_cases in1068 : seedDegree N.poly ≤ 64
  · exact cell1068.proves check1068 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1068) phys
      (by change 256983 ≤ _; omega)

  by_cases in1067 : seedDegree N.poly ≤ 96
  · exact cell1067.proves check1067 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1067) phys
      (by change 256983 ≤ _; omega)

  by_cases in1066 : seedDegree N.poly ≤ 160
  · exact cell1066.proves check1066 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1066) phys
      (by change 256983 ≤ _; omega)

  by_cases in1065 : seedDegree N.poly ≤ 256
  · exact cell1065.proves check1065 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1065) phys
      (by change 256983 ≤ _; omega)

  by_cases in1064 : seedDegree N.poly ≤ 512
  · exact cell1064.proves check1064 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1064) phys
      (by change 256983 ≤ _; omega)

  by_cases in1063 : seedDegree N.poly ≤ 1024
  · exact cell1063.proves check1063 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1063) phys
      (by change 256983 ≤ _; omega)

  by_cases in1062 : seedDegree N.poly ≤ 2048
  · exact cell1062.proves check1062 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1062) phys
      (by change 256983 ≤ _; omega)

  by_cases in1061 : seedDegree N.poly ≤ 4096
  · exact cell1061.proves check1061 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1061) phys
      (by change 256983 ≤ _; omega)

  by_cases in1060 : seedDegree N.poly ≤ 8192
  · exact cell1060.proves check1060 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1060) phys
      (by change 256983 ≤ _; omega)

  by_cases in1059 : seedDegree N.poly ≤ 16384
  · exact cell1059.proves check1059 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1059) phys
      (by change 256983 ≤ _; omega)

  by_cases in1058 : seedDegree N.poly ≤ 32768
  · exact cell1058.proves check1058 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1058) phys
      (by change 256983 ≤ _; omega)

  exact cell1057.proves check1057 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1057]) phys
    (by change 256983 ≤ _; omega)

private def cell1101 : Row :=
  ⟨28,32,9,3,0,(some 0),385475,[],.ambient⟩
private theorem check1101 : cell1101.check := by decide +kernel

private def cell1100 : Row :=
  ⟨28,32,9,3,1,(some 2),385475,[],.surface⟩
private theorem check1100 : cell1100.check := by decide +kernel

private def cell1099 : Row :=
  ⟨28,32,9,3,3,(some 5),385475,[],.surface⟩
private theorem check1099 : cell1099.check := by decide +kernel

private def cell1098 : Row :=
  ⟨28,32,9,3,6,(some 9),385475,[],.surface⟩
private theorem check1098 : cell1098.check := by decide +kernel

private def cell1097 : Row :=
  ⟨28,32,9,3,10,(some 14),385475,[],.surface⟩
private theorem check1097 : cell1097.check := by decide +kernel

private def cell1096 : Row :=
  ⟨28,32,9,3,15,(some 16),385475,[row187],.surface⟩
private theorem check1096 : cell1096.check := by decide +kernel

private def cell1095 : Row :=
  ⟨28,32,9,3,17,(some 17),385475,[row188],.surface⟩
private theorem check1095 : cell1095.check := by decide +kernel

private def cell1094 : Row :=
  ⟨28,32,9,3,18,(some 20),385475,[row189],.surface⟩
private theorem check1094 : cell1094.check := by decide +kernel

private def cell1093 : Row :=
  ⟨28,32,9,3,21,(some 23),385475,[row190],.surface⟩
private theorem check1093 : cell1093.check := by decide +kernel

private def cell1092 : Row :=
  ⟨28,32,9,3,24,(some 26),385475,[row191],.surface⟩
private theorem check1092 : cell1092.check := by decide +kernel

private def cell1091 : Row :=
  ⟨28,32,9,3,27,(some 35),385475,[row192],.marked⟩
private theorem check1091 : cell1091.check := by decide +kernel

private def cell1090 : Row :=
  ⟨28,32,9,3,36,(some 47),385475,[row194],.marked⟩
private theorem check1090 : cell1090.check := by decide +kernel

private def cell1089 : Row :=
  ⟨28,32,9,3,48,(some 64),385475,[row196],.marked⟩
private theorem check1089 : cell1089.check := by decide +kernel

private def cell1088 : Row :=
  ⟨28,32,9,3,65,(some 96),385475,[row198],.marked⟩
private theorem check1088 : cell1088.check := by decide +kernel

private def cell1087 : Row :=
  ⟨28,32,9,3,97,(some 160),385475,[row200],.marked⟩
private theorem check1087 : cell1087.check := by decide +kernel

private def cell1086 : Row :=
  ⟨28,32,9,3,161,(some 256),385475,[row201],.marked⟩
private theorem check1086 : cell1086.check := by decide +kernel

private def cell1085 : Row :=
  ⟨28,32,9,3,257,(some 512),385475,[row202,row203],.marked⟩
private theorem check1085 : cell1085.check := by decide +kernel

private def cell1084 : Row :=
  ⟨28,32,9,3,513,(some 1024),385475,[row204],.excluded⟩
private theorem check1084 : cell1084.check := by decide +kernel

private def cell1083 : Row :=
  ⟨28,32,9,3,1025,(some 2048),385475,[row205,row206],.excluded⟩
private theorem check1083 : cell1083.check := by decide +kernel

private def cell1082 : Row :=
  ⟨28,32,9,3,2049,(some 4096),385475,[row207],.excluded⟩
private theorem check1082 : cell1082.check := by decide +kernel

private def cell1081 : Row :=
  ⟨28,32,9,3,4097,(some 8192),385475,[row208],.excluded⟩
private theorem check1081 : cell1081.check := by decide +kernel

private def cell1080 : Row :=
  ⟨28,32,9,3,8193,(some 16384),385475,[row209],.excluded⟩
private theorem check1080 : cell1080.check := by decide +kernel

private def cell1079 : Row :=
  ⟨28,32,9,3,16385,(some 32768),385475,[row210],.excluded⟩
private theorem check1079 : cell1079.check := by decide +kernel

private def cell1078 : Row :=
  ⟨28,32,9,3,32769,none,385475,[row211],.excluded⟩
private theorem check1078 : cell1078.check := by decide +kernel

theorem graph3 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 28 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 32)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 3)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 3 (Nat.sub_le_sub_left last 131071)

  by_cases in1101 : seedDegree N.poly ≤ 0
  · exact cell1101.proves check1101 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1101) phys
      (by change 385475 ≤ _; omega)

  by_cases in1100 : seedDegree N.poly ≤ 2
  · exact cell1100.proves check1100 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1100) phys
      (by change 385475 ≤ _; omega)

  by_cases in1099 : seedDegree N.poly ≤ 5
  · exact cell1099.proves check1099 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1099) phys
      (by change 385475 ≤ _; omega)

  by_cases in1098 : seedDegree N.poly ≤ 9
  · exact cell1098.proves check1098 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1098) phys
      (by change 385475 ≤ _; omega)

  by_cases in1097 : seedDegree N.poly ≤ 14
  · exact cell1097.proves check1097 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1097) phys
      (by change 385475 ≤ _; omega)

  by_cases in1096 : seedDegree N.poly ≤ 16
  · exact cell1096.proves check1096 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16 = some v at eq; exact (Option.some.inj eq) ▸ in1096) phys
      (by change 385475 ≤ _; omega)

  by_cases in1095 : seedDegree N.poly ≤ 17
  · exact cell1095.proves check1095 F crt P first last pr lower upper N gp degree ctrl
      (by change 17 ≤ seedDegree N.poly; omega) (by intro v eq; change some 17 = some v at eq; exact (Option.some.inj eq) ▸ in1095) phys
      (by change 385475 ≤ _; omega)

  by_cases in1094 : seedDegree N.poly ≤ 20
  · exact cell1094.proves check1094 F crt P first last pr lower upper N gp degree ctrl
      (by change 18 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1094) phys
      (by change 385475 ≤ _; omega)

  by_cases in1093 : seedDegree N.poly ≤ 23
  · exact cell1093.proves check1093 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 23 = some v at eq; exact (Option.some.inj eq) ▸ in1093) phys
      (by change 385475 ≤ _; omega)

  by_cases in1092 : seedDegree N.poly ≤ 26
  · exact cell1092.proves check1092 F crt P first last pr lower upper N gp degree ctrl
      (by change 24 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1092) phys
      (by change 385475 ≤ _; omega)

  by_cases in1091 : seedDegree N.poly ≤ 35
  · exact cell1091.proves check1091 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1091) phys
      (by change 385475 ≤ _; omega)

  by_cases in1090 : seedDegree N.poly ≤ 47
  · exact cell1090.proves check1090 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1090) phys
      (by change 385475 ≤ _; omega)

  by_cases in1089 : seedDegree N.poly ≤ 64
  · exact cell1089.proves check1089 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1089) phys
      (by change 385475 ≤ _; omega)

  by_cases in1088 : seedDegree N.poly ≤ 96
  · exact cell1088.proves check1088 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1088) phys
      (by change 385475 ≤ _; omega)

  by_cases in1087 : seedDegree N.poly ≤ 160
  · exact cell1087.proves check1087 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1087) phys
      (by change 385475 ≤ _; omega)

  by_cases in1086 : seedDegree N.poly ≤ 256
  · exact cell1086.proves check1086 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1086) phys
      (by change 385475 ≤ _; omega)

  by_cases in1085 : seedDegree N.poly ≤ 512
  · exact cell1085.proves check1085 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1085) phys
      (by change 385475 ≤ _; omega)

  by_cases in1084 : seedDegree N.poly ≤ 1024
  · exact cell1084.proves check1084 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1084) phys
      (by change 385475 ≤ _; omega)

  by_cases in1083 : seedDegree N.poly ≤ 2048
  · exact cell1083.proves check1083 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1083) phys
      (by change 385475 ≤ _; omega)

  by_cases in1082 : seedDegree N.poly ≤ 4096
  · exact cell1082.proves check1082 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1082) phys
      (by change 385475 ≤ _; omega)

  by_cases in1081 : seedDegree N.poly ≤ 8192
  · exact cell1081.proves check1081 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1081) phys
      (by change 385475 ≤ _; omega)

  by_cases in1080 : seedDegree N.poly ≤ 16384
  · exact cell1080.proves check1080 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1080) phys
      (by change 385475 ≤ _; omega)

  by_cases in1079 : seedDegree N.poly ≤ 32768
  · exact cell1079.proves check1079 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1079) phys
      (by change 385475 ≤ _; omega)

  exact cell1078.proves check1078 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1078]) phys
    (by change 385475 ≤ _; omega)

private def cell1122 : Row :=
  ⟨28,32,9,4,0,(some 0),513967,[],.ambient⟩
private theorem check1122 : cell1122.check := by decide +kernel

private def cell1121 : Row :=
  ⟨28,32,9,4,1,(some 2),513967,[row212],.surface⟩
private theorem check1121 : cell1121.check := by decide +kernel

private def cell1120 : Row :=
  ⟨28,32,9,4,3,(some 5),513967,[row213],.surface⟩
private theorem check1120 : cell1120.check := by decide +kernel

private def cell1119 : Row :=
  ⟨28,32,9,4,6,(some 9),513967,[row214],.surface⟩
private theorem check1119 : cell1119.check := by decide +kernel

private def cell1118 : Row :=
  ⟨28,32,9,4,10,(some 14),513967,[row215],.surface⟩
private theorem check1118 : cell1118.check := by decide +kernel

private def cell1117 : Row :=
  ⟨28,32,9,4,15,(some 20),513967,[row216],.surface⟩
private theorem check1117 : cell1117.check := by decide +kernel

private def cell1116 : Row :=
  ⟨28,32,9,4,21,(some 26),513967,[row217],.marked⟩
private theorem check1116 : cell1116.check := by decide +kernel

private def cell1115 : Row :=
  ⟨28,32,9,4,27,(some 35),513967,[row218],.marked⟩
private theorem check1115 : cell1115.check := by decide +kernel

private def cell1114 : Row :=
  ⟨28,32,9,4,36,(some 47),513967,[row219],.marked⟩
private theorem check1114 : cell1114.check := by decide +kernel

private def cell1113 : Row :=
  ⟨28,32,9,4,48,(some 64),513967,[row220],.marked⟩
private theorem check1113 : cell1113.check := by decide +kernel

private def cell1112 : Row :=
  ⟨28,32,9,4,65,(some 96),513967,[row221],.marked⟩
private theorem check1112 : cell1112.check := by decide +kernel

private def cell1111 : Row :=
  ⟨28,32,9,4,97,(some 160),513967,[row223],.marked⟩
private theorem check1111 : cell1111.check := by decide +kernel

private def cell1110 : Row :=
  ⟨28,32,9,4,161,(some 256),513967,[row224,row225],.marked⟩
private theorem check1110 : cell1110.check := by decide +kernel

private def cell1109 : Row :=
  ⟨28,32,9,4,257,(some 512),513967,[row226,row227],.marked⟩
private theorem check1109 : cell1109.check := by decide +kernel

private def cell1108 : Row :=
  ⟨28,32,9,4,513,(some 1024),513967,[row228,row229],.marked⟩
private theorem check1108 : cell1108.check := by decide +kernel

private def cell1107 : Row :=
  ⟨28,32,9,4,1025,(some 2048),513967,[row230,row231],.excluded⟩
private theorem check1107 : cell1107.check := by decide +kernel

private def cell1106 : Row :=
  ⟨28,32,9,4,2049,(some 4096),513967,[row232],.excluded⟩
private theorem check1106 : cell1106.check := by decide +kernel

private def cell1105 : Row :=
  ⟨28,32,9,4,4097,(some 8192),513967,[row233],.excluded⟩
private theorem check1105 : cell1105.check := by decide +kernel

private def cell1104 : Row :=
  ⟨28,32,9,4,8193,(some 16384),513967,[row234],.excluded⟩
private theorem check1104 : cell1104.check := by decide +kernel

private def cell1103 : Row :=
  ⟨28,32,9,4,16385,(some 32768),513967,[row235],.excluded⟩
private theorem check1103 : cell1103.check := by decide +kernel

private def cell1102 : Row :=
  ⟨28,32,9,4,32769,none,513967,[row236],.excluded⟩
private theorem check1102 : cell1102.check := by decide +kernel

theorem graph4 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 28 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 32)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 4)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 4 (Nat.sub_le_sub_left last 131071)

  by_cases in1122 : seedDegree N.poly ≤ 0
  · exact cell1122.proves check1122 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1122) phys
      (by change 513967 ≤ _; omega)

  by_cases in1121 : seedDegree N.poly ≤ 2
  · exact cell1121.proves check1121 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1121) phys
      (by change 513967 ≤ _; omega)

  by_cases in1120 : seedDegree N.poly ≤ 5
  · exact cell1120.proves check1120 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1120) phys
      (by change 513967 ≤ _; omega)

  by_cases in1119 : seedDegree N.poly ≤ 9
  · exact cell1119.proves check1119 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1119) phys
      (by change 513967 ≤ _; omega)

  by_cases in1118 : seedDegree N.poly ≤ 14
  · exact cell1118.proves check1118 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1118) phys
      (by change 513967 ≤ _; omega)

  by_cases in1117 : seedDegree N.poly ≤ 20
  · exact cell1117.proves check1117 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1117) phys
      (by change 513967 ≤ _; omega)

  by_cases in1116 : seedDegree N.poly ≤ 26
  · exact cell1116.proves check1116 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1116) phys
      (by change 513967 ≤ _; omega)

  by_cases in1115 : seedDegree N.poly ≤ 35
  · exact cell1115.proves check1115 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1115) phys
      (by change 513967 ≤ _; omega)

  by_cases in1114 : seedDegree N.poly ≤ 47
  · exact cell1114.proves check1114 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1114) phys
      (by change 513967 ≤ _; omega)

  by_cases in1113 : seedDegree N.poly ≤ 64
  · exact cell1113.proves check1113 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1113) phys
      (by change 513967 ≤ _; omega)

  by_cases in1112 : seedDegree N.poly ≤ 96
  · exact cell1112.proves check1112 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1112) phys
      (by change 513967 ≤ _; omega)

  by_cases in1111 : seedDegree N.poly ≤ 160
  · exact cell1111.proves check1111 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1111) phys
      (by change 513967 ≤ _; omega)

  by_cases in1110 : seedDegree N.poly ≤ 256
  · exact cell1110.proves check1110 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1110) phys
      (by change 513967 ≤ _; omega)

  by_cases in1109 : seedDegree N.poly ≤ 512
  · exact cell1109.proves check1109 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1109) phys
      (by change 513967 ≤ _; omega)

  by_cases in1108 : seedDegree N.poly ≤ 1024
  · exact cell1108.proves check1108 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1108) phys
      (by change 513967 ≤ _; omega)

  by_cases in1107 : seedDegree N.poly ≤ 2048
  · exact cell1107.proves check1107 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1107) phys
      (by change 513967 ≤ _; omega)

  by_cases in1106 : seedDegree N.poly ≤ 4096
  · exact cell1106.proves check1106 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1106) phys
      (by change 513967 ≤ _; omega)

  by_cases in1105 : seedDegree N.poly ≤ 8192
  · exact cell1105.proves check1105 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1105) phys
      (by change 513967 ≤ _; omega)

  by_cases in1104 : seedDegree N.poly ≤ 16384
  · exact cell1104.proves check1104 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1104) phys
      (by change 513967 ≤ _; omega)

  by_cases in1103 : seedDegree N.poly ≤ 32768
  · exact cell1103.proves check1103 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1103) phys
      (by change 513967 ≤ _; omega)

  exact cell1102.proves check1102 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1102]) phys
    (by change 513967 ≤ _; omega)

end Checkpoint.MidJoinStockBand3

end PackedOriginalSource

end Merged_CP_Batch_MidJoinStockBand0_9effb248bdfa8b62

-- merge9 module CP_Batch_MidJoinStockBand4_4f9483bbf85d4059
section Merged_CP_Batch_MidJoinStockBand4_4f9483bbf85d4059

/- Transported from Checkpoint.MidJoinStockBand4. -/
section PackedOriginalSource









set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockBand4

open MidJoinStockCell MidJoinStockRows
open Research6966
open K1 (K I)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField ProjectedProduct)
open K1_14_2_2_2_1 (seedDegree)
open MidJoinStockLedger (Packet)
open Finset Polynomial


private def cell1143 : Row :=
  ⟨33,40,9,1,0,(some 0),128491,[],.affine⟩
private theorem check1143 : cell1143.check := by decide +kernel

private def cell1142 : Row :=
  ⟨33,40,9,1,1,(some 2),128491,[],.affine⟩
private theorem check1142 : cell1142.check := by decide +kernel

private def cell1141 : Row :=
  ⟨33,40,9,1,3,(some 5),128491,[],.affine⟩
private theorem check1141 : cell1141.check := by decide +kernel

private def cell1140 : Row :=
  ⟨33,40,9,1,6,(some 9),128491,[],.affine⟩
private theorem check1140 : cell1140.check := by decide +kernel

private def cell1139 : Row :=
  ⟨33,40,9,1,10,(some 14),128491,[],.affine⟩
private theorem check1139 : cell1139.check := by decide +kernel

private def cell1138 : Row :=
  ⟨33,40,9,1,15,(some 20),128491,[],.affine⟩
private theorem check1138 : cell1138.check := by decide +kernel

private def cell1137 : Row :=
  ⟨33,40,9,1,21,(some 26),128491,[],.affine⟩
private theorem check1137 : cell1137.check := by decide +kernel

private def cell1136 : Row :=
  ⟨33,40,9,1,27,(some 35),128491,[],.affine⟩
private theorem check1136 : cell1136.check := by decide +kernel

private def cell1135 : Row :=
  ⟨33,40,9,1,36,(some 47),128491,[row136],.affine⟩
private theorem check1135 : cell1135.check := by decide +kernel

private def cell1134 : Row :=
  ⟨33,40,9,1,48,(some 64),128491,[row138],.affine⟩
private theorem check1134 : cell1134.check := by decide +kernel

private def cell1133 : Row :=
  ⟨33,40,9,1,65,(some 96),128491,[row139],.affine⟩
private theorem check1133 : cell1133.check := by decide +kernel

private def cell1132 : Row :=
  ⟨33,40,9,1,97,(some 160),128491,[row140],.marked⟩
private theorem check1132 : cell1132.check := by decide +kernel

private def cell1131 : Row :=
  ⟨33,40,9,1,161,(some 256),128491,[row141],.excluded⟩
private theorem check1131 : cell1131.check := by decide +kernel

private def cell1130 : Row :=
  ⟨33,40,9,1,257,(some 512),128491,[row142],.excluded⟩
private theorem check1130 : cell1130.check := by decide +kernel

private def cell1129 : Row :=
  ⟨33,40,9,1,513,(some 1024),128491,[row143,row144],.excluded⟩
private theorem check1129 : cell1129.check := by decide +kernel

private def cell1128 : Row :=
  ⟨33,40,9,1,1025,(some 2048),128491,[row145],.excluded⟩
private theorem check1128 : cell1128.check := by decide +kernel

private def cell1127 : Row :=
  ⟨33,40,9,1,2049,(some 4096),128491,[row146],.excluded⟩
private theorem check1127 : cell1127.check := by decide +kernel

private def cell1126 : Row :=
  ⟨33,40,9,1,4097,(some 8192),128491,[row147],.excluded⟩
private theorem check1126 : cell1126.check := by decide +kernel

private def cell1125 : Row :=
  ⟨33,40,9,1,8193,(some 16384),128491,[row148],.excluded⟩
private theorem check1125 : cell1125.check := by decide +kernel

private def cell1124 : Row :=
  ⟨33,40,9,1,16385,(some 32768),128491,[row149],.excluded⟩
private theorem check1124 : cell1124.check := by decide +kernel

private def cell1123 : Row :=
  ⟨33,40,9,1,32769,none,128491,[row150],.excluded⟩
private theorem check1123 : cell1123.check := by decide +kernel

theorem graph1 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 33 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 40)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 1)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 1 (Nat.sub_le_sub_left last 131071)

  by_cases in1143 : seedDegree N.poly ≤ 0
  · exact cell1143.proves check1143 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1143) phys
      (by change 128491 ≤ _; omega)

  by_cases in1142 : seedDegree N.poly ≤ 2
  · exact cell1142.proves check1142 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1142) phys
      (by change 128491 ≤ _; omega)

  by_cases in1141 : seedDegree N.poly ≤ 5
  · exact cell1141.proves check1141 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1141) phys
      (by change 128491 ≤ _; omega)

  by_cases in1140 : seedDegree N.poly ≤ 9
  · exact cell1140.proves check1140 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1140) phys
      (by change 128491 ≤ _; omega)

  by_cases in1139 : seedDegree N.poly ≤ 14
  · exact cell1139.proves check1139 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1139) phys
      (by change 128491 ≤ _; omega)

  by_cases in1138 : seedDegree N.poly ≤ 20
  · exact cell1138.proves check1138 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1138) phys
      (by change 128491 ≤ _; omega)

  by_cases in1137 : seedDegree N.poly ≤ 26
  · exact cell1137.proves check1137 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1137) phys
      (by change 128491 ≤ _; omega)

  by_cases in1136 : seedDegree N.poly ≤ 35
  · exact cell1136.proves check1136 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1136) phys
      (by change 128491 ≤ _; omega)

  by_cases in1135 : seedDegree N.poly ≤ 47
  · exact cell1135.proves check1135 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1135) phys
      (by change 128491 ≤ _; omega)

  by_cases in1134 : seedDegree N.poly ≤ 64
  · exact cell1134.proves check1134 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1134) phys
      (by change 128491 ≤ _; omega)

  by_cases in1133 : seedDegree N.poly ≤ 96
  · exact cell1133.proves check1133 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1133) phys
      (by change 128491 ≤ _; omega)

  by_cases in1132 : seedDegree N.poly ≤ 160
  · exact cell1132.proves check1132 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1132) phys
      (by change 128491 ≤ _; omega)

  by_cases in1131 : seedDegree N.poly ≤ 256
  · exact cell1131.proves check1131 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1131) phys
      (by change 128491 ≤ _; omega)

  by_cases in1130 : seedDegree N.poly ≤ 512
  · exact cell1130.proves check1130 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1130) phys
      (by change 128491 ≤ _; omega)

  by_cases in1129 : seedDegree N.poly ≤ 1024
  · exact cell1129.proves check1129 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1129) phys
      (by change 128491 ≤ _; omega)

  by_cases in1128 : seedDegree N.poly ≤ 2048
  · exact cell1128.proves check1128 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1128) phys
      (by change 128491 ≤ _; omega)

  by_cases in1127 : seedDegree N.poly ≤ 4096
  · exact cell1127.proves check1127 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1127) phys
      (by change 128491 ≤ _; omega)

  by_cases in1126 : seedDegree N.poly ≤ 8192
  · exact cell1126.proves check1126 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1126) phys
      (by change 128491 ≤ _; omega)

  by_cases in1125 : seedDegree N.poly ≤ 16384
  · exact cell1125.proves check1125 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1125) phys
      (by change 128491 ≤ _; omega)

  by_cases in1124 : seedDegree N.poly ≤ 32768
  · exact cell1124.proves check1124 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1124) phys
      (by change 128491 ≤ _; omega)

  exact cell1123.proves check1123 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1123]) phys
    (by change 128491 ≤ _; omega)

private def cell1164 : Row :=
  ⟨33,40,9,2,0,(some 0),256983,[],.ambient⟩
private theorem check1164 : cell1164.check := by decide +kernel

private def cell1163 : Row :=
  ⟨33,40,9,2,1,(some 2),256983,[],.surface⟩
private theorem check1163 : cell1163.check := by decide +kernel

private def cell1162 : Row :=
  ⟨33,40,9,2,3,(some 5),256983,[],.surface⟩
private theorem check1162 : cell1162.check := by decide +kernel

private def cell1161 : Row :=
  ⟨33,40,9,2,6,(some 9),256983,[],.surface⟩
private theorem check1161 : cell1161.check := by decide +kernel

private def cell1160 : Row :=
  ⟨33,40,9,2,10,(some 14),256983,[],.surface⟩
private theorem check1160 : cell1160.check := by decide +kernel

private def cell1159 : Row :=
  ⟨33,40,9,2,15,(some 20),256983,[],.surface⟩
private theorem check1159 : cell1159.check := by decide +kernel

private def cell1158 : Row :=
  ⟨33,40,9,2,21,(some 26),256983,[],.surface⟩
private theorem check1158 : cell1158.check := by decide +kernel

private def cell1157 : Row :=
  ⟨33,40,9,2,27,(some 35),256983,[row154],.surface⟩
private theorem check1157 : cell1157.check := by decide +kernel

private def cell1156 : Row :=
  ⟨33,40,9,2,36,(some 47),256983,[row158],.surface⟩
private theorem check1156 : cell1156.check := by decide +kernel

private def cell1155 : Row :=
  ⟨33,40,9,2,48,(some 64),256983,[row162],.marked⟩
private theorem check1155 : cell1155.check := by decide +kernel

private def cell1154 : Row :=
  ⟨33,40,9,2,65,(some 96),256983,[row169],.marked⟩
private theorem check1154 : cell1154.check := by decide +kernel

private def cell1153 : Row :=
  ⟨33,40,9,2,97,(some 160),256983,[row171,row172],.marked⟩
private theorem check1153 : cell1153.check := by decide +kernel

private def cell1152 : Row :=
  ⟨33,40,9,2,161,(some 256),256983,[row175],.excluded⟩
private theorem check1152 : cell1152.check := by decide +kernel

private def cell1151 : Row :=
  ⟨33,40,9,2,257,(some 512),256983,[row176,row177],.excluded⟩
private theorem check1151 : cell1151.check := by decide +kernel

private def cell1150 : Row :=
  ⟨33,40,9,2,513,(some 1024),256983,[row178],.excluded⟩
private theorem check1150 : cell1150.check := by decide +kernel

private def cell1149 : Row :=
  ⟨33,40,9,2,1025,(some 2048),256983,[row179,row180],.excluded⟩
private theorem check1149 : cell1149.check := by decide +kernel

private def cell1148 : Row :=
  ⟨33,40,9,2,2049,(some 4096),256983,[row181],.excluded⟩
private theorem check1148 : cell1148.check := by decide +kernel

private def cell1147 : Row :=
  ⟨33,40,9,2,4097,(some 8192),256983,[row182],.excluded⟩
private theorem check1147 : cell1147.check := by decide +kernel

private def cell1146 : Row :=
  ⟨33,40,9,2,8193,(some 16384),256983,[row183],.excluded⟩
private theorem check1146 : cell1146.check := by decide +kernel

private def cell1145 : Row :=
  ⟨33,40,9,2,16385,(some 32768),256983,[row184],.excluded⟩
private theorem check1145 : cell1145.check := by decide +kernel

private def cell1144 : Row :=
  ⟨33,40,9,2,32769,none,256983,[row185],.excluded⟩
private theorem check1144 : cell1144.check := by decide +kernel

theorem graph2 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 33 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 40)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 2)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 2 (Nat.sub_le_sub_left last 131071)

  by_cases in1164 : seedDegree N.poly ≤ 0
  · exact cell1164.proves check1164 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1164) phys
      (by change 256983 ≤ _; omega)

  by_cases in1163 : seedDegree N.poly ≤ 2
  · exact cell1163.proves check1163 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1163) phys
      (by change 256983 ≤ _; omega)

  by_cases in1162 : seedDegree N.poly ≤ 5
  · exact cell1162.proves check1162 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1162) phys
      (by change 256983 ≤ _; omega)

  by_cases in1161 : seedDegree N.poly ≤ 9
  · exact cell1161.proves check1161 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1161) phys
      (by change 256983 ≤ _; omega)

  by_cases in1160 : seedDegree N.poly ≤ 14
  · exact cell1160.proves check1160 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1160) phys
      (by change 256983 ≤ _; omega)

  by_cases in1159 : seedDegree N.poly ≤ 20
  · exact cell1159.proves check1159 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1159) phys
      (by change 256983 ≤ _; omega)

  by_cases in1158 : seedDegree N.poly ≤ 26
  · exact cell1158.proves check1158 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1158) phys
      (by change 256983 ≤ _; omega)

  by_cases in1157 : seedDegree N.poly ≤ 35
  · exact cell1157.proves check1157 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1157) phys
      (by change 256983 ≤ _; omega)

  by_cases in1156 : seedDegree N.poly ≤ 47
  · exact cell1156.proves check1156 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1156) phys
      (by change 256983 ≤ _; omega)

  by_cases in1155 : seedDegree N.poly ≤ 64
  · exact cell1155.proves check1155 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1155) phys
      (by change 256983 ≤ _; omega)

  by_cases in1154 : seedDegree N.poly ≤ 96
  · exact cell1154.proves check1154 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1154) phys
      (by change 256983 ≤ _; omega)

  by_cases in1153 : seedDegree N.poly ≤ 160
  · exact cell1153.proves check1153 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1153) phys
      (by change 256983 ≤ _; omega)

  by_cases in1152 : seedDegree N.poly ≤ 256
  · exact cell1152.proves check1152 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1152) phys
      (by change 256983 ≤ _; omega)

  by_cases in1151 : seedDegree N.poly ≤ 512
  · exact cell1151.proves check1151 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1151) phys
      (by change 256983 ≤ _; omega)

  by_cases in1150 : seedDegree N.poly ≤ 1024
  · exact cell1150.proves check1150 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1150) phys
      (by change 256983 ≤ _; omega)

  by_cases in1149 : seedDegree N.poly ≤ 2048
  · exact cell1149.proves check1149 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1149) phys
      (by change 256983 ≤ _; omega)

  by_cases in1148 : seedDegree N.poly ≤ 4096
  · exact cell1148.proves check1148 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1148) phys
      (by change 256983 ≤ _; omega)

  by_cases in1147 : seedDegree N.poly ≤ 8192
  · exact cell1147.proves check1147 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1147) phys
      (by change 256983 ≤ _; omega)

  by_cases in1146 : seedDegree N.poly ≤ 16384
  · exact cell1146.proves check1146 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1146) phys
      (by change 256983 ≤ _; omega)

  by_cases in1145 : seedDegree N.poly ≤ 32768
  · exact cell1145.proves check1145 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1145) phys
      (by change 256983 ≤ _; omega)

  exact cell1144.proves check1144 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1144]) phys
    (by change 256983 ≤ _; omega)

private def cell1189 : Row :=
  ⟨33,40,9,3,0,(some 0),385475,[],.ambient⟩
private theorem check1189 : cell1189.check := by decide +kernel

private def cell1188 : Row :=
  ⟨33,40,9,3,1,(some 2),385475,[],.surface⟩
private theorem check1188 : cell1188.check := by decide +kernel

private def cell1187 : Row :=
  ⟨33,40,9,3,3,(some 5),385475,[],.surface⟩
private theorem check1187 : cell1187.check := by decide +kernel

private def cell1186 : Row :=
  ⟨33,40,9,3,6,(some 9),385475,[],.surface⟩
private theorem check1186 : cell1186.check := by decide +kernel

private def cell1185 : Row :=
  ⟨33,40,9,3,10,(some 14),385475,[],.surface⟩
private theorem check1185 : cell1185.check := by decide +kernel

private def cell1184 : Row :=
  ⟨33,40,9,3,15,(some 16),385475,[row187],.surface⟩
private theorem check1184 : cell1184.check := by decide +kernel

private def cell1183 : Row :=
  ⟨33,40,9,3,17,(some 17),385475,[row188],.surface⟩
private theorem check1183 : cell1183.check := by decide +kernel

private def cell1182 : Row :=
  ⟨33,40,9,3,18,(some 20),385475,[row189],.surface⟩
private theorem check1182 : cell1182.check := by decide +kernel

private def cell1181 : Row :=
  ⟨33,40,9,3,21,(some 23),385475,[row190],.surface⟩
private theorem check1181 : cell1181.check := by decide +kernel

private def cell1180 : Row :=
  ⟨33,40,9,3,24,(some 26),385475,[row191],.surface⟩
private theorem check1180 : cell1180.check := by decide +kernel

private def cell1179 : Row :=
  ⟨33,40,9,3,27,(some 31),385475,[row192],.surface⟩
private theorem check1179 : cell1179.check := by decide +kernel

private def cell1178 : Row :=
  ⟨33,40,9,3,32,(some 35),385475,[row193],.surface⟩
private theorem check1178 : cell1178.check := by decide +kernel

private def cell1177 : Row :=
  ⟨33,40,9,3,36,(some 47),385475,[row194],.marked⟩
private theorem check1177 : cell1177.check := by decide +kernel

private def cell1176 : Row :=
  ⟨33,40,9,3,48,(some 64),385475,[row196],.marked⟩
private theorem check1176 : cell1176.check := by decide +kernel

private def cell1175 : Row :=
  ⟨33,40,9,3,65,(some 96),385475,[row198],.marked⟩
private theorem check1175 : cell1175.check := by decide +kernel

private def cell1174 : Row :=
  ⟨33,40,9,3,97,(some 160),385475,[row199,row200],.marked⟩
private theorem check1174 : cell1174.check := by decide +kernel

private def cell1173 : Row :=
  ⟨33,40,9,3,161,(some 256),385475,[row201],.marked⟩
private theorem check1173 : cell1173.check := by decide +kernel

private def cell1172 : Row :=
  ⟨33,40,9,3,257,(some 512),385475,[row202,row203],.excluded⟩
private theorem check1172 : cell1172.check := by decide +kernel

private def cell1171 : Row :=
  ⟨33,40,9,3,513,(some 1024),385475,[row204],.excluded⟩
private theorem check1171 : cell1171.check := by decide +kernel

private def cell1170 : Row :=
  ⟨33,40,9,3,1025,(some 2048),385475,[row205,row206],.excluded⟩
private theorem check1170 : cell1170.check := by decide +kernel

private def cell1169 : Row :=
  ⟨33,40,9,3,2049,(some 4096),385475,[row207],.excluded⟩
private theorem check1169 : cell1169.check := by decide +kernel

private def cell1168 : Row :=
  ⟨33,40,9,3,4097,(some 8192),385475,[row208],.excluded⟩
private theorem check1168 : cell1168.check := by decide +kernel

private def cell1167 : Row :=
  ⟨33,40,9,3,8193,(some 16384),385475,[row209],.excluded⟩
private theorem check1167 : cell1167.check := by decide +kernel

private def cell1166 : Row :=
  ⟨33,40,9,3,16385,(some 32768),385475,[row210],.excluded⟩
private theorem check1166 : cell1166.check := by decide +kernel

private def cell1165 : Row :=
  ⟨33,40,9,3,32769,none,385475,[row211],.excluded⟩
private theorem check1165 : cell1165.check := by decide +kernel

theorem graph3 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 33 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 40)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 3)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 3 (Nat.sub_le_sub_left last 131071)

  by_cases in1189 : seedDegree N.poly ≤ 0
  · exact cell1189.proves check1189 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1189) phys
      (by change 385475 ≤ _; omega)

  by_cases in1188 : seedDegree N.poly ≤ 2
  · exact cell1188.proves check1188 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1188) phys
      (by change 385475 ≤ _; omega)

  by_cases in1187 : seedDegree N.poly ≤ 5
  · exact cell1187.proves check1187 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1187) phys
      (by change 385475 ≤ _; omega)

  by_cases in1186 : seedDegree N.poly ≤ 9
  · exact cell1186.proves check1186 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1186) phys
      (by change 385475 ≤ _; omega)

  by_cases in1185 : seedDegree N.poly ≤ 14
  · exact cell1185.proves check1185 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1185) phys
      (by change 385475 ≤ _; omega)

  by_cases in1184 : seedDegree N.poly ≤ 16
  · exact cell1184.proves check1184 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16 = some v at eq; exact (Option.some.inj eq) ▸ in1184) phys
      (by change 385475 ≤ _; omega)

  by_cases in1183 : seedDegree N.poly ≤ 17
  · exact cell1183.proves check1183 F crt P first last pr lower upper N gp degree ctrl
      (by change 17 ≤ seedDegree N.poly; omega) (by intro v eq; change some 17 = some v at eq; exact (Option.some.inj eq) ▸ in1183) phys
      (by change 385475 ≤ _; omega)

  by_cases in1182 : seedDegree N.poly ≤ 20
  · exact cell1182.proves check1182 F crt P first last pr lower upper N gp degree ctrl
      (by change 18 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1182) phys
      (by change 385475 ≤ _; omega)

  by_cases in1181 : seedDegree N.poly ≤ 23
  · exact cell1181.proves check1181 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 23 = some v at eq; exact (Option.some.inj eq) ▸ in1181) phys
      (by change 385475 ≤ _; omega)

  by_cases in1180 : seedDegree N.poly ≤ 26
  · exact cell1180.proves check1180 F crt P first last pr lower upper N gp degree ctrl
      (by change 24 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1180) phys
      (by change 385475 ≤ _; omega)

  by_cases in1179 : seedDegree N.poly ≤ 31
  · exact cell1179.proves check1179 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 31 = some v at eq; exact (Option.some.inj eq) ▸ in1179) phys
      (by change 385475 ≤ _; omega)

  by_cases in1178 : seedDegree N.poly ≤ 35
  · exact cell1178.proves check1178 F crt P first last pr lower upper N gp degree ctrl
      (by change 32 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1178) phys
      (by change 385475 ≤ _; omega)

  by_cases in1177 : seedDegree N.poly ≤ 47
  · exact cell1177.proves check1177 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1177) phys
      (by change 385475 ≤ _; omega)

  by_cases in1176 : seedDegree N.poly ≤ 64
  · exact cell1176.proves check1176 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1176) phys
      (by change 385475 ≤ _; omega)

  by_cases in1175 : seedDegree N.poly ≤ 96
  · exact cell1175.proves check1175 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1175) phys
      (by change 385475 ≤ _; omega)

  by_cases in1174 : seedDegree N.poly ≤ 160
  · exact cell1174.proves check1174 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1174) phys
      (by change 385475 ≤ _; omega)

  by_cases in1173 : seedDegree N.poly ≤ 256
  · exact cell1173.proves check1173 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1173) phys
      (by change 385475 ≤ _; omega)

  by_cases in1172 : seedDegree N.poly ≤ 512
  · exact cell1172.proves check1172 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1172) phys
      (by change 385475 ≤ _; omega)

  by_cases in1171 : seedDegree N.poly ≤ 1024
  · exact cell1171.proves check1171 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1171) phys
      (by change 385475 ≤ _; omega)

  by_cases in1170 : seedDegree N.poly ≤ 2048
  · exact cell1170.proves check1170 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1170) phys
      (by change 385475 ≤ _; omega)

  by_cases in1169 : seedDegree N.poly ≤ 4096
  · exact cell1169.proves check1169 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1169) phys
      (by change 385475 ≤ _; omega)

  by_cases in1168 : seedDegree N.poly ≤ 8192
  · exact cell1168.proves check1168 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1168) phys
      (by change 385475 ≤ _; omega)

  by_cases in1167 : seedDegree N.poly ≤ 16384
  · exact cell1167.proves check1167 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1167) phys
      (by change 385475 ≤ _; omega)

  by_cases in1166 : seedDegree N.poly ≤ 32768
  · exact cell1166.proves check1166 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1166) phys
      (by change 385475 ≤ _; omega)

  exact cell1165.proves check1165 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1165]) phys
    (by change 385475 ≤ _; omega)

private def cell1210 : Row :=
  ⟨33,40,9,4,0,(some 0),513967,[],.ambient⟩
private theorem check1210 : cell1210.check := by decide +kernel

private def cell1209 : Row :=
  ⟨33,40,9,4,1,(some 2),513967,[row212],.surface⟩
private theorem check1209 : cell1209.check := by decide +kernel

private def cell1208 : Row :=
  ⟨33,40,9,4,3,(some 5),513967,[row213],.surface⟩
private theorem check1208 : cell1208.check := by decide +kernel

private def cell1207 : Row :=
  ⟨33,40,9,4,6,(some 9),513967,[row214],.surface⟩
private theorem check1207 : cell1207.check := by decide +kernel

private def cell1206 : Row :=
  ⟨33,40,9,4,10,(some 14),513967,[row215],.surface⟩
private theorem check1206 : cell1206.check := by decide +kernel

private def cell1205 : Row :=
  ⟨33,40,9,4,15,(some 20),513967,[row216],.surface⟩
private theorem check1205 : cell1205.check := by decide +kernel

private def cell1204 : Row :=
  ⟨33,40,9,4,21,(some 26),513967,[row217],.surface⟩
private theorem check1204 : cell1204.check := by decide +kernel

private def cell1203 : Row :=
  ⟨33,40,9,4,27,(some 35),513967,[row218],.marked⟩
private theorem check1203 : cell1203.check := by decide +kernel

private def cell1202 : Row :=
  ⟨33,40,9,4,36,(some 47),513967,[row219],.marked⟩
private theorem check1202 : cell1202.check := by decide +kernel

private def cell1201 : Row :=
  ⟨33,40,9,4,48,(some 64),513967,[row220],.marked⟩
private theorem check1201 : cell1201.check := by decide +kernel

private def cell1200 : Row :=
  ⟨33,40,9,4,65,(some 96),513967,[row221],.marked⟩
private theorem check1200 : cell1200.check := by decide +kernel

private def cell1199 : Row :=
  ⟨33,40,9,4,97,(some 160),513967,[row222,row223],.marked⟩
private theorem check1199 : cell1199.check := by decide +kernel

private def cell1198 : Row :=
  ⟨33,40,9,4,161,(some 256),513967,[row224,row225],.marked⟩
private theorem check1198 : cell1198.check := by decide +kernel

private def cell1197 : Row :=
  ⟨33,40,9,4,257,(some 512),513967,[row226,row227],.excluded⟩
private theorem check1197 : cell1197.check := by decide +kernel

private def cell1196 : Row :=
  ⟨33,40,9,4,513,(some 1024),513967,[row228,row229],.excluded⟩
private theorem check1196 : cell1196.check := by decide +kernel

private def cell1195 : Row :=
  ⟨33,40,9,4,1025,(some 2048),513967,[row230,row231],.excluded⟩
private theorem check1195 : cell1195.check := by decide +kernel

private def cell1194 : Row :=
  ⟨33,40,9,4,2049,(some 4096),513967,[row232],.excluded⟩
private theorem check1194 : cell1194.check := by decide +kernel

private def cell1193 : Row :=
  ⟨33,40,9,4,4097,(some 8192),513967,[row233],.excluded⟩
private theorem check1193 : cell1193.check := by decide +kernel

private def cell1192 : Row :=
  ⟨33,40,9,4,8193,(some 16384),513967,[row234],.excluded⟩
private theorem check1192 : cell1192.check := by decide +kernel

private def cell1191 : Row :=
  ⟨33,40,9,4,16385,(some 32768),513967,[row235],.excluded⟩
private theorem check1191 : cell1191.check := by decide +kernel

private def cell1190 : Row :=
  ⟨33,40,9,4,32769,none,513967,[row236],.excluded⟩
private theorem check1190 : cell1190.check := by decide +kernel

theorem graph4 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 33 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 40)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 4)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 4 (Nat.sub_le_sub_left last 131071)

  by_cases in1210 : seedDegree N.poly ≤ 0
  · exact cell1210.proves check1210 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1210) phys
      (by change 513967 ≤ _; omega)

  by_cases in1209 : seedDegree N.poly ≤ 2
  · exact cell1209.proves check1209 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1209) phys
      (by change 513967 ≤ _; omega)

  by_cases in1208 : seedDegree N.poly ≤ 5
  · exact cell1208.proves check1208 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1208) phys
      (by change 513967 ≤ _; omega)

  by_cases in1207 : seedDegree N.poly ≤ 9
  · exact cell1207.proves check1207 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1207) phys
      (by change 513967 ≤ _; omega)

  by_cases in1206 : seedDegree N.poly ≤ 14
  · exact cell1206.proves check1206 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1206) phys
      (by change 513967 ≤ _; omega)

  by_cases in1205 : seedDegree N.poly ≤ 20
  · exact cell1205.proves check1205 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1205) phys
      (by change 513967 ≤ _; omega)

  by_cases in1204 : seedDegree N.poly ≤ 26
  · exact cell1204.proves check1204 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1204) phys
      (by change 513967 ≤ _; omega)

  by_cases in1203 : seedDegree N.poly ≤ 35
  · exact cell1203.proves check1203 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1203) phys
      (by change 513967 ≤ _; omega)

  by_cases in1202 : seedDegree N.poly ≤ 47
  · exact cell1202.proves check1202 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1202) phys
      (by change 513967 ≤ _; omega)

  by_cases in1201 : seedDegree N.poly ≤ 64
  · exact cell1201.proves check1201 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1201) phys
      (by change 513967 ≤ _; omega)

  by_cases in1200 : seedDegree N.poly ≤ 96
  · exact cell1200.proves check1200 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1200) phys
      (by change 513967 ≤ _; omega)

  by_cases in1199 : seedDegree N.poly ≤ 160
  · exact cell1199.proves check1199 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1199) phys
      (by change 513967 ≤ _; omega)

  by_cases in1198 : seedDegree N.poly ≤ 256
  · exact cell1198.proves check1198 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1198) phys
      (by change 513967 ≤ _; omega)

  by_cases in1197 : seedDegree N.poly ≤ 512
  · exact cell1197.proves check1197 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1197) phys
      (by change 513967 ≤ _; omega)

  by_cases in1196 : seedDegree N.poly ≤ 1024
  · exact cell1196.proves check1196 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1196) phys
      (by change 513967 ≤ _; omega)

  by_cases in1195 : seedDegree N.poly ≤ 2048
  · exact cell1195.proves check1195 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1195) phys
      (by change 513967 ≤ _; omega)

  by_cases in1194 : seedDegree N.poly ≤ 4096
  · exact cell1194.proves check1194 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1194) phys
      (by change 513967 ≤ _; omega)

  by_cases in1193 : seedDegree N.poly ≤ 8192
  · exact cell1193.proves check1193 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1193) phys
      (by change 513967 ≤ _; omega)

  by_cases in1192 : seedDegree N.poly ≤ 16384
  · exact cell1192.proves check1192 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1192) phys
      (by change 513967 ≤ _; omega)

  by_cases in1191 : seedDegree N.poly ≤ 32768
  · exact cell1191.proves check1191 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1191) phys
      (by change 513967 ≤ _; omega)

  exact cell1190.proves check1190 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1190]) phys
    (by change 513967 ≤ _; omega)

end Checkpoint.MidJoinStockBand4

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockBand5. -/
section PackedOriginalSource









set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockBand5

open MidJoinStockCell MidJoinStockRows
open Research6966
open K1 (K I)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField ProjectedProduct)
open K1_14_2_2_2_1 (seedDegree)
open MidJoinStockLedger (Packet)
open Finset Polynomial


private def cell1231 : Row :=
  ⟨41,49,9,1,0,(some 0),128491,[],.affine⟩
private theorem check1231 : cell1231.check := by decide +kernel

private def cell1230 : Row :=
  ⟨41,49,9,1,1,(some 2),128491,[],.affine⟩
private theorem check1230 : cell1230.check := by decide +kernel

private def cell1229 : Row :=
  ⟨41,49,9,1,3,(some 5),128491,[],.affine⟩
private theorem check1229 : cell1229.check := by decide +kernel

private def cell1228 : Row :=
  ⟨41,49,9,1,6,(some 9),128491,[],.affine⟩
private theorem check1228 : cell1228.check := by decide +kernel

private def cell1227 : Row :=
  ⟨41,49,9,1,10,(some 14),128491,[],.affine⟩
private theorem check1227 : cell1227.check := by decide +kernel

private def cell1226 : Row :=
  ⟨41,49,9,1,15,(some 20),128491,[],.affine⟩
private theorem check1226 : cell1226.check := by decide +kernel

private def cell1225 : Row :=
  ⟨41,49,9,1,21,(some 26),128491,[],.affine⟩
private theorem check1225 : cell1225.check := by decide +kernel

private def cell1224 : Row :=
  ⟨41,49,9,1,27,(some 35),128491,[],.affine⟩
private theorem check1224 : cell1224.check := by decide +kernel

private def cell1223 : Row :=
  ⟨41,49,9,1,36,(some 47),128491,[row136],.affine⟩
private theorem check1223 : cell1223.check := by decide +kernel

private def cell1222 : Row :=
  ⟨41,49,9,1,48,(some 64),128491,[row138],.affine⟩
private theorem check1222 : cell1222.check := by decide +kernel

private def cell1221 : Row :=
  ⟨41,49,9,1,65,(some 96),128491,[row139],.affine⟩
private theorem check1221 : cell1221.check := by decide +kernel

private def cell1220 : Row :=
  ⟨41,49,9,1,97,(some 160),128491,[row140],.excluded⟩
private theorem check1220 : cell1220.check := by decide +kernel

private def cell1219 : Row :=
  ⟨41,49,9,1,161,(some 256),128491,[row141],.excluded⟩
private theorem check1219 : cell1219.check := by decide +kernel

private def cell1218 : Row :=
  ⟨41,49,9,1,257,(some 512),128491,[row142],.excluded⟩
private theorem check1218 : cell1218.check := by decide +kernel

private def cell1217 : Row :=
  ⟨41,49,9,1,513,(some 1024),128491,[row143,row144],.excluded⟩
private theorem check1217 : cell1217.check := by decide +kernel

private def cell1216 : Row :=
  ⟨41,49,9,1,1025,(some 2048),128491,[row145],.excluded⟩
private theorem check1216 : cell1216.check := by decide +kernel

private def cell1215 : Row :=
  ⟨41,49,9,1,2049,(some 4096),128491,[row146],.excluded⟩
private theorem check1215 : cell1215.check := by decide +kernel

private def cell1214 : Row :=
  ⟨41,49,9,1,4097,(some 8192),128491,[row147],.excluded⟩
private theorem check1214 : cell1214.check := by decide +kernel

private def cell1213 : Row :=
  ⟨41,49,9,1,8193,(some 16384),128491,[row148],.excluded⟩
private theorem check1213 : cell1213.check := by decide +kernel

private def cell1212 : Row :=
  ⟨41,49,9,1,16385,(some 32768),128491,[row149],.excluded⟩
private theorem check1212 : cell1212.check := by decide +kernel

private def cell1211 : Row :=
  ⟨41,49,9,1,32769,none,128491,[row150],.excluded⟩
private theorem check1211 : cell1211.check := by decide +kernel

theorem graph1 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 41 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 49)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 1)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 1 (Nat.sub_le_sub_left last 131071)

  by_cases in1231 : seedDegree N.poly ≤ 0
  · exact cell1231.proves check1231 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1231) phys
      (by change 128491 ≤ _; omega)

  by_cases in1230 : seedDegree N.poly ≤ 2
  · exact cell1230.proves check1230 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1230) phys
      (by change 128491 ≤ _; omega)

  by_cases in1229 : seedDegree N.poly ≤ 5
  · exact cell1229.proves check1229 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1229) phys
      (by change 128491 ≤ _; omega)

  by_cases in1228 : seedDegree N.poly ≤ 9
  · exact cell1228.proves check1228 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1228) phys
      (by change 128491 ≤ _; omega)

  by_cases in1227 : seedDegree N.poly ≤ 14
  · exact cell1227.proves check1227 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1227) phys
      (by change 128491 ≤ _; omega)

  by_cases in1226 : seedDegree N.poly ≤ 20
  · exact cell1226.proves check1226 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1226) phys
      (by change 128491 ≤ _; omega)

  by_cases in1225 : seedDegree N.poly ≤ 26
  · exact cell1225.proves check1225 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1225) phys
      (by change 128491 ≤ _; omega)

  by_cases in1224 : seedDegree N.poly ≤ 35
  · exact cell1224.proves check1224 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1224) phys
      (by change 128491 ≤ _; omega)

  by_cases in1223 : seedDegree N.poly ≤ 47
  · exact cell1223.proves check1223 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1223) phys
      (by change 128491 ≤ _; omega)

  by_cases in1222 : seedDegree N.poly ≤ 64
  · exact cell1222.proves check1222 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1222) phys
      (by change 128491 ≤ _; omega)

  by_cases in1221 : seedDegree N.poly ≤ 96
  · exact cell1221.proves check1221 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1221) phys
      (by change 128491 ≤ _; omega)

  by_cases in1220 : seedDegree N.poly ≤ 160
  · exact cell1220.proves check1220 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1220) phys
      (by change 128491 ≤ _; omega)

  by_cases in1219 : seedDegree N.poly ≤ 256
  · exact cell1219.proves check1219 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1219) phys
      (by change 128491 ≤ _; omega)

  by_cases in1218 : seedDegree N.poly ≤ 512
  · exact cell1218.proves check1218 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1218) phys
      (by change 128491 ≤ _; omega)

  by_cases in1217 : seedDegree N.poly ≤ 1024
  · exact cell1217.proves check1217 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1217) phys
      (by change 128491 ≤ _; omega)

  by_cases in1216 : seedDegree N.poly ≤ 2048
  · exact cell1216.proves check1216 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1216) phys
      (by change 128491 ≤ _; omega)

  by_cases in1215 : seedDegree N.poly ≤ 4096
  · exact cell1215.proves check1215 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1215) phys
      (by change 128491 ≤ _; omega)

  by_cases in1214 : seedDegree N.poly ≤ 8192
  · exact cell1214.proves check1214 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1214) phys
      (by change 128491 ≤ _; omega)

  by_cases in1213 : seedDegree N.poly ≤ 16384
  · exact cell1213.proves check1213 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1213) phys
      (by change 128491 ≤ _; omega)

  by_cases in1212 : seedDegree N.poly ≤ 32768
  · exact cell1212.proves check1212 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1212) phys
      (by change 128491 ≤ _; omega)

  exact cell1211.proves check1211 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1211]) phys
    (by change 128491 ≤ _; omega)

private def cell1253 : Row :=
  ⟨41,49,9,2,0,(some 0),256983,[],.ambient⟩
private theorem check1253 : cell1253.check := by decide +kernel

private def cell1252 : Row :=
  ⟨41,49,9,2,1,(some 2),256983,[],.surface⟩
private theorem check1252 : cell1252.check := by decide +kernel

private def cell1251 : Row :=
  ⟨41,49,9,2,3,(some 5),256983,[],.surface⟩
private theorem check1251 : cell1251.check := by decide +kernel

private def cell1250 : Row :=
  ⟨41,49,9,2,6,(some 9),256983,[],.surface⟩
private theorem check1250 : cell1250.check := by decide +kernel

private def cell1249 : Row :=
  ⟨41,49,9,2,10,(some 14),256983,[],.surface⟩
private theorem check1249 : cell1249.check := by decide +kernel

private def cell1248 : Row :=
  ⟨41,49,9,2,15,(some 20),256983,[],.surface⟩
private theorem check1248 : cell1248.check := by decide +kernel

private def cell1247 : Row :=
  ⟨41,49,9,2,21,(some 26),256983,[],.surface⟩
private theorem check1247 : cell1247.check := by decide +kernel

private def cell1246 : Row :=
  ⟨41,49,9,2,27,(some 35),256983,[row154],.surface⟩
private theorem check1246 : cell1246.check := by decide +kernel

private def cell1245 : Row :=
  ⟨41,49,9,2,36,(some 47),256983,[row158],.surface⟩
private theorem check1245 : cell1245.check := by decide +kernel

private def cell1244 : Row :=
  ⟨41,49,9,2,48,(some 56),256983,[row162],.surface⟩
private theorem check1244 : cell1244.check := by decide +kernel

private def cell1243 : Row :=
  ⟨41,49,9,2,57,(some 64),256983,[row165,reduced2],.marked⟩
private theorem check1243 : cell1243.check := by decide +kernel

private def cell1242 : Row :=
  ⟨41,49,9,2,65,(some 96),256983,[row168,row169],.marked⟩
private theorem check1242 : cell1242.check := by decide +kernel

private def cell1241 : Row :=
  ⟨41,49,9,2,97,(some 160),256983,[row171,row172],.excluded⟩
private theorem check1241 : cell1241.check := by decide +kernel

private def cell1240 : Row :=
  ⟨41,49,9,2,161,(some 256),256983,[row175],.excluded⟩
private theorem check1240 : cell1240.check := by decide +kernel

private def cell1239 : Row :=
  ⟨41,49,9,2,257,(some 512),256983,[row176,row177],.excluded⟩
private theorem check1239 : cell1239.check := by decide +kernel

private def cell1238 : Row :=
  ⟨41,49,9,2,513,(some 1024),256983,[row178],.excluded⟩
private theorem check1238 : cell1238.check := by decide +kernel

private def cell1237 : Row :=
  ⟨41,49,9,2,1025,(some 2048),256983,[row179,row180],.excluded⟩
private theorem check1237 : cell1237.check := by decide +kernel

private def cell1236 : Row :=
  ⟨41,49,9,2,2049,(some 4096),256983,[row181],.excluded⟩
private theorem check1236 : cell1236.check := by decide +kernel

private def cell1235 : Row :=
  ⟨41,49,9,2,4097,(some 8192),256983,[row182],.excluded⟩
private theorem check1235 : cell1235.check := by decide +kernel

private def cell1234 : Row :=
  ⟨41,49,9,2,8193,(some 16384),256983,[row183],.excluded⟩
private theorem check1234 : cell1234.check := by decide +kernel

private def cell1233 : Row :=
  ⟨41,49,9,2,16385,(some 32768),256983,[row184],.excluded⟩
private theorem check1233 : cell1233.check := by decide +kernel

private def cell1232 : Row :=
  ⟨41,49,9,2,32769,none,256983,[row185],.excluded⟩
private theorem check1232 : cell1232.check := by decide +kernel

theorem graph2 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 41 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 49)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 2)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 2 (Nat.sub_le_sub_left last 131071)

  by_cases in1253 : seedDegree N.poly ≤ 0
  · exact cell1253.proves check1253 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1253) phys
      (by change 256983 ≤ _; omega)

  by_cases in1252 : seedDegree N.poly ≤ 2
  · exact cell1252.proves check1252 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1252) phys
      (by change 256983 ≤ _; omega)

  by_cases in1251 : seedDegree N.poly ≤ 5
  · exact cell1251.proves check1251 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1251) phys
      (by change 256983 ≤ _; omega)

  by_cases in1250 : seedDegree N.poly ≤ 9
  · exact cell1250.proves check1250 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1250) phys
      (by change 256983 ≤ _; omega)

  by_cases in1249 : seedDegree N.poly ≤ 14
  · exact cell1249.proves check1249 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1249) phys
      (by change 256983 ≤ _; omega)

  by_cases in1248 : seedDegree N.poly ≤ 20
  · exact cell1248.proves check1248 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1248) phys
      (by change 256983 ≤ _; omega)

  by_cases in1247 : seedDegree N.poly ≤ 26
  · exact cell1247.proves check1247 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1247) phys
      (by change 256983 ≤ _; omega)

  by_cases in1246 : seedDegree N.poly ≤ 35
  · exact cell1246.proves check1246 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1246) phys
      (by change 256983 ≤ _; omega)

  by_cases in1245 : seedDegree N.poly ≤ 47
  · exact cell1245.proves check1245 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1245) phys
      (by change 256983 ≤ _; omega)

  by_cases in1244 : seedDegree N.poly ≤ 56
  · exact cell1244.proves check1244 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 56 = some v at eq; exact (Option.some.inj eq) ▸ in1244) phys
      (by change 256983 ≤ _; omega)

  by_cases in1243 : seedDegree N.poly ≤ 64
  · exact cell1243.proves check1243 F crt P first last pr lower upper N gp degree ctrl
      (by change 57 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1243) phys
      (by change 256983 ≤ _; omega)

  by_cases in1242 : seedDegree N.poly ≤ 96
  · exact cell1242.proves check1242 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1242) phys
      (by change 256983 ≤ _; omega)

  by_cases in1241 : seedDegree N.poly ≤ 160
  · exact cell1241.proves check1241 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1241) phys
      (by change 256983 ≤ _; omega)

  by_cases in1240 : seedDegree N.poly ≤ 256
  · exact cell1240.proves check1240 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1240) phys
      (by change 256983 ≤ _; omega)

  by_cases in1239 : seedDegree N.poly ≤ 512
  · exact cell1239.proves check1239 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1239) phys
      (by change 256983 ≤ _; omega)

  by_cases in1238 : seedDegree N.poly ≤ 1024
  · exact cell1238.proves check1238 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1238) phys
      (by change 256983 ≤ _; omega)

  by_cases in1237 : seedDegree N.poly ≤ 2048
  · exact cell1237.proves check1237 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1237) phys
      (by change 256983 ≤ _; omega)

  by_cases in1236 : seedDegree N.poly ≤ 4096
  · exact cell1236.proves check1236 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1236) phys
      (by change 256983 ≤ _; omega)

  by_cases in1235 : seedDegree N.poly ≤ 8192
  · exact cell1235.proves check1235 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1235) phys
      (by change 256983 ≤ _; omega)

  by_cases in1234 : seedDegree N.poly ≤ 16384
  · exact cell1234.proves check1234 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1234) phys
      (by change 256983 ≤ _; omega)

  by_cases in1233 : seedDegree N.poly ≤ 32768
  · exact cell1233.proves check1233 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1233) phys
      (by change 256983 ≤ _; omega)

  exact cell1232.proves check1232 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1232]) phys
    (by change 256983 ≤ _; omega)

private def cell1279 : Row :=
  ⟨41,49,9,3,0,(some 0),385475,[],.ambient⟩
private theorem check1279 : cell1279.check := by decide +kernel

private def cell1278 : Row :=
  ⟨41,49,9,3,1,(some 2),385475,[],.surface⟩
private theorem check1278 : cell1278.check := by decide +kernel

private def cell1277 : Row :=
  ⟨41,49,9,3,3,(some 5),385475,[],.surface⟩
private theorem check1277 : cell1277.check := by decide +kernel

private def cell1276 : Row :=
  ⟨41,49,9,3,6,(some 9),385475,[],.surface⟩
private theorem check1276 : cell1276.check := by decide +kernel

private def cell1275 : Row :=
  ⟨41,49,9,3,10,(some 14),385475,[],.surface⟩
private theorem check1275 : cell1275.check := by decide +kernel

private def cell1274 : Row :=
  ⟨41,49,9,3,15,(some 16),385475,[row187],.surface⟩
private theorem check1274 : cell1274.check := by decide +kernel

private def cell1273 : Row :=
  ⟨41,49,9,3,17,(some 17),385475,[row188],.surface⟩
private theorem check1273 : cell1273.check := by decide +kernel

private def cell1272 : Row :=
  ⟨41,49,9,3,18,(some 20),385475,[row189],.surface⟩
private theorem check1272 : cell1272.check := by decide +kernel

private def cell1271 : Row :=
  ⟨41,49,9,3,21,(some 23),385475,[row190],.surface⟩
private theorem check1271 : cell1271.check := by decide +kernel

private def cell1270 : Row :=
  ⟨41,49,9,3,24,(some 26),385475,[row191],.surface⟩
private theorem check1270 : cell1270.check := by decide +kernel

private def cell1269 : Row :=
  ⟨41,49,9,3,27,(some 31),385475,[row192],.surface⟩
private theorem check1269 : cell1269.check := by decide +kernel

private def cell1268 : Row :=
  ⟨41,49,9,3,32,(some 35),385475,[row193],.surface⟩
private theorem check1268 : cell1268.check := by decide +kernel

private def cell1267 : Row :=
  ⟨41,49,9,3,36,(some 41),385475,[row194],.surface⟩
private theorem check1267 : cell1267.check := by decide +kernel

private def cell1266 : Row :=
  ⟨41,49,9,3,42,(some 47),385475,[row195],.surface⟩
private theorem check1266 : cell1266.check := by decide +kernel

private def cell1265 : Row :=
  ⟨41,49,9,3,48,(some 64),385475,[row196,reduced3],.marked⟩
private theorem check1265 : cell1265.check := by decide +kernel

private def cell1264 : Row :=
  ⟨41,49,9,3,65,(some 96),385475,[row197,row198],.marked⟩
private theorem check1264 : cell1264.check := by decide +kernel

private def cell1263 : Row :=
  ⟨41,49,9,3,97,(some 160),385475,[row199,row200],.excluded⟩
private theorem check1263 : cell1263.check := by decide +kernel

private def cell1262 : Row :=
  ⟨41,49,9,3,161,(some 256),385475,[row201],.excluded⟩
private theorem check1262 : cell1262.check := by decide +kernel

private def cell1261 : Row :=
  ⟨41,49,9,3,257,(some 512),385475,[row202,row203],.excluded⟩
private theorem check1261 : cell1261.check := by decide +kernel

private def cell1260 : Row :=
  ⟨41,49,9,3,513,(some 1024),385475,[row204],.excluded⟩
private theorem check1260 : cell1260.check := by decide +kernel

private def cell1259 : Row :=
  ⟨41,49,9,3,1025,(some 2048),385475,[row205,row206],.excluded⟩
private theorem check1259 : cell1259.check := by decide +kernel

private def cell1258 : Row :=
  ⟨41,49,9,3,2049,(some 4096),385475,[row207],.excluded⟩
private theorem check1258 : cell1258.check := by decide +kernel

private def cell1257 : Row :=
  ⟨41,49,9,3,4097,(some 8192),385475,[row208],.excluded⟩
private theorem check1257 : cell1257.check := by decide +kernel

private def cell1256 : Row :=
  ⟨41,49,9,3,8193,(some 16384),385475,[row209],.excluded⟩
private theorem check1256 : cell1256.check := by decide +kernel

private def cell1255 : Row :=
  ⟨41,49,9,3,16385,(some 32768),385475,[row210],.excluded⟩
private theorem check1255 : cell1255.check := by decide +kernel

private def cell1254 : Row :=
  ⟨41,49,9,3,32769,none,385475,[row211],.excluded⟩
private theorem check1254 : cell1254.check := by decide +kernel

theorem graph3 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 41 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 49)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 3)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 9)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 3 (Nat.sub_le_sub_left last 131071)

  by_cases in1279 : seedDegree N.poly ≤ 0
  · exact cell1279.proves check1279 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1279) phys
      (by change 385475 ≤ _; omega)

  by_cases in1278 : seedDegree N.poly ≤ 2
  · exact cell1278.proves check1278 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1278) phys
      (by change 385475 ≤ _; omega)

  by_cases in1277 : seedDegree N.poly ≤ 5
  · exact cell1277.proves check1277 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1277) phys
      (by change 385475 ≤ _; omega)

  by_cases in1276 : seedDegree N.poly ≤ 9
  · exact cell1276.proves check1276 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1276) phys
      (by change 385475 ≤ _; omega)

  by_cases in1275 : seedDegree N.poly ≤ 14
  · exact cell1275.proves check1275 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1275) phys
      (by change 385475 ≤ _; omega)

  by_cases in1274 : seedDegree N.poly ≤ 16
  · exact cell1274.proves check1274 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16 = some v at eq; exact (Option.some.inj eq) ▸ in1274) phys
      (by change 385475 ≤ _; omega)

  by_cases in1273 : seedDegree N.poly ≤ 17
  · exact cell1273.proves check1273 F crt P first last pr lower upper N gp degree ctrl
      (by change 17 ≤ seedDegree N.poly; omega) (by intro v eq; change some 17 = some v at eq; exact (Option.some.inj eq) ▸ in1273) phys
      (by change 385475 ≤ _; omega)

  by_cases in1272 : seedDegree N.poly ≤ 20
  · exact cell1272.proves check1272 F crt P first last pr lower upper N gp degree ctrl
      (by change 18 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1272) phys
      (by change 385475 ≤ _; omega)

  by_cases in1271 : seedDegree N.poly ≤ 23
  · exact cell1271.proves check1271 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 23 = some v at eq; exact (Option.some.inj eq) ▸ in1271) phys
      (by change 385475 ≤ _; omega)

  by_cases in1270 : seedDegree N.poly ≤ 26
  · exact cell1270.proves check1270 F crt P first last pr lower upper N gp degree ctrl
      (by change 24 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1270) phys
      (by change 385475 ≤ _; omega)

  by_cases in1269 : seedDegree N.poly ≤ 31
  · exact cell1269.proves check1269 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 31 = some v at eq; exact (Option.some.inj eq) ▸ in1269) phys
      (by change 385475 ≤ _; omega)

  by_cases in1268 : seedDegree N.poly ≤ 35
  · exact cell1268.proves check1268 F crt P first last pr lower upper N gp degree ctrl
      (by change 32 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1268) phys
      (by change 385475 ≤ _; omega)

  by_cases in1267 : seedDegree N.poly ≤ 41
  · exact cell1267.proves check1267 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 41 = some v at eq; exact (Option.some.inj eq) ▸ in1267) phys
      (by change 385475 ≤ _; omega)

  by_cases in1266 : seedDegree N.poly ≤ 47
  · exact cell1266.proves check1266 F crt P first last pr lower upper N gp degree ctrl
      (by change 42 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1266) phys
      (by change 385475 ≤ _; omega)

  by_cases in1265 : seedDegree N.poly ≤ 64
  · exact cell1265.proves check1265 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1265) phys
      (by change 385475 ≤ _; omega)

  by_cases in1264 : seedDegree N.poly ≤ 96
  · exact cell1264.proves check1264 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1264) phys
      (by change 385475 ≤ _; omega)

  by_cases in1263 : seedDegree N.poly ≤ 160
  · exact cell1263.proves check1263 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1263) phys
      (by change 385475 ≤ _; omega)

  by_cases in1262 : seedDegree N.poly ≤ 256
  · exact cell1262.proves check1262 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1262) phys
      (by change 385475 ≤ _; omega)

  by_cases in1261 : seedDegree N.poly ≤ 512
  · exact cell1261.proves check1261 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1261) phys
      (by change 385475 ≤ _; omega)

  by_cases in1260 : seedDegree N.poly ≤ 1024
  · exact cell1260.proves check1260 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1260) phys
      (by change 385475 ≤ _; omega)

  by_cases in1259 : seedDegree N.poly ≤ 2048
  · exact cell1259.proves check1259 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1259) phys
      (by change 385475 ≤ _; omega)

  by_cases in1258 : seedDegree N.poly ≤ 4096
  · exact cell1258.proves check1258 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1258) phys
      (by change 385475 ≤ _; omega)

  by_cases in1257 : seedDegree N.poly ≤ 8192
  · exact cell1257.proves check1257 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1257) phys
      (by change 385475 ≤ _; omega)

  by_cases in1256 : seedDegree N.poly ≤ 16384
  · exact cell1256.proves check1256 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1256) phys
      (by change 385475 ≤ _; omega)

  by_cases in1255 : seedDegree N.poly ≤ 32768
  · exact cell1255.proves check1255 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1255) phys
      (by change 385475 ≤ _; omega)

  exact cell1254.proves check1254 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1254]) phys
    (by change 385475 ≤ _; omega)

end Checkpoint.MidJoinStockBand5

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockBand6. -/
section PackedOriginalSource









set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockBand6

open MidJoinStockCell MidJoinStockRows
open Research6966
open K1 (K I)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField ProjectedProduct)
open K1_14_2_2_2_1 (seedDegree)
open MidJoinStockLedger (Packet)
open Finset Polynomial


private def cell1300 : Row :=
  ⟨50,63,10,1,0,(some 0),128491,[],.affine⟩
private theorem check1300 : cell1300.check := by decide +kernel

private def cell1299 : Row :=
  ⟨50,63,10,1,1,(some 2),128491,[],.affine⟩
private theorem check1299 : cell1299.check := by decide +kernel

private def cell1298 : Row :=
  ⟨50,63,10,1,3,(some 5),128491,[],.affine⟩
private theorem check1298 : cell1298.check := by decide +kernel

private def cell1297 : Row :=
  ⟨50,63,10,1,6,(some 9),128491,[],.affine⟩
private theorem check1297 : cell1297.check := by decide +kernel

private def cell1296 : Row :=
  ⟨50,63,10,1,10,(some 14),128491,[],.affine⟩
private theorem check1296 : cell1296.check := by decide +kernel

private def cell1295 : Row :=
  ⟨50,63,10,1,15,(some 20),128491,[],.affine⟩
private theorem check1295 : cell1295.check := by decide +kernel

private def cell1294 : Row :=
  ⟨50,63,10,1,21,(some 26),128491,[],.affine⟩
private theorem check1294 : cell1294.check := by decide +kernel

private def cell1293 : Row :=
  ⟨50,63,10,1,27,(some 35),128491,[],.affine⟩
private theorem check1293 : cell1293.check := by decide +kernel

private def cell1292 : Row :=
  ⟨50,63,10,1,36,(some 47),128491,[row136],.affine⟩
private theorem check1292 : cell1292.check := by decide +kernel

private def cell1291 : Row :=
  ⟨50,63,10,1,48,(some 64),128491,[row137,row138],.affine⟩
private theorem check1291 : cell1291.check := by decide +kernel

private def cell1290 : Row :=
  ⟨50,63,10,1,65,(some 96),128491,[row139],.excluded⟩
private theorem check1290 : cell1290.check := by decide +kernel

private def cell1289 : Row :=
  ⟨50,63,10,1,97,(some 160),128491,[row140],.excluded⟩
private theorem check1289 : cell1289.check := by decide +kernel

private def cell1288 : Row :=
  ⟨50,63,10,1,161,(some 256),128491,[row141],.excluded⟩
private theorem check1288 : cell1288.check := by decide +kernel

private def cell1287 : Row :=
  ⟨50,63,10,1,257,(some 512),128491,[row142],.excluded⟩
private theorem check1287 : cell1287.check := by decide +kernel

private def cell1286 : Row :=
  ⟨50,63,10,1,513,(some 1024),128491,[row143,row144],.excluded⟩
private theorem check1286 : cell1286.check := by decide +kernel

private def cell1285 : Row :=
  ⟨50,63,10,1,1025,(some 2048),128491,[row145],.excluded⟩
private theorem check1285 : cell1285.check := by decide +kernel

private def cell1284 : Row :=
  ⟨50,63,10,1,2049,(some 4096),128491,[row146],.excluded⟩
private theorem check1284 : cell1284.check := by decide +kernel

private def cell1283 : Row :=
  ⟨50,63,10,1,4097,(some 8192),128491,[row147],.excluded⟩
private theorem check1283 : cell1283.check := by decide +kernel

private def cell1282 : Row :=
  ⟨50,63,10,1,8193,(some 16384),128491,[row148],.excluded⟩
private theorem check1282 : cell1282.check := by decide +kernel

private def cell1281 : Row :=
  ⟨50,63,10,1,16385,(some 32768),128491,[row149],.excluded⟩
private theorem check1281 : cell1281.check := by decide +kernel

private def cell1280 : Row :=
  ⟨50,63,10,1,32769,none,128491,[row150],.excluded⟩
private theorem check1280 : cell1280.check := by decide +kernel

theorem graph1 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 50 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 63)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 1)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 10)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 1 (Nat.sub_le_sub_left last 131071)

  by_cases in1300 : seedDegree N.poly ≤ 0
  · exact cell1300.proves check1300 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1300) phys
      (by change 128491 ≤ _; omega)

  by_cases in1299 : seedDegree N.poly ≤ 2
  · exact cell1299.proves check1299 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1299) phys
      (by change 128491 ≤ _; omega)

  by_cases in1298 : seedDegree N.poly ≤ 5
  · exact cell1298.proves check1298 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1298) phys
      (by change 128491 ≤ _; omega)

  by_cases in1297 : seedDegree N.poly ≤ 9
  · exact cell1297.proves check1297 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1297) phys
      (by change 128491 ≤ _; omega)

  by_cases in1296 : seedDegree N.poly ≤ 14
  · exact cell1296.proves check1296 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1296) phys
      (by change 128491 ≤ _; omega)

  by_cases in1295 : seedDegree N.poly ≤ 20
  · exact cell1295.proves check1295 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1295) phys
      (by change 128491 ≤ _; omega)

  by_cases in1294 : seedDegree N.poly ≤ 26
  · exact cell1294.proves check1294 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1294) phys
      (by change 128491 ≤ _; omega)

  by_cases in1293 : seedDegree N.poly ≤ 35
  · exact cell1293.proves check1293 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1293) phys
      (by change 128491 ≤ _; omega)

  by_cases in1292 : seedDegree N.poly ≤ 47
  · exact cell1292.proves check1292 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1292) phys
      (by change 128491 ≤ _; omega)

  by_cases in1291 : seedDegree N.poly ≤ 64
  · exact cell1291.proves check1291 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1291) phys
      (by change 128491 ≤ _; omega)

  by_cases in1290 : seedDegree N.poly ≤ 96
  · exact cell1290.proves check1290 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1290) phys
      (by change 128491 ≤ _; omega)

  by_cases in1289 : seedDegree N.poly ≤ 160
  · exact cell1289.proves check1289 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1289) phys
      (by change 128491 ≤ _; omega)

  by_cases in1288 : seedDegree N.poly ≤ 256
  · exact cell1288.proves check1288 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1288) phys
      (by change 128491 ≤ _; omega)

  by_cases in1287 : seedDegree N.poly ≤ 512
  · exact cell1287.proves check1287 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1287) phys
      (by change 128491 ≤ _; omega)

  by_cases in1286 : seedDegree N.poly ≤ 1024
  · exact cell1286.proves check1286 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1286) phys
      (by change 128491 ≤ _; omega)

  by_cases in1285 : seedDegree N.poly ≤ 2048
  · exact cell1285.proves check1285 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1285) phys
      (by change 128491 ≤ _; omega)

  by_cases in1284 : seedDegree N.poly ≤ 4096
  · exact cell1284.proves check1284 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1284) phys
      (by change 128491 ≤ _; omega)

  by_cases in1283 : seedDegree N.poly ≤ 8192
  · exact cell1283.proves check1283 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1283) phys
      (by change 128491 ≤ _; omega)

  by_cases in1282 : seedDegree N.poly ≤ 16384
  · exact cell1282.proves check1282 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1282) phys
      (by change 128491 ≤ _; omega)

  by_cases in1281 : seedDegree N.poly ≤ 32768
  · exact cell1281.proves check1281 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1281) phys
      (by change 128491 ≤ _; omega)

  exact cell1280.proves check1280 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1280]) phys
    (by change 128491 ≤ _; omega)

private def cell1322 : Row :=
  ⟨50,63,10,2,0,(some 0),256983,[],.ambient⟩
private theorem check1322 : cell1322.check := by decide +kernel

private def cell1321 : Row :=
  ⟨50,63,10,2,1,(some 2),256983,[],.surface⟩
private theorem check1321 : cell1321.check := by decide +kernel

private def cell1320 : Row :=
  ⟨50,63,10,2,3,(some 5),256983,[],.surface⟩
private theorem check1320 : cell1320.check := by decide +kernel

private def cell1319 : Row :=
  ⟨50,63,10,2,6,(some 9),256983,[],.surface⟩
private theorem check1319 : cell1319.check := by decide +kernel

private def cell1318 : Row :=
  ⟨50,63,10,2,10,(some 14),256983,[],.surface⟩
private theorem check1318 : cell1318.check := by decide +kernel

private def cell1317 : Row :=
  ⟨50,63,10,2,15,(some 20),256983,[],.surface⟩
private theorem check1317 : cell1317.check := by decide +kernel

private def cell1316 : Row :=
  ⟨50,63,10,2,21,(some 26),256983,[],.surface⟩
private theorem check1316 : cell1316.check := by decide +kernel

private def cell1315 : Row :=
  ⟨50,63,10,2,27,(some 35),256983,[row154],.surface⟩
private theorem check1315 : cell1315.check := by decide +kernel

private def cell1314 : Row :=
  ⟨50,63,10,2,36,(some 47),256983,[row158],.surface⟩
private theorem check1314 : cell1314.check := by decide +kernel

private def cell1313 : Row :=
  ⟨50,63,10,2,48,(some 56),256983,[row161,row162],.surface⟩
private theorem check1313 : cell1313.check := by decide +kernel

private def cell1312 : Row :=
  ⟨50,63,10,2,57,(some 64),256983,[row164,row165,reduced2],.marked⟩
private theorem check1312 : cell1312.check := by decide +kernel

private def cell1311 : Row :=
  ⟨50,63,10,2,65,(some 96),256983,[row168,row169],.excluded⟩
private theorem check1311 : cell1311.check := by decide +kernel

private def cell1310 : Row :=
  ⟨50,63,10,2,97,(some 160),256983,[row171,row172],.excluded⟩
private theorem check1310 : cell1310.check := by decide +kernel

private def cell1309 : Row :=
  ⟨50,63,10,2,161,(some 256),256983,[row175],.excluded⟩
private theorem check1309 : cell1309.check := by decide +kernel

private def cell1308 : Row :=
  ⟨50,63,10,2,257,(some 512),256983,[row176,row177],.excluded⟩
private theorem check1308 : cell1308.check := by decide +kernel

private def cell1307 : Row :=
  ⟨50,63,10,2,513,(some 1024),256983,[row178],.excluded⟩
private theorem check1307 : cell1307.check := by decide +kernel

private def cell1306 : Row :=
  ⟨50,63,10,2,1025,(some 2048),256983,[row179,row180],.excluded⟩
private theorem check1306 : cell1306.check := by decide +kernel

private def cell1305 : Row :=
  ⟨50,63,10,2,2049,(some 4096),256983,[row181],.excluded⟩
private theorem check1305 : cell1305.check := by decide +kernel

private def cell1304 : Row :=
  ⟨50,63,10,2,4097,(some 8192),256983,[row182],.excluded⟩
private theorem check1304 : cell1304.check := by decide +kernel

private def cell1303 : Row :=
  ⟨50,63,10,2,8193,(some 16384),256983,[row183],.excluded⟩
private theorem check1303 : cell1303.check := by decide +kernel

private def cell1302 : Row :=
  ⟨50,63,10,2,16385,(some 32768),256983,[row184],.excluded⟩
private theorem check1302 : cell1302.check := by decide +kernel

private def cell1301 : Row :=
  ⟨50,63,10,2,32769,none,256983,[row185],.excluded⟩
private theorem check1301 : cell1301.check := by decide +kernel

theorem graph2 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 50 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 63)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 2)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 10)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 2 (Nat.sub_le_sub_left last 131071)

  by_cases in1322 : seedDegree N.poly ≤ 0
  · exact cell1322.proves check1322 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1322) phys
      (by change 256983 ≤ _; omega)

  by_cases in1321 : seedDegree N.poly ≤ 2
  · exact cell1321.proves check1321 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1321) phys
      (by change 256983 ≤ _; omega)

  by_cases in1320 : seedDegree N.poly ≤ 5
  · exact cell1320.proves check1320 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1320) phys
      (by change 256983 ≤ _; omega)

  by_cases in1319 : seedDegree N.poly ≤ 9
  · exact cell1319.proves check1319 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1319) phys
      (by change 256983 ≤ _; omega)

  by_cases in1318 : seedDegree N.poly ≤ 14
  · exact cell1318.proves check1318 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1318) phys
      (by change 256983 ≤ _; omega)

  by_cases in1317 : seedDegree N.poly ≤ 20
  · exact cell1317.proves check1317 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1317) phys
      (by change 256983 ≤ _; omega)

  by_cases in1316 : seedDegree N.poly ≤ 26
  · exact cell1316.proves check1316 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1316) phys
      (by change 256983 ≤ _; omega)

  by_cases in1315 : seedDegree N.poly ≤ 35
  · exact cell1315.proves check1315 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1315) phys
      (by change 256983 ≤ _; omega)

  by_cases in1314 : seedDegree N.poly ≤ 47
  · exact cell1314.proves check1314 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1314) phys
      (by change 256983 ≤ _; omega)

  by_cases in1313 : seedDegree N.poly ≤ 56
  · exact cell1313.proves check1313 F crt P first last pr lower upper N gp degree ctrl
      (by change 48 ≤ seedDegree N.poly; omega) (by intro v eq; change some 56 = some v at eq; exact (Option.some.inj eq) ▸ in1313) phys
      (by change 256983 ≤ _; omega)

  by_cases in1312 : seedDegree N.poly ≤ 64
  · exact cell1312.proves check1312 F crt P first last pr lower upper N gp degree ctrl
      (by change 57 ≤ seedDegree N.poly; omega) (by intro v eq; change some 64 = some v at eq; exact (Option.some.inj eq) ▸ in1312) phys
      (by change 256983 ≤ _; omega)

  by_cases in1311 : seedDegree N.poly ≤ 96
  · exact cell1311.proves check1311 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1311) phys
      (by change 256983 ≤ _; omega)

  by_cases in1310 : seedDegree N.poly ≤ 160
  · exact cell1310.proves check1310 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1310) phys
      (by change 256983 ≤ _; omega)

  by_cases in1309 : seedDegree N.poly ≤ 256
  · exact cell1309.proves check1309 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1309) phys
      (by change 256983 ≤ _; omega)

  by_cases in1308 : seedDegree N.poly ≤ 512
  · exact cell1308.proves check1308 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1308) phys
      (by change 256983 ≤ _; omega)

  by_cases in1307 : seedDegree N.poly ≤ 1024
  · exact cell1307.proves check1307 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1307) phys
      (by change 256983 ≤ _; omega)

  by_cases in1306 : seedDegree N.poly ≤ 2048
  · exact cell1306.proves check1306 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1306) phys
      (by change 256983 ≤ _; omega)

  by_cases in1305 : seedDegree N.poly ≤ 4096
  · exact cell1305.proves check1305 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1305) phys
      (by change 256983 ≤ _; omega)

  by_cases in1304 : seedDegree N.poly ≤ 8192
  · exact cell1304.proves check1304 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1304) phys
      (by change 256983 ≤ _; omega)

  by_cases in1303 : seedDegree N.poly ≤ 16384
  · exact cell1303.proves check1303 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1303) phys
      (by change 256983 ≤ _; omega)

  by_cases in1302 : seedDegree N.poly ≤ 32768
  · exact cell1302.proves check1302 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1302) phys
      (by change 256983 ≤ _; omega)

  exact cell1301.proves check1301 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1301]) phys
    (by change 256983 ≤ _; omega)

private def cell1346 : Row :=
  ⟨50,63,10,3,0,(some 0),385475,[],.ambient⟩
private theorem check1346 : cell1346.check := by decide +kernel

private def cell1345 : Row :=
  ⟨50,63,10,3,1,(some 2),385475,[],.surface⟩
private theorem check1345 : cell1345.check := by decide +kernel

private def cell1344 : Row :=
  ⟨50,63,10,3,3,(some 5),385475,[],.surface⟩
private theorem check1344 : cell1344.check := by decide +kernel

private def cell1343 : Row :=
  ⟨50,63,10,3,6,(some 9),385475,[],.surface⟩
private theorem check1343 : cell1343.check := by decide +kernel

private def cell1342 : Row :=
  ⟨50,63,10,3,10,(some 14),385475,[],.surface⟩
private theorem check1342 : cell1342.check := by decide +kernel

private def cell1341 : Row :=
  ⟨50,63,10,3,15,(some 17),385475,[row187],.surface⟩
private theorem check1341 : cell1341.check := by decide +kernel

private def cell1340 : Row :=
  ⟨50,63,10,3,18,(some 20),385475,[row189],.surface⟩
private theorem check1340 : cell1340.check := by decide +kernel

private def cell1339 : Row :=
  ⟨50,63,10,3,21,(some 23),385475,[row190],.surface⟩
private theorem check1339 : cell1339.check := by decide +kernel

private def cell1338 : Row :=
  ⟨50,63,10,3,24,(some 26),385475,[row191],.surface⟩
private theorem check1338 : cell1338.check := by decide +kernel

private def cell1337 : Row :=
  ⟨50,63,10,3,27,(some 31),385475,[row192],.surface⟩
private theorem check1337 : cell1337.check := by decide +kernel

private def cell1336 : Row :=
  ⟨50,63,10,3,32,(some 35),385475,[row193],.surface⟩
private theorem check1336 : cell1336.check := by decide +kernel

private def cell1335 : Row :=
  ⟨50,63,10,3,36,(some 41),385475,[row194],.surface⟩
private theorem check1335 : cell1335.check := by decide +kernel

private def cell1334 : Row :=
  ⟨50,63,10,3,42,(some 47),385475,[row195],.surface⟩
private theorem check1334 : cell1334.check := by decide +kernel

private def cell1333 : Row :=
  ⟨50,63,10,3,65,(some 96),385475,[row197,row198],.marked⟩
private theorem check1333 : cell1333.check := by decide +kernel

private def cell1332 : Row :=
  ⟨50,63,10,3,97,(some 160),385475,[row199,row200],.excluded⟩
private theorem check1332 : cell1332.check := by decide +kernel

private def cell1331 : Row :=
  ⟨50,63,10,3,161,(some 256),385475,[row201],.excluded⟩
private theorem check1331 : cell1331.check := by decide +kernel

private def cell1330 : Row :=
  ⟨50,63,10,3,257,(some 512),385475,[row202,row203],.excluded⟩
private theorem check1330 : cell1330.check := by decide +kernel

private def cell1329 : Row :=
  ⟨50,63,10,3,513,(some 1024),385475,[row204],.excluded⟩
private theorem check1329 : cell1329.check := by decide +kernel

private def cell1328 : Row :=
  ⟨50,63,10,3,1025,(some 2048),385475,[row205,row206],.excluded⟩
private theorem check1328 : cell1328.check := by decide +kernel

private def cell1327 : Row :=
  ⟨50,63,10,3,2049,(some 4096),385475,[row207],.excluded⟩
private theorem check1327 : cell1327.check := by decide +kernel

private def cell1326 : Row :=
  ⟨50,63,10,3,4097,(some 8192),385475,[row208],.excluded⟩
private theorem check1326 : cell1326.check := by decide +kernel

private def cell1325 : Row :=
  ⟨50,63,10,3,8193,(some 16384),385475,[row209],.excluded⟩
private theorem check1325 : cell1325.check := by decide +kernel

private def cell1324 : Row :=
  ⟨50,63,10,3,16385,(some 32768),385475,[row210],.excluded⟩
private theorem check1324 : cell1324.check := by decide +kernel

private def cell1323 : Row :=
  ⟨50,63,10,3,32769,none,385475,[row211],.excluded⟩
private theorem check1323 : cell1323.check := by decide +kernel

theorem graph3 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 50 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 63)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 3)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 10)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 3 (Nat.sub_le_sub_left last 131071)

  by_cases in1346 : seedDegree N.poly ≤ 0
  · exact cell1346.proves check1346 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1346) phys
      (by change 385475 ≤ _; omega)

  by_cases in1345 : seedDegree N.poly ≤ 2
  · exact cell1345.proves check1345 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2 = some v at eq; exact (Option.some.inj eq) ▸ in1345) phys
      (by change 385475 ≤ _; omega)

  by_cases in1344 : seedDegree N.poly ≤ 5
  · exact cell1344.proves check1344 F crt P first last pr lower upper N gp degree ctrl
      (by change 3 ≤ seedDegree N.poly; omega) (by intro v eq; change some 5 = some v at eq; exact (Option.some.inj eq) ▸ in1344) phys
      (by change 385475 ≤ _; omega)

  by_cases in1343 : seedDegree N.poly ≤ 9
  · exact cell1343.proves check1343 F crt P first last pr lower upper N gp degree ctrl
      (by change 6 ≤ seedDegree N.poly; omega) (by intro v eq; change some 9 = some v at eq; exact (Option.some.inj eq) ▸ in1343) phys
      (by change 385475 ≤ _; omega)

  by_cases in1342 : seedDegree N.poly ≤ 14
  · exact cell1342.proves check1342 F crt P first last pr lower upper N gp degree ctrl
      (by change 10 ≤ seedDegree N.poly; omega) (by intro v eq; change some 14 = some v at eq; exact (Option.some.inj eq) ▸ in1342) phys
      (by change 385475 ≤ _; omega)

  by_cases in1341 : seedDegree N.poly ≤ 17
  · exact cell1341.proves check1341 F crt P first last pr lower upper N gp degree ctrl
      (by change 15 ≤ seedDegree N.poly; omega) (by intro v eq; change some 17 = some v at eq; exact (Option.some.inj eq) ▸ in1341) phys
      (by change 385475 ≤ _; omega)

  by_cases in1340 : seedDegree N.poly ≤ 20
  · exact cell1340.proves check1340 F crt P first last pr lower upper N gp degree ctrl
      (by change 18 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1340) phys
      (by change 385475 ≤ _; omega)

  by_cases in1339 : seedDegree N.poly ≤ 23
  · exact cell1339.proves check1339 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 23 = some v at eq; exact (Option.some.inj eq) ▸ in1339) phys
      (by change 385475 ≤ _; omega)

  by_cases in1338 : seedDegree N.poly ≤ 26
  · exact cell1338.proves check1338 F crt P first last pr lower upper N gp degree ctrl
      (by change 24 ≤ seedDegree N.poly; omega) (by intro v eq; change some 26 = some v at eq; exact (Option.some.inj eq) ▸ in1338) phys
      (by change 385475 ≤ _; omega)

  by_cases in1337 : seedDegree N.poly ≤ 31
  · exact cell1337.proves check1337 F crt P first last pr lower upper N gp degree ctrl
      (by change 27 ≤ seedDegree N.poly; omega) (by intro v eq; change some 31 = some v at eq; exact (Option.some.inj eq) ▸ in1337) phys
      (by change 385475 ≤ _; omega)

  by_cases in1336 : seedDegree N.poly ≤ 35
  · exact cell1336.proves check1336 F crt P first last pr lower upper N gp degree ctrl
      (by change 32 ≤ seedDegree N.poly; omega) (by intro v eq; change some 35 = some v at eq; exact (Option.some.inj eq) ▸ in1336) phys
      (by change 385475 ≤ _; omega)

  by_cases in1335 : seedDegree N.poly ≤ 41
  · exact cell1335.proves check1335 F crt P first last pr lower upper N gp degree ctrl
      (by change 36 ≤ seedDegree N.poly; omega) (by intro v eq; change some 41 = some v at eq; exact (Option.some.inj eq) ▸ in1335) phys
      (by change 385475 ≤ _; omega)

  by_cases in1334 : seedDegree N.poly ≤ 47
  · exact cell1334.proves check1334 F crt P first last pr lower upper N gp degree ctrl
      (by change 42 ≤ seedDegree N.poly; omega) (by intro v eq; change some 47 = some v at eq; exact (Option.some.inj eq) ▸ in1334) phys
      (by change 385475 ≤ _; omega)

  by_cases in31 : seedDegree N.poly ≤ 64
  · exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered31
      (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
      P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

  by_cases in1333 : seedDegree N.poly ≤ 96
  · exact cell1333.proves check1333 F crt P first last pr lower upper N gp degree ctrl
      (by change 65 ≤ seedDegree N.poly; omega) (by intro v eq; change some 96 = some v at eq; exact (Option.some.inj eq) ▸ in1333) phys
      (by change 385475 ≤ _; omega)

  by_cases in1332 : seedDegree N.poly ≤ 160
  · exact cell1332.proves check1332 F crt P first last pr lower upper N gp degree ctrl
      (by change 97 ≤ seedDegree N.poly; omega) (by intro v eq; change some 160 = some v at eq; exact (Option.some.inj eq) ▸ in1332) phys
      (by change 385475 ≤ _; omega)

  by_cases in1331 : seedDegree N.poly ≤ 256
  · exact cell1331.proves check1331 F crt P first last pr lower upper N gp degree ctrl
      (by change 161 ≤ seedDegree N.poly; omega) (by intro v eq; change some 256 = some v at eq; exact (Option.some.inj eq) ▸ in1331) phys
      (by change 385475 ≤ _; omega)

  by_cases in1330 : seedDegree N.poly ≤ 512
  · exact cell1330.proves check1330 F crt P first last pr lower upper N gp degree ctrl
      (by change 257 ≤ seedDegree N.poly; omega) (by intro v eq; change some 512 = some v at eq; exact (Option.some.inj eq) ▸ in1330) phys
      (by change 385475 ≤ _; omega)

  by_cases in1329 : seedDegree N.poly ≤ 1024
  · exact cell1329.proves check1329 F crt P first last pr lower upper N gp degree ctrl
      (by change 513 ≤ seedDegree N.poly; omega) (by intro v eq; change some 1024 = some v at eq; exact (Option.some.inj eq) ▸ in1329) phys
      (by change 385475 ≤ _; omega)

  by_cases in1328 : seedDegree N.poly ≤ 2048
  · exact cell1328.proves check1328 F crt P first last pr lower upper N gp degree ctrl
      (by change 1025 ≤ seedDegree N.poly; omega) (by intro v eq; change some 2048 = some v at eq; exact (Option.some.inj eq) ▸ in1328) phys
      (by change 385475 ≤ _; omega)

  by_cases in1327 : seedDegree N.poly ≤ 4096
  · exact cell1327.proves check1327 F crt P first last pr lower upper N gp degree ctrl
      (by change 2049 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4096 = some v at eq; exact (Option.some.inj eq) ▸ in1327) phys
      (by change 385475 ≤ _; omega)

  by_cases in1326 : seedDegree N.poly ≤ 8192
  · exact cell1326.proves check1326 F crt P first last pr lower upper N gp degree ctrl
      (by change 4097 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8192 = some v at eq; exact (Option.some.inj eq) ▸ in1326) phys
      (by change 385475 ≤ _; omega)

  by_cases in1325 : seedDegree N.poly ≤ 16384
  · exact cell1325.proves check1325 F crt P first last pr lower upper N gp degree ctrl
      (by change 8193 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16384 = some v at eq; exact (Option.some.inj eq) ▸ in1325) phys
      (by change 385475 ≤ _; omega)

  by_cases in1324 : seedDegree N.poly ≤ 32768
  · exact cell1324.proves check1324 F crt P first last pr lower upper N gp degree ctrl
      (by change 16385 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32768 = some v at eq; exact (Option.some.inj eq) ▸ in1324) phys
      (by change 385475 ≤ _; omega)

  exact cell1323.proves check1323 F crt P first last pr lower upper N gp degree ctrl
    (by change 32769 ≤ seedDegree N.poly; omega) (by simp [cell1323]) phys
    (by change 385475 ≤ _; omega)

end Checkpoint.MidJoinStockBand6

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockBand7. -/
section PackedOriginalSource









set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockBand7

open MidJoinStockCell MidJoinStockRows
open Research6966
open K1 (K I)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField ProjectedProduct)
open K1_14_2_2_2_1 (seedDegree)
open MidJoinStockLedger (Packet)
open Finset Polynomial


private def cell1347 : Row :=
  ⟨64,342,12,1,0,(some 168),128491,[],.affine⟩
private theorem check1347 : cell1347.check := by decide +kernel

theorem graph1 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 64 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 342)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 1)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 12)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 1 (Nat.sub_le_sub_left last 131071)

  by_cases in1347 : seedDegree N.poly ≤ 168
  · exact cell1347.proves check1347 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 168 = some v at eq; exact (Option.some.inj eq) ▸ in1347) phys
      (by change 128491 ≤ _; omega)

  exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered32
    (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
    P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

private def cell1348 : Row :=
  ⟨64,342,12,2,0,(some 0),256983,[],.ambient⟩
private theorem check1348 : cell1348.check := by decide +kernel

private def cell1349 : Row :=
  ⟨64,342,12,2,1,(some 4),256983,[],.surface⟩
private theorem check1349 : cell1349.check := by decide +kernel

private def cell1350 : Row :=
  ⟨64,342,12,2,5,(some 8),256983,[],.surface⟩
private theorem check1350 : cell1350.check := by decide +kernel

private def cell1351 : Row :=
  ⟨64,342,12,2,9,(some 12),256983,[],.surface⟩
private theorem check1351 : cell1351.check := by decide +kernel

private def cell1352 : Row :=
  ⟨64,342,12,2,13,(some 16),256983,[],.surface⟩
private theorem check1352 : cell1352.check := by decide +kernel

private def cell1353 : Row :=
  ⟨64,342,12,2,17,(some 20),256983,[],.surface⟩
private theorem check1353 : cell1353.check := by decide +kernel

private def cell1354 : Row :=
  ⟨64,342,12,2,21,(some 24),256983,[],.surface⟩
private theorem check1354 : cell1354.check := by decide +kernel

private def cell1355 : Row :=
  ⟨64,342,12,2,25,(some 28),256983,[row151,row152],.surface⟩
private theorem check1355 : cell1355.check := by decide +kernel

private def cell1356 : Row :=
  ⟨64,342,12,2,29,(some 32),256983,[row155],.surface⟩
private theorem check1356 : cell1356.check := by decide +kernel

private def cell1357 : Row :=
  ⟨64,342,12,2,33,(some 40),256983,[row156,row157],.surface⟩
private theorem check1357 : cell1357.check := by decide +kernel

private def cell1358 : Row :=
  ⟨64,342,12,2,41,(some 50),256983,[row159,row160],.surface⟩
private theorem check1358 : cell1358.check := by decide +kernel

private def cell1359 : Row :=
  ⟨64,342,12,2,51,(some 60),256983,[row163],.surface⟩
private theorem check1359 : cell1359.check := by decide +kernel

private def cell1360 : Row :=
  ⟨64,342,12,2,61,(some 80),256983,[row166,row167],.excluded⟩
private theorem check1360 : cell1360.check := by decide +kernel

private def cell1361 : Row :=
  ⟨64,342,12,2,81,(some 120),256983,[row170],.excluded⟩
private theorem check1361 : cell1361.check := by decide +kernel

private def cell1362 : Row :=
  ⟨64,342,12,2,121,(some 172),256983,[row173,row174],.excluded⟩
private theorem check1362 : cell1362.check := by decide +kernel

theorem graph2 {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579)
    (pr : ProjectedProduct P.parents P.projected) (live : P.parents.Nonempty)
    (lower : 64 ≤ P.projected.natDegree) (upper : P.projected.natDegree ≤ 342)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (degree : G.graphDegree = 2)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 12)
    (phys : HelperPhysicalModel.Model crt N.poly) :
    Γ.card ≤ target := by
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have baseline := Nat.mul_le_mul_right 2 (Nat.sub_le_sub_left last 131071)

  by_cases in1348 : seedDegree N.poly ≤ 0
  · exact cell1348.proves check1348 F crt P first last pr lower upper N gp degree ctrl
      (by change 0 ≤ seedDegree N.poly; omega) (by intro v eq; change some 0 = some v at eq; exact (Option.some.inj eq) ▸ in1348) phys
      (by change 256983 ≤ _; omega)

  by_cases in1349 : seedDegree N.poly ≤ 4
  · exact cell1349.proves check1349 F crt P first last pr lower upper N gp degree ctrl
      (by change 1 ≤ seedDegree N.poly; omega) (by intro v eq; change some 4 = some v at eq; exact (Option.some.inj eq) ▸ in1349) phys
      (by change 256983 ≤ _; omega)

  by_cases in1350 : seedDegree N.poly ≤ 8
  · exact cell1350.proves check1350 F crt P first last pr lower upper N gp degree ctrl
      (by change 5 ≤ seedDegree N.poly; omega) (by intro v eq; change some 8 = some v at eq; exact (Option.some.inj eq) ▸ in1350) phys
      (by change 256983 ≤ _; omega)

  by_cases in1351 : seedDegree N.poly ≤ 12
  · exact cell1351.proves check1351 F crt P first last pr lower upper N gp degree ctrl
      (by change 9 ≤ seedDegree N.poly; omega) (by intro v eq; change some 12 = some v at eq; exact (Option.some.inj eq) ▸ in1351) phys
      (by change 256983 ≤ _; omega)

  by_cases in1352 : seedDegree N.poly ≤ 16
  · exact cell1352.proves check1352 F crt P first last pr lower upper N gp degree ctrl
      (by change 13 ≤ seedDegree N.poly; omega) (by intro v eq; change some 16 = some v at eq; exact (Option.some.inj eq) ▸ in1352) phys
      (by change 256983 ≤ _; omega)

  by_cases in1353 : seedDegree N.poly ≤ 20
  · exact cell1353.proves check1353 F crt P first last pr lower upper N gp degree ctrl
      (by change 17 ≤ seedDegree N.poly; omega) (by intro v eq; change some 20 = some v at eq; exact (Option.some.inj eq) ▸ in1353) phys
      (by change 256983 ≤ _; omega)

  by_cases in1354 : seedDegree N.poly ≤ 24
  · exact cell1354.proves check1354 F crt P first last pr lower upper N gp degree ctrl
      (by change 21 ≤ seedDegree N.poly; omega) (by intro v eq; change some 24 = some v at eq; exact (Option.some.inj eq) ▸ in1354) phys
      (by change 256983 ≤ _; omega)

  by_cases in1355 : seedDegree N.poly ≤ 28
  · exact cell1355.proves check1355 F crt P first last pr lower upper N gp degree ctrl
      (by change 25 ≤ seedDegree N.poly; omega) (by intro v eq; change some 28 = some v at eq; exact (Option.some.inj eq) ▸ in1355) phys
      (by change 256983 ≤ _; omega)

  by_cases in1356 : seedDegree N.poly ≤ 32
  · exact cell1356.proves check1356 F crt P first last pr lower upper N gp degree ctrl
      (by change 29 ≤ seedDegree N.poly; omega) (by intro v eq; change some 32 = some v at eq; exact (Option.some.inj eq) ▸ in1356) phys
      (by change 256983 ≤ _; omega)

  by_cases in1357 : seedDegree N.poly ≤ 40
  · exact cell1357.proves check1357 F crt P first last pr lower upper N gp degree ctrl
      (by change 33 ≤ seedDegree N.poly; omega) (by intro v eq; change some 40 = some v at eq; exact (Option.some.inj eq) ▸ in1357) phys
      (by change 256983 ≤ _; omega)

  by_cases in1358 : seedDegree N.poly ≤ 50
  · exact cell1358.proves check1358 F crt P first last pr lower upper N gp degree ctrl
      (by change 41 ≤ seedDegree N.poly; omega) (by intro v eq; change some 50 = some v at eq; exact (Option.some.inj eq) ▸ in1358) phys
      (by change 256983 ≤ _; omega)

  by_cases in1359 : seedDegree N.poly ≤ 60
  · exact cell1359.proves check1359 F crt P first last pr lower upper N gp degree ctrl
      (by change 51 ≤ seedDegree N.poly; omega) (by intro v eq; change some 60 = some v at eq; exact (Option.some.inj eq) ▸ in1359) phys
      (by change 256983 ≤ _; omega)

  by_cases in1360 : seedDegree N.poly ≤ 80
  · exact cell1360.proves check1360 F crt P first last pr lower upper N gp degree ctrl
      (by change 61 ≤ seedDegree N.poly; omega) (by intro v eq; change some 80 = some v at eq; exact (Option.some.inj eq) ▸ in1360) phys
      (by change 256983 ≤ _; omega)

  by_cases in1361 : seedDegree N.poly ≤ 120
  · exact cell1361.proves check1361 F crt P first last pr lower upper N gp degree ctrl
      (by change 81 ≤ seedDegree N.poly; omega) (by intro v eq; change some 120 = some v at eq; exact (Option.some.inj eq) ▸ in1361) phys
      (by change 256983 ≤ _; omega)

  by_cases in1362 : seedDegree N.poly ≤ 172
  · exact cell1362.proves check1362 F crt P first last pr lower upper N gp degree ctrl
      (by change 121 ≤ seedDegree N.poly; omega) (by intro v eq; change some 172 = some v at eq; exact (Option.some.inj eq) ▸ in1362) phys
      (by change 256983 ≤ _; omega)

  exact (MidJoinStockPower.PowerSheets.prohibit_on MidJoinStockPower.Receipt.covered33
    (by decide) (by decide) (by decide) (by decide) crt _ first last P.parents live
    P.geometry P.terminal pr lower N gp degree phys (by omega) (by omega) ctrl).elim

end Checkpoint.MidJoinStockBand7

end PackedOriginalSource

end Merged_CP_Batch_MidJoinStockBand4_4f9483bbf85d4059

-- merge9 module CP_MidJoinStockSmall
section Merged_CP_MidJoinStockSmall

set_option Elab.async false
set_option autoImplicit false

namespace Checkpoint.MidJoinStockSmall

open Finset Polynomial
open K1 (K I p)
open K1_14 (Equation Seeds atMark jetAt)
open K1_14_3 (Surface ProjectedProduct)
open K1_14_4 (seedDegree)
open Checkpoint.MidJoinStockMarked (rate)

abbrev prefixFee : ℕ := 231373953658241386
abbrev ordinateCredit : ℕ := 131528572298280
abbrev seedCredit : ℕ := 1592972508796
abbrev seedCap : ℕ := 6105
abbrev target : ℕ := 274779277239088019

private theorem fee (e : Fin 22) :
    prefixFee +
      ((rate (max 3 e.val)+(2*e.val-1))*p-seedCredit)*seedCap +
      (max 3 e.val-1)*e.val ≤ target+ordinateCredit*e.val := by
  fin_cases e <;> decide +kernel

/-- Once the actual paid word and the terminal projected product have been
constructed, the stock ordinary packet closes all ordinate grades at most 21. -/
theorem count {u : P1.Words} {del : Finset I} {M : P1.ModelAt 33775 u del}
    {Γ paid : Finset K} (F : P1.FamilyAt 179720 M Γ)
    (hi : M.overhead.toNat ≤ 2579)
    {S : Finset Surface} {f : Equation} (project : ProjectedProduct S f)
    (grade : f.natDegree ≤ 21) (seed : seedDegree f ≤ seedCap)
    (paid_fee : paid.card+ordinateCredit*f.natDegree+seedCredit*seedDegree f≤prefixFee)
    (covers : ∀ γ∈Γ, γ∈paid ∨ ∃ q∈S,
      ∀ Q∈q.asIdeal, jetAt Q (M.label γ) (F.scalar γ) = 0) :
    Γ.card ≤ target := by
  classical
  let rest := Γ\paid
  have rem (γ : K) (hγ : γ ∈ rest) : atMark f (M.label γ) (F.scalar γ)=0 := by
    obtain ⟨inΓ, unpaid⟩ := mem_sdiff.mp hγ
    obtain ⟨q, hq, hit⟩ := (covers γ inΓ).resolve_left unpaid
    simpa only [jetAt, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, atMark]
      using hit (C f) (project.vanishes q hq)
  have count := Checkpoint.MidJoinStockMarked.owned_count F sdiff_subset hi f project.primitive
    project.separable (by omega) (v:=seedDegree f) le_rfl (seed.trans (by decide)) rem
  rw [ite_eq_right (Nat.ne_of_gt project.positive)] at count
  let e := f.natDegree
  let c := (rate (max 3 e)+(2*e-1))*p
  have counted : rest.card ≤ c*seedDegree f+(max 3 e-1)*e := by
    simpa [c,e,Nat.mul_assoc] using count
  have hsum : Γ.card ≤ rest.card+paid.card := card_le_card_sdiff_add_card
  have hc : c*seedDegree f ≤ seedCredit*seedDegree f+(c-seedCredit)*seedCap := by
    calc
      _ ≤ (seedCredit+(c-seedCredit))*seedDegree f := Nat.mul_le_mul_right _
        (by omega)
      _ = seedCredit*seedDegree f+(c-seedCredit)*seedDegree f := Nat.add_mul ..
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ seed) _
  have line := fee ⟨e,by omega⟩
  change prefixFee+(c-seedCredit)*seedCap+(max 3 e-1)*e≤target+ordinateCredit*e at line
  change paid.card+ordinateCredit*e+seedCredit*seedDegree f≤prefixFee at paid_fee
  omega

#print axioms count

end Checkpoint.MidJoinStockSmall

end Merged_CP_MidJoinStockSmall

-- merge9 module CP_MidJoinStockTerminal
section Merged_CP_MidJoinStockTerminal

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

namespace Checkpoint.MidJoinStockTerminal

open K1 (K I)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (ProjectedProduct)
open Research6966
open MidJoinStockLedger (Packet)
open MidJoinStockCell (book gradeCap target)
open MidJoinStockSpread (band grade maxGraph content)
open Finset Polynomial

private def upper (b : Fin 8) : ℕ := ![22,24,27,32,40,49,63,342] b

private theorem upper_bound {e : ℕ} (cap : e≤342) : e≤upper (band e) := by
  unfold band
  split_ifs <;> dsimp [upper] <;> omega

theorem count {u del} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
    (F : P1.FamilyAt 179720 M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (P : Packet F crt book gradeCap) (first : 2433 ≤ M.overhead.toNat) (last : M.overhead.toNat ≤ 2579) :
    Γ.card ≤ target := by
  classical
  rcases P.project with pr|⟨empty,equation⟩
  · by_cases few : P.projected.natDegree ≤ 21
    · exact MidJoinStockSmall.count F last pr few P.seed_cap P.bill P.covers
    have plenty : 22 ≤ P.projected.natDegree := by omega
    have live : P.parents.Nonempty := by
      by_contra absent
      have dvd := NativeOrdinateMass.divides_of_member (D:=1) pr
        (fun q h=>False.elim (absent ⟨q,h⟩))
      have impossible := natDegree_le_of_dvd dvd (one_ne_zero : (1 : K1_14.Equation) ≠ 0)
      rw [natDegree_one] at impossible
      exact (Nat.not_lt_of_ge impossible) pr.positive
    obtain ⟨G,gp,lim,control⟩ := MidJoinStockSpread.graph_above_twenty_one crt _ first last
      P.parents live P.geometry P.terminal pr plenty
    obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree
      exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    have lower := MidJoinStockSpread.lower_bound plenty
    have high := upper_bound P.degree_cap
    generalize band P.projected.natDegree = b at lim control lower high
    generalize degree : G.graphDegree = a at lim positive
    fin_cases b
    · change a≤6 at lim
      interval_cases a
      · exact MidJoinStockBand0.graph1 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand0.graph2 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand0.graph3 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand0.graph4 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand0.graph5 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand0.graph6 F crt P first last pr live lower high N gp degree control physical
    · change a≤6 at lim
      interval_cases a
      · exact MidJoinStockBand1.graph1 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand1.graph2 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand1.graph3 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand1.graph4 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand1.graph5 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand1.graph6 F crt P first last pr live lower high N gp degree control physical
    · change a≤5 at lim
      interval_cases a
      · exact MidJoinStockBand2.graph1 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand2.graph2 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand2.graph3 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand2.graph4 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand2.graph5 F crt P first last pr live lower high N gp degree control physical
    · change a≤4 at lim
      interval_cases a
      · exact MidJoinStockBand3.graph1 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand3.graph2 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand3.graph3 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand3.graph4 F crt P first last pr live lower high N gp degree control physical
    · change a≤4 at lim
      interval_cases a
      · exact MidJoinStockBand4.graph1 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand4.graph2 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand4.graph3 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand4.graph4 F crt P first last pr live lower high N gp degree control physical
    · change a≤3 at lim
      interval_cases a
      · exact MidJoinStockBand5.graph1 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand5.graph2 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand5.graph3 F crt P first last pr live lower high N gp degree control physical
    · change a≤3 at lim
      interval_cases a
      · exact MidJoinStockBand6.graph1 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand6.graph2 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand6.graph3 F crt P first last pr live lower high N gp degree control physical
    · change a≤2 at lim
      interval_cases a
      · exact MidJoinStockBand7.graph1 F crt P first last pr live lower high N gp degree control physical
      · exact MidJoinStockBand7.graph2 F crt P first last pr live lower high N gp degree control physical
  · have all : Γ⊆P.paid := by
      intro z hz
      exact (P.covers z hz).resolve_right (fun ⟨q,hq,_⟩=>by simpa [empty] using hq)
    have bill := P.bill
    rw [equation] at bill
    exact (card_le_card all).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (bill.trans (by decide))))

#print axioms count

end Checkpoint.MidJoinStockTerminal

end Merged_CP_MidJoinStockTerminal

-- merge9 module CP_MidJoinStock
section Merged_CP_MidJoinStock

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

section Z6969Source1738
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.Stock6971Transfer
open Finset Polynomial
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family)
open Research6966

theorem choose (a : Fin 6) (s : Fin 56) :
    ∃ l u : ℕ, l≤s.val+1 ∧ s.val+1≤u ∧ Nonempty (Case (a.val+2) l u) := by
  fin_cases a
  · fin_cases s
    · exact ⟨1,1,by decide,by decide,⟨Saved115.data⟩⟩
    · exact ⟨2,2,by decide,by decide,⟨Saved98.data⟩⟩
    · exact ⟨3,3,by decide,by decide,⟨Saved99.data⟩⟩
    · exact ⟨4,4,by decide,by decide,⟨Saved100.data⟩⟩
    · exact ⟨5,5,by decide,by decide,⟨Saved101.data⟩⟩
    · exact ⟨6,6,by decide,by decide,⟨Saved102.data⟩⟩
    · exact ⟨7,7,by decide,by decide,⟨Saved103.data⟩⟩
    · exact ⟨8,8,by decide,by decide,⟨Saved104.data⟩⟩
    · exact ⟨9,9,by decide,by decide,⟨Saved105.data⟩⟩
    · exact ⟨10,10,by decide,by decide,⟨Saved106.data⟩⟩
    · exact ⟨11,11,by decide,by decide,⟨Saved107.data⟩⟩
    · exact ⟨12,12,by decide,by decide,⟨Saved108.data⟩⟩
    · exact ⟨13,13,by decide,by decide,⟨Saved109.data⟩⟩
    · exact ⟨14,14,by decide,by decide,⟨Saved110.data⟩⟩
    · exact ⟨15,15,by decide,by decide,⟨Saved111.data⟩⟩
    · exact ⟨16,16,by decide,by decide,⟨Saved112.data⟩⟩
    · exact ⟨17,17,by decide,by decide,⟨Saved113.data⟩⟩
    · exact ⟨18,18,by decide,by decide,⟨Saved114.data⟩⟩
    · exact ⟨19,19,by decide,by decide,⟨Saved76.data⟩⟩
    · exact ⟨20,20,by decide,by decide,⟨Saved77.data⟩⟩
    · exact ⟨21,21,by decide,by decide,⟨Saved78.data⟩⟩
    · exact ⟨22,22,by decide,by decide,⟨Saved79.data⟩⟩
    · exact ⟨23,23,by decide,by decide,⟨Saved80.data⟩⟩
    · exact ⟨24,24,by decide,by decide,⟨Saved81.data⟩⟩
    · exact ⟨25,25,by decide,by decide,⟨Saved82.data⟩⟩
    · exact ⟨26,26,by decide,by decide,⟨Saved83.data⟩⟩
    · exact ⟨27,27,by decide,by decide,⟨Saved84.data⟩⟩
    · exact ⟨28,28,by decide,by decide,⟨Saved85.data⟩⟩
    · exact ⟨29,29,by decide,by decide,⟨Saved86.data⟩⟩
    · exact ⟨30,30,by decide,by decide,⟨Saved87.data⟩⟩
    · exact ⟨31,31,by decide,by decide,⟨Saved88.data⟩⟩
    · exact ⟨32,32,by decide,by decide,⟨Saved89.data⟩⟩
    · exact ⟨33,33,by decide,by decide,⟨Saved90.data⟩⟩
    · exact ⟨34,34,by decide,by decide,⟨Saved91.data⟩⟩
    · exact ⟨35,35,by decide,by decide,⟨Saved92.data⟩⟩
    · exact ⟨36,36,by decide,by decide,⟨Saved93.data⟩⟩
    · exact ⟨37,37,by decide,by decide,⟨Saved94.data⟩⟩
    · exact ⟨38,38,by decide,by decide,⟨Saved95.data⟩⟩
    · exact ⟨39,39,by decide,by decide,⟨Saved96.data⟩⟩
    · exact ⟨40,40,by decide,by decide,⟨Saved97.data⟩⟩
    · exact ⟨41,50,by decide,by decide,⟨Saved74.data⟩⟩
    · exact ⟨41,50,by decide,by decide,⟨Saved74.data⟩⟩
    · exact ⟨41,50,by decide,by decide,⟨Saved74.data⟩⟩
    · exact ⟨41,50,by decide,by decide,⟨Saved74.data⟩⟩
    · exact ⟨41,50,by decide,by decide,⟨Saved74.data⟩⟩
    · exact ⟨41,50,by decide,by decide,⟨Saved74.data⟩⟩
    · exact ⟨41,50,by decide,by decide,⟨Saved74.data⟩⟩
    · exact ⟨41,50,by decide,by decide,⟨Saved74.data⟩⟩
    · exact ⟨41,50,by decide,by decide,⟨Saved74.data⟩⟩
    · exact ⟨41,50,by decide,by decide,⟨Saved74.data⟩⟩
    · exact ⟨51,56,by decide,by decide,⟨Saved75.data⟩⟩
    · exact ⟨51,56,by decide,by decide,⟨Saved75.data⟩⟩
    · exact ⟨51,56,by decide,by decide,⟨Saved75.data⟩⟩
    · exact ⟨51,56,by decide,by decide,⟨Saved75.data⟩⟩
    · exact ⟨51,56,by decide,by decide,⟨Saved75.data⟩⟩
    · exact ⟨51,56,by decide,by decide,⟨Saved75.data⟩⟩
  · fin_cases s
    · exact ⟨1,1,by decide,by decide,⟨Saved0.data⟩⟩
    · exact ⟨2,3,by decide,by decide,⟨Saved1.data⟩⟩
    · exact ⟨2,3,by decide,by decide,⟨Saved1.data⟩⟩
    · exact ⟨4,4,by decide,by decide,⟨Saved29.data⟩⟩
    · exact ⟨5,5,by decide,by decide,⟨Saved30.data⟩⟩
    · exact ⟨6,6,by decide,by decide,⟨Saved31.data⟩⟩
    · exact ⟨7,7,by decide,by decide,⟨Saved32.data⟩⟩
    · exact ⟨8,8,by decide,by decide,⟨Saved33.data⟩⟩
    · exact ⟨9,9,by decide,by decide,⟨Saved34.data⟩⟩
    · exact ⟨10,10,by decide,by decide,⟨Saved35.data⟩⟩
    · exact ⟨11,11,by decide,by decide,⟨Saved36.data⟩⟩
    · exact ⟨12,12,by decide,by decide,⟨Saved37.data⟩⟩
    · exact ⟨13,13,by decide,by decide,⟨Saved38.data⟩⟩
    · exact ⟨14,14,by decide,by decide,⟨Saved39.data⟩⟩
    · exact ⟨15,15,by decide,by decide,⟨Saved40.data⟩⟩
    · exact ⟨16,16,by decide,by decide,⟨Saved41.data⟩⟩
    · exact ⟨17,17,by decide,by decide,⟨Saved42.data⟩⟩
    · exact ⟨18,18,by decide,by decide,⟨Saved43.data⟩⟩
    · exact ⟨19,19,by decide,by decide,⟨Saved44.data⟩⟩
    · exact ⟨20,20,by decide,by decide,⟨Saved45.data⟩⟩
    · exact ⟨21,21,by decide,by decide,⟨Saved46.data⟩⟩
    · exact ⟨22,22,by decide,by decide,⟨Saved47.data⟩⟩
    · exact ⟨23,23,by decide,by decide,⟨Saved48.data⟩⟩
    · exact ⟨24,24,by decide,by decide,⟨Saved49.data⟩⟩
    · exact ⟨25,25,by decide,by decide,⟨Saved50.data⟩⟩
    · exact ⟨26,26,by decide,by decide,⟨Saved51.data⟩⟩
    · exact ⟨27,27,by decide,by decide,⟨Saved52.data⟩⟩
    · exact ⟨28,28,by decide,by decide,⟨Saved53.data⟩⟩
    · exact ⟨29,29,by decide,by decide,⟨Saved54.data⟩⟩
    · exact ⟨30,30,by decide,by decide,⟨Saved55.data⟩⟩
    · exact ⟨31,31,by decide,by decide,⟨Saved56.data⟩⟩
    · exact ⟨32,32,by decide,by decide,⟨Saved57.data⟩⟩
    · exact ⟨33,33,by decide,by decide,⟨Saved58.data⟩⟩
    · exact ⟨34,34,by decide,by decide,⟨Saved59.data⟩⟩
    · exact ⟨35,35,by decide,by decide,⟨Saved60.data⟩⟩
    · exact ⟨36,36,by decide,by decide,⟨Saved61.data⟩⟩
    · exact ⟨37,37,by decide,by decide,⟨Saved62.data⟩⟩
    · exact ⟨38,38,by decide,by decide,⟨Saved63.data⟩⟩
    · exact ⟨39,39,by decide,by decide,⟨Saved64.data⟩⟩
    · exact ⟨40,40,by decide,by decide,⟨Saved65.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved26.data⟩⟩
  · fin_cases s
    · exact ⟨1,1,by decide,by decide,⟨Saved2.data⟩⟩
    · exact ⟨2,3,by decide,by decide,⟨Saved3.data⟩⟩
    · exact ⟨2,3,by decide,by decide,⟨Saved3.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved4.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved4.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved4.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved4.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved4.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved5.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved5.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved5.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved5.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved5.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved5.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved5.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved6.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved6.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved6.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved6.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved6.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved6.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved6.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved6.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved6.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved6.data⟩⟩
    · exact ⟨26,29,by decide,by decide,⟨Saved66.data⟩⟩
    · exact ⟨26,29,by decide,by decide,⟨Saved66.data⟩⟩
    · exact ⟨26,29,by decide,by decide,⟨Saved66.data⟩⟩
    · exact ⟨26,29,by decide,by decide,⟨Saved66.data⟩⟩
    · exact ⟨30,33,by decide,by decide,⟨Saved67.data⟩⟩
    · exact ⟨30,33,by decide,by decide,⟨Saved67.data⟩⟩
    · exact ⟨30,33,by decide,by decide,⟨Saved67.data⟩⟩
    · exact ⟨30,33,by decide,by decide,⟨Saved67.data⟩⟩
    · exact ⟨34,37,by decide,by decide,⟨Saved68.data⟩⟩
    · exact ⟨34,37,by decide,by decide,⟨Saved68.data⟩⟩
    · exact ⟨34,37,by decide,by decide,⟨Saved68.data⟩⟩
    · exact ⟨34,37,by decide,by decide,⟨Saved68.data⟩⟩
    · exact ⟨38,40,by decide,by decide,⟨Saved69.data⟩⟩
    · exact ⟨38,40,by decide,by decide,⟨Saved69.data⟩⟩
    · exact ⟨38,40,by decide,by decide,⟨Saved69.data⟩⟩
    · exact ⟨41,44,by decide,by decide,⟨Saved70.data⟩⟩
    · exact ⟨41,44,by decide,by decide,⟨Saved70.data⟩⟩
    · exact ⟨41,44,by decide,by decide,⟨Saved70.data⟩⟩
    · exact ⟨41,44,by decide,by decide,⟨Saved70.data⟩⟩
    · exact ⟨45,48,by decide,by decide,⟨Saved71.data⟩⟩
    · exact ⟨45,48,by decide,by decide,⟨Saved71.data⟩⟩
    · exact ⟨45,48,by decide,by decide,⟨Saved71.data⟩⟩
    · exact ⟨45,48,by decide,by decide,⟨Saved71.data⟩⟩
    · exact ⟨49,52,by decide,by decide,⟨Saved72.data⟩⟩
    · exact ⟨49,52,by decide,by decide,⟨Saved72.data⟩⟩
    · exact ⟨49,52,by decide,by decide,⟨Saved72.data⟩⟩
    · exact ⟨49,52,by decide,by decide,⟨Saved72.data⟩⟩
    · exact ⟨53,56,by decide,by decide,⟨Saved73.data⟩⟩
    · exact ⟨53,56,by decide,by decide,⟨Saved73.data⟩⟩
    · exact ⟨53,56,by decide,by decide,⟨Saved73.data⟩⟩
    · exact ⟨53,56,by decide,by decide,⟨Saved73.data⟩⟩
  · fin_cases s
    · exact ⟨1,1,by decide,by decide,⟨Saved7.data⟩⟩
    · exact ⟨2,3,by decide,by decide,⟨Saved8.data⟩⟩
    · exact ⟨2,3,by decide,by decide,⟨Saved8.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved9.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved9.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved9.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved9.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved9.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved10.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved10.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved10.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved10.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved10.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved10.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved10.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved11.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved11.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved11.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved11.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved11.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved11.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved11.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved11.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved11.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved11.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved27.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved28.data⟩⟩
  · fin_cases s
    · exact ⟨1,1,by decide,by decide,⟨Saved12.data⟩⟩
    · exact ⟨2,3,by decide,by decide,⟨Saved13.data⟩⟩
    · exact ⟨2,3,by decide,by decide,⟨Saved13.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved14.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved14.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved14.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved14.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved14.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved15.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved15.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved15.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved15.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved15.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved15.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved15.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved16.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved16.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved16.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved16.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved16.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved16.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved16.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved16.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved16.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved16.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved23.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved24.data⟩⟩
  · fin_cases s
    · exact ⟨1,1,by decide,by decide,⟨Saved17.data⟩⟩
    · exact ⟨2,3,by decide,by decide,⟨Saved18.data⟩⟩
    · exact ⟨2,3,by decide,by decide,⟨Saved18.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved19.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved19.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved19.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved19.data⟩⟩
    · exact ⟨4,8,by decide,by decide,⟨Saved19.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved20.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved20.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved20.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved20.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved20.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved20.data⟩⟩
    · exact ⟨9,15,by decide,by decide,⟨Saved20.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved21.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved21.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved21.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved21.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved21.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved21.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved21.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved21.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved21.data⟩⟩
    · exact ⟨16,25,by decide,by decide,⟨Saved21.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨26,40,by decide,by decide,⟨Saved22.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩
    · exact ⟨41,56,by decide,by decide,⟨Saved25.data⟩⟩

/-- At the actual middle model, exhaust the unit, affine and every
nonlinear outer-helper interval, producing the common terminal input. -/
theorem route_using
    (select : ∀ (a : Fin 6) (s : Fin 56),
      ∃ l u : ℕ, l≤s.val+1 ∧ s.val+1≤u ∧ Nonempty (Case (a.val+2) l u))
    {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2433≤M.overhead.toNat) (hi : M.overhead.toNat≤2579)
    (noPole : ∀j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    Nonempty (Packet F Crt) := by
  obtain ⟨R, unit | ⟨phys, common, slope, jd, jmax, sd, smax, jbound, floor⟩⟩ :=
    Stock6971Outer.split F Crt lo hi noPole residues
  · exact ordinary R hi noPole residues (Or.inl unit)
  by_cases linear : jetDegree R.out.exception=1
  · exact ordinary R hi noPole residues (Or.inr ⟨prime_of_irred common.1,slope,linear,smax⟩)
  have nonlinear : 2≤jetDegree R.out.exception := by omega
  have sm := jbound nonlinear
  let a : Fin 6 := ⟨jetDegree R.out.exception-2, by omega⟩
  let s : Fin 56 := ⟨seedDegree R.out.exception-1, by omega⟩
  have ae : a.val+2=jetDegree R.out.exception := by dsimp [a]; omega
  have se : s.val+1=seedDegree R.out.exception := by dsimp [s]; omega
  obtain ⟨l,h,lower,upper,⟨event⟩⟩ := select a s
  exact event.run F Crt lo hi noPole residues phys common slope ae.symm
    (by omega) (se ▸ lower) (se ▸ upper) (ae.symm ▸ floor)

end Lower6960.Stock6971Transfer
end Z6969Source1738

namespace Checkpoint.MidJoinStock

open Lower6960

/-- The promoted upper-middle native router, with repriced sources and
the full graph and ordinary continuation at agreement 179720. -/
theorem count {u : P1.Words} {deleted : Finset K1.I} (M : P1.ModelAt 33775 u deleted)
    {Γ : Finset K1.K} (F : P1.FamilyAt 179720 M Γ)
    (lo : 2433 ≤ M.overhead) (hi : M.overhead ≤ 2579) :
    Γ.card ≤ 274779277239088019 := by
  classical
  obtain ⟨D,⟨crt⟩,regular,residue⟩ := Far6971PoleChart.of_family M F
  have first : 2433≤M.overhead.toNat := by omega
  have last : M.overhead.toNat≤2579 := by omega
  obtain ⟨P⟩ := Stock6971Transfer.route_using Stock6971Transfer.choose F crt first last regular residue
  exact MidJoinStockTerminal.count F crt
    ⟨P.paid,P.parents,P.projected,P.project,P.geo,P.terminal,P.degree_cap,P.seed_cap,P.bill,P.cover⟩
    first last

/-- Combine the checked middle interval with the existing far proof. -/
theorem count_above {u : P1.Words} {deleted : Finset K1.I} (M : P1.ModelAt 33775 u deleted)
    {Γ : Finset K1.K} (F : P1.FamilyAt 179720 M Γ) (lo : 2433 ≤ M.overhead) :
    Γ.card ≤ 274779277239088019 := by
  by_cases middle : M.overhead≤2579
  · exact count M F lo middle
  · exact MidJoin.count M F (by omega)

#print axioms count
#print axioms count_above

end Checkpoint.MidJoinStock

end Merged_CP_MidJoinStock

-- merge9 module CP_OuterGates
section Merged_CP_OuterGates

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
namespace Checkpoint.OuterGates
noncomputable section
open Finset Polynomial
open K1 (I p)
open K1_14 (FX L Jet Shape)
open K1_14_1 (PoleData CRTLift evaluated evaluated_mono evaluated_shape)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree jetDegree_le seedDegree seedDegree_le)
open Lower6960.HelperSource
open Lower6960.PrefixRows (Common)
open Research6966.FarSourceArithmetic (fastPhase fastPhase_eq)
open LightRows (outer head A top)
open scoped Classical

private def bank (u : ℕ) : P1_7.Bank :=
  ⟨{head with U:=u},LightRows.nodes,LightRows.pole⟩
private abbrev outerBank := bank 13300
private def d : Fin 4→ℕ := ![2,1,1,1]
private def c : Fin 4→ℕ := ![0,0,1,7]
private def v : Fin 4→ℕ := ![1,73,69,1]
private def U : Fin 4→ℕ := ![13300,6400,6500,13300]
private def val (i : Fin 4) (h : ℕ) : ℤ :=
  let b := bank (U i)
  (fastPhase b.shape A h 10 (d i) (c i) (v i) 0 -
   fastPhase b.shape A h 10 (d i) (c i) (v i) 1 : ℕ) - (P1_7.debit h b : ℤ)
private theorem val_eq (i : Fin 4) (h : ℕ) (narrow : head.J<131071-h) :
    val i h=surplus (bank (U i)) A h 10 (d i) (c i) (v i) := by
  have pos : 0<d i := by fin_cases i <;> decide
  dsimp only [val,surplus]
  change (bank (U i)).shape.J < 131071-h at narrow
  rw [gain_eq_compressed _ _ _ _ _ _ _ pos,
      fastPhase_eq (bank (U i)).shape A h 10 (d i) (c i) (v i) 0 narrow,
      fastPhase_eq (bank (U i)).shape A h 10 (d i) (c i) (v i) 1 narrow]

private theorem checked (i : Fin 4) :
    0<val i 2295 ∧ val i 2295≤val i 2296 := by fin_cases i <;> decide +kernel

private theorem positive (i : Fin 4) {h : ℕ} (lo : 2295≤h) (hi : h≤2328) :
    P1_7.debit h (bank (U i)) < gain (bank (U i)).shape A h 10 (d i) (c i) (v i) := by
  obtain ⟨first,next⟩ := checked i
  rw [val_eq _ _ (by decide)] at first
  rw [val_eq _ _ (by decide),val_eq _ _ (by decide)] at next
  exact surplus_positive _ _ _ _ _ _ _ _ lo (by omega) first next

private theorem width (u h : ℕ) (lo : 2295≤h) (hi : h≤2328) : WidthGuard (bank u) A h 10 := by
  change 653*(131071-h)<470*179720-2*h*10
  omega

private theorem exclude {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) (i : Fin 4) {G : Jet}
    (common : Common (evaluated crt word outer (top h-1)) G)
    (slope : d i ≤ G.natDegree) (seeds : v i ≤ seedDegree G)
    (excess : G.natDegree+c i≤jetDegree G) : False := by
  obtain ⟨q,hq,avoid⟩ := crt_avoiding_row crt word (bank (U i)) A 10 (d i) (c i) (v i)
    (by omega) (by omega) (by fin_cases i <;> decide)
    LightRows.rank_nodes LightRows.rank_poles (by change 653<2130706433; decide) (by fin_cases i <;> decide)
    (width _ h lo hi) (positive i lo hi) common.1 common.2.2.1 slope seeds excess
  exact avoid (common.2.2.2 q (evaluated_mono crt word (s:=(bank (U i)).shape) (s':=outer)
    (W:=top h-1) (W':=top h-1) rfl rfl rfl (by fin_cases i <;> decide) le_rfl hq))

/-- Every positive-slope common prime of the outer source for this exact
schedule obeys the new caps. Its seed degree fits the 80-degree quadratic
count whenever the total jet degree is two. -/
theorem classify {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) {G : Jet}
    (common : Common (evaluated crt word outer (top h-1)) G) :
    G.natDegree=1 ∧ jetDegree G≤7 ∧ seedDegree G≤72 ∧ (2≤jetDegree G → seedDegree G≤68) := by
  have slope := common.2.1
  have nz := common.1.ne_zero
  have lower : G.natDegree≤jetDegree G := by
    have cf : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree≠0 := by
      rw [coeff_natDegree,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
    have b := (jetDegree_le G _).1 le_rfl _ _ cf
    omega
  have sp : 1≤seedDegree G := by
    obtain ⟨j,i,large⟩ := common.2.2.1
    exact large.trans_le ((seedDegree_le G _).1 le_rfl j i)
  have one : G.natDegree=1 := by
    by_contra bad
    exact exclude crt word lo hi 0 common (by change 2≤G.natDegree; omega) sp
      (by change G.natDegree+0≤jetDegree G; omega)
  refine ⟨one,?_,?_,?_⟩
  · by_contra! bad
    exact exclude crt word lo hi 3 common slope sp (by change G.natDegree+7≤jetDegree G; omega)
  · by_contra! bad
    exact exclude crt word lo hi 1 common slope bad (by change G.natDegree+0≤jetDegree G; omega)
  · intro large
    by_contra! bad
    exact exclude crt word lo hi 2 common slope bad (by change G.natDegree+1≤jetDegree G; omega)

#print axioms classify
end
end Checkpoint.OuterGates

end Merged_CP_OuterGates

-- merge9 module CP_LightPacketJoin
section Merged_CP_LightPacketJoin

set_option Elab.async false
set_option autoImplicit false

namespace Checkpoint.LightPacket

open Finset
open K1 (I K)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree)
open K1_14_3 (SeedField)
open Lower6960.PrefixRows (Common)
open Research6966
open LightPacketGeometry

/-- The same outer selection supplies the slope and seed caps for the
quadratic price on the actual 69.71 family. -/
theorem packet_of_selected_quadratic {u : P1.Words} {deleted : Finset I} {M : Model u deleted}
    {Γ : Finset K} (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (known : Common
      (evaluated crt (word M) LightRows.outer (LightRows.top M.overhead.toNat-1)) G)
    (quadratic : jetDegree G = 2) (physical : HelperPhysicalModel.Model crt G) :
    Nonempty (Packet F crt) := by
  obtain ⟨slope, _, _, seed⟩ := OuterGates.classify crt (word M) lo hi known
  have cap := seed quadratic.ge
  exact packet F crt lo hi noPole residues known quadratic slope (cap.trans (by decide)) physical

/-- Above the small-ordinate range, the graph is on the parents of the
same packet that supplies the credited prefix and its retained bounds. -/
theorem selected_quadratic_count_or_graph {u : P1.Words} {deleted : Finset I} {M : Model u deleted}
    {Γ : Finset K} (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (known : Common
      (evaluated crt (word M) LightRows.outer (LightRows.top M.overhead.toNat-1)) G)
    (quadratic : jetDegree G = 2) (physical : HelperPhysicalModel.Model crt G) :
    Γ.card ≤ DirectionalPrice.markAllowance ∨
      ∃ (chosen : Packet F crt) (graph : Pade.Row SeedField), graph.primitive ∧ graph.graphDegree ≤ 6 ∧
        Pade.Controls (graph.map (algebraMap SeedField Pade.Native.Sep))
          (Pade.Native.sheets chosen.parents) 10 := by
  obtain ⟨chosen⟩ := packet_of_selected_quadratic F crt lo hi noPole residues known quadratic physical
  rcases chosen.count_or_graph lo hi with paid | ⟨graph, prim, width, controls⟩
  · exact Or.inl paid
  · exact Or.inr ⟨chosen, graph, prim, width, controls⟩

#print axioms packet_of_selected_quadratic
#print axioms selected_quadratic_count_or_graph

end Checkpoint.LightPacket

end Merged_CP_LightPacketJoin

-- merge9 module CP_FlowRows
section Merged_CP_FlowRows

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Checkpoint.FlowRows

noncomputable section

open Polynomial
open K1 (K)
open K1_14 (FX L Seeds Equation atMark atX graphEval jetAt liftPoly)
open K1_14_3 (SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open scoped Polynomial Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds

/-- Differentiate the physical coefficients while keeping the seed variables and the ordinate fixed. -/
def physicalCoeffDerivative (f : Equation) : Equation := Differential.mapCoeffs f

/-- The cleared flow derivative for the native graph equation. -/
def flow {G : Pade.Row SeedField} (N : Native G) (f : Equation) : Equation :=
  den N * physicalCoeffDerivative f + rhs N * f.derivative

private theorem physical_atX (S : K[X]) :
    Differential.deriv (atX S) = atX S.derivative := by
  rw [atX, GenericPhysicalCentre.physical_poly]
  simp only [atX, liftPoly, Polynomial.derivative_map]

private theorem chain (f : Equation) (z : K) (S : K[X]) :
    Differential.deriv (atMark f z S) =
      atMark (physicalCoeffDerivative f) z S + atMark f.derivative z S * Differential.deriv (atX S) := by
  let : Algebra Seeds FX := (graphEval z).toAlgebra
  let : DifferentialAlgebra Seeds FX :=
    ⟨fun c => GenericPhysicalCentre.deriv_eval (Research6969.NativeSurfaceCount.label z)
      (Research6969.NativeSurfaceCount.label_fixed z) c⟩
  change Differential.deriv (aeval (atX S) f) =
    aeval (atX S) (Differential.mapCoeffs f) +
      aeval (atX S) f.derivative * Differential.deriv (atX S)
  rw [Differential.deriv_aeval_eq]

private theorem law {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive)
    {z : K} {S : K[X]} (graph : jetAt N.poly z S = 0) :
    atMark (den N) z S * Differential.deriv (atX S) = atMark (rhs N) z S := by
  rw [physical_atX]
  have expanded := Polynomial.eq_X_add_C_of_natDegree_le_one (NativeGraphMarks.slope_degree N gp).le
  change eval₂ (eval₂RingHom (graphEval z) (atX S)) (atX S.derivative) N.poly = 0 at graph
  conv at graph => lhs; arg 3; rw [expanded]
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, coe_eval₂RingHom] at graph
  unfold atMark den rhs
  rw [eval₂_neg]
  linear_combination graph

/-- A marked root on the graph satisfies the cleared flow equation, including at singular marks. -/
theorem atMark_eq_zero {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive)
    {f : Equation} {z : K} {S : K[X]} (graph : jetAt N.poly z S = 0)
    (root : atMark f z S = 0) : atMark (flow N f) z S = 0 := by
  have differentiated := chain f z S
  rw [root, map_zero] at differentiated
  have ode := law N gp graph
  simp only [flow, atMark, eval₂_add, eval₂_mul]
  change atMark (den N) z S * atMark (physicalCoeffDerivative f) z S +
    atMark (rhs N) z S * atMark f.derivative z S = 0
  linear_combination -atMark (den N) z S * differentiated - atMark f.derivative z S * ode

/-- The flow row adds at most the graph's ordinate degree. -/
theorem ordinate_le {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (f : Equation) :
    (flow N f).natDegree ≤ f.natDegree + G.graphDegree := by
  have dx : (physicalCoeffDerivative f).natDegree ≤ f.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j above
    rw [physicalCoeffDerivative, Differential.coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt above, map_zero]
  obtain ⟨a,b⟩ := NativeGraphMarks.equation_degrees N gp
  unfold flow
  apply (natDegree_add_le ..).trans
  apply max_le
  · exact natDegree_mul_le.trans ((Nat.add_le_add (a.trans (Nat.sub_le ..)) dx).trans_eq (Nat.add_comm ..))
  · exact natDegree_mul_le.trans ((Nat.add_le_add b ((natDegree_derivative_le f).trans (Nat.sub_le ..))).trans_eq (Nat.add_comm ..))

private theorem deriv_total (c : Seeds) : (Differential.deriv c).totalDegree ≤ c.totalDegree := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_mono
  intro e he
  apply MvPolynomial.mem_support_iff.mpr
  intro vanish
  exact (MvPolynomial.mem_support_iff.mp he) (by rw [GenericPhysicalCentre.deriv_coeff, vanish, map_zero])

private theorem mul_coeff_le {a b : Equation} {u v : ℕ}
    (ha : ∀ i, (a.coeff i).totalDegree ≤ u) (hb : ∀ i, (b.coeff i).totalDegree ≤ v)
    (i : ℕ) : ((a*b).coeff i).totalDegree ≤ u+v := by
  rw [coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (ha j.1) (hb j.2))

/-- Each seed coefficient of the flow row spends only the two original seed caps. -/
theorem seed_le {G : Pade.Row SeedField} (N : Native G) (f : Equation) (i : ℕ) :
    ((flow N f).coeff i).totalDegree ≤ K1_14_4.seedDegree f + K1_14_2_2_2_1.seedDegree N.poly := by
  let v := K1_14_4.seedDegree f
  let w := K1_14_2_2_2_1.seedDegree N.poly
  have fcap := (K1_14_4.seedDegree_le_iff f v).mp le_rfl
  have ncap := (K1_14_2_2_2_1.seedDegree_le N.poly w).mp le_rfl
  have a (j : ℕ) : ((den N).coeff j).totalDegree ≤ w := ncap 1 j
  have b (j : ℕ) : ((rhs N).coeff j).totalDegree ≤ w := by
    simpa only [rhs,coeff_neg,MvPolynomial.totalDegree_neg] using ncap 0 j
  have dx (j : ℕ) : ((physicalCoeffDerivative f).coeff j).totalDegree ≤ v := by
    rw [physicalCoeffDerivative, Differential.coeff_mapCoeffs]
    exact (deriv_total _).trans (fcap j)
  have dy (j : ℕ) : (f.derivative.coeff j).totalDegree ≤ v := by
    rw [coeff_derivative, show (↑j+1 : Seeds) = MvPolynomial.C (↑j+1 : FX) by simp]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa only [MvPolynomial.totalDegree_C,Nat.add_zero] using fcap (j+1))
  rw [flow, coeff_add, Nat.add_comm v w]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (mul_coeff_le a dx i) (mul_coeff_le b dy i))

#print axioms atMark_eq_zero
#print axioms ordinate_le
#print axioms seed_le

end
end Checkpoint.FlowRows

end Merged_CP_FlowRows

-- merge9 module CP_FlowFactorCount
section Merged_CP_FlowFactorCount

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace Checkpoint.FlowFactorCount

noncomputable section

open Polynomial Finset
open K1 (K p)
open K1_14 (Equation Seeds FX atMark atX graphEval jetAt seedEmbedding)
open K1_14_3 (SeedField)
open K1_14_4 (seedDegree seedDegree_le_iff seedDegree_mul)
open Research6966
open PadeNativeQuotient (Native)
open FlowRows (flow)
open scoped Polynomial Classical

/-- A marked root of an irreducible factor preserved by the cleared flow. -/
def survivor {G : Pade.Row SeedField} (N : Native G) (f : Equation) (z : K) (S : K[X]) : Prop :=
  ∃ P : Equation, Irreducible P ∧ P ∣ f ∧ P ∣ flow N P ∧ atMark P z S = 0

private theorem resultant_ne {P Q : Equation} (ir : Irreducible P) (prim : P.IsPrimitive)
    (avoid : ¬P ∣ Q) : P.resultant Q ≠ 0 := by
  let φ : Seeds →+* SeedField := algebraMap Seeds SeedField
  have inj : Function.Injective φ := IsFractionRing.injective Seeds SeedField
  have ir' : Irreducible (P.map φ) := prim.irreducible_iff_irreducible_map_fraction_map.mp ir
  have cop : IsCoprime (P.map φ) (Q.map φ) :=
    ir'.coprime_iff_not_dvd.mpr fun d => avoid (prim.dvd_of_fraction_map_dvd_fraction_map d)
  intro zero
  apply Polynomial.resultant_ne_zero _ _ cop
  rw [Polynomial.natDegree_map_eq_of_injective inj, Polynomial.natDegree_map_eq_of_injective inj,
    Polynomial.resultant_map_map, zero, map_zero]

def charge {G : Pade.Row SeedField} (N : Native G) (f : Equation) : ℕ :=
  (2*f.natDegree+G.graphDegree)*seedDegree f+f.natDegree*K1_14_2_2_2_1.seedDegree N.poly

theorem transverse_count {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive)
    (f : Equation) (ir : Irreducible f) (prim : f.IsPrimitive)
    (ordinate : f.natDegree ≤ 311) (seed : seedDegree f ≤ 6434)
    (degree : G.graphDegree ≤ 6) (graphSeed : K1_14_2_2_2_1.seedDegree N.poly ≤ 2637)
    (T : Finset K) (label : K → K) (inj : Set.InjOn label (T : Set K)) (word : K → K[X])
    (on : ∀ z∈T, jetAt N.poly (label z) (word z)=0)
    (roots : ∀ z∈T, atMark f (label z) (word z)=0)
    (invariant : ¬f ∣ flow N f) :
    T.card ≤ (p+1)*charge N f := by
  let v := seedDegree f
  let w := K1_14_2_2_2_1.seedDegree N.poly
  let Q := flow N f
  have fd : ∀ j (i : Fin 2), (f.coeff j).degreeOf i ≤ v :=
    fun j i => (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((seedDegree_le_iff f v).mp le_rfl j)
  have qd : ∀ j (i : Fin 2), (Q.coeff j).degreeOf i ≤ v+w :=
    fun j i => (MvPolynomial.degreeOf_le_totalDegree _ _).trans (FlowRows.seed_le N f j)
  have qord : Q.natDegree ≤ f.natDegree + G.graphDegree := FlowRows.ordinate_le N gp f
  have positive : f.natDegree ≠ 0 :=
    fun zero => ir.not_isUnit (Research6969.JointOwnership.zero_grade_unit prim zero)
  have bound : Q.natDegree*v + f.natDegree*(v+w) ≤ charge N f := by
    calc
      _ ≤ (f.natDegree+G.graphDegree)*v + f.natDegree*(v+w) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ qord) le_rfl
      _ = _ := by unfold charge; change _ = (2*f.natDegree+G.graphDegree)*v+f.natDegree*w; ring
  have small : Q.natDegree*v + f.natDegree*(v+w) < p := by
    apply lt_of_le_of_lt (b := (311+6)*6434+311*(6434+2637))
    · exact Nat.add_le_add (Nat.mul_le_mul (qord.trans (Nat.add_le_add ordinate degree)) seed)
        (Nat.mul_le_mul ordinate (Nat.add_le_add seed graphSeed))
    · decide
  let send (z : K) : FX := seedEmbedding (label z)
  have embed : Set.InjOn send (T : Set K) := seedEmbedding.injective.comp_injOn inj
  have common := Lower6960.ThirdPole.count_common p (by decide) f Q v v (v+w) (v+w)
    (fun j=>⟨fd j 0, fd j 1⟩) (fun j=>⟨qd j 0, qd j 1⟩) (Or.inl positive)
    (resultant_ne ir prim invariant) small (T.image send) (by
      intro z hz
      obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hz
      refine ⟨atX (word γ),?_,?_⟩
      · rw [eval_map]
        exact roots γ hγ
      · rw [eval_map]
        exact FlowRows.atMark_eq_zero N gp (on γ hγ) (roots γ hγ))
  rw [card_image_of_injOn embed] at common
  apply common.trans
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * charge N f)]
  exact Nat.add_le_add bound (Nat.mul_le_mul_left _ bound)

/-- Pay the marked roots not supported on a flow-preserved irreducible factor
of the same primitive equation. Both the partition and the count use the
actual labels and scalar words. -/
theorem count {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive)
    (f : Equation) (prim : f.IsPrimitive) (ordinate : f.natDegree ≤ 311)
    (seed : seedDegree f ≤ 6434) (degree : G.graphDegree ≤ 6)
    (graphSeed : K1_14_2_2_2_1.seedDegree N.poly ≤ 2637)
    (T : Finset K) (label : K → K) (inj : Set.InjOn label (T : Set K)) (word : K → K[X])
    (on : ∀ z∈T, jetAt N.poly (label z) (word z)=0)
    (roots : ∀ z∈T, atMark f (label z) (word z)=0)
    (avoid : ∀ z∈T, ¬survivor N f (label z) (word z)) :
    T.card ≤ (p+1)*((2*f.natDegree+G.graphDegree)*seedDegree f+
      f.natDegree*K1_14_2_2_2_1.seedDegree N.poly) := by
  change T.card ≤ (p+1)*charge N f
  induction f using WfDvdMonoid.induction_on_irreducible generalizing T with
  | zero => exact False.elim (prim.ne_zero rfl)
  | unit f unit =>
    have empty : T = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      (unit.map (eval₂RingHom (graphEval (label z)) (atX (word z)))).ne_zero (roots z hz)
    simp [empty]
  | mul Q P nz ir ih =>
    have pd : P ∣ P*Q := dvd_mul_right _ _
    have qd : Q ∣ P*Q := dvd_mul_left _ _
    have pprim := Polynomial.isPrimitive_of_dvd prim pd
    have qprim := Polynomial.isPrimitive_of_dvd prim qd
    rw [natDegree_mul ir.ne_zero nz] at ordinate
    rw [seedDegree_mul ir.ne_zero nz] at seed
    let U := T.filter fun z => atMark P (label z) (word z)=0
    let V := T\U
    have us : U ⊆ T := filter_subset _ _
    have vs : V ⊆ T := sdiff_subset
    have avoid_factor {R : Equation} (d : R ∣ P*Q) {z : K} (hz : z∈T) :
        ¬survivor N R (label z) (word z) := by
      rintro ⟨F,irr,div,inv,hit⟩
      exact avoid z hz ⟨F,irr,div.trans d,inv,hit⟩
    have quots (z : K) (hz : z∈V) : atMark Q (label z) (word z)=0 := by
      have both := roots z (vs hz)
      rw [atMark,eval₂_mul] at both
      exact (mul_eq_zero.mp both).resolve_left fun hit =>
        (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨vs hz,hit⟩)
    have pu : U.card≤(p+1)*charge N P := by
      by_cases inv : P ∣ flow N P
      · have empty : U=∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
          avoid z (us hz) ⟨P,ir,pd,inv,(mem_filter.mp hz).2⟩
        simp [empty]
      exact transverse_count N gp P ir pprim (by omega) (by omega) degree graphSeed
        U label (inj.mono us) word (fun z hz=>on z (us hz)) (fun _ hz=>(mem_filter.mp hz).2) inv
    have qv := ih qprim (by omega) (by omega) V (inj.mono vs)
      (fun z hz=>on z (vs hz)) quots (fun _ hz=>avoid_factor qd (vs hz))
    have total : V.card+U.card=T.card := card_sdiff_add_card_eq_card us
    rw [←total]
    refine (Nat.add_le_add qv pu).trans ?_
    rw [←Nat.mul_add]
    apply Nat.mul_le_mul_left
    unfold charge
    rw [natDegree_mul ir.ne_zero nz,seedDegree_mul ir.ne_zero nz]
    nlinarith [Nat.zero_le (P.natDegree*seedDegree Q), Nat.zero_le (Q.natDegree*seedDegree P)]

#print axioms count

end
end Checkpoint.FlowFactorCount

end Merged_CP_FlowFactorCount

-- merge9 module CP_RichFactor
section Merged_CP_RichFactor

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
namespace Checkpoint.RichFactor
noncomputable section
open Finset Polynomial
open K1 (K I p)
open K1_14 (Equation Seeds atMark graphEval atX jetAt)
open K1_14_3 (SeedField)
open K1_14_4 (seedDegree seedDegree_mul)
open KoalaRect (axisDegree)
open Research6966
open scoped Classical Polynomial

abbrev axisCredit : ℕ := 8886433892906
def credit (f : Equation) : ℕ :=
  124918752822840*f.natDegree + 1605290827928*seedDegree f + axisCredit*axisDegree f 1

theorem room : 246191619405606575+axisCredit*3217≤DirectionalPrice.markAllowance := by decide

private theorem add_credit {f g : Equation} (fn : f≠0) (gn : g≠0) :
    credit (f*g)=credit f+credit g := by
  simp only [credit,natDegree_mul fn gn,seedDegree_mul fn gn,KoalaRect.axisDegree_mul fn gn,Nat.mul_add]
  omega

private theorem small {e v b : ℕ} (pos : 0<e) (low : e≤24) (axis : b≤3217) (sum : b≤v) :
    DirectionalPrice.localTariff e v b≤124918752822840*e+1605290827928*v+axisCredit*b := by
  unfold DirectionalPrice.localTariff
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_right _ _)) _).trans
  interval_cases e <;> norm_num [DirectionalPrice.rate,Lower6960.MarkedEvaluation.rate,K1.p,axisCredit] <;> omega

private theorem transverse {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (f : Equation)
    (eye : f.natDegree≤311) (graph : G.graphDegree≤6) (w : K1_14_2_2_2_1.seedDegree N.poly≤2637) :
    (p+1)*FlowFactorCount.charge N f≤credit f := by
  have cap : 2*f.natDegree+G.graphDegree≤628 := by omega
  have h := Nat.add_le_add (Nat.mul_le_mul_right (seedDegree f) cap) (Nat.mul_le_mul_left f.natDegree w)
  unfold FlowFactorCount.charge credit
  apply (Nat.mul_le_mul_left (p+1) h).trans
  change 2130706434*(628*seedDegree f+f.natDegree*2637)≤_
  rw [Nat.mul_add]
  omega

/-- If a product is over its additive credit, one of its irreducible
factors is over its own credit on words actually vanishing on that factor. -/
private theorem select_factor (label : K→K) (s : K→K[X]) (H : Equation) (hn : H≠0) (T : Finset K)
    (roots : ∀ z∈T,atMark H (label z) (s z)=0) (large : credit H<T.card) :
    ∃ (f : Equation) (V : Finset K), Irreducible f ∧ f∣H ∧ V⊆T ∧
      (∀ z∈V, atMark f (label z) (s z)=0) ∧ credit f<V.card := by
  classical
  induction H using WfDvdMonoid.induction_on_irreducible generalizing T with
  | zero => contradiction
  | unit H unit =>
    have empty : T=∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      (unit.map (eval₂RingHom (graphEval (label z)) (atX (s z)))).ne_zero (roots z hz)
    simp [empty] at large
  | mul Q P nz ir ih =>
    let U:=T.filter fun z=>atMark P (label z) (s z)=0
    have us : U⊆T := filter_subset ..
    by_cases paid : U.card≤credit P
    · let V:=T\U
      have vs : V⊆T := sdiff_subset
      have total : V.card+U.card=T.card := card_sdiff_add_card_eq_card us
      rw [add_credit ir.ne_zero nz] at large
      obtain ⟨f,R,irr,div,sub,hit,big⟩ := ih nz V (fun z hz=>by
        have root := roots z (vs hz)
        rw [atMark,eval₂_mul] at root
        exact (mul_eq_zero.mp root).resolve_left fun h=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨vs hz,h⟩))
        (by omega)
      exact ⟨f,R,irr,div.trans (dvd_mul_left ..),sub.trans vs,hit,big⟩
    · exact ⟨P,U,ir,dvd_mul_right ..,us,fun _ hz=>(mem_filter.mp hz).2,lt_of_not_ge paid⟩

structure Witness {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G)
    (H : Equation) (T : Finset K) (label : K→K) (s : K→K[X]) where
  factor : Equation
  marks : Finset K
  irreducible : Irreducible factor
  divides : factor∣H
  subset : marks⊆T
  roots : ∀ z∈marks, atMark factor (label z) (s z)=0
  graph : ∀ z∈marks, jetAt N.poly (label z) (s z)=0
  excess : credit factor<marks.card
  invariant : factor∣FlowRows.flow N factor
  grade : 25≤factor.natDegree
  cost : factor.natDegree<64 →
    credit factor<DirectionalPrice.localTariff factor.natDegree (seedDegree factor) (axisDegree factor 1)

theorem of_excess {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (deg : G.graphDegree≤6) (w : K1_14_2_2_2_1.seedDegree N.poly≤2637)
    {recv : I→K} {s : K→K[X]} {Γ T : Finset K} (W : RetainedShortening.Word 179720 133399 recv s Γ)
    (label : K→K) (inj : Function.Injective label) (sub : T⊆Γ) (H : Equation) (prim : H.IsPrimitive)
    (sep : (H.map (algebraMap Seeds SeedField)).Separable) (g : H.natDegree≤311)
    (v : seedDegree H≤6434) (ax : axisDegree H 1≤3217)
    (roots : ∀ z∈T,atMark H (label z) (s z)=0) (law : ∀ z∈T, jetAt N.poly (label z) (s z)=0)
    (large : credit H<T.card) : Nonempty (Witness N H T label s) := by
  classical
  obtain ⟨f,V,ir,div,inside,on,big⟩ := select_factor label s H prim.ne_zero T roots large
  obtain ⟨b,eq⟩ := div
  have bn := right_ne_zero_of_mul (eq ▸ prim.ne_zero)
  have dvd : f∣H := ⟨b,eq⟩
  have fp := Polynomial.isPrimitive_of_dvd prim dvd
  have pos : 0<f.natDegree := Nat.pos_of_ne_zero fun zero =>
    ir.not_isUnit (Research6969.JointOwnership.zero_grade_unit fp zero)
  rw [eq,natDegree_mul ir.ne_zero bn] at g
  rw [eq,seedDegree_mul ir.ne_zero bn] at v
  rw [eq,KoalaRect.axisDegree_mul ir.ne_zero bn] at ax
  rw [eq,Polynomial.map_mul] at sep
  have high : f∣FlowRows.flow N f := by
    by_contra exclude
    have paid := FlowFactorCount.transverse_count N gp f ir fp (by omega) (by omega) deg w V label inj.injOn
      s (fun z hz=>law z (inside hz)) on exclude
    exact big.not_ge (paid.trans (transverse N f (by omega) deg w))
  have cost (hi : f.natDegree<64) := big.trans_le (DirectionalPrice.count_local W (inside.trans sub) label inj
    f pos hi sep.of_mul_left (v:=seedDegree f) le_rfl (by omega) (b:=axisDegree f 1) le_rfl on)
  have lower : 25≤f.natDegree := by
    by_contra! low
    have av : axisDegree f 1≤seedDegree f := (KoalaRect.axisDegree_le_iff ..).mpr fun j =>
      (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((K1_14_4.seedDegree_le_iff ..).mp le_rfl j)
    exact (cost (by omega)).not_ge (small pos (by omega) (by omega) av)
  exact ⟨⟨f,V,ir,dvd,inside,on,fun z hz=>law z (inside hz),big,high,lower,cost⟩⟩

#print axioms of_excess
end
end Checkpoint.RichFactor

end Merged_CP_RichFactor

-- merge9 module CP_GraphPayment
section Merged_CP_GraphPayment

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Checkpoint.GraphPayment
noncomputable section
open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet Equation Seeds FX atMark graphEval atX jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open Research6966 Research6969.JointProjection
open LightPacketGeometry (Model Family OnSurface label_injective word)
open LightPacket (Packet)
open scoped Classical

abbrev HardFactor {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (f : Equation)
    (Γ : Finset K) (label : K→K) (s : K→Polynomial K) :=
  { R : RichFactor.Witness N f Γ label s //
    (G.graphDegree=3 → R.factor.natDegree≤82) ∧ (G.graphDegree=4 → R.factor.natDegree≤36) }

private theorem axis_budget {e v b : ℕ} (pos : 0<e)
    (window : (e≤26 ∧ b≤2844) ∨ (e≤36 ∧ b≤1437) ∨ (e≤63 ∧ b≤492)) (total : b≤v) :
    246191619405606575+DirectionalPrice.localTariff e v b ≤ DirectionalPrice.markAllowance+
      124918752822840*e+1605290827928*v := by
  unfold DirectionalPrice.localTariff
  have edge := Nat.add_le_add_right (Nat.mul_le_mul_left
    (DirectionalPrice.rate (max 3 e)+(2*e-1)) (min_le_right (p*v) (p*b+v))) ((max 3 e-1)*e)
  apply (Nat.add_le_add_left edge _).trans
  rcases window with ⟨grade,axis⟩ | ⟨grade,axis⟩ | ⟨grade,axis⟩ <;>
    interval_cases e <;> norm_num [DirectionalPrice.rate,Lower6960.MarkedEvaluation.rate,K1.p,DirectionalPrice.markAllowance] <;> omega

private theorem middle_five (i : Fin 6) {w : ℕ} (deg : i.val+1=5)
    (lo : SmallGraph.width i<w) (hi : w<GraphOnDegree.seedFloor i) : 6≤w ∧ w≤827 := by
  fin_cases i <;> simp [SmallGraph.width,GraphOnDegree.seedFloor] at * <;> omega

private theorem middle_four (i : Fin 6) {w : ℕ} (deg : i.val+1=4)
    (lo : SmallGraph.width i<w) (hi : w<GraphOnDegree.seedFloor i) : 8≤w ∧ w≤394 := by
  fin_cases i <;> simp [SmallGraph.width,GraphOnDegree.seedFloor] at * <;> omega

private theorem middle_three (i : Fin 6) {w : ℕ} (deg : i.val+1=3)
    (hi : w<GraphOnDegree.seedFloor i) : w≤226 := by
  fin_cases i <;> simp [GraphOnDegree.seedFloor] at * <;> omega

private theorem axis_factor {a b : Equation} (bn : b≠0) (ab : a∣b) :
    axisDegree a 1 ≤ axisDegree b 1 := by
  obtain ⟨d,eq⟩ := ab
  have nz := eq ▸ bn
  rw [eq,KoalaRect.axisDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
  omega

private theorem count_factor {u : P1.Words} {del : Finset I} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (hi : M.overhead.toNat≤2328) (sub : T⊆Γ) (f : Equation)
    (prim : f.IsPrimitive) (sep : (f.map (algebraMap Seeds SeedField)).Separable)
    (low : f.natDegree≤24) (vc : seedDegree f≤6434) (ax : axisDegree f 1≤3217)
    (roots : ∀ z∈T,atMark f (M.label z) (F.scalar z)=0) :
    T.card≤DirectionalPrice.tariff f.natDegree (seedDegree f) := by
  by_cases zero : f.natDegree=0
  · have unit := Research6969.JointOwnership.zero_grade_unit prim zero
    have stop : T=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (unit.map (eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z)))).ne_zero (roots z hz)
    rw [stop,card_empty]
    exact Nat.zero_le _
  have A := LightPacketRates.fixed_word F hi (subset_refl Γ)
  have W : RetainedShortening.Word 179720 133399 M.word F.scalar Γ := ⟨A.distinct,A.degree,A.hits⟩
  exact DirectionalPrice.count W sub M.label (label_injective M) f (Nat.pos_of_ne_zero zero) low
    sep le_rfl vc ax roots

/-- Every off-graph charge through degree nine is covered by the original
prefix credits, even with unrestricted distribution between the seed axes. -/
private theorem off_credit {e v : ℕ} (le : e≤9) (pos : 0<e) :
    DirectionalPrice.tariff e v ≤ 1605290827928*v+124918752822840*e := by
  unfold DirectionalPrice.tariff DirectionalPrice.localTariff
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left _ _)) _).trans
  interval_cases e <;> norm_num [Lower6960.MarkedEvaluation.rate,K1.p] <;> omega

private theorem graph_payment {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D} (P : Packet F crt)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (i : Fin 6) (degree : G.graphDegree=i.val+1)
    (control : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 10)
    (project : ProjectedProduct P.parents P.equation) (large : 24<P.equation.natDegree)
    (paidCase : GraphOnDegree.seedFloor i≤K1_14_2_2_2_1.seedDegree N.poly ∨
      (G.graphDegree≤2 ∧ K1_14_2_2_2_1.seedDegree N.poly≤147) ∨
      (3≤G.graphDegree ∧ K1_14_2_2_2_1.seedDegree N.poly≤SmallGraph.width i) ∨
      (K1_14_2_2_2_1.seedDegree N.poly≤2637 ∧
        ¬Nonempty (HardFactor N P.equation Γ M.label F.scalar)) ∨
      ((4≤G.graphDegree ∨ (G.graphDegree=3 ∧ 21≤PadeNativeQuotient.axis N.poly 1)) ∧
        SmallGraph.width i<K1_14_2_2_2_1.seedDegree N.poly ∧
        K1_14_2_2_2_1.seedDegree N.poly<GraphOnDegree.seedFloor i) ∨
      (G.graphDegree=3 ∧ K1_14_2_2_2_1.seedDegree N.poly≤226 ∧ PadeNativeQuotient.axis N.poly 1≤20 ∧
        (∀ j i,(D.block j).eval (K1_14_1.nodeL i)≠0) ∧
        ∀ z∈Γ,K1_14_1.MarkResidues D (M.label z) (F.scalar z))) :
    Γ.card≤DirectionalPrice.markAllowance := by
  classical
  obtain ⟨H,J,on,off,offDeg,_⟩ := NearTerminal.partition P.geometry project 10 (by omega) N gp control
  change Research6969.JointProjection.Product (NearBook.outside N.poly P.parents) J at off
  have union : NearBook.outside N.poly P.parents ∪ NearBook.owning N.poly P.parents=P.parents := by
    ext q
    simp only [NearBook.outside,NearBook.owning,mem_union,mem_filter]
    tauto
  obtain ⟨Q,eq,dvd,qn,deg,sep⟩ := Research6969.JointProjection.exclusive off (Or.inl on.1) (union ▸ P.projected)
  have jn := off.primitive.ne_zero
  have seed : seedDegree J + seedDegree Q = seedDegree P.equation := by
    rw [eq,K1_14_4.seedDegree_mul jn qn]
  have seedMax := P.seedCap
  have lowJ : J.natDegree≤9 := by rw [degree] at offDeg; omega
  have axisJ := (axis_factor project.primitive.ne_zero (eq ▸ dvd_mul_right J Q)).trans P.axisCap
  have axisQ := (axis_factor project.primitive.ne_zero (eq ▸ dvd_mul_left Q J)).trans P.axisCap
  let val (z : K) : Equation→+*FX := eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  let rem := Γ\P.paid
  let offLabels := rem.filter (fun z=>val z J=0)
  let rest := rem\offLabels
  have offSub : offLabels⊆rem := filter_subset ..
  have remainSub : rem⊆Γ := sdiff_subset
  have restSub : rest⊆rem := sdiff_subset
  have size := card_sdiff_add_card_eq_card offSub
  change rest.card+offLabels.card=rem.card at size
  have σ : Γ.card≤rem.card+P.paid.card := card_le_card_sdiff_add_card
  have offCount := count_factor F hi (offSub.trans remainSub) J off.primitive off.separable
    (by omega) (by omega) axisJ (fun z hz=>(mem_filter.mp hz).2)
  have offNet : offLabels.card≤1605290827928*seedDegree J+124918752822840*J.natDegree := by
    by_cases j0 : J.natDegree=0
    · have unit := Research6969.JointOwnership.zero_grade_unit off.primitive j0
      have empty : offLabels=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact (unit.map (val z)).ne_zero (mem_filter.mp hz).2
      rw [empty,card_empty]
      exact Nat.zero_le _
    · exact offCount.trans (off_credit lowJ (Nat.pos_of_ne_zero j0))
  have roots (z : K) (hz : z∈rest) :
      val z Q=0 ∧ ∃ q : Surface, N.poly∈q.asIdeal ∧ OnSurface F q z := by
    obtain ⟨hrem,away⟩ := mem_sdiff.mp hz
    have miss : val z J≠0 := fun zero=>away (mem_filter.mpr ⟨hrem,zero⟩)
    obtain ⟨mem,unpaid⟩ := mem_sdiff.mp hrem
    obtain ⟨q,hq,mark⟩ := (P.covers z mem).resolve_left unpaid
    have fromMark {f : Equation} (inside : C f∈q.asIdeal) : val z f=0 := by
      simpa only [val,jetAt,eval₂_C,coe_eval₂RingHom] using mark (C f) inside
    have zero := fromMark (project.vanishes q hq)
    rw [eq,map_mul] at zero
    refine ⟨(mul_eq_zero.mp zero).resolve_left miss,q,?_,mark⟩
    by_contra no
    exact miss (fromMark (off.vanishes (mem_filter.mpr ⟨hq,no⟩)))
  have bill := P.bill
  have spread := OwnedSpread.bound_optimized crt (word M) lo hi N gp on P.geometry P.terminal
  have qle := natDegree_le_of_dvd dvd on.1.primitive.ne_zero
  rcases paidCase with high | ⟨quadratic,width⟩ | ⟨nonlinear,width⟩ | ⟨width,noFactor⟩ |
    ⟨upper,wl,wh⟩ | ⟨cubic,seeded,axis,nodes,res⟩
  · have bound := GraphOnDegree.bound crt (word M) lo hi N gp i degree high on P.geometry P.terminal
    have qcap := (natDegree_le_of_dvd dvd on.1.primitive.ne_zero).trans bound
    have positive : 0<Q.natDegree := by omega
    have qcount := count_factor F hi (restSub.trans remainSub) Q
      (Research6969.JointProjection.remainder (Or.inl on.1) dvd).1 sep qcap (by omega)
      axisQ (fun z hz=>(roots z hz).1)
    have pay := DirectionalPrice.budget positive qcap (show seedDegree Q≤6434 by omega)
    unfold DirectionalPrice.prefixFee DirectionalPrice.seedCredit DirectionalPrice.ordinateCredit at pay
    omega
  · have qcount := LightPacketQuadratic.graph_price M F rest (restSub.trans remainSub) (by omega) (by omega)
      N.poly (NativeGraphMarks.slope_degree N gp) ((HelperWeightCap.native_degree N gp).le.trans quadratic)
      width (fun z hz=>by obtain ⟨q,owns,mark⟩ := (roots z hz).2; exact mark N.poly owns)
    unfold DirectionalPrice.markAllowance
    omega
  · have count := SmallGraph.count F (restSub.trans remainSub) hi N gp i degree (by omega) width Q qn
      (by omega) (by omega) (fun z hz=>(roots z hz).1) (fun z hz=>(roots z hz).2)
    omega
  · have fit : rest.card≤RichFactor.credit Q := by
      by_contra! excess
      have wordData := LightPacketRates.fixed_word F hi (subset_refl Γ)
      have W : RetainedShortening.Word 179720 133399 M.word F.scalar Γ :=
        ⟨wordData.distinct,wordData.degree,wordData.hits⟩
      have grade := P.ordinateCap
      obtain ⟨R⟩ := RichFactor.of_excess N gp (by omega) width W M.label (label_injective M)
        (restSub.trans remainSub) Q (Research6969.JointProjection.remainder (Or.inl on.1) dvd).1 sep
        (by omega) (by omega) axisQ (fun z hz=>(roots z hz).1)
        (fun z hz=>by obtain ⟨q,owns,hit⟩ := (roots z hz).2; exact hit N.poly owns) excess
      apply noFactor
      have fdeg := natDegree_le_of_dvd R.divides qn
      exact ⟨⟨⟨R.factor,R.marks,R.irreducible,R.divides.trans (eq ▸ dvd_mul_left ..),
        R.subset.trans (restSub.trans remainSub),R.roots,R.graph,R.excess,R.invariant,R.grade,R.cost⟩,
        fun d=>(fdeg.trans qle).trans (Nat.le_of_lt_succ (spread.1 d)),
        fun d=>(fdeg.trans qle).trans (Nat.le_of_lt_succ (spread.2.1 d))⟩⟩
    have pool := RichFactor.room
    have axisRoom := Nat.mul_le_mul_left RichFactor.axisCredit axisQ
    unfold RichFactor.credit at fit
    omega
  · have pos : 0<Q.natDegree := by omega
    by_cases low : G.graphDegree≤5
    · have wins : (Q.natDegree≤26 ∧ axisDegree Q 1≤2844) ∨
          (Q.natDegree≤36 ∧ axisDegree Q 1≤1437) ∨ (Q.natDegree≤63 ∧ axisDegree Q 1≤492) := by
        rcases upper with old | ⟨three,k⟩
        case inr =>
          have ceiling := middle_three i (degree.symm.trans three) wh
          rcases GraphAxes.cubic crt (word M) lo hi N gp three k ceiling on P.geometry P.terminal with ⟨g,b⟩ | ⟨g,b⟩
          · exact Or.inr (Or.inr ⟨qle.trans g,(axis_factor on.1.primitive.ne_zero dvd).trans b⟩)
          · exact Or.inr (Or.inl ⟨qle.trans g,((axis_factor on.1.primitive.ne_zero dvd).trans b).trans (by decide)⟩)
        by_cases five : G.graphDegree=5
        · obtain ⟨l,r⟩ := middle_five i (degree.symm.trans five) wl wh
          have ax := QuintAxis.bound crt (word M) lo hi N gp five l r on P.geometry P.terminal
          exact Or.inl ⟨qle.trans (Nat.le_of_lt_succ (spread.2.2.1 five)),(axis_factor on.1.primitive.ne_zero dvd).trans ax⟩
        · have four : G.graphDegree=4 := by omega
          obtain ⟨l,r⟩ := middle_four i (degree.symm.trans four) wl wh
          have ax := GraphAxes.quart crt (word M) lo hi N gp four l r on P.geometry P.terminal
          exact Or.inr (Or.inl ⟨qle.trans (Nat.le_of_lt_succ (spread.2.1 four)),(axis_factor on.1.primitive.ne_zero dvd).trans ax⟩)
      have av : axisDegree Q 1≤seedDegree Q := (KoalaRect.axisDegree_le_iff ..).mpr fun j =>
        (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((K1_14_4.seedDegree_le_iff ..).mp le_rfl j)
      have wordData := LightPacketRates.fixed_word F hi (subset_refl Γ)
      have W : RetainedShortening.Word 179720 133399 M.word F.scalar Γ :=
        ⟨wordData.distinct,wordData.degree,wordData.hits⟩
      have count := DirectionalPrice.count_local W (restSub.trans remainSub) M.label (label_injective M)
        Q pos (by omega) sep (v:=seedDegree Q) le_rfl (by omega) (b:=axisDegree Q 1) le_rfl
        (fun z hz=>(roots z hz).1)
      have pay := axis_budget pos wins av
      omega
    · have small := spread.2.2.2 (by omega)
      have count := count_factor F hi (restSub.trans remainSub) Q
        (Research6969.JointProjection.remainder (Or.inl on.1) dvd).1 sep (by omega) (by omega)
        axisQ (fun z hz=>(roots z hz).1)
      have pay := DirectionalPrice.budget pos (by omega) (show seedDegree Q≤6434 by omega)
      unfold DirectionalPrice.prefixFee DirectionalPrice.seedCredit DirectionalPrice.ordinateCredit at pay
      omega
  · by_cases low : Q.natDegree≤24
    · have pos : 0<Q.natDegree := by omega
      have count := count_factor F hi (restSub.trans remainSub) Q
        (Research6969.JointProjection.remainder (Or.inl on.1) dvd).1 sep low (by omega)
        axisQ (fun z hz=>(roots z hz).1)
      have pay := DirectionalPrice.budget pos low (show seedDegree Q≤6434 by omega)
      unfold DirectionalPrice.prefixFee DirectionalPrice.seedCredit DirectionalPrice.ordinateCredit at pay
      omega
    · have count := CubicPayment.invoice F (restSub.trans remainSub) crt lo hi N gp cubic seeded axis
        nodes res on P.geometry P.terminal Q dvd (by omega) (by omega) sep
        (fun z hz=>(roots z hz).1) (fun z hz=>(roots z hz).2)
      have tight := P.tightBill
      omega

private theorem small_floor (i : Fin 6) (small : i.val+1≤2) : GraphOnDegree.seedFloor i≤148 := by
  fin_cases i <;> first | decide | (simp at small)

/-- An oversized light-quadratic packet needs a genuinely higher graph:
degrees one and two are fully paid at every seed width. -/
theorem remaining {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D} (P : Packet F crt)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328) (above : DirectionalPrice.markAllowance<Γ.card) :
    ∃ (G : Pade.Row SeedField) (N : PadeNativeQuotient.Native G) (i : Fin 6), G.primitive ∧
      G.graphDegree=i.val+1 ∧ G.graphDegree=3 ∧ PadeNativeQuotient.axis N.poly 1≤20 ∧
      SmallGraph.width i < K1_14_2_2_2_1.seedDegree N.poly ∧
      K1_14_2_2_2_1.seedDegree N.poly < GraphOnDegree.seedFloor i ∧
      Nonempty (HardFactor N P.equation Γ M.label F.scalar) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 10 := by
  classical
  obtain ⟨G,gp,cap,control⟩ := (P.count_or_graph lo hi).resolve_left above.not_ge
  obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
  have pos : 0<G.graphDegree := by
    unfold Pade.Row.graphDegree
    exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  let i : Fin 6 := ⟨G.graphDegree-1,by omega⟩
  have equal : G.graphDegree=i.val+1 := by dsimp [i]; omega
  have highGrade : 24<P.equation.natDegree := by
    by_contra! small
    let T := Γ\P.paid
    have count := count_factor F hi (show T⊆Γ from sdiff_subset) P.equation P.projected.primitive
      P.projected.separable small P.seedCap P.axisCap (fun z hz=>by
        obtain ⟨mem,out⟩ := mem_sdiff.mp hz
        obtain ⟨q,hq,owns⟩ := (P.covers z mem).resolve_left out
        simpa only [jetAt,atMark,eval₂_C,coe_eval₂RingHom] using
          owns (C P.equation) (P.projected.vanishes hq))
    by_cases zero : P.equation.natDegree=0
    · rcases P.projected with proj|⟨empty,_⟩
      · exact (zero ▸ proj.positive).false
      · have sub : Γ⊆P.paid := by
          intro z hz
          exact (P.covers z hz).resolve_right (by simp [empty])
        have sizes := card_le_card sub
        have invoice := P.bill
        unfold DirectionalPrice.markAllowance at above
        omega
    have pay := DirectionalPrice.budget (Nat.pos_of_ne_zero zero) small P.seedCap
    have size : Γ.card≤T.card+P.paid.card := card_le_card_sdiff_add_card
    have bill := P.bill
    unfold DirectionalPrice.prefixFee DirectionalPrice.ordinateCredit DirectionalPrice.seedCredit at pay
    omega
  have proj : ProjectedProduct P.parents P.equation := P.projected.resolve_right (fun ⟨_,one⟩=>by
    rw [one,natDegree_one] at highGrade; omega)
  have denied := fun caseProof => above.not_ge (graph_payment P lo hi N gp i equal control proj highGrade caseProof)
  have narrow : K1_14_2_2_2_1.seedDegree N.poly < GraphOnDegree.seedFloor i :=
    lt_of_not_ge (fun h => denied (Or.inl h))
  have highGraph : 3≤G.graphDegree := by
    by_contra! small
    have bound := small_floor i (by omega)
    exact denied (Or.inr (Or.inl ⟨by omega,by omega⟩))
  have wide : SmallGraph.width i < K1_14_2_2_2_1.seedDegree N.poly :=
    lt_of_not_ge (fun h => denied (Or.inr (Or.inr (Or.inl ⟨highGraph,h⟩))))
  have ceiling : ∀ j : Fin 6, GraphOnDegree.seedFloor j≤2638 := by decide
  have fit := ceiling i
  have smallGraph : G.graphDegree≤3 := by
    by_contra! upper
    exact denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl upper,wide,narrow⟩)))))
  have cubic := le_antisymm smallGraph highGraph
  have lowAxis : PadeNativeQuotient.axis N.poly 1≤20 := by
    by_contra! upper
    exact denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨cubic,upper⟩,wide,narrow⟩)))))
  have rich : Nonempty (HardFactor N P.equation Γ M.label F.scalar) := by
    by_contra none
    exact denied (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,none⟩))))
  exact ⟨G,N,i,gp,equal,cubic,lowAxis,wide,narrow,rich,control⟩

/-- All labels of a real packet fit, including every cubic width on its
owning parents. -/
theorem packet_count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D} (P : Packet F crt)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (K1_14_1.nodeL i)≠0)
    (res : ∀ z∈Γ,K1_14_1.MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card≤DirectionalPrice.markAllowance := by
  classical
  by_contra! above
  obtain ⟨G,N,i,gp,eq,cubic,axis,_,narrow,⟨w⟩,control⟩ := remaining P lo hi above
  have upper := middle_three i (eq.symm.trans cubic) narrow
  have grade := w.val.grade.trans (natDegree_le_of_dvd w.val.divides P.projected.primitive.ne_zero)
  have active := P.projected.resolve_right (fun ⟨_,one⟩=>by rw [one,natDegree_one] at grade; omega)
  apply above.not_ge
  apply graph_payment P lo hi N gp i eq control active (by omega)
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cubic,upper,axis,nodes,res⟩))))

theorem selected_quadratic_count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (K1_14_1.nodeL i)≠0)
    (res : ∀ z∈Γ,K1_14_1.MarkResidues D (M.label z) (F.scalar z))
    {A : Jet} (known : Lower6960.PrefixRows.Common
      (K1_14_1.evaluated crt (word M) LightRows.outer (LightRows.top M.overhead.toNat-1)) A)
    (quadratic : K1_14_2_2_2_1.jetDegree A=2) : Γ.card≤DirectionalPrice.markAllowance := by
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt known.1 known.2.1
  obtain ⟨P⟩ := LightPacket.packet_of_selected_quadratic F crt lo hi nodes res known quadratic phys
  exact packet_count P lo hi nodes res

/-- Locate the outstanding graph on the same parents as the actual selected
quadratic and the paid prefix. -/
theorem selected {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (noPole : ∀ j i, (D.block j).eval (K1_14_1.nodeL i) ≠ 0)
    (residues : ∀ z∈Γ, K1_14_1.MarkResidues D (M.label z) (F.scalar z))
    {A : Jet} (known : Lower6960.PrefixRows.Common
      (K1_14_1.evaluated crt (word M) LightRows.outer (LightRows.top M.overhead.toNat-1)) A)
    (quadratic : K1_14_2_2_2_1.jetDegree A=2) :
    Γ.card≤DirectionalPrice.markAllowance ∨
      ∃ (P : Packet F crt) (G : Pade.Row SeedField) (N : PadeNativeQuotient.Native G) (i : Fin 6),
        G.primitive ∧ G.graphDegree=i.val+1 ∧ G.graphDegree=3 ∧ PadeNativeQuotient.axis N.poly 1≤20 ∧
        SmallGraph.width i < K1_14_2_2_2_1.seedDegree N.poly ∧
        K1_14_2_2_2_1.seedDegree N.poly < GraphOnDegree.seedFloor i ∧
        Nonempty (HardFactor N P.equation Γ M.label F.scalar) ∧
        Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 10 := by
  by_cases paid : Γ.card≤DirectionalPrice.markAllowance
  · exact Or.inl paid
  obtain ⟨physical⟩ := HelperPhysicalModel.exists_model crt known.1 known.2.1
  obtain ⟨P⟩ := LightPacket.packet_of_selected_quadratic F crt lo hi noPole residues known quadratic physical
  exact Or.inr ⟨P,remaining P lo hi (Nat.lt_of_not_ge paid)⟩

/-- An oversized marked family supplies its own regular chart. Either its
actual outer space has no common quadratic, or a middle-width nonlinear
graph occurs on the very parents charged by its prefix. -/
theorem of_family {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (above : DirectionalPrice.markAllowance<Γ.card) :
    ∃ (D : PoleData M.overhead.toNat) (crt : CRTLift D),
      (∀ j i, (D.block j).eval (K1_14_1.nodeL i) ≠ 0) ∧
      (∀ z∈Γ, K1_14_1.MarkResidues D (M.label z) (F.scalar z)) ∧
      ((∀ A : Jet, Lower6960.PrefixRows.Common
        (K1_14_1.evaluated crt (word M) LightRows.outer (LightRows.top M.overhead.toNat-1)) A →
        K1_14_2_2_2_1.jetDegree A≠2) ∨
       ∃ (P : Packet F crt) (G : Pade.Row SeedField) (N : PadeNativeQuotient.Native G) (i : Fin 6),
         G.primitive ∧ G.graphDegree=i.val+1 ∧ G.graphDegree=3 ∧ PadeNativeQuotient.axis N.poly 1≤20 ∧
         SmallGraph.width i < K1_14_2_2_2_1.seedDegree N.poly ∧
         K1_14_2_2_2_1.seedDegree N.poly < GraphOnDegree.seedFloor i ∧
         Nonempty (HardFactor N P.equation Γ M.label F.scalar) ∧
         Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 10) := by
  classical
  obtain ⟨D,⟨crt⟩,nodes,res⟩ := PoleChart.of_family M F
  refine ⟨D,crt,nodes,res,?_⟩
  by_cases none : ∀ A : Jet, Lower6960.PrefixRows.Common
      (K1_14_1.evaluated crt (word M) LightRows.outer (LightRows.top M.overhead.toNat-1)) A →
      K1_14_2_2_2_1.jetDegree A≠2
  · exact Or.inl none
  push Not at none
  obtain ⟨A,chosen,degree⟩ := none
  exact Or.inr ((selected F crt lo hi nodes res chosen degree).resolve_left above.not_ge)

#print axioms remaining
#print axioms packet_count
#print axioms selected_quadratic_count
#print axioms selected
#print axioms of_family
end
end Checkpoint.GraphPayment

end Merged_CP_GraphPayment

-- merge9 module CP_Batch_PairedHelperTariff_6092df6b864e05af
section Merged_CP_Batch_PairedHelperTariff_6092df6b864e05af

/- Transported from Checkpoint.PairedHelperTariff. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

namespace Checkpoint.PairedHelperTariff
noncomputable section

open Finset Polynomial
open K1 (K I p node)
open K1_14 (Jet L jetAt liftPoly)
open K1_14_1 (nodeL CRTLift PoleData evaluated MarkResidues)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Research6975.HighPoleChart
open Research6977
open Research6977.SingularRay (Usable term)
open Research6977.AlternativeSource (NodeAux order weight)
open Research6977.LineRank (Box Layers)
open Research6977.LineSource (Coeffs dimLT)
open scoped Polynomial Classical

private abbrev cfg : MixedContactSource.Shape :=
  ⟨⟨2,3,10,200000000000,12*(p+1),by decide,by decide⟩,2,by decide,by decide,by decide⟩

private theorem budget {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] (r h e : ℕ)
    (active : Finset κ) (size : Fintype.card ι = r) (other : Fintype.card κ + r = 262144)
    (num : Fintype.card κ ≤ active.card) (lo : 2295 ≤ h) (en : h ≤ e) :
    Module.finrank k (MixedContactSource.Outputs cfg k ι κ e) <
      Module.finrank k (MixedContactSource.Inputs cfg k ι κ active r h e) := by
  have pos := card_le_univ active
  all_goals simp only [MixedContactSource.Outputs,MixedContactSource.Inputs,MixedContactSource.Source,MixedContactSource.Read,
    NodeAux,Layers,Box,Coeffs,ContactBasis.Witness,
    Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,dimLT,sum_const,card_univ,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,mul_one,size]
  all_goals simp only [MixedContactSource.Shape.axis,MixedContactSource.width,order,cfg,ContactBasis.Shape.order,ContactBasis.Shape.top,
    Nat.reduceAdd,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_unique,Finset.sum_singleton]
  all_goals simp only [show (default:Fin 1)=0 from rfl,show weight 0=1 from rfl,show weight (Fin.succ (0:Fin 1))=2130706433 from rfl,
    show p=2130706433 from rfl,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.mul_one,Nat.mul_assoc,Nat.cast_id,Nat.cast_ofNat,Nat.mul_zero,Nat.zero_mul,Nat.sub_zero]
  all_goals simp only [Fin.val_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.mul_zero,Nat.zero_mul,Nat.sub_zero] at *
  all_goals omega

private theorem price_law {top : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (T : Finset K) (sub : T⊆Γ)
    (lo : 2295≤M.overhead) (hi : M.overhead≤2328) (A B : Law L)
    (sa : seedCap A (12)) (sb : seedCap B (12)) (ya : A.natDegree≤1) (yb : B.natDegree≤2)
    (primitive : ∀ x : L, atCentre x A≠0 ∨ atCentre x B≠0)
    (law : ∀ z∈T, jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0) :
    T.card≤173200000000090 := by
  let φ := algebraMap K L
  let J := univ.filter fun i : I => ¬Usable A B (nodeL i) (φ (M.word i))
  let O := univ\J
  let active : Finset O := univ
  have rad (i : J) : ¬Usable A B (nodeL i.val) (φ (M.word i.val)) :=
    (mem_filter.mp i.property).2
  have regular (i : active) : Usable A B (nodeL i.val.val) (φ (M.word i.val.val)) := by
    by_contra no
    exact (mem_sdiff.mp i.val.property).2 (mem_filter.mpr ⟨mem_univ _,no⟩)
  have atDeep (i : J) := DeepFiber.alternative_with (12) (by decide) M F T A B i.val 1 ya yb sb
    (primitive _) (RadialTemplate.first (rad i)) (rad i) law
  choose G cancel miss using atDeep
  have atRegular (i : active) := regular i
  choose D atNode using fun i : active => MixedContact.direction_at cfg.toShape (12)
    (by decide) (by decide) A B (nodeL i.val.val) (φ (M.word i.val.val)) sa sb
    (atRegular i).choose (atRegular i).choose_spec.1 (atRegular i).choose_spec.2
    ((SingularRay.bounds A B _ _ (atRegular i).choose (12) 2 sa sb (by omega) yb).1)
  have total : Fintype.card O + J.card = 262144 := by
    simp only [O,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact Nat.sub_add_cancel (show J.card ≤ 262144 by simpa using card_le_univ J)
  have enough := budget (k:=L) (ι:=J) J.card M.overhead.toNat M.E.natDegree active
    (Fintype.card_coe J) total (by simp [active]) (by omega)
    (by unfold P1.ModelAt.overhead; omega)
  have paid := MixedContact.of_local_nodes cfg (by decide) (by decide) M F T sub lo hi J G
    cancel miss active D enough (fun i z hz hit => atNode i (M.label z) (liftPoly (F.scalar z))
      ((Polynomial.eval_map_apply φ _).trans (congrArg φ hit))
      ((Research6975.HighCommonFactor.native_law ..).mp (law z hz)))
  exact paid.trans (by decide +kernel)

/-- Count the actual roots of the chosen linear-slope quadratic on the
69.71 marked family, using a degree-ten integral ordinate. -/
theorem price {top : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (T : Finset K) (sub : T⊆Γ)
    (lo : 2295≤M.overhead) (hi : M.overhead≤2328) (G : Jet)
    (slope : G.natDegree=1) (quadratic : jetDegree G≤2) (seed : seedDegree G≤12)
    (roots : ∀ z∈T, jetAt G (M.label z) (F.scalar z)=0) : T.card≤173200000000090 := by
  obtain ⟨A,B,sa,sb,ya,yb,primitive,transfer⟩ :=
    ClearedContact.representation G slope 2 12 quadratic seed
  exact price_law M F T sub lo hi A B sa sb ya yb primitive
    (fun z hz => transfer _ _ (roots z hz))


#print axioms price
end
end Checkpoint.PairedHelperTariff

end PackedOriginalSource

/- Transported from Checkpoint.SingleAffineTariff. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

namespace Checkpoint.SingleAffineTariff
noncomputable section

open Finset Polynomial
open K1 (K I p node)
open K1_14 (Jet L jetAt liftPoly)
open K1_14_1 (nodeL CRTLift PoleData evaluated MarkResidues)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Research6975.HighPoleChart
open Research6977
open Research6977.SingularRay (Usable term)
open Research6977.AlternativeSource (NodeAux order weight)
open Research6977.LineRank (Box Layers)
open Research6977.LineSource (Coeffs dimLT)
open scoped Polynomial Classical

private abbrev cfg : MixedContactSource.Shape :=
  ⟨⟨2,3,10,810000000000,86*(p+1),by decide,by decide⟩,2,by decide,by decide,by decide⟩

private theorem budget {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] (r h e : ℕ)
    (active : Finset κ) (size : Fintype.card ι = r) (other : Fintype.card κ + r = 262144)
    (num : Fintype.card κ ≤ active.card) (lo : 2295 ≤ h) (en : h ≤ e) :
    Module.finrank k (MixedContactSource.Outputs cfg k ι κ e) <
      Module.finrank k (MixedContactSource.Inputs cfg k ι κ active r h e) := by
  have pos := card_le_univ active
  all_goals simp only [MixedContactSource.Outputs,MixedContactSource.Inputs,MixedContactSource.Source,MixedContactSource.Read,
    NodeAux,Layers,Box,Coeffs,ContactBasis.Witness,
    Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,dimLT,sum_const,card_univ,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,mul_one,size]
  all_goals simp only [MixedContactSource.Shape.axis,MixedContactSource.width,order,cfg,ContactBasis.Shape.order,ContactBasis.Shape.top,
    Nat.reduceAdd,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_unique,Finset.sum_singleton]
  all_goals simp only [show (default:Fin 1)=0 from rfl,show weight 0=1 from rfl,show weight (Fin.succ (0:Fin 1))=2130706433 from rfl,
    show p=2130706433 from rfl,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.mul_one,Nat.mul_assoc,Nat.cast_id,Nat.cast_ofNat,Nat.mul_zero,Nat.zero_mul,Nat.sub_zero]
  all_goals simp only [Fin.val_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.mul_zero,Nat.zero_mul,Nat.sub_zero] at *
  all_goals omega

private theorem price_law {top : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (T : Finset K) (sub : T⊆Γ)
    (lo : 2295≤M.overhead) (hi : M.overhead≤2328) (A B : Law L)
    (sa : seedCap A 86) (sb : seedCap B 86) (ya : A.natDegree≤1) (yb : B.natDegree≤2)
    (primitive : ∀ x : L, atCentre x A≠0 ∨ atCentre x B≠0)
    (law : ∀ z∈T, jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0) :
    T.card≤701460000000090 := by
  let φ := algebraMap K L
  let J := univ.filter fun i : I => ¬Usable A B (nodeL i) (φ (M.word i))
  let O := univ\J
  let active : Finset O := univ
  have rad (i : J) : ¬Usable A B (nodeL i.val) (φ (M.word i.val)) :=
    (mem_filter.mp i.property).2
  have regular (i : active) : Usable A B (nodeL i.val.val) (φ (M.word i.val.val)) := by
    by_contra no
    exact (mem_sdiff.mp i.val.property).2 (mem_filter.mpr ⟨mem_univ _,no⟩)
  have atDeep (i : J) := DeepFiber.alternative_with 86 (by decide) M F T A B i.val 1 ya yb sb
    (primitive _) (RadialTemplate.first (rad i)) (rad i) law
  choose G cancel miss using atDeep
  have atRegular (i : active) := regular i
  choose D atNode using fun i : active => MixedContact.direction_at cfg.toShape 86
    (by decide) (by decide) A B (nodeL i.val.val) (φ (M.word i.val.val)) sa sb
    (atRegular i).choose (atRegular i).choose_spec.1 (atRegular i).choose_spec.2
    ((SingularRay.bounds A B _ _ (atRegular i).choose 86 2 sa sb (by omega) yb).1)
  have total : Fintype.card O + J.card = 262144 := by
    simp only [O,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact Nat.sub_add_cancel (show J.card ≤ 262144 by simpa using card_le_univ J)
  have enough := budget (k:=L) (ι:=J) J.card M.overhead.toNat M.E.natDegree active
    (Fintype.card_coe J) total (by simp [active]) (by omega)
    (by unfold P1.ModelAt.overhead; omega)
  have paid := MixedContact.of_local_nodes cfg (by decide) (by decide) M F T sub lo hi J G
    cancel miss active D enough (fun i z hz hit => atNode i (M.label z) (liftPoly (F.scalar z))
      ((Polynomial.eval_map_apply φ _).trans (congrArg φ hit))
      ((Research6975.HighCommonFactor.native_law ..).mp (law z hz)))
  exact paid.trans (by decide +kernel)

/-- Count the actual roots of the chosen slope-linear affine factor on the
69.71 marked family, using a degree-ten integral ordinate. -/
theorem price {top : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (T : Finset K) (sub : T⊆Γ)
    (lo : 2295≤M.overhead) (hi : M.overhead≤2328) (G : Jet)
    (slope : G.natDegree=1) (affine : jetDegree G≤1) (seed : seedDegree G≤86)
    (roots : ∀ z∈T, jetAt G (M.label z) (F.scalar z)=0) : T.card≤701460000000090 := by
  obtain ⟨A,B,sa,sb,ya,yb,primitive,transfer⟩ :=
    ClearedContact.representation G slope 2 86 (affine.trans (by decide)) seed
  exact price_law M F T sub lo hi A B sa sb ya yb primitive
    (fun z hz => transfer _ _ (roots z hz))


#print axioms price
end
end Checkpoint.SingleAffineTariff

end PackedOriginalSource

end Merged_CP_Batch_PairedHelperTariff_6092df6b864e05af

-- merge9 module CP_PairedHelper
section Merged_CP_PairedHelper

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Checkpoint.PairedHelper

open Finset Polynomial
open K1 (K)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960.PrefixRows (Common)
open LightPacketGeometry (Model Family word)
open scoped Classical

/-- The regular prefix and the two affine zero sets give a packet for the
original family under the paired-head classification. -/
theorem packet {u del Γ} {M : Model u del} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {G H : Jet} (g : Common (LightRows.space crt (word M)) G)
    (hh : Common (LightRows.space crt (word M)) H)
    (noThird : ∀ Q, Common (LightRows.space crt (word M)) Q →
      IsRelPrime G Q → IsRelPrime H Q → False)
    (slopeG : G.natDegree = 1) (slopeH : H.natDegree = 1)
    (affineG : jetDegree G ≤ 1) (affineH : jetDegree H ≤ 1)
    (seed : seedDegree G + seedDegree H ≤ 12) :
    Nonempty (LightPacket.Packet F crt) := by
  classical
  obtain ⟨R,raw,exception,nz,dvd,width,hw⟩ := rows F crt lo hi noPole res g hh noThird
  let roots (A : Jet) := Γ.filter fun z => jetAt A (M.label z) (F.scalar z) = 0
  have charge (A : Jet) (slope : A.natDegree = 1) (affine : jetDegree A ≤ 1)
      (cap : seedDegree A ≤ 12) : (roots A).card ≤ 173200000000090 :=
    PairedHelperTariff.price M F (roots A) (filter_subset ..) (by omega) (by omega)
      A slope (affine.trans (by decide)) cap (fun _ hz => (mem_filter.mp hz).2)
  have price : (roots G ∪ roots H).card ≤ 632180000000090 :=
    (card_union_le ..).trans ((Nat.add_le_add
      (charge G slopeG affineG (by omega)) (charge H slopeH affineH (by omega))).trans (by decide))
  refine LightPacket.packet_of_regular_rows F (regularFamily F G H) R hi noPole
    (fun z hz => res z (mem_filter.mp hz).1) raw nz dvd width hw _ (price.trans (by decide)) ?_ (fun _ _ => rfl)
  intro z hz
  by_cases gzero : jetAt G (M.label z) (F.scalar z) = 0
  · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨hz,gzero⟩))
  by_cases hzero : jetAt H (M.label z) (F.scalar z) = 0
  · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨hz,hzero⟩))
  exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hz,gzero,hzero⟩,by simp [exception,jetAt]⟩)

#print axioms packet
end Checkpoint.PairedHelper

end Merged_CP_PairedHelper

-- merge9 module CP_HelperCases
section Merged_CP_HelperCases

set_option Elab.async false
set_option autoImplicit false
namespace Checkpoint.HelperCases
open Finset Polynomial
open K1 (K I)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960.PrefixRows (Common)
open LightPacketGeometry (Model Family word)
open scoped Classical

/-- Measured ranges of the two remaining kinds of common prime. -/
def HeavyShape (G : Jet) : Prop :=
  (G.natDegree=1 ∧ 3≤jetDegree G ∧ jetDegree G≤7 ∧ seedDegree G≤72 ∧
    (4≤jetDegree G → seedDegree G≤64) ∧ (5≤jetDegree G → seedDegree G≤52) ∧
    (6≤jetDegree G → seedDegree G≤37) ∧ (7≤jetDegree G → seedDegree G≤17)) ∨
  (G.natDegree=2 ∧ 2≤jetDegree G ∧ jetDegree G≤7 ∧ seedDegree G≤12 ∧
    (3≤jetDegree G → seedDegree G≤1))

/-- A quadratic common to the rectangular head itself suffices. Its seed
width is certified at that head, and the contact proof uses those same rows. -/
theorem inner_quadratic_count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0) (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (known : Common (LightRows.space crt (word M)) G)
    (one : G.natDegree=1) (two : jetDegree G=2) : Γ.card≤DirectionalPrice.markAllowance := by
  classical
  have seed := HeadLimits.quadratic_seed crt (word M) lo hi known one two.ge
  obtain ⟨phys⟩ := Research6966.HelperPhysicalModel.exists_model crt known.1 known.2.1
  have unique := Research6966.HelperKnownPrime.unique_from_known known
    (fun H hc pair=>LightRows.no_second lo hi crt (word M) known hc pair two.ge one phys)
  choose raw mem nz using StageSources.free_exists crt (word M) lo hi
  have caps i : K1_14_2_2.RowCaps (raw i) (StageSources.bank i).shape := K1_14_1.evaluated_shape crt (word M)
    (KoalaRect.rectEvaluated_le crt (word M) _ _ _ (mem i))
  obtain ⟨out,same⟩ := Lower6960.Prefix6969KnownHelper.prepare_known raw
    (fun i=>(StageSources.bank i).shape) StageSources.copies (LightRows.space crt (word M)) LightRows.head known nz caps
    (LightRows.head_exists crt (word M) lo hi)
    (fun q hq=>K1_14_1.evaluated_shape crt (word M) (KoalaRect.rectEvaluated_le crt (word M) _ _ _ hq)) unique
  have prep : StageSources.Preparation crt (word M) G :=
    ⟨_,KoalaRect.rectEvaluated_le crt (word M) _ _ _,raw,out,same,mem,nz,
      fun j k=>KoalaRect.rectEvaluated_axis crt (word M) out.helper_mem j k 1⟩
  have paid := LightPacketQuadratic.price M F (Γ.filter fun z=>jetAt G (M.label z) (F.scalar z)=0)
    (filter_subset ..) (by omega) (by omega) G one two.le seed (fun _ hz=>(mem_filter.mp hz).2)
  obtain ⟨P⟩ := LightPacket.packet_of_prepared F crt lo hi nodes res prep (paid.trans (by decide))
  exact GraphPayment.packet_count P lo hi nodes res

theorem proper_count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0) (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    (none : ∀ G, ¬Common (LightRows.space crt (word M)) G) : Γ.card≤DirectionalPrice.markAllowance := by
  obtain ⟨P⟩ := LightPacket.packet_of_no_common F crt lo hi nodes res none
  exact GraphPayment.packet_count P lo hi nodes res

/-- Two coprime common primes are necessarily an affordable affine pair. -/
theorem pair_count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0) (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    {G H : Jet} (g : Common (LightRows.space crt (word M)) G) (q : Common (LightRows.space crt (word M)) H)
    (cop : IsRelPrime G H) : Γ.card≤DirectionalPrice.markAllowance := by
  obtain ⟨sg,sh,ag,ah,cap⟩ := HeadLimits.pair crt (word M) lo hi g q cop
  obtain ⟨P⟩ := PairedHelper.packet F crt lo hi nodes res g q
    (fun J j=>HeadLimits.no_third crt (word M) lo hi g q j cop) sg sh ag.le ah.le cap
  exact GraphPayment.packet_count P lo hi nodes res

/-- An oversized family requires one unaffordable nonlinear common prime
on the original rectangular space. No second coprime common prime survives. -/
theorem obstruction {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (excess : DirectionalPrice.markAllowance<Γ.card) :
    ∃ (D : PoleData M.overhead.toNat) (crt : CRTLift D),
      (∀ j i,(D.block j).eval (nodeL i)≠0) ∧ (∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z)) ∧
      ∃ G, Common (LightRows.space crt (word M)) G ∧
        (∀ H, Common (LightRows.space crt (word M)) H → ¬IsRelPrime G H) ∧
        718401065577136 < (Γ.filter fun z=>jetAt G (M.label z) (F.scalar z)=0).card ∧
        HeavyShape G := by
  classical
  obtain ⟨D,⟨crt⟩,nodes,res⟩ := PoleChart.of_family M F
  refine ⟨D,crt,nodes,res,?_⟩
  by_cases pair : ∃ G H, Common (LightRows.space crt (word M)) G ∧ Common (LightRows.space crt (word M)) H ∧ IsRelPrime G H
  · obtain ⟨G,H,g,q,cop⟩ := pair
    exact (excess.not_ge (pair_count F crt lo hi nodes res g q cop)).elim
  obtain ⟨G,kind,ready⟩ := StageSources.unique_prepared crt (word M) lo hi
    (fun g h cg ch cop=>pair ⟨g,h,cg,ch,cop⟩)
  let T:=Γ.filter fun z=>jetAt G (M.label z) (F.scalar z)=0
  have large : 718401065577136<T.card := by
    by_contra! cheap
    obtain ⟨P⟩ := LightPacket.packet_of_prepared F crt lo hi nodes res ready cheap
    exact excess.not_ge (GraphPayment.packet_count P lo hi nodes res)
  have nonunit : G≠1 := by intro one; simp [T,one,jetAt] at large
  have common := kind.resolve_left nonunit
  refine ⟨G,common,fun H h cop=>pair ⟨G,H,common,h,cop⟩,large,?_⟩
  have positive := common.2.1
  have lower : G.natDegree≤jetDegree G := by
    have lc : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree≠0 := by
      rw [coeff_natDegree,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr common.1.ne_zero)
    have := (K1_14_2_2_2_1.jetDegree_le G _).mp le_rfl _ _ lc
    omega
  obtain ⟨sl,grade,second,first⟩ := HeadLimits.limits crt (word M) lo hi common
  by_cases one : G.natDegree=1
  · by_cases high : 3≤jetDegree G
    · obtain ⟨s3,s4,s5,s6,s7⟩ := first one
      exact Or.inl ⟨one,high,grade,s3 high,s4,s5,s6,s7⟩
    by_cases two : jetDegree G=2
    · exact (excess.not_ge (inner_quadratic_count F crt lo hi nodes res common one two)).elim
    have affine : jetDegree G=1 := by omega
    have seed := HeadLimits.affine_seed crt (word M) lo hi common one affine
    exact (large.not_ge ((SingleAffineTariff.price M F T (filter_subset ..) (by omega) (by omega) G one affine.le seed
      (fun _ hz=>(mem_filter.mp hz).2)).trans (by decide))).elim
  · have two : G.natDegree=2 := by omega
    exact Or.inr ⟨two,two.ge.trans lower,grade,second two⟩

#print axioms proper_count
#print axioms pair_count
#print axioms inner_quadratic_count
#print axioms obstruction
end Checkpoint.HelperCases

end Merged_CP_HelperCases

-- merge9 module CP_Remaining6971
section Merged_CP_Remaining6971
set_option Elab.async false

set_option autoImplicit false
namespace Checkpoint.Remaining6971
open Finset K1 Polynomial
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open Lower6960.PrefixRows (Common)
open LightPacketGeometry (Model Family word)
open scoped Classical

def families (first last : ℕ) : Prop :=
  ∀ (u : P1.Words) (deleted : Finset I) (M : Model u deleted) (Γ : Finset K),
    Family M Γ → (first:ℤ)≤M.overhead → M.overhead≤last → Γ.card≤DirectionalPrice.markAllowance

/-- Only a single common prime of the specified shape and its actual marked
roots require a further bound at these heights. -/
def nonlinear_helper : Prop :=
  ∀ (u : P1.Words) (deleted : Finset I) (M : Model u deleted) (Γ : Finset K) (F : Family M Γ),
    2295≤M.overhead.toNat → M.overhead.toNat≤2328 →
    ∀ (D : PoleData M.overhead.toNat) (crt : CRTLift D),
      (∀ j i,(D.block j).eval (nodeL i)≠0) →
      (∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z)) →
      ∀ G : Jet, Common (LightRows.space crt (word M)) G →
        (∀ H,Common (LightRows.space crt (word M)) H → ¬IsRelPrime G H) →
        HelperCases.HeavyShape G → (Γ.filter fun z=>jetAt G (M.label z) (F.scalar z)=0).card≤718401065577136

theorem of_remaining (low : families 1 2294) (head : nonlinear_helper) (middle : families 2329 2432) :
    ProximityPrize.Benchmark.ProtocolClaim 6971 337612799 1073741824 := by
  apply FrontJoin.of_positive_height
  intro u deleted M Γ F pos _
  by_cases first : M.overhead≤2294
  · exact low u deleted M Γ F pos first
  by_cases edge : M.overhead≤2328
  · by_contra! large
    obtain ⟨D,crt,nodes,res,G,g,only,excess,shape⟩ :=
      HelperCases.obstruction F (by omega) (by omega) large
    exact excess.not_ge (head u deleted M Γ F (by omega) (by omega) D crt nodes res G g only shape)
  by_cases mid : M.overhead≤2432
  · exact middle u deleted M Γ F (by omega) mid
  · exact MidJoinStock.count_above M F (by omega)

#print axioms of_remaining
end Checkpoint.Remaining6971

end Merged_CP_Remaining6971

-- merge9 module CP_PinnedHead
section Merged_CP_PinnedHead

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace Checkpoint.PinnedHead
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L Jet Shape)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Research6966
open HelperAvoidance (debitAt rectSlots power)
open Lower6960.PrefixRows (Common)
open KoalaRect (area rectDebit rectEvaluated rectComplete)
open scoped Classical

def shape : Shape := {LightRows.head with U := 6000}
def box : Fin 2 → ℕ := ![3000,3000]
abbrev top := LightRows.top
abbrev space {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L) :=
  rectEvaluated crt word shape (top h-1) box

theorem sub {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L) :
    space crt word ≤ LightRows.space crt word := by
  apply Submodule.span_mono
  apply Set.image_mono
  intro P mem
  obtain ⟨c,r⟩ := mem
  refine ⟨K1_14_1.complete_mono crt word (s:=shape) (s':=LightRows.head)
    rfl rfl rfl (by decide) le_rfl c,?_⟩
  intro j i a e hn z
  exact (r j i a e hn z).trans (by fin_cases z <;> decide)

private def slots (k : ℕ) := PowerBox.balanced (6002-2*k)
private theorem slot_cap {f : Jet} (seed : 2≤seedDegree f) (k : ℕ) :
    rectSlots box (PadeNativeQuotient.axis f) k ≤ slots k := by
  unfold rectSlots
  split
  · rename_i fits
    have x := fits 0
    have y := fits 1
    have sum := Nat.mul_le_mul_left k (seed.trans (PowerBox.seed_sum f))
    rw [Nat.mul_add] at sum
    change k*PadeNativeQuotient.axis f 0≤3000 at x
    change k*PadeNativeQuotient.axis f 1≤3000 at y
    apply PowerBox.balanced_le
    change 3000-k*PadeNativeQuotient.axis f 0+1+(3000-k*PadeNativeQuotient.axis f 1+1)≤6002-2*k
    omega
  · exact Nat.zero_le _

private def ready (l r : ℕ) : Prop :=
  area box*LightRows.nodes+r*(box 0+box 1+2)*LightRows.pole+
    HelperWindowIntervals.bound shape 179720 10 l r 3 3 386226 47 slots <
    area box*HelperWindowPrefix.volume (top r) shape.B shape.J (131071-l)
private instance (l r : ℕ) : Decidable (ready l r) := by unfold ready; infer_instance
private theorem bands {h : ℕ} (lo : 2295≤h) (hi : h≤2328) :
    ∃ l r,l≤h ∧ h≤r ∧ r≤2328 ∧ ready l r := by
  by_cases b : h≤2319
  · exact ⟨2295,2319,lo,b,by decide,by decide +kernel⟩
  · exact ⟨2320,2328,by omega,hi,le_rfl,by decide +kernel⟩
private theorem surplus {h : ℕ} (lo : 2295≤h) (hi : h≤2328) :
    rectDebit h LightRows.nodes LightRows.pole box +
      ∑ W∈range (top h),debitAt shape h (top h) W 3 3 386226 slots <
      area box*K1_14.shapeSum shape (fun q j=>top h+j-q*(131071-h)) := by
  obtain ⟨l,r,lh,hr,high,cert⟩ := bands lo hi
  exact HelperWindowIntervals.positive shape 179720 10 l r h 3 3 386226 47
    (area box) (box 0+box 1+2) LightRows.nodes LightRows.pole slots (by omega) lh hr
    (by change 143<131071-r; omega) (fun k hk=>Or.inr (Or.inr (by change 143<k*3; omega))) cert

theorem head_exists {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L)
    (lo : 2295≤h) (hi : h≤2328) : ∃ P∈space crt word,P≠0 := by
  apply LightRows.rect_nonzero (by omega) (by omega) crt word shape box (by decide) (by decide)
    (by unfold top LightRows.top HelperWindowIntervals.cutoff LightRows.head LightRows.A; dsimp; omega)
    (by unfold top LightRows.top HelperWindowIntervals.cutoff shape LightRows.head LightRows.A; dsimp; omega)
    LightRows.rank_nodes.le LightRows.rank_poles
  exact (Nat.le_add_right _ _).trans_lt (surplus lo hi)

private theorem slope_le {G : Jet} (nz : G≠0) : G.natDegree≤jetDegree G := by
  have cf : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree≠0 := by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have := (K1_14_2_2_2_1.jetDegree_le G _).mp le_rfl _ _ cf
  omega

theorem no_second {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L)
    (lo : 2295≤h) (hi : h≤2328) {G H : Jet}
    (g : Common (space crt word) G) (q : Common (space crt word) H)
    (two : G.natDegree=2) (cop : IsRelPrime G H) : False := by
  obtain ⟨P⟩ := HelperPhysicalModel.exists_model crt g.1 g.2.1
  obtain ⟨Q⟩ := HelperPhysicalModel.exists_model crt q.1 q.2.1
  have nz := mul_ne_zero g.1.ne_zero q.1.ne_zero
  have v : 3≤(G*H).natDegree := by rw [natDegree_mul g.1.ne_zero q.1.ne_zero,two]; have := q.2.1; omega
  have d := v.trans (slope_le nz)
  have sp {J : Jet} (w : Common (space crt word) J) : 0<seedDegree J := by
    obtain ⟨i,j,hj⟩ := w.2.2.1
    exact hj.trans_le ((K1_14_2_2_2_1.seedDegree_le J _).mp le_rfl i j)
  have sd : 2≤seedDegree (G*H) := by
    rw [K1_14_2_2_2_1.seedDegree_mul g.1.ne_zero q.1.ne_zero]
    have := sp g; have := sp q; omega
  have low := HelperWeightCap.weight_lower (P.mul Q) nz (131071-h) (by omega)
  have deg := slope_le nz
  have sides : (131071-h-1)*jetDegree (G*H)+jetDegree (G*H)=(131071-h)*jetDegree (G*H) := by
    rw [←Nat.succ_mul,show (131071-h-1).succ=131071-h by omega]
  have scaled := Nat.mul_le_mul (show 128742≤131071-h-1 by omega) d
  apply HelperAvoidance.rect_contradiction (N:=top h) (by omega) (by omega) crt word shape box
    (PadeNativeQuotient.axis (G*H)) (P.mul Q) nz d v (by omega : 386226≤_) (fun _=>le_rfl)
    (by decide) (by decide)
    (by unfold top LightRows.top HelperWindowIntervals.cutoff LightRows.head LightRows.A; dsimp; omega)
    (by unfold top LightRows.top HelperWindowIntervals.cutoff shape LightRows.head LightRows.A; dsimp; omega)
    LightRows.rank_nodes.le LightRows.rank_poles _ _
  · apply (Nat.add_le_add_left (sum_le_sum (fun W _=>Nat.mul_le_mul_left _ (slot_cap sd _))) _).trans_lt (surplus lo hi)
  · intro W hw R mem
    apply Lower6960.HelperPrefix.product_power cop
    · exact RectangularHelperShift.common_power (by omega) hw crt word shape box g.1 g.2.1 g.2.2.1
        (by decide) g.2.2.2 R mem
    · exact RectangularHelperShift.common_power (by omega) hw crt word shape box q.1 q.2.1 q.2.2.1
        (by decide) q.2.2.2 R mem

#print axioms no_second
end
end Checkpoint.PinnedHead

end Merged_CP_PinnedHead

-- merge9 module CP_PinnedSchedule
section Merged_CP_PinnedSchedule

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000
namespace Checkpoint.PinnedSchedule
open Lower6960.Prefix6969Main (Plan)
open LightPacket (Pricing Band freeCutoff headCutoff)
def plan : Plan where
  last := 17
  reserve i := (StageSources.bank i).reserve
  bank i := ⟨(StageSources.bank i).shape, (StageSources.bank i).nodes, (StageSources.bank i).moment⟩
  head := ⟨⟨PinnedHead.shape, LightRows.nodes, LightRows.pole⟩, 10, 3, 3, 386226, 2⟩
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14456, 183810, 856192, 4854443],
    ![21447/2, 467245/4, 576240, 2941225],
    ![45058/9, 514423/9, 576240, 2941225],
    ![6209/2, 549291/16, 277129, 1358000],
    ![52122/25, 594467/25, 231438, 5148361/4],
    ![54715/36, 160304/9, 183146, 942000],
    ![31757/32, 711381/64, 3229551/25, 640080],
    ![73681/121, 835165/121, 3782215/49, 398161],
    ![73681/121, 835165/121, 3782215/49, 398161],
    ![198116/441, 428158/63, 6802763/98, 398161],
    ![198116/441, 428158/63, 6802763/98, 37452000/121],
    ![126599/300, 323499/50, 13211361/200, 37452000/121],
    ![126599/300, 109333/20, 4436487/80, 24651225/121],
    ![126599/300, 334619/64, 36008300/729, 24651225/121],
    ![126599/300, 334619/64, 36008300/729, 8899500/49],
    ![806735/2209, 334619/64, 36008300/729, 8899500/49],
    ![806735/2209, 285536/63, 81426528/1849, 8899500/49],
    ![137222/441, 285536/63, 81426528/1849, 8899500/49]]

theorem valid : plan.Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 5, 1, 1, 11, 0, 0, 1, 11, 10, 0, 1, 14, 0, 0, 0, 0, 13, 2, 0, 0, 0, 0, 3, 23, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2, 9/10, [302914556, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 70972422, 88319815, 100507421, 219688941], [1175007, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 5646871, 4498501, 3931876, 1696822],
    ![116615283661620, 1622165536284, 197720046900, 4037512765], 192683811933551547⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel

theorem source_width {h : ℕ} (hi : h ≤ 2328) (i : Fin plan.count) :
    freeCutoff plan h i+2*h*plan.reserve i < (plan.freeShape i).m*179720 := by
  have fit : 2*h*plan.reserve i < (plan.freeShape i).m*179720 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)).trans_lt (by fin_cases i <;> decide)
  change ((plan.freeShape i).m*179720-2*h*plan.reserve i)-1+2*h*plan.reserve i <
    (plan.freeShape i).m*179720
  omega

theorem helper_width {h : ℕ} (hi : h ≤ 2328) :
    headCutoff plan h+2*h*plan.head.reserve < (plan.head.bank.shape).m*179720 := by
  change (470*179720-2*h*10)-1+2*h*10 < 470*179720
  omega


#print axioms priced
end Checkpoint.PinnedSchedule

end Merged_CP_PinnedSchedule

-- merge9 module CP_PinnedPayment
section Merged_CP_PinnedPayment

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
namespace Checkpoint.PinnedPayment
noncomputable section
open Finset Polynomial
open K1 (I K)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2_2 (RowCaps Active mass)
open K1_14_3 (Surface)
open LightPacketGeometry (Model Family word)
open Lower6960.PrefixRows (Common Prepared)
open CombinedPacket (Cover)
open Research6966
open DirectionalPrice (ordinateCredit seedCredit markAllowance)
open PinnedSchedule (plan price)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}

def regular (F : Family M Γ) (G : Jet) := Γ.filter fun z=>jetAt G (M.label z) (F.scalar z)≠0

/-- Run the existing eighteen free rows with the narrower head on the complement of the helper. -/
theorem cover (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (known : Common (LightRows.space crt (word M)) G) (two : G.natDegree=2) :
    ∃ P : Cover F crt (regular F G), P.Invoice ordinateCredit seedCredit 196000000000000000 ∧
      K1_14_4.seedDegree P.equation≤4532 ∧ KoalaRect.axisDegree P.equation 1≤4532 := by
  classical
  choose raw mem nz using StageSources.free_exists crt (word M) lo hi
  have inc (i : Fin plan.count) : raw i ∈ evaluated crt (word M) (plan.freeShape i)
      (LightPacket.freeCutoff plan M.overhead.toNat i) := KoalaRect.rectEvaluated_le crt (word M) _ _ _ (mem i)
  have caps (i : Fin plan.count) : RowCaps (raw i) (plan.freeShape i) :=
    K1_14_1.evaluated_shape crt (word M) (inc i)
  have inner := Lower6960.Prefix6969KnownHelper.common_of_le (PinnedHead.sub crt (word M)) known
  obtain ⟨out,eq⟩ := Lower6960.Prefix6969KnownHelper.prepare_known raw plan.freeShape plan.copies
    (PinnedHead.space crt (word M)) PinnedHead.shape inner nz caps (PinnedHead.head_exists crt (word M) lo hi)
    (fun Q hQ=>K1_14_1.evaluated_shape crt (word M) (KoalaRect.rectEvaluated_le crt (word M) _ _ _ hQ))
    (HelperKnownPrime.unique_from_known inner (fun H hc cop=>
      PinnedHead.no_second crt (word M) lo hi inner hc two cop))
  let R := LightPacket.rows_from_prepared F crt PinnedSchedule.valid nodes res raw inc
    (PinnedSchedule.source_width hi) (PinnedSchedule.helper_width hi)
    (KoalaRect.rectEvaluated_le crt (word M) PinnedHead.shape _ PinnedHead.box) out
  obtain ⟨ini,C,S,paid,cap,geom,origins,covered⟩ := R.main_prefix PinnedSchedule.priced hi nodes res
  have regularMarks : regular F G ⊆ R.marks := by
    intro z hz
    obtain ⟨mem,live⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem,by change jetAt out.exception (M.label z) (F.scalar z) ≠ 0; rwa [eq]⟩
  obtain ⟨P,pe,ps⟩ := Cover.of_surfaces (F:=F) (crt:=crt) (labels:=regular F G)
    (fun q hq=>(geom q hq).1) (fun q hq=>(geom q hq).2) (fun z hz=>covered z (regularMarks hz))
  have active (J) (hJ : J∈ini.final) : Active J := (ini.kept_geom (mem_filter.mp hJ).1).1
  have orig := fun q (hq : q∈P.parents) => origins q (ps ▸ hq)
  obtain ⟨oe,se⟩ := P.measure ini.final active orig
  have gcap : mass ini.final 0 ≤ 311 := by
    have c := cap 0
    change (mass ini.final 0 : ℚ)≤137222/441 at c
    apply Nat.le_of_lt_succ
    exact_mod_cast c.trans_lt (by decide +kernel : (137222/441 : ℚ)<312)
  have scap : mass ini.final 1 ≤ 4532 := by
    have c := cap 1
    change (mass ini.final 1 : ℚ)≤285536/63 at c
    apply Nat.le_of_lt_succ
    exact_mod_cast c.trans_lt (by decide +kernel : (285536/63 : ℚ)<4533)
  have base := P.invoice_of_sources (fee:=price.fee) ini.final active orig price.retainedCredit
    (le_refl (price.retainedCredit 0)) (show seedCredit≤price.retainedCredit 1+price.retainedCredit 2 by decide)
    (by rw [pe]; simpa only [LightPacket.Pricing.charge] using paid)
  change P.paid.card+(116615283661620*P.equation.natDegree+seedCredit*K1_14_4.seedDegree P.equation)≤192683811933551547 at base
  have g := oe.trans gcap
  have v := se.trans scap
  refine ⟨P,?_,v,(KoalaRect.axisDegree_le_iff ..).mpr (fun j=>
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((K1_14_4.seedDegree_le_iff ..).mp v j))⟩
  change P.paid.card+(124918752822840*P.equation.natDegree+seedCredit*K1_14_4.seedDegree P.equation)≤196000000000000000
  omega

theorem count (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (known : Common (LightRows.space crt (word M)) G) (two : G.natDegree=2) :
    Γ.card≤markAllowance := by
  classical
  obtain ⟨left,lp,ls,la⟩ := cover F crt lo hi nodes res known two
  obtain ⟨_,upper,slope,_⟩ := HeadLimits.limits crt (word M) lo hi known
  have lower : 2≤K1_14_2_2_2_1.jetDegree G := by
    have nz : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr known.1.ne_zero)
    have := (K1_14_2_2_2_1.jetDegree_le G _).mp le_rfl _ _ nz
    omega
  obtain ⟨j,i,sd⟩ := known.2.2.1
  have seed := sd.trans_le ((K1_14_2_2_2_1.seedDegree_le G _).mp le_rfl j i)
  letI : UniqueFactorizationMonoid K1_14.Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  letI : UniqueFactorizationMonoid K1_14.Equation := Polynomial.uniqueFactorizationMonoid (D:=K1_14.Seeds)
  letI : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=K1_14.Equation)
  let C := HelperRescue.Common.certificate
  obtain ⟨right,rp,_,rs,ra,_⟩ := C.cover F crt lo hi nodes res known.1.prime two lower upper seed (slope two).1
  have rc : C.fee=17277835950872131 := rfl
  rw [rc] at rp
  change K1_14_4.seedDegree right.equation≤1370 at rs
  change KoalaRect.axisDegree right.equation 1≤1370 at ra
  apply CombinedTerminal.count_of_prefixes left right _ (seedCap:=5902) (axisCap:=5902) _ lp rp
    (by omega) (by omega) lo hi nodes res
  · intro z hz
    by_cases hit : jetAt G (M.label z) (F.scalar z)=0
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,hit⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hit⟩)
  · apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel

#print axioms cover
#print axioms count
end
end Checkpoint.PinnedPayment

end Merged_CP_PinnedPayment

-- merge9 module CP_SlopeOneRemaining
section Merged_CP_SlopeOneRemaining
set_option Elab.async false

set_option autoImplicit false
namespace Checkpoint.SlopeOneRemaining
open Finset Polynomial K1
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open LightPacketGeometry (Model Family word)
open Lower6960.PrefixRows (Common)
open scoped Classical

def bound : Prop :=
  ∀ (u : P1.Words) (del : Finset I) (M : Model u del) (Γ : Finset K) (F : Family M Γ),
    2295≤M.overhead.toNat → M.overhead.toNat≤2328 →
    ∀ (D : PoleData M.overhead.toNat) (crt : CRTLift D),
      (∀ j i,(D.block j).eval (nodeL i)≠0) →
      (∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z)) →
      ∀ G : Jet, Common (LightRows.space crt (word M)) G →
        (∀ H,Common (LightRows.space crt (word M)) H → ¬IsRelPrime G H) →
        718401065577136 < (Γ.filter fun z=>K1_14.jetAt G (M.label z) (F.scalar z)=0).card →
        G.natDegree=1 → 3≤jetDegree G → jetDegree G≤7 → seedDegree G≤72 →
        (4≤jetDegree G → seedDegree G≤64) → (5≤jetDegree G → seedDegree G≤52) →
        (6≤jetDegree G → seedDegree G≤37) → (7≤jetDegree G → seedDegree G≤17) →
        Γ.card≤DirectionalPrice.markAllowance

theorem family (rescue : bound) : Remaining6971.families 2295 2328 := by
  intro u del M Γ F lo hi
  by_contra! excess
  obtain ⟨D,crt,node,res,G,g,unique,large,shape⟩ := HelperCases.obstruction F (by omega) (by omega) excess
  rcases shape with ⟨one,low,upper,s3,s4,s5,s6,s7⟩ | ⟨two,_⟩
  · exact excess.not_ge (rescue u del M Γ F (by omega) (by omega) D crt node res G g unique large
      one low upper s3 s4 s5 s6 s7)
  · exact excess.not_ge (PinnedPayment.count F crt (by omega) (by omega) node res g two)

theorem protocol (low : Remaining6971.families 1 2294) (rescue : bound)
    (early : Remaining6971.families 2329 2432) :
    ProximityPrize.Benchmark.ProtocolClaim 6971 337612799 1073741824 := by
  apply FrontJoin.of_positive_height
  intro u del M Γ F pos _
  by_cases a : M.overhead ≤ 2294
  · exact low u del M Γ F pos a
  by_cases b : M.overhead ≤ 2328
  · exact family rescue u del M Γ F (by omega) b
  by_cases c : M.overhead ≤ 2432
  · exact early u del M Γ F (by omega) c
  exact MidJoinStock.count_above M F (by omega)

#print axioms family
#print axioms protocol
end Checkpoint.SlopeOneRemaining

end Merged_CP_SlopeOneRemaining

-- merge9 module CP_HeadJoin
section Merged_CP_HeadJoin
set_option Elab.async false

set_option autoImplicit false
namespace Checkpoint.HeadJoin

/-- Exhaust every helper on the actual 69.71 family in the transition interval. -/
theorem count : Remaining6971.families 2295 2328 := by
  apply SlopeOneRemaining.family
  intro u del M Γ F lo hi D crt node res G known _ _ slope low _ cap _ _ _ _
  by_cases cubic : K1_14_2_2_2_1.jetDegree G=3
  · exact CubicHelperAll.count F crt lo hi node res known slope cubic cap
  · exact HigherPinnedPrefix.count F crt lo hi node res known slope (by omega)

/-- The front and both verified ranges are discharged here. -/
theorem protocol (low : Remaining6971.families 1 2294) (middle : Remaining6971.families 2329 2432) :
    ProximityPrize.Benchmark.ProtocolClaim 6971 337612799 1073741824 := by
  apply FrontJoin.of_positive_height
  intro u del M Γ F positive _
  by_cases l : M.overhead≤2294
  · exact low u del M Γ F positive l
  by_cases h : M.overhead≤2328
  · exact count u del M Γ F (by omega) h
  by_cases e : M.overhead≤2432
  · exact middle u del M Γ F (by omega) e
  exact MidJoinStock.count_above M F (by omega)

#print axioms count
#print axioms protocol
end Checkpoint.HeadJoin

end Merged_CP_HeadJoin
