import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
import ProximityPrize.SubmissionLower.CP_MidJoinStockLedger
import ProximityPrize.SubmissionLower.R6966ProofPadeResidualBank

set_option Elab.async false
set_option autoImplicit true

namespace Checkpoint.EarlyJoinBridgePower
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
    (checked:MidJoinStockWindow.Cover (Positive (entry e a off lower wt)) lastHeight firstHeight ends) (start:2412≤firstHeight) (finish:lastHeight≤2432)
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

theorem covered0 : Cover (Positive (entry 22 5 4 1537 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered1 : Cover (Positive (entry 22 5 4 2049 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered2 : Cover (Positive (entry 22 6 3 1537 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered3 : Cover (Positive (entry 22 6 3 2049 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered4 : Cover (Positive (entry 22 6 3 4097 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered5 : Cover (Positive (entry 22 6 3 8193 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered6 : Cover (Positive (entry 22 6 3 16385 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered7 : Cover (Positive (entry 22 6 3 32769 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered8 : Cover (Positive (entry 23 5 4 1025 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered9 : Cover (Positive (entry 23 5 4 2049 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered10 : Cover (Positive (entry 23 6 3 1025 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered11 : Cover (Positive (entry 23 6 3 2049 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered12 : Cover (Positive (entry 23 6 3 4097 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered13 : Cover (Positive (entry 23 6 3 8193 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered14 : Cover (Positive (entry 23 6 3 16385 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered15 : Cover (Positive (entry 23 6 3 32769 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered16 : Cover (Positive (entry 25 5 4 1025 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered17 : Cover (Positive (entry 25 5 4 2049 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered18 : Cover (Positive (entry 50 3 7 48 385916)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered19 : Cover (Positive (entry 64 1 11 169 128638)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem covered20 : Cover (Positive (entry 64 2 10 173 257277)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩
end Receipt
#print axioms PowerSheets.prohibit_on
end Checkpoint.EarlyJoinBridgePower
