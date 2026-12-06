import ProximityPrize.SubmissionLower.R6970Height2313PowerRoute_73
import ProximityPrize.SubmissionLower.R6970Height2308ContentAdapter_73
import ProximityPrize.SubmissionLower.R6970Height2313AlternateContracts_73
import ProximityPrize.SubmissionLower.Bundle6970_7a0ead0a3fc2768d_73
import ProximityPrize.SubmissionLower.R6970Height2313ExplicitCore_73
import ProximityPrize.SubmissionLower.Bundle6970_fb46f5d61219415e_73

section ZMerged_R6970HeightPowerRadiusGeometry
set_option Elab.async false
set_option autoImplicit true

namespace Research6969.RadiusPowerExclusion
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
abbrev A:ℕ:=179701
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
end Research6969.RadiusPowerExclusion

namespace Research6970.Height2313

open _root_.Lower6960 _root_.Research6969

section Z6969Source0869
set_option autoImplicit true
namespace Research6969.RadiusPowerSheets
noncomputable section
open Research6966 _root_.Research6969.RadiusPowerExclusion Finset Polynomial
open K1 (I)
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField SeedClosure)
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def entry (radius e a off lower wt:ℕ):Case:=
  ⟨⟨Research6969.SpreadCatalogue.shape,Research6969.SpreadCatalogue.nodes,Research6969.SpreadCatalogue.moment⟩,
  e,a,e-off,wt,lower,radius⟩

theorem prohibit_on {firstHeight lastHeight radius e a off lower wt:ℕ} {ends:List ℕ}
    (checked:PhysicalWindow.Cover (Positive (entry radius e a off lower wt)) lastHeight firstHeight ends) (start:2370≤firstHeight) (finish:lastHeight≤2622)
    (span : radius + radius ≤ 530820) (ep:0<e) (many:2*a-1<e-off) {h} {D:PoleData h} (Crt:CRTLift D) (word:I→L)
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
  let b:=entry radius e a off lower wt
  have rank:P3_7_1.BankOK b.bank:=⟨Research6969.SpreadCatalogue.node_eq,Research6969.SpreadCatalogue.pole_cap,
    by change 4184<K1.p;decide⟩
  obtain ⟨l,r,first,lh,hr,rhi,pos⟩:=PhysicalWindow.covered_from checked lo hi
  have wide : b.shape.B*(131071-l)≤b.N := by
    change 4184*(131071-l)≤3000*179701
    exact (Nat.mul_le_mul_left 4184 (Nat.sub_le_sub_left (start.trans first) _)).trans (by decide)
  have narrow:b.shape.J<131071-r:=by change 900<131071-r;omega
  have fits:TerminalBanks.inside b.shape Research6969.SpreadCatalogue.shape:=by
    change 0<3000 ∧ 4184≤4184 ∧ 900≤900 ∧ 530820≤530820
    decide
  refine _root_.Research6969.RadiusPowerExclusion.excluded b (by omega) lh hr (by omega) narrow wide (by change 3000*179701<K1.p;decide)
    (by change 0<3000*179701;decide) rank span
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

theorem prohibit {radius e a off lower wt:ℕ} {ends:List ℕ}
    (checked:PhysicalWindow.Cover (Positive (entry radius e a off lower wt)) 2377 2370 ends)
    (span : radius + radius ≤ 530820) (ep:0<e) (many:2*a-1<e-off) {h} {D:PoleData h} (Crt:CRTLift D) (word:I→L)
    (lo:2370≤h) (hi:h≤2377) (S:Finset Surface) (has:S.Nonempty) (geo:∀q∈S,Parent q)
    (pass:∀q∈S,TerminalBanks.Pass Crt word A Research6969.SpreadCatalogue.shape q)
    {f:Equation} (whole:ProjectedProduct S f) (degree:e≤f.natDegree)
    {G:Pade.Row SeedField} (native:PadeNativeQuotient.Native G) (gp:G.primitive) (grade:G.graphDegree=a)
    (physical:HelperPhysicalModel.Model Crt native.poly)
    (weight:wt≤RawPhysicalDegree.weight (131071-h) (131071-h-1) physical.raw)
    (seed:lower≤K1_14_2_2_2_1.seedDegree native.poly)
    (control:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (off+a)) : False :=
  prohibit_on checked (by decide) (by decide) span ep many Crt word lo hi S has geo pass whole degree native gp grade physical weight seed control


end
end Research6969.RadiusPowerSheets
end Z6969Source0869


end Research6970.Height2313
namespace Research6970.Height2313

open _root_.Lower6960 _root_.Research6969

section Z6969Source1031
set_option autoImplicit true
namespace Research6969.NormalRoute
noncomputable section
open K1 (K I p)
open K1_14 (Equation)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (SeedField)
open _root_.Lower6960.Far6969RescueGeometry (word)
open Research6966
open Research6970.Height2313.Research6969.HighPackets (State)
open Research6970.Height2313.Research6969.BookView (mainBook rescueBook savedMainGrade savedRescueGrade seed)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
theorem radiusPower {i} (r:Region) (radius wt:ℕ) {ends:List ℕ} (floor:wt≤r.graph*(131071-2377)-1)
    (cert:PhysicalWindow.Cover (_root_.Research6969.RadiusPowerExclusion.Positive (Research6970.Height2313.Research6969.RadiusPowerSheets.entry radius r.gradeLo r.graph (r.content-r.graph)
      r.lowSeed wt)) 2377 2370 ends)
    (span : radius + radius ≤ 530820) (pos:0<r.gradeLo) (many:2*r.graph-1<r.gradeLo-(r.content-r.graph)) (fits:r.graph≤r.content):Done i r:=by
  intro s h
  obtain ⟨lo,_,ct,a,seed,_⟩:=h
  have nonempty:(s.pair.main∪s.pair.rescue).Nonempty:=by
    by_contra empty
    have dvd:=NativeOrdinateMass.divides_of_member (D:=1) s.product (fun q h=>False.elim (empty ⟨q,h⟩))
    have zero:=Polynomial.natDegree_le_of_dvd dvd (one_ne_zero:(1:Equation)≠0)
    rw [Polynomial.natDegree_one] at zero
    have high:=s.high;omega
  have geo q (hq:q∈s.pair.main∪s.pair.rescue):K1_14_3.Parent q:=
    (Finset.mem_union.mp hq).elim (fun a=>(s.pair.mainGeo q a).1) (fun a=>(s.pair.rescueGeo q a).1)
  have pass q (hq:q∈s.pair.main∪s.pair.rescue):TerminalBanks.Pass s.crt (word s.model) 179701 SpreadCatalogue.shape q:=
    (Finset.mem_union.mp hq).elim (fun a=>(s.pair.mainGeo q a).2.1) (fun a=>(s.pair.rescueGeo q a).2.1)
  have eq:r.content-r.graph+r.graph=NormalGeometry.content s:=(Nat.sub_add_cancel fits).trans ct.symm
  exact (Research6970.Height2313.Research6969.RadiusPowerSheets.prohibit cert span pos many s.crt (word s.model) (by have age := s.lower; omega) s.higher _ nonempty geo pass s.product lo
    s.native s.gp a s.physical (floor.trans (a ▸ NormalGeometry.base s)) seed (by rw [eq];exact _root_.Research6970.Height2313.Research6969.NormalGeometry.control s)).elim

end
end Research6969.NormalRoute
end Z6969Source1031
end Research6970.Height2313

end ZMerged_R6970HeightPowerRadiusGeometry

section ZMerged_R6970Height2308Seed4HighGrade
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Research6970.Height2313.Research6969.SeedFourGrade656

open _root_.Research6970.Height2313.Research6969

private theorem beginAt {i} (r : NormalRoute.Region)
    (all : PairRoute.Done i ⟨r,0,none,r.graph*(131071-2377)-1,none⟩) : NormalRoute.Done i r := by
  intro s h
  have w := NormalGeometry.base s
  rw [h.2.2.2.1] at w
  exact all s ⟨h,Nat.zero_le _,by simp,w,by simp⟩

private theorem powercell606 : _root_.Research6969.PhysicalWindow.Cover
    (_root_.Research6969.RadiusPowerExclusion.Positive (RadiusPowerSheets.entry 30000 64 1 8 65 128693)) 2377 2370 [2377] :=
  ⟨by decide, by decide, by decide +kernel, rfl⟩

theorem billcell606 : NormalRoute.Done (3:Fin 18) ⟨64,656,12,1,65,none⟩ :=
  NormalRoute.withNineBelow (by decide) (by decide) (by decide) (NormalRoute.radiusPower _ 30000 128693 (by decide) powercell606 (by decide) (by decide) (by decide) (by decide))

private def rowc605_0 : PairCell.Row := ⟨64,656,9,1,0,some 40,0,none,128693,[],[]⟩
private def pricec605_0 : PairPrices.Decision := ⟨.affine,.intersection,.impossible,0⟩
private theorem leafc605_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,1,0,some 40⟩,0,none,128693,none⟩ :=
  PairLeaves.paired rowc605_0 pricec605_0 (by decide +kernel) (none) (by decide)

theorem billc605 : NormalRoute.Done (3:Fin 18) ⟨64,656,12,1,0,some 40⟩ :=
  NormalRoute.withNineBelow (by decide) (by decide) (by decide) (beginAt _ leafc605_0)

private theorem powercell608 : _root_.Research6969.PhysicalWindow.Cover
    (_root_.Research6969.RadiusPowerExclusion.Positive (RadiusPowerSheets.entry 30000 64 2 7 53 257387)) 2377 2370 [2377] :=
  ⟨by decide, by decide, by decide +kernel, rfl⟩

theorem billcell608 : NormalRoute.Done (3:Fin 18) ⟨64,656,12,2,53,none⟩ :=
  NormalRoute.withNineBelow (by decide) (by decide) (by decide) (NormalRoute.radiusPower _ 30000 257387 (by decide) powercell608 (by decide) (by decide) (by decide) (by decide))

private def rowcell607_0 : PairCell.Row := ⟨64,656,9,2,0,some 3,0,none,257387,[],[]⟩
private def pricecell607_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafcell607_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,0,some 3⟩,0,none,257387,none⟩ :=
  PairLeaves.paired rowcell607_0 pricecell607_0 (by decide +kernel) (none) (by decide)

theorem billcell607 : NormalRoute.Done (3:Fin 18) ⟨64,656,12,2,0,some 3⟩ :=
  NormalRoute.withNineBelow (by decide) (by decide) (by decide) (beginAt _ leafcell607_0)

private def rowcell4072_0 : PairCell.Row := ⟨64,656,9,1,41,some 48,0,none,128693,[MeasuredChoices.test4],[]⟩
private def pricecell4072_0 : PairPrices.Decision := ⟨.affine,.intersection,.impossible,0⟩
private theorem leafcell4072_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,1,41,some 48⟩,0,none,128693,none⟩ :=
  PairLeaves.paired rowcell4072_0 pricecell4072_0 (by decide +kernel) (none) (by decide)

theorem billcell4072 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,1,41,some 48⟩,0,none,128595,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4072_0)

private def rowcell4071_0 : PairCell.Row := ⟨64,656,9,1,49,some 64,0,none,128693,[MeasuredChoices.test6],[]⟩
private def pricecell4071_0 : PairPrices.Decision := ⟨.affine,.intersection,.impossible,0⟩
private theorem leafcell4071_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,1,49,some 64⟩,0,none,128693,none⟩ :=
  PairLeaves.paired rowcell4071_0 pricecell4071_0 (by decide +kernel) (none) (by decide)

theorem billcell4071 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,1,49,some 64⟩,0,none,128595,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4071_0)

private def rowcell4201_0 : PairCell.Row := ⟨64,656,9,2,4,some 8,0,none,257387,[],[]⟩
private def pricecell4201_0 : PairPrices.Decision := ⟨.surface,.intersection,.surface,0⟩
private theorem leafcell4201_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,4,some 8⟩,0,none,257387,none⟩ :=
  PairLeaves.paired rowcell4201_0 pricecell4201_0 (by decide +kernel) (none) (by decide)

theorem billcell4201 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,4,some 8⟩,0,none,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4201_0)

private def rowcell4200_0 : PairCell.Row := ⟨64,656,9,2,9,some 12,0,none,257387,[],[]⟩
private def pricecell4200_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafcell4200_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,9,some 12⟩,0,none,257387,none⟩ :=
  PairLeaves.paired rowcell4200_0 pricecell4200_0 (by decide +kernel) (none) (by decide)

theorem billcell4200 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,9,some 12⟩,0,none,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4200_0)

private def rowcell4199_0 : PairCell.Row := ⟨64,656,9,2,13,some 16,0,none,257387,[],[]⟩
private def pricecell4199_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafcell4199_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,13,some 16⟩,0,none,257387,none⟩ :=
  PairLeaves.paired rowcell4199_0 pricecell4199_0 (by decide +kernel) (none) (by decide)

theorem billcell4199 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,13,some 16⟩,0,none,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4199_0)

private def rowcell4198_0 : PairCell.Row := ⟨64,656,9,2,17,some 20,0,none,257387,[],[]⟩
private def pricecell4198_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafcell4198_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,17,some 20⟩,0,none,257387,none⟩ :=
  PairLeaves.paired rowcell4198_0 pricecell4198_0 (by decide +kernel) (none) (by decide)

theorem billcell4198 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,17,some 20⟩,0,none,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4198_0)

private def rowp4197_0 : PairCell.Row := ⟨64,656,9,2,21,some 22,0,none,257387,[MeasuredChoices.test25,MeasuredChoices.test26],[]⟩
private def pricep4197_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafp4197_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,21,some 22⟩,0,none,257387,none⟩ :=
  PairLeaves.paired rowp4197_0 pricep4197_0 (by decide +kernel) (none) (by decide)

theorem billp4197 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,21,some 22⟩,0,none,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4197_0)

private def rowp4195_0 : PairCell.Row := ⟨64,656,9,2,23,some 24,0,none,257387,[MeasuredChoices.test29,MeasuredChoices.test30],[]⟩
private def pricep4195_0 : PairPrices.Decision := ⟨(.node 30647737840482013),.intersection,.impossible,307280⟩
private theorem leafp4195_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,23,some 24⟩,0,none,257387,some 307280⟩ :=
  PairLeaves.paired rowp4195_0 pricep4195_0 (by decide +kernel) (some 307280) (by decide)

theorem billp4195 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,23,some 24⟩,0,none,257191,some 307280⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4195_0)

private def rowp4196_0 : PairCell.Row := ⟨64,656,9,2,23,some 24,0,none,307280,[MeasuredChoices.test348,MeasuredChoices.test425],[]⟩
private def pricep4196_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafp4196_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,23,some 24⟩,0,none,307280,none⟩ :=
  PairLeaves.paired rowp4196_0 pricep4196_0 (by decide +kernel) (none) (by decide)

theorem billp4196 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,23,some 24⟩,0,none,307280,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (leafp4196_0)

private def rowcell4193_0 : PairCell.Row := ⟨64,656,9,2,25,some 26,0,none,257387,[MeasuredChoices.test35,MeasuredChoices.test36],[]⟩
private def pricecell4193_0 : PairPrices.Decision := ⟨(.node 8058173995117202),.intersection,.impossible,303418⟩
private theorem leafcell4193_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,25,some 26⟩,0,none,257387,some 303418⟩ :=
  PairLeaves.paired rowcell4193_0 pricecell4193_0 (by decide +kernel) (some 303418) (by decide)

theorem billcell4193 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,25,some 26⟩,0,none,257191,some 303418⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4193_0)

private def rowp4194_0 : PairCell.Row := ⟨64,656,9,2,25,some 26,0,none,303418,[MeasuredChoices.test167,MeasuredChoices.test172],[]⟩
private def pricep4194_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafp4194_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,25,some 26⟩,0,none,303418,none⟩ :=
  PairLeaves.paired rowp4194_0 pricep4194_0 (by decide +kernel) (none) (by decide)

theorem billp4194 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,25,some 26⟩,0,none,303418,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (leafp4194_0)

private def rowcell4191_0 : PairCell.Row := ⟨64,656,9,2,27,some 28,0,none,257387,[MeasuredChoices.test37],[]⟩
private def pricecell4191_0 : PairPrices.Decision := ⟨(.node 8052804467040220),.intersection,.impossible,302619⟩
private theorem leafcell4191_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,27,some 28⟩,0,none,257387,some 302619⟩ :=
  PairLeaves.paired rowcell4191_0 pricecell4191_0 (by decide +kernel) (some 302619) (by decide)

theorem billcell4191 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,27,some 28⟩,0,none,257191,some 302619⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4191_0)

private def rowcell4192_0 : PairCell.Row := ⟨64,656,9,2,27,some 28,0,none,302619,[MeasuredChoices.test168,MeasuredChoices.test169],[]⟩
private def pricecell4192_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafcell4192_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,27,some 28⟩,0,none,302619,none⟩ :=
  PairLeaves.paired rowcell4192_0 pricecell4192_0 (by decide +kernel) (none) (by decide)

theorem billcell4192 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,27,some 28⟩,0,none,302619,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (leafcell4192_0)

private def rowcell4189_0 : PairCell.Row := ⟨64,656,9,2,29,some 32,0,none,257387,[MeasuredChoices.test39],[]⟩
private def pricecell4189_0 : PairPrices.Decision := ⟨(.node 8043408606256040),.intersection,.impossible,300842⟩
private theorem leafcell4189_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,29,some 32⟩,0,none,257387,some 300842⟩ :=
  PairLeaves.paired rowcell4189_0 pricecell4189_0 (by decide +kernel) (some 300842) (by decide)

theorem billcell4189 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,29,some 32⟩,0,none,257191,some 300842⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4189_0)

private def rowp4190_0 : PairCell.Row := ⟨64,656,9,2,29,some 32,0,none,300842,[MeasuredChoices.test164,MeasuredChoices.test165],[]⟩
private def pricep4190_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafp4190_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,29,some 32⟩,0,none,300842,none⟩ :=
  PairLeaves.paired rowp4190_0 pricep4190_0 (by decide +kernel) (none) (by decide)

theorem billp4190 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,29,some 32⟩,0,none,300842,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (leafp4190_0)

private def rowcell4187_0 : PairCell.Row := ⟨64,656,9,2,33,some 36,0,none,257387,[MeasuredChoices.test43,MeasuredChoices.test44],[]⟩
private def pricecell4187_0 : PairPrices.Decision := ⟨(.node 8037771716579062),.intersection,.impossible,298829⟩
private theorem leafcell4187_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,33,some 36⟩,0,none,257387,some 298829⟩ :=
  PairLeaves.paired rowcell4187_0 pricecell4187_0 (by decide +kernel) (some 298829) (by decide)

theorem billcell4187 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,33,some 36⟩,0,none,257191,some 298829⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4187_0)

private def rowp4188_0 : PairCell.Row := ⟨64,656,9,2,33,some 36,0,none,298829,[MeasuredChoices.test161],[]⟩
private def pricep4188_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafp4188_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,33,some 36⟩,0,none,298829,none⟩ :=
  PairLeaves.paired rowp4188_0 pricep4188_0 (by decide +kernel) (none) (by decide)

theorem billp4188 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,33,some 36⟩,0,none,298829,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (leafp4188_0)

private def rowcell4185_0 : PairCell.Row := ⟨64,656,9,2,37,some 40,0,none,257387,[MeasuredChoices.test45,MeasuredChoices.test46],[]⟩
private def pricecell4185_0 : PairPrices.Decision := ⟨(.node 8033631861291577),.intersection,.impossible,296579⟩
private theorem leafcell4185_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,37,some 40⟩,0,none,257387,some 296579⟩ :=
  PairLeaves.paired rowcell4185_0 pricecell4185_0 (by decide +kernel) (some 296579) (by decide)

theorem billcell4185 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,37,some 40⟩,0,none,257191,some 296579⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4185_0)

private def rowp4186_0 : PairCell.Row := ⟨64,656,9,2,37,some 40,0,none,296579,[MeasuredChoices.test158],[]⟩
private def pricep4186_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafp4186_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,37,some 40⟩,0,none,296579,none⟩ :=
  PairLeaves.paired rowp4186_0 pricep4186_0 (by decide +kernel) (none) (by decide)

theorem billp4186 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,37,some 40⟩,0,none,296579,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (leafp4186_0)

private def rowcell4183_0 : PairCell.Row := ⟨64,656,9,2,41,some 44,0,none,257387,[MeasuredChoices.test50],[]⟩
private def pricecell4183_0 : PairPrices.Decision := ⟨(.node 8030489609097186),.intersection,.impossible,294092⟩
private theorem leafcell4183_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,41,some 44⟩,0,none,257387,some 294092⟩ :=
  PairLeaves.paired rowcell4183_0 pricecell4183_0 (by decide +kernel) (some 294092) (by decide)

theorem billcell4183 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,41,some 44⟩,0,none,257191,some 294092⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4183_0)

private def rowp4184_0 : PairCell.Row := ⟨64,656,9,2,41,some 44,0,none,294092,[MeasuredChoices.test124,MeasuredChoices.test140],[]⟩
private def pricep4184_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafp4184_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,41,some 44⟩,0,none,294092,none⟩ :=
  PairLeaves.paired rowp4184_0 pricep4184_0 (by decide +kernel) (none) (by decide)

theorem billp4184 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,41,some 44⟩,0,none,294092,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (leafp4184_0)

private def rowp4182_0 : PairCell.Row := ⟨64,656,9,2,45,some 46,0,none,257387,[MeasuredChoices.test55,MeasuredChoices.test56],[]⟩
private def pricep4182_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafp4182_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,45,some 46⟩,0,none,257387,none⟩ :=
  PairLeaves.paired rowp4182_0 pricep4182_0 (by decide +kernel) (none) (by decide)

theorem billp4182 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,45,some 46⟩,0,none,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4182_0)

private def rowp4180_0 : PairCell.Row := ⟨64,656,9,2,47,some 48,0,none,257387,[MeasuredChoices.test57,MeasuredChoices.test58],[]⟩
private def pricep4180_0 : PairPrices.Decision := ⟨(.node 30234373307931574),.intersection,.impossible,303874⟩
private theorem leafp4180_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,47,some 48⟩,0,none,257387,some 303874⟩ :=
  PairLeaves.paired rowp4180_0 pricep4180_0 (by decide +kernel) (some 303874) (by decide)

theorem billp4180 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,47,some 48⟩,0,none,257191,some 303874⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4180_0)

private def rowp4181_0 : PairCell.Row := ⟨64,656,9,2,47,some 48,0,none,303874,[MeasuredChoices.test190],[]⟩
private def pricep4181_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafp4181_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,47,some 48⟩,0,none,303874,none⟩ :=
  PairLeaves.paired rowp4181_0 pricep4181_0 (by decide +kernel) (none) (by decide)

theorem billp4181 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,47,some 48⟩,0,none,303874,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (leafp4181_0)

private def rowcell4178_0 : PairCell.Row := ⟨64,656,9,2,49,some 49,0,none,257387,[MeasuredChoices.test62],[]⟩
private def pricecell4178_0 : PairPrices.Decision := ⟨(.node 8027525560190357),.intersection,.impossible,290650⟩
private theorem leafcell4178_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,49,some 49⟩,0,none,257387,some 290650⟩ :=
  PairLeaves.paired rowcell4178_0 pricecell4178_0 (by decide +kernel) (some 290650) (by decide)

theorem billcell4178 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,49,some 49⟩,0,none,257191,some 290650⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4178_0)

private def rowp4179_0 : PairCell.Row := ⟨64,656,9,2,49,some 49,0,none,290650,[MeasuredChoices.test120],[]⟩
private def pricep4179_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafp4179_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,49,some 49⟩,0,none,290650,none⟩ :=
  PairLeaves.paired rowp4179_0 pricep4179_0 (by decide +kernel) (none) (by decide)

theorem billp4179 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,49,some 49⟩,0,none,290650,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (leafp4179_0)

private def rowcell4127_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,0,some 0,257387,[MeasuredChoices.test64],[]⟩
private def pricecell4127_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4127_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,0,some 0,257387,none⟩ :=
  PairLeaves.paired rowcell4127_0 pricecell4127_0 (by decide +kernel) (none) (by decide)

theorem billcell4127 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,0,some 0,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4127_0)

private def rowcell4128_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,1,some 1,257387,[MeasuredChoices.test64],[]⟩
private def pricecell4128_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4128_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,1,some 1,257387,none⟩ :=
  PairLeaves.paired rowcell4128_0 pricecell4128_0 (by decide +kernel) (none) (by decide)

theorem billcell4128 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,1,some 1,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4128_0)

private def rowcell4129_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,2,some 2,257387,[MeasuredChoices.test64],[]⟩
private def pricecell4129_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4129_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,2,some 2,257387,none⟩ :=
  PairLeaves.paired rowcell4129_0 pricecell4129_0 (by decide +kernel) (none) (by decide)

theorem billcell4129 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,2,some 2,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4129_0)

private def rowcell4130_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,3,some 3,257387,[MeasuredChoices.test64],[]⟩
private def pricecell4130_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4130_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,3,some 3,257387,none⟩ :=
  PairLeaves.paired rowcell4130_0 pricecell4130_0 (by decide +kernel) (none) (by decide)

theorem billcell4130 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,3,some 3,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4130_0)

private def rowcell4131_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,4,some 4,257387,[MeasuredChoices.test64],[]⟩
private def pricecell4131_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4131_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,4,some 4,257387,none⟩ :=
  PairLeaves.paired rowcell4131_0 pricecell4131_0 (by decide +kernel) (none) (by decide)

theorem billcell4131 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,4,some 4,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4131_0)

private def rowcell4132_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,5,some 5,257387,[MeasuredChoices.test64],[]⟩
private def pricecell4132_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4132_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,5,some 5,257387,none⟩ :=
  PairLeaves.paired rowcell4132_0 pricecell4132_0 (by decide +kernel) (none) (by decide)

theorem billcell4132 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,5,some 5,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4132_0)

private def rowcell4133_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,6,some 6,257387,[MeasuredChoices.test64],[]⟩
private def pricecell4133_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4133_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,6,some 6,257387,none⟩ :=
  PairLeaves.paired rowcell4133_0 pricecell4133_0 (by decide +kernel) (none) (by decide)

theorem billcell4133 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,6,some 6,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4133_0)

private def rowcell4134_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,7,some 7,257387,[MeasuredChoices.test64],[]⟩
private def pricecell4134_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4134_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,7,some 7,257387,none⟩ :=
  PairLeaves.paired rowcell4134_0 pricecell4134_0 (by decide +kernel) (none) (by decide)

theorem billcell4134 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,7,some 7,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4134_0)

private def rowcell4135_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,8,some 8,257387,[MeasuredChoices.test64],[]⟩
private def pricecell4135_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4135_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,8,some 8,257387,none⟩ :=
  PairLeaves.paired rowcell4135_0 pricecell4135_0 (by decide +kernel) (none) (by decide)

theorem billcell4135 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,8,some 8,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4135_0)

private def rowcell4136_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,9,some 9,257387,[MeasuredChoices.test64],[]⟩
private def pricecell4136_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4136_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,9,some 9,257387,none⟩ :=
  PairLeaves.paired rowcell4136_0 pricecell4136_0 (by decide +kernel) (none) (by decide)

theorem billcell4136 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,9,some 9,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4136_0)

private def rowcell4137_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,10,some 10,257387,[MeasuredChoices.test64],[]⟩
private def pricecell4137_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4137_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,10,some 10,257387,none⟩ :=
  PairLeaves.paired rowcell4137_0 pricecell4137_0 (by decide +kernel) (none) (by decide)

theorem billcell4137 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,10,some 10,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4137_0)

private def rowcell4138_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,11,some 11,257387,[MeasuredChoices.test64],[AxisChoices.test1774]⟩
private def pricecell4138_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4138_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,11,some 11,257387,none⟩ :=
  PairLeaves.paired rowcell4138_0 pricecell4138_0 (by decide +kernel) (none) (by decide)

theorem billcell4138 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,11,some 11,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4138_0)

private def rowcell4139_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,12,some 12,257387,[MeasuredChoices.test64],[AxisChoices.test1775]⟩
private def pricecell4139_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4139_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,12,some 12,257387,none⟩ :=
  PairLeaves.paired rowcell4139_0 pricecell4139_0 (by decide +kernel) (none) (by decide)

theorem billcell4139 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,12,some 12,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4139_0)

private def rowcell4140_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,13,some 13,257387,[MeasuredChoices.test64],[AxisChoices.test1776]⟩
private def pricecell4140_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4140_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,13,some 13,257387,none⟩ :=
  PairLeaves.paired rowcell4140_0 pricecell4140_0 (by decide +kernel) (none) (by decide)

theorem billcell4140 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,13,some 13,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4140_0)

private def rowcell4141_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,14,some 14,257387,[MeasuredChoices.test64],[AxisChoices.test1777]⟩
private def pricecell4141_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4141_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,14,some 14,257387,none⟩ :=
  PairLeaves.paired rowcell4141_0 pricecell4141_0 (by decide +kernel) (none) (by decide)

theorem billcell4141 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,14,some 14,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4141_0)

private def rowcell4142_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,15,some 15,257387,[MeasuredChoices.test64],[AxisChoices.test1778]⟩
private def pricecell4142_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4142_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,15,some 15,257387,none⟩ :=
  PairLeaves.paired rowcell4142_0 pricecell4142_0 (by decide +kernel) (none) (by decide)

theorem billcell4142 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,15,some 15,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4142_0)

private def rowcell4143_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,16,some 16,257387,[MeasuredChoices.test64],[AxisChoices.test1779]⟩
private def pricecell4143_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4143_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,16,some 16,257387,none⟩ :=
  PairLeaves.paired rowcell4143_0 pricecell4143_0 (by decide +kernel) (none) (by decide)

theorem billcell4143 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,16,some 16,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4143_0)

private def rowcell4144_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,17,some 17,257387,[MeasuredChoices.test64],[AxisChoices.test1780]⟩
private def pricecell4144_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4144_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,17,some 17,257387,none⟩ :=
  PairLeaves.paired rowcell4144_0 pricecell4144_0 (by decide +kernel) (none) (by decide)

theorem billcell4144 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,17,some 17,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4144_0)

private def rowcell4145_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,18,some 18,257387,[MeasuredChoices.test64],[AxisChoices.test1781]⟩
private def pricecell4145_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4145_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,18,some 18,257387,none⟩ :=
  PairLeaves.paired rowcell4145_0 pricecell4145_0 (by decide +kernel) (none) (by decide)

theorem billcell4145 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,18,some 18,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4145_0)

private def rowcell4146_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,19,some 19,257387,[MeasuredChoices.test64],[AxisChoices.test1782]⟩
private def pricecell4146_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4146_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,19,some 19,257387,none⟩ :=
  PairLeaves.paired rowcell4146_0 pricecell4146_0 (by decide +kernel) (none) (by decide)

theorem billcell4146 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,19,some 19,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4146_0)

private def rowcell4147_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,20,some 20,257387,[MeasuredChoices.test64],[AxisChoices.test1783]⟩
private def pricecell4147_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4147_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,20,some 20,257387,none⟩ :=
  PairLeaves.paired rowcell4147_0 pricecell4147_0 (by decide +kernel) (none) (by decide)

theorem billcell4147 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,20,some 20,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4147_0)

private def rowcell4148_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,21,some 21,257387,[MeasuredChoices.test64],[AxisChoices.test1784]⟩
private def pricecell4148_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4148_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,21,some 21,257387,none⟩ :=
  PairLeaves.paired rowcell4148_0 pricecell4148_0 (by decide +kernel) (none) (by decide)

theorem billcell4148 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,21,some 21,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4148_0)

private def rowcell4149_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,22,some 22,257387,[MeasuredChoices.test64],[AxisChoices.test1785]⟩
private def pricecell4149_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4149_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,22,some 22,257387,none⟩ :=
  PairLeaves.paired rowcell4149_0 pricecell4149_0 (by decide +kernel) (none) (by decide)

theorem billcell4149 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,22,some 22,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4149_0)

private def rowcell4150_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,23,some 23,257387,[MeasuredChoices.test64],[AxisChoices.test1786]⟩
private def pricecell4150_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4150_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,23,some 23,257387,none⟩ :=
  PairLeaves.paired rowcell4150_0 pricecell4150_0 (by decide +kernel) (none) (by decide)

theorem billcell4150 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,23,some 23,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4150_0)

private def rowcell4151_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,24,some 24,257387,[MeasuredChoices.test64],[AxisChoices.test1787]⟩
private def pricecell4151_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4151_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,24,some 24,257387,none⟩ :=
  PairLeaves.paired rowcell4151_0 pricecell4151_0 (by decide +kernel) (none) (by decide)

theorem billcell4151 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,24,some 24,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4151_0)

private def rowcell4152_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,25,some 25,257387,[MeasuredChoices.test64],[AxisChoices.test1788]⟩
private def pricecell4152_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4152_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,25,some 25,257387,none⟩ :=
  PairLeaves.paired rowcell4152_0 pricecell4152_0 (by decide +kernel) (none) (by decide)

theorem billcell4152 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,25,some 25,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4152_0)

private def rowcell4153_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,26,some 26,257387,[MeasuredChoices.test64],[AxisChoices.test1789]⟩
private def pricecell4153_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4153_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,26,some 26,257387,none⟩ :=
  PairLeaves.paired rowcell4153_0 pricecell4153_0 (by decide +kernel) (none) (by decide)

theorem billcell4153 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,26,some 26,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4153_0)

private def rowcell4154_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,27,some 27,257387,[MeasuredChoices.test64],[AxisChoices.test1790]⟩
private def pricecell4154_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4154_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,27,some 27,257387,none⟩ :=
  PairLeaves.paired rowcell4154_0 pricecell4154_0 (by decide +kernel) (none) (by decide)

theorem billcell4154 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,27,some 27,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4154_0)

private def rowcell4155_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,28,some 28,257387,[MeasuredChoices.test64],[AxisChoices.test1791]⟩
private def pricecell4155_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4155_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,28,some 28,257387,none⟩ :=
  PairLeaves.paired rowcell4155_0 pricecell4155_0 (by decide +kernel) (none) (by decide)

theorem billcell4155 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,28,some 28,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4155_0)

private def rowcell4156_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,29,some 29,257387,[MeasuredChoices.test64],[AxisChoices.test1792]⟩
private def pricecell4156_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4156_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,29,some 29,257387,none⟩ :=
  PairLeaves.paired rowcell4156_0 pricecell4156_0 (by decide +kernel) (none) (by decide)

theorem billcell4156 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,29,some 29,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4156_0)

private def rowp4157_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,30,some 30,257387,[MeasuredChoices.test64],[AxisChoices.test1792,AxisChoices.test1793]⟩
private def pricep4157_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafp4157_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,30,some 30,257387,none⟩ :=
  PairLeaves.paired rowp4157_0 pricep4157_0 (by decide +kernel) (none) (by decide)

theorem billp4157 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,30,some 30,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4157_0)

private def rowp4158_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,31,some 31,257387,[MeasuredChoices.test64],[AxisChoices.test1794]⟩
private def pricep4158_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafp4158_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,31,some 31,257387,none⟩ :=
  PairLeaves.paired rowp4158_0 pricep4158_0 (by decide +kernel) (none) (by decide)

theorem billp4158 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,31,some 31,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4158_0)

private def rowcell4159_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,32,some 32,257387,[MeasuredChoices.test64],[AxisChoices.test1795]⟩
private def pricecell4159_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4159_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,32,some 32,257387,none⟩ :=
  PairLeaves.paired rowcell4159_0 pricecell4159_0 (by decide +kernel) (none) (by decide)

theorem billcell4159 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,32,some 32,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4159_0)

private def rowcell4160_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,33,some 33,257387,[MeasuredChoices.test64],[AxisChoices.test1796]⟩
private def pricecell4160_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4160_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,33,some 33,257387,none⟩ :=
  PairLeaves.paired rowcell4160_0 pricecell4160_0 (by decide +kernel) (none) (by decide)

theorem billcell4160 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,33,some 33,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4160_0)

private def rowcell4161_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,34,some 34,257387,[MeasuredChoices.test64],[AxisChoices.test1797]⟩
private def pricecell4161_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4161_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,34,some 34,257387,none⟩ :=
  PairLeaves.paired rowcell4161_0 pricecell4161_0 (by decide +kernel) (none) (by decide)

theorem billcell4161 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,34,some 34,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4161_0)

private def rowcell4162_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,35,some 35,257387,[MeasuredChoices.test64],[AxisChoices.test1798]⟩
private def pricecell4162_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4162_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,35,some 35,257387,none⟩ :=
  PairLeaves.paired rowcell4162_0 pricecell4162_0 (by decide +kernel) (none) (by decide)

theorem billcell4162 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,35,some 35,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4162_0)

private def rowcell4163_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,36,some 36,257387,[MeasuredChoices.test64],[AxisChoices.test1799]⟩
private def pricecell4163_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4163_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,36,some 36,257387,none⟩ :=
  PairLeaves.paired rowcell4163_0 pricecell4163_0 (by decide +kernel) (none) (by decide)

theorem billcell4163 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,36,some 36,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4163_0)

private def rowcell4164_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,37,some 37,257387,[MeasuredChoices.test64],[AxisChoices.test1800]⟩
private def pricecell4164_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4164_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,37,some 37,257387,none⟩ :=
  PairLeaves.paired rowcell4164_0 pricecell4164_0 (by decide +kernel) (none) (by decide)

theorem billcell4164 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,37,some 37,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4164_0)

private def rowcell4165_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,38,some 38,257387,[MeasuredChoices.test64],[AxisChoices.test1800]⟩
private def pricecell4165_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4165_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,38,some 38,257387,none⟩ :=
  PairLeaves.paired rowcell4165_0 pricecell4165_0 (by decide +kernel) (none) (by decide)

theorem billcell4165 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,38,some 38,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4165_0)

private def rowcell4166_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,39,some 39,257387,[MeasuredChoices.test64],[AxisChoices.test1802]⟩
private def pricecell4166_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4166_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,39,some 39,257387,none⟩ :=
  PairLeaves.paired rowcell4166_0 pricecell4166_0 (by decide +kernel) (none) (by decide)

theorem billcell4166 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,39,some 39,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4166_0)

private def rowcell4167_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,40,some 40,257387,[MeasuredChoices.test64],[AxisChoices.test1803]⟩
private def pricecell4167_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4167_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,40,some 40,257387,none⟩ :=
  PairLeaves.paired rowcell4167_0 pricecell4167_0 (by decide +kernel) (none) (by decide)

theorem billcell4167 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,40,some 40,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4167_0)

private def rowcell4168_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,41,some 41,257387,[MeasuredChoices.test64],[AxisChoices.test1804]⟩
private def pricecell4168_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4168_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,41,some 41,257387,none⟩ :=
  PairLeaves.paired rowcell4168_0 pricecell4168_0 (by decide +kernel) (none) (by decide)

theorem billcell4168 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,41,some 41,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4168_0)

private def rowcell4169_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,42,some 42,257387,[MeasuredChoices.test64],[AxisChoices.test1804]⟩
private def pricecell4169_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4169_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,42,some 42,257387,none⟩ :=
  PairLeaves.paired rowcell4169_0 pricecell4169_0 (by decide +kernel) (none) (by decide)

theorem billcell4169 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,42,some 42,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4169_0)

private def rowcell4170_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,43,some 43,257387,[MeasuredChoices.test64],[AxisChoices.test1806]⟩
private def pricecell4170_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4170_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,43,some 43,257387,none⟩ :=
  PairLeaves.paired rowcell4170_0 pricecell4170_0 (by decide +kernel) (none) (by decide)

theorem billcell4170 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,43,some 43,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4170_0)

private def rowcell4171_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,44,some 44,257387,[MeasuredChoices.test64],[AxisChoices.test1807]⟩
private def pricecell4171_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4171_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,44,some 44,257387,none⟩ :=
  PairLeaves.paired rowcell4171_0 pricecell4171_0 (by decide +kernel) (none) (by decide)

theorem billcell4171 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,44,some 44,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4171_0)

private def rowcell4172_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,45,some 45,257387,[MeasuredChoices.test64],[AxisChoices.test1808]⟩
private def pricecell4172_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4172_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,45,some 45,257387,none⟩ :=
  PairLeaves.paired rowcell4172_0 pricecell4172_0 (by decide +kernel) (none) (by decide)

theorem billcell4172 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,45,some 45,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4172_0)

private def rowcell4173_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,46,some 46,257387,[MeasuredChoices.test64],[AxisChoices.test1809]⟩
private def pricecell4173_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4173_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,46,some 46,257387,none⟩ :=
  PairLeaves.paired rowcell4173_0 pricecell4173_0 (by decide +kernel) (none) (by decide)

theorem billcell4173 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,46,some 46,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4173_0)

private def rowcell4174_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,47,some 47,257387,[MeasuredChoices.test64],[AxisChoices.test1809]⟩
private def pricecell4174_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4174_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,47,some 47,257387,none⟩ :=
  PairLeaves.paired rowcell4174_0 pricecell4174_0 (by decide +kernel) (none) (by decide)

theorem billcell4174 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,47,some 47,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4174_0)

private def rowp4175_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,48,some 48,257387,[MeasuredChoices.test64],[AxisChoices.test1809,AxisChoices.test1811]⟩
private def pricep4175_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafp4175_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,48,some 48,257387,none⟩ :=
  PairLeaves.paired rowp4175_0 pricep4175_0 (by decide +kernel) (none) (by decide)

theorem billp4175 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,48,some 48,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4175_0)

private def rowp4176_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,49,some 49,257387,[MeasuredChoices.test64],[AxisChoices.test1812]⟩
private def pricep4176_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafp4176_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,49,some 49,257387,none⟩ :=
  PairLeaves.paired rowp4176_0 pricep4176_0 (by decide +kernel) (none) (by decide)

theorem billp4176 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,49,some 49,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4176_0)

private def rowp4177_0 : PairCell.Row := ⟨64,656,9,2,50,some 50,50,some 50,257387,[MeasuredChoices.test64],[AxisChoices.test1813]⟩
private def pricep4177_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafp4177_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,50,some 50⟩,50,some 50,257387,none⟩ :=
  PairLeaves.paired rowp4177_0 pricep4177_0 (by decide +kernel) (none) (by decide)

theorem billp4177 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,50,some 50⟩,50,some 50,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4177_0)

private def rowcell4075_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,0,some 0,257387,[MeasuredChoices.test66],[]⟩
private def pricecell4075_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4075_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,0,some 0,257387,none⟩ :=
  PairLeaves.paired rowcell4075_0 pricecell4075_0 (by decide +kernel) (none) (by decide)

theorem billcell4075 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,0,some 0,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4075_0)

private def rowcell4076_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,1,some 1,257387,[MeasuredChoices.test66],[]⟩
private def pricecell4076_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4076_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,1,some 1,257387,none⟩ :=
  PairLeaves.paired rowcell4076_0 pricecell4076_0 (by decide +kernel) (none) (by decide)

theorem billcell4076 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,1,some 1,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4076_0)

private def rowcell4077_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,2,some 2,257387,[MeasuredChoices.test66],[]⟩
private def pricecell4077_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4077_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,2,some 2,257387,none⟩ :=
  PairLeaves.paired rowcell4077_0 pricecell4077_0 (by decide +kernel) (none) (by decide)

theorem billcell4077 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,2,some 2,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4077_0)

private def rowcell4078_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,3,some 3,257387,[MeasuredChoices.test66],[]⟩
private def pricecell4078_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4078_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,3,some 3,257387,none⟩ :=
  PairLeaves.paired rowcell4078_0 pricecell4078_0 (by decide +kernel) (none) (by decide)

theorem billcell4078 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,3,some 3,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4078_0)

private def rowcell4079_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,4,some 4,257387,[MeasuredChoices.test66],[]⟩
private def pricecell4079_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4079_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,4,some 4,257387,none⟩ :=
  PairLeaves.paired rowcell4079_0 pricecell4079_0 (by decide +kernel) (none) (by decide)

theorem billcell4079 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,4,some 4,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4079_0)

private def rowcell4080_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,5,some 5,257387,[MeasuredChoices.test66],[]⟩
private def pricecell4080_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4080_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,5,some 5,257387,none⟩ :=
  PairLeaves.paired rowcell4080_0 pricecell4080_0 (by decide +kernel) (none) (by decide)

theorem billcell4080 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,5,some 5,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4080_0)

private def rowcell4081_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,6,some 6,257387,[MeasuredChoices.test66],[]⟩
private def pricecell4081_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4081_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,6,some 6,257387,none⟩ :=
  PairLeaves.paired rowcell4081_0 pricecell4081_0 (by decide +kernel) (none) (by decide)

theorem billcell4081 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,6,some 6,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4081_0)

private def rowcell4082_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,7,some 7,257387,[MeasuredChoices.test66],[]⟩
private def pricecell4082_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4082_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,7,some 7,257387,none⟩ :=
  PairLeaves.paired rowcell4082_0 pricecell4082_0 (by decide +kernel) (none) (by decide)

theorem billcell4082 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,7,some 7,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4082_0)

private def rowcell4083_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,8,some 8,257387,[MeasuredChoices.test66],[]⟩
private def pricecell4083_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4083_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,8,some 8,257387,none⟩ :=
  PairLeaves.paired rowcell4083_0 pricecell4083_0 (by decide +kernel) (none) (by decide)

theorem billcell4083 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,8,some 8,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4083_0)

private def rowcell4084_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,9,some 9,257387,[MeasuredChoices.test66],[]⟩
private def pricecell4084_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4084_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,9,some 9,257387,none⟩ :=
  PairLeaves.paired rowcell4084_0 pricecell4084_0 (by decide +kernel) (none) (by decide)

theorem billcell4084 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,9,some 9,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4084_0)

private def rowcell4085_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,10,some 10,257387,[MeasuredChoices.test66],[]⟩
private def pricecell4085_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4085_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,10,some 10,257387,none⟩ :=
  PairLeaves.paired rowcell4085_0 pricecell4085_0 (by decide +kernel) (none) (by decide)

theorem billcell4085 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,10,some 10,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4085_0)

private def rowcell4086_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,11,some 11,257387,[MeasuredChoices.test66],[AxisChoices.test1774]⟩
private def pricecell4086_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4086_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,11,some 11,257387,none⟩ :=
  PairLeaves.paired rowcell4086_0 pricecell4086_0 (by decide +kernel) (none) (by decide)

theorem billcell4086 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,11,some 11,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4086_0)

private def rowcell4087_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,12,some 12,257387,[MeasuredChoices.test66],[AxisChoices.test1775]⟩
private def pricecell4087_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4087_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,12,some 12,257387,none⟩ :=
  PairLeaves.paired rowcell4087_0 pricecell4087_0 (by decide +kernel) (none) (by decide)

theorem billcell4087 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,12,some 12,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4087_0)

private def rowcell4088_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,13,some 13,257387,[MeasuredChoices.test66],[AxisChoices.test1776]⟩
private def pricecell4088_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4088_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,13,some 13,257387,none⟩ :=
  PairLeaves.paired rowcell4088_0 pricecell4088_0 (by decide +kernel) (none) (by decide)

theorem billcell4088 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,13,some 13,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4088_0)

private def rowcell4089_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,14,some 14,257387,[MeasuredChoices.test66],[AxisChoices.test1777]⟩
private def pricecell4089_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4089_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,14,some 14,257387,none⟩ :=
  PairLeaves.paired rowcell4089_0 pricecell4089_0 (by decide +kernel) (none) (by decide)

theorem billcell4089 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,14,some 14,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4089_0)

private def rowcell4090_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,15,some 15,257387,[MeasuredChoices.test66],[AxisChoices.test1778]⟩
private def pricecell4090_0 : PairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩
private theorem leafcell4090_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,15,some 15,257387,none⟩ :=
  PairLeaves.paired rowcell4090_0 pricecell4090_0 (by decide +kernel) (none) (by decide)

theorem billcell4090 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,15,some 15,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4090_0)

private def rowcell4091_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,16,some 16,257387,[MeasuredChoices.test66],[AxisChoices.test1779]⟩
private def pricecell4091_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4091_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,16,some 16,257387,none⟩ :=
  PairLeaves.paired rowcell4091_0 pricecell4091_0 (by decide +kernel) (none) (by decide)

theorem billcell4091 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,16,some 16,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4091_0)

private def rowcell4092_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,17,some 17,257387,[MeasuredChoices.test66],[AxisChoices.test1780]⟩
private def pricecell4092_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4092_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,17,some 17,257387,none⟩ :=
  PairLeaves.paired rowcell4092_0 pricecell4092_0 (by decide +kernel) (none) (by decide)

theorem billcell4092 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,17,some 17,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4092_0)

private def rowcell4093_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,18,some 18,257387,[MeasuredChoices.test66],[AxisChoices.test1781]⟩
private def pricecell4093_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4093_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,18,some 18,257387,none⟩ :=
  PairLeaves.paired rowcell4093_0 pricecell4093_0 (by decide +kernel) (none) (by decide)

theorem billcell4093 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,18,some 18,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4093_0)

private def rowcell4094_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,19,some 19,257387,[MeasuredChoices.test66],[AxisChoices.test1782]⟩
private def pricecell4094_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4094_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,19,some 19,257387,none⟩ :=
  PairLeaves.paired rowcell4094_0 pricecell4094_0 (by decide +kernel) (none) (by decide)

theorem billcell4094 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,19,some 19,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4094_0)

private def rowcell4095_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,20,some 20,257387,[MeasuredChoices.test66],[AxisChoices.test1783]⟩
private def pricecell4095_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4095_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,20,some 20,257387,none⟩ :=
  PairLeaves.paired rowcell4095_0 pricecell4095_0 (by decide +kernel) (none) (by decide)

theorem billcell4095 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,20,some 20,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4095_0)

private def rowcell4096_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,21,some 21,257387,[MeasuredChoices.test66],[AxisChoices.test1784]⟩
private def pricecell4096_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4096_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,21,some 21,257387,none⟩ :=
  PairLeaves.paired rowcell4096_0 pricecell4096_0 (by decide +kernel) (none) (by decide)

theorem billcell4096 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,21,some 21,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4096_0)

private def rowcell4097_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,22,some 22,257387,[MeasuredChoices.test66],[AxisChoices.test1785]⟩
private def pricecell4097_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4097_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,22,some 22,257387,none⟩ :=
  PairLeaves.paired rowcell4097_0 pricecell4097_0 (by decide +kernel) (none) (by decide)

theorem billcell4097 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,22,some 22,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4097_0)

private def rowcell4098_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,23,some 23,257387,[MeasuredChoices.test66],[AxisChoices.test1786]⟩
private def pricecell4098_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4098_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,23,some 23,257387,none⟩ :=
  PairLeaves.paired rowcell4098_0 pricecell4098_0 (by decide +kernel) (none) (by decide)

theorem billcell4098 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,23,some 23,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4098_0)

private def rowcell4099_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,24,some 24,257387,[MeasuredChoices.test66],[AxisChoices.test1787]⟩
private def pricecell4099_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4099_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,24,some 24,257387,none⟩ :=
  PairLeaves.paired rowcell4099_0 pricecell4099_0 (by decide +kernel) (none) (by decide)

theorem billcell4099 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,24,some 24,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4099_0)

private def rowcell4100_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,25,some 25,257387,[MeasuredChoices.test66],[AxisChoices.test1788]⟩
private def pricecell4100_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4100_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,25,some 25,257387,none⟩ :=
  PairLeaves.paired rowcell4100_0 pricecell4100_0 (by decide +kernel) (none) (by decide)

theorem billcell4100 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,25,some 25,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4100_0)

private def rowcell4101_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,26,some 26,257387,[MeasuredChoices.test66],[AxisChoices.test1789]⟩
private def pricecell4101_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4101_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,26,some 26,257387,none⟩ :=
  PairLeaves.paired rowcell4101_0 pricecell4101_0 (by decide +kernel) (none) (by decide)

theorem billcell4101 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,26,some 26,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4101_0)

private def rowcell4102_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,27,some 27,257387,[MeasuredChoices.test66],[AxisChoices.test1790]⟩
private def pricecell4102_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4102_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,27,some 27,257387,none⟩ :=
  PairLeaves.paired rowcell4102_0 pricecell4102_0 (by decide +kernel) (none) (by decide)

theorem billcell4102 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,27,some 27,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4102_0)

private def rowcell4103_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,28,some 28,257387,[MeasuredChoices.test66],[AxisChoices.test1791]⟩
private def pricecell4103_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4103_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,28,some 28,257387,none⟩ :=
  PairLeaves.paired rowcell4103_0 pricecell4103_0 (by decide +kernel) (none) (by decide)

theorem billcell4103 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,28,some 28,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4103_0)

private def rowcell4104_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,29,some 29,257387,[MeasuredChoices.test66],[AxisChoices.test1792]⟩
private def pricecell4104_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4104_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,29,some 29,257387,none⟩ :=
  PairLeaves.paired rowcell4104_0 pricecell4104_0 (by decide +kernel) (none) (by decide)

theorem billcell4104 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,29,some 29,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4104_0)

private def rowp4105_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,30,some 30,257387,[MeasuredChoices.test66],[AxisChoices.test1792,AxisChoices.test1793]⟩
private def pricep4105_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafp4105_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,30,some 30,257387,none⟩ :=
  PairLeaves.paired rowp4105_0 pricep4105_0 (by decide +kernel) (none) (by decide)

theorem billp4105 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,30,some 30,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4105_0)

private def rowp4106_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,31,some 31,257387,[MeasuredChoices.test66],[AxisChoices.test1794]⟩
private def pricep4106_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafp4106_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,31,some 31,257387,none⟩ :=
  PairLeaves.paired rowp4106_0 pricep4106_0 (by decide +kernel) (none) (by decide)

theorem billp4106 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,31,some 31,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4106_0)

private def rowcell4107_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,32,some 32,257387,[MeasuredChoices.test66],[AxisChoices.test1795]⟩
private def pricecell4107_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4107_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,32,some 32,257387,none⟩ :=
  PairLeaves.paired rowcell4107_0 pricecell4107_0 (by decide +kernel) (none) (by decide)

theorem billcell4107 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,32,some 32,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4107_0)

private def rowcell4108_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,33,some 33,257387,[MeasuredChoices.test66],[AxisChoices.test1796]⟩
private def pricecell4108_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4108_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,33,some 33,257387,none⟩ :=
  PairLeaves.paired rowcell4108_0 pricecell4108_0 (by decide +kernel) (none) (by decide)

theorem billcell4108 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,33,some 33,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4108_0)

private def rowcell4109_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,34,some 34,257387,[MeasuredChoices.test66],[AxisChoices.test1797]⟩
private def pricecell4109_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4109_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,34,some 34,257387,none⟩ :=
  PairLeaves.paired rowcell4109_0 pricecell4109_0 (by decide +kernel) (none) (by decide)

theorem billcell4109 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,34,some 34,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4109_0)

private def rowcell4110_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,35,some 35,257387,[MeasuredChoices.test66],[AxisChoices.test1798]⟩
private def pricecell4110_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4110_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,35,some 35,257387,none⟩ :=
  PairLeaves.paired rowcell4110_0 pricecell4110_0 (by decide +kernel) (none) (by decide)

theorem billcell4110 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,35,some 35,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4110_0)

private def rowcell4111_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,36,some 36,257387,[MeasuredChoices.test66],[AxisChoices.test1799]⟩
private def pricecell4111_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4111_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,36,some 36,257387,none⟩ :=
  PairLeaves.paired rowcell4111_0 pricecell4111_0 (by decide +kernel) (none) (by decide)

theorem billcell4111 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,36,some 36,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4111_0)

private def rowcell4112_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,37,some 37,257387,[MeasuredChoices.test66],[AxisChoices.test1800]⟩
private def pricecell4112_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4112_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,37,some 37,257387,none⟩ :=
  PairLeaves.paired rowcell4112_0 pricecell4112_0 (by decide +kernel) (none) (by decide)

theorem billcell4112 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,37,some 37,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4112_0)

private def rowcell4113_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,38,some 38,257387,[MeasuredChoices.test66],[AxisChoices.test1800]⟩
private def pricecell4113_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4113_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,38,some 38,257387,none⟩ :=
  PairLeaves.paired rowcell4113_0 pricecell4113_0 (by decide +kernel) (none) (by decide)

theorem billcell4113 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,38,some 38,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4113_0)

private def rowcell4114_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,39,some 39,257387,[MeasuredChoices.test66],[AxisChoices.test1802]⟩
private def pricecell4114_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4114_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,39,some 39,257387,none⟩ :=
  PairLeaves.paired rowcell4114_0 pricecell4114_0 (by decide +kernel) (none) (by decide)

theorem billcell4114 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,39,some 39,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4114_0)

private def rowcell4115_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,40,some 40,257387,[MeasuredChoices.test66],[AxisChoices.test1803]⟩
private def pricecell4115_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4115_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,40,some 40,257387,none⟩ :=
  PairLeaves.paired rowcell4115_0 pricecell4115_0 (by decide +kernel) (none) (by decide)

theorem billcell4115 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,40,some 40,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4115_0)

private def rowcell4116_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,41,some 41,257387,[MeasuredChoices.test66],[AxisChoices.test1804]⟩
private def pricecell4116_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4116_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,41,some 41,257387,none⟩ :=
  PairLeaves.paired rowcell4116_0 pricecell4116_0 (by decide +kernel) (none) (by decide)

theorem billcell4116 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,41,some 41,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4116_0)

private def rowcell4117_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,42,some 42,257387,[MeasuredChoices.test66],[AxisChoices.test1804]⟩
private def pricecell4117_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4117_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,42,some 42,257387,none⟩ :=
  PairLeaves.paired rowcell4117_0 pricecell4117_0 (by decide +kernel) (none) (by decide)

theorem billcell4117 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,42,some 42,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4117_0)

private def rowcell4118_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,43,some 43,257387,[MeasuredChoices.test66],[AxisChoices.test1806]⟩
private def pricecell4118_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4118_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,43,some 43,257387,none⟩ :=
  PairLeaves.paired rowcell4118_0 pricecell4118_0 (by decide +kernel) (none) (by decide)

theorem billcell4118 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,43,some 43,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4118_0)

private def rowcell4119_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,44,some 44,257387,[MeasuredChoices.test66],[AxisChoices.test1807]⟩
private def pricecell4119_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4119_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,44,some 44,257387,none⟩ :=
  PairLeaves.paired rowcell4119_0 pricecell4119_0 (by decide +kernel) (none) (by decide)

theorem billcell4119 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,44,some 44,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4119_0)

private def rowcell4120_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,45,some 45,257387,[MeasuredChoices.test66],[AxisChoices.test1808]⟩
private def pricecell4120_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4120_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,45,some 45,257387,none⟩ :=
  PairLeaves.paired rowcell4120_0 pricecell4120_0 (by decide +kernel) (none) (by decide)

theorem billcell4120 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,45,some 45,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4120_0)

private def rowcell4121_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,46,some 46,257387,[MeasuredChoices.test66],[AxisChoices.test1809]⟩
private def pricecell4121_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4121_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,46,some 46,257387,none⟩ :=
  PairLeaves.paired rowcell4121_0 pricecell4121_0 (by decide +kernel) (none) (by decide)

theorem billcell4121 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,46,some 46,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4121_0)

private def rowcell4122_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,47,some 47,257387,[MeasuredChoices.test66],[AxisChoices.test1809]⟩
private def pricecell4122_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafcell4122_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,47,some 47,257387,none⟩ :=
  PairLeaves.paired rowcell4122_0 pricecell4122_0 (by decide +kernel) (none) (by decide)

theorem billcell4122 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,47,some 47,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4122_0)

private def rowp4123_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,48,some 48,257387,[MeasuredChoices.test66],[AxisChoices.test1809,AxisChoices.test1811]⟩
private def pricep4123_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafp4123_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,48,some 48,257387,none⟩ :=
  PairLeaves.paired rowp4123_0 pricep4123_0 (by decide +kernel) (none) (by decide)

theorem billp4123 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,48,some 48,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4123_0)

private def rowp4124_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,49,some 49,257387,[MeasuredChoices.test66],[AxisChoices.test1812]⟩
private def pricep4124_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafp4124_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,49,some 49,257387,none⟩ :=
  PairLeaves.paired rowp4124_0 pricep4124_0 (by decide +kernel) (none) (by decide)

theorem billp4124 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,49,some 49,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4124_0)

private def rowp4125_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,50,some 50,257387,[MeasuredChoices.test66],[AxisChoices.test1813]⟩
private def pricep4125_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafp4125_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,50,some 50,257387,none⟩ :=
  PairLeaves.paired rowp4125_0 pricep4125_0 (by decide +kernel) (none) (by decide)

theorem billp4125 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,50,some 50,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4125_0)

private def rowp4126_0 : PairCell.Row := ⟨64,656,9,2,51,some 51,51,some 51,257387,[MeasuredChoices.test66],[AxisChoices.test1814]⟩
private def pricep4126_0 : PairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
private theorem leafp4126_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,51,some 51⟩,51,some 51,257387,none⟩ :=
  PairLeaves.paired rowp4126_0 pricep4126_0 (by decide +kernel) (none) (by decide)

theorem billp4126 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,51,some 51⟩,51,some 51,257191,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafp4126_0)

private def rowcell4073_0 : PairCell.Row := ⟨64,656,9,2,52,some 52,0,none,257387,[MeasuredChoices.test66,MeasuredChoices.test69],[]⟩
private def pricecell4073_0 : PairPrices.Decision := ⟨(.node 8026088159318967),.intersection,.impossible,288407⟩
private theorem leafcell4073_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,52,some 52⟩,0,none,257387,some 288407⟩ :=
  PairLeaves.paired rowcell4073_0 pricecell4073_0 (by decide +kernel) (some 288407) (by decide)

theorem billcell4073 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,52,some 52⟩,0,none,257191,some 288407⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (AlternateDispatch.raiseWeight (by decide) leafcell4073_0)

private def rowcell4074_0 : PairCell.Row := ⟨64,656,9,2,52,some 52,0,none,288407,[MeasuredChoices.test116,MeasuredChoices.test117],[]⟩
private def pricecell4074_0 : PairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
private theorem leafcell4074_0 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,9,2,52,some 52⟩,0,none,288407,none⟩ :=
  PairLeaves.paired rowcell4074_0 pricecell4074_0 (by decide +kernel) (none) (by decide)

theorem billcell4074 : PairRoute.Done (3:Fin 18) ⟨⟨64,656,12,2,52,some 52⟩,0,none,288407,none⟩ :=
  PairRoute.withNineBelow (by decide) (by decide) (by decide) (leafcell4074_0)

end Research6970.Height2313.Research6969.SeedFourGrade656

end ZMerged_R6970Height2308Seed4HighGrade
