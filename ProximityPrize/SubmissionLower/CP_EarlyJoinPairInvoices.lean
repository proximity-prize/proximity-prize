import ProximityPrize.SubmissionLower.CP_EarlyJoinNormalCatalogue
import ProximityPrize.SubmissionLower.CP_EarlyJoinMeasures
set_option Elab.async false

-- merge9 module CP_EarlyJoinPairGeometry
section Merged_CP_EarlyJoinPairGeometry

set_option Elab.async false

section Z6969Source1018
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPackets
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation L)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface SeedField Parent ProjectedProduct)
open Lower6960
open Mid6971RescueGeometry (Model Family word)
open Research6966
open PadeNativeQuotient (Native)
open EarlyJoinNormalPacket (Pair)
open EarlyJoinNormalPacket.NormalCatalogue (mainBook rescueBook savedMainGrade savedRescueGrade seed)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

structure State (i:Fin 18) where
  u:P1.Words
  del:Finset I
  model:Model u del
  labels:Finset K
  F:Family model labels
  D:PoleData model.overhead.toNat
  crt:CRTLift D
  lower:2334≤model.overhead.toNat
  higher:model.overhead.toNat≤2411
  nodes:∀j:I,(poleProduct D).eval (algebraMap K L (K1.node j))≠0
  residues:∀z∈labels,MarkResidues D (model.label z) (F.scalar z)
  H:Jet
  prime:Prime H
  slope:H.natDegree=1
  nonlinear:2≤jetDegree H
  helperCaps:K1_14_2_2.RowCaps H (EarlyJoinRescue.graphShape 2 (seed i))
  helperSeed:seedDegree H=seed i
  pair:Pair F crt H (mainBook i) (rescueBook i)
  mainGrade:pair.mainGrade=savedMainGrade i
  rescueGrade:pair.rescueGrade=savedRescueGrade i
  f:Equation
  product:ProjectedProduct (pair.main∪pair.rescue) f
  high:22≤f.natDegree
  graph:Pade.Row SeedField
  native:Native graph
  gp:graph.primitive
  graphBound:graph.graphDegree≤Checkpoint.EarlyJoinSpread.maxGraph (Checkpoint.EarlyJoinSpread.band f.natDegree)
  controls:Pade.Controls (graph.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets (pair.main∪pair.rescue))
    (Checkpoint.EarlyJoinSpread.content (Checkpoint.EarlyJoinSpread.band f.natDegree))
  physical:HelperPhysicalModel.Model crt native.poly

def Goal:Prop:=∀(i:Fin 18)(s:State i),s.labels.card≤274779277239088019

theorem State.degree_bound {i} (s:State i):s.f.natDegree≤savedMainGrade i+savedRescueGrade i:=by
  obtain ⟨fm,pm⟩:=JointProjection.exists_product s.pair.main (fun q h=>(s.pair.mainGeo q h).1)
  obtain ⟨fr,pr⟩:=JointProjection.exists_product s.pair.rescue (fun q h=>(s.pair.rescueGeo q h).1)
  have div:s.f∣fm*fr:=NativeOrdinateMass.divides_of_member s.product (by
    intro q hq;rw [map_mul];rcases mem_union.mp hq with a|b
    · exact q.asIdeal.mul_mem_right _ (pm.vanishes a)
    · exact q.asIdeal.mul_mem_left _ (pr.vanishes b))
  have degree:=natDegree_le_of_dvd div (mul_ne_zero pm.primitive.ne_zero pr.primitive.ne_zero)
  rw [natDegree_mul pm.primitive.ne_zero pr.primitive.ne_zero] at degree
  have m:=(JointProjection.measures pm s.pair.aSrc s.pair.mainActive s.pair.mainOrigin).1.trans s.pair.mainDegreeCap
  have r:=(JointProjection.measures pr s.pair.bSrc s.pair.rescueActive s.pair.rescueOrigin).1.trans s.pair.rescueDegreeCap
  exact degree.trans (Nat.add_le_add (m.trans_eq s.mainGrade) (r.trans_eq s.rescueGrade))

end
end Research6969.EarlyJoinHighPackets
end Z6969Source1018

section Z6969Source0832
set_option autoImplicit true
namespace Research6969.EarlyJoinGraphPartition
noncomputable section
open K1 (I K p)
open K1_14 (Jet Equation Seeds FX jetAt atX graphEval)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (mass Active)
open K1_14_3 (Surface SeedField Parent)
open Research6966
open NearBook (owning outside ownerSources otherSources split_mass)
open PadeNativeQuotient (Native)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

abbrev On {u deleted} {M:P1.ModelAt 33775 u deleted} {Γ} (F:P1.FamilyAt 179720 M Γ)
    (q:Surface) (z:K):Prop:=∀ P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0

structure Split {u deleted} {M:P1.ModelAt 33775 u deleted} {Γ} (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (S:Finset Surface) (G:Jet) where
  onEq:Equation
  offEq:Equation
  onLabels:Finset K
  offLabels:Finset K
  onProduct:JointProjection.Product (owning G S) onEq
  offProduct:JointProjection.Product (outside G S) offEq
  onSub:onLabels⊆T
  offSub:offLabels⊆T
  size:onLabels.card+offLabels.card=T.card
  onMarks:∀z∈onLabels,∃q∈owning G S,On F q z
  offMarks:∀z∈offLabels,∃q∈outside G S,On F q z

theorem exists_split {u deleted} {M:P1.ModelAt 33775 u deleted} {Γ} (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (S:Finset Surface) (G:Jet) (geo:∀q∈S,Parent q) (cover:∀z∈T,∃q∈S,On F q z):
    Nonempty (Split F T S G) := by
  classical
  obtain ⟨a,pa⟩:=JointProjection.exists_product (owning G S) (fun q h=>geo q (mem_filter.mp h).1)
  obtain ⟨b,pb⟩:=JointProjection.exists_product (outside G S) (fun q h=>geo q (mem_filter.mp h).1)
  let owned:=T.filter fun z=>∃q∈owning G S,On F q z
  have sub:owned⊆T:=filter_subset _ _
  refine ⟨⟨a,b,owned,T\owned,pa,pb,sub,sdiff_subset,?_,fun z hz=>(mem_filter.mp hz).2,?_⟩⟩
  · rw [Nat.add_comm];exact card_sdiff_add_card_eq_card sub
  · intro z hz
    obtain ⟨present,off⟩:=mem_sdiff.mp hz
    obtain ⟨q,hq,mark⟩:=cover z present
    refine ⟨q,mem_filter.mpr ⟨hq,?_⟩,mark⟩
    intro hit
    exact off (mem_filter.mpr ⟨present,q,mem_filter.mpr ⟨hq,hit⟩,mark⟩)

theorem measured {u deleted} {M:P1.ModelAt 33775 u deleted} {Γ T S G} {F:P1.FamilyAt 179720 M Γ}
    (P:Split F T S G) (sources:Finset (Ideal Ambient)) (active:∀J∈sources,Active J)
    (origins:∀q∈S,∃J∈sources,q.asIdeal=J.comap toJet):
    P.onEq.natDegree+P.offEq.natDegree≤mass sources 0 ∧
      K1_14_4.seedDegree P.onEq+K1_14_4.seedDegree P.offEq≤mass sources 1 := by
  have geomA:=JointProjection.measures P.onProduct (ownerSources G sources)
    (fun Q h=>active Q (mem_filter.mp h).1) (by
      intro q h
      obtain ⟨Q,hQ,eq⟩:=origins q (mem_filter.mp h).1
      exact ⟨Q,mem_filter.mpr ⟨hQ,by have own: G∈q.asIdeal:=(mem_filter.mp h).2;rwa [eq] at own⟩,eq⟩)
  have geomB:=JointProjection.measures P.offProduct (otherSources G sources)
    (fun Q h=>active Q (mem_filter.mp h).1) (by
      intro q h
      obtain ⟨Q,hQ,eq⟩:=origins q (mem_filter.mp h).1
      exact ⟨Q,mem_filter.mpr ⟨hQ,by have off: G∉q.asIdeal:=(mem_filter.mp h).2;rwa [eq] at off⟩,eq⟩)
  exact ⟨(Nat.add_le_add geomA.1 geomB.1).trans_eq (split_mass ..),(Nat.add_le_add geomA.2 geomB.2).trans_eq (split_mass ..)⟩

theorem labels_root {u deleted} {M:P1.ModelAt 33775 u deleted} {Γ T S G} {F:P1.FamilyAt 179720 M Γ}
    (P:Split F T S G):
    (∀z∈P.onLabels,(P.onEq.map (graphEval (M.label z))).eval (atX (F.scalar z))=0) ∧
    (∀z∈P.offLabels,(P.offEq.map (graphEval (M.label z))).eval (atX (F.scalar z))=0) := by
  constructor
  · intro z hz
    obtain ⟨q,hq,on⟩:=P.onMarks z hz
    have src:=on (C P.onEq) (P.onProduct.vanishes hq)
    simpa [jetAt,Polynomial.eval_map] using src
  · intro z hz
    obtain ⟨q,hq,on⟩:=P.offMarks z hz
    have src:=on (C P.offEq) (P.offProduct.vanishes hq)
    simpa [jetAt,Polynomial.eval_map] using src

end
end Research6969.EarlyJoinGraphPartition
end Z6969Source0832

section Z6969Source0833
set_option autoImplicit true
namespace Research6969.EarlyJoinOwnedTariffs
noncomputable section
open K1 (K p)
open K1_14 (Equation atX jetAt)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open EarlyJoinGraphPartition (Split)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500

variable {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ) (sub:T⊆Γ)
variable {parents:Finset Surface} {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
variable (S:Split F T parents N.poly)

theorem owners:NativeAffineRows.Owned F S.onLabels (NearBook.owning N.poly parents) N:=by
  intro z hz
  obtain ⟨q,hq,on⟩:=S.onMarks z hz
  exact ⟨q,hq,(mem_filter.mp hq).2,on⟩

include sub in
theorem marked {v w:ℕ} (high:M.overhead.toNat≤2432)
    (onGrade:S.onEq.natDegree<64) (offGrade:S.offEq.natDegree<64)
    (onSeed:K1_14_4.seedDegree S.onEq≤v) (offSeed:K1_14_4.seedDegree S.offEq≤w)
    (onChar:(2*S.onEq.natDegree-1)*v<p) (offChar:(2*S.offEq.natDegree-1)*w<p) :
    S.onLabels.card≤JointMarked.price S.onEq.natDegree v ∧
    S.offLabels.card≤JointMarked.price S.offEq.natDegree w :=
  ⟨Checkpoint.EarlyJoinMarked.owned_count_eval F (S.onSub.trans sub) high _ S.onProduct.primitive S.onProduct.separable onGrade
     onSeed onChar (EarlyJoinGraphPartition.labels_root S).1,
   Checkpoint.EarlyJoinMarked.owned_count_eval F (S.offSub.trans sub) high _ S.offProduct.primitive S.offProduct.separable offGrade
     offSeed offChar (EarlyJoinGraphPartition.labels_root S).2⟩

include sub gp
theorem nonlinear {d u v:ℕ} (large:2≤G.graphDegree) (up:0<u)
    (seed:∀j i,((N.poly.coeff j).coeff i).totalDegree≤u) (bound:K1_14_4.seedDegree S.onEq≤v)
    (small:(2*G.graphDegree-1)*u<p) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p) :
    S.onLabels.card≤(2*G.graphDegree-1)*((p+1)*u)+S.onEq.natDegree*Checkpoint.MidJoinStockWords.Rates.seedWeight d u^2+
      2*v*Checkpoint.MidJoinStockWords.Rates.seedWeight d u*Checkpoint.MidJoinStockWords.Rates.ordWeight d (G.graphDegree-1) := by
  have fit:179720≤Fintype.card K1.I:=by rw [show Fintype.card K1.I=262144 from Fintype.card_fin (2^18)];decide
  have a:=NativeSurfaceCount.price_equation F (S.onSub.trans sub) S.onProduct.primitive.ne_zero N gp large up
    seed ((K1_14_4.seedDegree_le_iff ..).mp bound) small phys dp gap fit tame (by
      intro z hz;obtain ⟨q,_,owned,atQ⟩:=owners F N S z hz
      exact NativeGraphMarks.mark_law N gp owned atQ) (fun z hz=>by
        have root:=(EarlyJoinGraphPartition.labels_root S).1 z hz
        simpa [evaluate,NativeSurfaceCount.label,K1_14.graphEval,Polynomial.eval_map] using root)
  exact NativeSurfaceCount.round_price a

theorem affine {d width:ℕ} (linear:G.graphDegree=1) (up:0<width)
    (seed:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width) (small:width<p)
    (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p) :
    S.onLabels.card≤p*width+(3*(d*width)^2*(262144-d)^3)/(179720-d)^3 := by
  apply NativeAffineTariff.price_floor F (S.onSub.trans sub) N gp linear width up _ small d phys tame dp gap
    (by decide) (owners F N S)
  intro j i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  rw [←Finsupp.degree_eq_weight_one]
  exact (MvPolynomial.le_totalDegree hm).trans (seed j i)

end
end Research6969.EarlyJoinOwnedTariffs
end Z6969Source0833

section Z6969Source0834
set_option autoImplicit true
namespace Research6969.EarlyJoinGraphLedger
noncomputable section
open Finset Polynomial
open K1 (K p)
open K1_14 (Equation)
open K1_14_3 (Surface)
open JointLedger (Book coefficient)
open EarlyJoinGraphPartition (Split)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

structure Inputs (b:Book) (gradeCap offCap:ℕ) where
  onDegree:ℕ
  offDegree:ℕ
  onSeed:ℕ
  offSeed:ℕ
  axis:ℕ
  onMarks:ℕ
  offMarks:ℕ
  degreeCap:onDegree≤gradeCap
  offSmall:offDegree≤offCap
  offRoom:offDegree≤gradeCap
  seedCap:onSeed+offSeed≤b.seedMass
  axisCap:axis≤onSeed
  offCost:offMarks≤(if offCap=0 then 0 else coefficient offCap)*offSeed+gradeCap^2

/-- Construct the input to the price ledger from actual projected parents.
The filtered on-graph and off-graph sources partition their seed mass. -/
theorem inputs {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} {F:P1.FamilyAt 179720 M Γ}
    {A G} (S:Split F T A G) (sub:T⊆Γ) (hi:M.overhead.toNat≤2432)
    (book:Book) (gradeCap offCap:ℕ) (ge:3≤gradeCap)
    (J:Finset (Ideal K1_14_2.Ambient)) (active:∀q∈J,K1_14_2_2.Active q)
    (origins:∀q∈A,∃j∈J,q.asIdeal=j.comap K1_14_2.toJet)
    (deg:K1_14_2_2.mass J 0≤gradeCap) (seed:K1_14_2_2.mass J 1≤book.seedMass)
    (off:S.offEq.natDegree≤offCap) (small:offCap<64) (guard:(2*offCap-1)*book.seedMass<p)
    (j:Fin 2) :
    ∃ t:Inputs book gradeCap offCap,
      t.onDegree=S.onEq.natDegree ∧ t.offDegree=S.offEq.natDegree ∧
      t.onSeed=K1_14_4.seedDegree S.onEq ∧ t.offSeed=K1_14_4.seedDegree S.offEq ∧
      t.axis=KoalaRect.axisDegree S.onEq j ∧ t.onMarks=S.onLabels.card ∧ t.offMarks=S.offLabels.card := by
  obtain ⟨ds,ss⟩:=EarlyJoinGraphPartition.measured S J active origins
  have mass:=ss.trans seed
  have g:=ds.trans deg
  have val:K1_14_4.seedDegree S.offEq≤book.seedMass:=by omega
  have actual:=Checkpoint.EarlyJoinMarked.owned_count_eval F (S.offSub.trans sub) hi S.offEq S.offProduct.primitive S.offProduct.separable
    (off.trans_lt small) le_rfl ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 off) _) val).trans_lt guard)
    (EarlyJoinGraphPartition.labels_root S).2
  have axis:=Research6966.NearBook.axis_total ((K1_14_4.seedDegree_le_iff S.onEq _).mp le_rfl) j
  exact ⟨⟨S.onEq.natDegree,S.offEq.natDegree,K1_14_4.seedDegree S.onEq,K1_14_4.seedDegree S.offEq,
    KoalaRect.axisDegree S.onEq j,S.onLabels.card,S.offLabels.card,by omega,off,by omega,mass,axis,
    actual.trans (marked_fee off (by omega) ge)⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def excess (b:Book) (gradeCap offCap:ℕ) (lo hi seedMax narrowMax:ℕ)
    (constant ordinate seed axisRate:ℤ) : ℤ :=
  let raw:ℤ:=((if offCap=0 then 0 else coefficient offCap):ℕ)
  let offNet:=max 0 (raw-b.seedCredit)
  let c:=seed-b.seedCredit-offNet
  offNet*b.seedMass+(gradeCap:ℤ)^2+constant+
    (ordinate-b.ordinateCredit)*(if 0≤ordinate-b.ordinateCredit then (hi:ℤ) else lo)+
    max 0 c*seedMax+(max 0 (c+axisRate)-max 0 c)*min (narrowMax:ℤ) seedMax

/-- The integer upper bound used by each terminal decision. The same
statement handles the two-axis case, including a negative net grade coefficient. -/
theorem bound {b:Book} {G off:ℕ} (t:Inputs b G off) (lo hi seedMax axisMax:ℕ)
    (constant ordinate seed axisRate:ℤ)
    (onFee:(t.onMarks:ℤ)≤constant+ordinate*t.onDegree+seed*t.onSeed+axisRate*t.axis)
    (lower:lo≤t.onDegree) (upper:t.onDegree≤hi) (seedLimit:t.onSeed≤seedMax) (axisLimit:t.axis≤axisMax)
    (nonneg:0≤axisRate) :
    (t.onMarks:ℤ)+t.offMarks-b.ordinateCredit*((t.onDegree:ℤ)+t.offDegree)-b.seedCredit*((t.onSeed:ℤ)+t.offSeed) ≤
      excess b G off lo hi seedMax axisMax constant ordinate seed axisRate := by
  let raw:ℕ:=if off=0 then 0 else coefficient off
  have oc:(t.offMarks:ℤ)≤(raw:ℤ)*t.offSeed+(G:ℤ)^2:=by exact_mod_cast t.offCost
  have value:=Checkpoint.MidJoinStockLedger.TerminalLedger.split_cost ((t.onMarks:ℤ)+t.offMarks) t.onMarks t.offMarks t.onDegree t.offDegree
    t.onSeed t.offSeed t.axis lo hi seedMax axisMax b.seedMass b.ordinateCredit b.seedCredit raw ((G:ℤ)^2)
    constant ordinate seed axisRate rfl onFee oc
    ⟨by exact_mod_cast lower,by exact_mod_cast upper,by exact_mod_cast seedLimit,by exact_mod_cast axisLimit,by exact_mod_cast t.axisCap⟩
    (by exact_mod_cast t.seedCap) (by positivity) (by positivity) (by positivity) (by positivity) nonneg
  simpa [excess,raw] using value

end
end Research6969.EarlyJoinGraphLedger
end Z6969Source0834

section Z6969Source0858
set_option autoImplicit true
namespace Research6969.EarlyJoinUnionLedger

/-- Pay the off-graph words from one prefix, using the unused coefficient
on its on-graph source mass as credit toward the shared curve. -/
theorem one_seed (raw credit total onMass offSeed cap:ℤ)
    (rawNonneg:0≤raw) (creditNonneg:0≤credit) (offNonneg:0≤offSeed)
    (room:onMass+offSeed≤total) (maximal:total≤cap) :
    raw*offSeed-credit*total≤max 0 (raw-credit)*cap-(credit+max 0 (raw-credit))*onMass := by
  let k:=max 0 (raw-credit)
  have upper:raw≤credit+k:=by dsimp [k];omega
  have paid:=mul_le_mul_of_nonneg_right upper offNonneg
  have left:=mul_le_mul_of_nonneg_left room (show 0≤credit+k from add_nonneg creditNonneg (le_max_left ..))
  have right:=mul_le_mul_of_nonneg_left maximal (show 0≤k from le_max_left ..)
  change _≤k*cap-(credit+k)*onMass
  linarith only [paid,left,right]

private theorem shared (a b x y z:ℤ) (an:0≤a) (bn:0≤b) (xn:0≤x) (yn:0≤y) (fits:z≤x+y) :
    min a b*z≤a*x+b*y := by
  have a1:=mul_le_mul_of_nonneg_right (min_le_left a b) xn
  have b1:=mul_le_mul_of_nonneg_right (min_le_right a b) yn
  have sum:=mul_le_mul_of_nonneg_left fits (le_min an bn)
  linarith only [a1,b1,sum]

/-- One on-graph invoice, using the actual union projection and the two
disjoint off-graph source budgets, applies to either graph comparison. -/
theorem count (total paid inside offM offR:ℤ)
    (mFee rFee mu ru m0 r0 m1 r1:ℤ)
    (md rd mainMass rescueMass onM onR seedM seedR:ℤ)
    (g v low high maxV:ℤ) (rawOff tail constant ordinate seedRate:ℤ)
    (covered:total≤paid+inside+offM+offR)
    (prefixBill:paid+m0*md+m1*mainMass+r0*rd+r1*rescueMass≤mFee+rFee)
    (insideFee:inside≤constant+ordinate*g+seedRate*v)
    (leftFee:offM≤tail+rawOff*seedM) (rightFee:offR≤tail+rawOff*seedR)
    (mainRoom:onM+seedM≤mainMass) (rescueRoom:onR+seedR≤rescueMass)
    (mainCap:mainMass≤mu) (rescueCap:rescueMass≤ru)
    (gradeSum:g≤md+rd) (seedSum:v≤onM+onR) (gradeLow:low≤g) (gradeHigh:g≤high) (seedCap:v≤maxV)
    (nonneg:0≤rawOff ∧ 0≤m0 ∧ 0≤r0 ∧ 0≤m1 ∧ 0≤r1 ∧ 0≤md ∧ 0≤rd ∧
      0≤onM ∧ 0≤onR ∧ 0≤seedM ∧ 0≤seedR ∧ 0≤v) :
    let om:=max 0 (rawOff-m1)
    let orc:=max 0 (rawOff-r1)
    let cm:=min m0 r0
    let cv:=min (m1+om) (r1+orc)
    total≤mFee+rFee+om*mu+orc*ru+2*tail+constant+
      (ordinate-cm)*(if 0≤ordinate-cm then high else low)+max 0 (seedRate-cv)*maxV := by
  intro om orc cm cv
  obtain ⟨rn,m0n,r0n,m1n,r1n,mdn,rdn,onMn,onRn,smn,srn,vn⟩:=nonneg
  have l:=one_seed rawOff m1 mainMass onM seedM mu rn m1n smn mainRoom mainCap
  have r:=one_seed rawOff r1 rescueMass onR seedR ru rn r1n srn rescueRoom rescueCap
  have grade:=shared m0 r0 md rd g m0n r0n mdn rdn gradeSum
  have sd:=shared (m1+om) (r1+orc) onM onR v (add_nonneg m1n (le_max_left ..)) (add_nonneg r1n (le_max_left ..)) onMn onRn seedSum
  have degree:=Checkpoint.MidJoinStockLedger.TerminalLedger.choose_degree (ordinate-cm) g low high gradeLow gradeHigh
  have qv:=mul_le_mul_of_nonneg_right (le_max_right 0 (seedRate-cv)) vn
  have ub:=mul_le_mul_of_nonneg_left seedCap (le_max_left 0 (seedRate-cv))
  change rawOff*seedM-m1*mainMass≤om*mu-(m1+om)*onM at l
  change rawOff*seedR-r1*rescueMass≤orc*ru-(r1+orc)*onR at r
  change cm*g≤m0*md+r0*rd at grade
  change cv*v≤(m1+om)*onM+(r1+orc)*onR at sd
  linarith only [covered,prefixBill,insideFee,leftFee,rightFee,l,r,grade,sd,degree,qv,ub]

end Research6969.EarlyJoinUnionLedger
end Z6969Source0858

section Z6969Source0859
set_option autoImplicit true
namespace Research6969.EarlyJoinUnionPartition
noncomputable section
open Finset Polynomial
open K1 (K p)
open K1_14 (Jet Equation atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active mass)
open K1_14_3 (Surface Parent SeedField ProjectedProduct)
open Lower6960.Mid6971RescueGeometry (Model Family OnSurface)
open Research6966
open NearBook (owning outside ownerSources otherSources)
open PadeNativeQuotient (Native)
open EarlyJoinNormalPacket (Pair)
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

theorem credit (S:Finset (Ideal Ambient)) (active:∀J∈S,Active J) (w:Fin 4→ℕ):
    w 0*mass S 0+(w 1+w 2)*mass S 1≤∑k,w k*mass S k:=by
  have h:=Nat.mul_le_mul_left (w 2) (MixedSectionCredit.mass_le S active)
  rw [Nat.add_mul]
  simp only [Fin.sum_univ_succ]
  change _ ≤ w 0*mass S 0+(w 1*mass S 1+(w 2*mass S 2+(w 3*mass S 3+0)))
  omega

private theorem outside_measures {parents:Finset Surface} {f:Equation} (G:Jet)
    (pr:JointProjection.Product (outside G parents) f) (sources:Finset (Ideal Ambient))
    (active:∀J∈sources,Active J) (origin:∀q∈parents,∃J∈sources,q.asIdeal=J.comap toJet):
    mass (ownerSources G sources) 1+K1_14_4.seedDegree f≤mass sources 1:=by
  have m:=JointProjection.measures pr (otherSources G sources) (fun j hj=>active j (mem_filter.mp hj).1) (by
    intro q h
    obtain ⟨J,hJ,eq⟩:=origin q (mem_filter.mp h).1
    exact ⟨J,mem_filter.mpr ⟨hJ,by have no:G∉q.asIdeal:=(mem_filter.mp h).2;rwa [eq] at no⟩,eq⟩)
  exact (Nat.add_le_add_left m.2 _).trans_eq (NearBook.split_mass ..)

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D}
variable {H:Jet} {mb rb:JointLedger.Book} (P:Pair F Crt H mb rb)
variable {G:Pade.Row SeedField} (N:Native G)

def labels (q:Finset Surface):Finset K:=Γ.filter fun z=>∃j∈q,OnSurface F j z

structure Data (content:ℕ) (onEq:Equation) where
  left:Equation
  right:Equation
  leftProjection:JointProjection.Product (outside N.poly P.main) left
  rightProjection:JointProjection.Product (outside N.poly P.rescue) right
  leftDegree:left.natDegree≤content-G.graphDegree
  rightDegree:right.natDegree≤content-G.graphDegree
  onGrade:onEq.natDegree≤mass P.aSrc 0+mass P.bSrc 0
  onSeed:K1_14_4.seedDegree onEq≤mass (ownerSources N.poly P.aSrc) 1+mass (ownerSources N.poly P.bSrc) 1
  leftRoom:mass (ownerSources N.poly P.aSrc) 1+K1_14_4.seedDegree left≤mass P.aSrc 1
  rightRoom:mass (ownerSources N.poly P.bSrc) 1+K1_14_4.seedDegree right≤mass P.bSrc 1
  cover:Γ.card≤P.paid.card+(labels (F:=F) (owning N.poly (P.main∪P.rescue))).card+
      (labels (F:=F) (outside N.poly P.main)).card+(labels (F:=F) (outside N.poly P.rescue)).card

theorem data {content:ℕ} {onEq offEq:Equation} (on:ProjectedProduct (owning N.poly (P.main∪P.rescue)) onEq)
    (off:JointProjection.Product (outside N.poly (P.main∪P.rescue)) offEq) (offCap:offEq.natDegree≤content-G.graphDegree):
    Nonempty (Data P N content onEq):=by
  classical
  let A:=P.main;let B:=P.rescue
  obtain ⟨l,lp⟩:=JointProjection.exists_product (outside N.poly A) (fun q h=>(P.mainGeo q (mem_filter.mp h).1).1)
  obtain ⟨r,rp⟩:=JointProjection.exists_product (outside N.poly B) (fun q h=>(P.rescueGeo q (mem_filter.mp h).1).1)
  have ld:l∣offEq:=lp.divides (fun q h=>off.vanishes (mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩))
  have rd:r∣offEq:=rp.divides (fun q h=>off.vanishes (mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩))
  let LA:=ownerSources N.poly P.aSrc
  let LB:=ownerSources N.poly P.bSrc
  have measured:=JointProjection.measures (Or.inl on) (LA∪LB) (by
    intro J h
    exact (mem_union.mp h).elim (fun z=>P.mainActive _ (mem_filter.mp z).1) (fun z=>P.rescueActive _ (mem_filter.mp z).1)) (by
    intro q h
    obtain ⟨onU,owns⟩:=mem_filter.mp h
    rcases mem_union.mp onU with left|right
    · obtain ⟨J,mem,eq⟩:=P.mainOrigin q left
      exact ⟨J,mem_union_left _ (mem_filter.mpr ⟨mem,by rwa [eq] at owns⟩),eq⟩
    · obtain ⟨J,mem,eq⟩:=P.rescueOrigin q right
      exact ⟨J,mem_union_right _ (mem_filter.mpr ⟨mem,by rwa [eq] at owns⟩),eq⟩)
  have add (k:Fin 4):mass (LA∪LB) k≤mass LA k+mass LB k:=K1_14_2_2.sum_union_le _ _ _
  have subL:LA⊆P.aSrc:=filter_subset _ _
  have subR:LB⊆P.bSrc:=filter_subset _ _
  have degree:=measured.1.trans ((add 0).trans (Nat.add_le_add (K1_14_2_2.mass_mono subL 0) (K1_14_2_2.mass_mono subR 0)))
  refine ⟨⟨l,r,lp,rp,(natDegree_le_of_dvd ld off.primitive.ne_zero).trans offCap,
    (natDegree_le_of_dvd rd off.primitive.ne_zero).trans offCap,degree,measured.2.trans (add 1),
    outside_measures N.poly lp _ P.mainActive P.mainOrigin,outside_measures N.poly rp _ P.rescueActive P.rescueOrigin,?_⟩⟩
  let s:=labels (F:=F) (owning N.poly (A∪B))
  let a:=labels (F:=F) (outside N.poly A)
  let b:=labels (F:=F) (outside N.poly B)
  have inc:Γ⊆P.paid∪(s∪(a∪b)):=by
    intro z hz
    rcases P.cover z hz with paid|⟨_,q,hq,mark⟩|⟨_,_,q,hq,mark⟩
    · exact mem_union_left _ paid
    · by_cases ok:N.poly∈q.asIdeal
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,q,mem_filter.mpr ⟨mem_union_left _ hq,ok⟩,mark⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,q,mem_filter.mpr ⟨hq,ok⟩,mark⟩)))
    · by_cases ok:N.poly∈q.asIdeal
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,q,mem_filter.mpr ⟨mem_union_right _ hq,ok⟩,mark⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,q,mem_filter.mpr ⟨hq,ok⟩,mark⟩)))
  have size:= (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left ((card_union_le ..).trans
      (Nat.add_le_add_left (card_union_le ..) _)) _))
  change Γ.card≤P.paid.card+s.card+a.card+b.card
  simpa only [Nat.add_assoc] using size

end
end Research6969.EarlyJoinUnionPartition
end Z6969Source0859

section Z6969Source0860
set_option autoImplicit true
namespace Research6969.EarlyJoinWholeGraph
noncomputable section
open K1 (K p)
open K1_14 (Equation Jet FX atX jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2 (mass)
open K1_14_3 (Surface SeedField ProjectedProduct)
open Lower6960.Mid6971RescueGeometry (Model Family OnSurface)
open Research6966
open PadeNativeQuotient (Native)
open NearBook (owning outside ownerSources)
open EarlyJoinNormalPacket (Pair)
open EarlyJoinGraphLedger (coefficient_mono)
open EarlyJoinUnionPartition (labels)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def degreeCost (off:ℕ):ℕ:=if off=0 then 0 else JointLedger.coefficient off
def bill (m r:JointLedger.Book) (off md gd cap:ℕ) (constant ordinate seed:ℤ):ℤ:=
  let raw:ℤ:=degreeCost off
  let mo:=max 0 (raw-m.seedCredit)
  let ro:=max 0 (raw-r.seedCredit)
  let deg:=min (m.ordinateCredit:ℤ) r.ordinateCredit
  let sd:=min ((m.seedCredit:ℤ)+mo) ((r.seedCredit:ℤ)+ro)
  (m.fee:ℤ)+r.fee+mo*m.seedMass+ro*r.seedMass+2*((off*(max 3 off-1):ℕ):ℤ)+constant+
    (ordinate-deg)*(if 0≤ordinate-deg then (gd:ℤ) else md)+max 0 (seed-sd)*cap

private theorem off_price {u del} {M:Model u del} {Γ} {F:Family M Γ} (hi:M.overhead.toNat≤2432)
    {Q:Finset Surface} {f:Equation} (pr:JointProjection.Product Q f) (off:ℕ) (le:f.natDegree≤off) (low:off<64)
    (char:(2*f.natDegree-1)*K1_14_4.seedDegree f<p) :
    (labels (F:=F) Q).card≤degreeCost off*K1_14_4.seedDegree f+off*(max 3 off-1):=by
  have pay:=Checkpoint.EarlyJoinMarked.owned_count_eval F (filter_subset _ _) hi f pr.primitive pr.separable (le.trans_lt low) le_rfl char
    (by intro z hz;obtain ⟨q,hq,mark⟩:=(mem_filter.mp (show z∈labels (F:=F) Q from hz)).2
        simpa [jetAt,Polynomial.eval_map] using mark (C f) (pr.vanishes hq))
  refine pay.trans ?_
  by_cases zero:f.natDegree=0
  · simp [JointMarked.price,zero]
  · have nz:off≠0:=by omega
    unfold JointMarked.price degreeCost
    rw [ite_eq_right zero,ite_eq_right nz,←Nat.mul_assoc]
    change JointLedger.coefficient f.natDegree*K1_14_4.seedDegree f+_≤_
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (coefficient_mono le))
      ((Nat.mul_le_mul (Nat.sub_le_sub_right (max_le_max_left 3 le) _) le).trans_eq (Nat.mul_comm ..))

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D}
variable {H:Jet} {m r:JointLedger.Book} (P:Pair F Crt H m r)
variable {G:Pade.Row SeedField} (N:Native G)

theorem count {content:ℕ} {onEq:Equation} (s:EarlyJoinUnionPartition.Data P N content onEq)
    (hhi:M.overhead.toNat≤2432) (small:content-G.graphDegree<64)
    (charM:(2*(content-G.graphDegree)-1)*m.seedMass<p) (charR:(2*(content-G.graphDegree)-1)*r.seedMass<p)
    {lo hi v:ℕ} (low:lo≤onEq.natDegree) (high:onEq.natDegree≤hi) (seedMax:K1_14_4.seedDegree onEq≤v)
    (constant ordinate seed:ℤ)
    (onPrice:((labels (F:=F) (owning N.poly (P.main∪P.rescue))).card:ℤ)≤
      constant+ordinate*onEq.natDegree+seed*K1_14_4.seedDegree onEq) :
    (Γ.card:ℤ)≤bill m r (content-G.graphDegree) lo hi v constant ordinate seed := by
  let off:=content-G.graphDegree
  let sd:=K1_14_4.seedDegree
  let onM:=mass (ownerSources N.poly P.aSrc) 1
  let onR:=mass (ownerSources N.poly P.bSrc) 1
  have mc:=s.leftRoom
  have rc:=s.rightRoom
  have ls:sd s.left≤m.seedMass:=(Nat.le_add_left ..).trans (mc.trans P.boundsM)
  have rs:sd s.right≤r.seedMass:=(Nat.le_add_left ..).trans (rc.trans P.boundsR)
  have pl:=off_price (F:=F) hhi s.leftProjection off s.leftDegree small
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 s.leftDegree) _) ls).trans_lt charM)
  have pr:=off_price (F:=F) hhi s.rightProjection off s.rightDegree small
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 s.rightDegree) _) rs).trans_lt charR)
  have wa:=EarlyJoinUnionPartition.credit P.aSrc P.mainActive P.wm
  have wb:=EarlyJoinUnionPartition.credit P.bSrc P.rescueActive P.wr
  rw [←P.mainOrd,←P.mainSeed] at wa
  rw [←P.rescueOrd,←P.rescueSeed] at wb
  have joint:P.paid.card+m.ordinateCredit*mass P.aSrc 0+m.seedCredit*mass P.aSrc 1+
      r.ordinateCredit*mass P.bSrc 0+r.seedCredit*mass P.bSrc 1≤m.fee+r.fee:=by have:=P.bill;omega
  apply EarlyJoinUnionLedger.count (Γ.card:ℤ) P.paid.card (labels (F:=F) (owning N.poly (P.main∪P.rescue))).card
    (labels (F:=F) (outside N.poly P.main)).card (labels (F:=F) (outside N.poly P.rescue)).card
    m.fee r.fee m.seedMass r.seedMass m.ordinateCredit r.ordinateCredit m.seedCredit r.seedCredit
    (mass P.aSrc 0) (mass P.bSrc 0) (mass P.aSrc 1) (mass P.bSrc 1) onM onR (sd s.left) (sd s.right)
    onEq.natDegree (sd onEq) lo hi v (degreeCost off) (off*(max 3 off-1):ℕ) constant ordinate seed
  · exact_mod_cast s.cover
  · exact_mod_cast joint
  · exact onPrice
  · exact_mod_cast (pl.trans_eq (Nat.add_comm ..))
  · exact_mod_cast (pr.trans_eq (Nat.add_comm ..))
  · exact_mod_cast mc
  · exact_mod_cast rc
  · exact_mod_cast P.boundsM
  · exact_mod_cast P.boundsR
  · exact_mod_cast s.onGrade
  · exact_mod_cast s.onSeed
  · exact_mod_cast low
  · exact_mod_cast high
  · exact_mod_cast seedMax
  · exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,
      Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩

end
end Research6969.EarlyJoinWholeGraph
end Z6969Source0860

section Z6969Source0861
set_option autoImplicit true
namespace Research6969.EarlyJoinWholeAffine
noncomputable section
open Finset Polynomial
open K1 (K p)
open K1_14 (Equation Jet)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient)
open K1_14_2_2 (Active mass)
open K1_14_3 (Surface Parent SeedField ProjectedProduct)
open Lower6960.Mid6971RescueGeometry (Model Family OnSurface)
open Research6966
open PadeNativeQuotient (Native)
open NearBook (owning outside)
open JointLedger (Book markedDebit)
open EarlyJoinNormalPacket (Pair)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def fee (d w:ℕ):ℕ:=p*w+(3*(d*w)^2*(262144-d)^3)/(179720-d)^3

private theorem debit_mono (b:Book):Monotone (markedDebit b):=by
  intro i j le
  by_cases zero:i=0
  · simp [zero,markedDebit]
  · have jn:j≠0:=by omega
    simp only [markedDebit,ite_eq_right zero,ite_eq_right jn]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (EarlyJoinGraphLedger.coefficient_mono le) _))
      (Nat.mul_le_mul (Nat.sub_le_sub_right (max_le_max_left 3 le) _) le)

private theorem off_bound {u del} {M:Model u del} {Γ S:Finset K} (F:Family M Γ) (sub:S⊆Γ)
    (hi:M.overhead.toNat≤2432) (b:Book) (weights:Fin 4→ℕ) (wc:b.seedCredit=weights 1+weights 2)
    (parents:Finset Surface) {f:Equation} (project:JointProjection.Product parents f) {off:ℕ}
    (degree:f.natDegree≤off) (small:off<64) (safe:(2*off-1)*b.seedMass<p)
    (sources:Finset (Ideal Ambient)) (active:∀J∈sources,Active J)
    (origins:∀q∈parents,∃J∈sources,q.asIdeal=J.comap K1_14_2.toJet) (cap:mass sources 1≤b.seedMass)
    (marks:∀z∈S,∃q∈parents,OnSurface F q z) :
    S.card≤(∑k,weights k*mass sources k)+markedDebit b off := by
  let v:=K1_14_4.seedDegree f
  have fit:=((JointProjection.measures project sources active origins).2).trans cap
  have price:=Checkpoint.EarlyJoinMarked.owned_count_eval F sub hi f project.primitive project.separable (degree.trans_lt small)
    (le_rfl:K1_14_4.seedDegree f≤v) ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 degree) _) fit).trans_lt safe)
    (by intro z hz;obtain ⟨q,hq,on⟩:=marks z hz
        have h:=on (C f) (project.vanishes hq)
        simpa [K1_14.jetAt,Polynomial.eval_map] using h)
  have credit:=JointProjection.credit project sources active origins weights (Nat.zero_le _) (le_rfl : v≤_)
  simp only [Nat.mul_zero,Nat.zero_add,←wc] at credit
  exact price.trans ((JointLedger.marked_le b f.natDegree v fit).trans (Nat.add_le_add credit (debit_mono b degree)))

/-- Count every on-graph mark once across the two actual packets. Each
off-graph projection then consumes only its own native seed credit. -/
theorem price {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat}
    {Crt:CRTLift D} {H:Jet} {m r} (P:Pair F Crt H m r) (hi:M.overhead.toNat≤2432)
    {d w c:ℕ} (wp:0<w) (char:w<p) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (linear:G.graphDegree=1)
    (width:K1_14_2_2_2_1.seedDegree N.poly≤w)
    {f:Equation} (pr:ProjectedProduct (P.main∪P.rescue) f) (large:c<f.natDegree)
    (control:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets (P.main∪P.rescue)) c)
    (small:c-1<64) (safeM:(2*(c-1)-1)*m.seedMass<p) (safeR:(2*(c-1)-1)*r.seedMass<p) :
    Γ.card≤m.fee+r.fee+markedDebit m (c-1)+markedDebit r (c-1)+fee d w := by
  classical
  let A:=P.main;let B:=P.rescue
  let X₀:=owning N.poly (A∪B)
  let L₀:=outside N.poly A
  let R₀:=outside N.poly B
  have geo q (hq:q∈A∪B):Parent q:=(mem_union.mp hq).elim (fun h=>(P.mainGeo q h).1) (fun h=>(P.rescueGeo q h).1)
  obtain ⟨_,J,_,off,deg,_⟩:=NearTerminal.partition geo pr c large N gp control
  have fullOff:JointProjection.Product (outside N.poly (A∪B)) J:=off
  rw [linear] at deg
  obtain ⟨l,lp⟩:=JointProjection.exists_product L₀ (fun q h=>(P.mainGeo q (mem_filter.mp h).1).1)
  obtain ⟨r',rp⟩:=JointProjection.exists_product R₀ (fun q h=>(P.rescueGeo q (mem_filter.mp h).1).1)
  have left:l∣J:=lp.divides (fun q h=>fullOff.vanishes (mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩))
  have right:r'∣J:=rp.divides (fun q h=>fullOff.vanishes (mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩))
  let marks (s:Finset Surface):=Γ.filter fun z=>∃q∈s,OnSurface F q z
  have coverage:Γ⊆P.paid∪(marks X₀∪(marks L₀∪marks R₀)):=by
    intro z hz
    rcases P.cover z hz with paid|⟨_,q,hq,on⟩|⟨_,_,q,hq,on⟩
    · exact mem_union_left _ paid
    · by_cases owner:N.poly∈q.asIdeal
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,q,mem_filter.mpr ⟨mem_union_left _ hq,owner⟩,on⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,q,mem_filter.mpr ⟨hq,owner⟩,on⟩)))
    · by_cases owner:N.poly∈q.asIdeal
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,q,mem_filter.mpr ⟨mem_union_right _ hq,owner⟩,on⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,q,mem_filter.mpr ⟨hq,owner⟩,on⟩)))
  have leftCost:=off_bound F (filter_subset _ _) hi m P.wm P.mainSeed L₀ lp ((natDegree_le_of_dvd left fullOff.primitive.ne_zero).trans deg)
    small safeM P.aSrc P.mainActive (fun q h=>P.mainOrigin q (mem_filter.mp h).1) P.boundsM
    (fun _ h=>(mem_filter.mp (show _∈marks L₀ from h)).2)
  have rightCost:=off_bound F (filter_subset _ _) hi r P.wr P.rescueSeed R₀ rp ((natDegree_le_of_dvd right fullOff.primitive.ne_zero).trans deg)
    small safeR P.bSrc P.rescueActive (fun q h=>P.rescueOrigin q (mem_filter.mp h).1) P.boundsR
    (fun _ h=>(mem_filter.mp (show _∈marks R₀ from h)).2)
  have weightBound:∀ j i,(N.poly.coeff j).coeff i∈MvPolynomial.restrictWeightAtMost (fun _=>1) w:=by
      intro j i
      apply MvPolynomial.mem_restrictWeightAtMost.mpr
      intro a ha
      rw [←Finsupp.degree_eq_weight_one]
      exact (MvPolynomial.le_totalDegree ha).trans ((K1_14_2_2_2_1.seedDegree_le N.poly w).mp width j i)
  have owned:NativeAffineRows.Owned F (marks X₀) X₀ N:=by
    intro z hz
    obtain ⟨q,hq,on⟩:=(mem_filter.mp hz).2
    exact ⟨q,hq,(mem_filter.mp hq).2,on⟩
  have aff:(marks X₀).card≤fee d w:=NativeAffineTariff.price_floor F (filter_subset _ _) N gp linear w wp weightBound
    char d phys tame dp gap (by decide) owned
  change (marks L₀).card≤_ at leftCost
  change (marks R₀).card≤_ at rightCost
  have all:Γ.card≤P.paid.card+((marks X₀).card+((marks L₀).card+(marks R₀).card)):=
    (card_le_card coverage).trans ((card_union_le ..).trans (Nat.add_le_add_left ((card_union_le ..).trans
      (Nat.add_le_add_left (card_union_le ..) _)) _))
  have bill:=P.bill
  omega

end
end Research6969.EarlyJoinWholeAffine
end Z6969Source0861

section Z6969Source0862
set_option autoImplicit true
namespace Research6969.EarlyJoinUnionTariffs
noncomputable section
open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet Equation FX atX graphEval jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface SeedField ProjectedProduct)
open Lower6960.Mid6971RescueGeometry (Model Family OnSurface)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open NativeSurfaceCount (label)
open NearBook (owning)
open EarlyJoinUnionPartition (labels)
open scoped Classical Differential
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

variable {u del} {M:Model u del} {Γ} (F:Family M Γ) {G:Pade.Row SeedField} (N:Native G) (parents:Finset Surface)

abbrev group:=labels (F:=F) (owning N.poly parents)

theorem owners:NativeAffineRows.Owned F (group F N parents) (owning N.poly parents) N:=by
  intro z h
  obtain ⟨q,hq,on⟩:=(mem_filter.mp h).2
  exact ⟨q,hq,(mem_filter.mp hq).2,on⟩

theorem marked {f:Equation} (pr:ProjectedProduct (owning N.poly parents) f) (hi:M.overhead.toNat≤2432)
    {g:ℕ} (cap:f.natDegree≤g) (small:g<64) (char:(2*f.natDegree-1)*K1_14_4.seedDegree f<p):
    (group F N parents).card≤JointLedger.coefficient g*K1_14_4.seedDegree f+g*(max 3 g-1):=by
  let v:=K1_14_4.seedDegree f
  have cost:=Checkpoint.EarlyJoinMarked.owned_count_eval F (filter_subset _ _) hi f pr.primitive pr.separable (cap.trans_lt small)
    le_rfl char (by intro z hz;obtain ⟨q,hq,on⟩:=(mem_filter.mp (show z∈group F N parents from hz)).2
                    simpa [jetAt,Polynomial.eval_map] using on (C f) (pr.vanishes q hq))
  have nz:f.natDegree≠0:=pr.positive.ne'
  refine cost.trans ?_
  rw [JointMarked.price,ite_eq_right nz,←Nat.mul_assoc]
  change JointLedger.coefficient f.natDegree*v+_≤_
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (EarlyJoinGraphLedger.coefficient_mono cap))
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (max_le_max_left 3 cap) _) cap).trans_eq (Nat.mul_comm ..))

theorem affine {d w:ℕ} (gp:G.primitive) (linear:G.graphDegree=1) (wp:0<w)
    (char:w<p) (width:K1_14_2_2_2_1.seedDegree N.poly≤w)
    (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p) :
    (group F N parents).card≤EarlyJoinWholeAffine.fee d w:=by
  have bounds:∀j i,(N.poly.coeff j).coeff i∈MvPolynomial.restrictWeightAtMost (fun _=>1) w:=by
    intro j i
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    rw [←Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hm).trans ((K1_14_2_2_2_1.seedDegree_le ..).mp width j i)
  exact NativeAffineTariff.price_floor F (filter_subset _ _) N gp linear w wp bounds char d phys tame dp gap
    (by decide) (owners F N parents)

theorem surface {d w:ℕ} (gp:G.primitive) (large:2≤G.graphDegree) (wp:0<w)
    (char:(2*G.graphDegree-1)*w<p) (width:K1_14_2_2_2_1.seedDegree N.poly≤w)
    (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p)
    {f:Equation} (pr:ProjectedProduct (owning N.poly parents) f):
    (group F N parents).card≤(2*G.graphDegree-1)*((p+1)*w)+f.natDegree*Checkpoint.MidJoinStockWords.Rates.seedWeight d w^2+
      2*K1_14_4.seedDegree f*Checkpoint.MidJoinStockWords.Rates.seedWeight d w*Checkpoint.MidJoinStockWords.Rates.ordWeight d (G.graphDegree-1):=by
  have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
  have c:=NativeSurfaceCount.price_owned F (filter_subset _ _) pr N gp large wp
    ((K1_14_2_2_2_1.seedDegree_le ..).mp width) ((K1_14_4.seedDegree_le_iff ..).mp le_rfl)
    char phys dp gap fit tame (owners F N parents)
  exact NativeSurfaceCount.round_price c

theorem seedless {d:ℕ} (gp:G.primitive) (large:2≤G.graphDegree)
    (width:K1_14_2_2_2_1.seedDegree N.poly=0)
    (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p) {f:Equation}
    (pr:ProjectedProduct (owning N.poly parents) f) :
    (group F N parents).card≤f.natDegree*Checkpoint.MidJoinStockWords.Rates.seedWeight d 0^2+
      2*K1_14_4.seedDegree f*Checkpoint.MidJoinStockWords.Rates.seedWeight d 0*Checkpoint.MidJoinStockWords.Rates.ordWeight d (G.graphDegree-1) := by
  classical
  let T:=group F N parents
  let ev (z:K):=evaluate (label (M.label z)) (atX (F.scalar z))
  have seed:=((K1_14_2_2_2_1.seedDegree_le N.poly 0).mp width.le)
  have law z (hz:z∈T):ev z (den N)*atX (F.scalar z).derivative=ev z (rhs N):=by
    obtain ⟨q,_,hit,atQ⟩:=owners F N parents z hz
    exact NativeGraphMarks.mark_law N gp hit atQ
  have on z (hz:z∈T):ev z f=0:=by
    obtain ⟨q,hq,_,atQ⟩:=owners F N parents z hz
    simpa [jetAt,ev,label,evaluate,graphEval] using atQ (C f) (pr.vanishes q hq)
  have degree z (hz:z∈T):(F.scalar z).natDegree≤d:=by
    rcases (F.mark z (mem_filter.mp hz).1).scalar_degree with zero|bd
    · simp [zero]
    · change ((F.scalar z).natDegree:ℤ)≤131071+M.overhead at bd;omega
  have bval:Checkpoint.MidJoinStockWords.Rates.seedWeight d 0=4:=by simp [Checkpoint.MidJoinStockWords.Rates.seedWeight]
  rw [bval]
  by_cases zero:K1_14_4.seedDegree f=0
  · have card:=Checkpoint.MidJoinStockWords.ZeroSeeds.roots F (filter_subset _ _) f pr.primitive.ne_zero
      (fun i=>Nat.eq_zero_of_le_zero ((K1_14_4.seedDegree_le_iff ..).mp zero.le i)) on
    simp only [zero,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    exact card.trans (Nat.le_mul_of_pos_right _ (by decide))
  let bad:=T.filter fun z=>ev z (den N)=0
  have inject:Function.Injective M.label:=fun _ _ eq=>sub_left_inj.mp eq
  have outside:=NativeGraphExceptional.singular_count N gp (fun _=>0)
    (fun j i z=>(MvPolynomial.degreeOf_le_totalDegree ..).trans (seed j i))
    (by simp only [Nat.mul_zero];decide) bad _ inject.injOn (fun z=>atX (F.scalar z))
    (fun z h=>(mem_filter.mp h).2) (by
      intro z hz;have e:=law z (mem_filter.mp hz).1;rw [(mem_filter.mp hz).2,zero_mul] at e;exact e.symm)
  have empty:bad=∅:=by apply card_eq_zero.mp;simpa using outside
  have regular z (hz:z∈T):ev z (den N)≠0:=by intro no;have a:z∈bad:=mem_filter.mpr ⟨hz,no⟩;simp [empty] at a
  obtain ⟨dy,ny⟩:=NativeGraphMarks.equation_degrees N gp
  have wordCount:=Checkpoint.MidJoinStockWords.ZeroSeeds.line F (filter_subset _ _) (by omega:0<G.graphDegree-1) dp gap tame (den N) (rhs N) dy
    (ny.trans (by omega)) (fun i=>Nat.eq_zero_of_le_zero (seed 1 i)) (fun i=>by simpa [rhs] using Nat.eq_zero_of_le_zero (seed 0 i))
    degree (fun z hz=>⟨law z hz,regular z hz⟩)
  let R:=MarkedAdaptive.price (Fintype.card I) d 179720
  have bound:R*(G.graphDegree-1:ℕ)≤(Checkpoint.MidJoinStockWords.Rates.ordWeight d (G.graphDegree-1):ℚ):=by
    unfold Checkpoint.MidJoinStockWords.Rates.ordWeight
    have extra:(0:ℚ)≤((Fintype.card I-d:ℕ):ℚ)/(179720-d:ℕ):=by positivity
    have ceil:=Nat.le_ceil (R*(G.graphDegree-1:ℕ)+((Fintype.card I-d:ℕ):ℚ)/(179720-d:ℕ))
    push_cast
    linarith
  have wg:(T.card:ℚ)≤(Checkpoint.MidJoinStockWords.Rates.ordWeight d (G.graphDegree-1):ℚ):=wordCount.trans
    (by simpa only [R,mul_comm (MarkedAdaptive.price (Fintype.card I) d 179720)] using bound)
  have n:T.card≤Checkpoint.MidJoinStockWords.Rates.ordWeight d (G.graphDegree-1):=by exact_mod_cast wg
  exact n.trans ((Nat.le_mul_of_pos_left _ (show 0<2*K1_14_4.seedDegree f*4 by positivity)).trans (Nat.le_add_left ..))

end
end Research6969.EarlyJoinUnionTariffs
end Z6969Source0862

section Z6969Source0864
set_option autoImplicit true
namespace Research6969.EarlyJoinCertifiedCell
noncomputable section
open K1 (K I p)
open K1_14 (Equation Jet)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2 (mass)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface SeedField ProjectedProduct Parent)
open Lower6960.Mid6971RescueGeometry (Model Family word)
open Research6966
open Finset Polynomial
open PadeNativeQuotient (Native)
open EarlyJoinNormalPacket (Pair)
open JointLedger (Book)
open Checkpoint.MidJoinStockWords.Rates (seedWeight ordWeight)
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

inductive Method where | excluded | marked | affine | surface
deriving DecidableEq
structure Row where
  minGrade:ℕ
  maxGrade:ℕ
  content:ℕ
  graph:ℕ
  lowSeed:ℕ
  highSeed:Option ℕ
  tests:List EarlyJoinMeasuredBound.Test
  method:Method

abbrev target:ℕ:=274779277239088019
abbrev d:ℕ:=133482
def Row.weight (b:Row):ℕ:=b.graph*(131071-2411)-1
def Row.off (b:Row):ℕ:=b.content-b.graph
def Row.lower (b:Row):ℕ:=b.minGrade-b.off
def Row.cap (b:Row) (m r:Book):EarlyJoinCaseBounds.Cap:=
  EarlyJoinCaseBounds.run b.graph b.lowSeed b.weight b.highSeed b.tests ⟨b.maxGrade,m.seedMass+r.seedMass⟩
def Row.affineFee (b:Row):ℕ:=EarlyJoinWholeAffine.fee d (max 1 (b.highSeed.getD 0))
def Row.side (b:Row):ℕ:=seedWeight d (b.highSeed.getD 0)
def Row.y (b:Row):ℕ:=ordWeight d (b.graph-1)

def Row.check (b:Row) (m r:Book):Prop:=
  let bound:=b.cap m r
  b.content<b.minGrade ∧ b.off<64 ∧ (2*b.off-1)*m.seedMass<p ∧ (2*b.off-1)*r.seedMass<p ∧
  match b.method with
  | .excluded=>bound.grade<b.lower
  | .marked=>bound.grade<64 ∧ (2*bound.grade-1)*bound.seed<p ∧
    EarlyJoinWholeGraph.bill m r b.off b.lower bound.grade bound.seed (bound.grade*(max 3 bound.grade-1):ℕ) 0 (JointLedger.coefficient bound.grade)≤target
  | .affine=>b.graph=1 ∧ b.highSeed.isSome=true ∧ max 1 (b.highSeed.getD 0)<p ∧
    EarlyJoinWholeGraph.bill m r b.off b.lower bound.grade bound.seed b.affineFee 0 0≤target
  | .surface=>2≤b.graph ∧ b.highSeed.isSome=true ∧ (2*b.graph-1)*(b.highSeed.getD 0)<p ∧
    EarlyJoinWholeGraph.bill m r b.off b.lower bound.grade bound.seed
      ((2*b.graph-1)*((p+1)*(b.highSeed.getD 0)):ℕ) (b.side^2:ℕ) (2*b.side*b.y:ℕ)≤target

instance (b:Row) (m r:Book):Decidable (b.check m r):=by
  unfold Row.check
  cases b.method <;> infer_instance

theorem Row.proves (b:Row) {m r:Book} (ok:b.check m r)
    {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat}
    {Crt:CRTLift D} {H:Jet} (P:Pair F Crt H m r) (lo:2334≤M.overhead.toNat) (hi:M.overhead.toNat≤2411)
    {f:Equation} (pr:ProjectedProduct (P.main∪P.rescue) f) (minGrade:b.minGrade≤f.natDegree) (maxGrade:f.natDegree≤b.maxGrade)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (degree:G.graphDegree=b.graph)
    (control:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets (P.main∪P.rescue)) b.content)
    (low:b.lowSeed≤seedDegree N.poly) (upper:∀v,b.highSeed=some v→seedDegree N.poly≤v):
    Γ.card≤target := by
  classical
  let S:=P.main∪P.rescue
  have geo q (hq:q∈S):Parent q:=(mem_union.mp hq).elim (fun h=>(P.mainGeo q h).1) (fun h=>(P.rescueGeo q h).1)
  have pass q (hq:q∈S):TerminalBanks.Pass Crt (word M) 179720 SpreadCatalogue.shape q:=
    (mem_union.mp hq).elim (fun h=>(P.mainGeo q h).2.1) (fun h=>(P.rescueGeo q h).2.1)
  obtain ⟨gc,offSmall,guardM,guardR,pay⟩:=ok
  obtain ⟨onEq,offEq,seen,off,offCap,total⟩:=NearTerminal.partition geo pr b.content (gc.trans_le minGrade) N gp control
  obtain ⟨data⟩:=EarlyJoinUnionPartition.data P N seen.1 off offCap
  have passOn q (hq:q∈NearBook.owning N.poly S):=pass q (mem_filter.mp hq).1
  have geoOn q (hq:q∈NearBook.owning N.poly S):=geo q (mem_filter.mp hq).1
  have slope:=NativeGraphMarks.slope_degree N gp
  obtain ⟨phys⟩:=HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp) (by omega)
  have wt:=HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree N gp,slope,degree] at wt
  have weight:b.weight≤RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw:=by
    have sw:=Nat.mul_le_mul_right b.graph (Nat.sub_le_sub_left hi 131071)
    unfold Row.weight
    rw [Nat.mul_comm b.graph]
    omega
  have rawDegree:=NearTerminal.subset_degree (show NearBook.owning N.poly S⊆S from filter_subset _ _) seen.1 pr
  have x:=K1_14_2_2.mass_mono (show NearBook.ownerSources N.poly P.aSrc⊆P.aSrc from filter_subset ..) 1
  have y:=K1_14_2_2.mass_mono (show NearBook.ownerSources N.poly P.bSrc⊆P.bSrc from filter_subset ..) 1
  have seedCap:=data.onSeed.trans (Nat.add_le_add (x.trans P.boundsM) (y.trans P.boundsR))
  have ⟨gcap,vcap⟩:=EarlyJoinCaseBounds.sound b.tests Crt (word M) lo hi geoOn passOn N gp degree seen low upper phys weight
    (⟨b.maxGrade,m.seedMass+r.seedMass⟩:EarlyJoinCaseBounds.Cap) (rawDegree.trans maxGrade) seedCap
  change onEq.natDegree≤(b.cap m r).grade at gcap
  change K1_14_4.seedDegree onEq≤(b.cap m r).seed at vcap
  have lower:b.lower≤onEq.natDegree:=by
    have cf:=offCap;rw [degree] at cf;unfold Row.lower Row.off;omega
  have small: b.content-G.graphDegree<64:=degree ▸ offSmall
  have guards:(2*(b.content-G.graphDegree)-1)*m.seedMass<p ∧ (2*(b.content-G.graphDegree)-1)*r.seedMass<p:=degree ▸ ⟨guardM,guardR⟩
  have budget:=EarlyJoinWholeGraph.count P N data (hi.trans (by decide)) small guards.1 guards.2 lower gcap vcap
  have dh:131071+M.overhead≤(d:ℤ):=by change 131071+M.overhead≤(133482:ℤ);omega
  have ds:0<d:=by decide
  have gap:d<179720:=by decide
  have tp:d<p:=by decide
  let t:=EarlyJoinUnionTariffs.group F N S
  have close (k y z:ℤ) (cp:(t.card:ℤ)≤k+y*onEq.natDegree+z*K1_14_4.seedDegree onEq)
      (paid:EarlyJoinWholeGraph.bill m r b.off b.lower (b.cap m r).grade (b.cap m r).seed k y z≤target) :
      Γ.card≤target:=by
    have due:=budget k y z cp
    rw [degree] at due
    exact_mod_cast due.trans paid
  cases method:b.method with
  | excluded=>
    rw [method] at pay
    exact (Nat.not_lt_of_ge (lower.trans gcap) pay).elim
  | marked=>
    rw [method] at pay
    obtain ⟨legal,char,paid⟩:=pay
    have char':(2*onEq.natDegree-1)*K1_14_4.seedDegree onEq<p:=
      (Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 gcap) _) vcap).trans_lt char
    have all:=EarlyJoinUnionTariffs.marked F N S seen.1 (hi.trans (by decide)) gcap legal char'
    apply close _ _ _ _ paid
    simp only [Int.zero_mul,Int.add_zero]
    exact_mod_cast all.trans_eq (Nat.add_comm ..)
  | affine=>
    rw [method] at pay
    obtain ⟨eq,yes,char,paid⟩:=pay
    have up:seedDegree N.poly≤b.highSeed.getD 0:=upper _ (by cases h:b.highSeed <;>simp_all)
    have all:=EarlyJoinUnionTariffs.affine F N S gp (degree.trans eq) (by omega:0<max 1 (b.highSeed.getD 0)) char
      (up.trans (le_max_right ..)) dh ds gap tp
    apply close _ _ _ _ paid
    simpa [Row.affineFee] using (show (t.card:ℤ)≤(EarlyJoinWholeAffine.fee d (max 1 (b.highSeed.getD 0)):ℤ) by exact_mod_cast all)
  | surface=>
    rw [method] at pay
    obtain ⟨big,yes,char,paid⟩:=pay
    let U:=b.highSeed.getD 0
    have up:seedDegree N.poly≤U:=upper _ (by cases h:b.highSeed <;>simp_all [U])
    have nonlinear:2≤G.graphDegree:=big.trans_eq degree.symm
    have all:t.card≤(2*b.graph-1)*((p+1)*U)+onEq.natDegree*b.side^2+2*K1_14_4.seedDegree onEq*b.side*b.y:=by
      by_cases z:U=0
      · have empty:seedDegree N.poly=0:=by omega
        have small:=EarlyJoinUnionTariffs.seedless F N S gp nonlinear empty dh ds gap tp seen.1
        have emptyWidth:b.highSeed.getD 0=0:=z
        simpa only [degree,t,Row.side,Row.y,U,emptyWidth,Nat.mul_zero,Nat.zero_add] using small
      · have cost:=EarlyJoinUnionTariffs.surface F N S gp nonlinear (Nat.pos_of_ne_zero z) (degree ▸ char) up dh ds gap tp seen.1
        simpa only [degree,Row.side,Row.y] using cost
    apply close _ _ _ _ paid
    exact_mod_cast all.trans_eq (by dsimp [Row.side,Row.y]; ring)

end
end Research6969.EarlyJoinCertifiedCell
end Z6969Source0864

section Z6969Source0865
set_option autoImplicit true
namespace Research6969.EarlyJoinFastCell
open Checkpoint.MidJoinStockWords.Rates (seedWeight ordWeight)
open K1 (I)
set_option maxHeartbeats 800000

def ceilRatio (n d:ℕ):ℕ:=(-((-(n:ℤ))/(d:ℤ))).toNat
theorem ratio (n d:ℕ) : ceilRatio n d=⌈(n:ℚ)/d⌉₊:=by
  rw [←Int.ceil_toNat,Rat.ceil_natCast_div_natCast]
  rfl

def side (u:ℕ):ℕ:=ceilRatio (2*262144*133482*u) 179720+4
def ordinate (r:ℕ):ℕ:=ceilRatio (2*262144*133482*r*(179720-133482)+(262144-133482)*179720) (179720*(179720-133482))+4

theorem side_eq (u:ℕ):seedWeight EarlyJoinCertifiedCell.d u=side u:=by
  unfold seedWeight side MarkedAdaptive.price
  rw [show Fintype.card I=262144 from Fintype.card_fin (2^18),ratio]
  congr 2
  dsimp [EarlyJoinCertifiedCell.d]
  push_cast
  ring

theorem ordinate_eq (r:ℕ):ordWeight EarlyJoinCertifiedCell.d r=ordinate r:=by
  unfold ordWeight ordinate MarkedAdaptive.price
  rw [show Fintype.card I=262144 from Fintype.card_fin (2^18),ratio]
  congr 2
  dsimp [EarlyJoinCertifiedCell.d]
  norm_num
  ring


/-- A closed decision procedure for case receipts; expensive section
proofs in the interpolation sources are never inspected by these tests. -/
def accepts (b:EarlyJoinCertifiedCell.Row) (m r:JointLedger.Book):Bool:=
  let g:=(b.cap m r).grade
  let v:=(b.cap m r).seed
  let offs:=b.off
  decide (b.content<b.minGrade ∧ offs<64 ∧ (2*offs-1)*m.seedMass<K1.p ∧ (2*offs-1)*r.seedMass<K1.p) &&
    match b.method with
    | .excluded=>decide (g<b.lower)
    | .marked=>decide (g<64 ∧ (2*g-1)*v<K1.p ∧
        EarlyJoinWholeGraph.bill m r offs b.lower g v (g*(max 3 g-1):ℕ) 0 (JointLedger.coefficient g)≤EarlyJoinCertifiedCell.target)
    | .affine=>decide (b.graph=1 ∧ b.highSeed.isSome=true ∧ max 1 (b.highSeed.getD 0)<K1.p ∧
        EarlyJoinWholeGraph.bill m r offs b.lower g v b.affineFee 0 0≤EarlyJoinCertifiedCell.target)
    | .surface=>
      let u:=b.highSeed.getD 0
      let x:=side u
      let y:=ordinate (b.graph-1)
      decide (2≤b.graph ∧ b.highSeed.isSome=true ∧ (2*b.graph-1)*u<K1.p ∧
        EarlyJoinWholeGraph.bill m r offs b.lower g v ((2*b.graph-1)*((K1.p+1)*u):ℕ) (x^2:ℕ) (2*x*y:ℕ)≤EarlyJoinCertifiedCell.target)

theorem checked {b:EarlyJoinCertifiedCell.Row} {m r:JointLedger.Book} (h:accepts b m r=true):b.check m r:=by
  unfold accepts at h
  obtain ⟨guard,caseOK⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨large,small,mc,rc⟩:=of_decide_eq_true guard
  refine ⟨large,small,mc,rc,?_⟩
  cases method:b.method <;> rw [method] at caseOK <;>
    simpa only [EarlyJoinCertifiedCell.Row.side,EarlyJoinCertifiedCell.Row.y,side_eq,ordinate_eq] using of_decide_eq_true caseOK

end Research6969.EarlyJoinFastCell
end Z6969Source0865

end Merged_CP_EarlyJoinPairGeometry

-- merge9 module CP_EarlyJoinPairComparison
section Merged_CP_EarlyJoinPairComparison

set_option Elab.async false

section Z6969Source1020
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGraphCount
noncomputable section
open K1 (p I K)
open K1_14 (FX Jet Equation atX)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open NonlinearMarkDegrees (cap)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

private theorem total_cap {P:Equation} {u:ℕ} :
    cap (fun _=>1) u P ↔ ∀i,(P.coeff i).totalDegree≤u := by
  constructor
  · intro h i
    apply Finset.sup_le
    intro m hm
    have b:=MvPolynomial.mem_restrictWeightAtMost.mp (h i) m hm
    simpa [Finsupp.weight_apply,Finsupp.sum] using b
  · intro h i
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    have b: m.degree≤u:=(MvPolynomial.le_totalDegree hm).trans (h i)
    simpa [Finsupp.degree_eq_weight_one] using b

theorem determinant_mem {G H:Pade.Row SeedField} (A:Native G) (B:Native H) (ga:G.primitive) (hb:H.primitive)
    {J:Ideal Jet} (a:A.poly∈J) (b:B.poly∈J):C (GraphIntersection.determinant A B)∈J:=by
  have eq:C (GraphIntersection.determinant A B)=C (den B)*A.poly-C (den A)*B.poly:=by
    rw [←NativeProjectedWitness.graph_eq A ga,←NativeProjectedWitness.graph_eq B hb,GraphIntersection.determinant,map_sub,map_mul,map_mul]
    ring
  rw [eq]
  exact J.sub_mem (J.mul_mem_left _ a) (J.mul_mem_left _ b)

theorem degrees {G H:Pade.Row SeedField} (A:Native G) (B:Native H) (ga:G.primitive) (hb:H.primitive)
    (ap:0<G.graphDegree) (bp:0<H.graphDegree) {u v:ℕ}
    (ha:∀j i,((A.poly.coeff j).coeff i).totalDegree≤u) (hB:∀j i,((B.poly.coeff j).coeff i).totalDegree≤v) :
    (GraphIntersection.determinant A B).natDegree≤G.graphDegree+H.graphDegree-1 ∧
      ∀i,((GraphIntersection.determinant A B).coeff i).totalDegree≤u+v := by
  have t:=GraphIntersection.bounds A B ga hb ap bp (fun _=>1) u v
    (total_cap.mpr (ha 1)) (total_cap.mpr (fun i=>by simpa only [rhs,coeff_neg,MvPolynomial.totalDegree_neg] using ha 0 i))
    (total_cap.mpr (hB 1)) (total_cap.mpr (fun i=>by simpa only [rhs,coeff_neg,MvPolynomial.totalDegree_neg] using hB 0 i))
  exact ⟨t.1,total_cap.mp t.2⟩


theorem regular_words {u₀ del} {M:P1.ModelAt 33775 u₀ del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {G H:Pade.Row SeedField} (A:Native G) (B:Native H) (ga:G.primitive) (hb:H.primitive)
    (nonlinear:2≤G.graphDegree) (bp:0<H.graphDegree) {u v d:ℕ} (up:0<u)
    (ha:∀j i,((A.poly.coeff j).coeff i).totalDegree≤u) (hB:∀j i,((B.poly.coeff j).coeff i).totalDegree≤v)
    (distinct:GraphIntersection.determinant A B≠0) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p)
    (laws:∀z∈T, let ev:=evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z))
      (ev (den A)*atX (F.scalar z).derivative=ev (rhs A)) ∧
        (ev (den B)*atX (F.scalar z).derivative=ev (rhs B)) ∧ ev (den A)≠0) :
    (T.card:ℚ)≤(((G.graphDegree+H.graphDegree-1)*u^2+2*(u+v)*(G.graphDegree-1)*u:ℕ):ℚ)*
      MarkedAdaptive.price (Fintype.card I) d 179720^2 := by
  obtain ⟨gy,sz⟩:=degrees A B ga hb (by omega) bp ha hB
  have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
  have fee:=NativeSurfaceCount.regular_equation F sub distinct A ga nonlinear up ha sz phys dp gap fit tame
    (fun z hz=>(laws z hz).1) (fun z hz=>GraphIntersection.vanishes A B _ _ (laws z hz).1 (laws z hz).2.1)
    (fun z hz=>(laws z hz).2.2)
  exact fee.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right _ gy) _) (sq_nonneg _))

end
end Research6969.EarlyJoinSharedGraphCount
end Z6969Source1020

section Z6969Source1021
set_option autoImplicit true
namespace Research6969.EarlyJoinGraphOwnership
noncomputable section
open Finset Polynomial
open K1_14 (Jet Equation)
open K1_14_3 (Surface SeedField)
open Research6966
open Research6966.NearBook (owning outside)
open PadeNativeQuotient (Native)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

private theorem mem_of_dvd {J:Ideal Jet} {a b:Jet} (h:a∣b) (aJ:a∈J) : b∈J:=by
  obtain ⟨c,rfl⟩:=h
  exact J.mul_mem_right _ aJ

/-- After removing main parents that cannot carry a nonzero-helper mark,
coincident graphs give the exact two parent sets. -/
theorem same_sets {A R:Finset Surface} {G H:Pade.Row SeedField} (a:Native G) (b:Native H)
    (ga:G.primitive) (hb:H.primitive) (zero:GraphIntersection.determinant a b=0)
    (miss:∀q∈A,a.poly∉q.asIdeal) (own:∀q∈R,a.poly∈q.asIdeal) :
    owning b.poly (A∪R)=R ∧ outside b.poly (A∪R)=A := by
  have same:=HelperGraph.associated_of_zero a b ga hb zero
  constructor
  · ext q
    constructor
    · intro h
      obtain ⟨hq,on⟩:=mem_filter.mp h
      exact (mem_union.mp hq).resolve_left (fun l=>(miss q l) (mem_of_dvd same.symm.dvd on))
    · intro h
      exact mem_filter.mpr ⟨mem_union_right _ h,mem_of_dvd same.dvd (own q h)⟩
  · ext q
    constructor
    · intro h
      obtain ⟨hq,off⟩:=mem_filter.mp h
      exact (mem_union.mp hq).resolve_right (fun r=>off (mem_of_dvd same.dvd (own q r)))
    · intro h
      exact mem_filter.mpr ⟨mem_union_left _ h,fun on=>(miss q h) (mem_of_dvd same.symm.dvd on)⟩

/-- In the distinct-graph case the rescue projection divides the product
of the global off-graph equation and the single comparison determinant.
Adding the on-graph primary equation covers the entire union. -/
theorem splits {A R:Finset Surface} {G H:Pade.Row SeedField} (a:Native G) (b:Native H)
    (ga:G.primitive) (hb:H.primitive) (own:∀q∈R,a.poly∈q.asIdeal)
    {mainOn off rescue whole:Equation} (pm:JointProjection.Product (owning b.poly A) mainOn)
    (pj:JointProjection.Product (outside b.poly (A∪R)) off)
    (pr:JointProjection.Product R rescue) (pf:JointProjection.Product (A∪R) whole) :
    rescue∣off*GraphIntersection.determinant a b ∧
      whole∣mainOn*(off*GraphIntersection.determinant a b) := by
  let D:=GraphIntersection.determinant a b
  have rmark q (h:q∈R): C (off*D)∈q.asIdeal:=by
    rw [map_mul]
    by_cases good:b.poly∈q.asIdeal
    · exact q.asIdeal.mul_mem_left _ (EarlyJoinSharedGraphCount.determinant_mem a b ga hb (own q h) good)
    · exact q.asIdeal.mul_mem_right _ (pj.vanishes (mem_filter.mpr ⟨mem_union_right _ h,good⟩))
  refine ⟨pr.divides rmark,pf.divides ?_⟩
  intro q h
  rw [map_mul]
  rcases mem_union.mp h with main|res
  · by_cases good:b.poly∈q.asIdeal
    · exact q.asIdeal.mul_mem_right _ (pm.vanishes (mem_filter.mpr ⟨main,good⟩))
    · exact q.asIdeal.mul_mem_left _ (by
        rw [map_mul]
        exact q.asIdeal.mul_mem_right _ (pj.vanishes (mem_filter.mpr ⟨h,good⟩)))
  · exact q.asIdeal.mul_mem_left _ (rmark q res)

theorem degree_limits {A R:Finset Surface} {G H:Pade.Row SeedField} (a:Native G) (b:Native H)
    (ga:G.primitive) (hb:H.primitive) (own:∀q∈R,a.poly∈q.asIdeal)
    (ne:GraphIntersection.determinant a b≠0) {x cross:ℕ} (cap:(GraphIntersection.determinant a b).natDegree≤cross)
    {mainOn off rescue whole:Equation} (pm:JointProjection.Product (owning b.poly A) mainOn)
    (pj:JointProjection.Product (outside b.poly (A∪R)) off) (small:off.natDegree≤x)
    (pr:JointProjection.Product R rescue) (pf:JointProjection.Product (A∪R) whole) :
    rescue.natDegree≤x+cross ∧ whole.natDegree≤mainOn.natDegree+x+cross := by
  obtain ⟨rd,fd⟩:=splits a b ga hb own pm pj pr pf
  have nz:=mul_ne_zero pj.primitive.ne_zero ne
  have cut:=natDegree_mul pj.primitive.ne_zero ne
  have left:=natDegree_le_of_dvd rd nz
  have right:=natDegree_le_of_dvd fd (mul_ne_zero pm.primitive.ne_zero nz)
  rw [natDegree_mul pm.primitive.ne_zero nz,cut] at right
  rw [cut] at left
  omega

end
end Research6969.EarlyJoinGraphOwnership
end Z6969Source1021

section Z6969Source1022
set_option autoImplicit true
namespace Research6969.EarlyJoinThreeOwners
noncomputable section
open K1_14 (Jet Equation Seeds FX)
open K1_14_3 (Surface SeedField)
open Research6966
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

structure Pieces (pOn pOff pMain pRes pAll:Equation) where
  off:Equation
  rescue:Equation
  main_eq:pMain=pOn*off
  all_eq:pAll=pMain*rescue
  off_dvd:off∣pOff
  rescue_dvd:rescue∣pRes
  off_nonzero:off≠0
  rescue_nonzero:rescue≠0
  off_primitive:off.IsPrimitive
  rescue_primitive:rescue.IsPrimitive
  off_sep:(off.map (algebraMap Seeds SeedField)).Separable
  rescue_sep:(rescue.map (algebraMap Seeds SeedField)).Separable
  total_grade:pOn.natDegree+off.natDegree+rescue.natDegree=pAll.natDegree
  total_seed:K1_14_4.seedDegree pOn+K1_14_4.seedDegree off=K1_14_4.seedDegree pMain

theorem make {A R:Finset Surface} {pOn pOff pMain pRes pAll:Equation} (G:Jet)
    (on:JointProjection.Product (NearBook.owning G A) pOn)
    (off:JointProjection.Product (NearBook.outside G A) pOff)
    (pm:JointProjection.Product A pMain) (pr:JointProjection.Product R pRes)
    (pa:JointProjection.Product (A∪R) pAll) : Nonempty (Pieces pOn pOff pMain pRes pAll) := by
  have union:NearBook.owning G A ∪ NearBook.outside G A=A:=by
    ext q
    simp only [NearBook.owning,NearBook.outside,mem_union,mem_filter]
    tauto
  obtain ⟨b,mb,bd,bn,bg,bs⟩:=JointProjection.exclusive on off (union ▸ pm)
  obtain ⟨c,mc,cd,cn,cg,cs⟩:=JointProjection.exclusive pm pr pa
  have seed:K1_14_4.seedDegree pOn+K1_14_4.seedDegree b=K1_14_4.seedDegree pMain:=by
    rw [mb,K1_14_4.seedDegree_mul on.primitive.ne_zero bn]
  exact ⟨⟨b,c,mb,mc,bd,cd,bn,cn,(JointProjection.remainder off bd).1,
    (JointProjection.remainder pr cd).1,bs,cs,bg ▸ cg,seed⟩⟩

/-- Mark assignment is by specialization. A mark transferred to the first
factor needs only its native root. A mark left on the exclusive rescue
factor is genuinely outside the whole primary projection. -/
theorem labels {K:Type*} [DecidableEq K] {pOn pOff pMain pRes pAll:Equation}
    (P:Pieces pOn pOff pMain pRes pAll) (labels:Finset K) (ev:K→Equation→+*FX)
    (all:∀z∈labels, ev z pAll=0) :
    ∃ a b c:Finset K,a⊆labels ∧ b⊆labels ∧ c⊆labels ∧ a.card+b.card+c.card=labels.card ∧
      (∀z∈a, ev z pOn=0) ∧ (∀z∈b,ev z P.off=0) ∧
      (∀z∈c,ev z P.rescue=0 ∧ ev z pMain≠0) := by
  classical
  let a:=labels.filter fun z=>ev z pOn=0
  let rest:=labels\a
  let b:=rest.filter fun z=>ev z P.off=0
  let c:=rest\b
  have asub:a⊆labels:=filter_subset _ _
  have rsub:rest⊆labels:=sdiff_subset
  have bsub:b⊆rest:=filter_subset _ _
  have csub:c⊆rest:=sdiff_subset
  have s1:rest.card+a.card=labels.card:=card_sdiff_add_card_eq_card asub
  have s2:c.card+b.card=rest.card:=card_sdiff_add_card_eq_card bsub
  refine ⟨a,b,c,asub,bsub.trans rsub,csub.trans rsub,by omega,fun _ hz=>(mem_filter.mp hz).2,fun _ hz=>(mem_filter.mp hz).2,?_⟩
  intro z hz
  have a0:ev z pOn≠0:=fun h=>(mem_sdiff.mp (csub hz)).2 (mem_filter.mpr ⟨rsub (csub hz),h⟩)
  have b0:ev z P.off≠0:=fun h=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨csub hz,h⟩)
  have main:ev z pMain≠0:=by rw [P.main_eq,map_mul];exact mul_ne_zero a0 b0
  have root:=all z (rsub (csub hz))
  rw [P.all_eq,map_mul] at root
  exact ⟨(mul_eq_zero.mp root).resolve_left main,main⟩

end
end Research6969.EarlyJoinThreeOwners
end Z6969Source1022

section Z6969Source1023
set_option autoImplicit true
namespace Research6969.EarlyJoinPairedMarks
noncomputable section
open K1 (K I)
open K1_14 (Jet Equation jetAt atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface SeedField)
open Lower6960
open Mid6971RescueGeometry (Family Model OnSurface)
open Research6966
open PadeNativeQuotient (Native)
open EarlyJoinNormalPacket (Pair)
open Finset
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 8000

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D}
variable {H:Jet} {m r:JointLedger.Book} (P:Pair F Crt H m r)

def baseLabels:=Γ\P.paid
def rescueLabels:=(baseLabels P).filter fun z=>jetAt H (M.label z) (F.scalar z)=0
def mainLabels:=baseLabels P\rescueLabels P

theorem main_sub:mainLabels P⊆Γ:=sdiff_subset.trans sdiff_subset
theorem rescue_sub:rescueLabels P⊆Γ:=(filter_subset ..).trans sdiff_subset

theorem total:Γ.card≤P.paid.card+(mainLabels P).card+(rescueLabels P).card:=by
  have all:Γ.card≤(baseLabels P).card+P.paid.card:=card_le_card_sdiff_add_card
  have h:(mainLabels P).card+(rescueLabels P).card=(baseLabels P).card:=
    card_sdiff_add_card_eq_card (filter_subset ..)
  omega

theorem main {z} (hz:z∈mainLabels P):jetAt H (M.label z) (F.scalar z)≠0 ∧
    ∃q∈P.main,OnSurface F q z:=by
  have b:z∈baseLabels P:=(mem_sdiff.mp hz).1
  have miss:jetAt H (M.label z) (F.scalar z)≠0:=fun root=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨b,root⟩)
  rcases (P.cover z (mem_sdiff.mp b).1).resolve_left (mem_sdiff.mp b).2 with a|⟨root,_⟩
  · exact a
  · exact (miss root).elim

theorem rescue {z} (hz:z∈rescueLabels P):jetAt H (M.label z) (F.scalar z)=0 ∧
    EarlyJoinRescue.regular H (M.label z) (F.scalar z) ∧ ∃q∈P.rescue,OnSurface F q z:=by
  obtain ⟨b,root⟩:=mem_filter.mp hz
  rcases (P.cover z (mem_sdiff.mp b).1).resolve_left (mem_sdiff.mp b).2 with ⟨no,_⟩|res
  · exact (no root).elim
  · exact res

theorem rescue_law {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (eq:N.poly=H)
    {z} (hz:z∈rescueLabels P):Checkpoint.MidJoinStockWords.WordRates.law F N z ∧ Checkpoint.MidJoinStockWords.WordRates.regular F N z:=by
  obtain ⟨root,reg,_⟩:=rescue P hz
  have slope:H.natDegree=1:=eq ▸ NativeGraphMarks.slope_degree N gp
  refine ⟨?_,?_⟩
  · simpa only [Checkpoint.MidJoinStockWords.WordRates.law,Checkpoint.MidJoinStockWords.WordRates.ev,NativeGraphExceptional.den,NativeGraphExceptional.rhs,eq]
      using EarlyJoinRescue.graph_law slope root
  · simpa only [Checkpoint.MidJoinStockWords.WordRates.regular,Checkpoint.MidJoinStockWords.WordRates.ev,NativeGraphExceptional.den,eq,EarlyJoinRescue.regular,
      EarlyJoinRescue.denominator,NativeLostCurve.seed] using reg

theorem native_rescue {f:Equation} (pr:JointProjection.Product P.rescue f):
    ∀z∈rescueLabels P,(f.map (K1_14.graphEval (M.label z))).eval (atX (F.scalar z))=0:=by
  intro z hz
  obtain ⟨q,hq,on⟩:=(rescue P hz).2.2
  simpa [jetAt,Polynomial.eval_map] using on (Polynomial.C f) (pr.vanishes hq)

end
end Research6969.EarlyJoinPairedMarks
end Z6969Source1023

section Z6969Source1024
set_option autoImplicit true
namespace Research6969.EarlyJoinRescuePrice
noncomputable section
open K1 (K I p)
open K1_14 (Equation Jet FX Seeds atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField)
open Lower6960.Mid6971RescueGeometry (Model Family)
open Research6966
open PadeNativeQuotient (Native)
open EarlyJoinNormalPacket (Pair)
open EarlyJoinPairedMarks (rescueLabels)
open Checkpoint.MidJoinStockWords.WordRates (ev)
open Checkpoint.MidJoinStockWords.Rates (seedWeight ordWeight)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def ticket (m:JointLedger.Book) (degree x y:ℕ):ℕ:=
  min ((x^2-m.ordinateCredit)*degree+(2*x*y-m.seedCredit)*m.seedMass)
    (JointLedger.markedDebit m degree)

private theorem linear_cap (rate credit actual bound:ℕ) (room:actual≤bound) :
    rate*actual≤credit*actual+(rate-credit)*bound:=by
  have le:rate≤credit+(rate-credit):=by omega
  exact (Nat.mul_le_mul_right actual le).trans (by
    rw [Nat.add_mul];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ room) _)

theorem invoice {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat}
    {Crt:CRTLift D} {H:Jet} {m r} (P:Pair F Crt H m r) {G:Pade.Row SeedField}
    (N:Native G) (gp:G.primitive) (original:N.poly=H) (nonlinear:2≤G.graphDegree)
    {d uCap k:ℕ} (up:0<uCap) (cap:∀j i,((N.poly.coeff j).coeff i).totalDegree≤uCap)
    (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p) (hi:M.overhead.toNat≤2432)
    {T:Finset K} (sub:T⊆rescueLabels P) {f:Equation} (prim:f.IsPrimitive)
    (sep:(f.map (algebraMap Seeds SeedField)).Separable) (ed:f.natDegree≤k) (small:k<64)
    (maxSeed:K1_14_4.seedDegree f≤r.seedMass) (char:(2*k-1)*r.seedMass<p)
    (root:∀z∈T,(f.map (K1_14.graphEval (M.label z))).eval (atX (F.scalar z))=0) :
    T.card≤r.ordinateCredit*f.natDegree+r.seedCredit*K1_14_4.seedDegree f+
      ticket r k (seedWeight d uCap) (ordWeight d (G.graphDegree-1)) := by
  let x:=seedWeight d uCap
  let y:=ordWeight d (G.graphDegree-1)
  let v:=K1_14_4.seedDegree f
  have labelSub:=sub.trans (EarlyJoinPairedMarks.rescue_sub P)
  have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
  have words:=NativeSurfaceCount.regular_equation F labelSub prim.ne_zero N gp nonlinear up cap
    ((K1_14_4.seedDegree_le_iff ..).mp (le_refl v)) phys dp gap fit tame
    (fun z hz=>(EarlyJoinPairedMarks.rescue_law P N gp original (sub hz)).1) (fun z hz=>by
      simpa [NonlinearMarkRows.evaluate,NativeSurfaceCount.label,K1_14.graphEval,Polynomial.eval_map] using root z hz)
    (fun z hz=>(EarlyJoinPairedMarks.rescue_law P N gp original (sub hz)).2)
  have graph:=NativeSurfaceCount.round_price (bad:=0) (a:=179720) (g:=f.natDegree) (u:=uCap)
    (v:=v) (r:=G.graphDegree-1) (d:=d) (n:=Fintype.card I) (by simpa using words)
  have graph':T.card≤x^2*f.natDegree+(2*x*y)*v:=by
    simpa only [Nat.zero_add,x,y,Nat.mul_comm f.natDegree,show 2*v*x*y=v*(2*x*y) by ring,Nat.mul_comm v] using graph
  have gd:=linear_cap (x^2) r.ordinateCredit f.natDegree k ed
  have sd:=linear_cap (2*x*y) r.seedCredit v r.seedMass maxSeed
  have marked:=Checkpoint.EarlyJoinMarked.owned_count_eval F labelSub hi f prim sep (ed.trans_lt small) (le_refl v)
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 ed) _) maxSeed).trans_lt char) root
  have md:JointLedger.markedDebit r f.natDegree≤JointLedger.markedDebit r k:=by
    by_cases zero:f.natDegree=0
    · simp [zero,JointLedger.markedDebit]
    · have kz:k≠0:=by omega
      simp only [JointLedger.markedDebit,ite_eq_right zero,ite_eq_right kz]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (EarlyJoinGraphLedger.coefficient_mono ed) _))
        (Nat.mul_le_mul (Nat.sub_le_sub_right (max_le_max_left 3 ed) _) ed)
  have actual:=marked.trans ((JointLedger.marked_le r f.natDegree v maxSeed).trans (Nat.add_le_add_left md _))
  change T.card≤r.ordinateCredit*f.natDegree+r.seedCredit*v+
    min ((x^2-r.ordinateCredit)*k+(2*x*y-r.seedCredit)*r.seedMass) (JointLedger.markedDebit r k)
  rw [←Nat.add_min_add_left]
  exact le_min (by omega) (by omega)

end
end Research6969.EarlyJoinRescuePrice
end Z6969Source1024

section Z6969Source1025
set_option autoImplicit true
namespace Research6969.EarlyJoinPairedComparison
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2 (mass)
open K1_14_3 (Surface Parent SeedField ProjectedProduct)
open Lower6960.Mid6971RescueGeometry (Model Family OnSurface)
open Research6966
open PadeNativeQuotient (Native)
open NearBook (owning outside)
open EarlyJoinNormalPacket (Pair)
open EarlyJoinPairedMarks (mainLabels rescueLabels)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D} {H:Jet}
variable {m r:JointLedger.Book} (P:Pair F Crt H m r) {G₀ G₁:Pade.Row SeedField} (A:Native G₀) (B:Native G₁)
structure Base (total onAll offAll:Equation) where
  main:EarlyJoinGraphPartition.Split F (mainLabels P) P.main B.poly
  rescue:EarlyJoinGraphPartition.Split F (rescueLabels P) P.rescue B.poly
  mainFull:Equation
  rescueFull:Equation
  mainPr:JointProjection.Product P.main mainFull
  rescuePr:JointProjection.Product P.rescue rescueFull
  mainOn_dvd:main.onEq∣onAll
  mainOff_dvd:main.offEq∣offAll
  rescueOn_dvd:rescue.onEq∣onAll
  rescueOff_dvd:rescue.offEq∣offAll
  three:EarlyJoinThreeOwners.Pieces main.onEq main.offEq mainFull rescueFull total

theorem base {f onEq offEq:Equation} (pr:ProjectedProduct (P.main∪P.rescue) f)
    (on:ProjectedProduct (owning B.poly (P.main∪P.rescue)) onEq)
    (off:JointProjection.Product (outside B.poly (P.main∪P.rescue)) offEq):Nonempty (Base P B f onEq offEq):=by
  classical
  obtain ⟨ms⟩:=EarlyJoinGraphPartition.exists_split F (mainLabels P) P.main B.poly (fun q h=>(P.mainGeo q h).1)
    (fun z h=>(EarlyJoinPairedMarks.main P h).2)
  obtain ⟨rs⟩:=EarlyJoinGraphPartition.exists_split F (rescueLabels P) P.rescue B.poly (fun q h=>(P.rescueGeo q h).1)
    (fun z h=>(EarlyJoinPairedMarks.rescue P h).2.2)
  obtain ⟨fm,pm⟩:=JointProjection.exists_product P.main (fun q h=>(P.mainGeo q h).1)
  obtain ⟨fr,rr⟩:=JointProjection.exists_product P.rescue (fun q h=>(P.rescueGeo q h).1)
  obtain ⟨three⟩:=EarlyJoinThreeOwners.make B.poly ms.onProduct ms.offProduct pm rr (Or.inl pr)
  refine ⟨⟨ms,rs,fm,fr,pm,rr,ms.onProduct.divides ?_,ms.offProduct.divides ?_,rs.onProduct.divides ?_,
    rs.offProduct.divides ?_,three⟩⟩
  · intro q h;exact on.vanishes q (mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  · intro q h;exact off.vanishes (mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  · intro q h;exact on.vanishes q (mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  · intro q h;exact off.vanishes (mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩)

theorem distinct {f onEq offEq:Equation} (C:Base P B f onEq offEq)
    (pr:ProjectedProduct (P.main∪P.rescue) f) (off:JointProjection.Product (outside B.poly (P.main∪P.rescue)) offEq)
    (gp:G₀.primitive) (hb:G₁.primitive) (src:A.poly=H) (ne:GraphIntersection.determinant A B≠0)
    {cross n:ℕ} (bd:(GraphIntersection.determinant A B).natDegree≤cross) (offBound:offEq.natDegree≤n):
    C.rescueFull.natDegree≤n+cross ∧ f.natDegree≤C.main.onEq.natDegree+n+cross :=
  EarlyJoinGraphOwnership.degree_limits A B gp hb (fun q h=>src ▸ (P.rescueGeo q h).2.2) ne bd
    C.main.onProduct off offBound C.rescuePr (Or.inl pr)

theorem budgets {f onEq offEq:Equation} (C:Base P B f onEq offEq):
    P.paid.card+m.ordinateCredit*(C.main.onEq.natDegree+C.main.offEq.natDegree)+
      m.seedCredit*(K1_14_4.seedDegree C.main.onEq+K1_14_4.seedDegree C.main.offEq)+
      r.ordinateCredit*C.rescueFull.natDegree+r.seedCredit*K1_14_4.seedDegree C.rescueFull≤m.fee+r.fee := by
  have ⟨md,ms⟩:=EarlyJoinGraphPartition.measured C.main P.aSrc P.mainActive P.mainOrigin
  have whole:=EarlyJoinUnionPartition.credit P.aSrc P.mainActive P.wm
  rw [←P.mainOrd,←P.mainSeed] at whole
  have main:=Nat.add_le_add (Nat.mul_le_mul_left m.ordinateCredit md) (Nat.mul_le_mul_left m.seedCredit ms)
  have rescue:=JointProjection.credit C.rescuePr P.bSrc P.rescueActive P.rescueOrigin P.wr
    (e:=C.rescueFull.natDegree) (v:=K1_14_4.seedDegree C.rescueFull) le_rfl le_rfl
  rw [←P.rescueOrd,←P.rescueSeed] at rescue
  have paid:=P.bill
  omega

end
end Research6969.EarlyJoinPairedComparison
end Z6969Source1025

section Z6969Source1026
set_option autoImplicit true
namespace Research6969.EarlyJoinRescueComparison
noncomputable section
open K1 (K p)
open K1_14 (Jet Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface SeedField)
open Lower6960.Mid6971RescueGeometry (Model Family)
open Research6966
open PadeNativeQuotient (Native)
open EarlyJoinNormalPacket (Pair)
open EarlyJoinPairedMarks (rescueLabels)
open Checkpoint.MidJoinStockWords.Rates (seedWeight ordWeight)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D} {H:Jet}
variable {m r:JointLedger.Book} (P:Pair F Crt H m r) {G₀ G₁:Pade.Row SeedField} (A:Native G₀) (B:Native G₁)
variable {f onEq offEq:Equation} (C:EarlyJoinPairedComparison.Base P B f onEq offEq)

theorem full {d uCap k:ℕ} (gp:G₀.primitive) (original:A.poly=H) (nonlinear:2≤G₀.graphDegree)
    (up:0<uCap) (cap:∀j i,((A.poly.coeff j).coeff i).totalDegree≤uCap)
    (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p) (hi:M.overhead.toNat≤2432)
    (ed:C.rescueFull.natDegree≤k) (small:k<64) (char:(2*k-1)*r.seedMass<p):
    (rescueLabels P).card≤r.ordinateCredit*C.rescueFull.natDegree+r.seedCredit*K1_14_4.seedDegree C.rescueFull+
      EarlyJoinRescuePrice.ticket r k (seedWeight d uCap) (ordWeight d (G₀.graphDegree-1)):=by
  have capR:=(JointProjection.measures C.rescuePr P.bSrc P.rescueActive P.rescueOrigin).2.trans P.boundsR
  exact EarlyJoinRescuePrice.invoice P A gp original nonlinear up cap phys dp gap tame hi (fun _ z=>z)
    C.rescuePr.primitive C.rescuePr.separable ed small capR char (EarlyJoinPairedMarks.native_rescue P C.rescuePr)

theorem outside {d uCap k:ℕ} (gp:G₀.primitive) (original:A.poly=H) (nonlinear:2≤G₀.graphDegree)
    (up:0<uCap) (cap:∀j i,((A.poly.coeff j).coeff i).totalDegree≤uCap)
    (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p) (hi:M.overhead.toNat≤2432)
    (ed:C.rescue.offEq.natDegree≤k) (small:k<64) (char:(2*k-1)*r.seedMass<p):
    C.rescue.offLabels.card≤r.ordinateCredit*C.rescueFull.natDegree+r.seedCredit*K1_14_4.seedDegree C.rescueFull+
      EarlyJoinRescuePrice.ticket r k (seedWeight d uCap) (ordWeight d (G₀.graphDegree-1)):=by
  have sub:C.rescue.offEq∣C.rescueFull:=C.rescue.offProduct.divides
    (fun q h=>C.rescuePr.vanishes (mem_filter.mp h).1)
  have e:=natDegree_le_of_dvd sub C.rescuePr.primitive.ne_zero
  have s:=(JointProjection.remainder C.rescuePr sub).2
  have seed:=(JointProjection.measures C.rescuePr P.bSrc P.rescueActive P.rescueOrigin).2.trans P.boundsR
  have charge:=EarlyJoinRescuePrice.invoice P A gp original nonlinear up cap phys dp gap tame hi C.rescue.offSub
    C.rescue.offProduct.primitive C.rescue.offProduct.separable ed small (s.trans seed) char (EarlyJoinGraphPartition.labels_root C.rescue).2
  exact charge.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ e) (Nat.mul_le_mul_left _ s)) _)

theorem intersection {d uCap vCap:ℕ} (g:G₀.primitive) (other:G₁.primitive) (eq:A.poly=H)
    (large:2≤G₀.graphDegree) (op:0<G₁.graphDegree) (up:0<uCap)
    (aCap:∀j i,((A.poly.coeff j).coeff i).totalDegree≤uCap)
    (bCap:∀j i,((B.poly.coeff j).coeff i).totalDegree≤vCap)
    (distinct:GraphIntersection.determinant A B≠0)
    (ph:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p):
    C.rescue.onLabels.card≤(G₀.graphDegree+G₁.graphDegree-1)*(seedWeight d uCap)^2+
      2*(uCap+vCap)*seedWeight d uCap*ordWeight d (G₀.graphDegree-1):=by
  have source:=EarlyJoinSharedGraphCount.regular_words F (C.rescue.onSub.trans (EarlyJoinPairedMarks.rescue_sub P)) A B g other large op up
    aCap bCap distinct ph dp gap tame (by
      intro z hz
      have h:=EarlyJoinPairedMarks.rescue_law P A g eq (C.rescue.onSub hz)
      obtain ⟨q,hq,mark⟩:=C.rescue.onMarks z hz
      exact ⟨h.1,NativeGraphMarks.mark_law B other (mem_filter.mp hq).2 mark,h.2⟩)
  simpa only [Nat.zero_add] using NativeSurfaceCount.round_price (bad:=0) (a:=179720) (n:=Fintype.card K1.I) (d:=d)
    (u:=uCap) (r:=G₀.graphDegree-1) (v:=uCap+vCap) (g:=G₀.graphDegree+G₁.graphDegree-1) (by simpa using source)

end
end Research6969.EarlyJoinRescueComparison
end Z6969Source1026

section Z6969Source1027
set_option autoImplicit true
namespace Research6969.EarlyJoinSameCore
noncomputable section
open K1 (K p)
open K1_14 (Jet Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface SeedField ProjectedProduct)
open Lower6960.Mid6971RescueGeometry (Model Family OnSurface)
open Research6966
open PadeNativeQuotient (Native)
open EarlyJoinPairedMarks (mainLabels rescueLabels)
open EarlyJoinNormalPacket (Pair)
open JointLedger (Book)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D} {H:Jet}
variable {m r:Book} (P:Pair F Crt H m r) {G₀ G₁:Pade.Row SeedField} (a:Native G₀) (b:Native G₁)
variable {f onEq offEq:Equation} (C:EarlyJoinPairedComparison.Base P b f onEq offEq)

theorem degrees (gp:G₀.primitive) (hb:G₁.primitive) (root:a.poly=H) (zero:GraphIntersection.determinant a b=0)
    (full:ProjectedProduct (P.main∪P.rescue) f) (on:ProjectedProduct (NearBook.owning b.poly (P.main∪P.rescue)) onEq)
    (off:JointProjection.Product (NearBook.outside b.poly (P.main∪P.rescue)) offEq):
    C.mainFull∣offEq ∧ C.rescueFull∣onEq ∧ f.natDegree≤C.mainFull.natDegree+C.rescueFull.natDegree:=by
  obtain ⟨hit,miss⟩:=EarlyJoinGraphOwnership.same_sets a b gp hb zero (fun q h=>by rw [root];exact (P.mainGeo q h).2.2)
    (fun q h=>by rw [root];exact (P.rescueGeo q h).2.2)
  have dv:f∣C.mainFull*C.rescueFull:=NativeOrdinateMass.divides_of_member full (by
    intro q hq;rw [map_mul];rcases mem_union.mp hq with hm|hr
    · exact q.asIdeal.mul_mem_right _ (C.mainPr.vanishes hm)
    · exact q.asIdeal.mul_mem_left _ (C.rescuePr.vanishes hr))
  have le:=natDegree_le_of_dvd dv (mul_ne_zero C.mainPr.primitive.ne_zero C.rescuePr.primitive.ne_zero)
  rw [natDegree_mul C.mainPr.primitive.ne_zero C.rescuePr.primitive.ne_zero] at le
  exact ⟨C.mainPr.divides (fun q h=>off.vanishes (by rw [miss];exact h)),C.rescuePr.divides
    (fun q h=>on.vanishes q (by rw [hit];exact h)),le⟩

def due (m r:Book) (off e g v:ℕ) (fixed y seed:ℤ):ℤ:=
  (m.fee:ℤ)+r.fee+JointLedger.markedDebit m off+fixed+
    (y-r.ordinateCredit)*(if 0≤y-r.ordinateCredit then (g:ℤ) else ((e-off:ℕ):ℤ))+
    max 0 (seed-r.seedCredit)*v

theorem invoice {off minGrade g v:ℕ} (hi:M.overhead.toNat≤2432)
    (small:off<64) (safe:(2*off-1)*m.seedMass<p)
    (deg:C.mainFull.natDegree≤off) (lower:minGrade-off≤C.rescueFull.natDegree) (upper:C.rescueFull.natDegree≤g)
    (vCap:K1_14_4.seedDegree C.rescueFull≤v)
    (fixed y seed:ℤ) (rp:((rescueLabels P).card:ℤ)≤fixed+y*C.rescueFull.natDegree+seed*K1_14_4.seedDegree C.rescueFull):
    (Γ.card:ℤ)≤due m r off minGrade g v fixed y seed:=by
  let vM:=K1_14_4.seedDegree C.mainFull
  let vR:=K1_14_4.seedDegree C.rescueFull
  have measures:=JointProjection.measures C.mainPr P.aSrc P.mainActive P.mainOrigin
  have mCap:vM≤m.seedMass:=measures.2.trans P.boundsM
  have main:=Checkpoint.EarlyJoinMarked.owned_count_eval F (EarlyJoinPairedMarks.main_sub P) hi C.mainFull C.mainPr.primitive C.mainPr.separable
    (deg.trans_lt small) (le_refl vM) ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 deg) _) mCap).trans_lt safe)
    (by intro z hz;obtain ⟨q,hq,mark⟩:=(EarlyJoinPairedMarks.main P hz).2
        simpa [K1_14.jetAt,Polynomial.eval_map] using mark (Polynomial.C C.mainFull) (C.mainPr.vanishes hq))
  have md:JointLedger.markedDebit m C.mainFull.natDegree≤JointLedger.markedDebit m off:=by
    by_cases z:C.mainFull.natDegree=0
    · simp [z,JointLedger.markedDebit]
    · have oz:off≠0:=by omega
      simp only [JointLedger.markedDebit,ite_eq_right z,ite_eq_right oz]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (EarlyJoinGraphLedger.coefficient_mono deg) _))
        (Nat.mul_le_mul (Nat.sub_le_sub_right (max_le_max_left 3 deg) _) deg)
  have mainFee:=main.trans ((JointLedger.marked_le m C.mainFull.natDegree vM mCap).trans (Nat.add_le_add_left md _))
  have creditM:=JointProjection.credit C.mainPr P.aSrc P.mainActive P.mainOrigin P.wm (Nat.zero_le _) (le_refl vM)
  simp only [Nat.mul_zero,Nat.zero_add,←P.mainSeed] at creditM
  have creditR:=JointProjection.credit C.rescuePr P.bSrc P.rescueActive P.rescueOrigin P.wr
    (e:=C.rescueFull.natDegree) (v:=vR) le_rfl le_rfl
  rw [←P.rescueOrd,←P.rescueSeed] at creditR
  have cash:P.paid.card+m.seedCredit*vM+r.ordinateCredit*C.rescueFull.natDegree+r.seedCredit*vR≤m.fee+r.fee:=by have h:=P.bill;omega
  have cashZ:(P.paid.card:ℤ)+m.seedCredit*(vM:ℤ)+r.ordinateCredit*(C.rescueFull.natDegree:ℤ)+r.seedCredit*(vR:ℤ)≤m.fee+r.fee:=by exact_mod_cast cash
  have af:((mainLabels P).card:ℤ)≤m.seedCredit*(vM:ℤ)+JointLedger.markedDebit m off:=by exact_mod_cast mainFee
  have combined:(Γ.card:ℤ)≤P.paid.card+((mainLabels P).card:ℤ)+(rescueLabels P).card:=by exact_mod_cast EarlyJoinPairedMarks.total P
  have yb:=Checkpoint.MidJoinStockLedger.TerminalLedger.choose_degree (y-r.ordinateCredit) C.rescueFull.natDegree (minGrade-off:ℕ) g
    (by exact_mod_cast lower) (by exact_mod_cast upper)
  have vz:=mul_le_mul_of_nonneg_right (le_max_right 0 (seed-r.seedCredit)) (Nat.cast_nonneg vR : (0:ℤ)≤vR)
  have endv:=mul_le_mul_of_nonneg_left (show (vR:ℤ)≤v by exact_mod_cast vCap) (le_max_left 0 (seed-r.seedCredit))
  unfold due
  change ((rescueLabels P).card:ℤ)≤fixed+y*C.rescueFull.natDegree+seed*vR at rp
  linarith only [cashZ,af,combined,yb,vz,endv,rp]

end
end Research6969.EarlyJoinSameCore
end Z6969Source1027

section Z6969Source1028
set_option autoImplicit true
namespace Research6969.EarlyJoinThreeLedger
noncomputable section
open Finset Polynomial
open K1 (K p)
open K1_14 (Equation Seeds atX graphEval)
open K1_14_3 (SeedField)
open Research6966
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def rate (e:ℕ):ℕ:=if e=0 then 0 else Near6969FactorPrice.rate (max 3 e)+2*e-1
def tail (e:ℕ):ℕ:=(max 3 e-1)*e

theorem marked {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) (hi:M.overhead.toNat≤2432) {f:Equation} (prim:f.IsPrimitive)
    (sep:(f.map (algebraMap Seeds SeedField)).Separable) (small:f.natDegree<64)
    (char:(2*f.natDegree-1)*K1_14_4.seedDegree f<p)
    (root:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0):
    let v:=K1_14_4.seedDegree f
    T.card≤rate f.natDegree*p*v+tail f.natDegree ∧
      T.card≤rate f.natDegree*v+rate f.natDegree*p*KoalaRect.axisDegree f 1+tail f.natDegree:=by
  classical
  intro v
  by_cases zero:f.natDegree=0
  · have unit:=JointOwnership.zero_grade_unit prim zero
    have none:T=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact ((unit.map (mapRingHom (graphEval (M.label z)))).map (evalRingHom (atX (F.scalar z)))).ne_zero (root z hz)
    simp [none]
  have coeff:=(K1_14_4.seedDegree_le_iff f v).mp le_rfl
  have axis:KoalaRect.axisDegree f 0≤v:=(KoalaRect.axisDegree_le_iff ..).mpr
    (fun i=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans (coeff i))
  have words : RetainedShortening.Word 179720 133503 M.word F.scalar Γ := by
    refine ⟨F.distinct, ?_, ?_⟩
    · intro z hz
      rcases (F.mark z hz).scalar_degree with zero | deg
      · simp [zero]
      · change ((F.scalar z).natDegree : ℤ)≤131071+M.overhead at deg
        omega
    · intro z hz
      let mark := F.mark z hz
      exact ⟨mark.bad.support,mark.bad.agreement,mark.scalar_hits⟩
  have inj : Function.Injective M.label := fun _ _ eq=>sub_left_inj.mp eq
  have bound := Checkpoint.EarlyJoinMarked.count_local words sub M.label inj f
    (Nat.pos_of_ne_zero zero) small sep (v:=v) le_rfl char (b:=KoalaRect.axisDegree f 1)
    le_rfl (by simpa [K1_14.atMark, Polynomial.eval_map] using root)
  have transfer : Checkpoint.EarlyJoinMarked.rate (max 3 f.natDegree)+(2*f.natDegree-1) =
      Near6969FactorPrice.rate (max 3 f.natDegree)+2*f.natDegree-1 := by
    change Checkpoint.EarlyJoinMarked.rate (max 3 f.natDegree)+(2*f.natDegree-1) =
      Checkpoint.EarlyJoinMarked.rate (max 3 f.natDegree)+2*f.natDegree-1
    omega
  rw [Checkpoint.EarlyJoinMarked.localTariff,transfer,Nat.add_comm (p*KoalaRect.axisDegree f 1) v] at bound
  rw [rate,ite_eq_right zero,tail]
  constructor
  · refine bound.trans (Nat.add_le_add_right ?_ _)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (min_le_left ..)
  · refine bound.trans (Nat.add_le_add_right ?_ _)
    have hi':=Nat.mul_le_mul_left (Near6969FactorPrice.rate (max 3 f.natDegree)+2*f.natDegree-1)
      (min_le_right (p*v) (v+p*KoalaRect.axisDegree f 1))
    simpa only [NativeMarkedTariff.width,Nat.mul_add,←Nat.mul_assoc] using hi'

def debit (offRate onRate mainWidth onWidth axisWidth i k c0 cs ti tk:ℕ):ℤ:=
  let off:=max 0 ((offRate:ℤ)-cs)
  let add:=max 0 ((onRate:ℤ)*p-cs-off)
  off*mainWidth+tk+ti-(c0:ℤ)*(i+k)+
    min (add*onWidth) ((onRate:ℤ)*mainWidth+add*min axisWidth onWidth)

theorem price {i k v w x:ℕ} (Vm V X₁ c0 cs nA nB:ℕ) (cap:v+w≤Vm) (vc:v≤V) (axis:x≤v)
    (xc:x≤X₁) (on0:nA≤rate i*p*v+tail i) (on1:nA≤rate i*v+rate i*p*x+tail i)
    (off:nB≤rate k*p*w+tail k):
    (nA:ℤ)+nB-c0*((i:ℤ)+k)-cs*((v:ℤ)+w)≤debit (rate k*p) (rate i) Vm V X₁ i k c0 cs (tail i) (tail k):=by
  let o:=max 0 (((rate k:ℤ)*p)-cs)
  let q:=max 0 (((rate i:ℤ)*p)-cs-o)
  have oP:0≤o:=le_max_left ..
  have e1:(nB:ℤ)≤rate k*(p:ℤ)*w+tail k:=by exact_mod_cast off
  have a0:(nA:ℤ)≤rate i*(p:ℤ)*v+tail i:=by exact_mod_cast on0
  have a1:(nA:ℤ)≤rate i*(v:ℤ)+rate i*(p:ℤ)*x+tail i:=by exact_mod_cast on1
  have cap':(v:ℤ)+w≤Vm:=by exact_mod_cast cap
  have le0:((rate k:ℤ)*p-cs)*w≤o*w:=mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)
  have total:=mul_le_mul_of_nonneg_left cap' oP
  have rem:=mul_le_mul_of_nonneg_right (le_max_right 0 ((rate i:ℤ)*p-cs-o)) (Nat.cast_nonneg v)
  have onCap:=mul_le_mul_of_nonneg_left (show (v:ℤ)≤V by exact_mod_cast vc) (show 0≤q from le_max_left ..)
  have aCharge:=Checkpoint.MidJoinStockLedger.TerminalLedger.clipped_axes (-(cs:ℤ)-o) ((rate i:ℤ)*p) v x V X₁
    (by positivity) (by exact_mod_cast axis) (by exact_mod_cast vc) (by exact_mod_cast xc) (by positivity)
  have no: max 0 (-(cs:ℤ)-o)=0:=by omega
  have eq:-(cs:ℤ)-o+rate i*(p:ℤ)=rate i*(p:ℤ)-cs-o:=by ring
  rw [no,zero_mul,zero_add,eq,sub_zero] at aCharge
  have rateCap:=mul_le_mul_of_nonneg_left (show (v:ℤ)≤Vm by exact_mod_cast (Nat.le_add_right ..).trans cap)
    (Nat.cast_nonneg (rate i): (0:ℤ)≤rate i)
  unfold debit
  push_cast
  change _≤o*Vm+tail k+tail i-c0*((i:ℤ)+k)+min (q*V) ((rate i:ℤ)*Vm+q*min (X₁:ℤ) V)
  by_cases cheaper:q*V≤(rate i:ℤ)*Vm+q*min (X₁:ℤ) V
  · rw [min_eq_left cheaper]
    change ((rate i:ℤ)*p-cs-o)*v≤q*v at rem
    linarith only [a0,e1,le0,total,rem,onCap]
  · rw [min_eq_right (le_of_not_ge cheaper)]
    change (-(cs:ℤ)-o)*v+(rate i:ℤ)*p*x≤q*min (X₁:ℤ) V at aCharge
    linarith only [a1,e1,le0,total,rateCap,aCharge]

end
end Research6969.EarlyJoinThreeLedger
end Z6969Source1028

section Z6969Source1029
set_option autoImplicit true
namespace Research6969.EarlyJoinThreeInvoice
noncomputable section
open K1 (K I p)
open K1_14 (Equation Jet FX Seeds atX jetAt graphEval)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface SeedField ProjectedProduct)
open Lower6960.Mid6971RescueGeometry (Model Family)
open Research6966
open PadeNativeQuotient (Native)
open EarlyJoinNormalPacket (Pair)
open Checkpoint.MidJoinStockWords.Rates (seedWeight ordWeight)
open EarlyJoinThreeLedger (debit rate tail)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D} {H:Jet}
variable {m r:JointLedger.Book} (P:Pair F Crt H m r) {G₀ G₁:Pade.Row SeedField} (A:Native G₀) (B:Native G₁)
variable {all onEq offEq:Equation} (C:EarlyJoinPairedComparison.Base P B all onEq offEq)

theorem charge {d uCap capV capX:ℕ} (gp:G₀.primitive) (original:A.poly=H) (nonlinear:2≤G₀.graphDegree) (up:0<uCap)
    (width:∀j i,((A.poly.coeff j).coeff i).totalDegree≤uCap) (pr:ProjectedProduct (P.main∪P.rescue) all)
    (small:all.natDegree<64) (sm:(2*all.natDegree-1)*m.seedMass<p) (sr:(2*all.natDegree-1)*r.seedMass<p)
    (hi:M.overhead.toNat≤2432) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p)
    (vc:K1_14_4.seedDegree C.main.onEq≤capV) (xc:KoalaRect.axisDegree C.main.onEq 1≤capX) :
    (Γ.card:ℤ)≤m.fee+r.fee+
      debit (rate C.three.off.natDegree*p) (rate C.main.onEq.natDegree) m.seedMass capV capX
        C.main.onEq.natDegree C.three.off.natDegree m.ordinateCredit m.seedCredit
        (tail C.main.onEq.natDegree) (tail C.three.off.natDegree)+
      EarlyJoinRescuePrice.ticket r C.three.rescue.natDegree (seedWeight d uCap) (ordWeight d (G₀.graphDegree-1)) := by
  classical
  let R:=C.three
  let S:=Γ\P.paid
  let ev (z:K):Equation→+*FX:=eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  have allRoot z (hz:z∈S):ev z all=0:=by
    rcases (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2 with ⟨_,q,hq,mark⟩|⟨_,_,q,hq,mark⟩
    · simpa [ev,jetAt] using mark (Polynomial.C all) (pr.vanishes q (mem_union_left _ hq))
    · simpa [ev,jetAt] using mark (Polynomial.C all) (pr.vanishes q (mem_union_right _ hq))
  obtain ⟨a,b,c,aSub,bSub,cSub,partition,ar,br,cr⟩:=EarlyJoinThreeOwners.labels R S ev allRoot
  have read z (f:Equation):ev z f=(f.map (graphEval (M.label z))).eval (atX (F.scalar z)):=by simp [ev,Polynomial.eval_map]
  have sub:c⊆EarlyJoinPairedMarks.rescueLabels P:=by
    intro z hz
    have cs:=cSub hz
    refine mem_filter.mpr ⟨cs,?_⟩
    rcases (P.cover z (mem_sdiff.mp cs).1).resolve_left (mem_sdiff.mp cs).2 with ⟨_,q,hq,on⟩|⟨root,_⟩
    · exact False.elim ((cr z hz).2 (by simpa [ev,jetAt] using on (Polynomial.C C.mainFull) (C.mainPr.vanishes hq)))
    · exact root
  let seed:=K1_14_4.seedDegree
  have mainSize:=JointProjection.measures C.mainPr P.aSrc P.mainActive P.mainOrigin
  have rescueSize:=JointProjection.measures C.rescuePr P.bSrc P.rescueActive P.rescueOrigin
  have widthM:seed C.main.onEq+seed R.off≤m.seedMass:=R.total_seed.le.trans (mainSize.2.trans P.boundsM)
  have widthR:seed R.rescue≤r.seedMass:=(JointProjection.remainder C.rescuePr R.rescue_dvd).2.trans (rescueSize.2.trans P.boundsR)
  have degrees:=R.total_grade
  have i:C.main.onEq.natDegree≤all.natDegree:=by omega
  have k:R.off.natDegree≤all.natDegree:=by omega
  have j:R.rescue.natDegree≤all.natDegree:=by omega
  have prA:=EarlyJoinThreeLedger.marked F (aSub.trans sdiff_subset) hi C.main.onProduct.primitive C.main.onProduct.separable (i.trans_lt small)
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 i) _) ((Nat.le_add_right ..).trans widthM)).trans_lt sm)
    (fun z hz=>(read z _).symm.trans (ar z hz))
  have prB:=EarlyJoinThreeLedger.marked F (bSub.trans sdiff_subset) hi R.off_primitive R.off_sep (k.trans_lt small)
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 k) _) ((Nat.le_add_left ..).trans widthM)).trans_lt sm)
    (fun z hz=>(read z _).symm.trans (br z hz))
  have axis:=NearBook.axis_total ((K1_14_4.seedDegree_le_iff C.main.onEq _).mp le_rfl) 1
  have primary:=EarlyJoinThreeLedger.price m.seedMass capV capX m.ordinateCredit m.seedCredit a.card b.card
    widthM vc axis xc prA.1 prA.2 prB.1
  have saved:=EarlyJoinRescuePrice.invoice P A gp original nonlinear up width phys dp gap tame hi sub R.rescue_primitive R.rescue_sep
    le_rfl (j.trans_lt small) widthR (((Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 j) _))).trans_lt sr)
    (fun z hz=>(read z _).symm.trans (cr z hz).1)
  have fdeg:C.main.onEq.natDegree+R.off.natDegree=C.mainFull.natDegree:=
    (natDegree_mul C.main.onProduct.primitive.ne_zero R.off_nonzero).symm.trans (congrArg Polynomial.natDegree R.main_eq).symm
  have cm:=JointProjection.credit C.mainPr P.aSrc P.mainActive P.mainOrigin P.wm fdeg.le R.total_seed.le
  have res:=JointProjection.credit C.rescuePr P.bSrc P.rescueActive P.rescueOrigin P.wr
    (natDegree_le_of_dvd R.rescue_dvd C.rescuePr.primitive.ne_zero) ((JointProjection.remainder C.rescuePr R.rescue_dvd).2)
  rw [←P.mainOrd,←P.mainSeed] at cm
  rw [←P.rescueOrd,←P.rescueSeed] at res
  have money:P.paid.card+m.ordinateCredit*(C.main.onEq.natDegree+R.off.natDegree)+
      m.seedCredit*(seed C.main.onEq+seed R.off)+r.ordinateCredit*R.rescue.natDegree+r.seedCredit*seed R.rescue≤m.fee+r.fee:=by
    dsimp only [seed]
    have base:=P.bill;omega
  have pay:(P.paid.card:ℤ)+m.ordinateCredit*((C.main.onEq.natDegree:ℤ)+R.off.natDegree)+
      m.seedCredit*((seed C.main.onEq:ℤ)+seed R.off)+r.ordinateCredit*(R.rescue.natDegree:ℤ)+r.seedCredit*(seed R.rescue:ℤ)≤m.fee+r.fee:=by exact_mod_cast money
  have cost: (c.card:ℤ)≤r.ordinateCredit*(R.rescue.natDegree:ℤ)+r.seedCredit*(seed R.rescue:ℤ)+
      EarlyJoinRescuePrice.ticket r R.rescue.natDegree (seedWeight d uCap) (ordWeight d (G₀.graphDegree-1)):=by exact_mod_cast saved
  have total:Γ.card≤a.card+b.card+c.card+P.paid.card:=by rw [partition];exact card_le_card_sdiff_add_card
  have totalZ:(Γ.card:ℤ)≤a.card+(b.card:ℤ)+c.card+P.paid.card:=by exact_mod_cast total
  dsimp only [seed,R] at primary pay cost ⊢
  linarith only [primary,pay,cost,totalZ]

end
end Research6969.EarlyJoinThreeInvoice
end Z6969Source1029

section Z6969Source1030
set_option autoImplicit true
namespace Research6969.EarlyJoinNormalGeometry
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface SeedField ProjectedProduct Parent)
open Lower6960
open Mid6971RescueGeometry (word)
open Research6966
open NearBook (owning outside)
open PadeNativeQuotient (Native)
open EarlyJoinHighPackets (State)
open EarlyJoinNormalPacket.NormalCatalogue (mainBook rescueBook seed)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

variable {i:Fin 18} (s:State i)
abbrev helper (s:State i):=PhysicalHelperTariff.graphOf s.H
abbrev nativeHelper (s:State i):Native (helper s):=PhysicalHelperTariff.realization s.prime s.slope
abbrev content (s:State i):=Checkpoint.EarlyJoinSpread.content (Checkpoint.EarlyJoinSpread.band s.f.natDegree)
abbrev allParents (s:State i):=s.pair.main∪s.pair.rescue
abbrev weight (s:State i):=RawPhysicalDegree.weight (131071-s.model.overhead.toNat)
  (131071-s.model.overhead.toNat-1) s.physical.raw

theorem helper_degree:(helper s).graphDegree=2:=by
  have a:=HelperWeightCap.native_degree (nativeHelper s) (PhysicalHelperTariff.primitive s.prime s.slope)
  have lim:jetDegree s.H≤2:=(K1_14_2_2_2_1.jetDegree_le ..).mpr fun j k nz=>(s.helperCaps j k nz).1
  exact a.symm.trans (Nat.le_antisymm lim s.nonlinear)

theorem helper_cap (j k:ℕ):(((nativeHelper s).poly.coeff j).coeff k).totalDegree≤seed i:=by
  change ((s.H.coeff j).coeff k).totalDegree≤seed i
  by_cases zero:(s.H.coeff j).coeff k=0
  · simp [zero]
  · exact (s.helperCaps j k zero).2.2

theorem base: s.graph.graphDegree*(131071-2411)-1≤weight s:=by
  have rp:=HelperWeightCap.weight_lower s.physical s.native.primitive.ne_zero (131071-s.model.overhead.toNat)
    (by have:=s.higher;omega)
  rw [HelperWeightCap.native_degree s.native s.gp,NativeGraphMarks.slope_degree s.native s.gp] at rp
  have mul:=Nat.mul_le_mul_right s.graph.graphDegree (Nat.sub_le_sub_left s.higher 131071)
  unfold weight;rw [Nat.mul_comm s.graph.graphDegree];omega

structure Geometry where
  onPoly:Equation
  offPoly:Equation
  onWitness:NativeWitnessBank.witnessed s.native (owning s.native.poly (allParents s)) onPoly
  offProduct:JointProjection.Product (outside s.native.poly (allParents s)) offPoly
  offCap:offPoly.natDegree≤content s-s.graph.graphDegree
  wholeGrade:s.f.natDegree≤onPoly.natDegree+offPoly.natDegree
  pairData:EarlyJoinPairedComparison.Base s.pair s.native s.f onPoly offPoly

theorem geometry:Nonempty (Geometry s):=by
  have upper (b:Fin 8):Checkpoint.EarlyJoinSpread.content b≤12:=by fin_cases b <;>decide
  have large:content s<s.f.natDegree:=(upper _).trans_lt ((by decide:12<22).trans_le s.high)
  have geom q (hq:q∈allParents s):Parent q:=(mem_union.mp hq).elim (fun m=>(s.pair.mainGeo q m).1) (fun m=>(s.pair.rescueGeo q m).1)
  obtain ⟨onEq,off,checked,z,deg,all⟩:=NearTerminal.partition geom s.product _ large s.native s.gp s.controls
  obtain ⟨data⟩:=EarlyJoinPairedComparison.base s.pair s.native s.product checked.1 z
  exact ⟨⟨_,_,checked,z,deg,all,data⟩⟩

structure Bounds where
  grade:ℕ
  seed:ℕ
  axis:ℕ

def limits (initial:EarlyJoinCaseBounds.Cap) (tests:List EarlyJoinMeasuredBound.Test) (rect:List EarlyJoinAxisTests.Test)
    (degree lo W:ℕ) (high:Option ℕ) (axisLo axisHi:ℕ):Bounds:=
  let c:=EarlyJoinCaseBounds.run degree lo W high tests initial
  let side:=EarlyJoinAxisTests.run degree lo axisLo axisHi W rect ⟨c.grade,c.seed⟩
  ⟨side.grade,c.seed,side.seed⟩

theorem measured (z:Geometry s) (tests:List EarlyJoinMeasuredBound.Test) (rect:List EarlyJoinAxisTests.Test)
    (upperGrade degree lo W axisLo axisHi:ℕ) (high:Option ℕ) (cap:s.f.natDegree≤upperGrade)
    (deg:s.graph.graphDegree=degree) (tl:lo≤seedDegree s.native.poly)
    (tu:∀v,high=some v→seedDegree s.native.poly≤v) (al:axisLo≤PadeNativeQuotient.axis s.native.poly 1)
    (au:PadeNativeQuotient.axis s.native.poly 1≤axisHi) (physical:W≤weight s):
    let bound:=limits ⟨upperGrade,(mainBook i).seedMass+(rescueBook i).seedMass⟩ tests rect degree lo W high axisLo axisHi
    z.onPoly.natDegree≤bound.grade ∧ K1_14_4.seedDegree z.onPoly≤bound.seed ∧ KoalaRect.axisDegree z.onPoly 1≤bound.axis:=by
  let set:=owning s.native.poly (allParents s)
  have ge q (hq:q∈set):Parent q:=(mem_union.mp (mem_filter.mp hq).1).elim (fun m=>(s.pair.mainGeo q m).1) (fun m=>(s.pair.rescueGeo q m).1)
  have pass q (hq:q∈set):TerminalBanks.Pass s.crt (word s.model) 179720 SpreadCatalogue.shape q:=
    (mem_union.mp (mem_filter.mp hq).1).elim (fun m=>(s.pair.mainGeo q m).2.1) (fun m=>(s.pair.rescueGeo q m).2.1)
  have gCap:=(NearTerminal.subset_degree (show set⊆allParents s from filter_subset ..) z.onWitness.1 s.product).trans cap
  obtain ⟨view⟩:=EarlyJoinUnionPartition.data s.pair s.native z.onWitness.1 z.offProduct z.offCap
  have l:=K1_14_2_2.mass_mono (show NearBook.ownerSources s.native.poly s.pair.aSrc⊆s.pair.aSrc from filter_subset ..) 1
  have r:=K1_14_2_2.mass_mono (show NearBook.ownerSources s.native.poly s.pair.bSrc⊆s.pair.bSrc from filter_subset ..) 1
  have seedCap:=view.onSeed.trans (Nat.add_le_add (l.trans s.pair.boundsM) (r.trans s.pair.boundsR))
  let c:=EarlyJoinCaseBounds.run degree lo W high tests ⟨upperGrade,(mainBook i).seedMass+(rescueBook i).seedMass⟩
  have tc:=EarlyJoinCaseBounds.sound tests s.crt (word s.model) s.lower s.higher ge pass s.native s.gp deg z.onWitness tl tu
    s.physical physical ⟨upperGrade,(mainBook i).seedMass+(rescueBook i).seedMass⟩ gCap seedCap
  have aCap:= (NearBook.axis_total ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) 1).trans tc.2
  have ac:=EarlyJoinAxisTests.sound rect s.crt (word s.model) s.lower s.higher ge pass s.native s.gp z.onWitness deg tl al au
    s.physical physical (⟨c.grade,c.seed⟩:EarlyJoinCaseBounds.Cap) tc.1 aCap
  exact ⟨ac.1,tc.2,ac.2⟩

end
end Research6969.EarlyJoinNormalGeometry
end Z6969Source1030

section Z6969Source1031
set_option autoImplicit true
namespace Research6969.EarlyJoinNormalRoute
noncomputable section
open K1 (K I p)
open K1_14 (Equation)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (SeedField)
open Lower6960
open Mid6971RescueGeometry (word)
open Research6966
open EarlyJoinHighPackets (State)
open EarlyJoinNormalPacket.NormalCatalogue (mainBook rescueBook savedMainGrade savedRescueGrade seed)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
abbrev Region:=EarlyJoinOrdinaryRoute.Region
def Applies {i} (s:State i) (r:Region):Prop:=
  r.gradeLo≤s.f.natDegree ∧ s.f.natDegree≤r.gradeHi ∧ EarlyJoinNormalGeometry.content s=r.content ∧
  s.graph.graphDegree=r.graph ∧ r.lowSeed≤seedDegree s.native.poly ∧ ∀v,r.highSeed=some v→seedDegree s.native.poly≤v
abbrev Done (i:Fin 18) (r:Region):Prop:=∀s:State i,Applies s r→s.labels.card≤EarlyJoinCertifiedCell.target
def region (b:EarlyJoinCertifiedCell.Row):Region:=⟨b.minGrade,b.maxGrade,b.content,b.graph,b.lowSeed,b.highSeed⟩

theorem entire {i} (b:EarlyJoinCertifiedCell.Row) (checked:b.check (mainBook i) (rescueBook i)):Done i (region b):=by
  intro s eligible
  obtain ⟨lo,hi,c,a,sd,su⟩:=eligible
  change EarlyJoinNormalGeometry.content s=b.content at c
  exact b.proves checked s.pair s.lower s.higher s.product lo hi s.native s.gp a (by rw [←c];exact s.controls) sd su

theorem small {i} (r:Region) (maxGrade:ℕ) (limit:r.gradeHi≤maxGrade) (feasible:maxGrade<64)
    (safeM:(2*maxGrade-1)*(mainBook i).seedMass<p) (safeR:(2*maxGrade-1)*(rescueBook i).seedMass<p)
    (table:∀a b:Fin (maxGrade+1),a.val+b.val≤maxGrade→JointLedger.Pass (mainBook i) (rescueBook i)
      (Checkpoint.MidJoinStockWords.Rates.seedWeight 133482 (seed i)) (Checkpoint.MidJoinStockWords.Rates.ordWeight 133482 1) EarlyJoinCertifiedCell.target a.val b.val):Done i r:=by
  intro s h
  let N:=EarlyJoinNormalGeometry.nativeHelper s
  have gp:=PhysicalHelperTariff.primitive s.prime s.slope
  have deg:=EarlyJoinNormalGeometry.helper_degree s
  have phys:131071+s.model.overhead≤(133482:ℤ):=by have hi:=s.higher;omega
  have sp:0<seed i:=by dsimp [seed];omega
  apply EarlyJoinSmall.bounded s.F (s.higher.trans (by decide)) s.pair.paid s.pair.main s.pair.rescue
    (fun q h=>(s.pair.mainGeo q h).1) (fun q h=>(s.pair.rescueGeo q h).1) s.pair.aSrc s.pair.bSrc s.pair.mainActive
    s.pair.rescueActive s.pair.mainOrigin s.pair.rescueOrigin (mainBook i) (rescueBook i) s.pair.wm s.pair.wr
    s.pair.mainOrd s.pair.mainSeed s.pair.rescueOrd s.pair.rescueSeed s.pair.bill s.pair.boundsM s.pair.boundsR N gp deg.ge
    sp (by decide:0<133482) phys (by decide:133482<179720) (by decide:133482<p) (EarlyJoinNormalGeometry.helper_cap s) _ (maxDegree:=maxGrade) feasible (h:=s.f) (Or.inl s.product)
    (h.2.1.trans limit) safeM safeR (by simpa only [deg,show 2-1=1 by decide] using table)
  intro z hz
  rcases s.pair.cover z hz with taken|⟨_,atQ⟩|⟨root,reg,atQ⟩
  · exact Or.inl taken
  · exact Or.inr (Or.inl atQ)
  · exact Or.inr (Or.inr ⟨EarlyJoinRescue.graph_law s.slope root,reg,atQ⟩)

theorem power {i} (r:Region) (wt:ℕ) {ends:List ℕ} (floor:wt≤r.graph*(131071-2411)-1)
    (cert:Checkpoint.MidJoinStockWindow.Cover (Checkpoint.EarlyJoinPower.PowerExclusion.Positive (Checkpoint.EarlyJoinPower.PowerSheets.entry r.gradeLo r.graph (r.content-r.graph)
      r.lowSeed wt)) 2411 2334 ends)
    (pos:0<r.gradeLo) (many:2*r.graph-1<r.gradeLo-(r.content-r.graph)) (fits:r.graph≤r.content):Done i r:=by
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
  have pass q (hq:q∈s.pair.main∪s.pair.rescue):TerminalBanks.Pass s.crt (word s.model) 179720 SpreadCatalogue.shape q:=
    (Finset.mem_union.mp hq).elim (fun a=>(s.pair.mainGeo q a).2.1) (fun a=>(s.pair.rescueGeo q a).2.1)
  have eq:r.content-r.graph+r.graph=EarlyJoinNormalGeometry.content s:=(Nat.sub_add_cancel fits).trans ct.symm
  exact (Checkpoint.EarlyJoinPower.PowerSheets.prohibit_on cert (by decide) (by decide) pos many s.crt (word s.model) s.lower s.higher _ nonempty geo pass s.product lo
    s.native s.gp a s.physical (floor.trans (a ▸ EarlyJoinNormalGeometry.base s)) seed (by rw [eq];exact s.controls)).elim

theorem splitSeed {i e top c a lo hi} (cut:ℕ)
    (left:Done i ⟨e,top,c,a,lo,some cut⟩)
    (right:Done i ⟨e,top,c,a,cut+1,some hi⟩):
    Done i ⟨e,top,c,a,lo,some hi⟩:=by
  intro s hs
  obtain ⟨l,t,ct,ag,sl,sh⟩:=hs
  by_cases below:seedDegree s.native.poly≤cut
  · exact left s ⟨l,t,ct,ag,sl,fun v eq=>by
      have same:cut=v:=Option.some.inj eq
      simpa [←same] using below⟩
  · exact right s ⟨l,t,ct,ag,by change cut+1≤_;omega,sh⟩

def Tail (i:Fin 18) (e top c a lo:ℕ):Prop:=Done i ⟨e,top,c,a,lo,none⟩
theorem join {i e top c a lo hi} (left:Done i ⟨e,top,c,a,lo,some hi⟩)
    (tail:Tail i e top c a (hi+1)):Tail i e top c a lo:=by
  intro s h
  obtain ⟨l,t,ct,ag,seed,_⟩:=h
  by_cases before:seedDegree s.native.poly≤hi
  · exact left s ⟨l,t,ct,ag,seed,fun v eq=>by have same:hi=v:=Option.some.inj eq;simpa [←same] using before⟩
  · exact tail s ⟨l,t,ct,ag,by change hi+1≤seedDegree s.native.poly;omega,by simp⟩

end
end Research6969.EarlyJoinNormalRoute
end Z6969Source1031

end Merged_CP_EarlyJoinPairComparison

-- merge9 module CP_EarlyJoinPairRules
section Merged_CP_EarlyJoinPairRules

set_option Elab.async false

namespace Checkpoint.EarlyJoinRect
theorem axis_seed (P : K1_14.Jet) (z : Fin 2) :
    Research6966.PadeNativeQuotient.axis P z ≤ K1_14_2_2_2_1.seedDegree P :=
  (Research6966.PadeNativeQuotient.axis_le ..).mpr (fun j i =>
    (MvPolynomial.degreeOf_le_totalDegree ..).trans
      ((K1_14_2_2_2_1.seedDegree_le P _).mp le_rfl j i))
end Checkpoint.EarlyJoinRect

section Z6969Source2543
set_option autoImplicit true
namespace Research6969.EarlyJoinRectangularDegree
noncomputable section
open MvPolynomial Finset Filter Module Checkpoint.MidJoinStockWords.BoxEmbedding
open scoped BigOperators Classical

def mixed (v w:Fin 3→ℕ) := v 0*w 1*w 2+v 1*w 0*w 2+v 2*w 0*w 1

private theorem loss (x y z a b c:ℕ) (ha:a≤x) (hb:b≤y) (hc:c≤z) :
    x*y*z ≤ (x-a)*(y-b)*(z-c) + (a*y*z+b*x*z+c*x*y) := by
  obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le ha
  obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le hb
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le hc
  simp only [Nat.add_sub_cancel_left]
  nlinarith only [Nat.zero_le (a*b*c),Nat.zero_le (a*b*z),Nat.zero_le (a*c*y),Nat.zero_le (b*c*x)]

/-- The exact three-axis leading coefficient, also for a reducible
hypersurface and in positive characteristic. -/
theorem hypersurface {F:Type*} [Field F] (H:MvPolynomial (Fin 3) F) (hn:H≠0)
    (v w:Fin 3→ℕ) (hw:∀ i,0<w i) (hv:∀ i,H.degreeOf i≤v i) :
    affineDegree ((Ideal.span {H}).comap (monomialMap F (exps w))) ≤ ((2*mixed v w:ℕ):ℚ) := by
  let J:Ideal (MvPolynomial (Fin 3) F):=Ideal.span {H}
  let K:=J.comap (monomialMap F (exps w))
  by_cases ht:J=⊤
  · change affineDegree (J.comap _)≤_
    rw [ht,Ideal.comap_top,affineDegree_top]
    positivity
  have dims : (affineHilbertPolynomial K).natDegree=2 := by
    have hbase:=natDegree_affineHilbertPolynomial_span_singleton_add_one hn ht
    have dim:=natDegree_affineHilbertPolynomial_comap_of_surjective
      (monomialMap F (exps w)) (monomialMap_surjective (R:=F) (singles hw)) J
    simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at hbase
    exact dim.trans (by change _=2;change (affineHilbertPolynomial J).natDegree+1=3 at hbase;omega)
  let c₁:ℕ:=v 0*(w 1+w 2)+v 1*(w 0+w 2)+v 2*(w 0+w 1)
  let c₀:ℕ:=v 0+v 1+v 2
  let P:Polynomial ℚ:=Polynomial.monomial 2 (mixed v w:ℚ)+Polynomial.monomial 1 (c₁:ℚ)+Polynomial.C (c₀:ℚ)
  have pd:P.natDegree≤2:=by dsimp [P];compute_degree
  have coeff:P.coeff 2=(mixed v w:ℕ):=by simp [P]
  have result:=affineDegree_le_of_eventually_affineHilbertFunction_le dims pd (R:=P) (by
    filter_upwards [eventually_ge_atTop (v 0+v 1+v 2)] with N hN
    let cap:=fun j=>w j*N
    have room (j):v j≤cap j:=by
      apply le_trans _ (Nat.le_mul_of_pos_left N (hw j))
      fin_cases j <;> dsimp <;> omega
    have ranked:=hilbert_le J w N
    have diff:=box_difference H hn v cap hv room
    have budget:=loss (cap 0+1) (cap 1+1) (cap 2+1) (v 0) (v 1) (v 2)
      ((room 0).trans (Nat.le_succ _)) ((room 1).trans (Nat.le_succ _)) ((room 2).trans (Nat.le_succ _))
    have reset (i):cap i+1-v i=cap i-v i+1 := by have:=room i;omega
    simp only [Fin.prod_univ_three] at diff
    simp only [reset] at budget
    change affineHilbertFunction K N≤_ at ranked
    change finrank F (imageRect J cap)+_≤_ at diff
    have size:affineHilbertFunction K N≤
        v 0*(cap 1+1)*(cap 2+1)+v 1*(cap 0+1)*(cap 2+1)+v 2*(cap 0+1)*(cap 1+1) := by
      change _≤finrank F (imageRect J cap) at ranked
      omega
    apply (show (affineHilbertFunction K N:ℚ)≤
      ((v 0*(cap 1+1)*(cap 2+1)+v 1*(cap 0+1)*(cap 2+1)+v 2*(cap 0+1)*(cap 1+1):ℕ):ℚ)
      from Nat.cast_le.mpr size).trans_eq
    simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C]
    dsimp [cap,c₁,c₀,mixed]
    push_cast <;> ring)
  rw [coeff] at result
  simpa [Nat.factorial] using result

end
end Research6969.EarlyJoinRectangularDegree
end Z6969Source2543

section Z6969Source2544
set_option autoImplicit true
namespace Research6969.EarlyJoinRectangularRows
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open Research6966
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open MvPolynomial Finset
open scoped Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000

def sides (r:ℕ) (u:Fin 2→ℕ) : Fin 3→ℕ:=Fin.cons (α:=fun _:Fin 3=>ℕ) r u
def point (z:Fin 2→FX) (y:FX) : Fin 3→FX:=Fin.cons (α:=fun _:Fin 3=>FX) y z

theorem exists_cut (sites:Finset I) (recv:I→K) (d t:ℕ) (short:d≤sites.card+t)
    (tame:t<p) {r:ℕ} (rp:1≤r) (u:Fin 2→ℕ) (A B:Eqn (Fin 2) FX)
    (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:∀ j,cap (Pi.single j 1) (u j) A) (bz:∀ j,cap (Pi.single j 1) (u j) B) (i:I) :
    ∃ cut:MvPolynomial (Checkpoint.MidJoinStockWords.BoxEmbedding.exps (sides r u)) FX, cut.totalDegree≤max 1 (2*t) ∧
      ∀ (z:Fin 2→FX) (S:Polynomial K), (∀ j,Differential.deriv (z j)=0) → S.natDegree≤d →
        (∀ k∈sites,S.eval (node k)=recv k) →
        evaluate z (atX S) A * atX S.derivative = evaluate z (atX S) B →
        evaluate z (atX S) A ≠ 0 →
        (aeval (monomialPoint (Checkpoint.MidJoinStockWords.BoxEmbedding.exps (sides r u)) (point z (atX S))) cut=0 ↔
          S.eval (node i)=recv i) := by
  obtain ⟨Q,degree,axes,detect⟩:=ShortenedOdeRows.exists_test sites recv d t short tame rp A B ay byDeg i
  have sizes:=OdeSurfaceBridge.degrees Q ((2*t-1)*r+1) (fun j=>(2*t-1)*u j) degree
    (fun j=>axes _ _ (az j) (bz j))
  have bounds (k:Fin 3) : (OdeSurfaceBridge.coordinates Q).degreeOf k≤sides r u k*max 1 (2*t) := by
    apply (sizes k).trans
    refine Fin.cases ?_ (fun j=>?_) k
    · change (2*t-1)*r+1≤r*max 1 (2*t)
      cases t with
      | zero=>simpa using rp
      | succ n=>
        rw [max_eq_right (by omega:1≤2*(n+1)),Nat.mul_comm r]
        calc _ ≤ (2*(n+1)-1)*r+r := by omega
          _ = (2*(n+1))*r := by
            rw [←Nat.succ_mul]
            exact congrArg (fun k=>k*r) (by omega)
    · change (2*t-1)*u j≤u j*max 1 (2*t)
      exact (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (le_max_right 1 (2*t)))).trans_eq (Nat.mul_comm ..)
  obtain ⟨cut,bound,eq⟩:=Checkpoint.MidJoinStockWords.BoxEmbedding.exists_lift (sides r u) (max 1 (2*t)) (OdeSurfaceBridge.coordinates Q) bounds
  refine ⟨cut,bound,?_⟩
  intro z S fixed deg common law regular
  rw [aeval_monomialPoint,eq]
  change MvPolynomial.eval (point z (atX S)) (OdeSurfaceBridge.coordinates Q)=0 ↔ _
  rw [show MvPolynomial.eval (point z (atX S)) (OdeSurfaceBridge.coordinates Q)=evaluate z (atX S) Q
    from OdeSurfaceBridge.read Q z (atX S)]
  exact detect z S fixed deg common law regular

end
end Research6969.EarlyJoinRectangularRows
end Z6969Source2544

section Z6969Source2545
set_option autoImplicit true
namespace Research6969.EarlyJoinRectangularSurface
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open Research6966
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open Research6969.MarkedAdaptive (price)
open Research6969.EarlyJoinRectangularRows (sides point)
open MvPolynomial Finset
open scoped BigOperators Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

abbrev Coord (r:ℕ) (u:Fin 2→ℕ):=Checkpoint.MidJoinStockWords.BoxEmbedding.exps (sides r u)→FX

/-- Nonlinear marks with a different Taylor degree cap on each seed axis. -/
theorem count {r d agreement g:ℕ} (u v:Fin 2→ℕ) (rp:1≤r) (up:∀ i,0<u i)
    (dp:0<d) (gap:d<agreement) (possible:agreement≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:∀ j,cap (Pi.single j 1) (u j) A) (bz:∀ j,cap (Pi.single j 1) (u j) B)
    (hn:H≠0) (hy:H.natDegree≤g) (hz:∀ j,cap (Pi.single j 1) (v j) H)
    (W:Finset (Coord r u)) (words:Coord r u→Polynomial K)
    (params:Coord r u→Fin 2→FX) (received:I→K)
    (original:∀ x∈W,x=monomialPoint (Checkpoint.MidJoinStockWords.BoxEmbedding.exps (sides r u))
      (point (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (surface:∀ x∈W,evaluate (params x) (atX (words x)) H=0)
    (enough:∀ x∈W,agreement≤(univ.filter (fun i=> (words x).eval (node i)=received i)).card) :
    (W.card:ℚ)≤((2*EarlyJoinRectangularDegree.mixed (sides g v) (sides r u):ℕ):ℚ)*
      price (Fintype.card I) d agreement^2 := by
  classical
  let w:=sides r u
  have hp:∀ j,0<w j:=Fin.cases rp up
  let topo:=monomialMap FX (Checkpoint.MidJoinStockWords.BoxEmbedding.exps w)
  let h:=OdeSurfaceBridge.coordinates H
  have hbound:=OdeSurfaceBridge.degrees H g v hy hz
  have nz:h≠0:=(map_ne_zero_iff _ (MvPolynomial.finSuccEquiv FX 2).symm.injective).mpr hn
  have tests:AdaptiveIncidence.Tests (ι:=I) W (price (Fintype.card I) d agreement) := by
    apply MarkedAdaptive.supplies_from_nodes dp gap W words received distinct degree enough
    intro sites t short td i
    obtain ⟨cut,bound,detect⟩:=EarlyJoinRectangularRows.exists_cut sites received d t short (td.trans_lt tame)
      rp u A B ay byDeg az bz i
    refine ⟨cut,bound,?_⟩
    intro x hx common
    have eq:=detect (params x) (words x) (fixed x hx) (degree x hx) common (law x hx) (regular x hx)
    rwa [←original x hx] at eq
  have one:1≤price (Fintype.card I) d agreement:=by
    rw [price,le_div_iff₀ (by exact_mod_cast dp.trans gap : (0:ℚ)<agreement),one_mul]
    exact_mod_cast (show agreement≤2*Fintype.card I*d from
      possible.trans ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans (Nat.le_mul_of_pos_right _ dp)))
  apply Checkpoint.MidJoinStockWords.EmbeddedCount.hypersurface topo (monomialMap_surjective (Checkpoint.MidJoinStockWords.BoxEmbedding.singles hp)) h nz
    (by simp : Nat.card (Fin 3)=2+1) (EarlyJoinRectangularDegree.hypersurface h nz _ w hp hbound) one W tests
  intro x hx f hf
  rw [original x hx,aeval_monomialPoint]
  have hzero:MvPolynomial.aeval (point (params x) (atX (words x))) h=0:=
    (OdeSurfaceBridge.read H ..).trans (surface x hx)
  have ideal:(Ideal.span {h})≤RingHom.ker (MvPolynomial.aeval (point (params x) (atX (words x)))) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hzero)
  exact RingHom.mem_ker.mp (ideal hf)

end
end Research6969.EarlyJoinRectangularSurface
end Z6969Source2545

section Z6969Source2546
set_option autoImplicit true
namespace Research6969.EarlyJoinRectNative
noncomputable section
open K1 (I K p)
open K1_14 (FX atX)
open Research6966
open NonlinearMarkRows (evaluate Eqn)
open NonlinearMarkDegrees (cap)
open NativeSurfaceCount (label)
open EarlyJoinRectangularRows (sides point)
open MvPolynomial Finset
open scoped Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

/-- Regular marked words counted with separate positive bounds on the
two seed coordinates, for an arbitrary genuine retained equation. -/
theorem regular {u₀ del} {M:P1.ModelAt 33775 u₀ del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ) (sub:T⊆Γ)
    {r g d:ℕ} (U V:Fin 2→ℕ) (rp:0<r) (up:∀i,0<U i) (dp:0<d) (gap:d<179720) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:∀j i,(A.coeff i).degreeOf j≤U j) (bz:∀j i,(B.coeff i).degreeOf j≤U j)
    (hn:H≠0) (hy:H.natDegree≤g) (hz:∀j i,(H.coeff i).degreeOf j≤V j)
    (degree:∀z∈T,(F.scalar z).natDegree≤d)
    (laws:∀z∈T,let ev:=evaluate (label (M.label z)) (atX (F.scalar z))
      (ev A*atX (F.scalar z).derivative=ev B) ∧ ev A≠0 ∧ ev H=0) :
    (T.card:ℚ)≤((2*EarlyJoinRectangularDegree.mixed (sides g V) (sides r U):ℕ):ℚ)*
      MarkedAdaptive.price (Fintype.card I) d 179720^2 := by
  classical
  let encode (z:K):EarlyJoinRectangularSurface.Coord r U:=monomialPoint (Checkpoint.MidJoinStockWords.BoxEmbedding.exps (sides r U))
    (point (label (M.label z)) (atX (F.scalar z)))
  have positive (j):0<sides r U j:=Fin.cases rp up j
  have inj:Set.InjOn encode (T:Set K):=by
    intro x hx y hy same
    have eq:=monomialPoint_injective (Checkpoint.MidJoinStockWords.BoxEmbedding.singles positive) (show encode x=encode y from same)
    exact F.distinct (sub hx) (sub hy) (K1_14_3.scalar_atX_injective (congrFun eq 0))
  let S:=T.image encode
  let back (x:EarlyJoinRectangularSurface.Coord r U):K:=if h:x∈S then Classical.choose (mem_image.mp h) else 0
  have belongs (x) (hx:x∈S):back x∈T ∧ encode (back x)=x:=by
    dsimp [back];rw [dite_eq_left hx];exact Classical.choose_spec (mem_image.mp hx)
  have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
  have count:=EarlyJoinRectangularSurface.count U V rp up dp gap fit tame A B H ay byDeg
    (fun j=>(OdeSurfaceBridge.axis_cap ..).mpr (az j)) (fun j=>(OdeSurfaceBridge.axis_cap ..).mpr (bz j))
    hn hy (fun j=>(OdeSurfaceBridge.axis_cap ..).mpr (hz j)) S (fun x=>F.scalar (back x))
    (fun x=>label (M.label (back x))) M.word (fun _ hx=>(belongs _ hx).2.symm) (by
      intro x hx y hy eq
      have same:=F.distinct (sub (belongs _ hx).1) (sub (belongs _ hy).1) eq
      exact (belongs _ hx).2.symm.trans ((congrArg encode same).trans (belongs _ hy).2))
    (fun _ hx=>degree _ (belongs _ hx).1) (fun _ _=>NativeSurfaceCount.label_fixed _)
    (fun _ hx=>(laws _ (belongs _ hx).1).1) (fun _ hx=>(laws _ (belongs _ hx).1).2.1)
    (fun _ hx=>(laws _ (belongs _ hx).1).2.2) (by
      intro x hx
      let m:=F.mark _ (sub (belongs x hx).1)
      refine m.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,m.scalar_hits i hi⟩)
  rwa [show S.card=T.card from card_image_of_injOn inj] at count

/-- Comparison with the integer ledger when the second Taylor seed is
absent. A genuine dependence of the retained equation on that seed pays
the entire plane charge with its positive degree in the missing axis. -/
theorem one_axis_price {t r u g v x y:ℕ} {R:ℚ} (zero:Prop) [Decidable zero] (nn:0≤R)
    (count:(t:ℚ) ≤ (if zero then ((g*u+r*v:ℕ):ℚ)*R else ((2*r*u:ℕ):ℚ)*R^2))
    (absent:¬zero→0<x) (bPrice yPrice:ℕ) (bs:R*u≤(bPrice:ℚ)) (ys:R*r≤(yPrice:ℚ)) (pad:0<y) :
    t≤2*g*bPrice*y+2*yPrice*(v*y+x*bPrice) := by
  have fromQ (h:(t:ℚ)≤((2*g*bPrice*y+2*yPrice*(v*y+x*bPrice):ℕ):ℚ)) :
      t≤2*g*bPrice*y+2*yPrice*(v*y+x*bPrice):=by exact_mod_cast h
  apply fromQ
  push_cast
  by_cases yes:zero
  · rw [ite_eq_left yes] at count
    have gb:=mul_le_mul_of_nonneg_left bs (Nat.cast_nonneg g: (0:ℚ)≤g)
    have vr:=mul_le_mul_of_nonneg_left ys (Nat.cast_nonneg v: (0:ℚ)≤v)
    have gn:g*bPrice≤2*g*bPrice*y:=by
      have b:g*bPrice≤(g*bPrice)*2:=Nat.le_mul_of_pos_right _ (by decide)
      calc _≤(g*bPrice)*2:=b
           _≤((g*bPrice)*2)*y:=Nat.le_mul_of_pos_right _ pad
           _=_:=by ring
    have vn:v*yPrice≤2*yPrice*(v*y+x*bPrice):=by
      have h:v≤v*y+x*bPrice := (Nat.le_mul_of_pos_right _ pad).trans (Nat.le_add_right ..)
      calc _=yPrice*v:=Nat.mul_comm ..
           _≤yPrice*(v*y+x*bPrice):=Nat.mul_le_mul_left _ h
           _≤2*yPrice*(v*y+x*bPrice):=Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
    have gnq:(g:ℚ)*bPrice≤2*g*bPrice*y:=by exact_mod_cast gn
    have vnq:(v:ℚ)*yPrice≤2*yPrice*(v*y+x*bPrice):=by exact_mod_cast vn
    push_cast at count
    linarith only [count,gb,vr,gnq,vnq]
  · rw [ite_eq_right yes] at count
    have prod:=mul_le_mul bs ys (mul_nonneg nn (Nat.cast_nonneg _)) (Nat.cast_nonneg bPrice)
    have q:2*yPrice*bPrice≤2*yPrice*(v*y+x*bPrice):=Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (absent yes)).trans (Nat.le_add_left ..))
    have qq:(2:ℚ)*yPrice*bPrice≤2*yPrice*(v*y+x*bPrice):=by exact_mod_cast q
    push_cast at count
    nlinarith only [count,prod,qq,show (0:ℚ)≤2*g*bPrice*y by positivity]

end
end Research6969.EarlyJoinRectNative
end Z6969Source2546

section Z6969Source2547
set_option autoImplicit true
namespace Research6969.EarlyJoinRectWordPrice
noncomputable section
open K1 (K I p)
open K1_14 (Equation FX atX)
open K1_14_3 (SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open Checkpoint.MidJoinStockWords.Rates (seedWeight ordWeight)
open Finset Polynomial
open scoped Classical Differential
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem ceil_sides (d u r:ℕ):
    MarkedAdaptive.price (Fintype.card I) d 179720*u≤(seedWeight d u:ℚ) ∧
    MarkedAdaptive.price (Fintype.card I) d 179720*r≤(ordWeight d r:ℚ):=by
  let R:=MarkedAdaptive.price (Fintype.card I) d 179720
  have x:=Nat.le_ceil (R*u)
  let ext:ℚ:=((Fintype.card I-d:ℕ):ℚ)/(179720-d:ℕ)
  have t:=Nat.le_ceil (R*r+ext)
  have en:0≤ext:=by dsimp [ext];positivity
  constructor
  · change R*u≤((⌈R*u⌉₊+4:ℕ):ℚ);push_cast;linarith
  · change R*r≤((⌈R*r+ext⌉₊+4:ℕ):ℚ);push_cast;linarith

private theorem round_area {t d r u s g v x:ℕ}
    (cost:(t:ℚ)≤((2*(g*u*s+v*r*s+x*r*u):ℕ):ℚ)*MarkedAdaptive.price (Fintype.card I) d 179720^2):
    t≤2*g*seedWeight d u*seedWeight d s+2*ordWeight d r*(v*seedWeight d s+x*seedWeight d u):=by
  let R:=MarkedAdaptive.price (Fintype.card I) d 179720
  have rn:0≤R:=by dsimp [R,MarkedAdaptive.price];positivity
  have ⟨ub,rb⟩:=ceil_sides d u r
  have sb:=(ceil_sides d s r).1
  change R*u≤_ at ub
  change R*r≤_ at rb
  change R*s≤_ at sb
  have xy:=mul_le_mul ub sb (by positivity) (Nat.cast_nonneg _)
  have ry:=mul_le_mul rb sb (by positivity) (Nat.cast_nonneg _)
  have rx:=mul_le_mul rb ub (by positivity) (Nat.cast_nonneg _)
  have x1:=mul_le_mul_of_nonneg_left xy (Nat.cast_nonneg g : (0:ℚ)≤g)
  have x2:=mul_le_mul_of_nonneg_left ry (Nat.cast_nonneg v : (0:ℚ)≤v)
  have x3:=mul_le_mul_of_nonneg_left rx (Nat.cast_nonneg x : (0:ℚ)≤x)
  push_cast at cost
  change (t:ℚ)≤2*(g*u*s+v*r*s+x*r*u)*R^2 at cost
  have upper:(t:ℚ)≤2*g*(seedWeight d u:ℚ)*seedWeight d s+2*(ordWeight d r:ℚ)*(v*(seedWeight d s:ℚ)+x*(seedWeight d u:ℚ)):=by
    linarith only [cost,x1,x2,x3]
  exact_mod_cast upper

theorem price {u₀ del} {M:P1.ModelAt 33775 u₀ del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    {d u s:ℕ} (char:(2*G.graphDegree-1)*u<p)
    (total:∀j i,((N.poly.coeff j).coeff i).totalDegree≤u)
    (one:∀j i,((N.poly.coeff j).coeff i).degreeOf 1≤s)
    (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p)
    {H:Equation} (hn:H≠0) (laws:∀z∈T,Checkpoint.MidJoinStockWords.WordRates.law F N z) (surf:∀z∈T,Checkpoint.MidJoinStockWords.WordRates.ev F z H=0):
    T.card≤(2*G.graphDegree-1)*((p+1)*u)+2*H.natDegree*seedWeight d u*seedWeight d s+
      2*ordWeight d (G.graphDegree-1)*(K1_14_4.seedDegree H*seedWeight d s+KoalaRect.axisDegree H 1*seedWeight d u):=by
  classical
  let r:=G.graphDegree-1
  have rp:0<r:=by dsimp [r];omega
  have ref:0<seedWeight d s:=by unfold seedWeight;omega
  have rb:0<seedWeight d u:=by unfold seedWeight;omega
  have hc:=(K1_14_4.seedDegree_le_iff H _).mp le_rfl
  let V:=K1_14_4.seedDegree H
  let X₁:=KoalaRect.axisDegree H 1
  obtain ⟨S,part,good,fail⟩:=Checkpoint.MidJoinStockWords.WordRates.good F N gp total char laws
  have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
  have deg z (hz:z∈S):(F.scalar z).natDegree≤d:=by
    rcases (F.mark z (sub (part hz))).scalar_degree with zero|h
    · simp [zero]
    · change ((F.scalar z).natDegree:ℤ)≤131071+M.overhead at h;omega
  have enough:S.card≤2*H.natDegree*seedWeight d u*seedWeight d s+
      2*ordWeight d r*(V*seedWeight d s+X₁*seedWeight d u):=by
    by_cases uz:u=0
    · subst u
      by_cases vz:V=0
      · have raw:=Checkpoint.MidJoinStockWords.ZeroSeeds.roots F (part.trans sub) H hn (fun i=>Nat.eq_zero_of_le_zero ((hc i).trans_eq vz)) (fun z hz=>surf z (part hz))
        have first:H.natDegree≤2*H.natDegree*seedWeight d 0*seedWeight d s:=
          ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans (Nat.le_mul_of_pos_right _ rb)).trans (Nat.le_mul_of_pos_right _ ref)
        exact raw.trans (first.trans (Nat.le_add_right ..))
      · have raw:=Checkpoint.MidJoinStockWords.WordRates.constant_regular F N gp nonlinear total (part.trans sub) phys dp gap tame
          (fun z hz=>laws z (part hz)) good
        apply raw.trans
        apply (Nat.le_mul_of_pos_left (ordWeight d r) (by decide:0<2)).trans
        apply (Nat.le_mul_of_pos_right _ (show 0<V*seedWeight d s+X₁*seedWeight d 0 from
          (Nat.mul_pos (Nat.pos_of_ne_zero vz) ref).trans_le (Nat.le_add_right ..))).trans
        exact Nat.le_add_left .. 
    obtain ⟨ay,byDeg⟩:=NativeGraphMarks.equation_degrees N gp
    have ax j i:((N.poly.coeff j).coeff i).degreeOf 0≤u:=(MvPolynomial.degreeOf_le_totalDegree ..).trans (total j i)
    by_cases sz:s=0
    · have restrict (j:ℕ):Checkpoint.MidJoinStockWords.OneSeed.supportedOn 0 (N.poly.coeff j):=by
        intro i k ne
        have kk:k=1:=by fin_cases k <;>simp_all
        rw [kk];exact Nat.eq_zero_of_le_zero ((one j i).trans_eq sz)
      have restrictB:Checkpoint.MidJoinStockWords.OneSeed.supportedOn 0 (rhs N):=by intro i k nk;simpa [rhs,coeff_neg] using restrict 0 i k nk
      have c:=Checkpoint.MidJoinStockWords.OneSeed.native F (part.trans sub) 0 rp (Nat.pos_of_ne_zero uz) dp gap fit tame
        (den N) (rhs N) H ay (byDeg.trans (by dsimp [r];omega)) (restrict 1) restrictB
        (ax 1) (fun i=>by simpa [rhs,coeff_neg] using ax 0 i) hn le_rfl
        (fun i=>(MvPolynomial.degreeOf_le_totalDegree ..).trans (hc i)) deg
        (fun z hz=>laws z (part hz)) good (fun z hz=>surf z (part hz))
      have notzero (no:¬Checkpoint.MidJoinStockWords.OneSeed.supportedOn 0 H):0<X₁:=by
        by_contra! zero
        apply no
        intro i k ne
        have kk:k=1:=by fin_cases k <;>simp_all
        rw [kk]
        exact Nat.eq_zero_of_le_zero (((KoalaRect.axisDegree_le_iff H 1 X₁).mp le_rfl i).trans zero)
      have nn:0≤MarkedAdaptive.price (Fintype.card I) d 179720:=by unfold MarkedAdaptive.price;positivity
      exact EarlyJoinRectNative.one_axis_price (Checkpoint.MidJoinStockWords.OneSeed.supportedOn 0 H) nn c notzero _ _ (ceil_sides d u r).1 (ceil_sides d u r).2 ref
    let U:Fin 2→ℕ:=![u,s]
    let W:Fin 2→ℕ:=![V,X₁]
    have axis j i (k:Fin 2):((N.poly.coeff j).coeff i).degreeOf k≤U k:=by fin_cases k;exact ax j i;exact one j i
    have haxis (k:Fin 2) i:(H.coeff i).degreeOf k≤W k:=by
      fin_cases k
      · exact (MvPolynomial.degreeOf_le_totalDegree ..).trans (hc i)
      · exact (KoalaRect.axisDegree_le_iff H 1 X₁).mp le_rfl i
    have counted:=EarlyJoinRectNative.regular F (part.trans sub) U W rp (by intro k;fin_cases k;exact Nat.pos_of_ne_zero uz;exact Nat.pos_of_ne_zero sz)
      dp gap tame (den N) (rhs N) H ay (byDeg.trans (by dsimp [r];omega)) (fun k i=>axis 1 i k)
      (fun k i=>by simpa only [rhs,coeff_neg,MvPolynomial.degreeOf_neg] using axis 0 i k) hn le_rfl haxis deg
      (fun z hz=>⟨laws z (part hz),good z hz,surf z (part hz)⟩)
    exact round_area counted
  dsimp only [r,V,X₁] at enough
  omega

end
end Research6969.EarlyJoinRectWordPrice
end Z6969Source2547

section Z6969Source2548
set_option autoImplicit true
namespace Research6969.EarlyJoinPriceMethod
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L atX jetAt graphEval)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

inductive Mode where | marked | markedAxis | affine | surface | separate | ambient | node (fee:ℕ)
deriving DecidableEq
structure Rate where
  cash:ℕ
  y:ℕ
  seed:ℕ
  axis:ℕ
deriving DecidableEq

def rates (m:Mode) (d a u sideCap g allSeed:ℕ):Rate:=
  let b:=EarlyJoinHeightRates.side d u
  let x:=EarlyJoinHeightRates.side d sideCap
  let y:=EarlyJoinHeightRates.ordinate d (a-1)
  let bad:=(2*a-1)*((p+1)*u)
  match m with
  | .marked=>⟨EarlyJoinThreeLedger.tail g,0,EarlyJoinThreeLedger.rate g*p,0⟩
  | .markedAxis=>⟨EarlyJoinThreeLedger.tail g+EarlyJoinThreeLedger.rate g*allSeed,0,0,EarlyJoinThreeLedger.rate g*p⟩
  | .affine=>⟨EarlyJoinWholeAffine.fee d (max 1 u),0,0,0⟩
  | .surface=>⟨bad,b^2,2*b*y,0⟩
  | .separate=>⟨bad,2*b*x,2*y*x,2*y*b⟩
  | .ambient=>⟨bad+3*y*b^2,0,0,0⟩
  | .node fee=>⟨fee,0,0,0⟩

theorem rate_mono:Monotone EarlyJoinThreeLedger.rate:=by
  intro i j le
  by_cases zero:i=0
  · simp [zero,EarlyJoinThreeLedger.rate]
  · have jn:j≠0:=by omega
    simp only [EarlyJoinThreeLedger.rate,ite_eq_right zero,ite_eq_right jn]
    exact Nat.sub_le_sub_right (Nat.add_le_add (Near6969FactorPrice.rate_mono (max_le_max_left 3 le))
      (Nat.mul_le_mul_left 2 le)) _
theorem tail_mono:Monotone EarlyJoinThreeLedger.tail:=by
  intro i j le
  exact Nat.mul_le_mul (Nat.sub_le_sub_right (max_le_max_left 3 le) _) le

def Rate.pay (t:Rate) (f:Equation):ℕ:=
  t.cash+t.y*f.natDegree+t.seed*K1_14_4.seedDegree f+t.axis*KoalaRect.axisDegree f 1

/-- The native root tariff and both of its possible seed-width bounds. -/
theorem marked {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) (hi:M.overhead.toNat≤2432) {f:Equation} (prim:f.IsPrimitive)
    (sep:(f.map (algebraMap K1_14.Seeds SeedField)).Separable) {k cap:ℕ} (small:k<64) (grade:f.natDegree≤k)
    (mass:K1_14_4.seedDegree f≤cap) (safe:(2*k-1)*cap<p) (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (d a v side:ℕ):
    T.card≤(rates .marked d a v side k cap).pay f ∧ T.card≤(rates .markedAxis d a v side k cap).pay f := by
  have h:=EarlyJoinThreeLedger.marked F sub hi prim sep (grade.trans_lt small)
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 grade) _) mass).trans_lt safe) roots
  have coef:=rate_mono grade
  have tail:=tail_mono grade
  have density:=Nat.mul_le_mul_right p coef
  constructor
  · have cost:=h.1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ density) tail)
    simpa [rates,Rate.pay,Nat.add_comm, Nat.add_left_comm,Nat.add_assoc] using cost
  · have cost:=h.2.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul coef mass) (Nat.mul_le_mul_right _ density)) tail)
    simpa [rates,Rate.pay,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using cost

theorem nonlinear {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ) (sub:T⊆Γ)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (large:2≤G.graphDegree) {d v s:ℕ} (char:(2*G.graphDegree-1)*v<p)
    (top:∀j i,((N.poly.coeff j).coeff i).totalDegree≤v) (narrow:∀j i,((N.poly.coeff j).coeff i).degreeOf 1≤s)
    (ph:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p) {f:Equation} (fn:f≠0)
    (laws:∀z∈T,Checkpoint.MidJoinStockWords.WordRates.law F N z) (roots:∀ z∈T,Checkpoint.MidJoinStockWords.WordRates.ev F z f=0) (k cap:ℕ):
    T.card≤(rates .surface d G.graphDegree v s k cap).pay f ∧
    T.card≤(rates .separate d G.graphDegree v s k cap).pay f ∧
    T.card≤(rates .ambient d G.graphDegree v s k cap).pay f:=by
  have ord:=Checkpoint.MidJoinStockWords.WordRates.on_surface F N gp large top char sub ph dp gap tame fn laws roots
  have rect:=EarlyJoinRectWordPrice.price F sub N gp large char top narrow ph dp gap tame fn laws roots
  have direct:=Checkpoint.MidJoinStockWords.WordRates.ambient F N gp large top char sub ph dp gap tame laws
  rw [EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq d _ gap] at ord direct
  simp only [EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq d _ gap] at rect
  constructor
  · exact ord.trans_eq (by simp [rates,Rate.pay];ring)
  constructor
  · exact rect.trans_eq (by simp [rates,Rate.pay];ring)
  · simpa [rates,Rate.pay] using direct

end
end Research6969.EarlyJoinPriceMethod
end Z6969Source2548

section Z6969Source2549
set_option autoImplicit true
namespace Research6969.EarlyJoinDistinctCore
noncomputable section
open K1 (K p)
open K1_14 (Equation Jet)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField Surface)
open K1_14_2_2 (mass)
open Lower6960.Mid6971RescueGeometry (Model Family)
open Research6966
open PadeNativeQuotient (Native)
open EarlyJoinNormalPacket (Pair)
open EarlyJoinPairedMarks (mainLabels rescueLabels)
open JointLedger (Book)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D} {H:Jet}
variable {m r:Book} (P:Pair F Crt H m r) {G:Pade.Row SeedField} (B:Native G)
variable {f onEq offEq:Equation} (C:EarlyJoinPairedComparison.Base P B f onEq offEq)

theorem shared_invoice (extra:ℕ) {off low hi seedMax axisMax:ℕ} (high:M.overhead.toNat≤2432) (three:3≤P.mainGrade)
    (small:off<64) (safe:(2*off-1)*m.seedMass<p) (offCap:C.main.offEq.natDegree≤off)
    (lowG:low≤C.main.onEq.natDegree) (highG:C.main.onEq.natDegree≤hi)
    (maxSeed:K1_14_4.seedDegree C.main.onEq≤seedMax) (maxAxis:KoalaRect.axisDegree C.main.onEq 1≤axisMax)
    (K₀ coefficientY coefficientSeed coefficientAxis:ℤ) (positive:0≤coefficientAxis)
    (localFee:(C.main.onLabels.card:ℤ)+extra≤K₀+coefficientY*C.main.onEq.natDegree+
      coefficientSeed*K1_14_4.seedDegree C.main.onEq+coefficientAxis*KoalaRect.axisDegree C.main.onEq 1)
    (rcost:ℕ)
    (rescue:(rescueLabels P).card≤extra+r.ordinateCredit*C.rescueFull.natDegree+
      r.seedCredit*K1_14_4.seedDegree C.rescueFull+rcost):
    (Γ.card:ℤ)≤m.fee+r.fee+EarlyJoinGraphLedger.excess m P.mainGrade off low hi seedMax axisMax
        K₀ coefficientY coefficientSeed coefficientAxis+rcost := by
  obtain ⟨t,td,te,tv,tw,ta,n₀,n₁⟩:=EarlyJoinGraphLedger.inputs C.main (EarlyJoinPairedMarks.main_sub P) high m P.mainGrade off
    three P.aSrc P.mainActive P.mainOrigin P.mainDegreeCap P.boundsM offCap small safe 1
  let q:= { t with onMarks:=t.onMarks+extra }
  have step:=EarlyJoinGraphLedger.bound q low hi seedMax axisMax K₀ coefficientY coefficientSeed coefficientAxis
    (by simpa only [q,td,tv,ta,n₀,Nat.cast_add] using localFee) (td ▸ lowG) (td ▸ highG) (tv ▸ maxSeed) (ta ▸ maxAxis) positive
  dsimp only [q] at step
  rw [td,te,tv,tw,n₀,n₁,Nat.cast_add] at step
  have funding:=EarlyJoinPairedComparison.budgets P B C
  have funds:(P.paid.card:ℤ)+m.ordinateCredit*((C.main.onEq.natDegree:ℤ)+C.main.offEq.natDegree)+
      m.seedCredit*((K1_14_4.seedDegree C.main.onEq:ℤ)+K1_14_4.seedDegree C.main.offEq)+
      r.ordinateCredit*(C.rescueFull.natDegree:ℤ)+r.seedCredit*(K1_14_4.seedDegree C.rescueFull:ℤ)≤m.fee+r.fee:=by
    exact_mod_cast funding
  have part:=C.main.size
  have total:(Γ.card:ℤ)≤P.paid.card+((C.main.onLabels.card:ℤ)+C.main.offLabels.card)+(rescueLabels P).card:=by
    exact_mod_cast (part ▸ EarlyJoinPairedMarks.total P)
  have rp:((rescueLabels P).card:ℤ)≤extra+r.ordinateCredit*(C.rescueFull.natDegree:ℤ)+
      r.seedCredit*(K1_14_4.seedDegree C.rescueFull:ℤ)+rcost:=by exact_mod_cast rescue
  linarith only [step,funds,total,rp]

theorem invoice {off low hi seedMax axisMax:ℕ} (high:M.overhead.toNat≤2432) (three:3≤P.mainGrade)
    (small:off<64) (safe:(2*off-1)*m.seedMass<p) (offCap:C.main.offEq.natDegree≤off)
    (lowG:low≤C.main.onEq.natDegree) (highG:C.main.onEq.natDegree≤hi)
    (maxSeed:K1_14_4.seedDegree C.main.onEq≤seedMax) (maxAxis:KoalaRect.axisDegree C.main.onEq 1≤axisMax)
    (K₀ coefficientY coefficientSeed coefficientAxis:ℤ) (positive:0≤coefficientAxis)
    (localFee:(C.main.onLabels.card:ℤ)≤K₀+coefficientY*C.main.onEq.natDegree+
      coefficientSeed*K1_14_4.seedDegree C.main.onEq+coefficientAxis*KoalaRect.axisDegree C.main.onEq 1)
    (rcost:ℕ)
    (rescue:(rescueLabels P).card≤r.ordinateCredit*C.rescueFull.natDegree+
      r.seedCredit*K1_14_4.seedDegree C.rescueFull+rcost):
    (Γ.card:ℤ)≤m.fee+r.fee+EarlyJoinGraphLedger.excess m P.mainGrade off low hi seedMax axisMax
        K₀ coefficientY coefficientSeed coefficientAxis+rcost := by
  apply shared_invoice P B C 0 high three small safe offCap lowG highG maxSeed maxAxis
    K₀ coefficientY coefficientSeed coefficientAxis positive _ rcost _
  · simpa using localFee
  · simpa using rescue


end
end Research6969.EarlyJoinDistinctCore
end Z6969Source2549

section Z6969Source2550
set_option autoImplicit true
namespace Research6969.EarlyJoinPairCell
noncomputable section
open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet Equation FX L)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface SeedField ProjectedProduct)
open Lower6960.Mid6971RescueGeometry (word)
open Research6966
open EarlyJoinNormalPacket.NormalCatalogue (mainBook rescueBook savedMainGrade savedRescueGrade seed)
open EarlyJoinHighPackets (State)
open EarlyJoinNormalGeometry (Geometry helper nativeHelper)
open EarlyJoinPriceMethod (Mode Rate)
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 1900000

structure Row where
  lowerGrade:ℕ
  upperGrade:ℕ
  content:ℕ
  graph:ℕ
  seedLo:ℕ
  seedHi:Option ℕ
  axisLo:ℕ
  axisHi:Option ℕ
  wt:ℕ
  tests:List EarlyJoinMeasuredBound.Test
  rect:List EarlyJoinAxisTests.Test

def Row.off (b:Row):=b.content-b.graph
def Row.cross (b:Row):=2+b.graph-1
def Row.loPrimary (b:Row):=b.lowerGrade-b.off-b.cross
def Row.cap (b:Row) (i:Fin 18):EarlyJoinNormalGeometry.Bounds:=
  EarlyJoinNormalGeometry.limits ⟨b.upperGrade,(mainBook i).seedMass+(rescueBook i).seedMass⟩ b.tests (if b.axisHi.isSome then b.rect else [])
    b.graph b.seedLo b.wt b.seedHi b.axisLo (b.axisHi.getD 0)
def Row.gm (b:Row) (i:Fin 18):=min (b.cap i).grade (savedMainGrade i)
def Row.vm (b:Row) (i:Fin 18):=min (b.cap i).seed (mainBook i).seedMass
def Row.gr (b:Row) (i:Fin 18):=min (b.cap i).grade (savedRescueGrade i)
def Row.vr (b:Row) (i:Fin 18):=min (b.cap i).seed (rescueBook i).seedMass

structure Facts {i} (s:State i) (b:Row):Prop where
  gradeLow:b.lowerGrade≤s.f.natDegree
  gradeHigh:s.f.natDegree≤b.upperGrade
  control:EarlyJoinNormalGeometry.content s=b.content
  degree:s.graph.graphDegree=b.graph
  seedLow:b.seedLo≤seedDegree s.native.poly
  seedHigh:∀v,b.seedHi=some v→seedDegree s.native.poly≤v
  axisLow:b.axisLo≤PadeNativeQuotient.axis s.native.poly 1
  axisHigh:∀v,b.axisHi=some v→PadeNativeQuotient.axis s.native.poly 1≤v
  physical:b.wt≤EarlyJoinNormalGeometry.weight s

theorem caps {i} (s:State i) (b:Row) (h:Facts s b) (z:Geometry s):
    z.onPoly.natDegree≤(b.cap i).grade ∧ K1_14_4.seedDegree z.onPoly≤(b.cap i).seed ∧
      KoalaRect.axisDegree z.onPoly 1≤(b.cap i).axis:=by
  cases height:b.axisHi with
  | none=>
    have bounds:=EarlyJoinNormalGeometry.measured s z b.tests [] b.upperGrade b.graph b.seedLo b.wt b.axisLo
      (PadeNativeQuotient.axis s.native.poly 1) b.seedHi h.gradeHigh h.degree h.seedLow h.seedHigh h.axisLow le_rfl h.physical
    simpa only [Row.cap,height,Option.isSome_none,Bool.false_eq_true,ite_false,Option.getD_none,
      EarlyJoinNormalGeometry.limits,EarlyJoinAxisTests.run] using bounds
  | some v=>
    have bounds:=EarlyJoinNormalGeometry.measured s z b.tests b.rect b.upperGrade b.graph b.seedLo b.wt b.axisLo v
      b.seedHi h.gradeHigh h.degree h.seedLow h.seedHigh h.axisLow (h.axisHigh v height) h.physical
    simpa only [Row.cap,height,Option.isSome_some,ite_true,Option.getD_some] using bounds

theorem primary_bounds {i} (s:State i) (b:Row) (h:Facts s b) (z:Geometry s):
    z.pairData.main.onEq.natDegree≤b.gm i ∧ K1_14_4.seedDegree z.pairData.main.onEq≤b.vm i ∧
      KoalaRect.axisDegree z.pairData.main.onEq 1≤(b.cap i).axis ∧ z.pairData.main.offEq.natDegree≤b.off := by
  obtain ⟨grade,seedCap,axis⟩:=caps s b h z
  have d:=natDegree_le_of_dvd z.pairData.mainOn_dvd z.onWitness.1.primitive.ne_zero
  have v:=JointOwnership.rescue_caps z.onWitness.1 z.pairData.mainOn_dvd
  have m:=EarlyJoinGraphPartition.measured z.pairData.main s.pair.aSrc s.pair.mainActive s.pair.mainOrigin
  have off:=natDegree_le_of_dvd z.pairData.mainOff_dvd z.offProduct.primitive.ne_zero
  refine ⟨le_min (d.trans grade) (((Nat.le_add_right ..).trans (m.1.trans s.pair.mainDegreeCap)).trans_eq s.mainGrade),
    le_min (v.2.1.trans seedCap) ((Nat.le_add_right ..).trans (m.2.trans s.pair.boundsM)),(v.2.2 1).trans axis,?_⟩
  have bound:=z.offCap
  rw [h.control,h.degree] at bound
  exact off.trans bound

theorem distinct_total {i} (s:State i) (b:Row) (h:Facts s b) (z:Geometry s)
    (different:GraphIntersection.determinant (nativeHelper s) s.native≠0):
    z.pairData.rescueFull.natDegree≤b.off+b.cross ∧ s.f.natDegree≤z.pairData.main.onEq.natDegree+b.off+b.cross := by
  have d0:=EarlyJoinNormalGeometry.helper_degree s
  have pos:0<s.graph.graphDegree:=by unfold Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  have d1:=(EarlyJoinSharedGraphCount.degrees (nativeHelper s) s.native (PhysicalHelperTariff.primitive s.prime s.slope) s.gp
    (by omega) pos (EarlyJoinNormalGeometry.helper_cap s) ((K1_14_2_2_2_1.seedDegree_le s.native.poly _).mp le_rfl)).1
  rw [d0,h.degree] at d1
  have off:=z.offCap
  rw [h.control,h.degree] at off
  obtain ⟨r,total⟩:=EarlyJoinPairedComparison.distinct s.pair (nativeHelper s) s.native z.pairData s.product z.offProduct
    (PhysicalHelperTariff.primitive s.prime s.slope) s.gp rfl different d1 off
  exact ⟨r,total⟩

theorem distinct_bounds {i} (s:State i) (b:Row) (h:Facts s b) (z:Geometry s)
    (different:GraphIntersection.determinant (nativeHelper s) s.native≠0):
    z.pairData.rescueFull.natDegree≤b.off+b.cross ∧ b.loPrimary≤z.pairData.main.onEq.natDegree := by
  obtain ⟨rcap,all⟩:=distinct_total s b h z different
  have left:=h.gradeLow
  exact ⟨rcap,by unfold Row.loPrimary;omega⟩

end
end Research6969.EarlyJoinPairCell
end Z6969Source2550

section Z6969Source2551
set_option autoImplicit true
namespace Research6969.EarlyJoinOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinPriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

def Legal (how:Mode) (a:ℕ) (height narrow:Option ℕ) (grade mainSeed last cutoff:ℕ):Prop:=
  match how with
  | .marked=>grade<64 ∧ (2*grade-1)*mainSeed<p
  | .markedAxis=>grade<64 ∧ (2*grade-1)*mainSeed<p
  | .affine=>a=1 ∧ height.isSome=true ∧ max 1 (height.getD 0)<p
  | .surface=>2≤a ∧ height.isSome=true ∧ (2*a-1)*(height.getD 0)<p
  | .ambient=>2≤a ∧ height.isSome=true ∧ (2*a-1)*(height.getD 0)<p
  | .separate=>2≤a ∧ height.isSome=true ∧ narrow.isSome=true ∧ (2*a-1)*(height.getD 0)<p
  | .node fee=>a=2 ∧ height.isSome=true ∧ 3*height.getD 0<p ∧ Checkpoint.EarlyJoinNode.Valid last (height.getD 0) cutoff fee

instance (how a h s g v last w):Decidable (Legal how a h s g v last w):=by
  cases how <;>unfold Legal <;>infer_instance

def NodeGuard (how:Mode) (act cutoff:ℕ):Prop:=match how with | .node _=>act<cutoff | _=>True

theorem selected {u:Option ℕ} (yes:u.isSome=true):u=some (u.getD 0):=by
  cases u <;> simp_all

theorem degree_bound {h:ℤ} (bound:h.toNat≤2411):131071+h≤(133482:ℤ):=by omega

end
end Research6969.EarlyJoinOnTariff
end Z6969Source2551

section Z6969Source2552
set_option autoImplicit true
namespace Research6969.EarlyJoinPairPrices
open K1 (p)
open EarlyJoinHighPackets (State)
open EarlyJoinNormalPacket.NormalCatalogue (mainBook rescueBook savedMainGrade savedRescueGrade seed)
open EarlyJoinPairCell (Row)
open EarlyJoinPriceMethod (Mode Rate)
open Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

inductive Rescue where | whole | intersection
deriving DecidableEq
inductive Same where | impossible | marked | surface | node (allowance:ℕ)
deriving DecidableEq

structure Decision where
  main:Mode
  rescue:Rescue
  same:Same
  cutoff:ℕ

abbrev d:ℕ:=133482
def sx (i:Fin 18):=EarlyJoinHeightRates.side d (seed i)
def sy:=EarlyJoinHeightRates.ordinate d 1
def modeNode:Mode→Bool | .node _=>true | _=>false
def primaryRate (b:Row) (i:Fin 18) (p:Decision):Rate:=
  EarlyJoinPriceMethod.rates p.main d b.graph (b.seedHi.getD 0) (b.axisHi.getD 0) (b.gm i) (mainBook i).seedMass

def primaryCharge (b:Row) (i:Fin 18) (p:Decision):ℤ:=
  let t:=primaryRate b i p
  EarlyJoinGraphLedger.excess (mainBook i) (savedMainGrade i) b.off b.loPrimary (b.gm i) (b.vm i) (b.cap i).axis
    ((savedMainGrade i)^2+t.cash:ℕ) t.y t.seed t.axis

def crossCharge (b:Row) (i:Fin 18):ℕ:=b.cross*(sx i)^2+2*(seed i+b.seedHi.getD 0)*sx i*sy

def rescueCharge (b:Row) (i:Fin 18) (p:Decision):ℕ:=
  match p.rescue with
  | .whole=>EarlyJoinRescuePrice.ticket (rescueBook i) (b.off+b.cross) (sx i) sy
  | .intersection=>EarlyJoinRescuePrice.ticket (rescueBook i) b.off (sx i) sy+
      if modeNode p.main then 0 else crossCharge b i

def distinctOK (b:Row) (i:Fin 18) (p:Decision):Prop:=
  savedMainGrade i<b.loPrimary ∨
  (EarlyJoinOnTariff.Legal p.main b.graph b.seedHi b.axisHi (b.gm i) (mainBook i).seedMass 2411 p.cutoff ∧
    (match p.rescue with | .whole=>True | .intersection=>modeNode p.main=true ∨ b.seedHi.isSome=true) ∧
    ((mainBook i).fee:ℤ)+(rescueBook i).fee+primaryCharge b i p+rescueCharge b i p≤EarlyJoinCertifiedCell.target)

def impossible (b:Row) (i:Fin 18):Prop:=
  b.graph≠2 ∨ seed i<b.seedLo ∨ (match b.seedHi with | none=>False | some v=>v<seed i) ∨
    savedRescueGrade i<b.lowerGrade-b.off

def sameOK (b:Row) (i:Fin 18) (p:Decision):Prop:=
  let pay:=EarlyJoinSameCore.due (mainBook i) (rescueBook i) b.off b.lowerGrade (b.gr i) (b.vr i)
  match p.same with
  | .impossible=>impossible b i
  | .marked=>(b.gr i)<64 ∧ (2*b.gr i-1)*b.vr i<K1.p ∧
      pay (EarlyJoinThreeLedger.tail (b.gr i)) 0 (JointLedger.coefficient (b.gr i))≤EarlyJoinCertifiedCell.target
  | .surface=>pay 0 ((sx i)^2:ℕ) (2*sx i*sy:ℕ)≤EarlyJoinCertifiedCell.target
  | .node fee=>b.graph=2 ∧ b.seedHi.isSome=true ∧ 3*b.seedHi.getD 0<K1.p ∧ Checkpoint.EarlyJoinNode.Valid 2411 (b.seedHi.getD 0) p.cutoff fee ∧
      pay fee 0 0≤EarlyJoinCertifiedCell.target

def valid (b:Row) (i:Fin 18) (p:Decision):Prop:=
  b.content<b.lowerGrade ∧ 3≤savedMainGrade i ∧ b.off+b.cross<64 ∧ (2*b.off-1)*(mainBook i).seedMass<K1.p ∧
  (2*(b.off+b.cross)-1)*(rescueBook i).seedMass<K1.p ∧ distinctOK b i p ∧ sameOK b i p

instance (b:Row) (i:Fin 18):Decidable (impossible b i):=by unfold impossible;cases b.seedHi <;>infer_instance
instance (b:Row) (i:Fin 18) (p:Decision):Decidable (distinctOK b i p):=by unfold distinctOK;cases p.rescue <;>infer_instance
instance (b:Row) (i:Fin 18) (p:Decision):Decidable (sameOK b i p):=by unfold sameOK;cases p.same <;>infer_instance
instance (b:Row) (i:Fin 18) (p:Decision):Decidable (valid b i p):=by unfold valid;infer_instance
end Research6969.EarlyJoinPairPrices
end Z6969Source2552

section Z6969Source2553
set_option autoImplicit true
namespace Research6969.EarlyJoinPairRoute
noncomputable section
open EarlyJoinHighPackets (State)
open EarlyJoinOrdinaryRoute (Region)
open EarlyJoinPairCell (Row)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

structure Window where
  region:Region
  axisLo:ℕ
  axisHi:Option ℕ
  weightLo:ℕ
  weightHi:Option ℕ
deriving DecidableEq

def of_row (b:Row) (wh:Option ℕ):Window:=
  ⟨⟨b.lowerGrade,b.upperGrade,b.content,b.graph,b.seedLo,b.seedHi⟩,b.axisLo,b.axisHi,b.wt,wh⟩

structure Applies {i} (s:State i) (w:Window):Prop where
  root:EarlyJoinNormalRoute.Applies s w.region
  al:w.axisLo≤Research6966.PadeNativeQuotient.axis s.native.poly 1
  ah:∀n,w.axisHi=some n→Research6966.PadeNativeQuotient.axis s.native.poly 1≤n
  wl:w.weightLo≤EarlyJoinNormalGeometry.weight s
  wh:∀n,w.weightHi=some n→EarlyJoinNormalGeometry.weight s<n

abbrev Done (i:Fin 18) (w:Window):Prop:=∀s:State i,Applies s w→s.labels.card≤EarlyJoinCertifiedCell.target

theorem facts {i} {s:State i} {b:Row} {w:Option ℕ} (h:Applies s (of_row b w)):EarlyJoinPairCell.Facts s b :=
  ⟨h.root.1,h.root.2.1,h.root.2.2.1,h.root.2.2.2.1,h.root.2.2.2.2.1,h.root.2.2.2.2.2,h.al,h.ah,h.wl⟩

theorem weight {i r l u low high} (cut:ℕ)
    (left:Done i ⟨r,l,u,low,some cut⟩) (right:Done i ⟨r,l,u,cut,high⟩):
    Done i ⟨r,l,u,low,high⟩:=by
  intro s h
  by_cases below:EarlyJoinNormalGeometry.weight s<cut
  · exact left s ⟨h.root,h.al,h.ah,h.wl,fun v eq=>by
      have same:cut=v:=Option.some.inj eq;simpa [←same] using below⟩
  · exact right s ⟨h.root,h.al,h.ah,Nat.le_of_not_lt below,h.wh⟩

theorem axis {i r lo hi w high} (cut:ℕ)
    (left:Done i ⟨r,lo,some cut,w,high⟩) (right:Done i ⟨r,cut+1,hi,w,high⟩):
    Done i ⟨r,lo,hi,w,high⟩:=by
  intro s h
  by_cases below:Research6966.PadeNativeQuotient.axis s.native.poly 1≤cut
  · exact left s ⟨h.root,h.al,fun v eq=>by
      have same:cut=v:=Option.some.inj eq;simpa [←same] using below,h.wl,h.wh⟩
  · exact right s ⟨h.root,by change cut+1≤_;omega,h.ah,h.wl,h.wh⟩

theorem axes_of_total {i e top c a lo hi wt high}
    (all:Done i ⟨⟨e,top,c,a,lo,some hi⟩,0,some hi,wt,high⟩):
    Done i ⟨⟨e,top,c,a,lo,some hi⟩,0,none,wt,high⟩:=by
  intro s h
  have seed:=h.root.2.2.2.2.2 hi rfl
  have axis:Research6966.PadeNativeQuotient.axis s.native.poly 1≤hi:=
    (Checkpoint.EarlyJoinRect.axis_seed s.native.poly 1).trans seed
  exact all s ⟨h.root,h.al,fun v eq=>by have same:hi=v:=Option.some.inj eq;simpa [←same] using axis,h.wl,h.wh⟩

theorem grade {i e top c a sl su l u w wh} (mid:ℕ)
    (left:Done i ⟨⟨e,mid,c,a,sl,su⟩,l,u,w,wh⟩)
    (right:Done i ⟨⟨mid+1,top,c,a,sl,su⟩,l,u,w,wh⟩) :
    Done i ⟨⟨e,top,c,a,sl,su⟩,l,u,w,wh⟩:=by
  intro s h
  obtain ⟨gl,gh,ct,d,low,up⟩:=h.root
  by_cases lower:s.f.natDegree≤mid
  · exact left s ⟨⟨gl,lower,ct,d,low,up⟩,h.al,h.ah,h.wl,h.wh⟩
  · exact right s ⟨⟨by change mid+1≤_;omega,gh,ct,d,low,up⟩,h.al,h.ah,h.wl,h.wh⟩

theorem splitSeed {i e top c a lo hi l u w wh} (cut:ℕ)
    (left:Done i ⟨⟨e,top,c,a,lo,some cut⟩,l,u,w,wh⟩)
    (right:Done i ⟨⟨e,top,c,a,cut+1,some hi⟩,l,u,w,wh⟩) :
    Done i ⟨⟨e,top,c,a,lo,some hi⟩,l,u,w,wh⟩:=by
  intro s h
  obtain ⟨gl,gh,ct,d,low,up⟩:=h.root
  by_cases lower:K1_14_2_2_2_1.seedDegree s.native.poly≤cut
  · exact left s ⟨⟨gl,gh,ct,d,low,fun v eq=>by
      have same:cut=v:=Option.some.inj eq
      simpa [←same] using lower⟩,h.al,h.ah,h.wl,h.wh⟩
  · exact right s ⟨⟨gl,gh,ct,d,by change cut+1≤_;omega,up⟩,h.al,h.ah,h.wl,h.wh⟩

theorem start {i} (r:Region) (all:Done i ⟨r,0,none,r.graph*(131071-2411)-1,none⟩):EarlyJoinNormalRoute.Done i r:=by
  intro s h
  have degree:=h.2.2.2.1
  exact all s ⟨h,Nat.zero_le _,by simp,degree ▸ EarlyJoinNormalGeometry.base s,by simp⟩

end
end Research6969.EarlyJoinPairRoute
end Z6969Source2553


end Merged_CP_EarlyJoinPairRules

-- merge9 module CP_EarlyJoinPairInvoices
section Merged_CP_EarlyJoinPairInvoices

set_option Elab.async false

section Z6969Source2554
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinPriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem marked_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .marked G.graphDegree width axis grade v 2411 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2334≤M.overhead.toNat) (hi:M.overhead.toNat≤2411)
    (nodeGuard:NodeGuard .marked (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinPriceMethod.rates .marked 133482 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  exact (EarlyJoinPriceMethod.marked F sub (hi.trans (by decide)) prim sep legal.1 limit seed legal.2 roots
    133482 G.graphDegree (width.getD 0) (axis.getD 0)).1

end
end Research6969.EarlyJoinOnTariff
end Z6969Source2554

section Z6969Source2555
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinPriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem markedAxis_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .markedAxis G.graphDegree width axis grade v 2411 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2334≤M.overhead.toNat) (hi:M.overhead.toNat≤2411)
    (nodeGuard:NodeGuard .markedAxis (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinPriceMethod.rates .markedAxis 133482 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  exact (EarlyJoinPriceMethod.marked F sub (hi.trans (by decide)) prim sep legal.1 limit seed legal.2 roots
    133482 G.graphDegree (width.getD 0) (axis.getD 0)).2

end
end Research6969.EarlyJoinOnTariff
end Z6969Source2555

section Z6969Source2556
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 100000
namespace Research6969.EarlyJoinOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinPriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

attribute [local irreducible] EarlyJoinWholeAffine.fee EarlyJoinHeightRates.side EarlyJoinHeightRates.ordinate
private theorem affine_pay (d a w x g u:ℕ) (f:Equation):
    (EarlyJoinPriceMethod.rates .affine d a w x g u).pay f=EarlyJoinWholeAffine.fee d (max 1 w):=by
  simp only [EarlyJoinPriceMethod.rates,EarlyJoinPriceMethod.Rate.pay,Nat.zero_mul,Nat.add_zero]

set_option maxHeartbeats 100000
theorem affine_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .affine G.graphDegree width axis grade v 2411 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2334≤M.overhead.toNat) (hi:M.overhead.toNat≤2411)
    (nodeGuard:NodeGuard .affine (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinPriceMethod.rates .affine 133482 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  rw [affine_pay]
  obtain ⟨linear,present,small⟩:=legal
  have member:T⊆EarlyJoinUnionTariffs.group F N parents:=by
    intro z hz
    obtain ⟨q,hq,contains,vanishes⟩:=owners z hz
    exact Finset.mem_filter.mpr ⟨sub hz,q,Finset.mem_filter.mpr ⟨hq,contains⟩,vanishes⟩
  have widthCap:K1_14_2_2_2_1.seedDegree N.poly≤max 1 (width.getD 0):=
    (trueWidth _ (selected present)).trans (le_max_right ..)
  exact (Finset.card_le_card member).trans (EarlyJoinUnionTariffs.affine (d:=133482) (w:=max 1 (width.getD 0))
    F N parents gp linear (Nat.zero_lt_one.trans_le (le_max_left ..)) small widthCap (degree_bound hi)
    (by decide:0<133482) (by decide:133482<179720) (by decide:133482<K1.p))

end
end Research6969.EarlyJoinOnTariff
end Z6969Source2556

section Z6969Source2557
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinPriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem surface_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .surface G.graphDegree width axis grade v 2411 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2334≤M.overhead.toNat) (hi:M.overhead.toNat≤2411)
    (nodeGuard:NodeGuard .surface (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinPriceMethod.rates .surface 133482 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  classical
  let d:=133482
  have ph:131071+M.overhead≤(d:ℤ):=degree_bound hi
  have dp:0<d:=by decide
  have gap:d<179720:=by decide
  have tame:d<p:=by decide
  have age:0<M.overhead.toNat:=(by decide:0<2334).trans_le lo
  have bounds (yes:width.isSome=true):∀j k,((N.poly.coeff j).coeff k).totalDegree≤width.getD 0:=
    (K1_14_2_2_2_1.seedDegree_le N.poly (width.getD 0)).mp (trueWidth _ (selected yes))
  have laws z (hz:z∈T):Checkpoint.MidJoinStockWords.WordRates.law F N z:=by
    obtain ⟨q,_,owned,atQ⟩:=owners z hz;exact NativeGraphMarks.mark_law N gp owned atQ
  have on z (hz:z∈T):Checkpoint.MidJoinStockWords.WordRates.ev F z f=0:=by
    have root:=roots z hz
    rw [Polynomial.eval_map] at root
    exact root
  obtain ⟨big,yes,char⟩:=legal
  have pay:=Checkpoint.MidJoinStockWords.WordRates.on_surface F N gp big (bounds yes) char sub ph dp gap tame prim.ne_zero laws on
  rw [EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq d _ gap] at pay
  exact pay.trans_eq (by simp [EarlyJoinPriceMethod.rates,EarlyJoinPriceMethod.Rate.pay,d];ring)

end
end Research6969.EarlyJoinOnTariff
end Z6969Source2557

section Z6969Source2558
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinPriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem ambient_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .ambient G.graphDegree width axis grade v 2411 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2334≤M.overhead.toNat) (hi:M.overhead.toNat≤2411)
    (nodeGuard:NodeGuard .ambient (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinPriceMethod.rates .ambient 133482 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  classical
  let d:=133482
  have ph:131071+M.overhead≤(d:ℤ):=degree_bound hi
  have dp:0<d:=by decide
  have gap:d<179720:=by decide
  have tame:d<p:=by decide
  have age:0<M.overhead.toNat:=(by decide:0<2334).trans_le lo
  have bounds (yes:width.isSome=true):∀j k,((N.poly.coeff j).coeff k).totalDegree≤width.getD 0:=
    (K1_14_2_2_2_1.seedDegree_le N.poly (width.getD 0)).mp (trueWidth _ (selected yes))
  have laws z (hz:z∈T):Checkpoint.MidJoinStockWords.WordRates.law F N z:=by
    obtain ⟨q,_,owned,atQ⟩:=owners z hz;exact NativeGraphMarks.mark_law N gp owned atQ
  obtain ⟨big,yes,char⟩:=legal
  have pay:=Checkpoint.MidJoinStockWords.WordRates.ambient F N gp big (bounds yes) char sub ph dp gap tame laws
  rw [EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq d _ gap] at pay
  simpa [EarlyJoinPriceMethod.rates,EarlyJoinPriceMethod.Rate.pay,d] using pay

end
end Research6969.EarlyJoinOnTariff
end Z6969Source2558

section Z6969Source2559
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinPriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem separate_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .separate G.graphDegree width axis grade v 2411 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2334≤M.overhead.toNat) (hi:M.overhead.toNat≤2411)
    (nodeGuard:NodeGuard .separate (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinPriceMethod.rates .separate 133482 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  classical
  let d:=133482
  have ph:131071+M.overhead≤(d:ℤ):=degree_bound hi
  have dp:0<d:=by decide
  have gap:d<179720:=by decide
  have tame:d<p:=by decide
  have age:0<M.overhead.toNat:=(by decide:0<2334).trans_le lo
  have bounds (yes:width.isSome=true):∀j k,((N.poly.coeff j).coeff k).totalDegree≤width.getD 0:=
    (K1_14_2_2_2_1.seedDegree_le N.poly (width.getD 0)).mp (trueWidth _ (selected yes))
  have laws z (hz:z∈T):Checkpoint.MidJoinStockWords.WordRates.law F N z:=by
    obtain ⟨q,_,owned,atQ⟩:=owners z hz;exact NativeGraphMarks.mark_law N gp owned atQ
  have on z (hz:z∈T):Checkpoint.MidJoinStockWords.WordRates.ev F z f=0:=by
    have root:=roots z hz
    rw [Polynomial.eval_map] at root
    exact root
  obtain ⟨big,yes,thin,char⟩:=legal
  have point:=trueAxis (axis.getD 0) (selected thin)
  have one:∀j k,((N.poly.coeff j).coeff k).degreeOf 1≤axis.getD 0:=(PadeNativeQuotient.axis_le ..).mp point
  exact (EarlyJoinPriceMethod.nonlinear F sub N gp big char (bounds yes) one ph dp gap tame prim.ne_zero laws on grade v).2.1

end
end Research6969.EarlyJoinOnTariff
end Z6969Source2559

section Z6969Source2560
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinPriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem node_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ) (fee:ℕ) (legal:Legal (.node fee) G.graphDegree width axis grade v 2411 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2334≤M.overhead.toNat) (hi:M.overhead.toNat≤2411)
    (nodeGuard:NodeGuard (.node fee) (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinPriceMethod.rates (.node fee) 133482 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  classical
  let d:=133482
  have ph:131071+M.overhead≤(d:ℤ):=degree_bound hi
  have dp:0<d:=by decide
  have gap:d<179720:=by decide
  have tame:d<p:=by decide
  have age:0<M.overhead.toNat:=(by decide:0<2334).trans_le lo
  have bounds (yes:width.isSome=true):∀j k,((N.poly.coeff j).coeff k).totalDegree≤width.getD 0:=
    (K1_14_2_2_2_1.seedDegree_le N.poly (width.getD 0)).mp (trueWidth _ (selected yes))
  obtain ⟨q,yes,char,ok⟩:=legal
  have pay:=Checkpoint.EarlyJoinNode.family F sub rfl age hi (by decide) phys (EarlyJoinOrdinaryCell.native_prime N gp) (NativeGraphMarks.slope_degree N gp)
    ((HelperWeightCap.native_degree N gp).trans q) char (bounds yes) nodes res
    (fun z hz=>by obtain ⟨q,_,hit,mark⟩:=owners z hz;exact mark _ hit) nodeGuard ok
  simpa only [EarlyJoinPriceMethod.rates,EarlyJoinPriceMethod.Rate.pay,Nat.zero_mul,Nat.add_zero] using pay

end
end Research6969.EarlyJoinOnTariff
end Z6969Source2560

section Z6969Source2561
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinPriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem on_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ) (how:Mode) (legal:Legal how G.graphDegree width axis grade v 2411 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2334≤M.overhead.toNat) (hi:M.overhead.toNat≤2411)
    (nodeGuard:NodeGuard how (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinPriceMethod.rates how 133482 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  cases how with
  | marked=>exact marked_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | markedAxis=>exact markedAxis_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | affine=>exact affine_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | surface=>exact surface_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | ambient=>exact ambient_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | separate=>exact separate_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | node fee=>exact node_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis fee legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res

end
end Research6969.EarlyJoinOnTariff
end Z6969Source2561

section Z6969Source2562
set_option autoImplicit true
namespace Research6969.EarlyJoinDistinctPaymentCharges
open EarlyJoinPairCell (Row)
open EarlyJoinPairPrices (Decision)
open EarlyJoinNormalPacket.NormalCatalogue (rescueBook)
set_option Elab.async false
set_option maxRecDepth 2000
attribute [local irreducible] EarlyJoinRescuePrice.ticket EarlyJoinPairPrices.sx EarlyJoinPairPrices.sy
  EarlyJoinPairPrices.crossCharge EarlyJoinNormalPacket.NormalCatalogue.rescueBook

theorem nodeCharge {b : Row} {i : Fin 18} {p₀ : Decision}
    (mode : p₀.rescue = .intersection) (node : EarlyJoinPairPrices.modeNode p₀.main = true) :
    EarlyJoinPairPrices.rescueCharge b i p₀ =
      EarlyJoinRescuePrice.ticket (rescueBook i) b.off (EarlyJoinPairPrices.sx i) EarlyJoinPairPrices.sy := by
  unfold EarlyJoinPairPrices.rescueCharge
  rw [mode]
  change _ + (if EarlyJoinPairPrices.modeNode p₀.main=true then 0 else EarlyJoinPairPrices.crossCharge b i) = _
  rw [if_pos node, Nat.add_zero]


theorem graphCharge {b : Row} {i : Fin 18} {p₀ : Decision}
    (mode : p₀.rescue = .intersection) (node : ¬ EarlyJoinPairPrices.modeNode p₀.main = true) :
    EarlyJoinPairPrices.rescueCharge b i p₀ =
      EarlyJoinRescuePrice.ticket (rescueBook i) b.off (EarlyJoinPairPrices.sx i) EarlyJoinPairPrices.sy+EarlyJoinPairPrices.crossCharge b i := by
  unfold EarlyJoinPairPrices.rescueCharge
  rw [mode]
  change _ + (if EarlyJoinPairPrices.modeNode p₀.main=true then 0 else EarlyJoinPairPrices.crossCharge b i) = _
  rw [if_neg node]

end Research6969.EarlyJoinDistinctPaymentCharges
end Z6969Source2562

section Z6969Source2563
set_option autoImplicit true
namespace Research6969.EarlyJoinDistinctPaymentRescue
noncomputable section

open K1 (p)
open Research6966
open EarlyJoinHighPackets (State)
open EarlyJoinNormalGeometry (Geometry nativeHelper)
open EarlyJoinPairCell (Row)
open EarlyJoinPairPrices (Decision)
open EarlyJoinNormalPacket.NormalCatalogue (rescueBook seed)
open EarlyJoinPairedMarks (rescueLabels)
open Polynomial
open scoped Classical

set_option Elab.async false
set_option maxRecDepth 13000
set_option maxHeartbeats 2500000
attribute [local irreducible] EarlyJoinHeightRates.side EarlyJoinHeightRates.ordinate EarlyJoinRescuePrice.ticket
  EarlyJoinNormalPacket.NormalCatalogue.rescueBook

private theorem wholeCharge {b : Row} {i : Fin 18} {p₀ : Decision}
    (mode : p₀.rescue = .whole) :
    EarlyJoinPairPrices.rescueCharge b i p₀ =
      EarlyJoinRescuePrice.ticket (rescueBook i) (b.off+b.cross) (EarlyJoinPairPrices.sx i) EarlyJoinPairPrices.sy := by
  rw [EarlyJoinPairPrices.rescueCharge, mode]

theorem whole {i} (s : State i) (b : Row) (z : Geometry s) (p₀ : Decision)
    (mode : p₀.rescue = .whole) (cap : z.pairData.rescueFull.natDegree≤b.off+b.cross)
    (small : b.off+b.cross<64)
    (safe : (2*(b.off+b.cross)-1)*(rescueBook i).seedMass<p) :
    (rescueLabels s.pair).card≤(rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree+
      (rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull+EarlyJoinPairPrices.rescueCharge b i p₀ := by
  have degree := EarlyJoinNormalGeometry.helper_degree s
  have pos : 0<seed i := Nat.zero_lt_succ _
  have result := EarlyJoinRescueComparison.full s.pair (nativeHelper s) s.native z.pairData
    (PhysicalHelperTariff.primitive s.prime s.slope) rfl degree.ge pos (EarlyJoinNormalGeometry.helper_cap s)
    (EarlyJoinOnTariff.degree_bound s.higher) (by decide) (by decide) (by decide)
    (s.higher.trans (by decide)) cap small safe
  rw [degree,EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq 133482 _ (by decide)] at result
  rw [wholeCharge mode]
  exact result

theorem outside {i} (s : State i) (b : Row) (h : EarlyJoinPairCell.Facts s b) (z : Geometry s)
    (small : b.off+b.cross<64)
    (safe : (2*(b.off+b.cross)-1)*(rescueBook i).seedMass<p) :
    z.pairData.rescue.offLabels.card≤(rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree+
      (rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull+
        EarlyJoinRescuePrice.ticket (rescueBook i) b.off (EarlyJoinPairPrices.sx i) EarlyJoinPairPrices.sy := by
  have offRes : z.pairData.rescue.offEq.natDegree≤b.off :=
    (natDegree_le_of_dvd z.pairData.rescueOff_dvd z.offProduct.primitive.ne_zero).trans (by
      have no:=z.offCap;rw [h.control,h.degree] at no;exact no)
  have le : b.off≤b.off+b.cross := Nat.le_add_right _ _
  have sR : (2*b.off-1)*(rescueBook i).seedMass<p :=
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 le) _)).trans_lt safe
  have degree := EarlyJoinNormalGeometry.helper_degree s
  have pos : 0<seed i := Nat.zero_lt_succ _
  have result := EarlyJoinRescueComparison.outside s.pair (nativeHelper s) s.native z.pairData
    (PhysicalHelperTariff.primitive s.prime s.slope) rfl degree.ge pos (EarlyJoinNormalGeometry.helper_cap s)
    (EarlyJoinOnTariff.degree_bound s.higher) (by decide) (by decide) (by decide)
    (s.higher.trans (by decide)) offRes (le.trans_lt small) sR
  rw [degree,EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq 133482 _ (by decide)] at result
  exact result


end
end Research6969.EarlyJoinDistinctPaymentRescue
end Z6969Source2563

section Z6969Source2564
set_option autoImplicit true
namespace Research6969.EarlyJoinDistinctPaymentRescue
noncomputable section

open K1 (p)
open Research6966
open EarlyJoinHighPackets (State)
open EarlyJoinNormalGeometry (Geometry nativeHelper)
open EarlyJoinPairCell (Row)
open EarlyJoinPairPrices (Decision)
open EarlyJoinNormalPacket.NormalCatalogue (rescueBook seed)
open EarlyJoinPairedMarks (rescueLabels)
open Polynomial
open scoped Classical

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000
attribute [local irreducible] EarlyJoinHeightRates.side EarlyJoinHeightRates.ordinate EarlyJoinRescuePrice.ticket
  EarlyJoinNormalPacket.NormalCatalogue.rescueBook

private theorem node_rescue_count (n a b x y ticket cost : ℕ) (split : a+b=n)
    (off : b≤x+y+ticket) (eq : cost=ticket) : n≤a+x+y+cost := by omega

theorem node_rescue {i} (s : State i) (b : Row) (h : EarlyJoinPairCell.Facts s b) (z : Geometry s)
    (p₀ : Decision) (mode : p₀.rescue = .intersection) (node : EarlyJoinPairPrices.modeNode p₀.main = true)
    (small : b.off+b.cross<64) (safe : (2*(b.off+b.cross)-1)*(rescueBook i).seedMass<p) :
    (rescueLabels s.pair).card≤z.pairData.rescue.onLabels.card+
      (rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree+
      (rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull+EarlyJoinPairPrices.rescueCharge b i p₀ := by
  have cost := EarlyJoinDistinctPaymentCharges.nodeCharge (b:=b) (i:=i) mode node
  exact node_rescue_count
    (rescueLabels s.pair).card z.pairData.rescue.onLabels.card z.pairData.rescue.offLabels.card
    ((rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree)
    ((rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull)
    (EarlyJoinRescuePrice.ticket (rescueBook i) b.off (EarlyJoinPairPrices.sx i) EarlyJoinPairPrices.sy)
    (EarlyJoinPairPrices.rescueCharge b i p₀) z.pairData.rescue.size (outside s b h z small safe) cost


end
end Research6969.EarlyJoinDistinctPaymentRescue
end Z6969Source2564

section Z6969Source2565
set_option autoImplicit true
namespace Research6969.EarlyJoinDistinctPaymentRescue
noncomputable section

open K1 (p)
open Research6966
open EarlyJoinHighPackets (State)
open EarlyJoinNormalGeometry (Geometry nativeHelper)
open EarlyJoinPairCell (Row)
open EarlyJoinPairPrices (Decision)
open EarlyJoinNormalPacket.NormalCatalogue (rescueBook seed)
open EarlyJoinPairedMarks (rescueLabels)
open Polynomial
open scoped Classical

set_option Elab.async false
set_option maxRecDepth 13000
set_option maxHeartbeats 2500000
attribute [local irreducible] EarlyJoinHeightRates.side EarlyJoinHeightRates.ordinate EarlyJoinRescuePrice.ticket
  EarlyJoinNormalPacket.NormalCatalogue.rescueBook

private theorem graph_rescue_count (n a b x y ticket cross cost : ℕ) (split : a+b=n)
    (off : b≤x+y+ticket) (on : a≤cross) (eq : cost=ticket+cross) : n≤x+y+cost := by omega

theorem graph_rescue {i} (s : State i) (b : Row) (h : EarlyJoinPairCell.Facts s b) (z : Geometry s)
    (p₀ : Decision) (mode : p₀.rescue = .intersection) (node : ¬ EarlyJoinPairPrices.modeNode p₀.main = true)
    (different : GraphIntersection.determinant (nativeHelper s) s.native≠0) (given : b.seedHi.isSome=true)
    (small : b.off+b.cross<64) (safe : (2*(b.off+b.cross)-1)*(rescueBook i).seedMass<p) :
    (rescueLabels s.pair).card≤(rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree+
      (rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull+EarlyJoinPairPrices.rescueCharge b i p₀ := by
  have bound:=(K1_14_2_2_2_1.seedDegree_le ..).mp (h.seedHigh _ (EarlyJoinOnTariff.selected given))
  have positive:0<s.graph.graphDegree:=by
    unfold Pade.Row.graphDegree
    exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  have degree := EarlyJoinNormalGeometry.helper_degree s
  have pos : 0<seed i := Nat.zero_lt_succ _
  have inter:=EarlyJoinRescueComparison.intersection s.pair (nativeHelper s) s.native z.pairData
    (PhysicalHelperTariff.primitive s.prime s.slope) s.gp rfl degree.ge positive pos
    (EarlyJoinNormalGeometry.helper_cap s) bound different (EarlyJoinOnTariff.degree_bound s.higher)
    (by decide) (by decide) (by decide)
  rw [degree,h.degree,EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq 133482 _ (by decide)] at inter
  have cross : z.pairData.rescue.onLabels.card≤EarlyJoinPairPrices.crossCharge b i := by
    rw [EarlyJoinPairPrices.crossCharge,EarlyJoinPairCell.Row.cross,EarlyJoinPairPrices.sx,EarlyJoinPairPrices.sy]
    exact inter
  have cost := EarlyJoinDistinctPaymentCharges.graphCharge (b:=b) (i:=i) mode node
  exact graph_rescue_count
    (rescueLabels s.pair).card z.pairData.rescue.onLabels.card z.pairData.rescue.offLabels.card
    ((rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree)
    ((rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull)
    (EarlyJoinRescuePrice.ticket (rescueBook i) b.off (EarlyJoinPairPrices.sx i) EarlyJoinPairPrices.sy)
    (EarlyJoinPairPrices.crossCharge b i) (EarlyJoinPairPrices.rescueCharge b i p₀)
    z.pairData.rescue.size (outside s b h z small safe) cross cost


end
end Research6969.EarlyJoinDistinctPaymentRescue
end Z6969Source2565

section Z6969Source2566
set_option autoImplicit true
namespace Research6969.EarlyJoinDistinctPaymentNode
noncomputable section
open K1_14 (jetAt)
open Research6966
open EarlyJoinHighPackets (State)
open EarlyJoinNormalGeometry (Geometry)
open EarlyJoinPairCell (Row)
open EarlyJoinPairPrices (Decision)
open EarlyJoinNormalPacket.NormalCatalogue (mainBook)
open Finset
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
attribute [local irreducible] EarlyJoinNormalPacket.NormalCatalogue.mainBook

private theorem node_mode (m : EarlyJoinPriceMethod.Mode) (h : EarlyJoinPairPrices.modeNode m = true) :
    ∃ fee, m = .node fee := by
  cases m <;> cases h; exact ⟨_,rfl⟩


theorem pays {i} (s : State i) (b : Row) (h : EarlyJoinPairCell.Facts s b) (z : Geometry s) (p₀ : Decision)
    (node : EarlyJoinPairPrices.modeNode p₀.main = true)
    (legal : EarlyJoinOnTariff.Legal p₀.main b.graph b.seedHi b.axisHi (b.gm i) (mainBook i).seedMass 2411 p₀.cutoff)
    (nodeGuard : EarlyJoinOnTariff.NodeGuard p₀.main (EarlyJoinNormalGeometry.weight s) p₀.cutoff) :
    z.pairData.main.onLabels.card+z.pairData.rescue.onLabels.card≤
      (EarlyJoinPairPrices.primaryRate b i p₀).pay z.pairData.main.onEq := by
  let C := z.pairData
  obtain ⟨fee,which⟩ := node_mode p₀.main node
  rw [which] at legal nodeGuard
  obtain ⟨q,yes,char,ok⟩:=legal
  let U:=C.main.onLabels∪C.rescue.onLabels
  have sub:U⊆s.labels:=by
    intro y hy
    exact (mem_union.mp hy).elim (fun l=>EarlyJoinPairedMarks.main_sub s.pair (C.main.onSub l))
      (fun r=>EarlyJoinPairedMarks.rescue_sub s.pair (C.rescue.onSub r))
  have hit y (hy:y∈U):jetAt s.native.poly (s.model.label y) (s.F.scalar y)=0:=by
    rcases mem_union.mp hy with m|r
    · obtain ⟨q,hq,atQ⟩:=C.main.onMarks y m;exact atQ s.native.poly (mem_filter.mp hq).2
    · obtain ⟨q,hq,atQ⟩:=C.rescue.onMarks y r;exact atQ s.native.poly (mem_filter.mp hq).2
  have count:=Checkpoint.EarlyJoinNode.family s.F sub rfl ((by decide:0<2334).trans_le s.lower) s.higher (by decide)
    s.physical (EarlyJoinOrdinaryCell.native_prime s.native s.gp) (NativeGraphMarks.slope_degree s.native s.gp)
    ((HelperWeightCap.native_degree s.native s.gp).trans (h.degree.trans q)) char
    ((K1_14_2_2_2_1.seedDegree_le ..).mp (h.seedHigh _ (EarlyJoinOnTariff.selected yes)))
    s.nodes (fun y hy=>s.residues y (sub hy)) hit nodeGuard ok
  have dis:Disjoint C.main.onLabels C.rescue.onLabels:=Finset.disjoint_left.mpr (fun y hm hr=>
    (EarlyJoinPairedMarks.main s.pair (C.main.onSub hm)).1 (EarlyJoinPairedMarks.rescue s.pair (C.rescue.onSub hr)).1)
  change (C.main.onLabels∪C.rescue.onLabels).card≤fee at count
  rw [card_union_of_disjoint dis] at count
  simpa only [EarlyJoinPairPrices.primaryRate,which,EarlyJoinPriceMethod.rates,EarlyJoinPriceMethod.Rate.pay,Nat.zero_mul,Nat.add_zero] using count

end
end Research6969.EarlyJoinDistinctPaymentNode
end Z6969Source2566

section Z6969Source2567
set_option autoImplicit true
namespace Research6969.EarlyJoinConfirmedDistinct
noncomputable section
open K1 (K I p)
open K1_14 (Equation FX atX jetAt)
open K1_14_2_2_2_1 (seedDegree)
open Lower6960.Mid6971RescueGeometry (word)
open Research6966
open EarlyJoinHighPackets (State)
open EarlyJoinNormalGeometry (Geometry helper nativeHelper)
open EarlyJoinPairCell (Row)
open EarlyJoinPairPrices (Decision)
open EarlyJoinNormalPacket.NormalCatalogue (mainBook rescueBook savedMainGrade seed)
open EarlyJoinPairedMarks (mainLabels rescueLabels)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
set_option Elab.async false
attribute [local irreducible] EarlyJoinGraphLedger.excess EarlyJoinHeightRates.side EarlyJoinHeightRates.ordinate
  EarlyJoinNormalPacket.NormalCatalogue.mainBook EarlyJoinNormalPacket.NormalCatalogue.rescueBook
  EarlyJoinNormalPacket.NormalCatalogue.savedMainGrade EarlyJoinPairPrices.primaryRate EarlyJoinRescuePrice.ticket

theorem proves {i} (s:State i) (b:Row) (h:EarlyJoinPairCell.Facts s b) (z:Geometry s) (p₀:Decision)
    (different:GraphIntersection.determinant (nativeHelper s) s.native≠0) (pay:EarlyJoinPairPrices.distinctOK b i p₀)
    (room:3≤savedMainGrade i) (small:b.off+b.cross<64)
    (safeM:(2*b.off-1)*(mainBook i).seedMass<p) (safeR:(2*(b.off+b.cross)-1)*(rescueBook i).seedMass<p)
    (nodeGuard:EarlyJoinOnTariff.NodeGuard p₀.main (EarlyJoinNormalGeometry.weight s) p₀.cutoff):
    s.labels.card≤EarlyJoinCertifiedCell.target := by
  classical
  let C:=z.pairData
  obtain ⟨rg,lg⟩:=EarlyJoinPairCell.distinct_bounds s b h z different
  obtain ⟨g,v,x,o⟩:=EarlyJoinPairCell.primary_bounds s b h z
  rcases pay with impossible|⟨legal,okay,cash⟩
  · exact (Nat.not_lt_of_ge (lg.trans (g.trans (min_le_right ..))) impossible).elim
  let rate:=EarlyJoinPairPrices.primaryRate b i p₀
  have owner:=EarlyJoinOwnedTariffs.owners s.F s.native C.main
  have actualLegal:EarlyJoinOnTariff.Legal p₀.main s.graph.graphDegree b.seedHi b.axisHi (b.gm i) (mainBook i).seedMass 2411 p₀.cutoff:=by
    rw [h.degree];exact legal
  have nativeFee:(C.main.onLabels).card≤rate.pay C.main.onEq:=by
    have counted:=EarlyJoinOnTariff.on_marks s.F (C.main.onSub.trans (EarlyJoinPairedMarks.main_sub s.pair)) s.crt s.native s.gp s.physical owner
      C.main.onProduct.primitive C.main.onProduct.separable (EarlyJoinGraphPartition.labels_root C.main).1 (b.gm i)
      (mainBook i).seedMass p₀.cutoff b.seedHi b.axisHi p₀.main actualLegal g (v.trans (min_le_right ..))
      h.seedHigh h.axisHigh s.lower s.higher nodeGuard s.nodes
      (fun y hy=>s.residues y (EarlyJoinPairedMarks.main_sub s.pair (C.main.onSub hy)))
    rw [h.degree] at counted
    simpa only [rate,EarlyJoinPairPrices.primaryRate] using counted
  have endBound (extra:ℕ) (pays:C.main.onLabels.card+extra≤rate.pay C.main.onEq)
      (res:(rescueLabels s.pair).card≤extra+(rescueBook i).ordinateCredit*C.rescueFull.natDegree+
        (rescueBook i).seedCredit*K1_14_4.seedDegree C.rescueFull+EarlyJoinPairPrices.rescueCharge b i p₀) :
      s.labels.card≤EarlyJoinCertifiedCell.target:=by
    have raw:(C.main.onLabels.card:ℤ)+extra≤rate.cash+rate.y*(C.main.onEq.natDegree:ℤ)+
        rate.seed*(K1_14_4.seedDegree C.main.onEq:ℤ)+rate.axis*(KoalaRect.axisDegree C.main.onEq 1:ℤ):=by
      unfold EarlyJoinPriceMethod.Rate.pay at pays
      exact_mod_cast pays
    have bound:=EarlyJoinDistinctCore.shared_invoice s.pair s.native C extra
      (off:=b.off) (low:=b.loPrimary) (hi:=b.gm i) (seedMax:=b.vm i) (axisMax:=(b.cap i).axis)
      (s.higher.trans (by decide))
      (s.mainGrade ▸ room) ((Nat.le_add_right ..).trans_lt small) safeM o lg g v x
      ((savedMainGrade i)^2+rate.cash:ℕ) rate.y rate.seed rate.axis (by positivity) (by
        push_cast;have positive:(0:ℤ)≤((savedMainGrade i:ℤ)^2):=sq_nonneg _;linarith only [raw,positive])
      (EarlyJoinPairPrices.rescueCharge b i p₀) res
    rw [s.mainGrade] at bound
    unfold EarlyJoinPairPrices.primaryCharge at cash
    exact Int.ofNat_le.mp (bound.trans cash)
  cases mode:p₀.rescue with
  | whole =>
    refine endBound 0 (by simpa only [Nat.add_zero] using nativeFee) ?_
    rw [Nat.zero_add]
    exact EarlyJoinDistinctPaymentRescue.whole s b z p₀ mode rg small safeR
  | intersection =>
    rw [mode] at okay
    by_cases node : EarlyJoinPairPrices.modeNode p₀.main=true
    · exact endBound C.rescue.onLabels.card (EarlyJoinDistinctPaymentNode.pays s b h z p₀ node legal nodeGuard)
        (EarlyJoinDistinctPaymentRescue.node_rescue s b h z p₀ mode node small safeR)
    · refine endBound 0 (by simpa only [Nat.add_zero] using nativeFee) ?_
      rw [Nat.zero_add]
      exact EarlyJoinDistinctPaymentRescue.graph_rescue s b h z p₀ mode node different
        (okay.resolve_left node) small safeR

end
end Research6969.EarlyJoinConfirmedDistinct
end Z6969Source2567

section Z6969Source2568
set_option autoImplicit true
namespace Research6969.EarlyJoinConfirmedSame
noncomputable section
open K1 (I p)
open K1_14 (Equation atX jetAt)
open K1_14_2_2_2_1 (seedDegree)
open Lower6960.Mid6971RescueGeometry (word)
open Research6966
open EarlyJoinHighPackets (State)
open EarlyJoinNormalGeometry (Geometry helper nativeHelper)
open EarlyJoinPairCell (Row)
open EarlyJoinPairPrices (Decision)
open EarlyJoinNormalPacket.NormalCatalogue (seed mainBook rescueBook savedMainGrade savedRescueGrade)
open EarlyJoinPairedMarks (rescueLabels)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

theorem proves {i} (s:State i) (b:Row) (h:EarlyJoinPairCell.Facts s b) (z:Geometry s) (p₀:Decision)
    (same:GraphIntersection.determinant (nativeHelper s) s.native=0) (pay:EarlyJoinPairPrices.sameOK b i p₀)
    (low:b.off<64) (safe:(2*b.off-1)*(mainBook i).seedMass<p)
    (nodeLow:∀fee,p₀.same=.node fee→EarlyJoinNormalGeometry.weight s<p₀.cutoff):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  classical
  let A:=nativeHelper s
  let C:=z.pairData
  have gp:=PhysicalHelperTariff.primitive s.prime s.slope
  have d0:=EarlyJoinNormalGeometry.helper_degree s
  have original:A.poly=s.H:=rfl
  obtain ⟨mdiv,rdiv,sum⟩:=EarlyJoinSameCore.degrees s.pair A s.native C gp s.gp original same s.product z.onWitness.1 z.offProduct
  obtain ⟨gc,sc,_⟩:=EarlyJoinPairCell.caps s b h z
  have rawOff:=z.offCap
  rw [h.control,h.degree] at rawOff
  have md:C.mainFull.natDegree≤b.off:=(natDegree_le_of_dvd mdiv z.offProduct.primitive.ne_zero).trans rawOff
  have rs:=JointProjection.measures C.rescuePr s.pair.bSrc s.pair.rescueActive s.pair.rescueOrigin
  have grade:C.rescueFull.natDegree≤b.gr i:=le_min
    ((natDegree_le_of_dvd rdiv z.onWitness.1.primitive.ne_zero).trans gc)
    ((rs.1.trans s.pair.rescueDegreeCap).trans_eq s.rescueGrade)
  have rv:K1_14_4.seedDegree C.rescueFull≤b.vr i:=le_min
    (((JointProjection.remainder (Or.inl z.onWitness.1) rdiv).2).trans sc) (rs.2.trans s.pair.boundsR)
  have lower:b.lowerGrade-b.off≤C.rescueFull.natDegree:=by have e:=h.gradeLow;omega
  have inc:=EarlyJoinSameCore.invoice s.pair s.native C (s.higher.trans (by decide)) low safe md lower grade rv
  have ph:131071+s.model.overhead≤(133482:ℤ):=EarlyJoinOnTariff.degree_bound s.higher
  cases tag:p₀.same with
  | impossible=>
    rw [EarlyJoinPairPrices.sameOK,tag] at pay
    have ⟨de,wd⟩:=HelperGraph.same_degrees A s.native gp s.gp same
    have deg:b.graph=2:=h.degree.symm.trans (de.symm.trans d0)
    have seedEq:seedDegree s.native.poly=seed i:=wd.symm.trans s.helperSeed
    rcases pay with wrong|tooSmall|tooLarge|tooMany
    · exact (wrong deg).elim
    · exact (Nat.not_lt_of_ge (h.seedLow.trans_eq seedEq) tooSmall).elim
    · cases hs:b.seedHi with
      | none=>simp [hs] at tooLarge
      | some v=>
        have u:=h.seedHigh v hs
        simp only [hs] at tooLarge
        omega
    · have g:=grade.trans (min_le_right ..)
      omega
  | marked=>
    rw [EarlyJoinPairPrices.sameOK,tag] at pay
    obtain ⟨small,char,paid⟩:=pay
    have count:=EarlyJoinThreeLedger.marked s.F (EarlyJoinPairedMarks.rescue_sub s.pair) (s.higher.trans (by decide))
      C.rescuePr.primitive C.rescuePr.separable (grade.trans_lt small)
      ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 grade) _) rv).trans_lt char) (EarlyJoinPairedMarks.native_rescue s.pair C.rescuePr)
    have rate:EarlyJoinThreeLedger.rate C.rescueFull.natDegree≤Near6969FactorPrice.rate (max 3 (b.gr i))+2*(b.gr i)-1:=
      (EarlyJoinPriceMethod.rate_mono grade).trans (by unfold EarlyJoinThreeLedger.rate;split <;>omega)
    have bigger:=(Nat.add_le_add (Nat.mul_le_mul_right (K1_14_4.seedDegree C.rescueFull) (Nat.mul_le_mul_right K1.p rate))
        (EarlyJoinPriceMethod.tail_mono grade))
    have nf:=(count.1.trans bigger).trans_eq (Nat.add_comm ..)
    have cd:=inc (EarlyJoinThreeLedger.tail (b.gr i)) 0 (JointLedger.coefficient (b.gr i)) (by
      simp only [Int.zero_mul,Int.add_zero];exact_mod_cast nf)
    exact_mod_cast cd.trans paid
  | surface=>
    rw [EarlyJoinPairPrices.sameOK,tag] at pay
    have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
    have sp:0<seed i:=by unfold seed;omega
    have sc:=NativeSurfaceCount.regular_equation s.F (EarlyJoinPairedMarks.rescue_sub s.pair) C.rescuePr.primitive.ne_zero A gp d0.ge sp
      (EarlyJoinNormalGeometry.helper_cap s) ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) ph (by decide:0<133482)
      (by decide) fit (by decide) (fun y hy=>(EarlyJoinPairedMarks.rescue_law s.pair A gp original hy).1)
      (fun y hy=>by simpa [NonlinearMarkRows.evaluate,NativeSurfaceCount.label,K1_14.graphEval,Polynomial.eval_map] using EarlyJoinPairedMarks.native_rescue s.pair C.rescuePr y hy)
      (fun y hy=>(EarlyJoinPairedMarks.rescue_law s.pair A gp original hy).2)
    have amount:=NativeSurfaceCount.round_price (bad:=0) (g:=C.rescueFull.natDegree) (v:=K1_14_4.seedDegree C.rescueFull)
      (u:=seed i) (r:=(helper s).graphDegree-1) (d:=133482) (a:=179720) (n:=Fintype.card I) (by simpa using sc)
    change (rescueLabels s.pair).card≤0+C.rescueFull.natDegree*(Checkpoint.MidJoinStockWords.Rates.seedWeight 133482 (seed i))^2+
      2*K1_14_4.seedDegree C.rescueFull*Checkpoint.MidJoinStockWords.Rates.seedWeight 133482 (seed i)*Checkpoint.MidJoinStockWords.Rates.ordWeight 133482 ((helper s).graphDegree-1) at amount
    rw [d0,EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq 133482 _ (by decide)] at amount
    have cd:=inc 0 ((EarlyJoinPairPrices.sx i)^2:ℕ) (2*EarlyJoinPairPrices.sx i*EarlyJoinPairPrices.sy:ℕ) (by
      simp only [Int.zero_add]
      exact_mod_cast amount.trans_eq (by dsimp [EarlyJoinPairPrices.sx,EarlyJoinPairPrices.sy,EarlyJoinPairPrices.d];ring))
    exact_mod_cast cd.trans pay
  | node fee=>
    rw [EarlyJoinPairPrices.sameOK,tag] at pay
    obtain ⟨quad,yes,char,ok,paid⟩:=pay
    have cert:=Checkpoint.EarlyJoinNode.family s.F (EarlyJoinPairedMarks.rescue_sub s.pair) rfl ((by decide:0<2334).trans_le s.lower) s.higher
      (by decide) s.physical (EarlyJoinOrdinaryCell.native_prime s.native s.gp) (NativeGraphMarks.slope_degree s.native s.gp)
      ((HelperWeightCap.native_degree s.native s.gp).trans (h.degree.trans quad)) char
      ((K1_14_2_2_2_1.seedDegree_le ..).mp (h.seedHigh _ (EarlyJoinOnTariff.selected yes))) s.nodes (fun z hz=>s.residues z (EarlyJoinPairedMarks.rescue_sub s.pair hz))
      (by intro z hz
          let ev:K1_14.Jet→+*K1_14.FX:=eval₂RingHom (eval₂RingHom (K1_14.graphEval (s.model.label z)) (atX (s.F.scalar z))) (atX (s.F.scalar z).derivative)
          exact (HelperGraph.same_mark A s.native gp s.gp same ev).mp ((EarlyJoinPairedMarks.rescue s.pair hz).1))
      (nodeLow fee tag) ok
    have cd:=inc fee 0 0 (by simp only [Int.zero_mul,Int.add_zero];exact_mod_cast cert)
    exact_mod_cast cd.trans paid

end
end Research6969.EarlyJoinConfirmedSame
end Z6969Source2568

section Z6969Source2569
set_option autoImplicit true
namespace Research6969.EarlyJoinThreeRule
open EarlyJoinPairCell (Row)
open EarlyJoinNormalPacket.NormalCatalogue (mainBook rescueBook)
open EarlyJoinHighPackets (State)
open EarlyJoinNormalGeometry (Geometry nativeHelper)
open Research6966
open Finset
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

def fee (b:Row) (n:Fin 18) (i k j:ℕ):ℤ:=
  let m:=mainBook n
  let r:=rescueBook n
  (m.fee:ℤ)+r.fee+EarlyJoinThreeLedger.debit (EarlyJoinThreeLedger.rate k*K1.p) (EarlyJoinThreeLedger.rate i)
    m.seedMass (b.vm n) (b.cap n).axis i k m.ordinateCredit m.seedCredit (EarlyJoinThreeLedger.tail i) (EarlyJoinThreeLedger.tail k)+
    EarlyJoinRescuePrice.ticket r j (EarlyJoinPairPrices.sx n) EarlyJoinPairPrices.sy

def check (b:Row) (n:Fin 18):Bool:=
  decide (b.upperGrade<64 ∧ (2*b.upperGrade-1)*(mainBook n).seedMass<K1.p ∧
      (2*b.upperGrade-1)*(rescueBook n).seedMass<K1.p) &&
  GradeTable.first (fun delta=>let grade:=b.lowerGrade+delta
    GradeTable.first (fun j=>GradeTable.first (fun k=>
      let i:=grade-(j+k)
      decide (j+k>grade ∨ i>b.gm n ∨ i<grade-b.off-b.cross ∨ fee b n i k j≤EarlyJoinCertifiedCell.target))
      (b.off+1)) (min (b.off+b.cross) grade+1)) (b.upperGrade+1-b.lowerGrade)

theorem proves {n} (s:State n) (b:Row) (h:EarlyJoinPairCell.Facts s b) (ok:check b n=true)
    (z:Geometry s) (distinct:GraphIntersection.determinant (nativeHelper s) s.native≠0):
    s.labels.card≤EarlyJoinCertifiedCell.target:=by
  have ⟨guards,check⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨small,mg,rg⟩:=of_decide_eq_true guards
  let C:=z.pairData
  let i:=C.main.onEq.natDegree
  let k:=C.three.off.natDegree
  let j:=C.three.rescue.natDegree
  let grade:=s.f.natDegree
  have eBounds:b.lowerGrade≤grade ∧ grade≤b.upperGrade:=⟨h.gradeLow,h.gradeHigh⟩
  have tsum:i+k+j=grade:=C.three.total_grade
  obtain ⟨gu,gv,ax,k₀⟩:=EarlyJoinPairCell.primary_bounds s b h z
  have kl:k≤b.off:=(Polynomial.natDegree_le_of_dvd C.three.off_dvd C.main.offProduct.primitive.ne_zero).trans k₀
  obtain ⟨jl,global⟩:=EarlyJoinPairCell.distinct_total s b h z distinct
  have ju:j≤b.off+b.cross:=(Polynomial.natDegree_le_of_dvd C.three.rescue_dvd C.rescuePr.primitive.ne_zero).trans jl
  have un:0<EarlyJoinNormalPacket.NormalCatalogue.seed n:=by unfold EarlyJoinNormalPacket.NormalCatalogue.seed;omega
  have d0:=EarlyJoinNormalGeometry.helper_degree s
  have upper':i≤b.gm n:=gu
  have eg : grade-b.off-b.cross ≤ i := by
    change grade ≤ i+b.off+b.cross at global
    omega
  have pt:=GradeTable.entry check (i:=grade-b.lowerGrade) (by omega)
  rw [Nat.add_sub_of_le eBounds.1] at pt
  have pj:=GradeTable.entry pt (i:=j) (show j<min (b.off+b.cross) grade+1 by omega)
  have pk:=of_decide_eq_true (GradeTable.entry pj (i:=k) (show k<b.off+1 by omega))
  have cost:fee b n i k j≤EarlyJoinCertifiedCell.target:=by
    have sub:grade-(j+k)=i:=by omega
    rw [sub] at pk
    rcases pk with x|x|x|x
    · omega
    · omega
    · omega
    · exact x
  have ph:131071+s.model.overhead≤(133482:ℤ):=by have d:=s.higher;omega
  have amount:=EarlyJoinThreeInvoice.charge s.pair (nativeHelper s) s.native C (PhysicalHelperTariff.primitive s.prime s.slope)
    rfl d0.ge un (EarlyJoinNormalGeometry.helper_cap s) s.product (h.gradeHigh.trans_lt small)
    ((Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 h.gradeHigh) _)).trans_lt mg)
    ((Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 h.gradeHigh) _)).trans_lt rg)
    (s.higher.trans (by decide)) ph (by decide) (by decide) (by decide) gv ax
  rw [d0,EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq 133482 _ (by decide)] at amount
  exact_mod_cast amount.trans cost

end Research6969.EarlyJoinThreeRule
end Z6969Source2569

section Z6969Source2570
set_option autoImplicit true
namespace Research6969.EarlyJoinPairProof
noncomputable section
open EarlyJoinHighPackets (State)
open EarlyJoinNormalGeometry (Geometry nativeHelper)
open EarlyJoinPairCell (Row)
open EarlyJoinPairPrices (Decision)
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def node (p:Decision):Bool:=
  EarlyJoinPairPrices.modeNode p.main || match p.same with | .node _=>true | _=>false

theorem price {i} (s:State i) (b:Row) (p:Decision) (facts:EarlyJoinPairCell.Facts s b)
    (cert:EarlyJoinPairPrices.valid b i p) (weight:node p=true→EarlyJoinNormalGeometry.weight s<p.cutoff):
    s.labels.card≤EarlyJoinCertifiedCell.target:=by
  obtain ⟨_,room,small,mc,rc,dist,same⟩:=cert
  obtain ⟨z⟩:=EarlyJoinNormalGeometry.geometry s
  by_cases eq:GraphIntersection.determinant (nativeHelper s) s.native=0
  · apply EarlyJoinConfirmedSame.proves s b facts z p eq same ((Nat.le_add_right ..).trans_lt small) mc
    intro fee atNode
    apply weight
    simp only [node,atNode,Bool.or_true]
  · apply EarlyJoinConfirmedDistinct.proves s b facts z p eq dist room small mc rc
    cases h:p.main <;>simp only [EarlyJoinOnTariff.NodeGuard,true_iff] <;>try trivial
    apply weight
    simp [node,h,EarlyJoinPairPrices.modeNode]

theorem three {i} (s:State i) (b:Row) (facts:EarlyJoinPairCell.Facts s b) (checked:EarlyJoinThreeRule.check b i=true)
    (different:b.graph≠2):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  obtain ⟨z⟩:=EarlyJoinNormalGeometry.geometry s
  apply EarlyJoinThreeRule.proves s b facts checked z
  intro same
  have eq:=(HelperGraph.same_degrees (nativeHelper s) s.native (Research6966.PhysicalHelperTariff.primitive s.prime s.slope) s.gp same).1
  exact different (facts.degree.symm.trans (eq.symm.trans (EarlyJoinNormalGeometry.helper_degree s)))

theorem excluded {i} (s:State i) (b:Row) (facts:EarlyJoinPairCell.Facts s b)
    (impossible:(b.cap i).grade<b.lowerGrade-b.off):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  obtain ⟨z⟩:=EarlyJoinNormalGeometry.geometry s
  obtain ⟨g,_,_⟩:=EarlyJoinPairCell.caps s b facts z
  have off:=z.offCap
  rw [facts.control,facts.degree] at off
  have total:=z.wholeGrade
  have large:=facts.gradeLow
  unfold EarlyJoinPairCell.Row.off at impossible
  omega

end
end Research6969.EarlyJoinPairProof
end Z6969Source2570

section Z6969Source2571
set_option autoImplicit true
namespace Research6969.EarlyJoinPairLeaves
open EarlyJoinPairRoute
open EarlyJoinPairCell (Row)
open EarlyJoinPairPrices (Decision)
open scoped Classical

theorem paired {i} (b:Row) (p:Decision) (result:EarlyJoinPairPrices.valid b i p) (wh:Option ℕ)
    (use:EarlyJoinPairProof.node p=true→wh=some p.cutoff) : Done i (of_row b wh):=by
  intro s h
  exact EarlyJoinPairProof.price s b p (facts h) result (fun yes=>h.wh _ (use yes))

theorem three {i} (b:Row) (checked:EarlyJoinThreeRule.check b i=true) (different:b.graph≠2) (wh:Option ℕ):
    Done i (of_row b wh):=by
  intro s h
  exact EarlyJoinPairProof.three s b (facts h) checked different

theorem excluded {i} (b:Row) (checked:(b.cap i).grade<b.lowerGrade-b.off) (wh:Option ℕ):
    Done i (of_row b wh):=by
  intro s h
  exact EarlyJoinPairProof.excluded s b (facts h) checked

end Research6969.EarlyJoinPairLeaves
end Z6969Source2571

end Merged_CP_EarlyJoinPairInvoices
