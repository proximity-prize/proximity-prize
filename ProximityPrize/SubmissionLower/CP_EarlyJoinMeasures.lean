import ProximityPrize.SubmissionLower.CP_EarlyJoinSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinPower
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockRows0_c77cf7ce9225d969
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockPhysical32_a582b04017a8037b
set_option Elab.async false

-- merge9 module CP_EarlyJoinOrdinary
section Merged_CP_EarlyJoinOrdinary

set_option Elab.async false

section Z6969Source0834
set_option autoImplicit true
namespace Research6969.EarlyJoinGraphLedger
noncomputable section
open Finset Polynomial
open K1 (K p)
open K1_14 (Equation)
open K1_14_3 (Surface)
open JointLedger (Book coefficient)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

theorem coefficient_mono : Monotone coefficient := by
  intro i j ij
  unfold coefficient
  apply Nat.mul_le_mul_right
  exact Nat.sub_le_sub_right (Nat.add_le_add (Near6969FactorPrice.rate_mono (max_le_max_left 3 ij))
    (Nat.mul_le_mul_left 2 ij)) _

theorem marked_fee {e n v grade:ℕ} (le:e≤n) (bound:e≤grade) (ge:3≤grade) :
    JointMarked.price e v≤(if n=0 then 0 else coefficient n)*v+grade^2 := by
  by_cases zero:e=0
  · simp [zero,JointMarked.price]
  · have npos:n≠0:=by omega
    rw [JointMarked.price,ite_eq_right zero,ite_eq_right npos,←Nat.mul_assoc]
    have tail:max 3 e-1≤grade:=(Nat.sub_le ..).trans (max_le ge bound)
    change coefficient e*v+(max 3 e-1)*e≤coefficient n*v+grade^2
    rw [pow_two]
    exact Nat.add_le_add (Nat.mul_le_mul_right v (coefficient_mono le)) (Nat.mul_le_mul tail bound)

end
end Research6969.EarlyJoinGraphLedger
end Z6969Source0834

section Z6969Source0848
set_option autoImplicit true
namespace Research6969.EarlyJoinOrdinaryGeometry
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation atX jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField Surface ProjectedProduct)
open Lower6960
open Mid6971RescueGeometry (Model Family OnSurface)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open JointLedger (Book)
open Finset Polynomial
open scoped Classical Differential
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D}
variable {m:Book} {gc:ℕ} (P:EarlyJoinPrefix.Packet F Crt m.fee m.ordinateCredit m.seedCredit gc m.seedMass)
abbrev remaining:=Γ\P.paid

theorem remaining_marks : ∀z∈remaining P,∃q∈P.parents,OnSurface F q z :=
  fun z hz=>(P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2

variable {G:Pade.Row SeedField} (N:Native G) {H J:Equation}
variable (S:Checkpoint.MidJoinStockLedger.OffFirst.Parts F (remaining P) P.parents N.poly P.projected H J)

theorem owners:NativeAffineRows.Owned F S.onLabels (NearBook.owning N.poly P.parents) N:=by
  intro z hz
  obtain ⟨q,hq,atQ⟩:=S.onSurface z hz
  exact ⟨q,hq,(mem_filter.mp hq).2,atQ⟩

theorem laws (gp:G.primitive):∀z∈S.onLabels,Checkpoint.MidJoinStockWords.WordRates.law F N z :=
  fun z hz=>by obtain ⟨_,_,hit,atQ⟩:=owners P N S z hz;exact NativeGraphMarks.mark_law N gp hit atQ

theorem invoice (hi:M.overhead.toNat≤2411) (degreeCap:3≤gc) (moff:JointProjection.Product (NearBook.outside N.poly P.parents) J)
    {off minG maxOn maxSeed:ℕ} (offDeg:J.natDegree≤off) (tiny:off<64) (safe:(2*off-1)*m.seedMass<p)
    (lower:minG≤P.projected.natDegree) (gd:S.onEq.natDegree≤maxOn) (seed:K1_14_4.seedDegree S.onEq≤maxSeed)
    (mode:Bool) (fixed y z:ℤ)
    (onCost:(S.onLabels.card:ℤ)≤(gc:ℤ)^2+fixed+y*S.onEq.natDegree+z*K1_14_4.seedDegree S.onEq):
    (Γ.card:ℤ)≤Checkpoint.MidJoinStockLedger.OrdinaryLedger.due m gc off minG maxOn maxSeed mode fixed y z := by
  let v:=K1_14_4.seedDegree J
  have cap:v≤m.seedMass:=((Nat.le_add_right ..).trans_eq S.seed).trans P.seed_cap
  have pay:=Checkpoint.EarlyJoinMarked.owned_count_eval F (S.offSub.trans sdiff_subset) (hi.trans (by decide)) J moff.primitive moff.separable
    (offDeg.trans_lt tiny) le_rfl ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 offDeg) _) cap).trans_lt safe)
    S.offRoots
  have tail:=pay.trans (EarlyJoinGraphLedger.marked_fee offDeg ((Nat.le_add_right ..).trans (S.degree.le.trans P.degree_cap)) degreeCap)
  have total:Γ.card≤P.paid.card+(S.onLabels.card+S.offLabels.card):=by
    rw [S.partition,Nat.add_comm]
    exact card_le_card_sdiff_add_card
  have prefixPaid:P.paid.card+m.ordinateCredit*(S.onEq.natDegree+J.natDegree)+
      m.seedCredit*(K1_14_4.seedDegree S.onEq+v)≤m.fee:=by
    rw [Nat.add_comm S.onEq.natDegree,S.degree]
    change _+m.seedCredit*(K1_14_4.seedDegree S.onEq+K1_14_4.seedDegree J)≤m.fee
    rw [Nat.add_comm (K1_14_4.seedDegree S.onEq),S.seed]
    exact P.bill
  have ground:minG≤S.onEq.natDegree+J.natDegree:=by rw [Nat.add_comm,S.degree];exact lower
  have seedCap:K1_14_4.seedDegree S.onEq+v≤m.seedMass:=by
    rw [Nat.add_comm];exact S.seed.le.trans P.seed_cap
  exact Checkpoint.MidJoinStockLedger.OrdinaryLedger.counts m gc off minG maxOn maxSeed mode fixed y z total prefixPaid offDeg ground gd seed seedCap
    onCost (by exact_mod_cast tail)

end
end Research6969.EarlyJoinOrdinaryGeometry
end Z6969Source0848

section Z6969Source0866
set_option autoImplicit true
namespace Research6969.EarlyJoinHeightRates

open Checkpoint.MidJoinStockWords.Rates (seedWeight ordWeight)

def ceilRatio (n d:ℕ) : ℕ := (-((-(n:ℤ))/(d:ℤ))).toNat
theorem ratio (n d:ℕ) : ceilRatio n d=⌈(n:ℚ)/d⌉₊ := by
  rw [←Int.ceil_toNat,Rat.ceil_natCast_div_natCast]
  rfl
def affineFee (d w : ℕ) : ℕ :=
  K1.p*w+(3*(d*w)^2*(262144-d)^3)/(179720-d)^3


def side (d u:ℕ):ℕ:=ceilRatio (2*262144*d*u) 179720+4
def ordinate (d r:ℕ):ℕ:=ceilRatio (2*262144*d*r*(179720-d)+(262144-d)*179720) (179720*(179720-d))+4

theorem side_eq (d u:ℕ):seedWeight d u=side d u:=by
  unfold seedWeight side MarkedAdaptive.price
  rw [show Fintype.card K1.I=262144 from Fintype.card_fin (2^18),ratio]
  congr 2
  push_cast
  ring

theorem ordinate_eq (d r:ℕ) (gap:d<179720):ordWeight d r=ordinate d r:=by
  unfold ordWeight ordinate MarkedAdaptive.price
  rw [show Fintype.card K1.I=262144 from Fintype.card_fin (2^18),ratio]
  congr 2
  have pos:0<179720-d:=by omega
  have nz:((179720-d:ℕ):ℚ)≠0:=by exact_mod_cast pos.ne'
  push_cast
  field_simp [nz]
  <;> ring

end Research6969.EarlyJoinHeightRates
end Z6969Source0866

section Z6969Source0867
set_option autoImplicit true
namespace Research6969.EarlyJoinOrdinaryCell
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation L FX atX jetAt)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Parent Surface SeedField ProjectedProduct)
open Lower6960
open Mid6971RescueGeometry (Model Family OnSurface word)
open Research6966
open PadeNativeQuotient (Native)
open JointLedger (Book)
open Finset Polynomial
open scoped Classical Differential
set_option maxRecDepth 13000
set_option maxHeartbeats 2000000

inductive Method where | excluded | marked | affine | surface | ambient | node (fee cutoff:ℕ)
deriving DecidableEq
structure Row (first last:ℕ) where
  lowerGrade:ℕ
  upperGrade:ℕ
  content:ℕ
  graph:ℕ
  lowerSeed:ℕ
  upperSeed:Option ℕ
  weight:ℕ
  sources:List (Checkpoint.MidJoinStockBounds.Source first last)
  method:Method
abbrev target:ℕ:=274779277239088019

def Row.off {l h} (b:Row l h):=b.content-b.graph
def Row.cap {l h} (b:Row l h) (m:Book):=Checkpoint.MidJoinStockBounds.run b.graph b.lowerSeed b.weight b.upperSeed b.sources ⟨b.upperGrade,m.seedMass⟩
def Row.width {l h} (b:Row l h):=b.upperSeed.getD 0
def Row.x {l h} (b:Row l h):=EarlyJoinHeightRates.side (131071+h) b.width
def Row.y {l h} (b:Row l h):=EarlyJoinHeightRates.ordinate (131071+h) (b.graph-1)
def Row.bad {l h} (b:Row l h):=(2*b.graph-1)*((p+1)*b.width)

def Row.check {l h} (b:Row l h) (m:Book) (G:ℕ):Prop:=
  let c:=b.cap m
  let pay:=Checkpoint.MidJoinStockLedger.OrdinaryLedger.due m G b.off b.lowerGrade c.grade c.seed
  b.content<b.lowerGrade ∧ 3≤G ∧ b.off<64 ∧ (2*b.off-1)*m.seedMass<p ∧
  match b.method with
  | .excluded=>c.grade<b.lowerGrade-b.off
  | .marked=>c.grade<64 ∧ (2*c.grade-1)*c.seed<p ∧ pay true (c.grade^2:ℕ) 0 (JointLedger.coefficient c.grade)≤target
  | .affine=>b.graph=1 ∧ b.upperSeed.isSome=true ∧ max 1 b.width<p ∧
      pay true (EarlyJoinHeightRates.affineFee (131071+h) (max 1 b.width)) 0 0≤target
  | .surface=>2≤b.graph ∧ b.upperSeed.isSome=true ∧ (2*b.graph-1)*b.width<p ∧
      pay false b.bad (b.x^2:ℕ) (2*b.x*b.y:ℕ)≤target
  | .ambient=>2≤b.graph ∧ b.upperSeed.isSome=true ∧ (2*b.graph-1)*b.width<p ∧
      pay true (b.bad+3*b.y*b.x^2:ℕ) 0 0≤target
  | .node fee cutoff=>b.graph=2 ∧ b.upperSeed.isSome=true ∧ 3*b.width<p ∧ Checkpoint.EarlyJoinNode.Valid h b.width cutoff fee ∧
      pay true fee 0 0≤target

instance {l h} (b:Row l h) (m:Book) (G:ℕ):Decidable (b.check m G):=by
  unfold Row.check;cases b.method <;>infer_instance

def lowBranch (m:Method) (wt:ℕ):Prop:=match m with | .node _ cutoff=>wt<cutoff | _=>True

theorem native_prime {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive):Prime N.poly:=by
  classical
  let _:=UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
  let _:=UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  letI : UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  exact (NativeWitnessBank.irreducible N gp).prime

theorem Row.proves {first last} (b:Row first last) {m:Book} {GCap:ℕ} (ok:b.check m GCap)
    {u del} {M:Model u del} {Γ} (F:Family M Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D)
    (P:EarlyJoinPrefix.Packet F Crt m.fee m.ordinateCredit m.seedCredit GCap m.seedMass)
    (start:2334≤first) (stop:last≤2411) (lo:first≤M.overhead.toNat) (hi:M.overhead.toNat≤last)
    (pr:ProjectedProduct P.parents P.projected) (e:b.lowerGrade≤P.projected.natDegree) (E:P.projected.natDegree≤b.upperGrade)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (a:G.graphDegree=b.graph)
    (ctrl:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) b.content)
    (lower:b.lowerSeed≤seedDegree N.poly) (upper:∀v,b.upperSeed=some v→seedDegree N.poly≤v)
    (phys:HelperPhysicalModel.Model Crt N.poly)
    (weight:b.weight≤RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw)
    (branch:lowBranch b.method (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw))
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈Γ,MarkResidues D (M.label z) (F.scalar z)): Γ.card≤target:=by
  classical
  obtain ⟨thresh,gc,offSmall,offChar,pay⟩:=ok
  obtain ⟨onEq,J,seen,off,offBound,total⟩:=NearTerminal.partition P.geo pr b.content (thresh.trans_le e) N gp ctrl
  obtain ⟨S⟩:=Checkpoint.MidJoinStockLedger.OffFirst.parts F P.parents N.poly (Or.inl pr) (Or.inl seen.1) off (EarlyJoinOrdinaryGeometry.remaining_marks P)
  let d:=131071+last
  let c:=b.cap m
  have safe:M.overhead.toNat≤2411:=hi.trans stop
  have age:0<M.overhead.toNat:=by omega
  have gcop:∀q∈NearBook.owning N.poly P.parents,Parent q:=fun q h=>P.geo q (mem_filter.mp h).1
  have passes:=fun q (h:q∈NearBook.owning N.poly P.parents)=>P.terminal q (mem_filter.mp h).1
  have ytop: onEq.natDegree≤P.projected.natDegree:=NearTerminal.subset_degree (filter_subset ..) seen.1 pr
  have topDiv:onEq∣P.projected:=NativeOrdinateMass.divides_of_member seen.1 (fun q h=>pr.vanishes q (mem_filter.mp h).1)
  have topSeed:K1_14_4.seedDegree onEq≤m.seedMass:=((JointProjection.remainder (Or.inl pr) topDiv).2).trans P.seed_cap
  obtain ⟨gcap,vcap⟩:=Checkpoint.MidJoinStockBounds.sound b.sources Crt (word M) age (by omega) lo hi gcop passes N gp a
    seen lower upper phys weight (⟨b.upperGrade,m.seedMass⟩:Checkpoint.MidJoinStockBounds.Cap) (ytop.trans E) topSeed
  change onEq.natDegree≤c.grade at gcap
  change K1_14_4.seedDegree onEq≤c.seed at vcap
  have yg: S.onEq.natDegree≤c.grade:=(natDegree_le_of_dvd S.divides seen.1.primitive.ne_zero).trans gcap
  have vz: K1_14_4.seedDegree S.onEq≤c.seed:=((JointProjection.remainder (Or.inl seen.1) S.divides).2).trans vcap
  rw [a] at offBound
  have endD:131071+M.overhead≤(d:ℤ):=by dsimp [d];omega
  have dp:0<d:=by dsimp [d];omega
  have gap:d<179720:=by dsimp [d];omega
  have tame:d<p:=by change 131071+last<2130706433;omega
  have within:S.onLabels⊆Γ:=S.onSub.trans sdiff_subset
  have laws:=EarlyJoinOrdinaryGeometry.laws P N S gp
  have cover:=EarlyJoinOrdinaryGeometry.owners P N S
  have value (yes:b.upperSeed.isSome=true):seedDegree N.poly≤b.width:=
    upper _ (by cases hs:b.upperSeed <;>simp_all [Row.width])
  have spend (mode:Bool) (K₀ y z:ℤ) (on:(S.onLabels.card:ℤ)≤K₀+y*S.onEq.natDegree+z*K1_14_4.seedDegree S.onEq)
      (paid:Checkpoint.MidJoinStockLedger.OrdinaryLedger.due m GCap b.off b.lowerGrade c.grade c.seed mode K₀ y z ≤target):Γ.card≤target:=by
    have fee:=EarlyJoinOrdinaryGeometry.invoice P N S safe gc off offBound offSmall offChar e yg vz mode K₀ y z (by
      have pos:(0:ℤ)≤(GCap:ℤ)^2:=sq_nonneg _
      linarith only [on,pos])
    exact_mod_cast fee.trans paid
  cases tag:b.method with
  | excluded=>
    rw [tag] at pay
    change c.grade<b.lowerGrade-(b.content-b.graph) at pay
    omega
  | marked=>
    rw [tag] at pay
    obtain ⟨legal,char,paid⟩:=pay
    have counted:=Checkpoint.EarlyJoinMarked.owned_count_eval F within (safe.trans (by decide)) S.onEq S.primitive S.separable (yg.trans_lt legal) le_rfl
      ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 yg) _) vz).trans_lt char) S.onRoots
    have degreeCap:S.onEq.natDegree≤GCap:=((Nat.le_add_left ..).trans_eq S.degree).trans P.degree_cap
    have marked:=counted.trans (EarlyJoinGraphLedger.marked_fee yg degreeCap gc)
    have cost:=EarlyJoinOrdinaryGeometry.invoice P N S safe gc off offBound offSmall offChar e yg vz true (c.grade^2:ℕ) 0
      (JointLedger.coefficient c.grade) (by
        by_cases zero:c.grade=0
        · have no:S.onEq.natDegree=0:=by omega
          have cnt:S.onLabels.card=0:=Nat.eq_zero_of_le_zero (by simpa [no,JointMarked.price] using counted)
          rw [cnt];positivity
        · rw [if_neg zero] at marked
          have ma:(S.onLabels.card:ℤ)≤JointLedger.coefficient c.grade*(K1_14_4.seedDegree S.onEq:ℤ)+(GCap:ℤ)^2:=by exact_mod_cast marked
          have sq:(0:ℤ)≤(c.grade:ℤ)^2:=sq_nonneg _
          push_cast
          linarith only [ma,sq])
    exact_mod_cast cost.trans paid
  | affine=>
    rw [tag] at pay
    obtain ⟨lin,yes,char,paid⟩:=pay
    have cap:= (K1_14_2_2_2_1.seedDegree_le ..).mp ((value yes).trans (le_max_right 1 b.width))
    have bound:∀j i,(N.poly.coeff j).coeff i∈MvPolynomial.restrictWeightAtMost (fun _=>1) (max 1 b.width):=by
      intro j i;apply MvPolynomial.mem_restrictWeightAtMost.mpr;intro v hv
      rw [←Finsupp.degree_eq_weight_one];exact (MvPolynomial.le_totalDegree hv).trans (cap j i)
    have all:=NativeAffineTariff.price_floor F within N gp (a.trans lin) _ (by omega) bound char d endD tame dp gap (by decide) cover
    apply spend _ _ _ _ _ paid
    simpa only [d,Int.zero_mul,Int.add_zero] using (show (S.onLabels.card:ℤ)≤(EarlyJoinHeightRates.affineFee d (max 1 b.width):ℤ) by exact_mod_cast all)
  | surface=>
    rw [tag] at pay
    obtain ⟨nl,yes,char,paid⟩:=pay
    have bound:=(K1_14_2_2_2_1.seedDegree_le ..).mp (value yes)
    have root z (hz:z∈S.onLabels):Checkpoint.MidJoinStockWords.WordRates.ev F z S.onEq=0:=by
      simpa [Checkpoint.MidJoinStockWords.WordRates.ev,Research6966.NonlinearMarkRows.evaluate,NativeSurfaceCount.label,K1_14.graphEval,Polynomial.eval_map] using S.onRoots z hz
    have all:=Checkpoint.MidJoinStockWords.WordRates.on_surface F N gp (nl.trans_eq a.symm) bound (a ▸ char) within endD dp gap tame S.nz laws root
    rw [a,EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq d _ gap] at all
    apply spend _ _ _ _ _ paid
    exact_mod_cast all.trans_eq (by dsimp [Row.bad,Row.x,Row.y,d];ring)
  | ambient=>
    rw [tag] at pay
    obtain ⟨nl,yes,char,paid⟩:=pay
    have all:=Checkpoint.MidJoinStockWords.WordRates.ambient F N gp (nl.trans_eq a.symm) ((K1_14_2_2_2_1.seedDegree_le ..).mp (value yes))
      (a ▸ char) within endD dp gap tame laws
    rw [a,EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq d _ gap] at all
    apply spend _ _ _ _ _ paid
    simpa [Row.bad,Row.x,Row.y,d] using (show (S.onLabels.card:ℤ)≤
      ((b.bad+3*b.y*b.x^2:ℕ):ℤ) by exact_mod_cast all)
  | node fee cutoff=>
    rw [tag] at pay branch
    obtain ⟨q,yes,char,ok,paid⟩:=pay
    have source:=Checkpoint.EarlyJoinNode.family F within rfl age hi (stop.trans (by decide)) phys (native_prime N gp) (NativeGraphMarks.slope_degree N gp)
      ((HelperWeightCap.native_degree N gp).trans (a.trans q)) char ((K1_14_2_2_2_1.seedDegree_le ..).mp (value yes))
      nodes (fun z hz=>res z (within hz)) (by intro z hz;obtain ⟨p,hp,hit,atQ⟩:=cover z hz;exact atQ N.poly hit) branch ok
    apply spend _ _ _ _ _ paid
    simpa using (show (S.onLabels.card:ℤ)≤fee by exact_mod_cast source)

end
end Research6969.EarlyJoinOrdinaryCell
end Z6969Source0867

section Z6969Source0870
set_option autoImplicit true
namespace Research6969.EarlyJoinOrdinaryRoute
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L)
open K1_14_1 (CRTLift PoleData MarkResidues poleProduct)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface SeedField ProjectedProduct)
open Lower6960
open Mid6971RescueGeometry (Model Family word)
open Research6966
open JointLedger (Book)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

structure Context (first last:ℕ) (m:Book) (g:ℕ) where
  words:P1.Words
  del:Finset I
  model:Model words del
  labels:Finset K
  family:Family model labels
  poles:PoleData model.overhead.toNat
  crt:CRTLift poles
  packet:EarlyJoinPrefix.Packet family crt m.fee m.ordinateCredit m.seedCredit g m.seedMass
  projected:ProjectedProduct packet.parents packet.projected
  nonempty:packet.parents.Nonempty
  graph:Pade.Row SeedField
  native:PadeNativeQuotient.Native graph
  primitive:graph.primitive
  physical:HelperPhysicalModel.Model crt native.poly
  content:ℕ
  control:Pade.Controls (graph.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets packet.parents) content
  starts:2334≤first
  stops:last≤2411
  lowHeight:first≤model.overhead.toNat
  highHeight:model.overhead.toNat≤last
  nodes:∀i:I,(poleProduct poles).eval (algebraMap K L (K1.node i))≠0
  residues:∀z∈labels,MarkResidues poles (model.label z) (family.scalar z)

structure Region where
  gradeLo:ℕ
  gradeHi:ℕ
  content:ℕ
  graph:ℕ
  lowSeed:ℕ
  highSeed:Option ℕ
deriving DecidableEq

def region {first last} (x:EarlyJoinOrdinaryCell.Row first last):Region:=
  ⟨x.lowerGrade,x.upperGrade,x.content,x.graph,x.lowerSeed,x.upperSeed⟩

def Matches {first last m g} (x:Context first last m g) (r:Region):Prop:=
  r.gradeLo≤x.packet.projected.natDegree ∧ x.packet.projected.natDegree≤r.gradeHi ∧ x.content=r.content ∧
  x.graph.graphDegree=r.graph ∧ r.lowSeed≤seedDegree x.native.poly ∧ ∀v,r.highSeed=some v→seedDegree x.native.poly≤v

abbrev Done (first last:ℕ) (m:Book) (g:ℕ) (r:Region):Prop:=
  ∀x:Context first last m g,Matches x r→x.labels.card≤EarlyJoinOrdinaryCell.target

def baseline (last degree:ℕ):ℕ:=degree*(131071-last)-1
def actualWeight {first last m g} (x:Context first last m g):=
  RawPhysicalDegree.weight (131071-x.model.overhead.toNat) (131071-x.model.overhead.toNat-1) x.physical.raw

theorem base {first last m g} (x:Context first last m g):baseline last x.graph.graphDegree≤actualWeight x:=by
  have step:x.model.overhead.toNat<131071:=x.highHeight.trans_lt (x.stops.trans_lt (by decide))
  have raw:=HelperWeightCap.weight_lower x.physical x.native.primitive.ne_zero (131071-x.model.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree x.native x.primitive,NativeGraphMarks.slope_degree x.native x.primitive] at raw
  have mul:=Nat.mul_le_mul_right x.graph.graphDegree (Nat.sub_le_sub_left x.highHeight 131071)
  unfold baseline actualWeight
  rw [Nat.mul_comm x.graph.graphDegree]
  omega

def Free (m:EarlyJoinOrdinaryCell.Method):Prop:=match m with | .node _ _=>False | _=>True
def Below (m:EarlyJoinOrdinaryCell.Method) (cut:ℕ):Prop:=match m with | .node _ c=>cut≤c | _=>True
instance (m:EarlyJoinOrdinaryCell.Method):Decidable (Free m):=by cases m <;> unfold Free <;> infer_instance
instance (m:EarlyJoinOrdinaryCell.Method) (cut:ℕ):Decidable (Below m cut):=by cases m <;> unfold Below <;> infer_instance
private theorem free_at {m w} (f:Free m):EarlyJoinOrdinaryCell.lowBranch m w:=by cases m <;>simp_all [Free,EarlyJoinOrdinaryCell.lowBranch]
private theorem below_at {m cut w} (f:Below m cut) (lt:w<cut):EarlyJoinOrdinaryCell.lowBranch m w:=by
  cases m <;>simp_all [Below,EarlyJoinOrdinaryCell.lowBranch] <;>omega

theorem apply_row {first last m g} (x:Context first last m g) (b:EarlyJoinOrdinaryCell.Row first last)
    (ok:b.check m g) (facts:Matches x (region b)) (w:b.weight≤actualWeight x)
    (allowed:EarlyJoinOrdinaryCell.lowBranch b.method (actualWeight x)):x.labels.card≤EarlyJoinOrdinaryCell.target:=by
  obtain ⟨lo,hi,ct,a,low,upper⟩:=facts
  change x.content=b.content at ct
  exact b.proves ok x.family x.crt x.packet x.starts x.stops x.lowHeight x.highHeight x.projected lo hi x.native x.primitive
    a (by rw [←ct];exact x.control) low upper x.physical w allowed x.nodes x.residues

theorem plain {first last m g} (b:EarlyJoinOrdinaryCell.Row first last) (ok:b.check m g)
    (weight:b.weight≤baseline last b.graph) (free:Free b.method):Done first last m g (region b):=by
  intro x h
  have deg:x.graph.graphDegree=b.graph:=h.2.2.2.1
  exact apply_row x b ok h (weight.trans (deg ▸ base x)) (free_at free)

theorem physical {first last m g} (b c:EarlyJoinOrdinaryCell.Row first last) (ok:b.check m g) (more:c.check m g)
    (eq:region b=region c) (cut:ℕ) (weight:b.weight≤baseline last b.graph) (above:c.weight≤cut)
    (less:Below b.method cut) (free:Free c.method):Done first last m g (region b):=by
  intro x h
  have deg:x.graph.graphDegree=b.graph:=h.2.2.2.1
  by_cases low:actualWeight x<cut
  · exact apply_row x b ok h (weight.trans (deg ▸ base x)) (below_at less low)
  · exact apply_row x c more (eq ▸ h) (above.trans (by omega)) (free_at free)

theorem power {first last m g} (r:Region) (wt:ℕ) {ends:List ℕ} (floor:wt≤baseline last r.graph)
    (cert:Checkpoint.MidJoinStockWindow.Cover (Checkpoint.EarlyJoinPower.PowerExclusion.Positive (Checkpoint.EarlyJoinPower.PowerSheets.entry r.gradeLo r.graph
        (r.content-r.graph) r.lowSeed wt)) last first ends)
    (large:0<r.gradeLo) (many:2*r.graph-1<r.gradeLo-(r.content-r.graph)) (fits:r.graph≤r.content):
    Done first last m g r:=by
  intro x h
  obtain ⟨lo,_,ct,a,seed,_⟩:=h
  have weights:wt≤actualWeight x:=floor.trans (a ▸ base x)
  have eq:r.content-r.graph+r.graph=x.content:=(Nat.sub_add_cancel fits).trans ct.symm
  exact (Checkpoint.EarlyJoinPower.PowerSheets.prohibit_on cert x.starts x.stops large many x.crt (word x.model) x.lowHeight x.highHeight
    x.packet.parents x.nonempty x.packet.geo x.packet.terminal x.projected lo x.native x.primitive a x.physical weights seed
    (eq ▸ x.control)).elim

/-- The following cells cover all integer seed degrees from `lo` upwards. -/
def Tail (first last:ℕ) (m:Book) (g e top c a lo:ℕ):Prop:=
  Done first last m g ⟨e,top,c,a,lo,none⟩

theorem join {first last m g e top c a lo hi} (left:Done first last m g ⟨e,top,c,a,lo,some hi⟩)
    (tail:Tail first last m g e top c a (hi+1)):Tail first last m g e top c a lo:=by
  intro x h
  obtain ⟨l,t,ct,graph,seed,_⟩:=h
  by_cases atLeft:seedDegree x.native.poly≤hi
  · exact left x ⟨l,t,ct,graph,seed,fun v eq=>by have same:hi=v:=Option.some.inj eq;simpa [←same] using atLeft⟩
  · exact tail x ⟨l,t,ct,graph,by change hi+1≤seedDegree x.native.poly;omega,by simp⟩

end
end Research6969.EarlyJoinOrdinaryRoute
end Z6969Source0870

section Z6969Source0871
set_option autoImplicit true
namespace Research6969.EarlyJoinOrdinary
noncomputable section
open Finset Polynomial
open K1 (K p)
open K1_14 (Equation jetAt atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface SeedField ProjectedProduct Parent)
open Lower6960.Mid6971RescueGeometry (Model Family OnSurface word)
open Research6966
open JointLedger (Book markedDebit)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem small {u del} {M:Model u del} {Γ} (F:Family M Γ) (hi:M.overhead.toNat≤2411) (paid:Finset K)
    {parents:Finset Surface} {f:Equation} (pr:JointProjection.Product parents f)
    (cover:∀z∈Γ,z∈paid ∨ ∃q∈parents,OnSurface F q z)
    (m:Book) (bill:paid.card+m.ordinateCredit*f.natDegree+m.seedCredit*K1_14_4.seedDegree f≤m.fee)
    (vCap:K1_14_4.seedDegree f≤m.seedMass) {e limit:ℕ} (grade:f.natDegree≤e) (small:e<64)
    (guard:(2*e-1)*m.seedMass<p) (table:∀i:Fin (e+1),m.fee+markedDebit m i.val≤limit+m.ordinateCredit*i.val):
    Γ.card≤limit:=by
  classical
  let S:=Γ\paid
  have sub:S⊆Γ:=sdiff_subset
  have words:=Checkpoint.EarlyJoinMarked.owned_count_eval F sub (hi.trans (by decide)) f pr.primitive pr.separable (grade.trans_lt small) le_rfl
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 grade) _) vCap).trans_lt guard) (by
      intro z hz
      obtain ⟨q,hq,on⟩:=(cover z (sub hz)).resolve_left (mem_sdiff.mp hz).2
      simpa [jetAt,Polynomial.eval_map] using on (C f) (pr.vanishes hq))
  have count:=words.trans (JointLedger.marked_le m f.natDegree _ vCap)
  have pay:=table ⟨f.natDegree,by omega⟩
  change m.fee+markedDebit m f.natDegree≤limit+m.ordinateCredit*f.natDegree at pay
  have total:Γ.card≤S.card+paid.card:=card_le_card_sdiff_add_card
  omega

theorem choose_graph {u del} {M:Model u del} {Γ} (F:Family M Γ) {D:PoleData M.overhead.toNat}
    (Crt:CRTLift D) (lo:2334≤M.overhead.toNat) (hi:M.overhead.toNat≤2411)
    {S:Finset Surface} {f:Equation} (pr:JointProjection.Product S f) (large:22≤f.natDegree)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt (word M) 179720 SpreadCatalogue.shape q):
    ∃G:Pade.Row SeedField, G.primitive ∧ G.graphDegree≤Checkpoint.EarlyJoinSpread.maxGraph (Checkpoint.EarlyJoinSpread.band f.natDegree) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S)
        (Checkpoint.EarlyJoinSpread.content (Checkpoint.EarlyJoinSpread.band f.natDegree)):=by
  rcases pr with pr|⟨_,rfl⟩
  · have yes:S.Nonempty:=by
      by_contra no
      have dv:=NativeOrdinateMass.divides_of_member (D:=1) pr (fun q h=>False.elim (no ⟨q,h⟩))
      have zero:=natDegree_le_of_dvd dv (one_ne_zero:(1:Equation)≠0)
      simp only [natDegree_one] at zero
      omega
    exact Checkpoint.EarlyJoinSpread.graph_above_twenty_one Crt (word M) lo hi S yes geo pass pr large
  · simp at large

end
end Research6969.EarlyJoinOrdinary
end Z6969Source0871
section Z6969Source0873
set_option autoImplicit true
namespace Research6969.EarlyJoinOrdinaryPackets
noncomputable section
open Finset Polynomial
open K1 (p)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField ProjectedProduct)
open Lower6960
open Mid6971RescueGeometry (Model Family)
open Research6966
open JointLedger (Book markedDebit)
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

abbrev limit:ℕ:=274779277239088019
abbrev middle:Book:=⟨231373953658241386,6105,131528572298280,1592972508796⟩
abbrev near:Book:=⟨234329630343844473,6143,133994566145700,1590006772040⟩

def prices (b:Book) (cap:ℕ):Bool:=GradeTable.first (fun e=>decide
  (b.fee+markedDebit b e≤limit+b.ordinateCredit*e)) (cap+1)

theorem reduce {u del} {M:Model u del} {Γ} (F:Family M Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D)
    (lo:2334≤M.overhead.toNat) (hi:M.overhead.toNat≤2411) (b:Book) (e:ℕ)
    (P:EarlyJoinPrefix.Packet F Crt b.fee b.ordinateCredit b.seedCredit e b.seedMass)
    (safe:41*b.seedMass<p) (ok:prices b 21=true) :
    Γ.card≤limit ∨ ProjectedProduct P.parents P.projected ∧ 22≤P.projected.natDegree ∧
      ∃G:Pade.Row SeedField,G.primitive ∧ G.graphDegree≤Checkpoint.EarlyJoinSpread.maxGraph (Checkpoint.EarlyJoinSpread.band P.projected.natDegree) ∧
        Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents)
          (Checkpoint.EarlyJoinSpread.content (Checkpoint.EarlyJoinSpread.band P.projected.natDegree)):=by
  by_cases low:P.projected.natDegree≤21
  · apply Or.inl
    exact EarlyJoinOrdinary.small F hi P.paid P.project P.cover b P.bill P.seed_cap low (by decide) safe
      (fun i=>of_decide_eq_true (GradeTable.entry ok i.isLt))
  · have large:22≤P.projected.natDegree:=by omega
    have pick:=EarlyJoinOrdinary.choose_graph F Crt lo hi P.project large P.geo P.terminal
    rcases P.project with actual|⟨_,zero⟩
    · exact Or.inr ⟨actual,large,pick⟩
    · rw [zero,natDegree_one] at large
      omega


end
end Research6969.EarlyJoinOrdinaryPackets
end Z6969Source0873

end Merged_CP_EarlyJoinOrdinary

-- merge9 module CP_EarlyJoinMeasures
section Merged_CP_EarlyJoinMeasures

set_option Elab.async false

section Z6969Source0857
set_option autoImplicit true
namespace Research6969.EarlyJoinMeasuredBound
noncomputable section
open K1_14 (Jet Equation Shape L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (SeedField Surface Parent)
open Research6966
open PadeNativeQuotient (Native)
open Checkpoint.MidJoinStockWindow (Request Cover Triangular Rectangle)
open Finset
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

inductive Kind where | triangle | either (side:ℕ)
deriving DecidableEq

structure Test where
  source:Request
  kind:Kind
  fits:Checkpoint.MidJoinStockWindow.TerminalWitness.Fits source 2334 2411 SpreadCatalogue.shape
  verified:match kind with
    | .triangle=>∃ends,Cover (Triangular source) 2411 2334 ends
    | .either side=>side≤source.shape.U ∧ ∃ends,Cover (Rectangle source side) 2411 2334 ends

def Test.seedFloor (t:Test):ℕ:=match t.kind with
  | .triangle=>t.source.seed
  | .either _=>2*t.source.seed-1

def Test.degreeCap (t:Test):ℕ:=(t.source.shape.B+(t.source.jet-1)*t.source.shape.J)/(t.source.reserve+1)
def Test.totalCap (t:Test) (u:ℕ):ℕ:=(t.source.shape.U+t.source.shape.J*u)/(t.source.reserve+1)

theorem Test.bounds (t:Test) {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (lo:2334≤h) (hi:h≤2411) {S:Finset Surface} (geo:∀q∈S,Parent q)
    (pass:∀q∈S,TerminalBanks.Pass Crt word 179720 SpreadCatalogue.shape q)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (actual:G.graphDegree=t.source.jet)
    {H:Equation} (on:NativeWitnessBank.witnessed N S H) (low:t.seedFloor≤seedDegree N.poly)
    (positive:0<seedDegree N.poly) (phys:HelperPhysicalModel.Model Crt N.poly)
    (weight:t.source.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw):
    H.natDegree≤t.degreeCap ∧ (t.kind=.triangle → ∀u,seedDegree N.poly≤u→K1_14_4.seedDegree H≤t.totalCap u) := by
  have uses:=Checkpoint.EarlyJoinRect.seeded_of_positive positive
  have cut (n a b:ℕ) (bound:(t.source.reserve+1)*n≤a+b):n≤(a+b)/(t.source.reserve+1):=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa [Nat.mul_comm n] using bound)
  have checked:=t.verified
  cases mode:t.kind with
  | triangle=>
    rw [mode] at checked
    obtain ⟨ends,cert⟩:=checked
    have sl:t.source.seed≤seedDegree N.poly:=by simpa [Test.seedFloor,mode] using low
    have applyAt (v:ℕ) (bound:seedDegree N.poly≤v):=
      Checkpoint.MidJoinStockWindow.TerminalWitness.triangular t.fits cert lo hi (by omega) (by omega) Crt word N gp phys on actual uses weight sl
        (fun j i=>(K1_14_2_2_2_1.seedDegree_le ..).mp bound j i) geo pass
    have deg:=(applyAt _ le_rfl).1
    rw [actual] at deg
    exact ⟨cut _ _ _ deg,fun _ v h=>cut _ _ _ (applyAt v h).2⟩
  | either side=>
    rw [mode] at checked
    obtain ⟨space,ends,cert⟩:=checked
    have minSeed:2*t.source.seed-1≤seedDegree N.poly:=by simpa [Test.seedFloor,mode] using low
    have sum:=Checkpoint.EarlyJoinPower.PowerBox.seed_sum N.poly
    have pick:∃z:Fin 2,t.source.seed≤PadeNativeQuotient.axis N.poly z:=by
      by_cases yes:t.source.seed≤PadeNativeQuotient.axis N.poly 0
      · exact ⟨0,yes⟩
      · exact ⟨1,by omega⟩
    obtain ⟨z,atZ⟩:=pick
    let n:=seedDegree N.poly
    have high:=(K1_14_2_2_2_1.seedDegree_le N.poly n).mp le_rfl
    have deg:=(Checkpoint.EarlyJoinRect.rectangle t.fits cert space lo hi (by omega) (by omega) Crt word N gp phys on
      actual uses weight z atZ (fun _=>n) (fun j i z=>(MvPolynomial.degreeOf_le_totalDegree ..).trans (high j i)) geo pass).1
    rw [actual] at deg
    exact ⟨cut _ _ _ deg,fun h=>by contradiction⟩

end
end Research6969.EarlyJoinMeasuredBound
end Z6969Source0857

section Z6969Source0863
set_option autoImplicit true
namespace Research6969.EarlyJoinCaseBounds
noncomputable section
open K1_14 (Equation FX L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (SeedField Surface Parent)
open Research6966
open PadeNativeQuotient (Native)
open EarlyJoinMeasuredBound (Test Kind)
open Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

structure Cap where
  grade:ℕ
  seed:ℕ
deriving DecidableEq

def Cap.step (c:Cap) (t:Test) (a lo wt:ℕ) (high:Option ℕ):Cap:=
  if t.source.jet=a ∧ 0<t.seedFloor ∧ t.seedFloor≤lo ∧ t.source.weight≤wt then
    ⟨min c.grade t.degreeCap,match high with
      | some v=>if t.kind=.triangle then min c.seed (t.totalCap v) else c.seed
      | none=>c.seed⟩
  else c

def run (a lo wt:ℕ) (high:Option ℕ) : List Test→Cap→Cap
  | [],c=>c
  | t::rest,c=>run a lo wt high rest (c.step t a lo wt high)

theorem sound (ts:List Test) {a lo wt h:ℕ} {high:Option ℕ} {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (floor:2334≤h) (ceil:h≤2411) {S:Finset Surface}
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word 179720 SpreadCatalogue.shape q)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (deg:G.graphDegree=a)
    {H:Equation} (on:NativeWitnessBank.witnessed N S H) (low:lo≤seedDegree N.poly)
    (up:∀ v,high=some v→seedDegree N.poly≤v)
    (phys:HelperPhysicalModel.Model Crt N.poly) (physical:wt≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (c:Cap) (grade:H.natDegree≤c.grade) (seed:K1_14_4.seedDegree H≤c.seed):
    H.natDegree≤(run a lo wt high ts c).grade ∧ K1_14_4.seedDegree H≤(run a lo wt high ts c).seed := by
  induction ts generalizing c with
  | nil=>exact ⟨grade,seed⟩
  | cons t tail ih=>
    apply ih
    · dsimp only [Cap.step]
      split
      · rename_i accepted
        obtain ⟨same,pos,minimal,pole⟩:=accepted
        have bounds:=t.bounds Crt word floor ceil geo pass N gp (deg.trans same.symm) on
          (minimal.trans low) (pos.trans_le (minimal.trans low)) phys (pole.trans physical)
        exact le_min grade bounds.1
      · exact grade
    · dsimp only [Cap.step]
      split
      · rename_i accepted
        obtain ⟨same,pos,minimal,pole⟩:=accepted
        cases hHigh:high with
        | none=>exact seed
        | some v=>
          simp only
          split_ifs with tri
          · have bounds:=t.bounds Crt word floor ceil geo pass N gp (deg.trans same.symm) on
              (minimal.trans low) (pos.trans_le (minimal.trans low)) phys (pole.trans physical)
            exact le_min seed (bounds.2 tri v (up v hHigh))
          · exact seed
      · exact seed

end
end Research6969.EarlyJoinCaseBounds
end Z6969Source0863

section Z6969Source1019
set_option autoImplicit true
namespace Research6969.EarlyJoinAxisTests
noncomputable section
open K1_14 (Equation FX L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface SeedField Parent)
open Research6966
open PadeNativeQuotient (Native)
open Checkpoint.MidJoinStockWindow (Request Rectangle Cover)
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

structure Test where
  source:Request
  width:ℕ
  fits:Checkpoint.MidJoinStockWindow.TerminalWitness.Fits source 2334 2411 SpreadCatalogue.shape
  space:width≤source.shape.U
  verified:∃ends,Cover (Rectangle source width) 2411 2334 ends

def step (t:Test) (a lo low high weight:ℕ) (p:EarlyJoinCaseBounds.Cap):EarlyJoinCaseBounds.Cap:=
  if 0<lo ∧ t.source.jet=a ∧ t.source.seed≤low ∧ t.source.weight≤weight then
    ⟨min p.grade ((t.source.shape.B+(a-1)*t.source.shape.J)/(t.source.reserve+1)),
      min p.seed ((t.width+t.source.shape.J*high)/(t.source.reserve+1))⟩
  else p

def run (a lo low high weight:ℕ):List Test→EarlyJoinCaseBounds.Cap→EarlyJoinCaseBounds.Cap
  | [],c=>c
  | t::ts,c=>run a lo low high weight ts (step t a lo low high weight c)

theorem sound {h} {D:PoleData h} (ts:List Test) (Crt:CRTLift D) (word:K1.I→L)
    (lo:2334≤h) (hi:h≤2411) {S:Finset Surface} (geo:∀q∈S,Parent q)
    (pass:∀q∈S,TerminalBanks.Pass Crt word 179720 SpreadCatalogue.shape q)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) {H:Equation} (on:NativeWitnessBank.witnessed N S H)
    {degree totalLow low high wt:ℕ} (actual:G.graphDegree=degree) (positive:totalLow≤seedDegree N.poly)
    (lAxis:low≤PadeNativeQuotient.axis N.poly 1) (hAxis:PadeNativeQuotient.axis N.poly 1≤high)
    (model:HelperPhysicalModel.Model Crt N.poly) (phys:wt≤RawPhysicalDegree.weight (131071-h) (131071-h-1) model.raw)
    (c:EarlyJoinCaseBounds.Cap) (grade:H.natDegree≤c.grade) (axis:KoalaRect.axisDegree H 1≤c.seed):
    H.natDegree≤(run degree totalLow low high wt ts c).grade ∧
    KoalaRect.axisDegree H 1≤(run degree totalLow low high wt ts c).seed:=by
  induction ts generalizing c with
  | nil=>exact ⟨grade,axis⟩
  | cons t ts ih=>
    by_cases enabled:0<totalLow ∧ t.source.jet=degree ∧ t.source.seed≤low ∧ t.source.weight≤wt
    · obtain ⟨pos,d,need,w⟩:=enabled
      have use:=Checkpoint.EarlyJoinRect.seeded_of_positive (pos.trans_le positive)
      obtain ⟨ends,cert⟩:=t.verified
      have height (j i z):((N.poly.coeff j).coeff i).degreeOf z≤PadeNativeQuotient.axis N.poly z:=
        (PadeNativeQuotient.axis_le N.poly z _).mp le_rfl j i
      obtain ⟨g,s⟩:=Checkpoint.EarlyJoinRect.rectangle t.fits cert t.space lo hi (by omega) (by omega) Crt word N gp model on
        (actual.trans d.symm) use (w.trans phys) 1 (need.trans lAxis) (PadeNativeQuotient.axis N.poly)
        height geo pass
      rw [actual] at g
      have deg':H.natDegree≤(t.source.shape.B+(degree-1)*t.source.shape.J)/(t.source.reserve+1):=
        (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa only [Nat.mul_comm H.natDegree] using g)
      have bound:KoalaRect.axisDegree H 1≤(t.width+t.source.shape.J*high)/(t.source.reserve+1):=
        (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by
          rw [Nat.mul_comm]
          exact s.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hAxis) _))
      have en:0<totalLow ∧ t.source.jet=degree ∧ t.source.seed≤low ∧ t.source.weight≤wt:=⟨pos,d,need,w⟩
      apply ih <;> simp only [step,ite_eq_left en]
      · exact le_min grade deg'
      · exact le_min axis bound
    · apply ih <;> simpa only [step,ite_eq_right enabled] using ‹_›

end
end Research6969.EarlyJoinAxisTests
end Z6969Source1019

end Merged_CP_EarlyJoinMeasures
