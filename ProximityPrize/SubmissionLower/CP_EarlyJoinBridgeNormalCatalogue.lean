import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBooks_b634d5ddd86726d9
set_option Elab.async false

-- merge9 module CP_EarlyJoinBridgeNormal
section Merged_CP_EarlyJoinBridgeNormal

set_option Elab.async false

section Z6969Source0768
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.EarlyJoinBridgeRescue
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (UsesSeed toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open P1_7_4 (massQ Mass)
open Mid6971RescueGeometry (Model Family OnSurface word)
open Research6966

structure NormalPrice where
  seed : ℕ
  tau : ℚ
  scale : ℚ
  credit : Fin 4 → ℕ
  fee : ℕ

namespace NormalPrice

def calculatedFee (x : NormalPrice) (plan : Plan) : ℕ :=
  Invoice.eventFee plan plan.count plan.normalShape plan.history 2 x.seed x.tau x.scale

def running (x : NormalPrice) (plan : Plan) : Mass :=
  Invoice.eventRunning plan plan.count plan.normalShape 2 x.seed x.tau x.scale

structure Valid (x : NormalPrice) (plan : Plan) : Prop where
  seed_pos : 0 < x.seed
  char : 3*x.seed < p
  graph_shape : plan.primeShape = graphShape 2 x.seed
  slope_floor : plan.slopeFloor = 1
  tau_nonneg : 0 ≤ x.tau
  tau_le_one : x.tau ≤ 1
  rank_small : Invoice.rankB plan < p
  exact_fee : x.calculatedFee plan ≤ x.fee
  retained : ∀ k, (x.credit k : ℚ) ≤ x.running plan k

end NormalPrice

/-- Run the full slope-one rescue schedule, including the proper terminal-bank cut. -/
theorem normal_prefix {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {plan : Plan} {x : NormalPrice}
    (S : plan.Sources 2412 2432) (cert : x.Valid plan)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G plan.primeShape)
    (degree : plan.degree ≤ jetDegree G) (seed : plan.seedFloor ≤ seedDegree G)
    (physical : plan.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0) :
    ∃ (R : Run F Crt G plan) (B : Book R) (Q : Finset Surface),
      B.final = R.terminal ∧
      (Invoice.paid B).card + Invoice.charge B x.credit ≤ x.fee ∧
      (∀ k, massQ B.final k ≤ plan.history (plan.count-1) k) ∧
      (∀ q∈Q, Parent q ∧ EarlyJoinBridgeMain.SurfacePass Crt (word M) q ∧
        G∈q.asIdeal ∧ ∃ J∈B.final, q.asIdeal=J.comap toJet) ∧
      ∀ γ∈Γ, γ∈Invoice.paid B ∨
        (regular G (M.label γ) (F.scalar γ) ∧ ∃ q∈Q, OnSurface F q γ) := by
  obtain ⟨R⟩ := S.run F Crt lo hi noPole residues phys prime
    (le_of_eq (cert.slope_floor.trans slope.symm)) seeded caps degree seed physical
  have geomCaps : RowCaps G (graphShape 2 x.seed) := cert.graph_shape ▸ caps
  obtain ⟨event⟩ := Invoice.normal_event R (le_refl 2) cert.seed_pos prime slope geomCaps cert.char hi roots
    cert.tau_nonneg cert.tau_le_one cert.rank_small x.credit noPole residues cert.exact_fee cert.retained
  let B := event.book
  obtain ⟨surfaces, geom, marked⟩ := Invoice.Book.surfaces B
  refine ⟨R, B, surfaces, event.final, event.count, ?_, ?_, ?_⟩
  · intro k
    show massQ event.book.final k ≤ _
    rw [event.final]
    exact Invoice.Run.mass_terminal R k
  · intro q hq
    obtain ⟨parent, J, mem, origin⟩ := geom q hq
    obtain ⟨pass, inIdeal⟩ := Invoice.Book.terminal_parent B event.final mem origin
    exact ⟨parent, pass, inIdeal, J, mem, origin⟩
  · intro γ mem
    rcases Invoice.Book.paid_or_regular B mem (roots γ mem) with paid | ⟨reg, survivor⟩
    · exact Or.inl paid
    · exact Or.inr ⟨reg, marked γ mem survivor⟩


end
end Lower6960.EarlyJoinBridgeRescue
end Z6969Source0768

section Z6969Source0779
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeNormalPacket
noncomputable section
open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet Equation Seeds atX jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface ProjectedProduct Parent SeedField)
open Lower6960
open Mid6971RescueGeometry (Model Family word OnSurface)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open scoped Classical Differential
set_option maxRecDepth 10000
set_option maxHeartbeats 2300000

/-- The data shared by the conditioned main packet and the regular rescue
packet after paying both prefixes. The witnesses stay attached to their
actual parent surfaces and retain all four component masses. -/
structure Pair {u del} {M:Model u del} {Γ} (F:Family M Γ) {D:PoleData M.overhead.toNat}
    (Crt:CRTLift D) (H:Jet) (m r:JointLedger.Book) where
  paid:Finset K
  main:Finset Surface
  rescue:Finset Surface
  aSrc:Finset (Ideal Ambient)
  bSrc:Finset (Ideal Ambient)
  mainActive:∀Q∈aSrc,Active Q
  rescueActive:∀Q∈bSrc,Active Q
  mainGeo:∀q∈main,Parent q ∧ TerminalBanks.Pass Crt (word M) 179720 SpreadCatalogue.shape q ∧ H∉q.asIdeal
  rescueGeo:∀q∈rescue,Parent q ∧ TerminalBanks.Pass Crt (word M) 179720 SpreadCatalogue.shape q ∧ H∈q.asIdeal
  mainOrigin:∀q∈main,∃Q∈aSrc,q.asIdeal=Q.comap toJet
  rescueOrigin:∀q∈rescue,∃Q∈bSrc,q.asIdeal=Q.comap toJet
  wm:Fin 4→ℕ
  wr:Fin 4→ℕ
  mainOrd:m.ordinateCredit=wm 0
  mainSeed:m.seedCredit=wm 1+wm 2
  rescueOrd:r.ordinateCredit=wr 0
  rescueSeed:r.seedCredit=wr 1+wr 2
  bill:paid.card+(∑k,wm k*mass aSrc k)+(∑k,wr k*mass bSrc k)≤m.fee+r.fee
  boundsM:mass aSrc 1≤m.seedMass
  boundsR:mass bSrc 1≤r.seedMass
  mainGrade:ℕ
  rescueGrade:ℕ
  mainDegreeCap:mass aSrc 0≤mainGrade
  rescueDegreeCap:mass bSrc 0≤rescueGrade
  cover:∀z∈Γ,z∈paid ∨
    (jetAt H (M.label z) (F.scalar z)≠0 ∧ ∃q∈main,OnSurface F q z) ∨
    (jetAt H (M.label z) (F.scalar z)=0 ∧ EarlyJoinBridgeRescue.regular H (M.label z) (F.scalar z) ∧ ∃q∈rescue,OnSurface F q z)

theorem Pair.reduce {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat}
    {Crt:CRTLift D} {H:Jet} {m r} (P:Pair F Crt H m r)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2432) {d U limit:ℕ}
    (prime:Prime H) (slope:H.natDegree=1) (nonlin:2≤jetDegree H) (pos:0<U)
    (width:∀ j i,((H.coeff j).coeff i).totalDegree≤U)
    (dp:0<d) (phys:131071+M.overhead≤(d:ℤ)) (gap:d<179720) (tame:d<p)
    (mg:41*m.seedMass<p) (rg:41*r.seedMass<p)
    (table:∀ i j:Fin 22,i.val+j.val≤21→JointLedger.Pass m r (Checkpoint.MidJoinStockWords.Rates.seedWeight d U)
      (Checkpoint.MidJoinStockWords.Rates.ordWeight d (jetDegree H-1)) limit i.val j.val) :
    Γ.card≤limit ∨ ∃ (f:Equation) (G:Pade.Row SeedField),
      ProjectedProduct (P.main∪P.rescue) f ∧ 22≤f.natDegree ∧ G.primitive ∧
      G.graphDegree≤Checkpoint.EarlyJoinBridgeSpread.maxGraph (Checkpoint.EarlyJoinBridgeSpread.band f.natDegree) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets (P.main∪P.rescue))
        (Checkpoint.EarlyJoinBridgeSpread.content (Checkpoint.EarlyJoinBridgeSpread.band f.natDegree)) := by
  classical
  have geom (q) (hq:q∈P.main∪P.rescue):Parent q:=((mem_union.mp hq).elim (fun h=>(P.mainGeo q h).1) (fun h=>(P.rescueGeo q h).1))
  obtain ⟨f,union⟩:=JointProjection.exists_product _ geom
  by_cases low:f.natDegree≤21
  · left
    obtain ⟨G,N,gp,eq,deg⟩:=HelperGraph.of_prime prime slope
    apply EarlyJoinBridgeSmall.small F hi P.paid P.main P.rescue (fun q h=>(P.mainGeo q h).1)
      (fun q h=>(P.rescueGeo q h).1) P.aSrc P.bSrc P.mainActive P.rescueActive
      P.mainOrigin P.rescueOrigin m r P.wm P.wr P.mainOrd P.mainSeed P.rescueOrd P.rescueSeed
      P.bill P.boundsM P.boundsR N gp (deg ▸ nonlin) pos dp phys gap tame (eq ▸ width) _ union low mg rg (deg ▸ table)
    intro z hz
    rcases P.cover z hz with paid|⟨_,main⟩|⟨root,regular,rescue⟩
    · exact Or.inl paid
    · exact Or.inr (Or.inl main)
    · refine Or.inr (Or.inr ⟨?_,?_,rescue⟩)
      · simpa only [den,rhs,eq] using EarlyJoinBridgeRescue.graph_law slope root
      · simpa only [den,eq,EarlyJoinBridgeRescue.regular,EarlyJoinBridgeRescue.denominator,
          NativeLostCurve.seed] using regular
  · right
    rcases union with proj|⟨_,rfl⟩
    · have live:(P.main∪P.rescue).Nonempty:=by
        by_contra empty
        have unit:=Research6966.NativeOrdinateMass.divides_of_member (D:=1) proj (fun q h=>False.elim (empty ⟨q,h⟩))
        have small:=natDegree_le_of_dvd unit (one_ne_zero: (1:Equation)≠0)
        simp only [natDegree_one] at small
        omega
      have pass q (hq:q∈P.main∪P.rescue):TerminalBanks.Pass Crt (word M) 179720 SpreadCatalogue.shape q:=
        (mem_union.mp hq).elim (fun h=>(P.mainGeo q h).2.1) (fun h=>(P.rescueGeo q h).2.1)
      obtain ⟨G,gp,degree,control⟩:=Checkpoint.EarlyJoinBridgeSpread.graph_above_twenty_one Crt (word M) lo hi _ live geom pass proj (by omega)
      exact ⟨f,G,proj,by omega,gp,degree,control⟩
    · simp at low



end
end Research6969.EarlyJoinBridgeNormalPacket
end Z6969Source0779

section Z6969Source0780
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Research6969.EarlyJoinBridgeNormalPacket
noncomputable section

open Finset Polynomial
open K1 (K)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated nodeL)
open K1_14_2 (UsesSeed toJet)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Parent)
open Lower6960
open Mid6971RescueGeometry (Model Family word OnSurface)
open EarlyJoinBridgeMain (Band)
open PrefixRows (Common)
open Research6966
open scoped Classical BigOperators

/-- The four price fields are matched against the public joint ledger, and
the actual rational history yields its integral seed and ordinate caps. -/
structure NormalBounds (main : EarlyJoinBridgeMain.Plan) (mp : EarlyJoinBridgeMain.Pricing)
    (rescue : EarlyJoinBridgeRescue.Plan) (rp : EarlyJoinBridgeRescue.NormalPrice)
    (m r : JointLedger.Book) where
  main_fee : mp.fee ≤ m.fee
  rescue_fee : rp.fee ≤ r.fee
  mainOrd : m.ordinateCredit = mp.retainedCredit 0
  mainSeed : m.seedCredit = mp.retainedCredit 1 + mp.retainedCredit 2
  rescueOrd : r.ordinateCredit = rp.credit 0
  rescueSeed : r.seedCredit = rp.credit 1 + rp.credit 2
  mainMass : main.history main.last 1 < (m.seedMass : ℚ)+1
  rescueMass : rescue.history (rescue.count-1) 1 < (r.seedMass : ℚ)+1
  mainGrade : ℕ
  rescueGrade : ℕ
  mainDegree : main.history main.last 0 < (mainGrade : ℚ)+1
  rescueDegree : rescue.history (rescue.count-1) 0 < (rescueGrade : ℚ)+1

private theorem cap_nat {n k : ℕ} {q : ℚ}
    (cap : (n : ℚ) ≤ q) (rounded : q < (k : ℚ)+1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast cap.trans_lt rounded

/-- Produce the native normal pair, pay both real prefixes and filter the
main parent set by exclusion of the original exceptional jet. -/
theorem of_normal_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {main : EarlyJoinBridgeMain.Plan} {mp : EarlyJoinBridgeMain.Pricing}
    (mainValid : main.Valid) (mainPrice : mp.Valid main Band.near)
    {extra low floor : ℕ}
    (mainSource : main.Sources 2412 2432 EarlyJoinBridgeHelper.helperBank extra 2 low floor)
    {rescue : EarlyJoinBridgeRescue.Plan} {rp : EarlyJoinBridgeRescue.NormalPrice}
    (rescueSource : rescue.Sources 2412 2432) (rescuePrice : rp.Valid rescue)
    {m r : JointLedger.Book} (checked : NormalBounds main mp rescue rp m r)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G rescue.primeShape)
    (known : Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (mainDegree : 2 ≤ jetDegree G) (mainSeed : low ≤ seedDegree G)
    (mainFloor : floor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (rescueDegree : rescue.degree ≤ jetDegree G) (rescueSeed : rescue.seedFloor ≤ seedDegree G)
    (rescueFloor : rescue.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G m r, P.mainGrade=checked.mainGrade ∧ P.rescueGrade=checked.rescueGrade := by
  classical
  obtain ⟨R, I, C, A, identity, mainCount, mainMass, mainGeom, mainOrigin, mainCover⟩ :=
    EarlyJoinBridgeMain.main_prefix F Crt main mainValid Band.near mp mainPrice mainSource (by decide) lo hi
      noPole residues phys known mainDegree mainSeed mainFloor
  have subRes : ∀ γ∈EarlyJoinBridgePair.zeros F G,
      MarkResidues D (M.label γ) ((EarlyJoinBridgePair.zeros_family F G).scalar γ) :=
    fun γ hγ => residues γ (mem_filter.mp hγ).1
  have roots : ∀ γ∈EarlyJoinBridgePair.zeros F G,
      jetAt G (M.label γ) ((EarlyJoinBridgePair.zeros_family F G).scalar γ) = 0 :=
    fun γ hγ => (mem_filter.mp hγ).2
  obtain ⟨Q, B, S, _, rescueCount, rescueMass, rescueGeom, rescueCover⟩ :=
    EarlyJoinBridgeRescue.normal_prefix (EarlyJoinBridgePair.zeros_family F G) (Crt := Crt)
      rescueSource rescuePrice lo hi noPole subRes phys prime slope seeded caps
      rescueDegree rescueSeed rescueFloor roots
  let keep := A.filter (fun q => G∉q.asIdeal)
  have activeM (J) (mem : J∈I.final) : Active J := (I.kept_geom (mem_filter.mp mem).1).1
  have activeR (J) (mem : J∈B.final) : Active J :=
    (Q.parent_geom (EarlyJoinBridgeRescue.Invoice.Book.final_initial B mem)).1
  refine ⟨⟨C.paid ∪ EarlyJoinBridgeRescue.Invoice.paid B, keep, S, I.final, B.final, activeM, activeR,
    ?_, ?_, fun q h => mainOrigin q (mem_filter.mp h).1, fun q h => (rescueGeom q h).2.2.2,
    mp.retainedCredit, rp.credit, checked.mainOrd, checked.mainSeed, checked.rescueOrd, checked.rescueSeed,
    ?_, cap_nat (mainMass 1) checked.mainMass, cap_nat (rescueMass 1) checked.rescueMass,
    checked.mainGrade, checked.rescueGrade, cap_nat (mainMass 0) checked.mainDegree,
    cap_nat (rescueMass 0) checked.rescueDegree, ?_⟩, rfl, rfl⟩
  · intro q h
    have parent := mainGeom q (mem_filter.mp h).1
    exact ⟨parent.1, parent.2, (mem_filter.mp h).2⟩
  · intro q h
    have parent := rescueGeom q h
    exact ⟨parent.1, parent.2.1, parent.2.2.1⟩
  · have union := card_union_le C.paid (EarlyJoinBridgeRescue.Invoice.paid B)
    have mainPaid := mainCount.trans checked.main_fee
    have rescuePaid := rescueCount.trans checked.rescue_fee
    change (C.paid ∪ EarlyJoinBridgeRescue.Invoice.paid B).card +
      mp.charge I.final + EarlyJoinBridgeRescue.Invoice.charge B rp.credit ≤ m.fee+r.fee
    omega
  · intro γ hγ
    by_cases root : jetAt G (M.label γ) (F.scalar γ) = 0
    · rcases rescueCover γ (mem_filter.mpr ⟨hγ,root⟩) with paid | ⟨reg,on⟩
      · exact Or.inl (mem_union_right _ paid)
      · exact Or.inr (Or.inr ⟨root,reg,on⟩)
    · have inMain : γ∈R.marks := mem_filter.mpr ⟨hγ, by simpa only [identity] using root⟩
      rcases mainCover γ inMain with paid | ⟨q,mem,on⟩
      · exact Or.inl (mem_union_left _ paid)
      · exact Or.inr (Or.inl ⟨root,q,mem_filter.mpr ⟨mem,fun owns => root (on G owns)⟩,on⟩)

theorem of_normal {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {main : EarlyJoinBridgeMain.Plan} {mp : EarlyJoinBridgeMain.Pricing}
    (mainValid : main.Valid) (mainPrice : mp.Valid main Band.near)
    {extra low floor : ℕ}
    (mainSource : main.Sources 2412 2432 EarlyJoinBridgeHelper.helperBank extra 2 low floor)
    {rescue : EarlyJoinBridgeRescue.Plan} {rp : EarlyJoinBridgeRescue.NormalPrice}
    (rescueSource : rescue.Sources 2412 2432) (rescuePrice : rp.Valid rescue)
    {m r : JointLedger.Book} (checked : NormalBounds main mp rescue rp m r)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G rescue.primeShape)
    (known : Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (mainDegree : 2 ≤ jetDegree G) (mainSeed : low ≤ seedDegree G)
    (mainFloor : floor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (rescueDegree : rescue.degree ≤ jetDegree G) (rescueSeed : rescue.seedFloor ≤ seedDegree G)
    (rescueFloor : rescue.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (Pair F Crt G m r) := by
  obtain ⟨P,_,_⟩ := of_normal_with_grades F Crt mainValid mainPrice mainSource rescueSource rescuePrice
    checked lo hi noPole residues phys prime slope seeded caps known mainDegree mainSeed mainFloor
    rescueDegree rescueSeed rescueFloor
  exact ⟨P⟩

end
end Research6969.EarlyJoinBridgeNormalPacket
end Z6969Source0780

end Merged_CP_EarlyJoinBridgeNormal

-- merge9 module CP_EarlyJoinBridgeNormalCatalogue
section Merged_CP_EarlyJoinBridgeNormalCatalogue

set_option Elab.async false

section Z6969Source0829
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14 (Equation)
open K1_14_3 (ProjectedProduct SeedField)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960 Research6966
open Mid6971RescueGeometry (Model Family word)
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

abbrev seed (i : Fin 18) : ℕ := i.val+1
def floor (i : Fin 18) : ℕ := ![308335, 308327, 308315, 308297, 308274, 308246, 308209, 308167, 308119, 308065, 308006, 307941, 307870, 307794, 307712, 307622, 307524, 307420] i
def savedMainGrade (i : Fin 18) : ℕ := ![335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] i
def savedRescueGrade (i : Fin 18) : ℕ := ![386, 387, 387, 315, 319, 319, 371, 387, 319, 315, 319, 319, 256, 293, 293, 293, 293, 246] i
def mainBook (i : Fin 18) : JointLedger.Book := ![EarlyJoinBridgeBooks.primary1, EarlyJoinBridgeBooks.primary2, EarlyJoinBridgeBooks.primary3, EarlyJoinBridgeBooks.primary4, EarlyJoinBridgeBooks.primary5, EarlyJoinBridgeBooks.primary6, EarlyJoinBridgeBooks.primary7, EarlyJoinBridgeBooks.primary8, EarlyJoinBridgeBooks.primary9, EarlyJoinBridgeBooks.primary10, EarlyJoinBridgeBooks.primary11, EarlyJoinBridgeBooks.primary12, EarlyJoinBridgeBooks.primary13, EarlyJoinBridgeBooks.primary14, EarlyJoinBridgeBooks.primary15, EarlyJoinBridgeBooks.primary16, EarlyJoinBridgeBooks.primary17, EarlyJoinBridgeBooks.primary18] i
def rescueBook (i : Fin 18) : JointLedger.Book := ![EarlyJoinBridgeBooks.rescue1, EarlyJoinBridgeBooks.rescue2, EarlyJoinBridgeBooks.rescue3, EarlyJoinBridgeBooks.rescue4, EarlyJoinBridgeBooks.rescue5, EarlyJoinBridgeBooks.rescue6, EarlyJoinBridgeBooks.rescue7, EarlyJoinBridgeBooks.rescue8, EarlyJoinBridgeBooks.rescue9, EarlyJoinBridgeBooks.rescue10, EarlyJoinBridgeBooks.rescue11, EarlyJoinBridgeBooks.rescue12, EarlyJoinBridgeBooks.rescue13, EarlyJoinBridgeBooks.rescue14, EarlyJoinBridgeBooks.rescue15, EarlyJoinBridgeBooks.rescue16, EarlyJoinBridgeBooks.rescue17, EarlyJoinBridgeBooks.rescue18] i


end
end Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue
end Z6969Source0829

end Merged_CP_EarlyJoinBridgeNormalCatalogue
