import ProximityPrize.SubmissionLower.R6970Height2313Rescue_73
import ProximityPrize.SubmissionLower.R6970Height2308RankBoundedPair_73
import ProximityPrize.SubmissionLower.R6970PrimaryPointwiseBill_73

section ZMerged_R6970RescueDirectPlan
set_option Elab.async false
set_option autoImplicit true

namespace Research6970.Height2313.Lower6960.Prefix6969Rescue
open _root_.Lower6960 _root_.Research6969
open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_2 (UsesSeed toJet)
open K1_14_3 (Surface Parent)
open P1_7_4 (massQ)
open Far6969RescueGeometry (Model Family OnSurface word)
open Research6966
open scoped Classical BigOperators

noncomputable section

theorem normal_prefix_direct {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {plan : Plan} {x : NormalPrice}
    {first : ℕ} (S : plan.Sources first 2377) (cert : x.Valid plan)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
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
      (∀ q∈Q, Parent q ∧ Prefix6969Wide.SurfacePass Crt (word M) q ∧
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
end Research6970.Height2313.Lower6960.Prefix6969Rescue

end ZMerged_R6970RescueDirectPlan

section ZMerged_R6970Height2308PointwiseDirectPair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308

open _root_.Lower6960 _root_.Research6969

noncomputable section

open Finset Polynomial
open K1 (K)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated nodeL)
open K1_14_2 (UsesSeed toJet)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Parent)
open Research6970.Height2313.Lower6960
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Lower6960.Far6969RescueGeometry (Model Family word OnSurface)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open PrefixRows (Common)
open Research6966
open scoped Classical BigOperators

def directLedger (p : Research6970.Height2313.Lower6960.Prefix6969Rescue.NormalPrice) :
    Research6970.Height2313.Lower6960.Prefix6969Rescue.TransferPrice :=
  ⟨p.seed, p.credit, p.fee⟩

private theorem cap_nat_pointwise {n k : ℕ} {q : ℚ}
    (cap : (n : ℚ) ≤ q) (rounded : q < (k : ℚ)+1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast cap.trans_lt rounded

/-- Produce the native normal pair, pay both real prefixes and filter the
main parent set by exclusion of the original exceptional jet. -/
theorem of_rank_pointwise_with_direct_rescue {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {main : Research6970.Height2313.Lower6960.Prefix6969Main.Plan} {mp : Research6970.Height2313.Lower6960.Prefix6969Main.Pricing}
    (mainValid : main.Valid) (mainPrice : mp.Valid main Band.near)
    {first extra low floor : ℕ} {outer : P1_7.Bank}
    {lossCap : ℕ}
    (mainSource : main.Sources first 2377 outer extra 2 low floor)
    {rescue : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan} {rp : Research6970.Height2313.Lower6960.Prefix6969Rescue.NormalPrice}
    (rescueSource : rescue.Sources first 2377) (rescuePrice : rp.Valid rescue)
    (mainBill : Prefix6969Main.RankBill.Pointwise main mp .near lossCap)
    {m r : JointLedger.Book} (checked : RankBoundedNormalBounds main mp rescue (directLedger rp) m r lossCap)
    (firstPos : 0 < first)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G rescue.primeShape)
    (known : Common (evaluated Crt (word M) outer.shape
      (HelperSource.cutoffCount outer.shape 179701 M.overhead.toNat 10-1)) G)
    (mainDegree : 2 ≤ jetDegree G) (mainSeed : low ≤ seedDegree G)
    (mainFloor : floor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (rescueDegree : rescue.degree ≤ jetDegree G) (rescueSeed : rescue.seedFloor ≤ seedDegree G)
    (rescueFloor : rescue.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G m r, P.mainGrade=checked.mainGrade ∧ P.rescueGrade=checked.rescueGrade := by
  classical
  obtain ⟨R, I, C, A, identity, mainCount, mainMass, mainGeom, mainOrigin, mainCover⟩ :=
    Research6970.Height2313.Lower6960.Prefix6969Main.main_prefix_rank_pointwise F Crt main mainValid Band.near mp mainPrice mainSource mainBill firstPos lo hi
      noPole residues phys known mainDegree mainSeed mainFloor
  have subRes : ∀ γ∈Research6970.Height2313.Lower6960.Prefix6969Pair.zeros F G,
      MarkResidues D (M.label γ) ((Research6970.Height2313.Lower6960.Prefix6969Pair.zeros_family F G).scalar γ) :=
    fun γ hγ => residues γ (mem_filter.mp hγ).1
  have roots : ∀ γ∈Research6970.Height2313.Lower6960.Prefix6969Pair.zeros F G,
      jetAt G (M.label γ) ((Research6970.Height2313.Lower6960.Prefix6969Pair.zeros_family F G).scalar γ) = 0 :=
    fun γ hγ => (mem_filter.mp hγ).2
  obtain ⟨Q, B, S, _, rescueCount, rescueMass, rescueGeom, rescueCover⟩ :=
    Research6970.Height2313.Lower6960.Prefix6969Rescue.normal_prefix_direct (Research6970.Height2313.Lower6960.Prefix6969Pair.zeros_family F G) (Crt := Crt)
      rescueSource rescuePrice lo hi noPole subRes phys prime slope seeded caps
      rescueDegree rescueSeed rescueFloor roots
  let keep := A.filter (fun q => G∉q.asIdeal)
  have activeM (J) (mem : J∈I.final) : Active J := (I.kept_geom (mem_filter.mp mem).1).1
  have activeR (J) (mem : J∈B.final) : Active J :=
    (Q.parent_geom (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Book.final_initial B mem)).1
  refine ⟨⟨C.paid ∪ Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B, keep, S, I.final, B.final, activeM, activeR,
    ?_, ?_, fun q h => mainOrigin q (mem_filter.mp h).1, fun q h => (rescueGeom q h).2.2.2,
    mp.retainedCredit, rp.credit, checked.mainOrd, checked.mainSeed, checked.rescueOrd, checked.rescueSeed,
    ?_, cap_nat_pointwise (mainMass 1) checked.mainMass, cap_nat_pointwise (rescueMass 1) checked.rescueMass,
    checked.mainGrade, checked.rescueGrade, cap_nat_pointwise (mainMass 0) checked.mainDegree,
    cap_nat_pointwise (rescueMass 0) checked.rescueDegree, ?_⟩, rfl, rfl⟩
  · intro q h
    have parent := mainGeom q (mem_filter.mp h).1
    exact ⟨parent.1, parent.2, (mem_filter.mp h).2⟩
  · intro q h
    have parent := rescueGeom q h
    exact ⟨parent.1, parent.2.1, parent.2.2.1⟩
  · have union := card_union_le C.paid (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B)
    have mainPaid := mainCount.trans checked.main_fee
    have rescuePaid := rescueCount.trans checked.rescue_fee
    change (C.paid ∪ Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B).card +
      mp.charge I.final + Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.charge B rp.credit ≤ m.fee+r.fee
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

end
end Research6970.Height2308

end ZMerged_R6970Height2308PointwiseDirectPair
