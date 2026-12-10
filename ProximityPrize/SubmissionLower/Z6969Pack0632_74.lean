import ProximityPrize.SubmissionLower.Opt6972FastCover_74
import ProximityPrize.SubmissionLower.Z6969CoverFast_74
import ProximityPrize.SubmissionLower.Z6969PoleFast_74
import ProximityPrize.SubmissionLower.Z6969Pack0642_74
import ProximityPrize.SubmissionLower.Z6969Pack0558_74
import ProximityPrize.SubmissionLower.Z6969FastCeil_74
import ProximityPrize.SubmissionLower.Z6969Pack0560_74
import ProximityPrize.SubmissionLower.Z6969Pack0559_74
import ProximityPrize.SubmissionLower.Z6969Pack0590_74
import ProximityPrize.SubmissionLower.R6966ProofOdeSurfaceBridge_74
import ProximityPrize.SubmissionLower.Z6969Pack0589_74
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts_74
import ProximityPrize.SubmissionLower.Z6969Pack0556_74
import ProximityPrize.SubmissionLower.Z6969Pack0534_74
import ProximityPrize.SubmissionLower.Z6969FastHist_74
import ProximityPrize.SubmissionLower.Z6969FastPrice_74

set_option Elab.async false

-- Source: Research6969.PrefixRescueNormal
section Z6969Source0768
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.Prefix6969Rescue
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
open Far6969RescueGeometry (Model Family OnSurface word)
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
    (S : plan.Sources 2378 2645) (cert : x.Valid plan)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2645)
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
end Lower6960.Prefix6969Rescue
end Z6969Source0768

namespace Research6969.TransitionClassification
abbrev agreement : ℕ := 179691
end Research6969.TransitionClassification


-- Source: Research6969.TransitionPacket
section Z6969Source0779
set_option autoImplicit true
namespace Research6969.TransitionPacket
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
open Far6969RescueGeometry (Model Family word OnSurface)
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
  mainGeo:∀q∈main,Parent q ∧ TerminalBanks.Pass Crt (word M) 179691 SpreadCatalogue.shape q ∧ H∉q.asIdeal
  rescueGeo:∀q∈rescue,Parent q ∧ TerminalBanks.Pass Crt (word M) 179691 SpreadCatalogue.shape q ∧ H∈q.asIdeal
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
    (jetAt H (M.label z) (F.scalar z)=0 ∧ Prefix6969Rescue.regular H (M.label z) (F.scalar z) ∧ ∃q∈rescue,OnSurface F q z)

end
end Research6969.TransitionPacket
end Z6969Source0779

