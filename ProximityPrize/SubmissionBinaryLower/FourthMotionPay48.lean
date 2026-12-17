import ProximityPrize.SubmissionBinaryLower.FourthMotionApply48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace Motion48

variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
open B6407NativeLabelAssembly
theorem pay (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5555071)
    (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
    (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
    (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
    (L B o d:ℕ)
    (small:312*(count f.k 0+count f.k 1+count f.k 3+exceptional f)≤312*92000+B∧B≤120000000)
    (pass:Pressure (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d)
    (Az:K→ Finset I) (deg:∀z∈S,(P z).natDegree≤ wY) (van:∀z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many:∀z∈S,A48≤(Az z).card)
    (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (forced:∀z∈S,three f⊆Az z)
    (gain:K→ℕ) (low:∀ z∈S,7624*L+B≤7624*((Az z).filter fun i=>f.k i=0).card+gain z)
    (unitfit:∀ z∈S,∀ i,f.k i=0→i∈Az z→(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
    (sz:100000000000≤ S.card) (tl:Toll f t.natDegree (7624*L+B))
    (tr:t.natDegree≤2000) (eff:effective f U L t.natDegree B≤23580000000)
    (cap:effective f U L t.natDegree B+15392*(count f.k 0+count f.k 1+count f.k 3)≤23601000000+15392*11400)
    (mode:(o=0∧d=0∧gain=0)∨(o=1∧36≤ d∧d≤2000 ∧
       ∃g:Pole48.Graph K q d,g.S=S ∧ ∃A:K[X],A≠0∧A.natDegree≤312197 ∧
         g.Passage A f.F BinaryIRSProfile.domain P t 1328 gain)):
    FamilyPayment u₀ u₁ q S P Az (1800000000000000000*q):=by
  apply pay47 hq
  have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d) (mov:Pole48.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (high f) S P t 2072 21825 wY (effective f U L t.natDegree B)
      (246247809*q+2072*mixed q f.F) 15392 gain):
      Gate2Certificate u₀ u₁ q S P Az:=
    cert f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d small E cheap pass
       Az deg van many agree forced gain low unitfit sz tl tr eff mov
  rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
  · exact enough Empty (by simp [graphBill]) (Pole48.travel_zero _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hc:(2:ℤ)*Fintype.card (Pole48.Count.Rows q d)≤ graphBill q 1 d:=by
    simp only [graphBill,Nat.cast_one,mul_one]
    exact Pole48.Count.price q d hlo
  apply enough _ hc
  obtain ⟨l,u⟩:=floor f kcap
  have H:22500000000≤ effective f U L t.natDegree B:=by
    have:=part f kcap
    unfold effective workload gate2Weight A48
    omega
  rw [←ge]
  exact Pole48.Count.force6451 g wY _ 21825 15392 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
    (high f) (B6407HybridP64.linePow_natDegree_le _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
    (by rw [BF64.card_ext3];decide) (by omega) (by omega) u eff rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)

end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
