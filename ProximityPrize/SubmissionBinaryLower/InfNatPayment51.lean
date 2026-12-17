import ProximityPrize.SubmissionBinaryLower.InfLedger51
import ProximityPrize.SubmissionBinaryLower.BlockInfPay51
import ProximityPrize.SubmissionBinaryLower.BlockInfReady51
import ProximityPrize.SubmissionBinaryLower.FourthNatPassage48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6407GateOrdinary
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
open B6430StrongFourthGates.Motion48 (Pressure Toll effective workload gate2Weight A48)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)

open Tangent47 (fit_unit)
set_option maxHeartbeats 3500000

theorem payment51 (u:v.Equiv w) (x:Pin f w g P Az)
    (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5558700)
    {U₀:K[X]} {ix limit:ℕ} (led:Ledger52 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ limit)
    (safe:Bound51 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix)
    {W:Finset K} (sub:W⊆S) (sz:100000000000≤ W.card)
    (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<64601)
    (p0:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) W P (normalize v.t))
    (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
    (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
    (o d B:ℕ) (tax:K→ℕ)
    {β:ℕ} (bl:β≤1) (tight:β=0→ p0.tight=true)
    (ready:Pole48.Infinity51.Ready g.F W (g.WF-1048574) ix β)
    (pass:Pulse51 (x.d u.z u.hz.mem).D v.t B o d ix β)
    (cost:B≤6224*(x.d u.z u.hz.mem).D.n0+6640*(p.r u.z).natDegree)
    (tl:8288*v.t.natDegree+B≤12448800 ∨
      2072*((x.d u.z u.hz.mem).D.W_F-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
      8288*v.t.natDegree+B≤2072*(241923+2*(x.d u.z u.hz.mem).D.n3)+146300000)
    (low:∀ z∈W,B≤6224*mass g Az z+tax z)
    (mode:(o=0∧d=0∧tax=0)∨(o=1∧36≤ d∧d≤2340 ∧
       ∃a:Pole48.Graph K q d,a.S=W ∧ ∃A:K[X],A≠0∧A.natDegree≤315780 ∧
         a.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) 1328 tax)):
    FamilyPayment u₀ u₁ q W P Az (3130000000000000000*q):=by
  let a:=x.d u.z u.hz.mem
  have cap:∀ i,g.k i≤3:=by rw [←a.orders];exact x.kcap _ _
  obtain ⟨n0,n1,_,n3⟩:=same_counts a cap
  have ex:=nascent (P:=P) (Az:=Az) a
  have js:=joint_positions (P:=P) (Az:=Az) a v.t
  have small:=safe.marked B o d β pass
  have high:B≤120000000:=by have:=led.small;have:=led.few;omega
  have blend:=safe.blend
  have mid:=safe.mid
  have tr:=led.small
  have eff:=safe.eff
  unfold Pulse51 at pass
  rw [n0,n1,n3,a.weight,js] at pass
  rw [n0,n1,n3,a.weight] at tl
  rw [n0,n1,n3,ex,a.weight,js] at eff
  rw [n0,n1,n3,ex,a.weight,js] at blend
  rw [n0,n1,n3,ex,a.weight,js] at mid
  rw [n0,n1,n3,ex] at small
  rw [n0] at cost
  let pick (y:K) (hy:y∈W):NativeAt g y (P y) (Az y):=x.d y (sub hy)
  refine B6430StrongFourthGates.Motion48.pay51 g hq win.lower wh (by have:=win.height;omega) (quartic_lower _ _ g.quartic) cap
    _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β bl
    (B6430StrongFourthGates.Motion48.charge50 g _ _ _ _ p0 ed dd bl tight) ⟨by rw [natDegree_normalize];exact small,high⟩ ready ?_ Az
    ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
  · rw [natDegree_normalize]
    exact pass
  · intro y hy
    rw [← (pick y hy).message]
    exact (pick y hy).D.hPdeg
  · intro y hy
    have h:=(pick y hy).D.hFvan
    rw [←KerD45Data.F,(pick y hy).contact,(pick y hy).message] at h
    exact h
  · intro y hy
    rw [←(pick y hy).fitSet]
    exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card
  · intro y hy i
    have h:=(pick y hy).fullFits i
    rw [(pick y hy).fitSet,(pick y hy).message,(pick y hy).received] at h
    exact h
  · intro y hy i hi
    rw [←(pick y hy).fitSet]
    exact (pick y hy).forcedFits i (by rw [(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
  · simpa only [mul_zero,zero_add,mass] using low
  · exact fun y hy i hk hit=>fit_unit (pick y hy) i hk hit
  · intro y hy
    rw [natDegree_normalize]
    rcases tl with tl|tl
    · have:=gap52 y hy
      omega
    exact B6430StrongFourthGates.Motion48.toll g win.lower cap _ _ (by unfold Toll;omega) _ (by
      rw [←(pick y hy).fitSet]
      exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card)
      (fun i hi=>by
        rw [←(pick y hy).fitSet]
        exact (pick y hy).forcedFits i (by rw [(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
  · rw [natDegree_normalize]
    omega
  all_goals
    have eq:=B6430StrongFourthGates.Motion48.part g cap
    have te:(three g).card=count g.k 3:=rfl
    unfold effective workload gate2Weight A48
    rw [natDegree_normalize,te]
    omega

end
end Motion48

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
