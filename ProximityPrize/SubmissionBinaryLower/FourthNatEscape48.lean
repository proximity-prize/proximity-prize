import ProximityPrize.SubmissionBinaryLower.FourthNatPrune48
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
open B6430StrongFourthGates.Motion48 (Pressure Toll effective workload gate2Weight pay A48)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)

open Tangent47 (fit_unit)
set_option maxHeartbeats 3200000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable (led:Ledger48 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀)

include led in
theorem escape (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5556000)
    (ok:∀y∈U,u.Admit B g y)
    (sz:100000000000≤ U.card)
    (p0:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) U P (normalize v.t))
    (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
    (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
    {o d:ℕ} {tax:K→ℕ} (plan:Plan u x V o d tax) (us:U⊆V)
    (no:∀y∈U,¬Bill u x U₀ ix y):
    FamilyPayment u₀ u₁ q U P Az (3130000000000000000*q):=by
  obtain ⟨y,hy,min⟩:=Finset.exists_min_image U (fun y=>6224*mass g Az y+tax y)
    (Finset.card_pos.mp (by omega))
  have a:=plan.1 y (us hy)
  have lm:mass g Az y≤(x.d u.z u.hz.mem).D.n0:=by
    obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw [←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
    rw [e]
    exact mass_low Az
  have pass:Pulse48 (x.d u.z u.hz.mem).D v.t (6224*mass g Az y+tax y) o d:=by
    by_contra ng
    apply no y hy
    refine led.offer _ _ lm ?_
    rcases plan.2 with ⟨rfl,rfl,rfl,det⟩|⟨rfl,rfl,ge,rfl,_⟩
    · exact .inl ⟨by simpa using ng,det.imp_right (fun k=>k y (us hy))⟩
    · exact .inr ⟨ge,ng⟩
  have ck:o≤1∧d≤(p.r u.z).natDegree∧tax y≤6640*d:=by
    rcases plan.2 with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,_⟩
    · simp
    · exact ⟨le_rfl,le_rfl,a⟩
  have bd:6224*mass g Az y+tax y≤6224*(x.d u.z u.hz.mem).D.n0+6640*d:=by omega
  have safe:=led.active _ _ lm (no y hy) _ _ _ ck.1 ck.2.1 bd pass
  obtain ⟨C,cB,pass',tl⟩:=safe.reduce pass bd ck.1 ck.2.1
  refine payment u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) sz p0 ed dd o d C
    tax pass' (by omega) tl (fun z hz=>cB.trans (min z hz)) ?_
  rcases plan.2 with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,m,n,cl⟩
  · exact .inl ⟨rfl,rfl,rfl⟩
  exact .inr ⟨rfl,ge,(Nat.le_add_right _ _).trans led.small,route u x hq (by omega) m n ok
    (fun z hz=>cl z (us hz))⟩

end
end Motion48

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
