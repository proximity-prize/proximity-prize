import ProximityPrize.SubmissionBinaryLower.FourthNatData48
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open Family47.LinearJet.Pencil.Reduced.Equiv
theorem batch (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g)
    {V:Finset K} (sub:V⊆u.V) (rt:∀z∈V,IsCoprime (p.r z) v.t)
    (td:v.t.natDegree≤2000) (large:100001000000≤ V.card) :
    ∃U⊆V,V.card≤ U.card+168000 ∧
      ∀W⊆U, 6≤ W.card → ∃z:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) W P (normalize v.t),
      z.E.natDegree=(sites g (normalize v.t)).card ∧ z.D.natDegree+z.E.natDegree≤(normalize v.t).natDegree := by
  let t:=normalize v.t
  have tm:t.Monic:=monic_normalize v.tn
  have tn:t.natDegree≤2000:=by rwa [show t=normalize v.t from rfl,natDegree_normalize]
  have subS:V⊆S:=fun z h=>(u.good z (sub h)).mem
  obtain ⟨U,us,b,A,am,gc⟩:=cohort x hq win subS t tm.ne_zero (by omega)
  refine ⟨U,us,by omega,?_⟩
  intro W ws sz
  refine data sz t tm (fun y h=>x.d y (subS (us (ws h))))
    (fun z hz=>charges u x hq (sub (us (ws hz))) (rt z (us (ws hz)))) A am ?_
  intro z hz
  rw [←x.c z (subS (us (ws hz)))]
  exact gc z (ws hz)
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
