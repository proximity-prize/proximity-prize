import ProximityPrize.SubmissionBinaryLower.InfLedger51
import ProximityPrize.SubmissionBinaryLower.FourthPrCap48
import ProximityPrize.SubmissionBinaryLower.FourthCollision48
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section

open Sphere47
def Credit48 (D:KerD45Data):Prop:=
    D.n0+D.n1≤9715∧D.n3≤8197∧D.n0+D.n1+D.n3≤15000 ∧
    4*(325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*320)+4880080000*(D.n0:ℤ)≤4*4270000000000 ∧
    8*(325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*320)+1308960000*(D.n0:ℤ)≤8*(2770000000000+17766125*(back49 D 1 1 1:ℤ))

theorem Credit48.least (h:Credit48 D) (l:ℕ) (hl:4*l≤ D.n0):
    LayerBudget47 D 7 (l+320) (4*l):=by
  obtain ⟨_,_,_,e,_⟩:=h
  unfold LayerBudget47
  rw [show LayerCap47 7=427 by decide]
  omega

theorem Credit48.major (h:Credit48 D) (l:ℕ) (hl:8*l≤ D.n0):
    LayerBudget47 D 12 (l+320) (8*l):=by
  obtain ⟨_,_,_,_,e⟩:=h
  unfold LayerBudget47
  rw [show LayerCap47 12=277 by decide]
  omega

open LinearJet.Pencil.Reduced.Roof47
open B6430Wall1R
open AlphaTerminalLog6430
namespace LinearJet.Pencil
def Funding48:Prop:=
  ∀{D:KerD45Data} {S:Finset K} {q:ℕ} {f:Family47 S q} {j:f.LinearJet} {p:j.Pencil}
    {z y:K} {m:K[X]} {s:KerD45Syzygy D} {wR:f.Rich},
    Reduced.Equiv.Agree wR y s→GTame47 s→p.Good y→p.Spec47 z m →
    p.d z y=0→IsCoprime (p.r y) (p.wj47 z m) →
    ∀{T₀ U V:K[X]},TInput47 D T₀→IsCoprime (p.r y) T₀ →
    j.h y=U*V→IsCoprime (p.r y) V→U∣p.r y^84573 →
    ∀ix:ℕ,JetRoof48 D ix→GLedger51 D T₀ (p.r y).natDegree U.natDegree ix (p.r y) U
end LinearJet.Pencil

def CreditLaw48:= ∀{D:KerD45Data} {s:KerD45Syzygy D},GTame47 s→ Credit48 D

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
