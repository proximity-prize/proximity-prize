import ProximityPrize.SubmissionBinaryLower.FourthNatGraph48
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
variable (u:v.Equiv w) (x:Pin f w g P Az)

theorem subcop {r b t:K[X]} (c:IsCoprime r t) (h:b∣t) : IsCoprime r b:=by
  obtain ⟨L,hL⟩:=h
  rw [hL] at c
  exact c.of_mul_right_left

include x in
theorem route (hq:q=1∨q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
    (n:p.r₁.derivative=0) {U:Finset K} {B:K→ K[X]} (ok:∀y∈U,u.Admit B g y)
    (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY) :
    ∃G:Pole48.Graph K q (p.r u.z).natDegree,G.S=U ∧
      ∃A:K[X],A≠0 ∧ A.natDegree≤309000 ∧
      G.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) 1328 (gain u) := by
  refine ⟨path u hq hd m n (show U⊆u.V from fun y h=>(ok y h).mem),rfl,
    f.a u.z,f.an _ u.hz.mem,(f.ad _ u.hz.mem).trans (by decide),?_⟩
  intro y hy
  have d (z:K) : (p.r z).derivative=0:=by
    rw [LinearJet.Pencil.r,LinearJet.x,derivative_add,derivative_mul,m,n,derivative_C]
    ring
  obtain ⟨μ,b,e,h,fr,re,hit,hc,he,gn⟩:=compose u x (ok y hy) (clean y hy) (d y) (d _)
  refine ⟨μ,b,e,h,fr,?_,?_,re,hit,hc,he,gn⟩
  · exact subcop (ok y hy).st (normalize_associated v.t).dvd
  · intro i
    have h:(X-C (BinaryIRSProfile.domain i))∣Ndom:=by
      unfold Ndom
      exact Finset.dvd_prod_of_mem (fun j:I=>X-C (BinaryIRSProfile.domain j)) (Finset.mem_univ i)
    exact (subcop (ok y hy).sn h).symm
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
