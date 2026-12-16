import ProximityPrize.SubmissionBinaryLower.FourthNatPayment48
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
variable (u:v.Equiv w) (x:Pin f w g P Az)
theorem derivative_size :
    (p.r₀*p.r₁).derivative.natDegree≤306000 := by
  by_cases a:p.r₀=0
  · simp [a]
  by_cases b:p.r₁=0
  · simp [b]
  have aa:=j.b0d
  have bb:=j.b1d
  rw [p.e0,natDegree_mul p.gn (pow_ne_zero _ a),natDegree_pow] at aa
  rw [p.e1,natDegree_mul p.gn (pow_ne_zero _ b),natDegree_pow] at bb
  have h:=natDegree_derivative_le (p.r₀*p.r₁)
  have t:=natDegree_mul_le (p:=p.r₀) (q:=p.r₁)
  omega

def Bill (u:v.Equiv w) (x:Pin f w g P Az) (du ix:ℕ) (y:K) :=
  Sphere47.Graph47.Ledger.color (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree v.t.natDegree du ix
    (80+mass g Az y+Tloss47 (x.d u.z u.hz.mem).D v.t) (gap u y).natDegree 510

def Plan (u:v.Equiv w) (x:Pin f w g P Az) (V:Finset K) (o d:ℕ) (tax:K→ℕ) : Prop :=
  (∀y∈V,tax y≤6640*(p.r u.z).natDegree) ∧
  ((o=0 ∧ d=0 ∧ tax=0 ∧ ((p.r u.z).natDegree≤36 ∨
    ∀y∈V,(gap u y).natDegree=(p.r u.z).natDegree)) ∨
   (o=1 ∧ d=(p.r u.z).natDegree ∧ 36≤ d ∧ tax=gain u ∧ p.r₀.derivative=0 ∧ p.r₁.derivative=0 ∧
    ∀y∈V,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY))

theorem prepare (hq:q=1∨q=2) (wh:g.WF≤5550000) {U:Finset K} {B:K→ K[X]}
    (ok:∀y∈U,u.Admit B g y) :
    ∃V⊆U,U.card≤ V.card+30000000 ∧ ∃o d:ℕ,∃tax:K→ℕ,Plan u x V o d tax := by
  by_cases sm:(p.r u.z).natDegree≤36
  · exact ⟨U,Finset.Subset.refl U,by omega,0,0,0,fun _ _=>Nat.zero_le _,.inl ⟨rfl,rfl,rfl,.inl sm⟩⟩
  by_cases z:(p.r₀*p.r₁).derivative=0
  · let a:=x.d u.z u.hz.mem
    obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ a.D.ResY_ne_zero
    have ub:=a.D.natDegree_ResY_le
    rw [a.weight] at ub
    norm_num [wY] at ub
    obtain ⟨r0,r1⟩:=split_flat z
    exact ⟨V,sub,by omega,1,_,gain u,fun y _=>Nat.sub_le _ _,.inr ⟨rfl,rfl,by omega,rfl,r0,r1,cl⟩⟩
  obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ z
  have wd:=derivative_size (p:=p)
  exact ⟨V,sub,by omega,0,0,0,fun _ _=>Nat.zero_le _,.inl ⟨rfl,rfl,rfl,.inr
    (fun y h=>full_gap u x (ok y (sub h)) (cl y h))⟩⟩

end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
