import ProximityPrize.SubmissionBinaryLower.FourthNatCompose48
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

theorem valence (hq:q=1∨q=2) : p.r₀.natDegree≤(p.r u.z).natDegree ∧
    p.r₁.natDegree≤(p.r u.z).natDegree := by
  obtain ⟨y,hy,ne⟩:=Finset.exists_mem_ne (s:=u.V) (by have:=u.size;omega) u.z
  have n:(y^q-u.z^q)≠0:=by
    intro z
    have e:=zc47_unit hq ne
    rw [zc47,zc47,sub_eq_add_neg,CharTwo.neg_eq,
      ←add_pow_char _ _ 2] at e
    have z':C (y^q)+C (u.z^q)=(0:K[X]):=by
      rw [←map_add,←CharTwo.neg_eq (u.z^q),←sub_eq_add_neg,z,map_zero]
    rw [z',zero_pow (by decide:2≠0)] at e
    exact e.ne_zero rfl
  have c:=natDegree_sub_le (p.r y) (p.r u.z)
  rw [←u.same _ hy,max_self] at c
  have dif:p.r y-p.r u.z=C (y^q-u.z^q)*p.r₁:=by
    rw [map_sub]
    unfold LinearJet.Pencil.r LinearJet.x
    ring
  rw [dif,natDegree_C_mul n] at c
  refine ⟨?_,c⟩
  have e:p.r₀=p.r u.z-C (u.z^q)*p.r₁:=by
    unfold LinearJet.Pencil.r LinearJet.x
    ring
  rw [e]
  exact (natDegree_sub_le _ _).trans (max_le le_rfl (natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact c)))

def path (hq:q=1∨q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
    (n:p.r₁.derivative=0) {U:Finset K} (sub:U⊆u.V) : Pole48.Graph K q (p.r u.z).natDegree :=
  ⟨p.r₀,p.r₁,U,hq,hd,(valence u hq).1,(valence u hq).2,m,n,
    fun z hz=>(u.same z (sub hz)).symm,
    fun z _=>p.cop.add_mul_right_left (C (z^q)),fun _ _ _ _ h=>p.pair_r hq h⟩
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
