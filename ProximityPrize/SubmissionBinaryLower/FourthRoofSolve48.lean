import ProximityPrize.SubmissionBinaryLower.FourthRoofContact48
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
namespace Roof47

/-- Distinct affine sections give a nonsingular two by two system at infinity. -/
theorem solve48 {M₁ M₂ P₁ Q₁ P₂ Q₂ : K[X]} {W d ix w:ℕ}
    (b:4*(w+ix)≤ W) (pd₁:P₁.natDegree=d+w+ix) (qd₁:Q₁.natDegree=d)
    (pd₂:P₂.natDegree=d+w+ix) (qd₂:Q₂.natDegree=d)
    (dn:P₁*Q₂+P₂*Q₁≠0) (dd:(P₁*Q₂+P₂*Q₁).natDegree=2*d+w+ix)
    (s₁:(Q₁^2*M₁+P₁^2*M₂).natDegree+2*w+ix≤ W+2*d)
    (s₂:(Q₂^2*M₁+P₂^2*M₂).natDegree+2*w+ix≤ W+2*d) :
    M₁.natDegree+2*w+ix≤ W ∧ M₂.natDegree+4*w+3*ix≤ W := by
  let L₁:=Q₁^2*M₁+P₁^2*M₂
  let L₂:=Q₂^2*M₁+P₂^2*M₂
  let D:=P₁*Q₂+P₂*Q₁
  have cap (u v:K[X]) (k:ℕ) (u0:u.natDegree=k) (v0:v.natDegree=k) :
      (u^2*L₂+v^2*L₁).natDegree+2*w+ix≤ W+2*d+2*k:=by
    have :=(natDegree_add_le (u^2*L₂) (v^2*L₁)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
    rw [natDegree_pow,natDegree_pow] at this
    change L₁.natDegree+2*w+ix≤ W+2*d at s₁
    change L₂.natDegree+2*w+ix≤ W+2*d at s₂
    lia
  constructor
  · by_cases n:M₁=0
    · rw [n,natDegree_zero];lia
    have h:=(cap P₁ P₂ _ pd₁ pd₂)
    have e:P₁^2*L₂+P₂^2*L₁=D^2*M₁:=by
      unfold L₁ L₂ D
      rw [add_pow_char _ _ 2]
      linear_combination P₁^2*P₂^2*M₂*CharTwo.two_eq_zero (R:=K[X])
    rw [e,natDegree_mul (pow_ne_zero 2 dn) n,natDegree_pow,dd] at h
    lia
  · by_cases n:M₂=0
    · rw [n,natDegree_zero];lia
    have h:=(cap Q₁ Q₂ _ qd₁ qd₂)
    have e:Q₁^2*L₂+Q₂^2*L₁=D^2*M₂:=by
      unfold L₁ L₂ D
      rw [add_pow_char _ _ 2]
      linear_combination Q₁^2*Q₂^2*M₁*CharTwo.two_eq_zero (R:=K[X])
    rw [e,natDegree_mul (pow_ne_zero 2 dn) n,natDegree_pow,dd] at h
    lia


end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
