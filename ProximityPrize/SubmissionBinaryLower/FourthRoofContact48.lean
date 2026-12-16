import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTNormalize47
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

/-- A contact equation evaluated at a section of height w+ix gives
one upper bound on the top two even coefficients. -/
theorem contact48 {M₀ M₁ M₂ A B C P₀ Q₀ : K[X]} {W d ix w:ℕ}
    (pn:P₀≠0) (qn:Q₀≠0) (pd:P₀.natDegree=d+w+ix) (qd:Q₀.natDegree=d)
    (md:M₀.natDegree≤ W)
    (ad:A.natDegree+4*(w+ix)+w≤ W+1)
    (bd:B.natDegree+2*(w+ix)+w≤ W+1)
    (cd:C.natDegree+w≤ W+1)
    (e:(Q₀^6*M₀+Q₀^4*M₁*P₀^2+Q₀^2*M₂*P₀^4+
      (Q₀*P₀*(A*P₀^4+B*P₀^2*Q₀^2+C*Q₀^4)).derivative).natDegree≤6*d+W) :
    (Q₀^2*M₁+P₀^2*M₂).natDegree+2*w+ix≤ W+2*d := by
  let L:=Q₀^2*M₁+P₀^2*M₂
  let G:=A*P₀^4+B*P₀^2*Q₀^2+C*Q₀^4
  have ga:(A*P₀^4).natDegree+w≤ W+1+4*d:=by
    have := natDegree_mul_le (p:=A) (q:=P₀^4)
    rw [natDegree_pow] at this
    lia
  have gb:(B*P₀^2*Q₀^2).natDegree+w≤ W+1+4*d:=by
    have k:= natDegree_mul_le (p:=B*P₀^2) (q:=Q₀^2)
    have h:= natDegree_mul_le (p:=B) (q:=P₀^2)
    rw [natDegree_pow] at k h
    lia
  have gc:(C*Q₀^4).natDegree+w≤ W+1+4*d:=by
    have := natDegree_mul_le (p:=C) (q:=Q₀^4)
    rw [natDegree_pow] at this
    lia
  have gg:G.natDegree+w≤ W+1+4*d:=by
    have h:=(natDegree_add_le (A*P₀^4+B*P₀^2*Q₀^2) (C*Q₀^4)).trans (max_le_max (natDegree_add_le _ _) (le_refl _))
    dsimp [G]
    lia
  have pdg:(Q₀*P₀*G).derivative.natDegree≤ W+6*d+ix:=by
    by_cases h:(Q₀*P₀*G).natDegree=0
    · simp [derivative_of_natDegree_zero h]
    have := natDegree_derivative_lt h
    have := natDegree_mul_le (p:=Q₀*P₀) (q:=G)
    have := natDegree_mul_le (p:=Q₀) (q:=P₀)
    lia
  have c0:(Q₀^6*M₀).natDegree≤ W+6*d:=by
    have := natDegree_mul_le (p:=Q₀^6) (q:=M₀)
    rw [natDegree_pow] at this
    lia
  have lp:(Q₀^2*P₀^2*L).natDegree≤6*d+W+ix:=by
    have eq:Q₀^2*P₀^2*L=Q₀^6*M₀+Q₀^4*M₁*P₀^2+Q₀^2*M₂*P₀^4+
        (Q₀*P₀*G).derivative-(Q₀^6*M₀+(Q₀*P₀*G).derivative):=by
      unfold L
      ring
    rw [eq]
    exact (natDegree_sub_le _ _).trans (max_le (e.trans (by lia))
      ((natDegree_add_le _ _).trans (max_le (by lia) (by lia))))
  by_cases ln:L=0
  · change L.natDegree+_+_≤_
    rw [ln,natDegree_zero]
    lia
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero 2 qn) (pow_ne_zero 2 pn)) ln,
    natDegree_mul (pow_ne_zero 2 qn) (pow_ne_zero 2 pn),natDegree_pow,natDegree_pow] at lp
  change L.natDegree+_+_≤_
  lia


end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
