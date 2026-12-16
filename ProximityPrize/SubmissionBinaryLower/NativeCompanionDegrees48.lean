import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanionPlaces6407

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 850000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

private theorem map_ne48 (v : K[X]) (vn : v≠0) : planeMap v≠0 :=
  fun z => vn ((IsFractionRing.injective K[X] E) (by simpa using z))

/-- The two sources are scalar multiples. Eliminate their common degree to
obtain a linear identity involving both successive signed degrees. -/
theorem source_balance48 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (bn : D.gj 1 ≠ 0) (hp : A.P = 0) :
    ((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree-2097152:ℤ)=
      3*spatialDegree A.layer.next-2*spatialDegree B.next := by
  obtain ⟨k,kn,_,_,_,hy,_⟩:=A.cross_zero_proportional B hp
  have mn : Ndom ≠ 0 := by
    intro z; have h:=locator_degree; rw [z,natDegree_zero] at h; omega
  have yn : planeMap A.Y ≠ 0 :=
    map_ne48 _ (alphaY_separable (c:=C A.eta) A.layer.coprime).ne_zero
  have fn : nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y := A.layer.factor
  have degree := congrArg spatialDegree fn
  unfold nativeBetaCoefficient at degree
  rw [spatialDegree_div (map_ne48 _ (mul_ne_zero D.g2_ne_zero bn)) (map_ne48 _ mn),
      spatialDegree_mul (pow_ne_zero 2 A.layer.next_ne) yn,spatialDegree_pow A.layer.next_ne,
      spatialDegree_algebraMap,natDegree_mul D.g2_ne_zero bn,spatialDegree_algebraMap,locator_degree] at degree
  have snd := B.factor
  rw [hy,map_mul,map_pow] at snd
  have sec := congrArg spatialDegree snd
  have cn := map_ne48 _ (C_ne_zero.mpr kn)
  rw [spatialDegree_mul (pow_ne_zero 2 B.next_ne) (mul_ne_zero (pow_ne_zero 4 cn) yn),
    spatialDegree_mul (pow_ne_zero 4 cn) yn,spatialDegree_pow B.next_ne,
    spatialDegree_pow cn,spatialDegree_algebraMap,natDegree_C] at sec
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

