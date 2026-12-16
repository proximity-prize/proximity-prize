import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.TailSupport49

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402QuotientSpace
open B6402MixedDegree B6402ExceptionalSupport B6402ExceptionalInterpolation B6407HomogeneousShear
open B6402ExceptionalSystem
open scoped BigOperators
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

theorem shifted_graded_native49 {a : K[X][X]} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    {w W s q T J : ℕ} (hw : 1< w) (x : K) (y : K[X]) (hy : y.natDegree≤ q)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) (j : ℕ) :
    Bounds ((localSource x y (gradedNative a w W s q T J u)).coeff j) (s+2*j) (J+s) T := by
  let v := gradedNative a w W s q T J u
  have hw0 : 0< w := by omega
  have h := B6402LocalSupport.sum (J:=J+s) (T:=T) x y q hy hw0 (decode (width q T) v)
  have wt (e : KerDIdx w W s) (hn : decode (width q T) v e≠0) :
      (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T := by
    have hg := decode_with_grade (fun e : KerDIdx w W s => q*B6402SeedCoordinates.grade e.1) T v e hn
    change (decode (width q T) v e).natDegree+q*B6402SeedCoordinates.grade e.1≤ T at hg
    have le := Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
    unfold B6402SeedCoordinates.grade at hg
    omega
  have wy (e : KerDIdx w W s) (hn : decode (width q T) v e≠0) :
      2*e.1.2.2.1+e.1.2.1≤ J+s := by
    have identity : coord (gradedSource a w W s q T J u) e=decode (width q T) v e := by
      rw [←reconstructed_native an ab w W s q T J hw u]
      change coord (∑ e',cC (decode (width q T) v e')*kerDBasisPoly e'.1) e=_
      exact coord_sum hw0 _ _
    by_contra! he
    apply hn
    rw [←identity]
    unfold coord
    rw [graded_ordinate_zero a w W s q T J hw0 u _ _ he,coeff_zero]
  exact (h wt wy j).mono (by omega) le_rfl le_rfl

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

