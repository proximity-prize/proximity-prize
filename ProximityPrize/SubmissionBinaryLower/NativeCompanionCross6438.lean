import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 850000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

private theorem nz38 (v : K[X]) (vn : v≠0) : planeMap v≠0 :=
  fun z => vn ((IsFractionRing.injective K[X] E) (by simpa using z))

/-- If the second numerator is too tall for the first source, its product with
the first denominator is the unique leading term of the cross polynomial. -/
theorem cross_degree_split6438 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (bn : D.gj 1≠0) (Pn : A.P≠0) :
    let a : ℤ := (D.gj 2).natDegree
    let h : ℤ := ((D.gj 1).natDegree:ℤ)-2097152
    let d₁ := spatialDegree A.layer.next
    let dy : ℤ := A.layer.den.natDegree
    let dz : ℤ := max B.num.natDegree B.den.natDegree
    let d₂ := spatialDegree B.next
    let dp := spatialDegree A.P
    let fo := spatialDegree (rationalOdd A.layer.next)
    4*(dz+dy) ≤ a+h-2*d₁+2*(fo-d₂) ∨ 2*d₂+4*(dz+dy) ≤ 2*dp := by
  have Mn : Ndom ≠ 0 := by
    intro z
    have d := locator_degree
    rw [z,natDegree_zero] at d
    omega
  have Yne : planeMap A.Y ≠ 0 :=
    nz38 _ (alphaY_separable (c:=C A.eta) A.layer.coprime).ne_zero
  have fac : nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y := A.layer.factor
  have degree := congrArg spatialDegree fac
  unfold nativeBetaCoefficient at degree
  rw [spatialDegree_div (nz38 _ (mul_ne_zero D.g2_ne_zero bn)) (nz38 _ Mn),
      spatialDegree_mul (pow_ne_zero 2 A.layer.next_ne) Yne,spatialDegree_pow A.layer.next_ne,
      spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
      natDegree_mul D.g2_ne_zero bn,locator_degree] at degree
  have ybound38 : 4*max A.layer.num.natDegree A.layer.den.natDegree≤A.Y.natDegree :=
    alphaY_degree_lower (C A.eta) A.layer.num A.layer.den (natDegree_C _) A.layer.den_ne
  have od := congrArg spatialDegree B.odd_eq
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ (nz38 _ B.den_ne)),
      spatialDegree_pow (nz38 _ B.den_ne),spatialDegree_algebraMap] at od
  dsimp only
  by_cases small : max B.num.natDegree B.den.natDegree + A.layer.den.natDegree ≤
      max A.layer.num.natDegree A.layer.den.natDegree + B.den.natDegree
  · left
    omega
  right
  have taller : B.den.natDegree < B.num.natDegree := by omega
  have Bn : B.num ≠ 0 := by
    intro z
    rw [z,natDegree_zero] at taller
    omega
  have hi := natDegree_mul Bn A.layer.den_ne
  have lt : (A.layer.num*B.den).natDegree < (B.num*A.layer.den).natDegree := by
    apply lt_of_le_of_lt (natDegree_mul_le)
    omega
  have cross := A.cross_eq B
  have cn : planeMap (A.cross B) ≠ 0 := by
    intro z
    apply Pn
    rw [cross,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
  have pc := congrArg spatialDegree cross
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ cn),spatialDegree_pow cn,
      spatialDegree_algebraMap] at pc
  unfold NativeAlphaData.cross at pc
  rw [natDegree_add_eq_right_of_natDegree_lt lt,hi] at pc
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
