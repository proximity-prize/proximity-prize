import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

private theorem high_degree (A : NativeAlphaData s p q R T) : 524288 ≤ A.nu.natDegree := by
  let L := ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have right : ((C A.gamma)^4*L).natDegree ≤ 2 := by
    have t : L.natDegree ≤ 2 := by
      have a := natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
      have b := natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
      simp only [natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
      exact a.trans (max_le (by decide) b)
    have d := natDegree_mul_le (p:=(C A.gamma)^4) (q:=L)
    rw [natDegree_pow,natDegree_C,mul_zero,zero_add] at d
    exact d.trans t
  have form : Ndom=A.nu^4+(C A.gamma)^4*L := A.loc
  have d := natDegree_add_le (A.nu^4) ((C A.gamma)^4*L)
  rw [←form,locator_degree,natDegree_pow] at d
  omega

theorem companion_T_degree39 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Rn : R ≠ 0) (Tn : T ≠ 0) (phi : A.secondPhi B≠0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (large : bound4 D s-2097152 < 4*spatialDegree R) :
    spatialDegree T+524288 ≤ spatialDegree R ∧ 4*spatialDegree R ≤ bound4 D s := by
  have pair := A.quartic_infinity Tn normal
  have ts : spatialDegree T+524288 ≤ spatialDegree R := by
    have h := high_degree A
    have nu : A.nu ≠ 0 := fun z => by rw [z,natDegree_zero] at h; omega
    have nn : planeMap A.nu ≠ 0 :=
      fun z => nu ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
    by_contra bad
    have hi : spatialDegree R < spatialDegree (planeMap A.nu*T) := by
      rw [spatialDegree_mul nn Tn,spatialDegree_algebraMap]
      omega
    obtain ⟨un,eq⟩ := spatialDegree_add_of_lt Rn (mul_ne_zero nn Tn) hi
    have low := pair.2.resolve_left un
    omega
  have exactHigh : A.nu.natDegree=524288 := by
    have hb := high_degree A
    let L := ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
    have right : ((C A.gamma)^4*L).natDegree ≤ 2 := by
      have t : L.natDegree ≤ 2 := by
        have a := natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
        have b := natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
        simp only [natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
        exact a.trans (max_le (by decide) b)
      have d := natDegree_mul_le (p:=(C A.gamma)^4) (q:=L)
      rw [natDegree_pow,natDegree_C,mul_zero,zero_add] at d
      exact d.trans t
    have form : Ndom=A.nu^4+(C A.gamma)^4*L := A.loc
    have hi : ((C A.gamma)^4*L).natDegree < (A.nu^4).natDegree := by rw [natDegree_pow]; omega
    have d := natDegree_add_eq_left_of_natDegree_lt hi
    rw [←form,locator_degree,natDegree_pow] at d
    omega
  have nn : planeMap A.nu ≠ 0 := by
    intro z
    have nu : A.nu=0 := (IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)
    rw [nu,natDegree_zero] at exactHigh
    omega
  have lo : spatialDegree R ≤ spatialDegree T+524288 := by
    by_contra! h
    have hi : spatialDegree (planeMap A.nu*T) < spatialDegree R := by
      rw [spatialDegree_mul nn Tn,spatialDegree_algebraMap,exactHigh]
      omega
    obtain ⟨un,eq⟩ := spatialDegree_add_of_lt (mul_ne_zero nn Tn) Rn hi
    rw [add_comm] at un eq
    have low := pair.2.resolve_left un
    omega
  have tb := pair.1
  omega

/-- Treat the denominator and numerator contributions separately in the second
companion. The latter is controlled by the signed degree of R. -/
theorem split_infinity_6434 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Rn : R ≠ 0) (Tn : T ≠ 0) (phi : A.secondPhi B≠0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (large : bound4 D s-2097152 < 4*spatialDegree R) :
    2097152-bound4 D s-4*(B.den.natDegree:ℤ) ≤ -4*spatialDegree (A.secondPhi B) ∨
    524288-spatialDegree R-(max B.num.natDegree B.den.natDegree:ℤ) ≤ -spatialDegree (A.secondPhi B) := by
  let u := R+planeMap A.nu*T
  let d := planeMap B.den
  let n := planeMap B.num
  let g := planeMap (C A.gamma)
  let dz : ℤ := max B.num.natDegree B.den.natDegree
  have pair := A.quartic_infinity Tn normal
  have ts : spatialDegree T+524288 ≤ spatialDegree R := by
    have h := high_degree A
    have nu : A.nu ≠ 0 := fun z => by rw [z,natDegree_zero] at h; omega
    have nn : planeMap A.nu ≠ 0 :=
      fun z => nu ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
    by_contra bad
    have hi : spatialDegree R < spatialDegree (planeMap A.nu*T) := by
      rw [spatialDegree_mul nn Tn,spatialDegree_algebraMap]
      omega
    obtain ⟨un,eq⟩ := spatialDegree_add_of_lt Rn (mul_ne_zero nn Tn) hi
    have low := pair.2.resolve_left un
    omega
  have eq : A.secondPhi B=d*u+g*n*T := by
    unfold secondPhi secondG alphaG
    rw [map_add,map_mul,map_mul]
    unfold d u g n
    ring
  have first (hn : d*u≠0) : 4*spatialDegree (d*u)≤bound4 D s-2097152+4*(B.den.natDegree:ℤ) := by
    have un := right_ne_zero_of_mul hn
    rw [spatialDegree_mul (left_ne_zero_of_mul hn) un]
    change 4*(spatialDegree (planeMap B.den)+spatialDegree u)≤_
    rw [spatialDegree_algebraMap]
    have b := pair.2.resolve_left un
    change 4*spatialDegree u≤bound4 D s-2097152 at b
    omega
  have second (hn : g*n*T≠0) : spatialDegree (g*n*T)≤spatialDegree R+dz-524288 := by
    have gn' := left_ne_zero_of_mul hn
    rw [spatialDegree_mul gn' Tn,spatialDegree_mul (left_ne_zero_of_mul gn') (right_ne_zero_of_mul gn')]
    change spatialDegree (planeMap (C A.gamma))+spatialDegree (planeMap B.num)+spatialDegree T≤_
    rw [spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
    have m : (B.num.natDegree:ℤ)≤dz := le_max_left _ _
    omega
  rw [eq] at phi ⊢
  by_cases l : d*u=0
  · rw [l,zero_add] at phi ⊢
    have hb := second phi
    change _ ∨ 524288-spatialDegree R-dz ≤ _
    omega
  by_cases r : g*n*T=0
  · rw [r,add_zero] at phi ⊢
    have hb := first phi
    omega
  rcases le_max_iff.mp (spatialDegree_add_le phi) with z|z
  · have hb := first l
    omega
  · have hb := second r
    change _ ∨ 524288-spatialDegree R-dz ≤ _
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
