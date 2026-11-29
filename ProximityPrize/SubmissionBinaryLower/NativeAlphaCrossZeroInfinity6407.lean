import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaPlaces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

private theorem mapped_nonzero (a : K[X]) (h : a≠0) : planeMap a≠0 :=
  fun z => h ((IsFractionRing.injective K[X] E) (by simpa using z))

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

/-- Cross-zero identifies the two reduced parameters up to one nonzero
constant. This gives the same local orders for their source and locator. -/
theorem cross_zero_proportional (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Pzero : A.P=0) :
    ∃ k : K, k≠0 ∧ B.den=C k*A.layer.den ∧ B.num=C k*A.layer.num ∧
      A.secondG B=C k*A.G ∧
      alphaY (C A.eta) B.num B.den=(C k)^4*A.Y ∧
      A.secondPhi B=planeMap (C k)*A.phi := by
  have zero : A.cross B=0 := by
    have mz : planeMap (A.cross B)=0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp ((A.cross_eq B).symm.trans Pzero)).resolve_left B.next_ne)
    exact (IsFractionRing.injective K[X] E) (by simpa using mz)
  have cross : A.layer.num*B.den=B.num*A.layer.den :=
    (eq_neg_of_add_eq_zero_left zero).trans (CharTwo.neg_eq _)
  have d₁ : A.layer.den∣B.den := by
    apply A.layer.coprime.symm.dvd_of_dvd_mul_right
    rw [mul_comm, cross, mul_comm]
    exact dvd_mul_right _ _
  have d₂ : B.den∣A.layer.den := by
    apply B.coprime.symm.dvd_of_dvd_mul_right
    rw [mul_comm,←cross,mul_comm]
    exact dvd_mul_right _ _
  have deg : B.den.natDegree≤A.layer.den.natDegree := natDegree_le_of_dvd d₂ A.layer.den_ne
  obtain ⟨g, hg⟩ := d₁
  have gn : g≠0 := fun z => B.den_ne (by rw [hg,z,mul_zero])
  have gd : g.natDegree=0 := by
    rw [hg,natDegree_mul A.layer.den_ne gn] at deg
    omega
  let k := g.coeff 0
  have gc : g=C k := eq_C_of_natDegree_eq_zero gd
  have kn : k≠0 := fun z => gn (by rw [gc,z,map_zero])
  have sd : B.den=C k*A.layer.den := by rw [hg,gc,mul_comm]
  have sn : B.num=C k*A.layer.num := by
    apply mul_right_cancel₀ A.layer.den_ne
    rw [←cross,sd]
    ring
  refine ⟨k,kn,sd,sn,?_,?_,?_⟩
  · unfold secondG G alphaG
    rw [sd,sn]
    ring
  · unfold NativeAlphaData.Y alphaY
    rw [sd,sn]
    ring
  · unfold secondPhi phi secondG G alphaG
    rw [sd,sn]
    simp only [map_add,map_mul]
    ring

theorem second_phi_cross_zero (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Pzero : A.P=0) (PhiZ : A.secondPhi B≠0) :
    B.den.natDegree=A.layer.den.natDegree ∧ A.phi≠0 ∧
      spatialDegree (A.secondPhi B)=spatialDegree A.phi ∧
      spatialDegree (rationalOdd A.layer.next)=spatialDegree B.next+2*(A.layer.den.natDegree:ℤ) := by
  obtain ⟨k,kn,hd,_,_,_,hp⟩ := A.cross_zero_proportional B Pzero
  have kd := C_ne_zero.mpr kn
  have deg : B.den.natDegree=A.layer.den.natDegree := by
    rw [hd,natDegree_mul kd A.layer.den_ne,natDegree_C,zero_add]
  have ph : A.phi≠0 := fun z => PhiZ (by rw [hp,z,mul_zero])
  have pd : spatialDegree (A.secondPhi B)=spatialDegree A.phi := by
    rw [hp,spatialDegree_mul (mapped_nonzero _ kd) ph,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add]
  have u := congrArg spatialDegree B.odd_eq
  have bn := mapped_nonzero _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero 2 bn),spatialDegree_pow bn,spatialDegree_algebraMap,deg] at u
  refine ⟨deg,ph,pd,?_⟩
  omega

theorem second_phi_cross_zero_infinity (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Pzero : A.P=0) (PhiZ : A.secondPhi B≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    -2*spatialDegree (A.secondPhi B)=
      2*(524288+spatialDegree A.layer.next+A.layer.den.natDegree)-
        spatialDegree (planeMap q*nativeShiftedQuotient s q r) := by
  obtain ⟨_,yn,yd,_⟩ := A.second_phi_cross_zero B Pzero PhiZ
  have qe : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
  have gn : planeMap A.G≠0 := fun z => mapped_nonzero q qn
    (by rw [qe,z,zero_pow (by decide),mul_zero])
  have eq : planeMap q*nativeShiftedQuotient s q r=(A.layer.next*planeMap A.G*A.phi)^2 := by
    rw [A.shifted_eq r p2 q2 r2 normal]
    linear_combination (A.layer.next*A.phi^2)*qe
  rw [eq,spatialDegree_pow (mul_ne_zero (mul_ne_zero A.layer.next_ne gn) yn),
    spatialDegree_mul (mul_ne_zero A.layer.next_ne gn) yn,spatialDegree_mul A.layer.next_ne gn,
    spatialDegree_algebraMap,A.G_degree bn qn q2 width,yd]
  push_cast
  ring

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
