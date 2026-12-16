import ProximityPrize.SubmissionBinaryLower.NativeCompanionNonzeroResolution6438
import ProximityPrize.SubmissionBinaryLower.NativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
import ProximityPrize.SubmissionBinaryLower.NativeCrossBridge6430
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralRdegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareSize6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondInfinity6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCrossZeroInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 6200

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

/-- Companion bound on the native signed degrees before selecting an interpolation plan. -/
theorem native_companion_bound6430 {D : KerD45Data}
    (s : KerD45Syzygy D) (p0 : s.P0≠0)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D)≠0)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Φn : A.secondPhi B≠0)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<447200)
    (gateI : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  (278374*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2503246*(D.n0:ℤ)+1251537*(D.n1:ℤ)-
      1061813*(D.n3:ℤ)-56084*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
  275525*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2486891*(D.n0:ℤ)+1243347*(D.n1:ℤ)-
      1104111*(D.n3:ℤ)-63522*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
  279152*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2562169*(D.n0:ℤ)+1281003*(D.n1:ℤ)-
      1132148*(D.n3:ℤ)-57519*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+27691*(B6407H16Total.nativeExceptional D:ℤ)) ∨
    ((275350 * 1000000 ≤ 1000000 * ((D.W_F : ℤ) - 5242874) + 2486891 * (D.n0 : ℤ) +
        1243347 * (D.n1 : ℤ) - 1104111 * (D.n3 : ℤ) -
        63522 * ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ)) ∧
     (276128 * 1000000 ≤ 1000000 * ((D.W_F : ℤ) - 5242874) + 2486891 * (D.n0 : ℤ) +
        1243347 * (D.n1 : ℤ) - 1104111 * (D.n3 : ℤ) -
        60000 * ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ))) := by
  by_cases Pzero : A.P=0
  case neg =>
    rcases native_companion_nonzero_resolution6438 s p0 p q r qn p2 q2 r2 On R T Tn norm A B Φn Pzero width gateI cap primitive with good | more
    · exact Or.inl (Or.inr (Or.inl good))
    · exact Or.inr more
  left
  let t : ℤ := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let a : ℤ := (D.gj 2).natDegree
  let h : ℤ := ((D.gj 1).natDegree:ℤ)-2097152
  let Kd := nativeDeterminantValue p q r
  let k := spatialDegree Kd
  let E₀ := planeMap q*nativeShiftedQuotient s q r
  let e := spatialDegree E₀
  let ε := max 0 (spatialDegree (planeValue s)-wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let ρ := spatialDegree R
  let d₁ := spatialDegree A.layer.next
  let dy : ℤ := A.layer.den.natDegree
  let dz : ℤ := max B.num.natDegree B.den.natDegree
  let d₂ := spatialDegree B.next
  let dp := spatialDegree A.P
  let fo := spatialDegree (rationalOdd A.layer.next)
  let pole : ℤ := A.secondPhiPoleDegree B
  let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  have bn : D.gj 1≠0 := fun z => p0 (native_P0_zero_of_middle_zero s z)
  have w0 : 5242874≤D.W_F := by
    have h := D.hWF_lo
    change 5242875≤D.W_F+1 at h
    omega
  have w : (wY:ℤ)=1048575 := by decide
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have uN := native_shifted_quotient_nonzero s p0 q r q2 r2
  have kN : Kd≠0 := native_determinant_nonzero s p q r p2 q2 r2
  have EN : E₀≠0 := mul_ne_zero (nz _ qn) uN
  have phiCap : 2*φ+ε+3≤2*t := by
    have u := native_wronskian_cap_with_excess s 2 1 q qn q2
    change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
    change (q.natDegree:ℤ)=1048576+φ at qdeg
    unfold t
    omega
  have kcap : k+ε+5≤2*t := by
    have h := native_wronskian_quotient_cap s kN p2 q2 r2
    change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
    unfold t
    omega
  have fdeg : φ=d₁+2*dy := by
    have eq := congrArg spatialDegree A.layer.odd_eq
    have dn := nz _ A.layer.den_ne
    rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at eq
    exact eq
  have aCap : a≤t := by
    have e := D.natDegree_gj_le 2
    change (D.gj 2).natDegree≤D.W_F+1-5242875 at e
    unfold a t
    omega
  have hCap : h+2≤t := by
    have e := D.natDegree_gj_le 1
    change (D.gj 1).natDegree≤D.W_F+1-3145725 at e
    unfold h t
    omega
  have ⟨Rn,Rlo⟩ := native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
  have Rlo' : 524288+4*(D.n3:ℤ)≤ρ+k+3*l := Rlo
  have poleLower : -spatialDegree (A.secondPhi B)≤pole := by
    let Φ := extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
    rw [←spatialDegree_extend (algebraMap K (AlgebraicClosure K)) _ Φn]
    change -(((ratModel Φ).num.natDegree:ℤ)-(ratModel Φ).denom.natDegree)≤
      ((ratModel Φ).denom.natDegree:ℤ)
    have n0 : 0≤((ratModel Φ).num.natDegree:ℤ) := by positivity
    linarith only [n0]
  have poleBudget : 2097152-NativeAlphaData.bound4 D s-4*dz≤4*pole := by
    have h := A.second_phi_infinity B Tn Φn norm
    change 2097152-NativeAlphaData.bound4 D s-4*dz≤ -4*spatialDegree (A.secondPhi B) at h
    linarith only [h,poleLower]
  have degreeBudget : 4*dz+2*d₂≤d₁ := A.second_layer_degree_lower B
  have loss : (1048576+φ)-e= -spatialDegree (nativeShiftedQuotient s q r) := by
    unfold e E₀
    rw [spatialDegree_mul (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
    ring
  have finite := native_alpha_nonzero_phi_signed_bounds6430 A B p0 bn qn r p2 q2 r2 Rn Tn Φn
    norm width cap primitive
  have polar : e ≤ k ∨ e ≤ 2*a+4*ρ := by
    let b := planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
    have cn' := nz _ (C_ne_zero.mpr locator_structure.2.1)
    have an := nz _ D.g2_ne_zero
    have rel : E₀=Kd+b := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
    have bdeg : spatialDegree b=2*a+4*ρ := by
      unfold b
      rw [spatialDegree_mul (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
        spatialDegree_mul cn' (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn,
        spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
      push_cast
      simp only [a,ρ,zero_add]
    have hd := spatialDegree_add_le (rel ▸ EN)
    rw [←rel,bdeg] at hd
    exact le_max_iff.mp hd
  have comp := native_shifted_degree_max s q r qn uN qdeg (native_r_wronskian_degree_cap s r r2)
  have zCap : z ≤ t := by
    obtain ⟨g,gn,_,fact⟩ := B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
    have hdn : B6407ScaledShearPullback.denominator (D.gj 2) ≠ 0 :=
      fun h => D.g2_ne_zero (by simpa [h] using fact.symm)
    have hd := congrArg Polynomial.natDegree fact
    rw [Polynomial.natDegree_mul gn hdn] at hd
    unfold z
    unfold a at aCap
    omega
  have extra : (1048576+φ)-e+2*pole+d₁-2*d₂≤3*k+10*l-12*(D.n3:ℤ)+a-z := by
    rw [loss]
    exact finite.2.1
  have total := Companion32.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive
  have od := congrArg spatialDegree B.odd_eq
  have dn := nz _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at od
  have den : fo ≤ d₂+2*dz := by
    change fo=d₂+2*(B.den.natDegree:ℤ) at od
    have le : (B.den.natDegree:ℤ) ≤ dz := by unfold dz; exact_mod_cast le_max_right _ _
    omega
  have firstBudget : 4*dy+2*d₁ ≤ a+h := by
    have fb := A.first_layer_degree_lower_6438 bn
    have md : (A.layer.den.natDegree:ℤ) ≤ (max A.layer.num.natDegree A.layer.den.natDegree:ℤ) := by
      exact_mod_cast le_max_right A.layer.num.natDegree A.layer.den.natDegree
    unfold dy a h d₁
    omega
  have eCap : 2*e ≤ 2*φ+a+h+NativeAlphaData.bound4 D s := by
    have ec := A.shifted_e_degree_cap_6438 p0 bn qn r p2 q2 r2 Tn norm
    change (q.natDegree:ℤ)=1048576+φ at qdeg
    unfold e E₀ a h
    omega
  refine companion_projection6430 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo
    (NativeAlphaData.bound4 D s) pole (B6407H16Total.nativeExceptional D) (by positivity) (by unfold z; positivity) zCap (by positivity) (by positivity)
    (by positivity) (by simp [l]) (by unfold dz; positivity) (by unfold dy; positivity)
    aCap hCap (le_max_left _ _)
    kcap phiCap fdeg poleBudget degreeBudget comp polar rfl
    (A.second_plane_degree_cap bn qn Rn p2 q2 width) Rlo' extra den firstBudget eCap ?_
  · have inf := A.second_phi_cross_zero_infinity B Pzero Φn bn qn r p2 q2 r2 width norm
    change -2*spatialDegree (A.secondPhi B)=2*(524288+d₁+dy)-e at inf
    have hEq : a+h+2*d₂ = 3*d₁ := by
      have eq := A.cross_zero_middle_degree_eq_6438 B bn Pzero
      unfold a h d₂ d₁
      omega
    refine ⟨(A.second_phi_cross_zero B Pzero Φn).2.2.2,by linarith only [inf,poleLower],?_,
      (total.2 Pzero).1.1,(total.2 Pzero).1.2,hEq,?_⟩
    · have f : -3*spatialDegree (nativeShiftedQuotient s q r)+18*pole+
          max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z) ≤ 18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ) :=
        finite.2.2 Pzero
      linarith only [loss,f]
    · rw [loss]
      obtain ⟨tag,row⟩ := (total.2 Pzero).2
      cases tag with
      | even => exact Or.inl row
      | product =>
        right; left
        obtain ⟨r1,r2⟩ := row
        change 0 ≤ 234*(k-4*(D.n3:ℤ))-260*pole+72*a+104*d₂-36*z+780*l-36*(D.n1:ℤ)+
          26*((NativeAlphaData.bound4 D s-2097152)/2) at r1
        change 0 ≤ 3*(k-4*(D.n3:ℤ))-2*pole+a-z+10*l+
          ((NativeAlphaData.bound4 D s-2097152)/2) at r2
        have lo : 2*((NativeAlphaData.bound4 D s-2097152)/2) ≤
            NativeAlphaData.bound4 D s-2097152 := by omega
        exact ⟨by linarith only [r1,lo], by linarith only [r2,lo]⟩
      | quotientFlat => exact Or.inr (Or.inr (Or.inl row))
      | quotientLog =>
        right; right; right; left
        obtain ⟨r1,r2,r3⟩ := row
        change 0 ≤ 14*(k-4*(D.n3:ℤ))-6*(-spatialDegree (nativeShiftedQuotient s q r))-8*pole+
          3*a+4*d₂-2*d₁-z+50*l-4*(D.n1:ℤ)+2*0 at r3
        rw [mul_zero,add_zero] at r3
        exact ⟨r1, r2, r3⟩
      | logarithm => exact Or.inr (Or.inr (Or.inr (Or.inr row)))
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
