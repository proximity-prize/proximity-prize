import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogSum6430
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearDivisibility6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R BetaKernel.Table B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

/-- Geometric projection of the native terminal data, independent of price and gap rows. -/
theorem native_degree_rows (data : A.TerminalData B r) (input : NativeInputs A r) :
    DegreeRows (terminalCoordinates A B r) := by
  obtain ⟨p0, bn, qn, p2, q2, r2, Tn, norm, width, cap, primitive⟩ := input
  have On : rationalOdd (nativeBetaCoefficient D) ≠ 0 := by
    rw [A.layer.odd_eq]
    exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (plane_ne A.layer.den_ne))
  let t : ℤ := (D.W_F:ℤ)-5242874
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
  let dp := spatialDegree A.P
  let d₂ := spatialDegree B.next
  let fo := spatialDegree (rationalOdd A.layer.next)
  let x := terminalCoordinates A B r
  have w : (wY : ℤ) = 1048575 := by decide
  have w0 : 5242874 ≤ D.W_F := by
    have h := D.hWF_lo
    change 5242875 ≤ D.W_F+1 at h
    omega
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have kN : Kd≠0 := data.det_ne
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
    have dn := plane_ne A.layer.den_ne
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
  have base0 : terminalSmall.Predicate0 x := by change (0:ℚ)≤D.n0; positivity
  have base1 : terminalSmall.Predicate1 x := by change (0:ℚ)≤D.n1; positivity
  have base2 : terminalSmall.Predicate2 x := by change (0:ℚ)≤D.n3; positivity
  have base9 : terminalSmall.Predicate9 x := by change (a:ℚ)≤(t:ℚ); exact_mod_cast aCap
  have base10 : terminalSmall.Predicate10 x := by change (h:ℚ)+2≤(t:ℚ); exact_mod_cast hCap
  have base8 : terminalSmall.Predicate8 x := by
    change (0:ℚ)≤(ε:ℚ)
    exact_mod_cast (le_max_left (0:ℤ) (spatialDegree (planeValue s)-wY))
  have base11 : terminalSmall.Predicate11 x := by
    change (k:ℚ)+(ε:ℚ)+5≤2*(t:ℚ)
    exact_mod_cast kcap
  have base12 : terminalSmall.Predicate12 x := by
    change 2*(φ:ℚ)+(ε:ℚ)+3≤2*(t:ℚ)
    exact_mod_cast phiCap
  have base13 : terminalSmall.Predicate13 x := by
    change (φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ)
    exact_mod_cast fdeg
  have Pn : A.P≠0 := by
    intro z
    have eq := A.cross_eq B
    rw [z] at eq
    exact mul_ne_zero B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)) eq.symm
  have Rn : R≠0 := data.R_ne
  have degree := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have sdeg := degree.degree_S
  change (spatialDegree data.S:ℚ)=(k:ℚ)+(ρ:ℚ)-(524288+((fo:ℚ)-(d₂:ℚ))/2) at sdeg
  have base14 : terminalSmall.Predicate14 x := by
    change (d₂:ℚ)≤(fo:ℚ)
    have eq := congrArg spatialDegree B.odd_eq
    have dn := plane_ne B.den_ne
    rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,
      spatialDegree_algebraMap] at eq
    have lower : d₂≤fo := by
      change fo=d₂+2*(B.den.natDegree:ℤ) at eq
      omega
    exact_mod_cast lower
  have base15 : terminalSmall.Predicate15 x := by
    change 2*(dp:ℚ)+(d₁:ℚ)+1≤(a:ℚ)+(h:ℚ)
    have b := A.first_cross_degree bn Pn
    have intH : 2*dp+d₁+1≤a+h := by unfold a h dp d₁; linarith only [b]
    exact_mod_cast intH
  have base16 : terminalSmall.Predicate16 x := by
    change (e:ℚ)=2*(d₁:ℚ)+2*(dy:ℚ)+(dp:ℚ)+(-(fo:ℚ))+2*(ρ:ℚ)
    have b := (data.signed_degree_rows bn qn q2 width).1
    have z := congrArg (fun n : ℤ => (n:ℚ)) b
    push_cast at z
    change (e:ℚ)=1048576+(φ:ℚ)+(d₁:ℚ)+(dp:ℚ)-(d₂:ℚ)+
      2*(spatialDegree data.S:ℚ)-2*(k:ℚ) at z
    have phid : (φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ) := by exact_mod_cast fdeg
    linarith only [z,sdeg,phid]
  have base17 : terminalSmall.Predicate17 x := by
    change (a:ℚ)+((d₁:ℚ)-2*(d₂:ℚ))+4*((k:ℚ)+(ρ:ℚ)-(524288+((fo:ℚ)-(d₂:ℚ))/2))+
      2097176≤9*(t:ℚ)
    have b := Int.cast_le (R:=ℚ).mpr (data.resultant_degree_cap p2 q2 r2)
    push_cast at b
    have tQ : (t:ℚ)=(D.W_F:ℚ)-5242874 := by unfold t; push_cast; rfl
    rw [tQ]
    have b' : ((D.gj 2).natDegree:ℚ)+(d₁:ℚ)-2*(d₂:ℚ)+4*(spatialDegree data.S:ℚ)+2097176≤9*((D.W_F:ℚ)-5242874) := b
    have aQ : (a:ℚ)=((D.gj 2).natDegree:ℚ) := Int.cast_natCast _
    rw [aQ]
    linarith only [b',sdeg]
  have plane : terminalSmall.FirstPlaneUpper x := by
    have lim := A.first_plane_degree_cap bn qn Pn Rn p2 q2 width On
    rcases lim with lim|lim
    · left
      change (dp:ℚ)+(ρ:ℚ)≤(dy:ℚ)+(t:ℚ)/2+(-(2:ℚ))
      have h : 2*(dp+ρ)≤2*dy+t-4 := lim
      have b := Int.cast_le (R:=ℚ).mpr h
      push_cast at b
      linarith only [b]
    · right
      change (dp:ℚ)+(ρ:ℚ)≤(dy:ℚ)+((h:ℚ)+(t:ℚ)-(φ:ℚ))/2+(-((ε:ℚ)/4))+(-(7/4:ℚ))
      have z : 4*(dp+ρ)≤4*dy+2*(h+t-φ)-ε-7 := lim
      have b := Int.cast_le (R:=ℚ).mpr z
      push_cast at b
      linarith only [b]
  have shifted : terminalSmall.ShiftedUpper x := by
    have rcap := native_r_wronskian_degree_cap s r r2
    have nzShift := native_shifted_quotient_nonzero s p0 q r q2 r2
    have h := native_shifted_degree_max s q r qn nzShift qdeg rcap
    rcases h with first|second
    · left
      change (e:ℚ)≤(φ:ℚ)+(t:ℚ)-4
      have h : e≤φ+t-4 := first
      exact_mod_cast h
    · right
      change (e:ℚ)≤2*(φ:ℚ)+2*(ε:ℚ)-2
      exact_mod_cast second
  have polar : terminalSmall.PolarUpper x := by
    have nzShift := native_shifted_quotient_nonzero s p0 q r q2 r2
    have EN : E₀≠0 := mul_ne_zero (plane_ne qn) nzShift
    let b := planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
    have cn' := plane_ne (C_ne_zero.mpr locator_structure.2.1)
    have an := plane_ne D.g2_ne_zero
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
    have h := le_max_iff.mp hd
    rcases h with h|h
    · left
      change (e:ℚ)≤(k:ℚ)
      exact_mod_cast h
    · right
      change (e:ℚ)≤2*(a:ℚ)+4*(ρ:ℚ)
      exact_mod_cast h
  have odd : 2*x 18+1 ≤ x 15 := by
    change 2*(spatialDegree (rationalOdd A.layer.next):ℚ)+1 ≤ (spatialDegree A.layer.next:ℚ)
    exact_mod_cast rationalOdd_spatial_cap _ A.nextOdd_ne
  have sr : sRow x := by
    have z := NativeAlphaData.TerminalData.S_degree_lower A B data p0 bn qn p2 q2 r2 Tn norm cap primitive
    have hz := Int.cast_le (R:=ℚ).mpr z
    push_cast at hz
    unfold sRow qDegree
    change 4*(D.n3:ℚ)-2*(D.n1:ℚ)-3*(D.n0:ℚ) ≤
      x 10+x 14-(524288+(x 18-x 19)/2)
    linarith only [hz, degree.degree_S]
  exact ⟨base0, base1, base2, base8, base9, base10, base11, base12, base13,
    base14, base15, base16, base17, odd, plane, shifted, polar, sr⟩

private theorem reduced_den_degree_le {F : Type*} [Field F] (a : F[X]) (an : a ≠ 0) :
    (B6407ScaledShearPullback.denominator a).natDegree ≤ a.natDegree := by
  let g := EuclideanDomain.gcd a a.derivative
  have ga : g ∣ a := EuclideanDomain.gcd_dvd_left _ _
  have gn : g ≠ 0 := by
    intro z
    exact an (by rwa [z, zero_dvd_iff] at ga)
  have eq : g * B6407ScaledShearPullback.denominator a = a :=
    EuclideanDomain.mul_div_cancel' gn ga
  exact natDegree_le_of_dvd ⟨g, eq.symm.trans (mul_comm _ _)⟩ an

theorem reduced_leading_coordinate :
    ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) ≤ terminalCoordinates A B r 8 := by
  change ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) ≤
    (((D.gj 2).natDegree : ℤ) : ℚ)
  rw [Int.cast_natCast]
  exact Nat.cast_le.mpr (reduced_den_degree_le _ D.g2_ne_zero)

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
