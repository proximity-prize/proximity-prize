import ProximityPrize.SubmissionBinaryLower.AlphaDiscriminantThree6415
import ProximityPrize.SubmissionBinaryLower.AlphaDiscriminantFive6415
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralRdegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaDiscriminantRowsJoint6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquarePhysical
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstFinite6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminantJoint6412

open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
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

private theorem price_failure {x : ℕ→ℚ} {w n₀ n₁ n₃ e : ℤ}
    (wf : x 2=w) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (ex : x 7=e)
    (no : ¬B6412JointH16Total.EncodedPass w n₀ n₁ n₃ e) : PriceFailure x := by
  exact price_failure_extended wf a b c ex no

theorem native_first_discriminant_excluded {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {Pz : K[X]} {Az : Finset I} (n : NativeAt f z Pz Az)
    (low : GeometricRepresentative n) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 418946)
    (s : KerD45Syzygy n.D) (p0 : s.P0≠0)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(n.D.gj 2*n.D.gj 0).derivative)
    (q2 : q^2=(n.D.gj 2*n.D.gj 1).derivative) (r2 : r^2=(n.D.gj 1*n.D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient n.D)≠0)
    (R T : E) (Tn : T≠0) (norm : (n.D.f1.map planeMap).eval (planeValue s)/planeMap (n.D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (A : NativeAlphaData s p q R T) (cn : A.discriminant≠0)
    (unpaid : ¬B6412JointH16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D)) (middleLo : 5430001 ≤ f.WF) : False := by
  let D := n.D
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
  let dp := spatialDegree A.P
  let fo := spatialDegree (rationalOdd A.layer.next)
  let dc := spatialDegree A.discriminant
  let x : ℕ→ℚ
    | 0 => 1
    | 1 => t
    | 2 => D.W_F
    | 3 => l
    | 4 => D.n0
    | 5 => D.n1
    | 6 => D.n3
    | 7 => B6407H16Total.nativeExceptional D
    | 8 => a
    | 9 => h
    | 10 => k
    | 11 => e
    | 12 => ε
    | 13 => φ
    | 14 => ρ
    | 15 => d₁
    | 16 => dy
    | 17 => dp
    | 18 => fo
    | 19 => dc
    | _ => 0
  have bn : D.gj 1≠0 := fun z => p0 (native_P0_zero_of_middle_zero s z)
  have w0 : 5242874≤D.W_F := by
    have h := D.hWF_lo
    change 5242875≤D.W_F+1 at h
    omega
  have w : (wY:ℤ)=1048575 := by decide
  have ⟨_,width⟩ := native_representative_beta_gates n low geometry
  have width6410 := nonzeroSquare.native_plane6410 n low plane6410
  have widthI : t+2*l<418946 := by
    change D.W_F+1-5242875+2*(D.n0+D.n1)<418946 at width6410
    unfold t l
    omega
  have gateI : 3*t+4*l<1048576 := by
    have h := native_pure_square_derivative_gate n low derivativeGate
    change 3*(D.W_F-5242874)+4*(D.n0+D.n1)<1048576 at h
    unfold t l
    omega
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
  have ⟨Rn,Rlo⟩ := native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm low.orderCap gateI
  have Rlo' : 524288+4*(D.n3:ℤ)≤ρ+k+3*l := Rlo
  have fin : 5*(1048576+φ)≤5*e+5*k+4*dp+2*dc+d₁+23*l-21*(D.n3:ℤ) :=
    native_first_discriminant_pole_degree A p0 bn qn r p2 q2 r2 cn low.orderCap n.primitiveFibre width On
  have Pcap : 2*dp≤a+h-d₁-1 := by
    have hh := A.first_cross_degree bn (A.P_ne_of_discriminant_ne cn)
    change 2*dp≤((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-d₁-1 at hh
    unfold a h
    linarith only [hh]
  have Fcap : 2*fo+1≤d₁ := rationalOdd_spatial_cap _ A.nextOdd_ne
  have Ccap : 4*dc≤d₁+2*fo := A.discriminant_degree_cap cn
  have companion : CompanionUpper x := by
    have rcap := native_r_wronskian_degree_cap s r r2
    have h := native_shifted_degree_max s q r qn uN qdeg rcap
    rcases h with h|h
    · left
      change (e:ℚ)≤(φ:ℚ)+(t:ℚ)+(-4)
      have hi : e≤φ+t-4 := h
      have hq := Int.cast_le (R:=ℚ).mpr hi
      push_cast at hq
      linarith only [hq]
    · right
      change (e:ℚ)≤2*(φ:ℚ)+2*(ε:ℚ)+(-2)
      exact_mod_cast h
  let bPol := planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
  have cnPol := nz _ (C_ne_zero.mpr locator_structure.2.1)
  have anPol := nz _ D.g2_ne_zero
  have relPol : E₀=Kd+bPol := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
  have bdegPol : spatialDegree bPol=2*a+4*ρ := by
    unfold bPol
    rw [spatialDegree_mul (mul_ne_zero cnPol (pow_ne_zero _ anPol)) (pow_ne_zero _ Rn),
      spatialDegree_mul cnPol (pow_ne_zero _ anPol),spatialDegree_pow anPol,spatialDegree_pow Rn,
      spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
    push_cast
    simp only [a,ρ,zero_add]
  have polar : PolarUpper x := by
    have hd := spatialDegree_add_le (relPol ▸ EN)
    rw [←relPol,bdegPol] at hd
    have h := le_max_iff.mp hd
    rcases h with h|h
    · left
      change (e:ℚ)≤(k:ℚ)
      exact_mod_cast h
    · right
      change (e:ℚ)≤2*(a:ℚ)+4*(ρ:ℚ)
      exact_mod_cast h
  have polarK : PolarKUpper x := by
    have relK : Kd=E₀+bPol := by
      rw [relPol,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have hd := spatialDegree_add_le (relK ▸ kN)
    rw [←relK,bdegPol] at hd
    have h := le_max_iff.mp hd
    rcases h with h|h
    · left
      change (k:ℚ)≤(e:ℚ)
      exact_mod_cast h
    · right
      change (k:ℚ)≤2*(a:ℚ)+4*(ρ:ℚ)
      exact_mod_cast h
  have secondPlane : SecondPlaneUpper x := by
    have lim := A.second_plane_degree_cap bn qn Rn p2 q2 width
    rcases lim with lim|lim
    · left
      change (2:ℚ)*((a:ℚ)+(ρ:ℚ)+(fo:ℚ)-(d₁:ℚ)-(dy:ℚ))≤(t:ℚ)-(2:ℚ)
      have h : 2*(a+ρ+fo-d₁-dy)≤t-2 := lim
      have hb := Int.cast_le (R:=ℚ).mpr h
      push_cast at hb
      linarith only [hb]
    · right
      change (4:ℚ)*((a:ℚ)+(ρ:ℚ)+(fo:ℚ)-(d₁:ℚ)-(dy:ℚ))≤(2:ℚ)*((a:ℚ)+(t:ℚ)-(φ:ℚ))-(ε:ℚ)-(7:ℚ)
      have h : 4*(a+ρ+fo-d₁-dy)≤2*(a+t-φ)-ε-7 := lim
      have hb := Int.cast_le (R:=ℚ).mpr h
      push_cast at hb
      linarith only [hb]
  have hdy : Predicate31 x := by
    change (0:ℚ)≤(dy:ℚ)
    unfold dy; positivity
  have haux : Predicate32 x := by
    change (5430001:ℚ)≤(D.W_F:ℚ)
    exact_mod_cast (show 5430001≤D.W_F from n.weight.symm ▸ middleLo)
  have plane : FirstPlaneUpper x := by
    have hb := A.first_plane_degree_cap bn qn (A.P_ne_of_discriminant_ne cn) Rn p2 q2 width On
    rcases hb with hb|hb
    · left
      change (dp:ℚ)+(ρ:ℚ)≤(dy:ℚ)+(t:ℚ)/2+(-(2:ℚ))
      have hi : 2*(dp+ρ)≤2*dy+t-4 := hb
      have hq := Int.cast_le (R:=ℚ).mpr hi
      push_cast at hq
      linarith only [hq]
    · right
      change (dp:ℚ)+(ρ:ℚ)≤(dy:ℚ)+((h:ℚ)+(t:ℚ)-(φ:ℚ))/2+(-((ε:ℚ)/4))+(-(7/4:ℚ))
      have hi : 4*(dp+ρ)≤4*dy+2*(h+t-φ)-ε-7 := hb
      have hq := Int.cast_le (R:=ℚ).mpr hi
      push_cast at hq
      linarith only [hq]
  have nrows : NativeRows x := by
    constructor
    · change (0:ℚ)≤D.n0
      positivity
    · change (0:ℚ)≤D.n1
      positivity
    · change (0:ℚ)≤D.n3
      positivity
    · change (0:ℚ)≤B6407H16Total.nativeExceptional D
      positivity
    · change (B6407H16Total.nativeExceptional D:ℚ)+3*D.n3≤59519
      exact_mod_cast nonzeroSquare.native_alphabet_charge n low window
    · change (D.W_F:ℚ)=(t:ℚ)+5242874
      unfold t
      push_cast
      ring
    · change (l:ℚ)=(D.n0:ℚ)+D.n1
      simp [l]
    · change (t:ℚ)+2*(l:ℚ)<418946
      exact_mod_cast widthI
    · change (a:ℚ)≤(t:ℚ)
      exact_mod_cast aCap
    · change (h:ℚ)+2≤(t:ℚ)
      exact_mod_cast hCap
    · change (0:ℚ)≤(ε:ℚ)
      exact_mod_cast (le_max_left (0:ℤ) (spatialDegree (planeValue s)-wY))
    · change (k:ℚ)+(ε:ℚ)+5≤2*(t:ℚ)
      exact_mod_cast kcap
    · change 2*(φ:ℚ)+(ε:ℚ)+3≤2*(t:ℚ)
      exact_mod_cast phiCap
    · change (φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ)
      exact_mod_cast fdeg
    · change 2*(dp:ℚ)≤(a:ℚ)+(h:ℚ)-(d₁:ℚ)-1
      exact_mod_cast Pcap
    · change 2*(fo:ℚ)+1≤(d₁:ℚ)
      exact_mod_cast Fcap
    · change 4*(dc:ℚ)≤(d₁:ℚ)+2*(fo:ℚ)
      exact_mod_cast Ccap
    · change (524288:ℚ)+4*(D.n3:ℚ)≤(ρ:ℚ)+(k:ℚ)+3*(l:ℚ)
      have z := Int.cast_le (R:=ℚ).mpr Rlo'
      push_cast at z
      linarith only [z]
    · change 5*(1048576+(φ:ℚ))≤5*(e:ℚ)+5*(k:ℚ)+4*(dp:ℚ)+2*(dc:ℚ)+(d₁:ℚ)+
        23*(l:ℚ)+(-21)*(D.n3:ℚ)
      have z := Int.cast_le (R:=ℚ).mpr fin
      push_cast at z
      linarith only [z]
  have fail : PriceFailure x :=
    price_failure (w:=D.W_F) (n₀:=D.n0) (n₁:=D.n1) (n₃:=D.n3) (e:=B6407H16Total.nativeExceptional D)
      (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ)
          exact (Int.cast_natCast _).symm) unpaid
  have edeg : e=1048576+φ+spatialDegree (nativeShiftedQuotient s q r) := by
    dsimp only [e,E₀]
    rw [spatialDegree_mul (nz _ qn) uN]
    rw [show spatialDegree (planeMap q)=(q.natDegree:ℤ) from spatialDegree_algebraMap q]
    rw [qdeg]
  have threeN := discriminant_three_degree_6415 A p0 bn qn r p2 q2 r2 Rn norm cn low.orderCap n.primitiveFibre
  change -spatialDegree (nativeShiftedQuotient s q r) ≤ k+3*dc+6*l+6*(D.n3:ℤ) at threeN
  have h3I : 1048576+φ-e≤k+3*dc+6*l+6*(D.n3:ℤ) := by linarith only [threeN,edeg]
  have three : Predicate37 x := by
    change (1048576:ℚ)+(φ:ℚ)-(e:ℚ) ≤ (k:ℚ)+3*(dc:ℚ)+6*(l:ℚ)+6*(D.n3:ℚ)
    exact_mod_cast h3I
  have fiveN := discriminant_five_degree_6415 A p0 bn qn r p2 q2 r2 Rn norm cn low.orderCap n.primitiveFibre
  change (-5)*spatialDegree (nativeShiftedQuotient s q r) ≤
    5*k+4*dp+3*dc+22*l-27*(D.n3:ℤ) at fiveN
  have h5I : 5*(1048576+φ-e)≤5*k+4*dp+3*dc+22*l-27*(D.n3:ℤ) := by linarith only [fiveN,edeg]
  have five : Predicate38 x := by
    change 5*((1048576:ℚ)+(φ:ℚ)-(e:ℚ)) ≤ 5*(k:ℚ)+4*(dp:ℚ)+3*(dc:ℚ)+22*(l:ℚ)-27*(D.n3:ℚ)
    exact_mod_cast h5I
  exact exclude_rows x rfl nrows fail companion polar plane polarK secondPlane hdy haux three five

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminantJoint6412
