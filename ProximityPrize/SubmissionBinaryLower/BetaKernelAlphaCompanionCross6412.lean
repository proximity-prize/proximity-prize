import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaNonzeroCrossRows6412
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralRdegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquarePhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianPhysical
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondInfinity6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCrossZeroInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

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

theorem native_second_cross_zero6412 {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {Pz : K[X]} {Az : Finset I} (n : NativeAt f z Pz Az)
    (low : GeometricRepresentative n) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 421270)
    (s : KerD45Syzygy n.D) (p0 : s.P0≠0)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(n.D.gj 2*n.D.gj 0).derivative)
    (q2 : q^2=(n.D.gj 2*n.D.gj 1).derivative) (r2 : r^2=(n.D.gj 1*n.D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient n.D)≠0)
    (R T : E) (Tn : T≠0) (norm : (n.D.f1.map planeMap).eval (planeValue s)/planeMap (n.D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Φn : A.secondPhi B≠0)
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D))
    (extendedUnpaid : ¬B6412H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D)) :
    A.P=0 := by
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
  let dz : ℤ := max B.num.natDegree B.den.natDegree
  let d₂ := spatialDegree B.next
  let dp := spatialDegree A.P
  let fo := spatialDegree (rationalOdd A.layer.next)
  let β : ℚ := (NativeAlphaData.bound4 D s : ℚ)/4
  let pole : ℤ := A.secondPhiPoleDegree B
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
    | 17 => dz
    | 18 => d₂
    | 19 => dp
    | 20 => fo
    | 21 => β
    | 22 => pole
    | _ => 0
  have bn : D.gj 1≠0 := fun z => p0 (native_P0_zero_of_middle_zero s z)
  have w0 : 5242874≤D.W_F := by
    have h := D.hWF_lo
    change 5242875≤D.W_F+1 at h
    omega
  have w : (wY:ℤ)=1048575 := by decide
  have ⟨_,width⟩ := native_representative_beta_gates n low geometry
  have width6410 := nonzeroSquare.native_plane6410 n low plane6410
  have widthI : t+2*l<421270 := by
    change D.W_F+1-5242875+2*(D.n0+D.n1)<421270 at width6410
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
  have companion : alphaNonzeroCross6412.CompanionUpper x := by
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
  have fourth : alphaNonzeroCross6412.FourthUpper x := by
    unfold alphaNonzeroCross6412.FourthUpper alphaNonzeroCross6412.Predicate20
      alphaNonzeroCross6412.Predicate23 alphaNonzeroCross6412.Predicate24
    change 4*β≤(t:ℚ)-(a:ℚ)-4 ∨ 4*β≤4*(ε:ℚ)-4 ∨ 4*β≤(h:ℚ)+(-(a:ℚ))+2*(ε:ℚ)+(-2)
    have de : NativeAlphaData.bound4 D s=max (t-a-4) (max (4*ε-4) (h-a+2*ε-2)) := rfl
    have ce : 4*β=(NativeAlphaData.bound4 D s:ℚ) := by unfold β; ring
    rw [ce]
    rcases max_choice (t-a-4) (max (4*ε-4) (h-a+2*ε-2)) with first|rest
    · left
      rw [de,first]
      push_cast
      exact le_rfl
    rcases max_choice (4*ε-4) (h-a+2*ε-2) with second|third
    · right
      left
      rw [de,rest,second]
      push_cast
      exact le_rfl
    · right
      right
      rw [de,rest,third]
      push_cast
      linarith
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
  have finite := native_alpha_nonzero_phi_signed_bounds A B p0 bn qn r p2 q2 r2 Rn Tn Φn
    norm width low.orderCap n.primitiveFibre
  have base0 : alphaNonzeroCross6412.Predicate0 x := by change (0:ℚ)≤D.n0; positivity
  have base1 : alphaNonzeroCross6412.Predicate1 x := by change (0:ℚ)≤D.n1; positivity
  have base2 : alphaNonzeroCross6412.Predicate2 x := by change (0:ℚ)≤D.n3; positivity
  have base3 : alphaNonzeroCross6412.Predicate3 x := by change (0:ℚ)≤B6407H16Total.nativeExceptional D; positivity
  have base4 : alphaNonzeroCross6412.Predicate4 x := by
    change (B6407H16Total.nativeExceptional D:ℚ)+3*D.n3≤71152
    exact_mod_cast nonzeroSquare.native_alphabet_charge n low window
  have base5 : alphaNonzeroCross6412.Predicate5 x := by
    change (D.W_F:ℚ)=(t:ℚ)+5242874
    unfold t
    push_cast
    ring
  have base6 : alphaNonzeroCross6412.Predicate6 x := by change (l:ℚ)=(D.n0:ℚ)+D.n1; simp [l]
  have base7 : alphaNonzeroCross6412.Predicate7 x := by
    change (t:ℚ)+2*(l:ℚ)<421270
    exact_mod_cast widthI
  have base8 : alphaNonzeroCross6412.Predicate8 x := by change (a:ℚ)≤(t:ℚ); exact_mod_cast aCap
  have base9 : alphaNonzeroCross6412.Predicate9 x := by change (h:ℚ)+2≤(t:ℚ); exact_mod_cast hCap
  have base10 : alphaNonzeroCross6412.Predicate10 x := by
    change (0:ℚ)≤(ε:ℚ)
    exact_mod_cast (le_max_left (0:ℤ) (spatialDegree (planeValue s)-wY))
  have base11 : alphaNonzeroCross6412.Predicate11 x := by
    change (k:ℚ)+(ε:ℚ)+5≤2*(t:ℚ)
    exact_mod_cast kcap
  have base12 : alphaNonzeroCross6412.Predicate12 x := by
    change 2*(φ:ℚ)+(ε:ℚ)+3≤2*(t:ℚ)
    exact_mod_cast phiCap
  have base13 : alphaNonzeroCross6412.Predicate13 x := by
    change (φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ)
    exact_mod_cast fdeg
  have base14 : alphaNonzeroCross6412.Predicate14 x := by
    change (524288:ℚ)-β-(dz:ℚ)≤(pole:ℚ)
    have z := Int.cast_le (R:=ℚ).mpr poleBudget
    push_cast at z
    unfold β
    linarith only [z]
  have base15 : alphaNonzeroCross6412.Predicate15 x := by
    change 4*(dz:ℚ)+2*(d₂:ℚ)≤(d₁:ℚ)
    exact_mod_cast degreeBudget
  have extendedFailure : alphaNonzeroCross6412.PriceFailure x :=
    alphaNonzeroCross6412.price_failure_extended (x:=x) (wf:=D.W_F) (n₀:=D.n0) (n₁:=D.n1) (n₃:=D.n3) (e:=B6407H16Total.nativeExceptional D)
      (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ)
          exact (Int.cast_natCast _).symm) extendedUnpaid
  by_contra Pzero
  have P16 : alphaNonzeroCross6412.Predicate16 x := by
    change (524288:ℚ)+4*(D.n3:ℚ)≤(ρ:ℚ)+(k:ℚ)+3*(l:ℚ)
    have z := Int.cast_le (R:=ℚ).mpr Rlo'
    push_cast at z
    linarith only [z]
  have P17 : alphaNonzeroCross6412.Predicate17 x := by
    have h := finite.1 Pzero
    have intH : 2*((1048576+φ)-e)+2*pole≤4*k+dp+d₂+14*l-16*(D.n3:ℤ) := by
      rw [loss]
      linarith only [h]
    have qH := Int.cast_le (R:=ℚ).mpr intH
    push_cast at qH
    change 2*((1048576+(φ:ℚ))-(e:ℚ))+2*(pole:ℚ)≤
      4*(k:ℚ)+(dp:ℚ)+(d₂:ℚ)+14*(l:ℚ)+(-16)*(D.n3:ℚ)
    linarith only [qH]
  have P18 : alphaNonzeroCross6412.Predicate31 x := by
    change 2*(dp:ℚ)+(d₁:ℚ)+1≤(a:ℚ)+(h:ℚ)
    have hb := A.first_cross_degree bn Pzero
    have intH : 2*dp+d₁+1≤a+h := by unfold a h dp d₁; linarith only [hb]
    exact_mod_cast intH
  have source : alphaNonzeroCross6412.NativeRows x := ⟨base0,base1,base2,base3,base4,base5,base6,base7,
    base8,base9,base10,base11,base12,base13,base14,base15,P16,P17,P18⟩
  have plane : alphaNonzeroCross6412.FirstPlaneUpper x := by
    have lim := A.first_plane_degree_cap bn qn Pzero Rn p2 q2 width On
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
  have polar : alphaNonzeroCross6412.PolarUpper x := by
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
    have h := le_max_iff.mp hd
    rcases h with h|h
    · left
      change (e:ℚ)≤(k:ℚ)
      exact_mod_cast h
    · right
      change (e:ℚ)≤2*(a:ℚ)+4*(ρ:ℚ)
      exact_mod_cast h
  have hdy : alphaNonzeroCross6412.Predicate34 x := by change (0:ℚ)≤(dy:ℚ); unfold dy; positivity
  have hdz : alphaNonzeroCross6412.Predicate35 x := by change (0:ℚ)≤(dz:ℚ); unfold dz; positivity
  have hpole : alphaNonzeroCross6412.Predicate36 x := by change (0:ℚ)≤(pole:ℚ); unfold pole; positivity
  have haux : alphaNonzeroCross6412.Predicate37 x := by
    change (0:ℚ)≤(t:ℚ)
    exact_mod_cast (show (0:ℤ)≤t by unfold t; omega)
  have htot : flatWronskian.PriceFailure x :=
    flatWronskian.price_failure (w:=D.W_F) (n₀:=D.n0) (n₁:=D.n1) (n₃:=D.n3) (e:=B6407H16Total.nativeExceptional D)
      (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ); exact (Int.cast_natCast _).symm) unpaid
  exact alphaNonzeroCross6412.exclude_rows x rfl source extendedFailure companion fourth plane polar hdy hdz hpole haux htot

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
