import ProximityPrize.SubmissionBinaryLower.CrossSimpleSum6419
import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418CrossDirect
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralRdegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquarePhysical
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
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

theorem cross_zero_affine_pass6412 {u₀ u₁ : I→K} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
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
      (B6407H16Total.nativeExceptional n.D)) (Pzero : A.P=0) (tau : ℕ)
    (stable : (B6407ScaledShearPullback.denominator (n.D.gj 2)).natDegree=tau)
    (htax : 3*(tau:ℤ)≤(n.D.W_F:ℤ)-5242874+2*((n.D.n0:ℤ)+n.D.n1+n.D.n3+B6407H16Total.nativeExceptional n.D+20971))
    (h106 : n.D.W_F≤5518542+2*n.D.n3)
    (hq : seed=1 ∨ seed=2) :
    B6418CrossDirectShear.AffinePassH40 seed ((n.D.W_F:ℤ)-5242874) n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D) tau := by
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
    | 23 => tau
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
  have ⟨Rn,Rlo⟩ := native_R_degree_lower s p0 bn p q r qn p2 q2 r2 R T Tn norm low.orderCap gateI
  have Rlo' : 2097152≤4*ρ+4*k+2*a+12*l := Rlo
  have companion : BandCaseBreaker6418CrossDirectCuts.CompanionUpper x := by
    have rcap := native_r_wronskian_degree_cap s r r2
    have h := native_shifted_degree_max s q r qn uN qdeg rcap
    rcases h with h|h
    · left
      change (e:ℚ)≤(φ:ℚ)+(t:ℚ)-4
      have hi : e≤φ+t-4 := h
      have hq := Int.cast_le (R:=ℚ).mpr hi
      push_cast at hq
      linarith only [hq]
    · right
      change (e:ℚ)≤2*(φ:ℚ)+2*(ε:ℚ)-2
      have hi : e≤2*φ+2*ε-2 := h
      have hq := Int.cast_le (R:=ℚ).mpr hi
      push_cast at hq
      linarith only [hq]
  have polar : BandCaseBreaker6418CrossDirectCuts.PolarUpper x := by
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
  have fourth : BandCaseBreaker6418CrossDirectCuts.FourthUpper x := by
    unfold BandCaseBreaker6418CrossDirectCuts.FourthUpper
      BandCaseBreaker6418CrossDirectCuts.CDF1
      BandCaseBreaker6418CrossDirectCuts.CDF2
      BandCaseBreaker6418CrossDirectCuts.CDF3
    change 4*β≤(t:ℚ)-(a:ℚ)-4 ∨ 4*β≤4*(ε:ℚ)-4 ∨ 4*β≤(h:ℚ)-(a:ℚ)+2*(ε:ℚ)-2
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
  have base0 : BandCaseBreaker6418CrossDirectCuts.CD0 x := by change (0:ℚ)≤D.n0; positivity
  have base1 : BandCaseBreaker6418CrossDirectCuts.CD1 x := by change (0:ℚ)≤D.n1; positivity
  have base2 : BandCaseBreaker6418CrossDirectCuts.CD2 x := by change (0:ℚ)≤D.n3; positivity
  have base3 : BandCaseBreaker6418CrossDirectCuts.CD3 x := by change (0:ℚ)≤B6407H16Total.nativeExceptional D; positivity
  have base4 : BandCaseBreaker6418CrossDirectCuts.CD4 x := by
    change (B6407H16Total.nativeExceptional D:ℚ)+3*D.n3≤75002
    exact_mod_cast nonzeroSquare.native_alphabet_charge n low window
  have base5 : BandCaseBreaker6418CrossDirectCuts.CD5 x := by
    change (D.W_F:ℚ)=(t:ℚ)+5242874
    unfold t
    push_cast
    ring
  have base6 : BandCaseBreaker6418CrossDirectCuts.CD6 x := by change (l:ℚ)=(D.n0:ℚ)+D.n1; simp [l]
  have base7 : BandCaseBreaker6418CrossDirectCuts.CD7 x := by
    change (t:ℚ)+2*(l:ℚ)<421270
    exact_mod_cast widthI
  have base8 : BandCaseBreaker6418CrossDirectCuts.CD8 x := by change (a:ℚ)≤(t:ℚ); exact_mod_cast aCap
  have base9 : BandCaseBreaker6418CrossDirectCuts.CD9 x := by change (h:ℚ)+2≤(t:ℚ); exact_mod_cast hCap
  have base10 : BandCaseBreaker6418CrossDirectCuts.CD10 x := by
    change (0:ℚ)≤(ε:ℚ)
    exact_mod_cast (le_max_left (0:ℤ) (spatialDegree (planeValue s)-wY))
  have base11 : BandCaseBreaker6418CrossDirectCuts.CD11 x := by
    change (k:ℚ)+(ε:ℚ)+5≤2*(t:ℚ)
    exact_mod_cast kcap
  have base12 : BandCaseBreaker6418CrossDirectCuts.CD12 x := by
    change 2*(φ:ℚ)+(ε:ℚ)+3≤2*(t:ℚ)
    exact_mod_cast phiCap
  have base13 : BandCaseBreaker6418CrossDirectCuts.CD13 x := by
    change (φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ)
    exact_mod_cast fdeg
  have base14 : BandCaseBreaker6418CrossDirectCuts.CD14 x := by
    change (524288:ℚ)-β-(dz:ℚ)≤(pole:ℚ)
    have z := Int.cast_le (R:=ℚ).mpr poleBudget
    push_cast at z
    unfold β
    linarith only [z]
  have base15 : BandCaseBreaker6418CrossDirectCuts.CD15 x := by
    change 4*(dz:ℚ)+2*(d₂:ℚ)≤(d₁:ℚ)
    exact_mod_cast degreeBudget
  have foEq := (A.second_phi_cross_zero B Pzero Φn).2.2.2
  have P16 : BandCaseBreaker6418CrossDirectCuts.CD16 x := by
    change (fo:ℚ)=(d₂:ℚ)+2*(dy:ℚ)
    exact_mod_cast foEq
  have P17 : BandCaseBreaker6418CrossDirectCuts.CD17 x := by
    change 524288+(d₁:ℚ)+(dy:ℚ)-(e:ℚ)/2≤(pole:ℚ)
    have h := A.second_phi_cross_zero_infinity B Pzero Φn bn qn r p2 q2 r2 width norm
    change -2*spatialDegree (A.secondPhi B)=2*(524288+d₁+dy)-e at h
    have z := congrArg (fun t : ℤ => (t:ℚ)) h
    have w := Int.cast_le (R:=ℚ).mpr poleLower
    push_cast at z w
    linarith only [z,w]
  have P18 : BandCaseBreaker6418CrossDirectCuts.CD18 x := by
    have h := finite.2 Pzero
    have intH : 3*((1048576+φ)-e)+18*pole≤18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ) := by
      rw [loss]
      linarith only [h]
    have qH := Int.cast_le (R:=ℚ).mpr intH
    push_cast at qH
    change 3*(1048576+(φ:ℚ)-(e:ℚ))+18*(pole:ℚ)≤
      18*(k:ℚ)+4*(a:ℚ)+6*(d₂:ℚ)+60*(l:ℚ)-72*(D.n3:ℚ)
    linarith only [qH]
  have h102 : BandCaseBreaker6418CrossDirectCuts.CDP102 x := by
    change 3*(t:ℚ)+4*(l:ℚ)≤1048575
    have hi : 3*t+4*l≤1048575 := by omega
    exact_mod_cast hi
  have tpos : BandCaseBreaker6418CrossDirectCuts.CDP100 x := by
    change (0:ℚ)≤(t:ℚ)
    have wt : 0≤t := by dsimp [t]; omega
    exact_mod_cast wt
  have h101 : BandCaseBreaker6418CrossDirectCuts.CDP101 x := by
    change (D.W_F:ℚ)≤5544499
    exact_mod_cast low.degreeHi
  have h106' : BandCaseBreaker6418CrossDirectCuts.CDP106 x := by
    change (D.W_F:ℚ)-2*(D.n3:ℚ)≤5518542
    have hi : (D.W_F:ℤ)-2*(D.n3:ℤ)≤5518542 := by dsimp [D]; omega
    exact_mod_cast hi
  have tx : BandCaseBreaker6418CrossDirectCuts.CDP701 x := by
    change 3*(tau:ℚ)≤(t:ℚ)+2*((D.n0:ℚ)+D.n1+D.n3+B6407H16Total.nativeExceptional D+20971)
    have hi : 3*(tau:ℤ)≤t+2*((D.n0:ℤ)+D.n1+D.n3+B6407H16Total.nativeExceptional D+20971) := htax
    exact_mod_cast hi
  have gapPaid : BandCaseBreaker6418CrossDirectCuts.CDP702 x := by
    have h := native_alpha_zero_phi_simple6419 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width
      low.orderCap n.primitiveFibre Pzero
    rw [nativeExceptionalTwoSites_fibre, stable] at h
    have intH : 3*((1048576+φ)-e)+18*pole+6*(tau:ℤ)≤
        18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ)+2*t+
        4*(l+(D.n3:ℤ)+B6407H16Total.nativeExceptional D) := by
      rw [loss]
      change -3*spatialDegree (nativeShiftedQuotient s q r)+18*pole+6*(tau:ℤ)≤
        18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ)+2*t+
        4*((D.n0+D.n1+D.n3+B6407H16Total.nativeExceptional D:ℕ):ℤ) at h
      dsimp only [l] at h ⊢
      push_cast at h ⊢
      simpa only [neg_mul, mul_neg] using h
    change 3*(1048576+(φ:ℚ)-(e:ℚ))+18*(pole:ℚ)+6*(tau:ℚ)≤
      18*(k:ℚ)+4*(a:ℚ)+6*(d₂:ℚ)+60*(l:ℚ)-72*(D.n3:ℚ)+2*(t:ℚ)+
        4*((l:ℚ)+D.n3+B6407H16Total.nativeExceptional D)
    exact_mod_cast intH
  have rows : BandCaseBreaker6418CrossDirectCuts.CrossDirectRows6418 x :=
    ⟨base0,base1,base2,base3,base4,base5,base6,base7,base8,base9,base10,base11,base12,base13,base14,base15,P16,P17,P18,h102,tpos,h101,h106',tx,gapPaid⟩
  have plane : BandCaseBreaker6418CrossDirectCuts.SecondPlaneUpper x := by
    have lim := A.second_plane_degree_cap bn qn Rn p2 q2 width
    rcases lim with lim|lim
    · left
      change (a:ℚ)+(ρ:ℚ)+(fo:ℚ)-(d₁:ℚ)-(dy:ℚ)≤(t:ℚ)/2-1
      have h : 2*(a+ρ+fo-d₁-dy)≤t-2 := lim
      have b := Int.cast_le (R:=ℚ).mpr h
      push_cast at b
      linarith only [b]
    · right
      change (a:ℚ)+(ρ:ℚ)+(fo:ℚ)-(d₁:ℚ)-(dy:ℚ)≤((a:ℚ)+(t:ℚ)-(φ:ℚ))/2-(ε:ℚ)/4-7/4
      have h : 4*(a+ρ+fo-d₁-dy)≤2*(a+t-φ)-ε-7 := lim
      have b := Int.cast_le (R:=ℚ).mpr h
      push_cast at b
      linarith only [b]
  have fp : BandCaseBreaker6418CrossDirectCuts.H16ExtPF x :=
    BandCaseBreaker6418CrossDirectCuts.H16Ext_pf_of_not_encoded (x := x) (wf := D.W_F)
      (n₀ := D.n0) (n₁ := D.n1) (n₃ := D.n3) (exc := B6407H16Total.nativeExceptional D)
      (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      extendedUnpaid
  exact BandCaseBreaker6418CrossDirectCuts.affine_pass_H40_of_cross_direct_6418 seed hq x rows
    t D.n0 D.n1 D.n3 (B6407H16Total.nativeExceptional D) tau
    rfl
    (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (tau:ℚ)=((tau:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    fp companion fourth polar plane

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
