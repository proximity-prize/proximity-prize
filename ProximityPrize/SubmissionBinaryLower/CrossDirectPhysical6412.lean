import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6419CrossDirect
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralRdegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquarePhysical
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaK1Contact6419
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

private theorem cross_high_n1_absurd (x : ℕ → ℚ)
    (rows : BandCaseBreaker6419CrossDirectCuts.CrossDirectRows6419 x)
    (fp : BandCaseBreaker6419CrossDirectCuts.H16ExtPF x)
    (companion : BandCaseBreaker6419CrossDirectCuts.CompanionUpper x)
    (fourth : BandCaseBreaker6419CrossDirectCuts.FourthUpper x)
    (polar : BandCaseBreaker6419CrossDirectCuts.PolarUpper x)
    (plane : BandCaseBreaker6419CrossDirectCuts.SecondPlaneUpper x)
    (P18_k1 : 3*(1048576+x 13-x 11)+18*x 22 ≤ 18*x 10+4*x 8+6*x 18+60*x 4+56*x 5-72*x 6)
    (hn1_gt : (52109:ℚ) < x 5) : False := by
  obtain ⟨base0,base1,base2,base3,base4,base5,base6,base7,base8,base9,base10,base11,base12,base13,base14,base15,P16,P17,_,tpos,wcap,_⟩ := rows
  unfold BandCaseBreaker6419CrossDirectCuts.CD0 at base0
  unfold BandCaseBreaker6419CrossDirectCuts.CD1 at base1
  unfold BandCaseBreaker6419CrossDirectCuts.CD2 at base2
  unfold BandCaseBreaker6419CrossDirectCuts.CD3 at base3
  unfold BandCaseBreaker6419CrossDirectCuts.CD4 at base4
  unfold BandCaseBreaker6419CrossDirectCuts.CD5 at base5
  unfold BandCaseBreaker6419CrossDirectCuts.CD6 at base6
  unfold BandCaseBreaker6419CrossDirectCuts.CD7 at base7
  unfold BandCaseBreaker6419CrossDirectCuts.CD8 at base8
  unfold BandCaseBreaker6419CrossDirectCuts.CD9 at base9
  unfold BandCaseBreaker6419CrossDirectCuts.CD10 at base10
  unfold BandCaseBreaker6419CrossDirectCuts.CD11 at base11
  unfold BandCaseBreaker6419CrossDirectCuts.CD12 at base12
  unfold BandCaseBreaker6419CrossDirectCuts.CD13 at base13
  unfold BandCaseBreaker6419CrossDirectCuts.CD14 at base14
  unfold BandCaseBreaker6419CrossDirectCuts.CD15 at base15
  unfold BandCaseBreaker6419CrossDirectCuts.CD16 at P16
  unfold BandCaseBreaker6419CrossDirectCuts.CD17 at P17
  unfold BandCaseBreaker6419CrossDirectCuts.CDP100 at tpos
  unfold BandCaseBreaker6419CrossDirectCuts.CDP101 at wcap
  unfold BandCaseBreaker6419CrossDirectCuts.H16ExtPF at fp
  unfold BandCaseBreaker6419CrossDirectCuts.CompanionUpper at companion
  unfold BandCaseBreaker6419CrossDirectCuts.FourthUpper at fourth
  unfold BandCaseBreaker6419CrossDirectCuts.PolarUpper at polar
  unfold BandCaseBreaker6419CrossDirectCuts.SecondPlaneUpper at plane
  rcases fp with p | p | p | p | p | p
  · unfold BandCaseBreaker6419CrossDirectCuts.ExtR1 at p
    linarith only [base0, base1, base2, base3, base4, base5, base6, base7, tpos, wcap, p]
  · unfold BandCaseBreaker6419CrossDirectCuts.ExtR2 at p
    linarith only [base0, base1, base2, base3, base4, base5, base6, base7, tpos, wcap, p]
  · unfold BandCaseBreaker6419CrossDirectCuts.ExtQ1Lo at p
    rcases companion with hc | hc <;> rcases fourth with h4 | h4 | h4 <;> rcases polar with hp | hp <;> rcases plane with hpl | hpl <;>
      (dsimp only [BandCaseBreaker6419CrossDirectCuts.CDC1, BandCaseBreaker6419CrossDirectCuts.CDC2] at hc;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDF1, BandCaseBreaker6419CrossDirectCuts.CDF2, BandCaseBreaker6419CrossDirectCuts.CDF3] at h4;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDP1, BandCaseBreaker6419CrossDirectCuts.CDP2] at hp;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDS1, BandCaseBreaker6419CrossDirectCuts.CDS2] at hpl;
       linarith only [base0, base1, base2, base3, base4, base5, base6, base7, base8, base9, base10, base11, base12, base13, base14, base15, P16, P17, P18_k1, tpos, wcap, hn1_gt, p, hc, h4, hp, hpl])
  · unfold BandCaseBreaker6419CrossDirectCuts.ExtQ1Hi at p
    rcases companion with hc | hc <;> rcases fourth with h4 | h4 | h4 <;> rcases polar with hp | hp <;> rcases plane with hpl | hpl <;>
      (dsimp only [BandCaseBreaker6419CrossDirectCuts.CDC1, BandCaseBreaker6419CrossDirectCuts.CDC2] at hc;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDF1, BandCaseBreaker6419CrossDirectCuts.CDF2, BandCaseBreaker6419CrossDirectCuts.CDF3] at h4;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDP1, BandCaseBreaker6419CrossDirectCuts.CDP2] at hp;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDS1, BandCaseBreaker6419CrossDirectCuts.CDS2] at hpl;
       linarith only [base0, base1, base2, base3, base4, base5, base6, base7, base8, base9, base10, base11, base12, base13, base14, base15, P16, P17, P18_k1, tpos, wcap, hn1_gt, p, hc, h4, hp, hpl])
  · unfold BandCaseBreaker6419CrossDirectCuts.ExtQ2Lo at p
    rcases companion with hc | hc <;> rcases fourth with h4 | h4 | h4 <;> rcases polar with hp | hp <;> rcases plane with hpl | hpl <;>
      (dsimp only [BandCaseBreaker6419CrossDirectCuts.CDC1, BandCaseBreaker6419CrossDirectCuts.CDC2] at hc;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDF1, BandCaseBreaker6419CrossDirectCuts.CDF2, BandCaseBreaker6419CrossDirectCuts.CDF3] at h4;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDP1, BandCaseBreaker6419CrossDirectCuts.CDP2] at hp;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDS1, BandCaseBreaker6419CrossDirectCuts.CDS2] at hpl;
       linarith only [base0, base1, base2, base3, base4, base5, base6, base7, base8, base9, base10, base11, base12, base13, base14, base15, P16, P17, P18_k1, tpos, wcap, hn1_gt, p, hc, h4, hp, hpl])
  · unfold BandCaseBreaker6419CrossDirectCuts.ExtQ2Hi at p
    rcases companion with hc | hc <;> rcases fourth with h4 | h4 | h4 <;> rcases polar with hp | hp <;> rcases plane with hpl | hpl <;>
      (dsimp only [BandCaseBreaker6419CrossDirectCuts.CDC1, BandCaseBreaker6419CrossDirectCuts.CDC2] at hc;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDF1, BandCaseBreaker6419CrossDirectCuts.CDF2, BandCaseBreaker6419CrossDirectCuts.CDF3] at h4;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDP1, BandCaseBreaker6419CrossDirectCuts.CDP2] at hp;
       dsimp only [BandCaseBreaker6419CrossDirectCuts.CDS1, BandCaseBreaker6419CrossDirectCuts.CDS2] at hpl;
       linarith only [base0, base1, base2, base3, base4, base5, base6, base7, base8, base9, base10, base11, base12, base13, base14, base15, P16, P17, P18_k1, tpos, wcap, hn1_gt, p, hc, h4, hp, hpl])

theorem cross_zero_affine_pass6412 {u₀ u₁ : I→K} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : K} {Pz : K[X]} {Az : Finset I} (n : NativeAt f z Pz Az)
    (low : GeometricRepresentative n) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 423870)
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
    (htax : 3*(tau:ℤ)≤(n.D.W_F:ℤ)-5242874+2*((n.D.n0:ℤ)+n.D.n1+n.D.n3+B6407H16Total.nativeExceptional n.D+20971))
    (hq : seed=1 ∨ seed=2) :
    B6419CrossDirectShear.AffinePassH40 seed ((n.D.W_F:ℤ)-5242874) n.D.n0 n.D.n1 n.D.n3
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
  have widthI : t+2*l<423870 := by
    change D.W_F+1-5242875+2*(D.n0+D.n1)<423870 at width6410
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
  have companion : BandCaseBreaker6419CrossDirectCuts.CompanionUpper x := by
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
  have polar : BandCaseBreaker6419CrossDirectCuts.PolarUpper x := by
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
  have fourth : BandCaseBreaker6419CrossDirectCuts.FourthUpper x := by
    unfold BandCaseBreaker6419CrossDirectCuts.FourthUpper
      BandCaseBreaker6419CrossDirectCuts.CDF1
      BandCaseBreaker6419CrossDirectCuts.CDF2
      BandCaseBreaker6419CrossDirectCuts.CDF3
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
  have base0 : BandCaseBreaker6419CrossDirectCuts.CD0 x := by change (0:ℚ)≤D.n0; positivity
  have base1 : BandCaseBreaker6419CrossDirectCuts.CD1 x := by change (0:ℚ)≤D.n1; positivity
  have base2 : BandCaseBreaker6419CrossDirectCuts.CD2 x := by change (0:ℚ)≤D.n3; positivity
  have base3 : BandCaseBreaker6419CrossDirectCuts.CD3 x := by change (0:ℚ)≤B6407H16Total.nativeExceptional D; positivity
  have base4 : BandCaseBreaker6419CrossDirectCuts.CD4 x := by
    change (B6407H16Total.nativeExceptional D:ℚ)+3*D.n3≤75001
    exact_mod_cast nonzeroSquare.native_alphabet_charge n low window
  have base5 : BandCaseBreaker6419CrossDirectCuts.CD5 x := by
    change (D.W_F:ℚ)=(t:ℚ)+5242874
    unfold t
    push_cast
    ring
  have base6 : BandCaseBreaker6419CrossDirectCuts.CD6 x := by change (l:ℚ)=(D.n0:ℚ)+D.n1; simp [l]
  have base7 : BandCaseBreaker6419CrossDirectCuts.CD7 x := by
    change (t:ℚ)+2*(l:ℚ)<423870
    exact_mod_cast widthI
  have base8 : BandCaseBreaker6419CrossDirectCuts.CD8 x := by change (a:ℚ)≤(t:ℚ); exact_mod_cast aCap
  have base9 : BandCaseBreaker6419CrossDirectCuts.CD9 x := by change (h:ℚ)+2≤(t:ℚ); exact_mod_cast hCap
  have base10 : BandCaseBreaker6419CrossDirectCuts.CD10 x := by
    change (0:ℚ)≤(ε:ℚ)
    exact_mod_cast (le_max_left (0:ℤ) (spatialDegree (planeValue s)-wY))
  have base11 : BandCaseBreaker6419CrossDirectCuts.CD11 x := by
    change (k:ℚ)+(ε:ℚ)+5≤2*(t:ℚ)
    exact_mod_cast kcap
  have base12 : BandCaseBreaker6419CrossDirectCuts.CD12 x := by
    change 2*(φ:ℚ)+(ε:ℚ)+3≤2*(t:ℚ)
    exact_mod_cast phiCap
  have base13 : BandCaseBreaker6419CrossDirectCuts.CD13 x := by
    change (φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ)
    exact_mod_cast fdeg
  have base14 : BandCaseBreaker6419CrossDirectCuts.CD14 x := by
    change (524288:ℚ)-β-(dz:ℚ)≤(pole:ℚ)
    have z := Int.cast_le (R:=ℚ).mpr poleBudget
    push_cast at z
    unfold β
    linarith only [z]
  have base15 : BandCaseBreaker6419CrossDirectCuts.CD15 x := by
    change 4*(dz:ℚ)+2*(d₂:ℚ)≤(d₁:ℚ)
    exact_mod_cast degreeBudget
  have foEq := (A.second_phi_cross_zero B Pzero Φn).2.2.2
  have P16 : BandCaseBreaker6419CrossDirectCuts.CD16 x := by
    change (fo:ℚ)=(d₂:ℚ)+2*(dy:ℚ)
    exact_mod_cast foEq
  have P17 : BandCaseBreaker6419CrossDirectCuts.CD17 x := by
    change 524288+(d₁:ℚ)+(dy:ℚ)-(e:ℚ)/2≤(pole:ℚ)
    have h := A.second_phi_cross_zero_infinity B Pzero Φn bn qn r p2 q2 r2 width norm
    change -2*spatialDegree (A.secondPhi B)=2*(524288+d₁+dy)-e at h
    have z := congrArg (fun t : ℤ => (t:ℚ)) h
    have w := Int.cast_le (R:=ℚ).mpr poleLower
    push_cast at z w
    linarith only [z,w]
  have P18 : BandCaseBreaker6419CrossDirectCuts.CD18 x := by
    have h := finite.2 Pzero
    have intH : 3*((1048576+φ)-e)+18*pole≤18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ) := by
      rw [loss]
      linarith only [h]
    have qH := Int.cast_le (R:=ℚ).mpr intH
    push_cast at qH
    change 3*(1048576+(φ:ℚ)-(e:ℚ))+18*(pole:ℚ)≤
      18*(k:ℚ)+4*(a:ℚ)+6*(d₂:ℚ)+60*(l:ℚ)-72*(D.n3:ℚ)
    linarith only [qH]
  have tpos : BandCaseBreaker6419CrossDirectCuts.CDP100 x := by
    change (0:ℚ)≤(t:ℚ)
    have wt : 0≤t := by dsimp [t]; omega
    exact_mod_cast wt
  have wcap : BandCaseBreaker6419CrossDirectCuts.CDP101 x := by
    change (D.W_F:ℚ)≤5544494
    exact_mod_cast low.degreeHi
  have tx : BandCaseBreaker6419CrossDirectCuts.CDP702 x := by
    change 3*(tau:ℚ)≤(t:ℚ)+2*((D.n0:ℚ)+D.n1+D.n3+B6407H16Total.nativeExceptional D+20971)
    have hi : 3*(tau:ℤ)≤t+2*((D.n0:ℤ)+D.n1+D.n3+B6407H16Total.nativeExceptional D+20971) := htax
    exact_mod_cast hi
  have rows : BandCaseBreaker6419CrossDirectCuts.CrossDirectRows6419 x :=
    ⟨base0,base1,base2,base3,base4,base5,base6,base7,base8,base9,base10,base11,base12,base13,base14,base15,P16,P17,P18,tpos,wcap,tx⟩
  have plane : BandCaseBreaker6419CrossDirectCuts.SecondPlaneUpper x := by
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
  have fp : BandCaseBreaker6419CrossDirectCuts.H16ExtPF x :=
    BandCaseBreaker6419CrossDirectCuts.H16Ext_pf_of_not_encoded (x := x) (wf := D.W_F)
      (n₀ := D.n0) (n₁ := D.n1) (n₃ := D.n3) (exc := B6407H16Total.nativeExceptional D)
      (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      extendedUnpaid
  have finite6419 := native_alpha_nonzero_phi_zero_cross_6419 A B p0 bn qn r p2 q2 r2 Rn Tn Φn Pzero
    norm width low.orderCap n.primitiveFibre
  have P18_k1 : 3*(1048576+x 13-x 11)+18*x 22 ≤ 18*x 10+4*x 8+6*x 18+60*x 4+56*x 5-72*x 6 := by
    have intH : 3*((1048576+φ)-e)+18*pole≤18*k+4*a+6*d₂+60*(D.n0:ℤ)+56*(D.n1:ℤ)-72*(D.n3:ℤ) := by
      rw [loss]; linarith only [finite6419]
    have qH := Int.cast_le (R:=ℚ).mpr intH
    push_cast at qH
    change 3*(1048576+(φ:ℚ)-(e:ℚ))+18*(pole:ℚ)≤18*(k:ℚ)+4*(a:ℚ)+6*(d₂:ℚ)+60*(D.n0:ℚ)+56*(D.n1:ℚ)-72*(D.n3:ℚ)
    linarith only [qH]
  have hHi : BandCaseBreaker6419CrossDirectCuts.CrossDirectHighN1Hook6419 seed ((n.D.W_F:ℤ)-5242874) n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D) tau := by
    intro hgt
    have hn1_gt : (52109:ℚ) < x 5 := by change (52109:ℚ) < (D.n1:ℚ); exact_mod_cast hgt
    exact (cross_high_n1_absurd x rows fp companion fourth polar plane P18_k1 hn1_gt).elim
  exact BandCaseBreaker6419CrossDirectCuts.affine_pass_H40_of_cross_direct_6419 seed hq x rows
    t D.n0 D.n1 D.n3 (B6407H16Total.nativeExceptional D) tau
    rfl
    (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (tau:ℚ)=((tau:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    fp companion fourth polar plane hHi

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
