import ProximityPrize.SubmissionBinaryLower.AlphaSmallResultant6417
import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaSmallPowerRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianPhysical
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSmallFinite6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418PTH16Ext
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaSmallPower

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
    (no : ¬B6407H16Total.EncodedPass w n₀ n₁ n₃ e) : PriceFailure x := by
  have p := flatWronskian.price_failure wf a b c ex no
  exact p

private theorem pt_price_failure_6418 {x : ℕ→ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (w : x 2=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (d : x 7=e)
    (no : ¬B6418PTH16Ext.EncodedPass wf n₀ n₁ n₃ e) : PTPriceFailure6418 x := by
  by_contra h; apply no; unfold PTPriceFailure6418 at h; push_neg at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  unfold PT6418_R1 at h₁; unfold PT6418_R2 at h₂; unfold PT6418_Q1T at h₃
  unfold PT6418_Q1F at h₄; unfold PT6418_Q2T at h₅; unfold PT6418_Q2F at h₆
  rw [w, a, b, c, d] at h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨(Int.cast_nonneg_iff (R := ℚ)).mp (by push_cast; linarith only [h₁]),
    (Int.cast_nonneg_iff (R := ℚ)).mp (by push_cast; linarith only [h₂]), ?_⟩
  intro q hq upper; apply (Int.cast_pos (R := ℚ)).mp
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [B6418PTH16Ext.encodedMargin] <;> push_cast <;> linarith only [h₃, h₄, h₅, h₆]

theorem native_small_power_excluded_pt6418 {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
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
    (Φzero : A.secondPhi B=0)
    (j : ℕ) (js : j≤2) (J e₁ : K[X]) (Jn : J≠0) (e₁n : e₁≠0)
    (diff : (J*e₁).derivative≠0) (gPower : A.secondG B=J^(2^j)) (dPower : B.den=e₁^(2^j))
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D))
    (unpaidFlat : ¬B6412FlatH16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D))
    (unpaidPT : ¬B6418PTH16Ext.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D)) : False := by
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
    | 19 => dp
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
  have ⟨Rn,Rlo⟩ := native_R_degree_lower_tight s p0 bn p q r qn p2 q2 r2 R T Tn norm low.orderCap gateI
  have Rlo' : 1572864≤3*ρ+3*k+a+9*l := Rlo
  have pn : A.P≠0 := A.cross_ne_of_secondPhi_zero B Φzero (A.phi_ne r p0 p2 q2 r2 norm)
  have fin : 4*(1048576+φ-e)≤4*k+2*dp+d₁+20*l-16*(D.n3:ℤ) :=
    native_alpha_small_power_degree A B p0 bn qn r p2 q2 r2 Rn Tn Φzero norm width
      low.orderCap n.primitiveFibre j js J e₁ Jn e₁n diff gPower dPower
  have Pcap : 2*dp≤a+h-d₁-1 := by
    have hh := A.first_cross_degree bn pn
    change 2*dp≤((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-d₁-1 at hh
    unfold a h
    linarith only [hh]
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
  have polar : PolarUpper x := by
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
  have plane : FirstPlaneUpper x := by
    have hb := A.first_plane_degree_cap bn qn pn Rn p2 q2 width On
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
    · change (0:ℚ)≤D.n3
      positivity
    · change (0:ℚ)≤B6407H16Total.nativeExceptional D
      positivity
    · change (B6407H16Total.nativeExceptional D:ℚ)+3*D.n3≤75002
      exact_mod_cast nonzeroSquare.native_alphabet_charge n low window
    · change (D.W_F:ℚ)=(t:ℚ)+5242874
      unfold t
      push_cast
      ring
    · change (l:ℚ)=(D.n0:ℚ)+D.n1
      simp [l]
    · change (t:ℚ)+2*(l:ℚ)<421270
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
    · change 3*(ρ:ℚ)≥1572864-3*(k:ℚ)-(a:ℚ)-9*(l:ℚ)
      have z' := Int.cast_le (R:=ℚ).mpr Rlo'
      push_cast at z'
      linarith only [z']
    · change 2*(dp:ℚ)≤(a:ℚ)+(h:ℚ)-(d₁:ℚ)-1
      exact_mod_cast Pcap
    · change 2*(1048576+(φ:ℚ)-(e:ℚ))≤2*(k:ℚ)+(dp:ℚ)+(d₁:ℚ)/2+10*(l:ℚ)+(-8)*(D.n3:ℚ)
      have z' := Int.cast_le (R:=ℚ).mpr fin
      push_cast at z'
      linarith only [z']
    · obtain ⟨data⟩ := A.native_terminal_data B p0 bn r p2 q2 r2 Tn Φzero norm width
      have h := data.small_resultant_order bn qn p2 q2 r2 width
      change (2097152:ℚ)+18*D.n3+3*(d₁:ℚ)+4*(dy:ℚ)+2*(dp:ℚ) ≤
        (a:ℚ)+4*(k:ℚ)+2*(e:ℚ)+11*D.n0+10*D.n1
      exact_mod_cast h
    · have h := (native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm low.orderCap gateI).2
      change (524288:ℚ)+4*(D.n3:ℚ)≤(ρ:ℚ)+(k:ℚ)+3*(l:ℚ)
      exact_mod_cast h
  have fail : PriceFailure x :=
    price_failure (w:=D.W_F) (n₀:=D.n0) (n₁:=D.n1) (n₃:=D.n3) (e:=B6407H16Total.nativeExceptional D)
      (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ)
          exact (Int.cast_natCast _).symm) unpaid
  by_cases hlo : 5405001 ≤ D.W_F
  · exact exclude_rows_joint6418 x rfl nrows (by change (5405001 : ℚ) ≤ (D.W_F : ℚ); exact_mod_cast hlo)
      fail companion polar plane
  · have failFlat : flatWronskianNative6412.FlatPriceFailure x :=
      flatWronskianNative6412.flat_price_failure (wf:=D.W_F) (n₀:=D.n0) (n₁:=D.n1) (n₃:=D.n3)
        (e:=B6407H16Total.nativeExceptional D)
        (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
        (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
        (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
        (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
        (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ)
            exact (Int.cast_natCast _).symm) unpaidFlat
    have failPT : PTPriceFailure6418 x :=
      pt_price_failure_6418 (wf:=D.W_F) (n₀:=D.n0) (n₁:=D.n1) (n₃:=D.n3)
        (e:=B6407H16Total.nativeExceptional D)
        (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
        (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
        (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
        (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
        (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ)
            exact (Int.cast_natCast _).symm) unpaidPT
    have ht0 : (0 : ℚ) ≤ x 1 := by change (0 : ℚ) ≤ (t : ℚ); unfold t; exact_mod_cast (show (0 : ℤ) ≤ (D.W_F : ℤ) - 5242874 by omega)
    have hn1 : (0 : ℚ) ≤ x 5 := by change (0 : ℚ) ≤ (D.n1 : ℚ); positivity
    have hhi : x 2 ≤ (5405000 : ℚ) := by change (D.W_F : ℚ) ≤ 5405000; exact_mod_cast (show D.W_F ≤ 5405000 by omega)
    exact exclude_rows_pt6418 x rfl nrows ht0 hn1 hhi fail failFlat failPT companion polar plane


theorem native_small_power_excluded_joint6418 {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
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
    (Φzero : A.secondPhi B=0)
    (j : ℕ) (js : j≤2) (J e₁ : K[X]) (Jn : J≠0) (e₁n : e₁≠0)
    (diff : (J*e₁).derivative≠0) (gPower : A.secondG B=J^(2^j)) (dPower : B.den=e₁^(2^j))
    (lo : 5405001 ≤ n.D.W_F)
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D)) : False := by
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
    | 19 => dp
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
  have ⟨Rn,Rlo⟩ := native_R_degree_lower_tight s p0 bn p q r qn p2 q2 r2 R T Tn norm low.orderCap gateI
  have Rlo' : 1572864≤3*ρ+3*k+a+9*l := Rlo
  have pn : A.P≠0 := A.cross_ne_of_secondPhi_zero B Φzero (A.phi_ne r p0 p2 q2 r2 norm)
  have fin : 4*(1048576+φ-e)≤4*k+2*dp+d₁+20*l-16*(D.n3:ℤ) :=
    native_alpha_small_power_degree A B p0 bn qn r p2 q2 r2 Rn Tn Φzero norm width
      low.orderCap n.primitiveFibre j js J e₁ Jn e₁n diff gPower dPower
  have Pcap : 2*dp≤a+h-d₁-1 := by
    have hh := A.first_cross_degree bn pn
    change 2*dp≤((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-d₁-1 at hh
    unfold a h
    linarith only [hh]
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
  have polar : PolarUpper x := by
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
  have plane : FirstPlaneUpper x := by
    have hb := A.first_plane_degree_cap bn qn pn Rn p2 q2 width On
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
    · change (0:ℚ)≤D.n3
      positivity
    · change (0:ℚ)≤B6407H16Total.nativeExceptional D
      positivity
    · change (B6407H16Total.nativeExceptional D:ℚ)+3*D.n3≤75002
      exact_mod_cast nonzeroSquare.native_alphabet_charge n low window
    · change (D.W_F:ℚ)=(t:ℚ)+5242874
      unfold t
      push_cast
      ring
    · change (l:ℚ)=(D.n0:ℚ)+D.n1
      simp [l]
    · change (t:ℚ)+2*(l:ℚ)<421270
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
    · change 3*(ρ:ℚ)≥1572864-3*(k:ℚ)-(a:ℚ)-9*(l:ℚ)
      have z' := Int.cast_le (R:=ℚ).mpr Rlo'
      push_cast at z'
      linarith only [z']
    · change 2*(dp:ℚ)≤(a:ℚ)+(h:ℚ)-(d₁:ℚ)-1
      exact_mod_cast Pcap
    · change 2*(1048576+(φ:ℚ)-(e:ℚ))≤2*(k:ℚ)+(dp:ℚ)+(d₁:ℚ)/2+10*(l:ℚ)+(-8)*(D.n3:ℚ)
      have z' := Int.cast_le (R:=ℚ).mpr fin
      push_cast at z'
      linarith only [z']
    · obtain ⟨data⟩ := A.native_terminal_data B p0 bn r p2 q2 r2 Tn Φzero norm width
      have h := data.small_resultant_order bn qn p2 q2 r2 width
      change (2097152:ℚ)+18*D.n3+3*(d₁:ℚ)+4*(dy:ℚ)+2*(dp:ℚ) ≤
        (a:ℚ)+4*(k:ℚ)+2*(e:ℚ)+11*D.n0+10*D.n1
      exact_mod_cast h
    · have h := (native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm low.orderCap gateI).2
      change (524288:ℚ)+4*(D.n3:ℚ)≤(ρ:ℚ)+(k:ℚ)+3*(l:ℚ)
      exact_mod_cast h
  have fail : PriceFailure x :=
    price_failure (w:=D.W_F) (n₀:=D.n0) (n₁:=D.n1) (n₃:=D.n3) (e:=B6407H16Total.nativeExceptional D)
      (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ)
          exact (Int.cast_natCast _).symm) unpaid
  have hlo : JointLo x := by change (5405001 : ℚ) ≤ (D.W_F : ℚ); exact_mod_cast lo
  exact exclude_rows_joint6418 x rfl nrows hlo fail companion polar plane


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaSmallPower
