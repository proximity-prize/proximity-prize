import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalSmallRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalLogRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianPhysical
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondInfinity6407
import ProximityPrize.SubmissionBinaryLower.H16Total6410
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

noncomputable def terminalCoordinates {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}
    (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) : ℕ→ℚ
  | 0 => 1
  | 1 => ((D.W_F:ℤ)-5242874 : ℤ)
  | 2 => D.W_F
  | 3 => ((D.n0+D.n1:ℕ):ℤ)
  | 4 => D.n0
  | 5 => D.n1
  | 6 => D.n3
  | 7 => B6407H16Total.nativeExceptional D
  | 8 => ((D.gj 2).natDegree:ℤ)
  | 9 => (((D.gj 1).natDegree:ℤ)-2097152 : ℤ)
  | 10 => spatialDegree (nativeDeterminantValue p q r)
  | 11 => spatialDegree (planeMap q*nativeShiftedQuotient s q r)
  | 12 => ((max 0 (spatialDegree (planeValue s)-wY) : ℤ) : ℚ)
  | 13 => spatialDegree (rationalOdd (nativeBetaCoefficient D))
  | 14 => spatialDegree R
  | 15 => spatialDegree A.layer.next
  | 16 => (A.layer.den.natDegree:ℤ)
  | 17 => spatialDegree A.P
  | 18 => spatialDegree (rationalOdd A.layer.next)
  | 19 => spatialDegree B.next
  | _ => 0

structure TerminalComparisonRows (x : ℕ→ℚ) : Prop where
  intercept : x 0=1
  base0 : terminalSmall.Predicate0 x
  base1 : terminalSmall.Predicate1 x
  base2 : terminalSmall.Predicate2 x
  base3 : terminalSmall.Predicate3 x
  base4 : terminalSmall.Predicate4 x
  base5 : terminalSmall.Predicate5 x
  base6 : terminalSmall.Predicate6 x
  base7 : terminalSmall.Predicate7 x
  base8 : terminalSmall.Predicate8 x
  base9 : terminalSmall.Predicate9 x
  base10 : terminalSmall.Predicate10 x
  base11 : terminalSmall.Predicate11 x
  base12 : terminalSmall.Predicate12 x
  base13 : terminalSmall.Predicate13 x
  base14 : terminalSmall.Predicate14 x
  base15 : terminalSmall.Predicate15 x
  base16 : terminalSmall.Predicate16 x
  base17 : terminalSmall.Predicate17 x
  price : flatWronskian.PriceFailure x
  scope : ResidueContext6412 x
  rounded : ∀ k : ℕ, ∀ n : ℤ, (k=2 ∨ k=5 ∨ k=6) → x k≤(n:ℚ) ∨ ((n+1:ℤ):ℚ)≤x k
  price6410 : terminalSmall.PriceFailure x
  dyNonneg : terminalSmall.Predicate31 x
  first : terminalSmall.FirstPlaneUpper x
  second : terminalLog.SecondPlaneUpper x
  fourth : terminalSmall.FourthUpper x
  shifted : terminalSmall.ShiftedUpper x
  polar : terminalSmall.PolarUpper x
  rlo3 : (524288 : ℚ) + 4 * x 6 ≤ x 14 + x 10 + 3 * x 3

private theorem rat_nonneg_t {a : ℤ} (h : (0:ℚ)≤a) : 0≤a := by exact_mod_cast h
private theorem rat_pos_t {a : ℤ} (h : (0:ℚ)<a) : 0<a := by exact_mod_cast h

theorem price_failure_6410 {x : ℕ→ℚ} {wf n₀ n₁ n₃ exc : ℤ}
    (w : x 2=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (e : x 7=exc)
    (unpaid : ¬B6407H16Total.EncodedPass wf n₀ n₁ n₃ exc) : terminalSmall.PriceFailure x := by
  by_contra h
  apply unpaid
  unfold terminalSmall.PriceFailure at h
  push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold terminalSmall.Predicate19 at h₁
  unfold terminalSmall.Predicate25 at h₂
  unfold terminalSmall.Predicate26 at h₃
  unfold terminalSmall.Predicate27 at h₄
  unfold terminalSmall.Predicate28 at h₅
  unfold terminalSmall.Predicate29 at h₆
  rw [a,b,c,e] at h₁
  rw [w,a,b,c,e] at h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,?_,?_⟩
  · apply rat_nonneg_t
    push_cast
    linarith only [le_of_not_gt h₁]
  · apply rat_nonneg_t
    push_cast
    linarith only [le_of_not_gt h₂]
  · intro q hq u
    apply rat_pos_t
    rcases hq with rfl|rfl <;> cases u <;>
      norm_num [B6407H16Total.encodedMargin] <;> push_cast
    · linarith only [lt_of_not_ge h₃]
    · linarith only [lt_of_not_ge h₄]
    · linarith only [lt_of_not_ge h₅]
    · linarith only [lt_of_not_ge h₆]





theorem native_terminal_comparison_rows {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {Pz : K[X]} {Az : Finset I} (n : NativeAt f z Pz Az)
    (low : GeometricRepresentative n) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 416360)
    (s : KerD45Syzygy n.D) (p0 : s.P0≠0)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(n.D.gj 2*n.D.gj 0).derivative)
    (q2 : q^2=(n.D.gj 2*n.D.gj 1).derivative) (r2 : r^2=(n.D.gj 1*n.D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient n.D)≠0)
    (R T : E) (Tn : T≠0) (norm : (n.D.f1.map planeMap).eval (planeValue s)/planeMap (n.D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (data : A.TerminalData B r)
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D))
    (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f) (scope6412 : NativeScope6412 n.D) : TerminalComparisonRows (terminalCoordinates A B r) := by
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
  let d₂ := spatialDegree B.next
  let fo := spatialDegree (rationalOdd A.layer.next)
  let x := terminalCoordinates A B r
  have bn : D.gj 1≠0 := fun z => p0 (native_P0_zero_of_middle_zero s z)
  have w0 : 5242874≤D.W_F := by
    have h := D.hWF_lo
    change 5242875≤D.W_F+1 at h
    omega
  have w : (wY:ℤ)=1048575 := by decide
  have ⟨_,width⟩ := native_representative_beta_gates n low geometry
  have width6410 := nonzeroSquare.native_plane6410 n low plane6410
  have widthI : t+2*l<416360 := by
    change D.W_F+1-5242875+2*(D.n0+D.n1)<416360 at width6410
    unfold t l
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
  have base0 : terminalSmall.Predicate0 x := by change (0:ℚ)≤D.n0; positivity
  have base1 : terminalSmall.Predicate1 x := by change (0:ℚ)≤D.n1; positivity
  have base2 : terminalSmall.Predicate2 x := by change (0:ℚ)≤D.n3; positivity
  have base3 : terminalSmall.Predicate3 x := by change (0:ℚ)≤B6407H16Total.nativeExceptional D; positivity
  have base4 : terminalSmall.Predicate4 x := by
    change (B6407H16Total.nativeExceptional D:ℚ)+3*D.n3≤63384
    exact_mod_cast nonzeroSquare.native_alphabet_charge n low window
  have base5 : terminalSmall.Predicate5 x := by
    change (D.W_F:ℚ)=(t:ℚ)+5242874
    unfold t
    push_cast
    ring
  have base6 : terminalSmall.Predicate6 x := by change (l:ℚ)=(D.n0:ℚ)+D.n1; simp [l]
  have base7 : terminalSmall.Predicate7 x := by
    change (t:ℚ)+2*(l:ℚ)<416360
    exact_mod_cast widthI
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
    exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz _ data.cross_ne)) eq.symm
  have Rn : R≠0 := data.R_eq.symm ▸ mul_ne_zero (nz _ data.secondG_ne) data.direction_ne
  have dd := (data.direction_degrees bn width).2
  have sdeg : (spatialDegree data.S:ℚ)=(k:ℚ)+(ρ:ℚ)-(524288+((fo:ℚ)-(d₂:ℚ))/2) := by
    have d := congrArg (fun i : ℤ => (i:ℚ)) dd
    push_cast at d
    change 2*(spatialDegree data.S:ℚ)=2*(k:ℚ)+2*(ρ:ℚ)-1048576-(fo:ℚ)+(d₂:ℚ) at d
    linarith only [d]
  have base14 : terminalSmall.Predicate14 x := by
    change (d₂:ℚ)≤(fo:ℚ)
    have eq := congrArg spatialDegree B.odd_eq
    have dn := nz _ B.den_ne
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
  have fail₀ : flatWronskian.PriceFailure x :=
    flatWronskian.price_failure (w:=D.W_F) (n₀:=D.n0) (n₁:=D.n1) (n₃:=D.n3) (e:=B6407H16Total.nativeExceptional D)
      (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ)
          exact (Int.cast_natCast _).symm) unpaid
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
  have second : terminalLog.SecondPlaneUpper x := by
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
  have fourth : terminalSmall.FourthUpper x := by
    have Rd : spatialDegree R=524288+spatialDegree T := by
      have ht := congrArg spatialDegree data.T_eq
      have hr := congrArg spatialDegree data.R_eq
      rw [spatialDegree_mul (nz _ B.den_ne) data.direction_ne,spatialDegree_algebraMap] at ht
      rw [spatialDegree_mul (nz _ data.secondG_ne) data.direction_ne,spatialDegree_algebraMap,
        (A.second_G_degree B bn width).2] at hr
      push_cast at hr
      linarith only [ht,hr]
    have cap := (A.quartic_infinity Tn norm).1
    have bd : 4*ρ≤max (t-a-4) (max (4*ε-4) (h-a+2*ε-2)) := by
      change 4*spatialDegree T≤max (t-a-4) (max (4*ε-4) (h-a+2*ε-2))-2097152 at cap
      change 4*spatialDegree R≤_
      linarith only [cap,Rd]
    rcases le_max_iff.mp bd with h₁|h₂
    · left
      change 4*(ρ:ℚ)≤(t:ℚ)-(a:ℚ)-4
      exact_mod_cast h₁
    rcases le_max_iff.mp h₂ with h₁|h₂
    · right
      left
      change 4*(ρ:ℚ)≤4*(ε:ℚ)-4
      exact_mod_cast h₁
    · right
      right
      change 4*(ρ:ℚ)≤(h:ℚ)+(-(a:ℚ))+2*(ε:ℚ)+(-2)
      exact_mod_cast h₂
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
    have EN : E₀≠0 := mul_ne_zero (nz _ qn) nzShift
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
  have fail6410 : terminalSmall.PriceFailure x :=
    price_failure_6410 (wf:=D.W_F) (n₀:=D.n0) (n₁:=D.n1) (n₃:=D.n3) (exc:=B6407H16Total.nativeExceptional D)
      (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ)
          exact (Int.cast_natCast _).symm) unpaid
  have dyNonneg : terminalSmall.Predicate31 x := by
    change (0:ℚ)≤(dy:ℚ)
    exact_mod_cast (show (0:ℤ)≤dy by unfold dy; positivity)
  have gateI : 3*t+4*l<1048576 := by
    have g := native_pure_square_derivative_gate n low derivativeGate
    change 3*(D.W_F-5242874)+4*(D.n0+D.n1)<1048576 at g
    unfold t l
    omega
  have extctx : ResidueContext6412 x := residue_context_of_scope6412 D x
    (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (0:ℚ)≤(t:ℚ); exact_mod_cast (show (0:ℤ)≤t by unfold t; omega))
    (by change 3*(t:ℚ)+4*(l:ℚ)≤1048575; exact_mod_cast (show 3*t+4*l≤1048575 by omega)) scope6412
  have splitNat (v : ℕ) (n : ℤ) : (v:ℚ)≤(n:ℚ) ∨ ((n+1:ℤ):ℚ)≤(v:ℚ) := by
    rcases le_or_gt (v:ℤ) n with h|h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by
        have z : n+1≤(v:ℤ) := by omega
        exact_mod_cast z)
  have rounded : ∀ k : ℕ, ∀ n : ℤ, (k=2 ∨ k=5 ∨ k=6) → x k≤(n:ℚ) ∨ ((n+1:ℤ):ℚ)≤x k := by
    intro k bound hk
    rcases hk with rfl|rfl|rfl
    · exact splitNat D.W_F bound
    · exact splitNat D.n1 bound
    · exact splitNat D.n3 bound
  have rlo3 : (524288 : ℚ) + 4 * x 6 ≤ x 14 + x 10 + 3 * x 3 := by
    have ⟨_, hRlo⟩ := native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm low.orderCap gateI
    change (524288 : ℚ) + 4 * (D.n3 : ℚ) ≤ (ρ : ℚ) + (k : ℚ) + 3 * (l : ℚ)
    have hq := Int.cast_le (R:=ℚ).mpr hRlo
    dsimp only [D, ρ, k, l, Kd]
    push_cast at hq ⊢
    linarith only [hq]
  exact ⟨rfl,base0,base1,base2,base3,base4,base5,base6,base7,base8,base9,base10,base11,
    base12,base13,base14,base15,base16,base17,fail₀,extctx,rounded,fail6410,dyNonneg,plane,second,fourth,shifted,polar,rlo3⟩


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
