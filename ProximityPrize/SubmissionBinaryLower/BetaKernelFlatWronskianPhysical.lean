import ProximityPrize.SubmissionBinaryLower.H16ResidueContext6412
import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquarePhysical
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralRdegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceFlatWronskianNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskian

open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5800

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]

theorem price_failure {x : ℕ→ℚ} {w n₀ n₁ n₃ e : ℤ}
    (wf : x 2=w) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (ex : x 7=e)
    (no : ¬B6407H16Total.EncodedPass w n₀ n₁ n₃ e) : PriceFailure x := by
  let y (i : ℕ) := if i=1 then x 2 else x i
  have p : nonzeroSquare.PriceFailure y :=
    nonzeroSquare.total_failure (by simpa only [y,ite_true] using wf)
      (by exact a) (by exact b) (by exact c) (by exact ex) no
  simpa only [PriceFailure,Predicate13,Predicate18,Predicate19,Predicate20,Predicate21,Predicate22,
    nonzeroSquare.PriceFailure,nonzeroSquare.Predicate33,nonzeroSquare.Predicate38,
    nonzeroSquare.Predicate39,nonzeroSquare.Predicate40,nonzeroSquare.Predicate41,
    nonzeroSquare.Predicate42,y,ite_true,ite_eq_right (by decide : (4:ℕ)≠1),
    ite_eq_right (by decide : (5:ℕ)≠1),ite_eq_right (by decide : (6:ℕ)≠1),
    ite_eq_right (by decide : (7:ℕ)≠1)] using p

/-- The actual nonsquare flat-Wronskian branch is covered by the single
total-degree price. -/
theorem native_flat_wronskian_excluded {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az)
    (low : GeometricRepresentative n) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 421270)
    (s : KerD45Syzygy n.D) (p0 : s.P0≠0)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(n.D.gj 2*n.D.gj 0).derivative)
    (q2 : q^2=(n.D.gj 2*n.D.gj 1).derivative) (r2 : r^2=(n.D.gj 1*n.D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient n.D)≠0)
    (qFlat : q.derivative=0) (productFlat : nativeDifferentiatedProduct n.D q=0)
    (R T : E) (Tn : T≠0) (norm : (n.D.f1.map planeMap).eval (planeValue s)/planeMap (n.D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D)) (scope6412 : NativeScope6412 n.D) : False := by
  let D := n.D
  let t : ℤ := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let k := spatialDegree (nativeDeterminantValue p q r)
  let e := spatialDegree (planeMap q*nativeShiftedQuotient s q r)
  let ε := max 0 (spatialDegree (planeValue s)-wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let Δ := nativePolarDenDegree s p q
  let x : ℕ→ℚ
    | 0 => 1
    | 1 => t
    | 2 => D.W_F
    | 3 => l
    | 4 => D.n0
    | 5 => D.n1
    | 6 => D.n3
    | 7 => B6407H16Total.nativeExceptional D
    | 8 => k
    | 9 => e
    | 10 => ε
    | 11 => φ
    | 12 => Δ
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
  have kN := native_determinant_nonzero s p q r p2 q2 r2
  have φcap : 2*φ+ε+3≤2*t := by
    have u := native_wronskian_cap_with_excess s 2 1 q qn q2
    change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
    change (q.natDegree:ℤ)=1048576+φ at qdeg
    unfold t
    omega
  have kcap' := native_wronskian_quotient_cap s kN p2 q2 r2
  have kcap : k+ε+5≤2*t := by
    change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at kcap'
    unfold t
    omega
  have ⟨phi0,_⟩ := native_flat_wronskian_pole_budget_tight s bn p q r qn p2 q2 r2 On qFlat productFlat R T norm low.orderCap
  have comb : 2097152+φ+2*(D.n3:ℤ)≤2*e+2*k+8*l :=
    native_flat_wronskian_combined_budget s p0 bn p q r qn p2 q2 r2 On qFlat productFlat R T Tn norm low.orderCap width
  have ⟨Rn,Rlo⟩ := native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm low.orderCap gateI
  have poleComp := native_polar_degree_comparison s p q r p2 q2 r2 R T Rn norm
  have productNonzero : (D.gj 2*D.gj 1).derivative≠0 := q2 ▸ pow_ne_zero 2 qn
  have degreeNonzero : (D.gj 2*D.gj 1).natDegree≠0 :=
    fun z => productNonzero (derivative_of_natDegree_zero z)
  have derivativeLt := natDegree_derivative_lt degreeNonzero
  rw [←q2,natDegree_pow,natDegree_mul D.g2_ne_zero bn] at derivativeLt
  have hCap := D.natDegree_gj_le 1
  change (D.gj 1).natDegree≤D.W_F+1-3145725 at hCap
  have qD : (q.natDegree:ℤ)=1048576+φ := qdeg
  have aL : 2*φ-t+3≤((D.gj 2).natDegree:ℤ) := by unfold t; omega
  have polarity : PolarLower x := by
    have h := le_max_iff.mp poleComp
    change 2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R≤k ∨
      2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R≤e at h
    change 524288+4*(D.n3:ℤ)≤spatialDegree R+k+3*l at Rlo
    rcases h with h|h
    · left
      change (2097158:ℚ)+16*(D.n3:ℚ)-2*(t:ℚ)+4*(φ:ℚ)-4*(k:ℚ)-12*(l:ℚ)≤(k:ℚ)
      exact_mod_cast (show (2097158:ℤ)+16*(D.n3:ℤ)-2*t+4*φ-4*k-12*l≤k by omega)
    · right
      change (2097158:ℚ)+16*(D.n3:ℚ)-2*(t:ℚ)+4*(φ:ℚ)-4*(k:ℚ)-12*(l:ℚ)≤(e:ℚ)
      exact_mod_cast (show (2097158:ℤ)+16*(D.n3:ℤ)-2*t+4*φ-4*k-12*l≤e by omega)
  have rcap : (r.natDegree:ℤ)≤t+3*wY-1 := by
    have t0 : 0≤t := by unfold t; omega
    by_cases hz : r=0
    · rw [hz,natDegree_zero,Nat.cast_zero]
      omega
    have h := native_wronskian_cap_with_excess s 1 0 r hz r2
    change 2*(r.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
    have ee : 0≤ε := le_max_left _ _
    unfold t
    omega
  have companion : CompanionUpper x := by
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
  have nr : NativeRows x := by
    constructor
    · change (0:ℚ)≤D.n0
      positivity
    · change (0:ℚ)≤D.n3
      positivity
    · change (0:ℚ)≤B6407H16Total.nativeExceptional D
      positivity
    · change (B6407H16Total.nativeExceptional D:ℚ)+3*D.n3≤71152
      exact_mod_cast nonzeroSquare.native_alphabet_charge n low window
    · change (D.W_F:ℚ)=(t:ℚ)+5242874
      unfold t
      push_cast
      ring
    · change (l:ℚ)=(D.n0:ℚ)+D.n1
      simp [l]
    · change (t:ℚ)+2*(l:ℚ)<421270
      exact_mod_cast widthI
    · change (0:ℚ)≤(ε:ℚ)
      exact_mod_cast (le_max_left (0:ℤ) (spatialDegree (planeValue s)-wY))
    · change (0:ℚ)≤(φ:ℚ)
      exact_mod_cast phi0
    · change 2*(φ:ℚ)+(ε:ℚ)+3≤2*(t:ℚ)
      exact_mod_cast φcap
    · change (k:ℚ)+(ε:ℚ)+5≤2*(t:ℚ)
      exact_mod_cast kcap
    · change (0:ℚ)≤D.n1
      positivity
    · change (2097152:ℚ)+(φ:ℚ)+2*(D.n3:ℚ)≤2*(e:ℚ)+2*(k:ℚ)+8*(l:ℚ)
      exact_mod_cast comb
  have tot : PriceFailure x :=
    price_failure (w:=D.W_F) (n₀:=D.n0) (n₁:=D.n1) (n₃:=D.n3) (e:=B6407H16Total.nativeExceptional D)
      (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ)
          exact (Int.cast_natCast _).symm) unpaid
  have extctx := residue_context_of_scope6412 D x
    (by change (D.W_F:ℚ)=((D.W_F:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n0:ℚ)=((D.n0:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n1:ℚ)=((D.n1:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n3:ℚ)=((D.n3:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (B6407H16Total.nativeExceptional D:ℚ)=((B6407H16Total.nativeExceptional D:ℤ):ℚ); exact (Int.cast_natCast _).symm)
    (by change (0:ℚ)≤(t:ℚ); exact_mod_cast (show (0:ℤ)≤t by unfold t; omega))
    (by change 3*(t:ℚ)+4*(l:ℚ)≤1048575; exact_mod_cast (show 3*t+4*l≤1048575 by omega)) scope6412
  rcases extctx with ⟨w,hi,hc,np,fp⟩|⟨gate,fit,hi,lo,jp⟩
  · exact flatWronskianNative6412.exclude_rows x rfl ⟨nr.row0,nr.row1,nr.row2,nr.row3,nr.row4,nr.row5,nr.row6,nr.row7,nr.row8,nr.row9,nr.row10,nr.row11,nr.row12⟩
      (by unfold flatWronskianNative6412.P100; linarith) (by unfold flatWronskianNative6412.P101; linarith) (by unfold flatWronskianNative6412.P106; linarith) np companion polarity fp
  · exact flatWronskianJoint6412.exclude_rows x ⟨nr.row0,nr.row1,nr.row2,nr.row3,nr.row4,nr.row5,nr.row6,nr.row7,nr.row8,nr.row9,nr.row10,nr.row11,nr.row12⟩
      (by unfold flatWronskianJoint6412.P102; linarith) (by unfold flatWronskianJoint6412.P105; linarith)
      (by unfold flatWronskianJoint6412.P107; linarith) (by unfold flatWronskianJoint6412.P109; linarith) jp companion polarity tot

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskian
