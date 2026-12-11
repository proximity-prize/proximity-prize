import ProximityPrize.SubmissionBinaryLower.FlatWronskian6411Lemma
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
    (low : LowRepresentative n) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 433453)
    (s : KerD45Syzygy n.D) (p0 : s.P0≠0)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(n.D.gj 2*n.D.gj 0).derivative)
    (q2 : q^2=(n.D.gj 2*n.D.gj 1).derivative) (r2 : r^2=(n.D.gj 1*n.D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient n.D)≠0)
    (qFlat : q.derivative=0) (productFlat : nativeDifferentiatedProduct n.D q=0)
    (R T : E) (Tn : T≠0) (norm : (n.D.f1.map planeMap).eval (planeValue s)/planeMap (n.D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D)) : False := by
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
  have widthI : t+2*l<433453 := by
    change D.W_F+1-5242875+2*(D.n0+D.n1)<433453 at width6410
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
  have ⟨Rn,RloNoA⟩ := native_R_degree_lower_no_a s p0 bn p q r qn p2 q2 r2 R T Tn norm low.orderCap gateI
  have poleComp := native_polar_degree_comparison s p q r p2 q2 r2 R T Rn norm
  have polarity : PolarLower x := by
    have h := le_max_iff.mp poleComp
    change 2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R≤k ∨
      2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R≤e at h
    have hq_up : 2*(q.natDegree:ℤ) ≤ ((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-1 := by
      have hq2 := congrArg Polynomial.natDegree q2
      rw [Polynomial.natDegree_pow] at hq2
      have hmul : (D.gj 2*D.gj 1).natDegree ≤ (D.gj 2).natDegree+(D.gj 1).natDegree := Polynomial.natDegree_mul_le
      have hder : (D.gj 2*D.gj 1).derivative.natDegree ≤ (D.gj 2*D.gj 1).natDegree - 1 := Polynomial.natDegree_derivative_le _
      have hpos : 1 ≤ (D.gj 2*D.gj 1).natDegree := by
        by_contra! h0
        have hd0 : (D.gj 2 * D.gj 1).natDegree = 0 := by clear * - h0; omega
        have hzero : (D.gj 2*D.gj 1).derivative = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C]
        rw [hzero] at q2
        exact qn (sq_eq_zero_iff.mp q2)
      have hq_nat : 2 * q.natDegree ≤ (D.gj 2).natDegree + (D.gj 1).natDegree - 1 := by
        clear * - hq2 hmul hder hpos; omega
      have hpos2 : 1 ≤ (D.gj 2).natDegree + (D.gj 1).natDegree := by clear * - hmul hpos; omega
      have hqZ : ((2 * q.natDegree : ℕ) : ℤ) ≤ (((D.gj 2).natDegree + (D.gj 1).natDegree - 1 : ℕ) : ℤ) := by
        exact_mod_cast hq_nat
      push_cast [Nat.cast_sub hpos2] at hqZ
      exact hqZ
    have hd1_up : ((D.gj 1).natDegree:ℤ) ≤ (D.W_F:ℤ)-3*(wY:ℤ) := by
      have h1 := D.natDegree_gj_le 1
      have hwf := D.hWF_lo
      change (D.gj 1).natDegree ≤ D.W_F + 1 - 3 * 1048575 - 1 at h1
      change 5 * 1048575 ≤ D.W_F + 1 at hwf
      have hnat : (D.gj 1).natDegree + 3 * 1048575 ≤ D.W_F := by clear * - h1 hwf; omega
      have hZ : (((D.gj 1).natDegree + 3 * 1048575 : ℕ) : ℤ) ≤ (D.W_F : ℤ) := by exact_mod_cast hnat
      push_cast at hZ
      change ((D.gj 1).natDegree : ℤ) ≤ (D.W_F : ℤ) - 3 * (1048575 : ℤ)
      linarith only [hZ]
    have hdisj := B6411FlatWronskian.flat_wronskian_sharpened_disj t l k e φ
      ((D.gj 2).natDegree:ℤ) ((D.gj 1).natDegree:ℤ) (q.natDegree:ℤ) (spatialDegree R) (D.W_F:ℤ) (wY:ℤ)
      w rfl (by change (q.natDegree:ℤ)=1048576+φ; exact qdeg) hq_up hd1_up
      (by change 524288≤spatialDegree R+k+3*l; exact RloNoA) h
    rcases hdisj with h1|h2
    · left
      unfold Predicate15
      have hq1 := Int.cast_le (R:=ℚ).mpr h1
      push_cast at hq1
      change (((2097158:ℚ)+((-(2:ℚ))*(t:ℚ))+((-(12:ℚ))*(l:ℚ))+((-(5:ℚ))*(k:ℚ))+((4:ℚ)*(φ:ℚ)))≤(0:ℚ))
      linarith only [hq1]
    · right
      unfold Predicate16
      have hq2 := Int.cast_le (R:=ℚ).mpr h2
      push_cast at hq2
      change (((2097158:ℚ)+((-(2:ℚ))*(t:ℚ))+((-(12:ℚ))*(l:ℚ))+((-(4:ℚ))*(k:ℚ))+((-(1:ℚ))*(e:ℚ))+((4:ℚ)*(φ:ℚ)))≤(0:ℚ))
      linarith only [hq2]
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
    · unfold Predicate3
      have hchQ : (B6407H16Total.nativeExceptional D : ℚ) + 3 * (D.n3 : ℚ) ≤ 44620 := by
        exact_mod_cast nonzeroSquare.native_alphabet_charge n low window
      change (((-(44620 : ℚ)) + ((3 : ℚ) * (D.n3 : ℚ)) + ((1 : ℚ) * (B6407H16Total.nativeExceptional D : ℚ))) ≤ (0 : ℚ))
      linarith only [hchQ]
    · change (D.W_F:ℚ)=(t:ℚ)+5242874
      unfold t
      push_cast
      ring
    · change (l:ℚ)=(D.n0:ℚ)+D.n1
      simp [l]
    · unfold Predicate6
      have hwiQ : (t : ℚ) + 2 * (l : ℚ) < 433453 := by exact_mod_cast widthI
      change (((-(433453 : ℚ)) + ((1 : ℚ) * (t : ℚ)) + ((2 : ℚ) * (l : ℚ))) < (0 : ℚ))
      linarith only [hwiQ]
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
  exact exclude_rows x rfl nr tot companion polarity


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskian
