import ProximityPrize.SubmissionBinaryLower.FourthRoofPlane48
import ProximityPrize.SubmissionBinaryLower.FourthRoofCuts48
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R BetaKernel.Table B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}


open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47

theorem native_roof_rows48 {ix:ℕ} (H:JetRoof48 D ix) (data : A.TerminalData B r) (input : NativeInputs A r) :
    RoofRows48 (terminalCoordinates A B r) ix := by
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
  let dy : ℤ := A.layer.den.natDegree
  let dp := spatialDegree A.P
  have w : (wY : ℤ) = 1048575 := by decide
  have w0 : 5242874 ≤ D.W_F := by
    have h := D.hWF_lo
    change 5242875 ≤ D.W_F+1 at h
    omega
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have kN : Kd≠0 := data.det_ne
  have phiPair : 2*φ+max (2*(ix:ℤ)) ε+5*ix+3≤2*t := by
    have u := native_wronskian_mx49 s H 2 1 q qn q2
    change 2*(q.natDegree:ℤ)+2*(2:ℤ)*ix+2*(1:ℤ)*ix+max (2*(ix:ℤ)) ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY+ix at u
    change (q.natDegree:ℤ)=1048576+φ at qdeg
    unfold t
    omega
  have kPair : k+max (2*(ix:ℤ)) ε+3*ix+5≤2*t := by
    have h := native_wronskian_quotient_cap48 s H kN p2 q2 r2
    change k+max (2*(ix:ℤ)) ε+3*ix+5≤2*((D.W_F:ℤ)+1-5242875) at h
    unfold t
    omega
  have kcap : k+ε+3*ix+5≤2*t := by omega
  have phiCap : 2*φ+ε+5*ix+3≤2*t := by omega
  have Pn : A.P≠0 := by
    intro z
    have eq := A.cross_eq B
    rw [z] at eq
    exact mul_ne_zero B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)) eq.symm
  have Rn : R≠0 := data.R_ne
  have qcap:2*φ+1≤ a+h:=by
    have d:=roof_q_cap48 q qn q2
    change (q.natDegree:ℤ)=1048576+φ at qdeg
    unfold a h
    omega
  have bcap:h+2*ix+2≤ t:=by
    have z:=H.2.1
    unfold h t
    omega
  refine ⟨by positivity,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (k:ℚ)+(ε:ℚ)+3*ix+5≤2*(t:ℚ)
    exact_mod_cast kcap
  · change 2*(φ:ℚ)+(ε:ℚ)+5*ix+3≤2*(t:ℚ)
    exact_mod_cast phiCap
  · change 2*(φ:ℚ)+1≤(a:ℚ)+(h:ℚ)
    exact_mod_cast qcap
  · change (h:ℚ)+2*ix+2≤(t:ℚ)
    exact_mod_cast bcap
  ·
    have lim := A.first_plane_degree_cap48 H bn qn Pn Rn p2 q2 width On
    rcases lim with lim|lim
    · left
      change 2*((dp:ℚ)+(ρ:ℚ))+ix≤2*(dy:ℚ)+(t:ℚ)-4
      have h : 2*(dp+ρ)+ix≤2*dy+t-4 := lim
      have b := Int.cast_le (R:=ℚ).mpr h
      push_cast at b
      linarith only [b]
    · right
      change 4*((dp:ℚ)+(ρ:ℚ))+3*ix≤4*(dy:ℚ)+2*((h:ℚ)+(t:ℚ)-(φ:ℚ))-(ε:ℚ)-7
      have z : 4*(dp+ρ)+3*ix≤4*dy+2*(h+t-φ)-ε-7 := lim
      have b := Int.cast_le (R:=ℚ).mpr z
      push_cast at b
      linarith only [b]
  ·
    have rcap := roof_r_cap48 H r r2
    have nzShift := native_shifted_quotient_nonzero s p0 q r q2 r2
    have h := native_shifted_degree_max48 s ix q r qn nzShift qdeg rcap
    rcases h with first|second
    · left
      change (e:ℚ)+ix≤(φ:ℚ)+(t:ℚ)-4
      have h : e+ix≤φ+t-4 := first
      exact_mod_cast h
    · right
      change (e:ℚ)≤2*(φ:ℚ)+2*(ε:ℚ)-2
      exact_mod_cast second
  · change (k:ℚ)+5*ix+5≤2*(t:ℚ)
    have h:k+5*ix+5≤2*t:=by omega
    exact_mod_cast h
  · change 2*(φ:ℚ)+7*ix+3≤2*(t:ℚ)
    have h:2*φ+7*ix+3≤2*t:=by omega
    exact_mod_cast h

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
