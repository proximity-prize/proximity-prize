import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
namespace B6401FarkasVerifier
open B6401Params B6401ContactKerD
open scoped BigOperators
def vquotLbQ (d m s:ℕ) (c:ℚ):ℚ:=
  let W:=2*A*m - 1
  ((varsKerDExact wY W s:ℚ) - varsKerDUpperQ wY ((W:ℚ) - c*(wY:ℚ)) (s - d)) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ))
theorem vquotLbQ_ge_secant (d m s:ℕ) (hm:0 < m) {cLo cHi c:ℚ}
    (hlo:cLo≤c) (hhi:c≤cHi) (hlt:cLo < cHi):
    let t:=(c - cLo)/(cHi - cLo)
    (1 - t)*vquotLbQ d m s cLo+t*vquotLbQ d m s cHi≤vquotLbQ d m s c:=by
  intro t
  have hden:(0:ℚ) < cHi - cLo:=sub_pos.mpr hlt
  have ht0:0≤t:=div_nonneg (sub_nonneg.mpr hlo) hden.le
  have ht1:t≤1:=(div_le_one hden).mpr (sub_le_sub_right hhi cLo)
  have hW_eq:((2*A*m - 1:ℕ):ℚ) - c*(wY:ℚ) =
      (1 - t)*(((2*A*m - 1:ℕ):ℚ) - cLo*(wY:ℚ)) +
      t*(((2*A*m - 1:ℕ):ℚ) - cHi*(wY:ℚ)):=by
    have hc:c=(1 - t)*cLo+t*cHi:=by
      dsimp [t];field_simp [hden.ne'];ring
    conv_lhs=> rw [hc]
    ring
  have hconv:=varsKerDUpperQ_convex wY (s - d) (by norm_num [wY,D])
    (((2*A*m - 1:ℕ):ℚ) - cLo*(wY:ℚ))
    (((2*A*m - 1:ℕ):ℚ) - cHi*(wY:ℚ)) t ht0 ht1
  rw [← hW_eq] at hconv
  have hNm2:(0:ℚ) < (N:ℚ)*(m:ℚ)*(m:ℚ):=by
    have hN:(0:ℚ) < N:=by norm_num [N]
    have hmQ:(0:ℚ) < m:=by exact_mod_cast hm
    positivity
  unfold vquotLbQ
  rw [show (1 - t)*(((varsKerDExact wY (2*A*m - 1) s:ℚ) -
        varsKerDUpperQ wY (((2*A*m - 1:ℕ):ℚ) - cLo*(wY:ℚ)) (s - d)) /
        ((N:ℚ)*(m:ℚ)*(m:ℚ))) +
      t*(((varsKerDExact wY (2*A*m - 1) s:ℚ) -
        varsKerDUpperQ wY (((2*A*m - 1:ℕ):ℚ) - cHi*(wY:ℚ)) (s - d)) /
        ((N:ℚ)*(m:ℚ)*(m:ℚ))) =
      ((varsKerDExact wY (2*A*m - 1) s:ℚ) -
        ((1 - t)*varsKerDUpperQ wY (((2*A*m - 1:ℕ):ℚ) - cLo*(wY:ℚ)) (s - d) +
         t*varsKerDUpperQ wY (((2*A*m - 1:ℕ):ℚ) - cHi*(wY:ℚ)) (s - d))) /
        ((N:ℚ)*(m:ℚ)*(m:ℚ)) by ring]
  exact div_le_div_of_nonneg_right (by linarith) hNm2.le
theorem vquotLbQ_le_exact (d m s W_F:ℕ) (hm:0 < m) (hW:W_F≤2*A*m - 1)
    {c:ℚ} (hc:c*(wY:ℚ)≤(W_F:ℚ)):
    vquotLbQ d m s c ≤
      ((varsKerDExact wY (2*A*m - 1) s - varsKerDExact wY (2*A*m - 1 - W_F) (s - d):ℕ):ℚ) /
      ((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
  have hNm2:(0:ℚ) < (N:ℚ)*(m:ℚ)*(m:ℚ):=by
    have hN:(0:ℚ) < N:=by norm_num [N]
    have hmQ:(0:ℚ) < m:=by exact_mod_cast hm
    positivity
  have hwYpos:0 < wY:=by norm_num [wY,D]
  have hsub_le:((2*A*m - 1 - W_F:ℕ):ℚ)≤((2*A*m - 1:ℕ):ℚ) - c*(wY:ℚ):=by
    rw [Nat.cast_sub hW];linarith
  have hup:(varsKerDExact wY (2*A*m - 1 - W_F) (s - d):ℚ) ≤
      varsKerDUpperQ wY (((2*A*m - 1:ℕ):ℚ) - c*(wY:ℚ)) (s - d):=
    varsKerDExact_le_upperQ wY (2*A*m - 1 - W_F) (s - d)
      (((2*A*m - 1:ℕ):ℚ) - c*(wY:ℚ)) hwYpos hsub_le
  have hsub_nat:((varsKerDExact wY (2*A*m - 1) s:ℚ) -
      (varsKerDExact wY (2*A*m - 1 - W_F) (s - d):ℚ)) ≤
      ((varsKerDExact wY (2*A*m - 1) s - varsKerDExact wY (2*A*m - 1 - W_F) (s - d):ℕ):ℚ):=by
    by_cases hle:varsKerDExact wY (2*A*m - 1 - W_F) (s - d)≤varsKerDExact wY (2*A*m - 1) s
    · rw [Nat.cast_sub hle]
    · have h0:varsKerDExact wY (2*A*m - 1) s - varsKerDExact wY (2*A*m - 1 - W_F) (s - d)=0:=by omega
      rw [h0,Nat.cast_zero]
      have:(varsKerDExact wY (2*A*m - 1) s:ℚ)≤(varsKerDExact wY (2*A*m - 1 - W_F) (s - d):ℚ):=by
        exact_mod_cast le_of_not_ge hle
      linarith
  unfold vquotLbQ
  exact div_le_div_of_nonneg_right (by linarith) hNm2.le
end B6401FarkasVerifier
end ProximityPrize.SubmissionBinaryLower
