import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uwN
open ubl ubi
open scoped BigOperators
def vquotLbQ (W d m s:ℕ) (c:ℚ):ℚ:=
 ((udw wY W s:ℚ)-uqX wY ((W:ℚ)-c*(wY:ℚ)) (s-d)) /
  ((N:ℚ)*(m:ℚ)*(m:ℚ))
theorem u9G (W d m s:ℕ) (hm:0 < m) {cLo cHi c:ℚ}
  (ai:cLo<=c) (am:c<=cHi) (al:cLo<cHi):
  let t:=(c-cLo)/(cHi-cLo)
  (1-t)*vquotLbQ W d m s cLo+t*vquotLbQ W d m s cHi<=vquotLbQ W d m s c:=by
 intro t
 have a7:(0:ℚ)<cHi-cLo:=sub_pos.mpr al
 have ak:0<=t:=div_nonneg (sub_nonneg.mpr ai) a7.le
 have aj:t<=1:=(div_le_one a7).mpr (sub_le_sub_right am cLo)
 have a8:((W:ℕ):ℚ)-c*(wY:ℚ) =
   (1-t)*(((W:ℕ):ℚ)-cLo*(wY:ℚ)) +
   t*(((W:ℕ):ℚ)-cHi*(wY:ℚ)):=by
  have hc:c=(1-t)*cLo+t*cHi:=by
   dsimp[t];field_simp[a7.ne'];ring
  conv_lhs=> rw[hc]
  ring
 have a9:=JrE wY (s-d) (by norm_num[wY])
  (((W:ℕ):ℚ)-cLo*(wY:ℚ))
  (((W:ℕ):ℚ)-cHi*(wY:ℚ)) t ak aj
 rw[← a8] at a9
 have ab:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
  have hN:(0:ℚ)<N:=by norm_num[N]
  have hmQ:(0:ℚ) < m:=by exact_mod_cast hm
  positivity
 unfold vquotLbQ
 rw[show (1-t)*(((udw wY (W) s:ℚ) -
    uqX wY (((W:ℕ):ℚ)-cLo*(wY:ℚ)) (s-d)) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ))) +
   t*(((udw wY (W) s:ℚ) -
    uqX wY (((W:ℕ):ℚ)-cHi*(wY:ℚ)) (s-d)) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ))) =
   ((udw wY (W) s:ℚ) -
    ((1-t)*uqX wY (((W:ℕ):ℚ)-cLo*(wY:ℚ)) (s-d) +
     t*uqX wY (((W:ℕ):ℚ)-cHi*(wY:ℚ)) (s-d))) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ)) by ring]
 exact div_le_div_of_nonneg_right (by linarith) ab.le
theorem uAQA (W d m s W_F:ℕ) (hm:0 < m) (hW:W_F<=W)
  {c:ℚ} (hc:c*(wY:ℚ)<=(W_F:ℚ)):
  vquotLbQ W d m s c<=
   ((udw wY W s:ℚ)-udw wY (W-W_F) (s-d)) /
   ((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
 have a9:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
  have hN:(0:ℚ)<N:=by norm_num[N]
  have hmQ:(0:ℚ) < m:=by exact_mod_cast hm
  positivity
 have a8:0<wY:=by norm_num[wY]
 have a7:((W-W_F:ℕ):ℚ)<=((W:ℕ):ℚ)-c*(wY:ℚ):=by
  rw[Nat.cast_sub hW];linarith
 have ab:(udw wY (W-W_F) (s-d):ℚ)<=
   uqX wY (((W:ℕ):ℚ)-c*(wY:ℚ)) (s-d):=
  JrD wY (W-W_F) (s-d)
   (((W:ℕ):ℚ)-c*(wY:ℚ)) a8 a7
 unfold vquotLbQ
 exact div_le_div_of_nonneg_right (sub_le_sub_left ab _) a9.le
