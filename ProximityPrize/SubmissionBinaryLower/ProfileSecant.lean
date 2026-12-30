import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uwN
open ubl ubi
open scoped BigOperators
def BF0 (W d m s:ℕ) (c:ℚ):ℚ:=
 ((udw wY W s:ℚ)-uqX wY ((W:ℚ)-c*(wY:ℚ)) (s-d))/
  ((N:ℚ)*(m:ℚ)*(m:ℚ))
theorem u9G (W d m s:ℕ) (hm:0<m) {cLo cHi c:ℚ}
  (hlo:cLo<=c) (hhi:c<=cHi) (hlt:cLo<cHi):
  let t:=(c-cLo)/(cHi-cLo)
  (1-t)*BF0 W d m s cLo+t*BF0 W d m s cHi<=BF0 W d m s c:=by
 intro t
 have BSg:(0:ℚ)<cHi-cLo:=sub_pos.mpr hlt
 have ht0:0<=t:=div_nonneg (sub_nonneg.mpr hlo) BSg.le
 have ht1:t<=1:=(div_le_one BSg).mpr (sub_le_sub_right hhi cLo)
 have A1n:((W:ℕ):ℚ)-c*(wY:ℚ)=
   (1-t)*(((W:ℕ):ℚ)-cLo*(wY:ℚ))+
   t*(((W:ℕ):ℚ)-cHi*(wY:ℚ)):=by
  have hc:c=(1-t)*cLo+t*cHi:=by
   dsimp[t];field_simp[BSg.ne'];ring
  conv_lhs=>rw[hc]
  ring
 have Heg:=Sd5 wY (s-d) (by norm_num[wY])
  (((W:ℕ):ℚ)-cLo*(wY:ℚ))
  (((W:ℕ):ℚ)-cHi*(wY:ℚ)) t ht0 ht1
 rw[<-A1n] at Heg
 have F1l:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
  have hN:(0:ℚ)<N:=by norm_num[N]
  have hmQ:(0:ℚ)<m:=by exact_mod_cast hm
  positivity
 unfold BF0
 rw[show (1-t)*(((udw wY (W) s:ℚ) -
    uqX wY (((W:ℕ):ℚ)-cLo*(wY:ℚ)) (s-d))/
    ((N:ℚ)*(m:ℚ)*(m:ℚ)))+
   t*(((udw wY (W) s:ℚ) -
    uqX wY (((W:ℕ):ℚ)-cHi*(wY:ℚ)) (s-d))/
    ((N:ℚ)*(m:ℚ)*(m:ℚ)))=
   ((udw wY (W) s:ℚ) -
    ((1-t)*uqX wY (((W:ℕ):ℚ)-cLo*(wY:ℚ)) (s-d)+
     t*uqX wY (((W:ℕ):ℚ)-cHi*(wY:ℚ)) (s-d)))/
    ((N:ℚ)*(m:ℚ)*(m:ℚ)) by ring]
 exact div_le_div_of_nonneg_right (by linarith) F1l.le
theorem HCl (W d m s Mg:ℕ) (hm:0<m) (hW:Mg<=W)
  {c:ℚ} (hc:c*(wY:ℚ)<=(Mg:ℚ)):
  BF0 W d m s c<=
   ((udw wY W s:ℚ)-udw wY (W-Mg) (s-d))/
   ((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
 have F1l:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
  have hN:(0:ℚ)<N:=by norm_num[N]
  have hmQ:(0:ℚ)<m:=by exact_mod_cast hm
  positivity
 have AsN:0<wY:=by norm_num[wY]
 have D1K:((W-Mg:ℕ):ℚ)<=((W:ℕ):ℚ)-c*(wY:ℚ):=by
  rw[Nat.cast_sub hW];linarith
 have hup:(udw wY (W-Mg) (s-d):ℚ)<=
   uqX wY (((W:ℕ):ℚ)-c*(wY:ℚ)) (s-d):=
  Sd4 wY (W-Mg) (s-d)
   (((W:ℕ):ℚ)-c*(wY:ℚ)) AsN D1K
 unfold BF0
 exact div_le_div_of_nonneg_right (sub_le_sub_left hup _) F1l.le
