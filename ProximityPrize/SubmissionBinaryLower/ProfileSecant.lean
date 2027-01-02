import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uwN
open ubl ubi
open scoped BigOperators
def aqM(W d m s:ℕ)(c:ℚ):ℚ:=
 ((udw wY W s:ℚ)-uqX wY ((W:ℚ)-c*(wY:ℚ)) (s-d)) /
  ((N:ℚ)*(m:ℚ)*(m:ℚ))
lemma u9G(W d m s:ℕ)(q:0 < m){a b c:ℚ}
  (k:a<=c)(j:c<=b)(l:a<b):
  let t:=(c-a)/(b-a)
  (1-t)*aqM W d m s a+t*aqM W d m s b<=aqM W d m s c:=by
 intro t
 have e:(0:ℚ)<b-a:=sub_pos.mpr l
 have n:0<=t:=div_nonneg (sub_nonneg.mpr k) e.le
 have o:t<=1:=(div_le_one e).mpr (sub_le_sub_right j a)
 have f:((W:ℕ):ℚ)-c*(wY:ℚ)=
   (1-t)*(((W:ℕ):ℚ)-a*(wY:ℚ)) +
   t*(((W:ℕ):ℚ)-b*(wY:ℚ)):=by
  have p:c=(1-t)*a+t*b:=by
   dsimp[t];field_simp[e.ne'];ring
  conv_lhs=>rw[p]
  ring
 have g:=meB wY (s-d) (by norm_num[wY])
  (((W:ℕ):ℚ)-a*(wY:ℚ))
  (((W:ℕ):ℚ)-b*(wY:ℚ)) t n o
 rw[<- f] at g
 have h:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
  have u:(0:ℚ)<N:=by norm_num[N]
  have r:(0:ℚ) < m:=by exact_mod_cast q
  positivity
 unfold aqM
 rw[show (1-t)*(((udw wY (W) s:ℚ) -
    uqX wY (((W:ℕ):ℚ)-a*(wY:ℚ)) (s-d)) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ))) +
   t*(((udw wY (W) s:ℚ) -
    uqX wY (((W:ℕ):ℚ)-b*(wY:ℚ)) (s-d)) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ)))=
   ((udw wY (W) s:ℚ) -
    ((1-t)*uqX wY (((W:ℕ):ℚ)-a*(wY:ℚ)) (s-d) +
     t*uqX wY (((W:ℕ):ℚ)-b*(wY:ℚ)) (s-d))) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ)) by ring]
 exact div_le_div_of_nonneg_right (by linarith) h.le
lemma drG(W d m s W_F:ℕ)(h:0 < m)(g:W_F<=W)
  {c:ℚ}(l:c*(wY:ℚ)<=(W_F:ℚ)):
  aqM W d m s c <=
   ((udw wY W s:ℚ)-udw wY (W-W_F) (s-d)) /
   ((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
 have e:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
  have k:(0:ℚ)<N:=by norm_num[N]
  have j:(0:ℚ) < m:=by exact_mod_cast h
  positivity
 have b:0<wY:=by norm_num[wY]
 have a:((W-W_F:ℕ):ℚ)<=((W:ℕ):ℚ)-c*(wY:ℚ):=by
  rw[Nat.cast_sub g];linarith
 have f:(udw wY (W-W_F) (s-d):ℚ) <=
   uqX wY (((W:ℕ):ℚ)-c*(wY:ℚ)) (s-d):=
  meA wY (W-W_F) (s-d)
   (((W:ℕ):ℚ)-c*(wY:ℚ)) b a
 unfold aqM
 exact div_le_div_of_nonneg_right (sub_le_sub_left f _) e.le
