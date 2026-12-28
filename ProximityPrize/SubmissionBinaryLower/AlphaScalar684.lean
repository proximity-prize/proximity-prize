import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
theorem uBTZ (o g a h yy m k Q loss R T th ep pa g1 zz e2 Z Pi zd:ℤ)
  (h0:(a>=0))
  (h1:(h>=0))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m>=0))
  (h5:(ep=((m+1)/2)))
  (h6:(k>=((2*ep)-0)))
  (h7:(loss<=((max 0 ((2*m)-th))+0)))
  (h8:((yy=0)\/(yy=1)))
  (h9:((zz=0)\/(zz=1)))
  (h10:(zd>=0))
  (h11:(o=((2*e2)+zz)))
  (h12:(Q=(e2+(2*g1))))
  (h13:(pa=(((max 0 (th-ep-a))+1)/2)))
  (h14:((ep>(th-m))->((th-m-0-a)=(2*R))))
  (h15:((a+(2*R))>=((min ep (th-m))-0)))
  (h16:(Q>=((o+g)-a-R-pa)))
  (h17:(g=g1))
  (h18:(Pi=(max a (max ((4*m)-1) (((2*m)+a)-h)))))
  (h19:((4*T)>=(-(Pi+1))))
  (h20:((Z>0)->((Z<=(max (-(zd+R)) (-(g1+T))))/\((4*Z)<=(max (Pi-(4*zd)) (-(zz+(4*T))))))))
  :(((3*loss)+(18*Z))<=((18*k)+(4*a)+(6*e2)+0)):=by
 by_cases branch0:(ep>(th-m))
 ·have premise0:=h14 branch0
  clear h14
  by_cases branch1:(Z>0)
  ·obtain ⟨premise1_0,premise1_1⟩:=h20 branch1
   clear h20
   by_cases branch2:(0<=((2*m)-th))
   ·rw[max_eq_right branch2] at h7
    by_cases branch3:(0<=(th-ep-a))
    ·rw[max_eq_right branch3] at h13
     by_cases branch4:(ep<=(th-m))
     ·rw[min_eq_left branch4] at h15
      clear * - branch4 branch0
      omega
     ·rw[min_eq_right (le_of_not_ge branch4)] at h15
      by_cases branch5:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch5] at h18
       clear * - branch5 branch3 branch0 h1 h0
       omega
      ·rw[max_eq_left (le_of_not_ge branch5)] at h18
       by_cases branch6:(a<=((4*m)-1))
       ·rw[max_eq_right branch6] at h18
        by_cases branch7:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch7] at premise1_0
         clear * - branch3 premise1_0 premise0 h19 h18 h17 h16 h13 h12 h7 h6 h5 h3 h0
         omega
        ·rw[max_eq_left (le_of_not_ge branch7)] at premise1_0
         clear * - branch3 premise1_0 branch1 h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2 h1 h0
         omega
       ·rw[max_eq_left (le_of_not_ge branch6)] at h18
        clear * - branch6 branch3 branch0 h0
        omega
    ·rw[max_eq_left (le_of_not_ge branch3)] at h13
     by_cases branch8:(ep<=(th-m))
     ·rw[min_eq_left branch8] at h15
      clear * - branch8 branch0
      omega
     ·rw[min_eq_right (le_of_not_ge branch8)] at h15
      by_cases branch9:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch9] at h18
       by_cases branch10:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right branch10] at h18
        by_cases branch11:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch11] at premise1_0
         by_cases branch12:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch12] at premise1_1
          clear * - premise1_1 branch1 premise0 branch0 h19 h18 h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch12)] at premise1_1
          clear * - branch11 premise1_1 branch1 premise0 branch0 h19 h18 h17 h16 h13 h12 h10 h7 h6 h5 h3 h1 h0
          omega
        ·rw[max_eq_left (le_of_not_ge branch11)] at premise1_0
         by_cases branch13:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch13] at premise1_1
          clear * - premise1_1 branch1 premise0 branch0 h19 h18 h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch13)] at premise1_1
          clear * - premise1_1 branch1 premise0 branch0 h18 h17 h16 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge branch10)] at h18
        clear * - branch10 premise0 branch0 h17 h16 h13 h12 h11 h9 h8 h5 h3 h2
        omega
      ·rw[max_eq_left (le_of_not_ge branch9)] at h18
       by_cases branch14:(a<=((4*m)-1))
       ·rw[max_eq_right branch14] at h18
        by_cases branch15:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch15] at premise1_0
         clear * - branch3 premise1_0 premise0 h19 h18 h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
         omega
        ·rw[max_eq_left (le_of_not_ge branch15)] at premise1_0
         clear * - branch9 premise1_0 branch1 h17 h16 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
         omega
       ·rw[max_eq_left (le_of_not_ge branch14)] at h18
        clear * - branch14 branch9 premise0 branch0 h17 h16 h13 h12 h11 h9 h8 h5 h3 h2
        omega
   ·rw[max_eq_left (le_of_not_ge branch2)] at h7
    clear * - branch2 branch0 h5 h4
    omega
  ·clear h20
   by_cases branch16:(0<=((2*m)-th))
   ·rw[max_eq_right branch16] at h7
    by_cases branch17:(0<=(th-ep-a))
    ·rw[max_eq_right branch17] at h13
     clear * - branch17 branch1 premise0 branch0 h17 h16 h13 h12 h8 h7 h6 h5 h3 h2 h1 h0
     omega
    ·rw[max_eq_left (le_of_not_ge branch17)] at h13
     clear * - branch1 premise0 h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
     omega
   ·rw[max_eq_left (le_of_not_ge branch16)] at h7
    clear * - branch16 branch0 h5 h4
    omega
 ·clear h14
  by_cases branch18:(Z>0)
  ·obtain ⟨premise18_0,premise18_1⟩:=h20 branch18
   clear h20
   by_cases branch19:(0<=((2*m)-th))
   ·rw[max_eq_right branch19] at h7
    by_cases branch20:(0<=(th-ep-a))
    ·rw[max_eq_right branch20] at h13
     by_cases branch21:(ep<=(th-m))
     ·rw[min_eq_left branch21] at h15
      by_cases branch22:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch22] at h18
       by_cases branch23:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right branch23] at h18
        by_cases branch24:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch24] at premise18_0
         clear * - branch22 branch20 branch19 premise18_0 branch18 h19 h18 h17 h8 h5 h3 h2 h1
         omega
        ·rw[max_eq_left (le_of_not_ge branch24)] at premise18_0
         clear * - branch20 branch19 premise18_0 branch18 h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2 h1
         omega
       ·rw[max_eq_left (le_of_not_ge branch23)] at h18
        by_cases branch25:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch25] at premise18_0
         clear * - branch22 branch20 branch19 premise18_0 branch18 h19 h18 h17 h8 h5 h4 h3 h2
         omega
        ·rw[max_eq_left (le_of_not_ge branch25)] at premise18_0
         clear * - branch23 branch22 branch20 branch19 premise18_0 branch18 h15 h10 h5
         omega
      ·rw[max_eq_left (le_of_not_ge branch22)] at h18
       by_cases branch26:(a<=((4*m)-1))
       ·rw[max_eq_right branch26] at h18
        by_cases branch27:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch27] at premise18_0
         by_cases branch28:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch28] at premise18_1
          clear * - premise18_1 premise18_0 branch0 h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
          omega
         ·rw[max_eq_left (le_of_not_ge branch28)] at premise18_1
          clear * - premise18_1 premise18_0 branch18 branch0 h19 h18 h17 h11 h10 h9 h7 h6 h5 h3 h0
          omega
        ·rw[max_eq_left (le_of_not_ge branch27)] at premise18_0
         clear * - branch22 branch20 branch19 premise18_0 branch18 h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2
         omega
       ·rw[max_eq_left (le_of_not_ge branch26)] at h18
        by_cases branch29:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch29] at premise18_0
         by_cases branch30:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch30] at premise18_1
          clear * - branch26 branch20 branch19 premise18_1 branch18 h19 h18 h9 h5
          omega
         ·rw[max_eq_left (le_of_not_ge branch30)] at premise18_1
          clear * - branch26 branch20 branch19 premise18_1 branch18 h18 h10 h5
          omega
        ·rw[max_eq_left (le_of_not_ge branch29)] at premise18_0
         clear * - branch26 branch20 branch19 premise18_0 branch18 h15 h10 h5
         omega
     ·rw[min_eq_right (le_of_not_ge branch21)] at h15
      clear * - branch21 branch0
      omega
    ·rw[max_eq_left (le_of_not_ge branch20)] at h13
     by_cases branch31:(ep<=(th-m))
     ·rw[min_eq_left branch31] at h15
      by_cases branch32:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch32] at h18
       by_cases branch33:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right branch33] at h18
        by_cases branch34:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch34] at premise18_0
         by_cases branch35:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch35] at premise18_1
          clear * - premise18_1 branch18 branch0 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch35)] at premise18_1
          clear * - premise18_1 branch18 branch0 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch34)] at premise18_0
         by_cases branch36:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch36] at premise18_1
          clear * - branch36 branch34 branch19 premise18_1 premise18_0 h18 h17 h15 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch36)] at premise18_1
          clear * - premise18_1 branch18 branch0 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge branch33)] at h18
        by_cases branch37:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch37] at premise18_0
         by_cases branch38:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch38] at premise18_1
          clear * - branch33 premise18_1 branch18 branch0 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch38)] at premise18_1
          clear * - branch33 premise18_1 branch18 branch0 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge branch37)] at premise18_0
         by_cases branch39:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch39] at premise18_1
          clear * - branch39 branch37 branch33 branch32 branch19 premise18_1 h18 h17 h15 h11 h10 h9 h8 h7 h6 h5 h3 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch39)] at premise18_1
          clear * - branch33 premise18_1 branch18 branch0 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge branch32)] at h18
       by_cases branch40:(a<=((4*m)-1))
       ·rw[max_eq_right branch40] at h18
        by_cases branch41:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch41] at premise18_0
         by_cases branch42:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch42] at premise18_1
          clear * - premise18_1 premise18_0 branch0 h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
          omega
         ·rw[max_eq_left (le_of_not_ge branch42)] at premise18_1
          clear * - branch20 premise18_1 premise18_0 branch18 branch0 h19 h18 h17 h11 h10 h9 h7 h6 h5 h3
          omega
        ·rw[max_eq_left (le_of_not_ge branch41)] at premise18_0
         clear * - branch40 branch32 premise18_0 branch18 h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2
         omega
       ·rw[max_eq_left (le_of_not_ge branch40)] at h18
        by_cases branch43:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch43] at premise18_0
         by_cases branch44:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch44] at premise18_1
          clear * - branch32 premise18_1 branch18 branch0 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch44)] at premise18_1
          clear * - branch32 premise18_1 branch18 branch0 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge branch43)] at premise18_0
         clear * - branch32 premise18_0 branch18 h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h4 h3 h2
         omega
     ·rw[min_eq_right (le_of_not_ge branch31)] at h15
      clear * - branch31 branch0
      omega
   ·rw[max_eq_left (le_of_not_ge branch19)] at h7
    by_cases branch45:(0<=(th-ep-a))
    ·rw[max_eq_right branch45] at h13
     by_cases branch46:(ep<=(th-m))
     ·rw[min_eq_left branch46] at h15
      by_cases branch47:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch47] at h18
       by_cases branch48:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right branch48] at h18
        by_cases branch49:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch49] at premise18_0
         clear * - branch45 branch19 premise18_0 branch18 h19 h18 h17 h11 h9 h8 h7 h6 h5 h3 h2 h1
         omega
        ·rw[max_eq_left (le_of_not_ge branch49)] at premise18_0
         by_cases branch50:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch50] at premise18_1
          clear * - premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch50)] at premise18_1
          clear * - premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge branch48)] at h18
        by_cases branch51:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch51] at premise18_0
         clear * - branch47 branch45 premise18_0 branch18 h19 h18 h17 h11 h9 h8 h7 h6 h5 h4 h3 h2
         omega
        ·rw[max_eq_left (le_of_not_ge branch51)] at premise18_0
         by_cases branch52:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch52] at premise18_1
          clear * - branch48 premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch52)] at premise18_1
          clear * - branch48 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge branch47)] at h18
       by_cases branch53:(a<=((4*m)-1))
       ·rw[max_eq_right branch53] at h18
        by_cases branch54:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch54] at premise18_0
         by_cases branch55:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch55] at premise18_1
          clear * - premise18_1 premise18_0 branch0 h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
          omega
         ·rw[max_eq_left (le_of_not_ge branch55)] at premise18_1
          clear * - branch19 premise18_1 premise18_0 branch18 h19 h18 h17 h11 h10 h9 h7 h6 h5 h3 h0
          omega
        ·rw[max_eq_left (le_of_not_ge branch54)] at premise18_0
         clear * - branch53 branch47 premise18_0 branch18 h15 h11 h10 h9 h8 h7 h6 h5 h2
         omega
       ·rw[max_eq_left (le_of_not_ge branch53)] at h18
        by_cases branch56:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch56] at premise18_0
         by_cases branch57:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch57] at premise18_1
          clear * - branch45 premise18_1 premise18_0 branch18 h19 h18 h17 h11 h9 h7 h6 h5 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge branch57)] at premise18_1
          clear * - branch45 premise18_1 premise18_0 branch18 h19 h18 h17 h11 h10 h9 h7 h6 h5 h4 h3
          omega
        ·rw[max_eq_left (le_of_not_ge branch56)] at premise18_0
         by_cases branch58:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch58] at premise18_1
          clear * - branch47 premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch58)] at premise18_1
          clear * - branch47 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
     ·rw[min_eq_right (le_of_not_ge branch46)] at h15
      clear * - branch46 branch0
      omega
    ·rw[max_eq_left (le_of_not_ge branch45)] at h13
     by_cases branch59:(ep<=(th-m))
     ·rw[min_eq_left branch59] at h15
      by_cases branch60:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch60] at h18
       by_cases branch61:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right branch61] at h18
        by_cases branch62:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch62] at premise18_0
         by_cases branch63:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch63] at premise18_1
          clear * - premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch63)] at premise18_1
          clear * - premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch62)] at premise18_0
         by_cases branch64:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch64] at premise18_1
          clear * - premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch64)] at premise18_1
          clear * - premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge branch61)] at h18
        by_cases branch65:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch65] at premise18_0
         by_cases branch66:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch66] at premise18_1
          clear * - branch61 premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch66)] at premise18_1
          clear * - branch61 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge branch65)] at premise18_0
         by_cases branch67:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch67] at premise18_1
          clear * - branch61 premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch67)] at premise18_1
          clear * - branch61 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge branch60)] at h18
       by_cases branch68:(a<=((4*m)-1))
       ·rw[max_eq_right branch68] at h18
        by_cases branch69:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch69] at premise18_0
         by_cases branch70:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch70] at premise18_1
          clear * - premise18_1 premise18_0 branch0 h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
          omega
         ·rw[max_eq_left (le_of_not_ge branch70)] at premise18_1
          clear * - branch45 branch19 premise18_1 premise18_0 branch18 h19 h18 h17 h11 h10 h9 h7 h6 h5 h3
          omega
        ·rw[max_eq_left (le_of_not_ge branch69)] at premise18_0
         clear * - branch68 branch60 branch45 branch19 premise18_0 h15 h11 h10 h9 h8 h7 h6 h5 h2
         omega
       ·rw[max_eq_left (le_of_not_ge branch68)] at h18
        by_cases branch71:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch71] at premise18_0
         by_cases branch72:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch72] at premise18_1
          clear * - branch60 premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch72)] at premise18_1
          clear * - branch60 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge branch71)] at premise18_0
         by_cases branch73:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch73] at premise18_1
          clear * - branch71 branch60 branch45 premise18_1 h19 h18 h17 h16 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h0
          omega
         ·rw[max_eq_left (le_of_not_ge branch73)] at premise18_1
          clear * - branch60 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
     ·rw[min_eq_right (le_of_not_ge branch59)] at h15
      clear * - branch59 branch0
      omega
  ·clear h20
   by_cases branch74:(0<=((2*m)-th))
   ·rw[max_eq_right branch74] at h7
    clear * - branch18 branch0 h11 h9 h8 h7 h6 h5 h4 h2 h1 h0
    omega
   ·rw[max_eq_left (le_of_not_ge branch74)] at h7
    clear * - branch18 h11 h9 h8 h7 h6 h5 h4 h2 h1 h0
    omega
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
section
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
theorem uBTX (o g a h yy m k Q loss R T th ep pa g1 zz e2 Z Pi zd:ℤ)
  (h0:(a>=0))
  (h1:(h>=0))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m>=0))
  (h5:(ep=((m+1)/2)))
  (h6:(k>=((2*ep)-0)))
  (h7:(loss<=((max 0 ((2*m)-th))+0)))
  (h8:((zz=0)\/(zz=1)))
  (h9:(zd>=0))
  (h10:(o=((2*e2)+zz)))
  (h11:(Q=(e2+(2*g1))))
  (h12:(pa=(((max 0 (th-ep-a))+1)/2)))
  (h13:((ep>(th-m))->((th-m-0-a)=(2*R))))
  (h14:((a+(2*R))>=((min ep (th-m))-0)))
  (h15:(Q>=((o+g)-a-R-pa)))
  (h16:(g=g1))
  (h17:(yy=zz))
  (h18:(Pi=(max a (max (4*m) (((2*m)+a)-h)))))
  (h19:((4*T)>=(-(Pi+1))))
  (h20:((Z>0)->((Z<=(max (-(zd+R)) (-(g1+T))))/\((4*Z)<=(max (Pi-(4*zd)) (-(zz+(4*T))))))))
  :(((3*loss)+(18*Z))<=((18*k)+(4*a)+(6*e2)+0)):=by
 by_cases branch0:(ep>(th-m))
 ·have premise0:=h13 branch0
  clear h13
  by_cases branch1:(Z>0)
  ·obtain ⟨premise1_0,premise1_1⟩:=h20 branch1
   clear h20
   by_cases branch2:(0<=((2*m)-th))
   ·rw[max_eq_right branch2] at h7
    by_cases branch3:(0<=(th-ep-a))
    ·rw[max_eq_right branch3] at h12
     by_cases branch4:(ep<=(th-m))
     ·rw[min_eq_left branch4] at h14
      clear * - branch4 branch0
      omega
     ·rw[min_eq_right (le_of_not_ge branch4)] at h14
      by_cases branch5:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch5] at h18
       clear * - branch5 branch3 branch0 h1 h0
       omega
      ·rw[max_eq_left (le_of_not_ge branch5)] at h18
       by_cases branch6:(a<=(4*m))
       ·rw[max_eq_right branch6] at h18
        by_cases branch7:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch7] at premise1_0
         clear * - premise1_0 premise0 h19 h18 h17 h16 h15 h12 h11 h10 h8 h7 h6 h5 h3 h2 h1 h0
         have tB: -m<= T:=by
          clear * - h18 h19
          omega
         have qB:m+ep-1<=2*e2+6*g:=by
          clear * - premise0 h15 h12 h11 h16 h3
          omega
         by_cases e0:e2=0
         ·by_cases z0:zz=0
          ·have am:a=0:=by
            clear * - h10 h2 h1 h0 h17 e0 z0
            omega
           have mE:m=2*(g-R):=by
            clear * - premise0 h3 h10 e0 z0 am
            omega
           have cB:m+ep<=6*g:=by
            clear * - mE h5 qB e0
            omega
           omega
          ·by_cases am:a=0
           ·have odd:m%2=1:=by
             clear * - premise0 h3 h10 h8 e0 z0 am h17 h2 h0 h1
             omega
            omega
           ·omega
         ·omega
        ·rw[max_eq_left (le_of_not_ge branch7)] at premise1_0
         clear * - branch3 premise1_0 branch1 h17 h14 h10 h9 h8 h7 h6 h5 h2 h1 h0
         omega
       ·rw[max_eq_left (le_of_not_ge branch6)] at h18
        clear * - branch6 branch3 branch0 h0
        omega
    ·rw[max_eq_left (le_of_not_ge branch3)] at h12
     by_cases branch8:(ep<=(th-m))
     ·rw[min_eq_left branch8] at h14
      clear * - branch8 branch0
      omega
     ·rw[min_eq_right (le_of_not_ge branch8)] at h14
      by_cases branch9:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch9] at h18
       by_cases branch10:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right branch10] at h18
        by_cases branch11:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch11] at premise1_0
         by_cases branch12:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch12] at premise1_1
          clear * - premise1_1 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h12 h11 h10 h7 h6 h5 h3 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch12)] at premise1_1
          clear * - branch11 premise1_1 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h12 h11 h10 h7 h6 h5 h3 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch11)] at premise1_0
         by_cases branch13:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch13] at premise1_1
          clear * - premise1_1 premise1_0 branch1 premise0 branch0 h19 h18 h17 h16 h15 h12 h11 h10 h9 h7 h6 h5 h3 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch13)] at premise1_1
          clear * - premise1_1 branch1 premise0 branch0 h18 h17 h16 h15 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge branch10)] at h18
        clear * - branch10 premise0 branch0 h17 h16 h15 h12 h11 h10 h5 h3 h2
        omega
      ·rw[max_eq_left (le_of_not_ge branch9)] at h18
       by_cases branch14:(a<=(4*m))
       ·rw[max_eq_right branch14] at h18
        by_cases branch15:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch15] at premise1_0
         clear * - branch3 premise1_0 premise0 h19 h18 h17 h16 h15 h12 h11 h10 h7 h6 h5 h3 h2 h1
         omega
        ·rw[max_eq_left (le_of_not_ge branch15)] at premise1_0
         clear * - branch9 premise1_0 branch1 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
         omega
       ·rw[max_eq_left (le_of_not_ge branch14)] at h18
        clear * - branch14 branch9 premise0 branch0 h17 h16 h15 h12 h11 h10 h5 h3 h2
        omega
   ·rw[max_eq_left (le_of_not_ge branch2)] at h7
    clear * - branch2 branch0 h5 h4
    omega
  ·clear h20
   by_cases branch16:(0<=((2*m)-th))
   ·rw[max_eq_right branch16] at h7
    by_cases branch17:(0<=(th-ep-a))
    ·rw[max_eq_right branch17] at h12
     clear * - branch17 branch1 branch0 h17 h10 h8 h7 h6 h5 h2 h1 h0
     omega
    ·rw[max_eq_left (le_of_not_ge branch17)] at h12
     clear * - branch17 branch1 premise0 branch0 h17 h16 h15 h12 h11 h10 h8 h7 h6 h5 h3 h2 h1
     omega
   ·rw[max_eq_left (le_of_not_ge branch16)] at h7
    clear * - branch16 branch0 h5 h4
    omega
 ·clear h13
  by_cases branch18:(Z>0)
  ·obtain ⟨premise18_0,premise18_1⟩:=h20 branch18
   clear h20
   by_cases branch19:(0<=((2*m)-th))
   ·rw[max_eq_right branch19] at h7
    by_cases branch20:(0<=(th-ep-a))
    ·rw[max_eq_right branch20] at h12
     by_cases branch21:(ep<=(th-m))
     ·rw[min_eq_left branch21] at h14
      by_cases branch22:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch22] at h18
       by_cases branch23:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right branch23] at h18
        by_cases branch24:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch24] at premise18_0
         clear * - branch20 premise18_0 branch18 h19 h18 h17 h16 h10 h8 h7 h6 h5 h3 h2 h1 h0
         omega
        ·rw[max_eq_left (le_of_not_ge branch24)] at premise18_0
         clear * - branch22 branch20 branch19 premise18_0 branch18 h14 h9 h5 h1
         omega
       ·rw[max_eq_left (le_of_not_ge branch23)] at h18
        clear * - branch23 branch22 branch20 branch19 h5 h4
        omega
      ·rw[max_eq_left (le_of_not_ge branch22)] at h18
       by_cases branch25:(a<=(4*m))
       ·rw[max_eq_right branch25] at h18
        by_cases branch26:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch26] at premise18_0
         by_cases branch27:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch27] at premise18_1
          clear * - premise18_1 premise18_0 branch18 branch0 h19 h18 h16 h10 h8 h7 h6 h5 h3 h0
          omega
         ·rw[max_eq_left (le_of_not_ge branch27)] at premise18_1
          clear * - premise18_1 premise18_0 branch18 branch0 h19 h18 h16 h10 h9 h8 h7 h6 h5 h3 h0
          omega
        ·rw[max_eq_left (le_of_not_ge branch26)] at premise18_0
         clear * - branch20 branch19 premise18_0 branch18 h17 h14 h10 h9 h8 h7 h6 h5 h2 h1
         omega
       ·rw[max_eq_left (le_of_not_ge branch25)] at h18
        clear * - branch25 branch20 branch19 h5 h4
        omega
     ·rw[min_eq_right (le_of_not_ge branch21)] at h14
      clear * - branch21 branch0
      omega
    ·rw[max_eq_left (le_of_not_ge branch20)] at h12
     by_cases branch28:(ep<=(th-m))
     ·rw[min_eq_left branch28] at h14
      by_cases branch29:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch29] at h18
       by_cases branch30:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right branch30] at h18
        by_cases branch31:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch31] at premise18_0
         by_cases branch32:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch32] at premise18_1
          clear * - premise18_1 branch18 branch0 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch32)] at premise18_1
          clear * - premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch31)] at premise18_0
         by_cases branch33:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch33] at premise18_1
          clear * - branch31 premise18_1 branch18 h19 h18 h17 h16 h15 h14 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch33)] at premise18_1
          clear * - premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge branch30)] at h18
        by_cases branch34:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch34] at premise18_0
         by_cases branch35:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch35] at premise18_1
          clear * - branch30 premise18_1 branch18 branch0 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch35)] at premise18_1
          clear * - premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch34)] at premise18_0
         by_cases branch36:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch36] at premise18_1
          clear * - branch30 premise18_1 premise18_0 branch18 branch0 h19 h18 h17 h16 h15 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch36)] at premise18_1
          clear * - branch30 premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge branch29)] at h18
       by_cases branch37:(a<=(4*m))
       ·rw[max_eq_right branch37] at h18
        by_cases branch38:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch38] at premise18_0
         by_cases branch39:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch39] at premise18_1
          clear * - branch20 premise18_1 branch0 h19 h18 h17 h10 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch39)] at premise18_1
          clear * - branch20 premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch38)] at premise18_0
         clear * - branch29 branch19 premise18_0 branch18 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2
         omega
       ·rw[max_eq_left (le_of_not_ge branch37)] at h18
        by_cases branch40:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch40] at premise18_0
         by_cases branch41:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch41] at premise18_1
          clear * - branch29 branch20 premise18_1 branch0 h19 h18 h17 h10 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch41)] at premise18_1
          clear * - branch29 premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge branch40)] at premise18_0
         clear * - branch37 branch29 branch19 premise18_0 branch18 h17 h16 h15 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2
         omega
     ·rw[min_eq_right (le_of_not_ge branch28)] at h14
      clear * - branch28 branch0
      omega
   ·rw[max_eq_left (le_of_not_ge branch19)] at h7
    by_cases branch42:(0<=(th-ep-a))
    ·rw[max_eq_right branch42] at h12
     by_cases branch43:(ep<=(th-m))
     ·rw[min_eq_left branch43] at h14
      by_cases branch44:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch44] at h18
       by_cases branch45:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right branch45] at h18
        by_cases branch46:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch46] at premise18_0
         clear * - branch42 branch19 premise18_0 h19 h18 h17 h16 h10 h7 h6 h5 h4 h3 h2 h1
         omega
        ·rw[max_eq_left (le_of_not_ge branch46)] at premise18_0
         by_cases branch47:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch47] at premise18_1
          clear * - premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch47)] at premise18_1
          clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge branch45)] at h18
        by_cases branch48:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch48] at premise18_0
         clear * - branch44 branch42 premise18_0 branch18 h19 h18 h17 h16 h10 h8 h7 h6 h5 h4 h3 h2
         omega
        ·rw[max_eq_left (le_of_not_ge branch48)] at premise18_0
         by_cases branch49:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch49] at premise18_1
          clear * - branch45 premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch49)] at premise18_1
          clear * - branch45 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge branch44)] at h18
       by_cases branch50:(a<=(4*m))
       ·rw[max_eq_right branch50] at h18
        by_cases branch51:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch51] at premise18_0
         by_cases branch52:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch52] at premise18_1
          clear * - branch19 premise18_1 premise18_0 branch18 h19 h18 h16 h10 h8 h7 h6 h5 h3 h0
          omega
         ·rw[max_eq_left (le_of_not_ge branch52)] at premise18_1
          clear * - premise18_1 h18 h17 h10 h9 h8 h7 h6 h5 h2 h1 h0
          omega
        ·rw[max_eq_left (le_of_not_ge branch51)] at premise18_0
         clear * - branch50 branch44 premise18_0 branch18 h17 h14 h10 h9 h8 h7 h6 h5 h2
         omega
       ·rw[max_eq_left (le_of_not_ge branch50)] at h18
        by_cases branch53:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch53] at premise18_0
         by_cases branch54:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch54] at premise18_1
          clear * - branch50 branch44 premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch54)] at premise18_1
          clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch53)] at premise18_0
         by_cases branch55:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch55] at premise18_1
          clear * - branch44 premise18_1 premise18_0 branch18 h19 h18 h17 h14 h10 h9 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch55)] at premise18_1
          clear * - branch44 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
     ·rw[min_eq_right (le_of_not_ge branch43)] at h14
      clear * - branch43 branch0
      omega
    ·rw[max_eq_left (le_of_not_ge branch42)] at h12
     by_cases branch56:(ep<=(th-m))
     ·rw[min_eq_left branch56] at h14
      by_cases branch57:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right branch57] at h18
       by_cases branch58:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right branch58] at h18
        by_cases branch59:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch59] at premise18_0
         by_cases branch60:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch60] at premise18_1
          clear * - premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch60)] at premise18_1
          clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch59)] at premise18_0
         by_cases branch61:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch61] at premise18_1
          clear * - premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2 h1 h0
          omega
         ·rw[max_eq_left (le_of_not_ge branch61)] at premise18_1
          clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge branch58)] at h18
        by_cases branch62:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch62] at premise18_0
         by_cases branch63:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch63] at premise18_1
          clear * - branch58 premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch63)] at premise18_1
          clear * - branch58 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge branch62)] at premise18_0
         by_cases branch64:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch64] at premise18_1
          clear * - branch62 branch58 branch42 premise18_1 branch18 h19 h18 h17 h16 h14 h10 h9 h7 h6 h5 h4 h3 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch64)] at premise18_1
          clear * - branch58 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge branch57)] at h18
       by_cases branch65:(a<=(4*m))
       ·rw[max_eq_right branch65] at h18
        by_cases branch66:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch66] at premise18_0
         by_cases branch67:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch67] at premise18_1
          clear * - branch42 premise18_1 branch0 h19 h18 h17 h10 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch67)] at premise18_1
          clear * - branch42 branch19 premise18_1 premise18_0 branch18 h19 h18 h16 h10 h9 h8 h7 h6 h5 h3
          omega
        ·rw[max_eq_left (le_of_not_ge branch66)] at premise18_0
         clear * - branch65 branch57 premise18_0 branch18 h17 h14 h10 h9 h8 h7 h6 h5 h2
         omega
       ·rw[max_eq_left (le_of_not_ge branch65)] at h18
        by_cases branch68:((-(zd+R))<=(-(g1+T)))
        ·rw[max_eq_right branch68] at premise18_0
         by_cases branch69:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch69] at premise18_1
          clear * - branch57 branch42 branch19 premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch69)] at premise18_1
          clear * - branch57 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge branch68)] at premise18_0
         by_cases branch70:((Pi-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right branch70] at premise18_1
          clear * - branch57 premise18_1 premise18_0 branch18 h19 h18 h17 h14 h10 h9 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch70)] at premise18_1
          clear * - branch57 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
     ·rw[min_eq_right (le_of_not_ge branch56)] at h14
      clear * - branch56 branch0
      omega
  ·clear h20
   by_cases branch71:(0<=((2*m)-th))
   ·rw[max_eq_right branch71] at h7
    clear * - branch18 branch0 h17 h10 h8 h7 h6 h5 h4 h2 h1 h0
    omega
   ·rw[max_eq_left (le_of_not_ge branch71)] at h7
    clear * - branch18 h17 h10 h8 h7 h6 h5 h4 h2 h1 h0
    omega
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ujB
section
set_option maxHeartbeats 350000
set_option maxRecDepth 4600
private theorem u7z (x h:ℤ) (hx:0<=x) (hh:0<=h) :
  (max 0 (x-h)+1)/2<=x:=by
 rcases le_total 0 (x-h) with h₁ | h₁
 ·rw[max_eq_right h₁]; omega
 ·rw[max_eq_left h₁]; omega
private theorem uCDk (oq c sq aq ar p2 pr q2 qr C i dp dq : ℤ)
  (hpar : (i=0/\c=0/\ar=0)\/(i=0/\c=1/\ar=1)\/(i=1/\c=0/\ar=1)\/(i=1/\c=1/\ar=0))
  (hpr : pr=0\/pr=1) (hqr : qr=0\/qr=1)
  (hc1 : oq+p2<=C) (hc2 : oq+q2<=C)
  (hpB : 2*(oq+2*p2+pr) >= 2*(2*sq+c)+(2*aq+ar)-(2*oq+c)-i+2*dp)
  (hqB : 2*(oq+2*q2+qr) >= 2*(2*sq+c)+(2*oq+c)+i-(2*aq+ar)+2*dq)
  (hbad : 4*(2*sq+c)+2*(2*oq+c)+ar > (oq+2*p2+pr)+6*C+i+(2*aq+ar))
  (ho : -i<=2*oq+c) (ha : 0<=2*aq+ar) (hs : 0<2*sq+c)
  (hP0 : 0<=oq+2*p2+pr) (hPoq : oq<=oq+2*p2+pr) (hQoq : oq<=oq+2*q2+qr)
  (hab : 2*aq+ar<=2*(2*oq+c)+1+i)
  (extra : (dp=1/\dq=1/\0<2*aq+ar) \/ (dp=0/\dq=1/\0<2*aq+ar/\2*(2*oq+c)+i<=2*aq+ar) \/
           (dp=1/\dq=0/\2*aq+ar=0) \/ (dp=0/\dq=0/\2*aq+ar=0/\2*(2*oq+c)+i<=2*aq+ar) \/
           (dp=0/\dq=0/\(2*aq+ar<=i-c\/2*(2*oq+c)+i+c<=2*aq+ar))) : False := by
 rcases hpar with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
 rcases hpr with rfl|rfl <;> rcases hqr with rfl|rfl <;>
 rcases extra with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,h|h⟩ <;> omega
theorem uCDj (i o g a h y m k P Q C loss R:ℤ)
  (site:i=0\/i=1)
  (orders : -i<=o/\0<=g/\0<=a /\ -i<=h /\
   a+h=2*o+y/\0<=y/\y<=1)
  (plane:let th:=o+2*g
       0 <= m/\m<=2*th/\2*((m+1)/2)-2*i<=k /\
        loss <= max 0 (2*m-th)+2*i)
  (payers:0<=P/\o/2<=P/\o/2<=Q /\
   o/2+(P-o/2)/2<=C/\o/2+(Q-o/2)/2<=C)
  (oddMin:min P Q<=o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m -> th-m-i-a=2*R /\
       g-i-R-(max 0 (th-e-h-i)+1)/2<=P /\
       o+g-a-R-(max 0 (th-e-a)+1)/2<=Q)
  (neg:o = -1 -> a=0 -> k= -2 -> loss=2 -> False)
  (pos:i=0 -> o=1 -> a<=1 -> k=0 -> loss=0 -> False)
  (b:ℤ) (allow:0<= b/\b<= i) (one:b=1 -> o=1 -> k= -2 -> loss=2 -> 2<= a) :
  4*loss+2*o+a%2<=4*k+P+6*C+18*i+a-b:=by
 dsimp only at plane pole
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=pole deep
  have hx:0<=x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0\/e=1:=by dsimp[e]; clear * - m; omega
  have hB:=u7z x (h+i) hx (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=u7z x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2<=P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2<=Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; linarith only[hr]
  have hP:2*sig+a+e-o-i<=2*P:=by linarith only[hr',ht,hB,hb]
  have hQ:2*sig+o+e+i-a<=2*Q:=by linarith only[hr',ht,hA,hw]
  have hpos:0<=2*m-(o+2*g):=by linarith only[deep,hm]
  rw[max_eq_right hpos] at hl
  have extra:0<a -> 0<x -> 2*sig+o+e+i-a+2<=2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2<=x-1:=by clear * - ap xp; omega
   linarith only[hr',ht,hpa,hw]
  have moreP:0<h+i -> 0<x -> 2*sig+a+e-o-i+2<=2*P:=by
   intro ap xp
   have hpb:(max 0 (x-h-i)+1)/2<=x-1:=by clear * - ap xp; omega
   linarith only[hr',ht,hpb,hb]
  have hs:0<sig:=by clear * - deep sig; unfold sig; omega
  have core:4*sig+2*o+a%2<=P+6*C+i+a+4*e:=by
   have hcq':2*Q+o-3<=4*C:=by
    have h1:o-1<=2*(o/2):=by clear * -; omega
    have h2:Q-o/2-1<=2*((Q-o/2)/2):=by clear * -; omega
    linarith only[hcq,h1,h2]
   have hcapQ:4*C>=2*sig+2*o+e+i-a-3:=by linarith only[hcq',hQ]
   by_contra bad
   have e0:e=0:=by
    rcases he with e0|e1
    · exact e0
    · have ha2 : a % 2 <= 1 := by clear * -; omega
      have hi0 : 0 <= i := by rcases site with rfl|rfl <;> norm_num
      linarith only [hcapQ, hP, bad, ho, hi0, ha2, e1]
   have os:o%2=sig%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show o-sig=2*(x-g) by linarith only[ht,e0]]; exact Int.mul_emod_right 2 _)
   have ap:a%2=(sig+i)%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show a-(sig+i)=2*(-R-sig-i) by linarith only[hr']]; exact Int.mul_emod_right 2 _)
   have hpar : (i=0/\o%2=0/\a%2=0)\/(i=0/\o%2=1/\a%2=1)\/(i=1/\o%2=0/\a%2=1)\/(i=1/\o%2=1/\a%2=0) := by
    have ho2:o%2=0\/o%2=1:=by clear * -; omega
    have ha2:a%2=0\/a%2=1:=by clear * -; omega
    have hs2:sig%2=o%2:=os.symm
    rcases site with rfl|rfl
    · rw[add_zero,hs2] at ap; rcases ho2 with h1|h1 <;> [left; (right; left)] <;> exact ⟨rfl,h1,ap.trans h1⟩
    · have hsi:(sig+1)%2=1-o%2:=by
       have : (sig+1)%2=(sig%2+1)%2 := Int.add_emod sig 1 2
       rw[this,hs2]; rcases ho2 with h1|h1 <;> rw[h1] <;> decide
      rw[hsi] at ap
      obtain h1|h1:=ho2
      · right; right; left; exact ⟨rfl,h1,by rw[ap,h1]; decide⟩
      · right; right; right; exact ⟨rfl,h1,by rw[ap,h1]; decide⟩
   have hoq:o=2*(o/2)+o%2:=by clear * -; omega
   have hsig:sig=2*(sig/2)+o%2:=by have h2:sig=2*(sig/2)+sig%2:=(by clear * -; omega); linarith only[h2,os]
   have haq:a=2*(a/2)+a%2:=by clear * -; omega
   have hPe:P=o/2+2*((P-o/2)/2)+(P-o/2)%2:=by have h2:P-o/2=2*((P-o/2)/2)+(P-o/2)%2:=(by clear * -; omega); linarith only[h2]
   have hQe:Q=o/2+2*((Q-o/2)/2)+(Q-o/2)%2:=by have h2:Q-o/2=2*((Q-o/2)/2)+(Q-o/2)%2:=(by clear * -; omega); linarith only[h2]
   have hpr:(P-o/2)%2=0\/(P-o/2)%2=1:=by clear * -; omega
   have hqr:(Q-o/2)%2=0\/(Q-o/2)%2=1:=by clear * -; omega
   have hbad':4*sig+2*o+a%2>P+6*C+i+a:=by linarith only[bad,e0]
   have hab:a<=2*o+1+i:=by linarith only[hah,hy',hh]
   have apply_core (dp dq:ℤ) (hpB:2*P>=2*sig+a-o-i+2*dp) (hqB:2*Q>=2*sig+o+i-a+2*dq)
     (hextra : (dp=1/\dq=1/\0<a) \/ (dp=0/\dq=1/\0<a/\2*o+i<=a) \/
               (dp=1/\dq=0/\a=0) \/ (dp=0/\dq=0/\a=0/\2*o+i<=a) \/
               (dp=0/\dq=0/\(a<=i-o%2\/2*o+i+o%2<=a))) : False :=
    uCDk (o/2) (o%2) (sig/2) (a/2) (a%2) ((P-o/2)/2) ((P-o/2)%2) ((Q-o/2)/2) ((Q-o/2)%2) C i dp dq
     hpar hpr hqr hcp hcq
     (by linarith only[hpB,hoq,hsig,haq,hPe]) (by linarith only[hqB,hoq,hsig,haq,hQe])
     (by linarith only[hbad',hoq,hsig,haq,hPe]) (by linarith only[ho,hoq]) (by linarith only[ha,haq])
     (by linarith only[hs,hsig]) (by linarith only[hp,hPe]) (by linarith only[hp',hPe])
     (by linarith only[hq,hQe]) (by linarith only[hab,hoq,haq])
     (by rw[<-hoq,<-haq]; exact hextra)
   by_cases xp:0< x
   ·by_cases ha0:0< a
    ·have hQ2:=extra ha0 xp
     by_cases hh0:0< h+i
     ·have hP2:=moreP hh0 xp
      exact apply_core 1 1 (by linarith only[hP2,e0]) (by linarith only[hQ2,e0]) (Or.inl ⟨rfl,rfl,ha0⟩)
     ·have hh1:2*o+i<=a:=by linarith only[hh,hh0,hah,hy]
      exact apply_core 0 1 (by linarith only[hP,e0]) (by linarith only[hQ2,e0]) (Or.inr (Or.inl ⟨rfl,rfl,ha0,hh1⟩))
    ·have ha1:a=0:=by linarith only[ha,ha0]
     by_cases hh0:0< h+i
     ·have hP2:=moreP hh0 xp
      exact apply_core 1 0 (by linarith only[hP2,e0]) (by linarith only[hQ,e0]) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ha1⟩)))
     ·have hh1:2*o+i<=a:=by linarith only[hh,hh0,hah,hy]
      exact apply_core 0 0 (by linarith only[hP,e0]) (by linarith only[hQ,e0]) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ha1,hh1⟩))))
   ·have hx0:x=0:=by linarith only[hx,xp]
    have lim:a<=i-o%2\/2*o+i+o%2<=a:=by
     obtain hpq|hpq:=le_total P Q
     · rw[min_eq_left hpq] at oddMin; left; linarith only[oddMin,ht,hP,e0,hx0,hoq]
     · rw[min_eq_right hpq] at oddMin; right; linarith only[oddMin,ht,hQ,e0,hx0,hoq]
    exact apply_core 0 0 (by linarith only[hP,e0]) (by linarith only[hQ,e0]) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,lim⟩))))
  dsimp only[sig,e] at core
  linarith only[core,hl,hk,allow.2]
 ·have hc:o/2<=C:=by clear * - hcp hp'; omega
  have ab:a<=2*o+1+i:=by omega
  clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab allow one
  have bound:loss<=k+4*i:=by clear * - hk hl hm deep; omega
  by_contra bad
  have exc:(i=0/\o=1/\a<=1)\/(b=1/\o=1/\a<=1)\/(i=1/\o= -1/\a=0):=by
   clear * - hp hp' hc bound ho ha bad site ab allow
   rcases site with h|h<;>omega
  rcases exc with ⟨i0,oo,aa⟩|⟨b1,oo,aa⟩|⟨i1,oo,aa⟩
  ·apply pos i0 oo aa
   all_goals clear * - i0 oo aa bad ha hm hk hl hp hc deep allow; omega
  ·have kk:k= -2/\loss=2:=by clear * - oo aa bad ha hm hk hl hp hc deep b1 allow site;omega
   have:=one b1 oo kk.1 kk.2
   omega
  ·apply neg oo aa
   all_goals clear * - i1 oo aa bad ha hm hk hl hp hc deep allow; omega
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
end
end ujB
end SubmissionBinaryLower
end ProximityPrize
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 1800000
structure AlphaCompanionOrderRows (o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e:ℤ):Prop where
 site:(e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1)
 parity37:0 < m->a+e-i < m->(a+e-i-m)%2=0
 leading:0<=a
 middle: -i<=h
 factor:a+h=2*o+y
 wronskian:θ=o+2*g
 plane:0<=m
 plane_upper:m<=2*θ
 determinant:2*((m+1)/2)-2*i<=k
 companion:loss<=max 0 (2*m-θ)+2*i
 source:y=0\/y=1
 second_source:z=0\/z=1
 denominator:0<=zd
 second_factor:o=2*d₂+z
 second_wronskian:Q=d₂+2*g₁
 polar:θ-m<(m+1)/2->θ-m-i-a=2*R
 polar_lower:min ((m+1)/2) (θ-m)-i<=a+2*R
 leading_odd:o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2<=Q
 quartic:piBound=max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
 fourth: -(piBound+1)<=4*T
 second_companion:0<Z ->
  Z<=max (-(zd+R)) (-(g₁+T))/\4*Z<=max (piBound-4*zd) (-z-4*T)
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
