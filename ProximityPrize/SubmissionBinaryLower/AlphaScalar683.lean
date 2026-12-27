import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false

set_option linter.all false

set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
theorem alpha_companion_exterior_zero (o g a h yy m k Q loss R T th ep pa g1 zz e2 Z Pi zd:ℤ)
  (h0:(a≥0))
  (h1:(h≥0))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m≥0))
  (h5:(ep=((m+1)/2)))
  (h6:(k≥((2*ep)-0)))
  (h7:(loss≤((max 0 ((2*m)-th))+0)))
  (h8:((zz=0)∨(zz=1)))
  (h9:(zd≥0))
  (h10:(o=((2*e2)+zz)))
  (h11:(Q=(e2+(2*g1))))
  (h12:(pa=(((max 0 (th-ep-a))+1)/2)))
  (h13:((ep>(th-m))→((th-m-0-a)=(2*R))))
  (h14:((a+(2*R))≥((min ep (th-m))-0)))
  (h15:(Q≥((o+g)-a-R-pa)))
  (h16:(g=g1))
  (h17:(yy=zz))
  (h18:(Pi=(max a (max (4*m) (((2*m)+a)-h)))))
  (h19:((4*T)≥(-(Pi+1))))
  (h20:((Z>0)→((Z≤(max (-(zd+R)) (-(g1+T))))∧((4*Z)≤(max (Pi-(4*zd)) (-(zz+(4*T))))))))
  :(((3*loss)+(18*Z))≤((18*k)+(4*a)+(6*e2)+0)):=by
 by_cases branch0:(ep>(th-m))
 ·have premise0:=h13 branch0
  clear h13
  by_cases branch1:(Z>0)
  ·obtain ⟨premise1_0,premise1_1⟩:=h20 branch1
   clear h20
   by_cases branch2:(0≤((2*m)-th))
   ·rw[max_eq_right branch2] at h7
    by_cases branch3:(0≤(th-ep-a))
    ·rw[max_eq_right branch3] at h12
     by_cases branch4:(ep≤(th-m))
     ·rw[min_eq_left branch4] at h14
      clear * - branch4 branch0
      omega
     ·rw[min_eq_right (le_of_not_ge branch4)] at h14
      by_cases branch5:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right branch5] at h18
       clear * - branch5 branch3 branch0 h1 h0
       omega
      ·rw[max_eq_left (le_of_not_ge branch5)] at h18
       by_cases branch6:(a≤(4*m))
       ·rw[max_eq_right branch6] at h18
        by_cases branch7:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch7] at premise1_0
         clear * - premise1_0 premise0 h19 h18 h17 h16 h15 h12 h11 h10 h8 h7 h6 h5 h3 h2 h1 h0
         have tB: -m≤ T:=by
          clear * - h18 h19
          omega
         have qB:m+ep-1≤2*e2+6*g:=by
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
           have cB:m+ep≤6*g:=by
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
     by_cases branch8:(ep≤(th-m))
     ·rw[min_eq_left branch8] at h14
      clear * - branch8 branch0
      omega
     ·rw[min_eq_right (le_of_not_ge branch8)] at h14
      by_cases branch9:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right branch9] at h18
       by_cases branch10:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right branch10] at h18
        by_cases branch11:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch11] at premise1_0
         by_cases branch12:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch12] at premise1_1
          clear * - premise1_1 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h12 h11 h10 h7 h6 h5 h3 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch12)] at premise1_1
          clear * - branch11 premise1_1 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h12 h11 h10 h7 h6 h5 h3 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch11)] at premise1_0
         by_cases branch13:((Pi-(4*zd))≤(-(zz+(4*T))))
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
       by_cases branch14:(a≤(4*m))
       ·rw[max_eq_right branch14] at h18
        by_cases branch15:((-(zd+R))≤(-(g1+T)))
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
   by_cases branch16:(0≤((2*m)-th))
   ·rw[max_eq_right branch16] at h7
    by_cases branch17:(0≤(th-ep-a))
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
   by_cases branch19:(0≤((2*m)-th))
   ·rw[max_eq_right branch19] at h7
    by_cases branch20:(0≤(th-ep-a))
    ·rw[max_eq_right branch20] at h12
     by_cases branch21:(ep≤(th-m))
     ·rw[min_eq_left branch21] at h14
      by_cases branch22:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right branch22] at h18
       by_cases branch23:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right branch23] at h18
        by_cases branch24:((-(zd+R))≤(-(g1+T)))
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
       by_cases branch25:(a≤(4*m))
       ·rw[max_eq_right branch25] at h18
        by_cases branch26:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch26] at premise18_0
         by_cases branch27:((Pi-(4*zd))≤(-(zz+(4*T))))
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
     by_cases branch28:(ep≤(th-m))
     ·rw[min_eq_left branch28] at h14
      by_cases branch29:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right branch29] at h18
       by_cases branch30:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right branch30] at h18
        by_cases branch31:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch31] at premise18_0
         by_cases branch32:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch32] at premise18_1
          clear * - premise18_1 branch18 branch0 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch32)] at premise18_1
          clear * - premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch31)] at premise18_0
         by_cases branch33:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch33] at premise18_1
          clear * - branch31 premise18_1 branch18 h19 h18 h17 h16 h15 h14 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch33)] at premise18_1
          clear * - premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge branch30)] at h18
        by_cases branch34:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch34] at premise18_0
         by_cases branch35:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch35] at premise18_1
          clear * - branch30 premise18_1 branch18 branch0 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch35)] at premise18_1
          clear * - premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch34)] at premise18_0
         by_cases branch36:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch36] at premise18_1
          clear * - branch30 premise18_1 premise18_0 branch18 branch0 h19 h18 h17 h16 h15 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch36)] at premise18_1
          clear * - branch30 premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge branch29)] at h18
       by_cases branch37:(a≤(4*m))
       ·rw[max_eq_right branch37] at h18
        by_cases branch38:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch38] at premise18_0
         by_cases branch39:((Pi-(4*zd))≤(-(zz+(4*T))))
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
        by_cases branch40:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch40] at premise18_0
         by_cases branch41:((Pi-(4*zd))≤(-(zz+(4*T))))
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
    by_cases branch42:(0≤(th-ep-a))
    ·rw[max_eq_right branch42] at h12
     by_cases branch43:(ep≤(th-m))
     ·rw[min_eq_left branch43] at h14
      by_cases branch44:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right branch44] at h18
       by_cases branch45:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right branch45] at h18
        by_cases branch46:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch46] at premise18_0
         clear * - branch42 branch19 premise18_0 h19 h18 h17 h16 h10 h7 h6 h5 h4 h3 h2 h1
         omega
        ·rw[max_eq_left (le_of_not_ge branch46)] at premise18_0
         by_cases branch47:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch47] at premise18_1
          clear * - premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch47)] at premise18_1
          clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge branch45)] at h18
        by_cases branch48:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch48] at premise18_0
         clear * - branch44 branch42 premise18_0 branch18 h19 h18 h17 h16 h10 h8 h7 h6 h5 h4 h3 h2
         omega
        ·rw[max_eq_left (le_of_not_ge branch48)] at premise18_0
         by_cases branch49:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch49] at premise18_1
          clear * - branch45 premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch49)] at premise18_1
          clear * - branch45 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge branch44)] at h18
       by_cases branch50:(a≤(4*m))
       ·rw[max_eq_right branch50] at h18
        by_cases branch51:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch51] at premise18_0
         by_cases branch52:((Pi-(4*zd))≤(-(zz+(4*T))))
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
        by_cases branch53:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch53] at premise18_0
         by_cases branch54:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch54] at premise18_1
          clear * - branch50 branch44 premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch54)] at premise18_1
          clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch53)] at premise18_0
         by_cases branch55:((Pi-(4*zd))≤(-(zz+(4*T))))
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
     by_cases branch56:(ep≤(th-m))
     ·rw[min_eq_left branch56] at h14
      by_cases branch57:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right branch57] at h18
       by_cases branch58:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right branch58] at h18
        by_cases branch59:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch59] at premise18_0
         by_cases branch60:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch60] at premise18_1
          clear * - premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge branch60)] at premise18_1
          clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge branch59)] at premise18_0
         by_cases branch61:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch61] at premise18_1
          clear * - premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2 h1 h0
          omega
         ·rw[max_eq_left (le_of_not_ge branch61)] at premise18_1
          clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge branch58)] at h18
        by_cases branch62:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch62] at premise18_0
         by_cases branch63:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch63] at premise18_1
          clear * - branch58 premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch63)] at premise18_1
          clear * - branch58 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge branch62)] at premise18_0
         by_cases branch64:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch64] at premise18_1
          clear * - branch62 branch58 branch42 premise18_1 branch18 h19 h18 h17 h16 h14 h10 h9 h7 h6 h5 h4 h3 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch64)] at premise18_1
          clear * - branch58 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge branch57)] at h18
       by_cases branch65:(a≤(4*m))
       ·rw[max_eq_right branch65] at h18
        by_cases branch66:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch66] at premise18_0
         by_cases branch67:((Pi-(4*zd))≤(-(zz+(4*T))))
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
        by_cases branch68:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right branch68] at premise18_0
         by_cases branch69:((Pi-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right branch69] at premise18_1
          clear * - branch57 branch42 branch19 premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge branch69)] at premise18_1
          clear * - branch57 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge branch68)] at premise18_0
         by_cases branch70:((Pi-(4*zd))≤(-(zz+(4*T))))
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
   by_cases branch71:(0≤((2*m)-th))
   ·rw[max_eq_right branch71] at h7
    clear * - branch18 branch0 h17 h10 h8 h7 h6 h5 h4 h2 h1 h0
    omega
   ·rw[max_eq_left (le_of_not_ge branch71)] at h7
    clear * - branch18 h17 h10 h8 h7 h6 h5 h4 h2 h1 h0
    omega
