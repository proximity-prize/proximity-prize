import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
set_option Elab.async false
set_option linter.all false
section _Merged_AlphaScalar681
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
theorem uBTY (o g a h yy m k P Q loss R T th ep pb pa g1 zz e2 wp Z Pi zd:ℤ)
  (h0:(a>=0))
  (h1:(h>=0))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m>=0))
  (h5:(m<=(2*th)))
  (h6:(ep=((m+1)/2)))
  (h7:(k>=((2*ep)-0)))
  (h8:(loss<=((max 0 ((2*m)-th))+0)))
  (h9:((yy=0)\/(yy=1)))
  (h10:((zz=0)\/(zz=1)))
  (h11:(zd>=0))
  (h12:(o=((2*e2)+zz)))
  (h13:(Q=(e2+(2*g1))))
  (h14:(pb=(((max 0 (th-ep-h-0))+1)/2)))
  (h15:(pa=(((max 0 (th-ep-a))+1)/2)))
  (h16:((ep>(th-m))->((th-m-0-a)=(2*R))))
  (h17:(Q>=((o+g)-a-R-pa)))
  (h18:(wp>=0))
  (h19:(P=(e2+(2*wp))))
  (h20:(P>=(g-0-R-pb)))
  (h21:(Pi=(max a (max ((4*m)-1) (((2*m)+a)-h)))))
  (h22:((4*T)>=(-(Pi+1))))
  (h23:((Z>0)->((Z<=(max (-(zd+R)) (-(g1+T))))/\((4*Z)<=(max (Pi-(4*zd)) (-(zz+(4*T))))))))
  :(((2*loss)+(2*Z))<=((4*k)+P+e2+0)):=by
 by_cases branch0:(ep>(th-m))
 .have premise0:=h16 branch0
  clear h16
  by_cases branch1:(Z>0)
  .obtain ⟨premise1_0,premise1_1⟩:=h23 branch1
   clear h23
   by_cases branch2:(0<=((2*m)-th))
   .rw[max_eq_right branch2] at h8
    by_cases branch3:(0<=(th-ep-h-0))
    .rw[max_eq_right branch3] at h14
     by_cases branch4:(0<=(th-ep-a))
     .rw[max_eq_right branch4] at h15
      by_cases branch5:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch5] at h21
       clear * - branch5 branch4 branch0 h1 h0
       omega
      .rw[max_eq_left (le_of_not_ge branch5)] at h21
       by_cases branch6:(a<=((4*m)-1))
       .rw[max_eq_right branch6] at h21
        by_cases branch7:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch7] at premise1_0
         clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1 h0
         omega
        .rw[max_eq_left (le_of_not_ge branch7)] at premise1_0
         clear * - branch4 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1 h0
         omega
       .rw[max_eq_left (le_of_not_ge branch6)] at h21
        clear * - branch6 branch4 branch3 branch0 h1
        omega
     .rw[max_eq_left (le_of_not_ge branch4)] at h15
      by_cases branch8:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch8] at h21
       by_cases branch9:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch9] at h21
        by_cases branch10:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch10] at premise1_0
         by_cases branch11:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch11] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch11)] at premise1_1
          clear * - branch10 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch10)] at premise1_0
         by_cases branch12:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch12] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch12)] at premise1_1
          clear * - branch3 premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch9)] at h21
        clear * - branch9 branch3 branch0 h1
        omega
      .rw[max_eq_left (le_of_not_ge branch8)] at h21
       by_cases branch13:(a<=((4*m)-1))
       .rw[max_eq_right branch13] at h21
        by_cases branch14:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch14] at premise1_0
         clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
         omega
        .rw[max_eq_left (le_of_not_ge branch14)] at premise1_0
         clear * - branch8 premise1_0 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
         omega
       .rw[max_eq_left (le_of_not_ge branch13)] at h21
        clear * - branch13 branch8 branch4 branch3 branch0
        omega
    .rw[max_eq_left (le_of_not_ge branch3)] at h14
     by_cases branch15:(0<=(th-ep-a))
     .rw[max_eq_right branch15] at h15
      by_cases branch16:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch16] at h21
       clear * - branch16 branch15 branch3 branch0 h0
       omega
      .rw[max_eq_left (le_of_not_ge branch16)] at h21
       by_cases branch17:(a<=((4*m)-1))
       .rw[max_eq_right branch17] at h21
        by_cases branch18:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch18] at premise1_0
         clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h0
         omega
        .rw[max_eq_left (le_of_not_ge branch18)] at premise1_0
         clear * - branch15 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h0
         omega
       .rw[max_eq_left (le_of_not_ge branch17)] at h21
        clear * - branch17 branch15 branch0 h0
        omega
     .rw[max_eq_left (le_of_not_ge branch15)] at h15
      by_cases branch19:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch19] at h21
       by_cases branch20:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch20] at h21
        by_cases branch21:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch21] at premise1_0
         by_cases branch22:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch22] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch22)] at premise1_1
          clear * - branch21 branch3 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
          omega
        .rw[max_eq_left (le_of_not_ge branch21)] at premise1_0
         by_cases branch23:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch23] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch23)] at premise1_1
          clear * - branch3 premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch20)] at h21
        by_cases branch24:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch24] at premise1_0
         by_cases branch25:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch25] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch25)] at premise1_1
          clear * - branch24 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
          omega
        .rw[max_eq_left (le_of_not_ge branch24)] at premise1_0
         by_cases branch26:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch26] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch26)] at premise1_1
          clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
      .rw[max_eq_left (le_of_not_ge branch19)] at h21
       by_cases branch27:(a<=((4*m)-1))
       .rw[max_eq_right branch27] at h21
        by_cases branch28:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch28] at premise1_0
         clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
         omega
        .rw[max_eq_left (le_of_not_ge branch28)] at premise1_0
         by_cases branch29:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch29] at premise1_1
          clear * - branch29 branch15 premise1_1 premise1_0 premise0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch29)] at premise1_1
          clear * - premise1_1 premise1_0 branch1 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch27)] at h21
        by_cases branch30:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch30] at premise1_0
         clear * - branch19 premise1_0 premise0 branch0 h22 h21 h19 h18 h17 h15 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2
         omega
        .rw[max_eq_left (le_of_not_ge branch30)] at premise1_0
         by_cases branch31:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch31] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch31)] at premise1_1
          clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
   .rw[max_eq_left (le_of_not_ge branch2)] at h8
    clear * - branch2 branch0 h6 h5
    omega
  .clear h23
   by_cases branch32:(0<=((2*m)-th))
   .rw[max_eq_right branch32] at h8
    clear * - branch1 branch0 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1 h0
    omega
   .rw[max_eq_left (le_of_not_ge branch32)] at h8
    clear * - branch32 branch0 h6 h5
    omega
 .clear h16
  by_cases branch33:(Z>0)
  .obtain ⟨premise33_0,premise33_1⟩:=h23 branch33
   clear h23
   by_cases branch34:(0<=((2*m)-th))
   .rw[max_eq_right branch34] at h8
    by_cases branch35:(0<=(th-ep-h-0))
    .rw[max_eq_right branch35] at h14
     by_cases branch36:(0<=(th-ep-a))
     .rw[max_eq_right branch36] at h15
      by_cases branch37:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch37] at h21
       by_cases branch38:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch38] at h21
        by_cases branch39:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch39] at premise33_0
         by_cases branch40:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch40] at premise33_1
          clear * - branch36 premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch40)] at premise33_1
          clear * - branch36 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch39)] at premise33_0
         by_cases branch41:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch41] at premise33_1
          clear * - branch36 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch41)] at premise33_1
          clear * - branch36 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1 h0
          omega
       .rw[max_eq_left (le_of_not_ge branch38)] at h21
        clear * - branch38 branch35 branch34 h6 h4
        omega
      .rw[max_eq_left (le_of_not_ge branch37)] at h21
       by_cases branch42:(a<=((4*m)-1))
       .rw[max_eq_right branch42] at h21
        by_cases branch43:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch43] at premise33_0
         by_cases branch44:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch44] at premise33_1
          clear * - premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch44)] at premise33_1
          clear * - premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch43)] at premise33_0
         by_cases branch45:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch45] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch45)] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch42)] at h21
        clear * - branch42 branch37 branch35 branch34 h6 h0
        omega
     .rw[max_eq_left (le_of_not_ge branch36)] at h15
      by_cases branch46:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch46] at h21
       by_cases branch47:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch47] at h21
        by_cases branch48:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch48] at premise33_0
         by_cases branch49:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch49] at premise33_1
          clear * - premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch49)] at premise33_1
          clear * - premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch48)] at premise33_0
         by_cases branch50:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch50] at premise33_1
          clear * - premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch50)] at premise33_1
          clear * - premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch47)] at h21
        clear * - branch47 branch35 branch34 h6 h4
        omega
      .rw[max_eq_left (le_of_not_ge branch46)] at h21
       by_cases branch51:(a<=((4*m)-1))
       .rw[max_eq_right branch51] at h21
        by_cases branch52:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch52] at premise33_0
         by_cases branch53:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch53] at premise33_1
          clear * - branch46 branch36 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch53)] at premise33_1
          clear * - branch46 branch36 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch52)] at premise33_0
         by_cases branch54:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch54] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch54)] at premise33_1
          clear * - branch46 branch36 branch35 premise33_1 premise33_0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch51)] at h21
        clear * - branch51 branch46 branch36 branch35 branch34 h6
        omega
    .rw[max_eq_left (le_of_not_ge branch35)] at h14
     by_cases branch55:(0<=(th-ep-a))
     .rw[max_eq_right branch55] at h15
      by_cases branch56:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch56] at h21
       by_cases branch57:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch57] at h21
        clear * - branch57 branch56 branch55 branch35 branch0
        omega
       .rw[max_eq_left (le_of_not_ge branch57)] at h21
        by_cases branch58:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch58] at premise33_0
         by_cases branch59:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch59] at premise33_1
          clear * - branch56 branch55 branch35 branch34 premise33_1 branch33 h22 h21 h10 h6
          omega
         .rw[max_eq_left (le_of_not_ge branch59)] at premise33_1
          clear * - branch56 branch55 branch35 branch34 premise33_1 branch33 h21 h11 h6
          omega
        .rw[max_eq_left (le_of_not_ge branch58)] at premise33_0
         by_cases branch60:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch60] at premise33_1
          clear * - branch55 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch60)] at premise33_1
          clear * - branch56 branch55 branch35 branch34 premise33_1 branch33 h21 h11 h6
          omega
      .rw[max_eq_left (le_of_not_ge branch56)] at h21
       by_cases branch61:(a<=((4*m)-1))
       .rw[max_eq_right branch61] at h21
        by_cases branch62:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch62] at premise33_0
         by_cases branch63:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch63] at premise33_1
          clear * - branch35 premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch63)] at premise33_1
          clear * - branch35 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch62)] at premise33_0
         by_cases branch64:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch64] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch64)] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch61)] at h21
        by_cases branch65:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch65] at premise33_0
         by_cases branch66:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch66] at premise33_1
          clear * - branch61 branch55 branch34 premise33_1 branch33 h22 h21 h10 h6
          omega
         .rw[max_eq_left (le_of_not_ge branch66)] at premise33_1
          clear * - branch61 branch55 branch34 premise33_1 branch33 h21 h11 h6
          omega
        .rw[max_eq_left (le_of_not_ge branch65)] at premise33_0
         by_cases branch67:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch67] at premise33_1
          clear * - branch55 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch67)] at premise33_1
          clear * - branch61 branch55 branch34 premise33_1 branch33 h21 h11 h6
          omega
     .rw[max_eq_left (le_of_not_ge branch55)] at h15
      by_cases branch68:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch68] at h21
       by_cases branch69:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch69] at h21
        by_cases branch70:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch70] at premise33_0
         by_cases branch71:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch71] at premise33_1
          clear * - branch69 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch71)] at premise33_1
          clear * - branch69 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch70)] at premise33_0
         by_cases branch72:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch72] at premise33_1
          clear * - branch69 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch72)] at premise33_1
          clear * - branch69 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
       .rw[max_eq_left (le_of_not_ge branch69)] at h21
        by_cases branch73:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch73] at premise33_0
         by_cases branch74:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch74] at premise33_1
          clear * - branch69 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch74)] at premise33_1
          clear * - branch35 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch73)] at premise33_0
         by_cases branch75:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch75] at premise33_1
          clear * - branch69 branch34 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch75)] at premise33_1
          clear * - branch35 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
      .rw[max_eq_left (le_of_not_ge branch68)] at h21
       by_cases branch76:(a<=((4*m)-1))
       .rw[max_eq_right branch76] at h21
        by_cases branch77:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch77] at premise33_0
         by_cases branch78:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch78] at premise33_1
          clear * - premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch78)] at premise33_1
          clear * - branch55 branch35 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch77)] at premise33_0
         by_cases branch79:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch79] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch79)] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch76)] at h21
        by_cases branch80:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch80] at premise33_0
         by_cases branch81:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch81] at premise33_1
          clear * - branch68 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h5 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch81)] at premise33_1
          clear * - branch68 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch80)] at premise33_0
         by_cases branch82:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch82] at premise33_1
          clear * - branch68 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h5 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch82)] at premise33_1
          clear * - branch68 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2
          omega
   .rw[max_eq_left (le_of_not_ge branch34)] at h8
    by_cases branch83:(0<=(th-ep-h-0))
    .rw[max_eq_right branch83] at h14
     by_cases branch84:(0<=(th-ep-a))
     .rw[max_eq_right branch84] at h15
      by_cases branch85:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch85] at h21
       by_cases branch86:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch86] at h21
        by_cases branch87:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch87] at premise33_0
         by_cases branch88:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch88] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch88)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch87)] at premise33_0
         by_cases branch89:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch89] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch89)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch86)] at h21
        by_cases branch90:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch90] at premise33_0
         by_cases branch91:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch91] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch91)] at premise33_1
          clear * - branch86 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch90)] at premise33_0
         by_cases branch92:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch92] at premise33_1
          clear * - branch86 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch92)] at premise33_1
          clear * - branch86 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
      .rw[max_eq_left (le_of_not_ge branch85)] at h21
       by_cases branch93:(a<=((4*m)-1))
       .rw[max_eq_right branch93] at h21
        by_cases branch94:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch94] at premise33_0
         by_cases branch95:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch95] at premise33_1
          clear * - branch85 premise33_1 branch33 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch95)] at premise33_1
          clear * - premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch94)] at premise33_0
         by_cases branch96:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch96] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch96)] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch93)] at h21
        by_cases branch97:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch97] at premise33_0
         by_cases branch98:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch98] at premise33_1
          clear * - branch85 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch98)] at premise33_1
          clear * - branch85 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch97)] at premise33_0
         by_cases branch99:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch99] at premise33_1
          clear * - branch85 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch99)] at premise33_1
          clear * - branch85 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
          omega
     .rw[max_eq_left (le_of_not_ge branch84)] at h15
      by_cases branch100:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch100] at h21
       by_cases branch101:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch101] at h21
        by_cases branch102:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch102] at premise33_0
         by_cases branch103:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch103] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch103)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch102)] at premise33_0
         by_cases branch104:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch104] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch104)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch101)] at h21
        by_cases branch105:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch105] at premise33_0
         by_cases branch106:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch106] at premise33_1
          clear * - branch101 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch106)] at premise33_1
          clear * - branch101 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch105)] at premise33_0
         by_cases branch107:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch107] at premise33_1
          clear * - branch101 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch107)] at premise33_1
          clear * - branch101 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
      .rw[max_eq_left (le_of_not_ge branch100)] at h21
       by_cases branch108:(a<=((4*m)-1))
       .rw[max_eq_right branch108] at h21
        by_cases branch109:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch109] at premise33_0
         by_cases branch110:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch110] at premise33_1
          clear * - branch100 branch84 branch83 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch110)] at premise33_1
          clear * - branch100 branch84 branch83 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch109)] at premise33_0
         by_cases branch111:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch111] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch111)] at premise33_1
          clear * - branch100 branch84 branch83 branch34 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch108)] at h21
        by_cases branch112:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch112] at premise33_0
         by_cases branch113:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch113] at premise33_1
          clear * - branch100 branch84 branch83 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch113)] at premise33_1
          clear * - branch108 branch100 branch84 branch83 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch112)] at premise33_0
         by_cases branch114:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch114] at premise33_1
          clear * - branch100 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch114)] at premise33_1
          clear * - branch108 branch100 branch84 branch83 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
    .rw[max_eq_left (le_of_not_ge branch83)] at h14
     by_cases branch115:(0<=(th-ep-a))
     .rw[max_eq_right branch115] at h15
      by_cases branch116:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch116] at h21
       by_cases branch117:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch117] at h21
        clear * - branch117 branch116 branch115 branch83 branch34 h6
        omega
       .rw[max_eq_left (le_of_not_ge branch117)] at h21
        by_cases branch118:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch118] at premise33_0
         by_cases branch119:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch119] at premise33_1
          clear * - branch115 branch83 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch119)] at premise33_1
          clear * - branch115 branch83 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch118)] at premise33_0
         by_cases branch120:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch120] at premise33_1
          clear * - branch115 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch120)] at premise33_1
          clear * - branch115 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
          omega
      .rw[max_eq_left (le_of_not_ge branch116)] at h21
       by_cases branch121:(a<=((4*m)-1))
       .rw[max_eq_right branch121] at h21
        by_cases branch122:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch122] at premise33_0
         by_cases branch123:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch123] at premise33_1
          clear * - branch121 branch83 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch123)] at premise33_1
          clear * - branch83 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch122)] at premise33_0
         by_cases branch124:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch124] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch124)] at premise33_1
          clear * - branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch121)] at h21
        by_cases branch125:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch125] at premise33_0
         by_cases branch126:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch126] at premise33_1
          clear * - branch116 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch126)] at premise33_1
          clear * - branch116 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch125)] at premise33_0
         by_cases branch127:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch127] at premise33_1
          clear * - branch115 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch127)] at premise33_1
          clear * - branch115 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
          omega
     .rw[max_eq_left (le_of_not_ge branch115)] at h15
      by_cases branch128:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right branch128] at h21
       by_cases branch129:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch129] at h21
        by_cases branch130:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch130] at premise33_0
         by_cases branch131:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch131] at premise33_1
          clear * - branch129 branch83 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch131)] at premise33_1
          clear * - branch129 branch83 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch130)] at premise33_0
         by_cases branch132:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch132] at premise33_1
          clear * - branch129 branch83 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch132)] at premise33_1
          clear * - branch129 branch83 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
       .rw[max_eq_left (le_of_not_ge branch129)] at h21
        by_cases branch133:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch133] at premise33_0
         by_cases branch134:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch134] at premise33_1
          clear * - branch83 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch134)] at premise33_1
          clear * - branch83 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch133)] at premise33_0
         by_cases branch135:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch135] at premise33_1
          clear * - branch83 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch135)] at premise33_1
          clear * - branch83 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
      .rw[max_eq_left (le_of_not_ge branch128)] at h21
       by_cases branch136:(a<=((4*m)-1))
       .rw[max_eq_right branch136] at h21
        by_cases branch137:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch137] at premise33_0
         by_cases branch138:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch138] at premise33_1
          clear * - branch136 branch128 branch115 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch138)] at premise33_1
          clear * - branch115 branch83 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch137)] at premise33_0
         by_cases branch139:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch139] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch139)] at premise33_1
          clear * - branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch136)] at h21
        by_cases branch140:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch140] at premise33_0
         by_cases branch141:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch141] at premise33_1
          clear * - branch128 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch141)] at premise33_1
          clear * - branch128 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch140)] at premise33_0
         by_cases branch142:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch142] at premise33_1
          clear * - branch128 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch142)] at premise33_1
          clear * - branch128 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
  .clear h23
   by_cases branch143:(0<=((2*m)-th))
   .rw[max_eq_right branch143] at h8
    clear * - branch143 branch33 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1 h0
    omega
   .rw[max_eq_left (le_of_not_ge branch143)] at h8
    clear * - branch33 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1 h0
    omega
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end _Merged_AlphaScalar681
section _Merged_AlphaScalar680
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
theorem uBTW (o g a h yy m k P Q loss R T th ep pb pa g1 zz e2 wp Z Pi zd:ℤ)
  (h0:(a>=0))
  (h1:(h>=0))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m>=0))
  (h5:(m<=(2*th)))
  (h6:(ep=((m+1)/2)))
  (h7:(k>=((2*ep)-0)))
  (h8:(loss<=((max 0 ((2*m)-th))+0)))
  (h9:((yy=0)\/(yy=1)))
  (h10:((zz=0)\/(zz=1)))
  (h11:(zd>=0))
  (h12:(o=((2*e2)+zz)))
  (h13:(Q=(e2+(2*g1))))
  (h14:(pb=(((max 0 (th-ep-h-0))+1)/2)))
  (h15:(pa=(((max 0 (th-ep-a))+1)/2)))
  (h16:((ep>(th-m))->((th-m-0-a)=(2*R))))
  (h17:(Q>=((o+g)-a-R-pa)))
  (h18:(wp>=0))
  (h19:(P=(e2+(2*wp))))
  (h20:(P>=(g-0-R-pb)))
  (h21:(Pi=(max a (max (4*m) (((2*m)+a)-h)))))
  (h22:((4*T)>=(-(Pi+1))))
  (h23:((Z>0)->((Z<=(max (-(zd+R)) (-(g1+T))))/\((4*Z)<=(max (Pi-(4*zd)) (-(zz+(4*T))))))))
  :(((2*loss)+(2*Z))<=((4*k)+P+e2+0)):=by
 by_cases branch0:(ep>(th-m))
 .have premise0:=h16 branch0
  clear h16
  by_cases branch1:(Z>0)
  .obtain ⟨premise1_0,premise1_1⟩:=h23 branch1
   clear h23
   by_cases branch2:(0<=((2*m)-th))
   .rw[max_eq_right branch2] at h8
    by_cases branch3:(0<=(th-ep-h-0))
    .rw[max_eq_right branch3] at h14
     by_cases branch4:(0<=(th-ep-a))
     .rw[max_eq_right branch4] at h15
      by_cases branch5:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch5] at h21
       clear * - branch5 branch4 branch0 h1 h0
       omega
      .rw[max_eq_left (le_of_not_ge branch5)] at h21
       by_cases branch6:(a<=(4*m))
       .rw[max_eq_right branch6] at h21
        by_cases branch7:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch7] at premise1_0
         clear * - branch3 premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h3 h1 h0
         omega
        .rw[max_eq_left (le_of_not_ge branch7)] at premise1_0
         clear * - branch4 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1 h0
         omega
       .rw[max_eq_left (le_of_not_ge branch6)] at h21
        clear * - branch6 branch4 branch3 branch0 h1
        omega
     .rw[max_eq_left (le_of_not_ge branch4)] at h15
      by_cases branch8:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch8] at h21
       by_cases branch9:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch9] at h21
        by_cases branch10:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch10] at premise1_0
         by_cases branch11:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch11] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch11)] at premise1_1
          clear * - branch10 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch10)] at premise1_0
         by_cases branch12:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch12] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch12)] at premise1_1
          clear * - branch3 premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch9)] at h21
        clear * - branch9 branch3 branch0 h1
        omega
      .rw[max_eq_left (le_of_not_ge branch8)] at h21
       by_cases branch13:(a<=(4*m))
       .rw[max_eq_right branch13] at h21
        by_cases branch14:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch14] at premise1_0
         clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
         omega
        .rw[max_eq_left (le_of_not_ge branch14)] at premise1_0
         clear * - branch8 premise1_0 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
         omega
       .rw[max_eq_left (le_of_not_ge branch13)] at h21
        clear * - branch13 branch8 branch3 branch0 h1
        omega
    .rw[max_eq_left (le_of_not_ge branch3)] at h14
     by_cases branch15:(0<=(th-ep-a))
     .rw[max_eq_right branch15] at h15
      by_cases branch16:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch16] at h21
       clear * - branch16 branch15 branch3 branch0 h0
       omega
      .rw[max_eq_left (le_of_not_ge branch16)] at h21
       by_cases branch17:(a<=(4*m))
       .rw[max_eq_right branch17] at h21
        by_cases branch18:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch18] at premise1_0
         clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h0
         omega
        .rw[max_eq_left (le_of_not_ge branch18)] at premise1_0
         clear * - branch15 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h0
         omega
       .rw[max_eq_left (le_of_not_ge branch17)] at h21
        clear * - branch17 branch15 branch0 h0
        omega
     .rw[max_eq_left (le_of_not_ge branch15)] at h15
      by_cases branch19:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch19] at h21
       by_cases branch20:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch20] at h21
        by_cases branch21:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch21] at premise1_0
         by_cases branch22:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch22] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch22)] at premise1_1
          clear * - branch21 branch3 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
          omega
        .rw[max_eq_left (le_of_not_ge branch21)] at premise1_0
         by_cases branch23:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch23] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch23)] at premise1_1
          clear * - branch3 premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch20)] at h21
        by_cases branch24:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch24] at premise1_0
         by_cases branch25:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch25] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch25)] at premise1_1
          clear * - branch24 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
          omega
        .rw[max_eq_left (le_of_not_ge branch24)] at premise1_0
         by_cases branch26:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch26] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch26)] at premise1_1
          clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
      .rw[max_eq_left (le_of_not_ge branch19)] at h21
       by_cases branch27:(a<=(4*m))
       .rw[max_eq_right branch27] at h21
        by_cases branch28:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch28] at premise1_0
         clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
         omega
        .rw[max_eq_left (le_of_not_ge branch28)] at premise1_0
         by_cases branch29:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch29] at premise1_1
          clear * - branch29 branch15 premise1_1 premise1_0 premise0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch29)] at premise1_1
          clear * - premise1_1 premise1_0 branch1 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch27)] at h21
        by_cases branch30:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch30] at premise1_0
         clear * - branch19 premise1_0 premise0 branch0 h22 h21 h19 h18 h17 h15 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2
         omega
        .rw[max_eq_left (le_of_not_ge branch30)] at premise1_0
         by_cases branch31:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch31] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch31)] at premise1_1
          clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
   .rw[max_eq_left (le_of_not_ge branch2)] at h8
    clear * - branch2 branch0 h6 h5
    omega
  .clear h23
   by_cases branch32:(0<=((2*m)-th))
   .rw[max_eq_right branch32] at h8
    clear * - branch1 branch0 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1 h0
    omega
   .rw[max_eq_left (le_of_not_ge branch32)] at h8
    clear * - branch32 branch0 h6 h5
    omega
 .clear h16
  by_cases branch33:(Z>0)
  .obtain ⟨premise33_0,premise33_1⟩:=h23 branch33
   clear h23
   by_cases branch34:(0<=((2*m)-th))
   .rw[max_eq_right branch34] at h8
    by_cases branch35:(0<=(th-ep-h-0))
    .rw[max_eq_right branch35] at h14
     by_cases branch36:(0<=(th-ep-a))
     .rw[max_eq_right branch36] at h15
      by_cases branch37:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch37] at h21
       by_cases branch38:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch38] at h21
        by_cases branch39:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch39] at premise33_0
         by_cases branch40:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch40] at premise33_1
          clear * - branch37 branch36 branch34 premise33_1 branch33 h22 h21 h10 h6 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch40)] at premise33_1
          clear * - branch37 branch36 branch34 premise33_1 branch33 h21 h11 h6 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch39)] at premise33_0
         by_cases branch41:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch41] at premise33_1
          clear * - branch36 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch41)] at premise33_1
          clear * - branch37 branch36 branch34 premise33_1 branch33 h21 h11 h6 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch38)] at h21
        clear * - branch38 branch35 branch34 h6 h4
        omega
      .rw[max_eq_left (le_of_not_ge branch37)] at h21
       by_cases branch42:(a<=(4*m))
       .rw[max_eq_right branch42] at h21
        by_cases branch43:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch43] at premise33_0
         by_cases branch44:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch44] at premise33_1
          clear * - premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch44)] at premise33_1
          clear * - premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch43)] at premise33_0
         by_cases branch45:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch45] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch45)] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch42)] at h21
        clear * - branch42 branch37 branch35 branch34 h6 h0
        omega
     .rw[max_eq_left (le_of_not_ge branch36)] at h15
      by_cases branch46:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch46] at h21
       by_cases branch47:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch47] at h21
        by_cases branch48:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch48] at premise33_0
         by_cases branch49:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch49] at premise33_1
          clear * - premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch49)] at premise33_1
          clear * - premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch48)] at premise33_0
         by_cases branch50:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch50] at premise33_1
          clear * - premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch50)] at premise33_1
          clear * - premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch47)] at h21
        clear * - branch47 branch35 branch34 h6 h4
        omega
      .rw[max_eq_left (le_of_not_ge branch46)] at h21
       by_cases branch51:(a<=(4*m))
       .rw[max_eq_right branch51] at h21
        by_cases branch52:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch52] at premise33_0
         by_cases branch53:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch53] at premise33_1
          clear * - branch46 branch36 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch53)] at premise33_1
          clear * - branch46 branch36 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch52)] at premise33_0
         by_cases branch54:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch54] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch54)] at premise33_1
          clear * - branch46 branch36 premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch51)] at h21
        clear * - branch51 branch46 branch36 branch35 branch34 h6
        omega
    .rw[max_eq_left (le_of_not_ge branch35)] at h14
     by_cases branch55:(0<=(th-ep-a))
     .rw[max_eq_right branch55] at h15
      by_cases branch56:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch56] at h21
       clear * - branch56 branch55 branch35 h4
       omega
      .rw[max_eq_left (le_of_not_ge branch56)] at h21
       by_cases branch57:(a<=(4*m))
       .rw[max_eq_right branch57] at h21
        by_cases branch58:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch58] at premise33_0
         by_cases branch59:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch59] at premise33_1
          clear * - branch35 premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch59)] at premise33_1
          clear * - branch35 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch58)] at premise33_0
         by_cases branch60:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch60] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch60)] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch57)] at h21
        clear * - branch57 branch55 branch34 h6 h4
        omega
     .rw[max_eq_left (le_of_not_ge branch55)] at h15
      by_cases branch61:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch61] at h21
       by_cases branch62:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch62] at h21
        by_cases branch63:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch63] at premise33_0
         by_cases branch64:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch64] at premise33_1
          clear * - branch62 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch64)] at premise33_1
          clear * - branch62 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch63)] at premise33_0
         by_cases branch65:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch65] at premise33_1
          clear * - branch62 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch65)] at premise33_1
          clear * - branch62 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
       .rw[max_eq_left (le_of_not_ge branch62)] at h21
        by_cases branch66:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch66] at premise33_0
         by_cases branch67:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch67] at premise33_1
          clear * - branch62 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch67)] at premise33_1
          clear * - branch35 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch66)] at premise33_0
         by_cases branch68:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch68] at premise33_1
          clear * - branch62 branch34 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch68)] at premise33_1
          clear * - branch35 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h4 h2
          omega
      .rw[max_eq_left (le_of_not_ge branch61)] at h21
       by_cases branch69:(a<=(4*m))
       .rw[max_eq_right branch69] at h21
        by_cases branch70:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch70] at premise33_0
         by_cases branch71:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch71] at premise33_1
          clear * - premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch71)] at premise33_1
          clear * - branch55 branch35 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch70)] at premise33_0
         by_cases branch72:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch72] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch72)] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch69)] at h21
        by_cases branch73:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch73] at premise33_0
         by_cases branch74:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch74] at premise33_1
          clear * - branch61 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h5 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch74)] at premise33_1
          clear * - branch61 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch73)] at premise33_0
         by_cases branch75:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch75] at premise33_1
          clear * - branch61 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h5 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch75)] at premise33_1
          clear * - branch61 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2
          omega
   .rw[max_eq_left (le_of_not_ge branch34)] at h8
    by_cases branch76:(0<=(th-ep-h-0))
    .rw[max_eq_right branch76] at h14
     by_cases branch77:(0<=(th-ep-a))
     .rw[max_eq_right branch77] at h15
      by_cases branch78:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch78] at h21
       by_cases branch79:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch79] at h21
        by_cases branch80:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch80] at premise33_0
         by_cases branch81:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch81] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch81)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch80)] at premise33_0
         by_cases branch82:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch82] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch82)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch79)] at h21
        by_cases branch83:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch83] at premise33_0
         by_cases branch84:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch84] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch84)] at premise33_1
          clear * - branch79 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch83)] at premise33_0
         by_cases branch85:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch85] at premise33_1
          clear * - branch79 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch85)] at premise33_1
          clear * - branch79 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
      .rw[max_eq_left (le_of_not_ge branch78)] at h21
       by_cases branch86:(a<=(4*m))
       .rw[max_eq_right branch86] at h21
        by_cases branch87:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch87] at premise33_0
         by_cases branch88:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch88] at premise33_1
          clear * - premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2 h1 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch88)] at premise33_1
          clear * - premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch87)] at premise33_0
         by_cases branch89:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch89] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch89)] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch86)] at h21
        by_cases branch90:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch90] at premise33_0
         by_cases branch91:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch91] at premise33_1
          clear * - branch78 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch91)] at premise33_1
          clear * - branch78 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch90)] at premise33_0
         by_cases branch92:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch92] at premise33_1
          clear * - branch78 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch92)] at premise33_1
          clear * - branch78 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
          omega
     .rw[max_eq_left (le_of_not_ge branch77)] at h15
      by_cases branch93:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch93] at h21
       by_cases branch94:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch94] at h21
        by_cases branch95:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch95] at premise33_0
         by_cases branch96:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch96] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch96)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch95)] at premise33_0
         by_cases branch97:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch97] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch97)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch94)] at h21
        by_cases branch98:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch98] at premise33_0
         by_cases branch99:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch99] at premise33_1
          clear * - branch94 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch99)] at premise33_1
          clear * - branch94 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch98)] at premise33_0
         by_cases branch100:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch100] at premise33_1
          clear * - branch94 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch100)] at premise33_1
          clear * - branch94 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
      .rw[max_eq_left (le_of_not_ge branch93)] at h21
       by_cases branch101:(a<=(4*m))
       .rw[max_eq_right branch101] at h21
        by_cases branch102:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch102] at premise33_0
         by_cases branch103:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch103] at premise33_1
          clear * - branch93 branch77 branch76 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch103)] at premise33_1
          clear * - branch93 branch77 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch102)] at premise33_0
         by_cases branch104:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch104] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch104)] at premise33_1
          clear * - branch93 branch77 branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch101)] at h21
        by_cases branch105:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch105] at premise33_0
         by_cases branch106:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch106] at premise33_1
          clear * - branch93 branch77 branch76 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch106)] at premise33_1
          clear * - branch101 branch93 branch77 branch76 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch105)] at premise33_0
         by_cases branch107:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch107] at premise33_1
          clear * - branch93 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch107)] at premise33_1
          clear * - branch101 branch93 branch77 branch76 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
    .rw[max_eq_left (le_of_not_ge branch76)] at h14
     by_cases branch108:(0<=(th-ep-a))
     .rw[max_eq_right branch108] at h15
      by_cases branch109:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch109] at h21
       clear * - branch109 branch108 branch76 h4
       omega
      .rw[max_eq_left (le_of_not_ge branch109)] at h21
       by_cases branch110:(a<=(4*m))
       .rw[max_eq_right branch110] at h21
        by_cases branch111:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch111] at premise33_0
         by_cases branch112:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch112] at premise33_1
          clear * - branch76 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch112)] at premise33_1
          clear * - branch76 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch111)] at premise33_0
         by_cases branch113:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch113] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch113)] at premise33_1
          clear * - branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch110)] at h21
        by_cases branch114:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch114] at premise33_0
         by_cases branch115:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch115] at premise33_1
          clear * - branch108 branch76 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch115)] at premise33_1
          clear * - branch108 branch76 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch114)] at premise33_0
         by_cases branch116:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch116] at premise33_1
          clear * - branch108 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch116)] at premise33_1
          clear * - branch108 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
          omega
     .rw[max_eq_left (le_of_not_ge branch108)] at h15
      by_cases branch117:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right branch117] at h21
       by_cases branch118:(a<=(((2*m)+a)-h))
       .rw[max_eq_right branch118] at h21
        by_cases branch119:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch119] at premise33_0
         by_cases branch120:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch120] at premise33_1
          clear * - branch118 branch76 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch120)] at premise33_1
          clear * - branch118 branch76 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch119)] at premise33_0
         by_cases branch121:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch121] at premise33_1
          clear * - branch118 branch76 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch121)] at premise33_1
          clear * - branch118 branch76 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
       .rw[max_eq_left (le_of_not_ge branch118)] at h21
        by_cases branch122:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch122] at premise33_0
         by_cases branch123:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch123] at premise33_1
          clear * - branch76 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch123)] at premise33_1
          clear * - branch76 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch122)] at premise33_0
         by_cases branch124:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch124] at premise33_1
          clear * - branch76 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch124)] at premise33_1
          clear * - branch76 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
      .rw[max_eq_left (le_of_not_ge branch117)] at h21
       by_cases branch125:(a<=(4*m))
       .rw[max_eq_right branch125] at h21
        by_cases branch126:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch126] at premise33_0
         by_cases branch127:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch127] at premise33_1
          clear * - branch125 branch108 branch76 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch127)] at premise33_1
          clear * - branch108 branch76 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch126)] at premise33_0
         by_cases branch128:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch128] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch128)] at premise33_1
          clear * - branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch125)] at h21
        by_cases branch129:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch129] at premise33_0
         by_cases branch130:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch130] at premise33_1
          clear * - branch117 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch130)] at premise33_1
          clear * - branch117 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch129)] at premise33_0
         by_cases branch131:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch131] at premise33_1
          clear * - branch117 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch131)] at premise33_1
          clear * - branch117 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
  .clear h23
   by_cases branch132:(0<=((2*m)-th))
   .rw[max_eq_right branch132] at h8
    clear * - branch132 branch33 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1 h0
    omega
   .rw[max_eq_left (le_of_not_ge branch132)] at h8
    clear * - branch33 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1 h0
    omega
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end _Merged_AlphaScalar680
section _Merged_AlphaScalar682
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
theorem uBTa (o g a h yy m k P Q loss R T th ep pb pa g1 zz e2 wp Z Pi zd:ℤ)
  (h0:(a>=0))
  (h1:(h >= -1))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m>=0))
  (h5:(m<=(2*th)))
  (h6:(ep=((m+1)/2)))
  (h7:(k>=((2*ep)-2)))
  (h8:(loss<=((max 0 ((2*m)-th))+2)))
  (h9:((yy=0)\/(yy=1)))
  (h10:((zz=0)\/(zz=1)))
  (h11:(zd>=0))
  (h12:(o=((2*e2)+zz)))
  (h13:(Q=(e2+(2*g1))))
  (h14:(pb=(((max 0 (th-ep-h-1))+1)/2)))
  (h15:(pa=(((max 0 (th-ep-a))+1)/2)))
  (h16:((ep>(th-m))->((th-m-1-a)=(2*R))))
  (h17:(Q>=((o+g)-a-R-pa)))
  (h18:(wp>=0))
  (h19:(P=(e2+(2*wp))))
  (h20:(P>=(g-1-R-pb)))
  (h21:(Pi=(max (a+3) (max ((4*m)+3) (((2*m)+a+2)-h)))))
  (h22:((4*T)>=(-(Pi+1))))
  (h23:((Z>0)->((Z<=(max (-(zd+R)) (-(g1+T))))/\((4*Z)<=(max (Pi-(4*zd)) (-(zz+(4*T))))))))
  :(((2*loss)+(2*Z))<=((4*k)+P+e2+14)):=by
 by_cases branch0:(ep>(th-m))
 .have premise0:=h16 branch0
  clear h16
  by_cases branch1:(Z>0)
  .obtain ⟨premise1_0,premise1_1⟩:=h23 branch1
   clear h23
   by_cases branch2:(0<=((2*m)-th))
   .rw[max_eq_right branch2] at h8
    by_cases branch3:(0<=(th-ep-h-1))
    .rw[max_eq_right branch3] at h14
     by_cases branch4:(0<=(th-ep-a))
     .rw[max_eq_right branch4] at h15
      by_cases branch5:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch5] at h21
       clear * - branch5 branch4 branch0 h1 h0
       omega
      .rw[max_eq_left (le_of_not_ge branch5)] at h21
       by_cases branch6:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch6] at h21
        by_cases branch7:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch7] at premise1_0
         clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1 h0
         omega
        .rw[max_eq_left (le_of_not_ge branch7)] at premise1_0
         clear * - branch4 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1 h0
         omega
       .rw[max_eq_left (le_of_not_ge branch6)] at h21
        clear * - branch6 branch4 branch3 branch0 h1
        omega
     .rw[max_eq_left (le_of_not_ge branch4)] at h15
      by_cases branch8:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch8] at h21
       by_cases branch9:((a+3)<=(((2*m)+a+2)-h))
       .rw[max_eq_right branch9] at h21
        by_cases branch10:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch10] at premise1_0
         by_cases branch11:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch11] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch11)] at premise1_1
          clear * - branch10 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch10)] at premise1_0
         by_cases branch12:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch12] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch12)] at premise1_1
          clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch9)] at h21
        clear * - branch9 branch3 branch0 h1
        omega
      .rw[max_eq_left (le_of_not_ge branch8)] at h21
       by_cases branch13:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch13] at h21
        by_cases branch14:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch14] at premise1_0
         clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
         omega
        .rw[max_eq_left (le_of_not_ge branch14)] at premise1_0
         clear * - branch8 premise1_0 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
         omega
       .rw[max_eq_left (le_of_not_ge branch13)] at h21
        clear * - branch13 branch8 branch3 branch0 h1
        omega
    .rw[max_eq_left (le_of_not_ge branch3)] at h14
     by_cases branch15:(0<=(th-ep-a))
     .rw[max_eq_right branch15] at h15
      by_cases branch16:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch16] at h21
       clear * - branch16 branch15 branch0 h1 h0
       omega
      .rw[max_eq_left (le_of_not_ge branch16)] at h21
       by_cases branch17:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch17] at h21
        by_cases branch18:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch18] at premise1_0
         clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h0
         omega
        .rw[max_eq_left (le_of_not_ge branch18)] at premise1_0
         clear * - branch15 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h0
         omega
       .rw[max_eq_left (le_of_not_ge branch17)] at h21
        clear * - branch17 branch15 branch0 h0
        omega
     .rw[max_eq_left (le_of_not_ge branch15)] at h15
      by_cases branch19:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch19] at h21
       by_cases branch20:((a+3)<=(((2*m)+a+2)-h))
       .rw[max_eq_right branch20] at h21
        by_cases branch21:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch21] at premise1_0
         by_cases branch22:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch22] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch22)] at premise1_1
          clear * - branch21 branch3 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
          omega
        .rw[max_eq_left (le_of_not_ge branch21)] at premise1_0
         by_cases branch23:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch23] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch23)] at premise1_1
          clear * - branch3 premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch20)] at h21
        by_cases branch24:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch24] at premise1_0
         by_cases branch25:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch25] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch25)] at premise1_1
          clear * - branch24 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
          omega
        .rw[max_eq_left (le_of_not_ge branch24)] at premise1_0
         by_cases branch26:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch26] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch26)] at premise1_1
          clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
      .rw[max_eq_left (le_of_not_ge branch19)] at h21
       by_cases branch27:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch27] at h21
        by_cases branch28:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch28] at premise1_0
         clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
         omega
        .rw[max_eq_left (le_of_not_ge branch28)] at premise1_0
         by_cases branch29:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch29] at premise1_1
          clear * - branch29 branch15 premise1_1 premise1_0 premise0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch29)] at premise1_1
          clear * - premise1_1 premise1_0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch27)] at h21
        by_cases branch30:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch30] at premise1_0
         clear * - branch19 premise1_0 premise0 branch0 h22 h21 h19 h18 h17 h15 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2
         omega
        .rw[max_eq_left (le_of_not_ge branch30)] at premise1_0
         by_cases branch31:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch31] at premise1_1
          clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch31)] at premise1_1
          clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
   .rw[max_eq_left (le_of_not_ge branch2)] at h8
    clear * - branch2 branch0 h6 h5
    omega
  .clear h23
   by_cases branch32:(0<=((2*m)-th))
   .rw[max_eq_right branch32] at h8
    clear * - branch1 branch0 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1 h0
    omega
   .rw[max_eq_left (le_of_not_ge branch32)] at h8
    clear * - branch32 branch0 h6 h5
    omega
 .clear h16
  by_cases branch33:(Z>0)
  .obtain ⟨premise33_0,premise33_1⟩:=h23 branch33
   clear h23
   by_cases branch34:(0<=((2*m)-th))
   .rw[max_eq_right branch34] at h8
    by_cases branch35:(0<=(th-ep-h-1))
    .rw[max_eq_right branch35] at h14
     by_cases branch36:(0<=(th-ep-a))
     .rw[max_eq_right branch36] at h15
      by_cases branch37:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch37] at h21
       clear * - branch37 branch36 branch34 h9 h6 h3 h2 h1 h0
       omega
      .rw[max_eq_left (le_of_not_ge branch37)] at h21
       by_cases branch38:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch38] at h21
        by_cases branch39:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch39] at premise33_0
         by_cases branch40:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch40] at premise33_1
          clear * - branch34 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch40)] at premise33_1
          clear * - branch34 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch39)] at premise33_0
         by_cases branch41:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch41] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch41)] at premise33_1
          clear * - branch37 branch35 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1 h0
          omega
       .rw[max_eq_left (le_of_not_ge branch38)] at h21
        clear * - branch38 branch37 branch35 branch34 h6 h0
        omega
     .rw[max_eq_left (le_of_not_ge branch36)] at h15
      by_cases branch42:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch42] at h21
       by_cases branch43:((a+3)<=(((2*m)+a+2)-h))
       .rw[max_eq_right branch43] at h21
        by_cases branch44:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch44] at premise33_0
         by_cases branch45:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch45] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch45)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch44)] at premise33_0
         by_cases branch46:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch46] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch46)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch43)] at h21
        clear * - branch43 branch35 branch34 h6 h4
        omega
      .rw[max_eq_left (le_of_not_ge branch42)] at h21
       by_cases branch47:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch47] at h21
        by_cases branch48:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch48] at premise33_0
         by_cases branch49:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch49] at premise33_1
          clear * - branch42 branch36 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch49)] at premise33_1
          clear * - branch42 branch36 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch48)] at premise33_0
         by_cases branch50:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch50] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch50)] at premise33_1
          clear * - branch42 branch36 branch35 premise33_1 premise33_0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch47)] at h21
        clear * - branch47 branch42 branch36 branch35 branch34 h6
        omega
    .rw[max_eq_left (le_of_not_ge branch35)] at h14
     by_cases branch51:(0<=(th-ep-a))
     .rw[max_eq_right branch51] at h15
      by_cases branch52:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch52] at h21
       clear * - branch52 branch51 branch35 h4
       omega
      .rw[max_eq_left (le_of_not_ge branch52)] at h21
       by_cases branch53:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch53] at h21
        by_cases branch54:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch54] at premise33_0
         by_cases branch55:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch55] at premise33_1
          clear * - branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch55)] at premise33_1
          clear * - branch35 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch54)] at premise33_0
         by_cases branch56:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch56] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch56)] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch53)] at h21
        clear * - branch53 branch51 branch34 h6 h4
        omega
     .rw[max_eq_left (le_of_not_ge branch51)] at h15
      by_cases branch57:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch57] at h21
       by_cases branch58:((a+3)<=(((2*m)+a+2)-h))
       .rw[max_eq_right branch58] at h21
        by_cases branch59:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch59] at premise33_0
         by_cases branch60:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch60] at premise33_1
          clear * - branch58 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch60)] at premise33_1
          clear * - branch58 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch59)] at premise33_0
         by_cases branch61:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch61] at premise33_1
          clear * - branch58 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch61)] at premise33_1
          clear * - branch58 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
       .rw[max_eq_left (le_of_not_ge branch58)] at h21
        by_cases branch62:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch62] at premise33_0
         by_cases branch63:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch63] at premise33_1
          clear * - branch35 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch63)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch62)] at premise33_0
         by_cases branch64:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch64] at premise33_1
          clear * - branch35 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch64)] at premise33_1
          clear * - branch35 branch34 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
      .rw[max_eq_left (le_of_not_ge branch57)] at h21
       by_cases branch65:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch65] at h21
        by_cases branch66:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch66] at premise33_0
         by_cases branch67:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch67] at premise33_1
          clear * - branch65 branch57 branch51 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch67)] at premise33_1
          clear * - branch65 branch57 branch51 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch66)] at premise33_0
         by_cases branch68:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch68] at premise33_1
          clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch68)] at premise33_1
          clear * - branch65 branch51 premise33_1 premise33_0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch65)] at h21
        by_cases branch69:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch69] at premise33_0
         by_cases branch70:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch70] at premise33_1
          clear * - branch57 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h5 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch70)] at premise33_1
          clear * - branch57 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch69)] at premise33_0
         by_cases branch71:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch71] at premise33_1
          clear * - branch57 premise33_1 premise33_0 h22 h21 h20 h19 h18 h14 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch71)] at premise33_1
          clear * - branch57 premise33_1 premise33_0 h21 h20 h19 h18 h14 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2
          omega
   .rw[max_eq_left (le_of_not_ge branch34)] at h8
    by_cases branch72:(0<=(th-ep-h-1))
    .rw[max_eq_right branch72] at h14
     by_cases branch73:(0<=(th-ep-a))
     .rw[max_eq_right branch73] at h15
      by_cases branch74:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch74] at h21
       by_cases branch75:((a+3)<=(((2*m)+a+2)-h))
       .rw[max_eq_right branch75] at h21
        by_cases branch76:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch76] at premise33_0
         by_cases branch77:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch77] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch77)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch76)] at premise33_0
         by_cases branch78:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch78] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch78)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch75)] at h21
        by_cases branch79:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch79] at premise33_0
         by_cases branch80:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch80] at premise33_1
          clear * - branch75 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch80)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch79)] at premise33_0
         by_cases branch81:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch81] at premise33_1
          clear * - branch75 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch81)] at premise33_1
          clear * - branch75 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
      .rw[max_eq_left (le_of_not_ge branch74)] at h21
       by_cases branch82:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch82] at h21
        by_cases branch83:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch83] at premise33_0
         by_cases branch84:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch84] at premise33_1
          clear * - branch74 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch84)] at premise33_1
          clear * - premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch83)] at premise33_0
         by_cases branch85:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch85] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch85)] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch82)] at h21
        by_cases branch86:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch86] at premise33_0
         by_cases branch87:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch87] at premise33_1
          clear * - branch82 branch74 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch87)] at premise33_1
          clear * - branch74 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch86)] at premise33_0
         by_cases branch88:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch88] at premise33_1
          clear * - branch74 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch88)] at premise33_1
          clear * - branch74 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
          omega
     .rw[max_eq_left (le_of_not_ge branch73)] at h15
      by_cases branch89:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch89] at h21
       by_cases branch90:((a+3)<=(((2*m)+a+2)-h))
       .rw[max_eq_right branch90] at h21
        by_cases branch91:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch91] at premise33_0
         by_cases branch92:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch92] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch92)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch91)] at premise33_0
         by_cases branch93:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch93] at premise33_1
          clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch93)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
       .rw[max_eq_left (le_of_not_ge branch90)] at h21
        by_cases branch94:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch94] at premise33_0
         by_cases branch95:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch95] at premise33_1
          clear * - branch90 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch95)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch94)] at premise33_0
         by_cases branch96:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch96] at premise33_1
          clear * - branch90 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch96)] at premise33_1
          clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
          omega
      .rw[max_eq_left (le_of_not_ge branch89)] at h21
       by_cases branch97:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch97] at h21
        by_cases branch98:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch98] at premise33_0
         by_cases branch99:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch99] at premise33_1
          clear * - branch89 branch73 branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch99)] at premise33_1
          clear * - branch89 branch73 branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch98)] at premise33_0
         by_cases branch100:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch100] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
          omega
         .rw[max_eq_left (le_of_not_ge branch100)] at premise33_1
          clear * - branch89 branch73 branch72 branch34 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch97)] at h21
        by_cases branch101:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch101] at premise33_0
         by_cases branch102:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch102] at premise33_1
          clear * - branch97 branch89 branch73 branch72 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch102)] at premise33_1
          clear * - branch97 branch89 branch73 branch72 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch101)] at premise33_0
         by_cases branch103:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch103] at premise33_1
          clear * - branch89 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch103)] at premise33_1
          clear * - branch97 branch89 branch73 branch72 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
    .rw[max_eq_left (le_of_not_ge branch72)] at h14
     by_cases branch104:(0<=(th-ep-a))
     .rw[max_eq_right branch104] at h15
      by_cases branch105:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch105] at h21
       clear * - branch105 branch104 branch72 h4
       omega
      .rw[max_eq_left (le_of_not_ge branch105)] at h21
       by_cases branch106:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch106] at h21
        by_cases branch107:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch107] at premise33_0
         by_cases branch108:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch108] at premise33_1
          clear * - branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h0
          omega
         .rw[max_eq_left (le_of_not_ge branch108)] at premise33_1
          clear * - branch72 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
          omega
        .rw[max_eq_left (le_of_not_ge branch107)] at premise33_0
         by_cases branch109:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch109] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch109)] at premise33_1
          clear * - branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch106)] at h21
        by_cases branch110:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch110] at premise33_0
         by_cases branch111:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch111] at premise33_1
          clear * - branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch111)] at premise33_1
          clear * - branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch110)] at premise33_0
         by_cases branch112:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch112] at premise33_1
          clear * - branch104 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch112)] at premise33_1
          clear * - branch104 branch34 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
          omega
     .rw[max_eq_left (le_of_not_ge branch104)] at h15
      by_cases branch113:(((4*m)+3)<=(((2*m)+a+2)-h))
      .rw[max_eq_right branch113] at h21
       by_cases branch114:((a+3)<=(((2*m)+a+2)-h))
       .rw[max_eq_right branch114] at h21
        by_cases branch115:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch115] at premise33_0
         by_cases branch116:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch116] at premise33_1
          clear * - branch114 branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch116)] at premise33_1
          clear * - branch114 branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch115)] at premise33_0
         by_cases branch117:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch117] at premise33_1
          clear * - branch114 branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch117)] at premise33_1
          clear * - branch114 branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
       .rw[max_eq_left (le_of_not_ge branch114)] at h21
        by_cases branch118:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch118] at premise33_0
         by_cases branch119:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch119] at premise33_1
          clear * - branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch119)] at premise33_1
          clear * - branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch118)] at premise33_0
         by_cases branch120:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch120] at premise33_1
          clear * - branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch120)] at premise33_1
          clear * - branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
      .rw[max_eq_left (le_of_not_ge branch113)] at h21
       by_cases branch121:((a+3)<=((4*m)+3))
       .rw[max_eq_right branch121] at h21
        by_cases branch122:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch122] at premise33_0
         by_cases branch123:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch123] at premise33_1
          clear * - branch121 branch104 branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch123)] at premise33_1
          clear * - branch121 branch104 branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch122)] at premise33_0
         by_cases branch124:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch124] at premise33_1
          clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
          omega
         .rw[max_eq_left (le_of_not_ge branch124)] at premise33_1
          clear * - branch121 branch104 branch34 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
          omega
       .rw[max_eq_left (le_of_not_ge branch121)] at h21
        by_cases branch125:((-(zd+R))<=(-(g1+T)))
        .rw[max_eq_right branch125] at premise33_0
         by_cases branch126:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch126] at premise33_1
          clear * - branch113 branch104 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch126)] at premise33_1
          clear * - branch113 branch104 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch125)] at premise33_0
         by_cases branch127:((Pi-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right branch127] at premise33_1
          clear * - branch127 branch113 branch34 premise33_1 premise33_0 h22 h21 h20 h19 h18 h14 h12 h10 h9 h8 h7 h6 h4 h3 h2
          omega
         .rw[max_eq_left (le_of_not_ge branch127)] at premise33_1
          clear * - branch113 branch34 premise33_1 premise33_0 h21 h20 h19 h18 h14 h12 h11 h10 h9 h8 h7 h6 h4 h3 h2
          omega
  .clear h23
   by_cases branch128:(0<=((2*m)-th))
   .rw[max_eq_right branch128] at h8
    clear * - branch33 h19 h18 h12 h10 h9 h8 h7 h6 h5 h4 h2 h1 h0
    omega
   .rw[max_eq_left (le_of_not_ge branch128)] at h8
    clear * - branch33 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1 h0
    omega
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end _Merged_AlphaScalar682
section _Merged_AlphaScalar685
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
theorem uBTb (o g a h yy m k Q loss R T th ep pa g1 zz e2 Z Pi zd:ℤ)
  (h0:(a>=0))
  (h1:(h >= -1))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m>=0))
  (h5:(ep=((m+1)/2)))
  (h6:(k>=((2*ep)-2)))
  (h7:(loss<=((max 0 ((2*m)-th))+2)))
  (h8:(zd>=0))
  (h9:(o=((2*e2)+zz)))
  (h10:(Q=(e2+(2*g1))))
  (h11:(pa=(((max 0 (th-ep-a))+1)/2)))
  (h12:((ep>(th-m))->((th-m-1-a)=(2*R))))
  (h13:((a+(2*R))>=((min ep (th-m))-1)))
  (h14:(Q>=((o+g)-a-R-pa)))
  (h15:(yy=(if (g>0) then 1 else 0)))
  (h16:(zz=(if (g1>0) then 1 else 0)))
  (h17:(g=g1))
  (h18:(Pi=(max (a+3) (max ((4*m)+3) (((2*m)+a+2)-h)))))
  (h19:((4*T)>=(-(Pi+1))))
  (h20:((Z>0)->((Z<=(max (-(zd+R)) (-(g1+T))))/\((4*Z)<=(max (Pi-(4*zd)) (-(zz+(4*T))))))))
  :(((3*loss)+(18*Z))<=((18*k)+(4*a)+(6*e2)+60)):=by
 by_cases branch0:(ep>(th-m))
 .have premise0:=h12 branch0
  clear h12
  by_cases branch1:(Z>0)
  .obtain ⟨premise1_0,premise1_1⟩:=h20 branch1
   clear h20
   by_cases branch2:(g>0)
   .rw[if_pos branch2] at h15
    by_cases branch3:(g1>0)
    .rw[if_pos branch3] at h16
     by_cases branch4:(0<=((2*m)-th))
     .rw[max_eq_right branch4] at h7
      by_cases branch5:(0<=(th-ep-a))
      .rw[max_eq_right branch5] at h11
       by_cases branch6:(ep<=(th-m))
       .rw[min_eq_left branch6] at h13
        clear * - branch6 branch0
        omega
       .rw[min_eq_right (le_of_not_ge branch6)] at h13
        by_cases branch7:(((4*m)+3)<=(((2*m)+a+2)-h))
        .rw[max_eq_right branch7] at h18
         clear * - branch7 branch5 branch2 branch0 h15 h5 h3 h2 h1
         omega
        .rw[max_eq_left (le_of_not_ge branch7)] at h18
         by_cases branch8:((a+3)<=((4*m)+3))
         .rw[max_eq_right branch8] at h18
          by_cases branch9:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch9] at premise1_0
           clear * - branch5 premise1_0 premise0 h19 h18 h17 h14 h11 h10 h7 h6 h5 h3 h0
           omega
          .rw[max_eq_left (le_of_not_ge branch9)] at premise1_0
           clear * - branch2 premise1_0 branch0 h16 h15 h13 h9 h8 h7 h6 h5 h3 h2 h1 h0
           omega
         .rw[max_eq_left (le_of_not_ge branch8)] at h18
          clear * - branch8 branch2 branch0 h15 h5 h3 h2 h1 h0
          omega
      .rw[max_eq_left (le_of_not_ge branch5)] at h11
       by_cases branch10:(ep<=(th-m))
       .rw[min_eq_left branch10] at h13
        clear * - branch10 branch0
        omega
       .rw[min_eq_right (le_of_not_ge branch10)] at h13
        by_cases branch11:(((4*m)+3)<=(((2*m)+a+2)-h))
        .rw[max_eq_right branch11] at h18
         by_cases branch12:((a+3)<=(((2*m)+a+2)-h))
         .rw[max_eq_right branch12] at h18
          by_cases branch13:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch13] at premise1_0
           clear * - branch3 branch2 premise1_0 branch0 h19 h18 h16 h15 h9 h7 h6 h5 h3 h2 h1 h0
           omega
          .rw[max_eq_left (le_of_not_ge branch13)] at premise1_0
           clear * - branch2 premise1_0 branch0 h16 h15 h13 h9 h8 h7 h6 h5 h3 h2 h1 h0
           omega
         .rw[max_eq_left (le_of_not_ge branch12)] at h18
          clear * - branch12 branch11 branch2 branch0 h15 h5 h3 h2 h1
          omega
        .rw[max_eq_left (le_of_not_ge branch11)] at h18
         by_cases branch14:((a+3)<=((4*m)+3))
         .rw[max_eq_right branch14] at h18
          by_cases branch15:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch15] at premise1_0
           clear * - premise1_0 premise0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h7 h6 h5 h3 h2 h1 h0
           omega
          .rw[max_eq_left (le_of_not_ge branch15)] at premise1_0
           clear * - branch2 premise1_0 branch0 h16 h15 h13 h9 h8 h7 h6 h5 h3 h2 h1 h0
           omega
         .rw[max_eq_left (le_of_not_ge branch14)] at h18
          clear * - branch14 branch5 branch2 branch0 h15 h5 h3 h2 h1
          omega
     .rw[max_eq_left (le_of_not_ge branch4)] at h7
      clear * - branch4 branch2 branch0 h15 h5 h3 h2 h1 h0
      omega
    .rw[if_neg branch3] at h16
     clear * - branch3 branch2 h17
     omega
   .rw[if_neg branch2] at h15
    by_cases branch16:(g1>0)
    .rw[if_pos branch16] at h16
     clear * - branch16 branch2 h17
     omega
    .rw[if_neg branch16] at h16
     by_cases branch17:(0<=((2*m)-th))
     .rw[max_eq_right branch17] at h7
      by_cases branch18:(0<=(th-ep-a))
      .rw[max_eq_right branch18] at h11
       clear * - branch2 premise0 branch0 h17 h16 h14 h11 h10 h9 h3
       omega
      .rw[max_eq_left (le_of_not_ge branch18)] at h11
       by_cases branch19:(ep<=(th-m))
       .rw[min_eq_left branch19] at h13
        clear * - branch19 branch0
        omega
       .rw[min_eq_right (le_of_not_ge branch19)] at h13
        by_cases branch20:(((4*m)+3)<=(((2*m)+a+2)-h))
        .rw[max_eq_right branch20] at h18
         by_cases branch21:((a+3)<=(((2*m)+a+2)-h))
         .rw[max_eq_right branch21] at h18
          by_cases branch22:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch22] at premise1_0
           by_cases branch23:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch23] at premise1_1
            clear * - premise1_1 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h7 h6 h5 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch23)] at premise1_1
            clear * - branch2 premise1_1 premise0 branch0 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
            omega
          .rw[max_eq_left (le_of_not_ge branch22)] at premise1_0
           by_cases branch24:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch24] at premise1_1
            clear * - premise1_1 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch24)] at premise1_1
            clear * - premise1_1 premise1_0 premise0 branch0 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
            omega
         .rw[max_eq_left (le_of_not_ge branch21)] at h18
          clear * - branch21 premise0 branch0 h17 h16 h15 h14 h11 h10 h9 h5 h3 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch20)] at h18
         by_cases branch25:((a+3)<=((4*m)+3))
         .rw[max_eq_right branch25] at h18
          by_cases branch26:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch26] at premise1_0
           clear * - branch16 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h7 h6 h5 h3 h2 h1
           omega
          .rw[max_eq_left (le_of_not_ge branch26)] at premise1_0
           clear * - branch20 branch2 premise1_0 h17 h16 h15 h14 h13 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
           omega
         .rw[max_eq_left (le_of_not_ge branch25)] at h18
          clear * - branch25 branch20 premise0 branch0 h17 h16 h15 h14 h11 h10 h9 h5 h3 h2
          omega
     .rw[max_eq_left (le_of_not_ge branch17)] at h7
      clear * - branch17 branch0 h5 h4
      omega
  .clear h20
   by_cases branch27:(g>0)
   .rw[if_pos branch27] at h15
    by_cases branch28:(g1>0)
    .rw[if_pos branch28] at h16
     by_cases branch29:(0<=((2*m)-th))
     .rw[max_eq_right branch29] at h7
      clear * - branch27 branch1 branch0 h16 h15 h9 h7 h6 h5 h3 h2 h1 h0
      omega
     .rw[max_eq_left (le_of_not_ge branch29)] at h7
      clear * - branch27 branch1 branch0 h16 h15 h9 h7 h6 h5 h3 h2 h1 h0
      omega
    .rw[if_neg branch28] at h16
     clear * - branch28 branch27 h17
     omega
   .rw[if_neg branch27] at h15
    by_cases branch30:(g1>0)
    .rw[if_pos branch30] at h16
     clear * - branch30 branch27 h17
     omega
    .rw[if_neg branch30] at h16
     by_cases branch31:(0<=((2*m)-th))
     .rw[max_eq_right branch31] at h7
      by_cases branch32:(0<=(th-ep-a))
      .rw[max_eq_right branch32] at h11
       clear * - branch27 premise0 branch0 h17 h16 h14 h11 h10 h9 h3
       omega
      .rw[max_eq_left (le_of_not_ge branch32)] at h11
       clear * - branch27 branch1 premise0 branch0 h17 h16 h15 h14 h11 h10 h9 h7 h6 h5 h3 h2 h1
       omega
     .rw[max_eq_left (le_of_not_ge branch31)] at h7
      clear * - branch1 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
      omega
 .clear h12
  by_cases branch33:(Z>0)
  .obtain ⟨premise33_0,premise33_1⟩:=h20 branch33
   clear h20
   by_cases branch34:(g>0)
   .rw[if_pos branch34] at h15
    by_cases branch35:(g1>0)
    .rw[if_pos branch35] at h16
     by_cases branch36:(0<=((2*m)-th))
     .rw[max_eq_right branch36] at h7
      by_cases branch37:(0<=(th-ep-a))
      .rw[max_eq_right branch37] at h11
       by_cases branch38:(ep<=(th-m))
       .rw[min_eq_left branch38] at h13
        by_cases branch39:(((4*m)+3)<=(((2*m)+a+2)-h))
        .rw[max_eq_right branch39] at h18
         clear * - branch39 branch37 branch36 branch34 h15 h5 h3 h2 h1
         omega
        .rw[max_eq_left (le_of_not_ge branch39)] at h18
         by_cases branch40:((a+3)<=((4*m)+3))
         .rw[max_eq_right branch40] at h18
          by_cases branch41:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch41] at premise33_0
           clear * - branch35 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h3 h2 h1 h0
           omega
          .rw[max_eq_left (le_of_not_ge branch41)] at premise33_0
           clear * - branch36 branch34 premise33_0 h16 h15 h13 h9 h8 h7 h6 h5 h4 h3 h2 h1
           omega
         .rw[max_eq_left (le_of_not_ge branch40)] at h18
          clear * - branch40 branch36 branch34 h15 h3 h2 h1
          omega
       .rw[min_eq_right (le_of_not_ge branch38)] at h13
        clear * - branch38 branch0
        omega
      .rw[max_eq_left (le_of_not_ge branch37)] at h11
       by_cases branch42:(ep<=(th-m))
       .rw[min_eq_left branch42] at h13
        by_cases branch43:(((4*m)+3)<=(((2*m)+a+2)-h))
        .rw[max_eq_right branch43] at h18
         by_cases branch44:((a+3)<=(((2*m)+a+2)-h))
         .rw[max_eq_right branch44] at h18
          by_cases branch45:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch45] at premise33_0
           clear * - branch35 branch34 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1 h0
           omega
          .rw[max_eq_left (le_of_not_ge branch45)] at premise33_0
           clear * - branch36 branch34 premise33_0 h16 h15 h13 h9 h8 h7 h6 h5 h4 h3 h2 h1
           omega
         .rw[max_eq_left (le_of_not_ge branch44)] at h18
          clear * - branch44 branch43 branch37 branch36 branch34 h15 h5 h3 h2
          omega
        .rw[max_eq_left (le_of_not_ge branch43)] at h18
         by_cases branch46:((a+3)<=((4*m)+3))
         .rw[max_eq_right branch46] at h18
          by_cases branch47:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch47] at premise33_0
           clear * - branch35 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h3 h2 h1 h0
           omega
          .rw[max_eq_left (le_of_not_ge branch47)] at premise33_0
           clear * - branch36 branch34 premise33_0 h16 h15 h13 h9 h8 h7 h6 h5 h4 h3 h2 h1
           omega
         .rw[max_eq_left (le_of_not_ge branch46)] at h18
          clear * - branch46 branch43 branch37 branch36 branch34 h15 h5 h3 h2
          omega
       .rw[min_eq_right (le_of_not_ge branch42)] at h13
        clear * - branch42 branch0
        omega
     .rw[max_eq_left (le_of_not_ge branch36)] at h7
      by_cases branch48:(0<=(th-ep-a))
      .rw[max_eq_right branch48] at h11
       by_cases branch49:(ep<=(th-m))
       .rw[min_eq_left branch49] at h13
        by_cases branch50:(((4*m)+3)<=(((2*m)+a+2)-h))
        .rw[max_eq_right branch50] at h18
         by_cases branch51:((a+3)<=(((2*m)+a+2)-h))
         .rw[max_eq_right branch51] at h18
          by_cases branch52:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch52] at premise33_0
           clear * - branch48 branch36 premise33_0 branch33 h19 h18 h17 h16 h15 h9 h7 h6 h5 h3 h2 h1
           omega
          .rw[max_eq_left (le_of_not_ge branch52)] at premise33_0
           by_cases branch53:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch53] at premise33_1
            clear * - premise33_1 branch33 h19 h18 h16 h15 h9 h7 h6 h5 h4 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch53)] at premise33_1
            clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
         .rw[max_eq_left (le_of_not_ge branch51)] at h18
          by_cases branch54:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch54] at premise33_0
           clear * - branch35 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
           omega
          .rw[max_eq_left (le_of_not_ge branch54)] at premise33_0
           by_cases branch55:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch55] at premise33_1
            clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch55)] at premise33_1
            clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
        .rw[max_eq_left (le_of_not_ge branch50)] at h18
         by_cases branch56:((a+3)<=((4*m)+3))
         .rw[max_eq_right branch56] at h18
          by_cases branch57:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch57] at premise33_0
           clear * - branch35 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h2 h1 h0
           omega
          .rw[max_eq_left (le_of_not_ge branch57)] at premise33_0
           clear * - branch56 branch50 premise33_0 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2
           omega
         .rw[max_eq_left (le_of_not_ge branch56)] at h18
          by_cases branch58:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch58] at premise33_0
           clear * - branch35 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
           omega
          .rw[max_eq_left (le_of_not_ge branch58)] at premise33_0
           by_cases branch59:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch59] at premise33_1
            clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch59)] at premise33_1
            clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
       .rw[min_eq_right (le_of_not_ge branch49)] at h13
        clear * - branch49 branch0
        omega
      .rw[max_eq_left (le_of_not_ge branch48)] at h11
       by_cases branch60:(ep<=(th-m))
       .rw[min_eq_left branch60] at h13
        by_cases branch61:(((4*m)+3)<=(((2*m)+a+2)-h))
        .rw[max_eq_right branch61] at h18
         by_cases branch62:((a+3)<=(((2*m)+a+2)-h))
         .rw[max_eq_right branch62] at h18
          by_cases branch63:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch63] at premise33_0
           clear * - branch35 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
           omega
          .rw[max_eq_left (le_of_not_ge branch63)] at premise33_0
           by_cases branch64:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch64] at premise33_1
            clear * - branch48 branch34 premise33_1 h19 h18 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch64)] at premise33_1
            clear * - branch48 branch34 premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h3 h2 h1
            omega
         .rw[max_eq_left (le_of_not_ge branch62)] at h18
          by_cases branch65:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch65] at premise33_0
           clear * - branch62 branch48 branch35 branch34 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h4 h3 h2
           omega
          .rw[max_eq_left (le_of_not_ge branch65)] at premise33_0
           by_cases branch66:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch66] at premise33_1
            clear * - branch62 branch48 branch34 premise33_1 h19 h18 h16 h15 h9 h7 h6 h5 h4 h3 h2
            omega
           .rw[max_eq_left (le_of_not_ge branch66)] at premise33_1
            clear * - branch62 branch48 branch34 premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h3 h2
            omega
        .rw[max_eq_left (le_of_not_ge branch61)] at h18
         by_cases branch67:((a+3)<=((4*m)+3))
         .rw[max_eq_right branch67] at h18
          by_cases branch68:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch68] at premise33_0
           clear * - branch61 branch48 branch36 branch35 premise33_0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h3 h2
           omega
          .rw[max_eq_left (le_of_not_ge branch68)] at premise33_0
           clear * - branch67 branch61 branch48 branch34 premise33_0 h16 h15 h13 h9 h8 h7 h6 h5 h3 h2
           omega
         .rw[max_eq_left (le_of_not_ge branch67)] at h18
          by_cases branch69:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch69] at premise33_0
           clear * - branch67 branch61 branch48 branch35 premise33_0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h3 h2
           omega
          .rw[max_eq_left (le_of_not_ge branch69)] at premise33_0
           by_cases branch70:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch70] at premise33_1
            clear * - branch61 branch48 branch34 premise33_1 h19 h18 h16 h15 h9 h7 h6 h5 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch70)] at premise33_1
            clear * - branch67 branch61 branch48 branch34 premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h3 h2
            omega
       .rw[min_eq_right (le_of_not_ge branch60)] at h13
        clear * - branch60 branch0
        omega
    .rw[if_neg branch35] at h16
     clear * - branch35 branch34 h17
     omega
   .rw[if_neg branch34] at h15
    by_cases branch71:(g1>0)
    .rw[if_pos branch71] at h16
     clear * - branch71 branch34 h17
     omega
    .rw[if_neg branch71] at h16
     by_cases branch72:(0<=((2*m)-th))
     .rw[max_eq_right branch72] at h7
      by_cases branch73:(0<=(th-ep-a))
      .rw[max_eq_right branch73] at h11
       by_cases branch74:(ep<=(th-m))
       .rw[min_eq_left branch74] at h13
        by_cases branch75:(((4*m)+3)<=(((2*m)+a+2)-h))
        .rw[max_eq_right branch75] at h18
         clear * - branch75 branch73 branch34 h15 h5 h4 h3 h2
         omega
        .rw[max_eq_left (le_of_not_ge branch75)] at h18
         by_cases branch76:((a+3)<=((4*m)+3))
         .rw[max_eq_right branch76] at h18
          by_cases branch77:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch77] at premise33_0
           by_cases branch78:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch78] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h9 h7 h6 h5 h4 h3 h0
            omega
           .rw[max_eq_left (le_of_not_ge branch78)] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h9 h8 h7 h6 h5 h4 h3 h0
            omega
          .rw[max_eq_left (le_of_not_ge branch77)] at premise33_0
           clear * - branch72 premise33_0 h17 h16 h15 h14 h13 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
           omega
         .rw[max_eq_left (le_of_not_ge branch76)] at h18
          clear * - branch76 branch73 branch72 h5 h4
          omega
       .rw[min_eq_right (le_of_not_ge branch74)] at h13
        clear * - branch74 branch0
        omega
      .rw[max_eq_left (le_of_not_ge branch73)] at h11
       by_cases branch79:(ep<=(th-m))
       .rw[min_eq_left branch79] at h13
        by_cases branch80:(((4*m)+3)<=(((2*m)+a+2)-h))
        .rw[max_eq_right branch80] at h18
         by_cases branch81:((a+3)<=(((2*m)+a+2)-h))
         .rw[max_eq_right branch81] at h18
          by_cases branch82:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch82] at premise33_0
           by_cases branch83:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch83] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch83)] at premise33_1
            clear * - premise33_1 branch0 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          .rw[max_eq_left (le_of_not_ge branch82)] at premise33_0
           by_cases branch84:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch84] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch84)] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
            omega
         .rw[max_eq_left (le_of_not_ge branch81)] at h18
          by_cases branch85:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch85] at premise33_0
           by_cases branch86:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch86] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch86)] at premise33_1
            clear * - branch73 premise33_1 branch0 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1
            omega
          .rw[max_eq_left (le_of_not_ge branch85)] at premise33_0
           by_cases branch87:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch87] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch87)] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
            omega
        .rw[max_eq_left (le_of_not_ge branch80)] at h18
         by_cases branch88:((a+3)<=((4*m)+3))
         .rw[max_eq_right branch88] at h18
          by_cases branch89:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch89] at premise33_0
           by_cases branch90:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch90] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h9 h7 h6 h5 h4 h3 h0
            omega
           .rw[max_eq_left (le_of_not_ge branch90)] at premise33_1
            clear * - branch90 premise33_1 premise33_0 branch0 h18 h17 h16 h9 h8 h7 h6 h5 h4 h3 h0
            omega
          .rw[max_eq_left (le_of_not_ge branch89)] at premise33_0
           clear * - branch80 premise33_0 h17 h15 h14 h13 h11 h10 h8 h7 h6 h5 h4 h3 h2 h0
           omega
         .rw[max_eq_left (le_of_not_ge branch88)] at h18
          by_cases branch91:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch91] at premise33_0
           by_cases branch92:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch92] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch92)] at premise33_1
            clear * - branch80 branch73 premise33_1 branch0 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2
            omega
          .rw[max_eq_left (le_of_not_ge branch91)] at premise33_0
           clear * - branch80 premise33_0 h17 h15 h14 h13 h11 h10 h8 h7 h6 h5 h4 h3 h2 h0
           omega
       .rw[min_eq_right (le_of_not_ge branch79)] at h13
        clear * - branch79 branch0
        omega
     .rw[max_eq_left (le_of_not_ge branch72)] at h7
      by_cases branch93:(0<=(th-ep-a))
      .rw[max_eq_right branch93] at h11
       by_cases branch94:(ep<=(th-m))
       .rw[min_eq_left branch94] at h13
        by_cases branch95:(((4*m)+3)<=(((2*m)+a+2)-h))
        .rw[max_eq_right branch95] at h18
         clear * - branch95 branch93 branch34 h15 h5 h4 h3 h2
         omega
        .rw[max_eq_left (le_of_not_ge branch95)] at h18
         by_cases branch96:((a+3)<=((4*m)+3))
         .rw[max_eq_right branch96] at h18
          by_cases branch97:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch97] at premise33_0
           by_cases branch98:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch98] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h9 h7 h6 h5 h4 h3 h0
            omega
           .rw[max_eq_left (le_of_not_ge branch98)] at premise33_1
            clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h2 h1 h0
            omega
          .rw[max_eq_left (le_of_not_ge branch97)] at premise33_0
           clear * - branch96 branch72 branch34 premise33_0 branch33 h16 h13 h9 h8 h7 h6 h5 h3
           omega
         .rw[max_eq_left (le_of_not_ge branch96)] at h18
          by_cases branch99:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch99] at premise33_0
           by_cases branch100:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch100] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch100)] at premise33_1
            clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          .rw[max_eq_left (le_of_not_ge branch99)] at premise33_0
           by_cases branch101:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch101] at premise33_1
            clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch101)] at premise33_1
            clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
       .rw[min_eq_right (le_of_not_ge branch94)] at h13
        clear * - branch94 branch0
        omega
      .rw[max_eq_left (le_of_not_ge branch93)] at h11
       by_cases branch102:(ep<=(th-m))
       .rw[min_eq_left branch102] at h13
        by_cases branch103:(((4*m)+3)<=(((2*m)+a+2)-h))
        .rw[max_eq_right branch103] at h18
         by_cases branch104:((a+3)<=(((2*m)+a+2)-h))
         .rw[max_eq_right branch104] at h18
          by_cases branch105:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch105] at premise33_0
           by_cases branch106:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch106] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch106)] at premise33_1
            clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          .rw[max_eq_left (le_of_not_ge branch105)] at premise33_0
           by_cases branch107:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch107] at premise33_1
            clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch107)] at premise33_1
            clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
         .rw[max_eq_left (le_of_not_ge branch104)] at h18
          by_cases branch108:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch108] at premise33_0
           by_cases branch109:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch109] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch109)] at premise33_1
            clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          .rw[max_eq_left (le_of_not_ge branch108)] at premise33_0
           by_cases branch110:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch110] at premise33_1
            clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch110)] at premise33_1
            clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
        .rw[max_eq_left (le_of_not_ge branch103)] at h18
         by_cases branch111:((a+3)<=((4*m)+3))
         .rw[max_eq_right branch111] at h18
          by_cases branch112:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch112] at premise33_0
           by_cases branch113:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch113] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h9 h7 h6 h5 h4 h3 h0
            omega
           .rw[max_eq_left (le_of_not_ge branch113)] at premise33_1
            clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h2 h1 h0
            omega
          .rw[max_eq_left (le_of_not_ge branch112)] at premise33_0
           clear * - branch111 branch72 branch34 premise33_0 h16 h13 h9 h8 h7 h6 h5 h3 h0
           omega
         .rw[max_eq_left (le_of_not_ge branch111)] at h18
          by_cases branch114:((-(zd+R))<=(-(g1+T)))
          .rw[max_eq_right branch114] at premise33_0
           by_cases branch115:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch115] at premise33_1
            clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch115)] at premise33_1
            clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          .rw[max_eq_left (le_of_not_ge branch114)] at premise33_0
           by_cases branch116:((Pi-(4*zd))<=(-(zz+(4*T))))
           .rw[max_eq_right branch116] at premise33_1
            clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
           .rw[max_eq_left (le_of_not_ge branch116)] at premise33_1
            clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
            omega
       .rw[min_eq_right (le_of_not_ge branch102)] at h13
        clear * - branch102 branch0
        omega
  .clear h20
   by_cases branch117:(g>0)
   .rw[if_pos branch117] at h15
    by_cases branch118:(g1>0)
    .rw[if_pos branch118] at h16
     by_cases branch119:(0<=((2*m)-th))
     .rw[max_eq_right branch119] at h7
      clear * - branch117 branch33 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1 h0
      omega
     .rw[max_eq_left (le_of_not_ge branch119)] at h7
      clear * - branch33 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
      omega
    .rw[if_neg branch118] at h16
     clear * - branch118 branch117 h17
     omega
   .rw[if_neg branch117] at h15
    by_cases branch120:(g1>0)
    .rw[if_pos branch120] at h16
     clear * - branch120 branch117 h17
     omega
    .rw[if_neg branch120] at h16
     by_cases branch121:(0<=((2*m)-th))
     .rw[max_eq_right branch121] at h7
      clear * - branch117 branch33 branch0 h16 h9 h7 h6 h5 h4 h3 h0
      omega
     .rw[max_eq_left (le_of_not_ge branch121)] at h7
      clear * - branch33 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
      omega
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end _Merged_AlphaScalar685
namespace ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 1800000
namespace AlphaCompanionOrderRows
variable {o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e:ℤ}
theorem uCbh (data:AlphaCompanionOrderRows o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e)
  (P wp:ℤ) (wp0:0≤wp) (cross:P=d₂+2*wp)
  (middle_odd:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P):
  2*loss+2*Z≤4*k+P+d₂+14*i:=by
 let ep:=(m+1)/2
 let pa:=(max 0 (θ-ep-a)+1)/2
 let pb:=(max 0 (θ-ep-h-i)+1)/2
 have ZB:0<Z→Z≤max (-(zd+R)) (-(g₁+T))∧4*Z≤max (piBound-4*zd) (-(z+4*T)):=by
  simpa only [show -(z+4*T)= -z-4*T by ring] using data.second_companion
 rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·have b:=uBTW o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
   data.plane_upper rfl data.determinant data.companion data.source data.second_source
   data.denominator data.second_factor data.second_wronskian rfl rfl data.polar data.leading_odd
   wp0 cross middle_odd (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
  simpa only [mul_zero,add_zero] using b
 ·have b:=uBTY o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
   data.plane_upper rfl data.determinant data.companion data.source data.second_source
   data.denominator data.second_factor data.second_wronskian rfl rfl data.polar data.leading_odd
   wp0 cross middle_odd (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
  simpa only [mul_zero,add_zero] using b
 ·have pi:piBound=max (a+3) (max (4*m+3) (2*m+a+2-h)):=by
   simpa only [mul_one,show 4*m+4-1=4*m+3 by ring] using data.quartic
  exact uBTa o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
   data.leading data.middle data.factor data.wronskian data.plane data.plane_upper rfl
   data.determinant data.companion data.source data.second_source data.denominator data.second_factor
   data.second_wronskian rfl rfl data.polar data.leading_odd wp0 cross middle_odd pi data.fourth ZB
theorem zero_cross (data:AlphaCompanionOrderRows o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e)
  (G_eq:g=g₁) (Y_eq:y=z)
  (at_node:e=1→y=(if 0< g then 1 else 0)∧z=(if 0< g₁ then 1 else 0)):
  3*loss+18*Z≤18*k+4*a+6*d₂+60*i:=by
 let ep:=(m+1)/2
 let pa:=(max 0 (θ-ep-a)+1)/2
 have ZB:0<Z→Z≤max (-(zd+R)) (-(g₁+T))∧4*Z≤max (piBound-4*zd) (-(z+4*T)):=by
  simpa only [show -(z+4*T)= -z-4*T by ring] using data.second_companion
 rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·have b:=uBTX o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
   rfl data.determinant data.companion data.second_source data.denominator data.second_factor
   data.second_wronskian rfl data.polar data.polar_lower data.leading_odd G_eq Y_eq
   (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
  simpa only [mul_zero,add_zero] using b
 ·have b:=uBTZ o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
   rfl data.determinant data.companion data.source data.second_source data.denominator data.second_factor
   data.second_wronskian rfl data.polar data.polar_lower data.leading_odd G_eq
   (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
  simpa only [mul_zero,add_zero] using b
 ·have pi:piBound=max (a+3) (max (4*m+3) (2*m+a+2-h)):=by
   simpa only [mul_one,show 4*m+4-1=4*m+3 by ring] using data.quartic
  obtain ⟨hy,hz⟩:=at_node rfl
  exact uBTb o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
   data.leading data.middle data.factor data.wronskian data.plane rfl data.determinant data.companion
   data.denominator data.second_factor data.second_wronskian rfl data.polar data.polar_lower
   data.leading_odd hy hz G_eq pi data.fourth ZB
end AlphaCompanionOrderRows
end ProximityPrize.SubmissionBinaryLower.ubQ
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.AlphaCompanionOrderRows
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
private theorem uAmO (p:Rows) (z:0<Z):
  4*(Z-i)≤a-i+1-j ∨
  ((Z-i≤m)∧(Z ≤ -R∨Z-i≤m-G)) ∨
  4*(Z-i)≤2*m+a-h-2*i+1-j:=by
 have hp:=p.quartic
 have hz:=p.denominator
 have hj:=p.second_source
 have hs:=p.site
 have ft:=p.fourth
 obtain ⟨u,v⟩:=p.second_companion z
 have z4:4*Z≤π₀+1-j:=by omega
 have cc:π₀=a+3*i∨π₀=4*m+4*i-e∨π₀=2*m+a+2*i-h:=by omega
 rcases cc with eq|eq|eq
 ·left;omega
 ·have ht: -m-i≤T:=by omega
  right;left;omega
 ·right;right;omega
private theorem uBBv (p:Rows) (low:θ-m<(m+1)/2):
  θ-m-i-a=2*R∧j+m+i-a-2*((max 0 (θ-(m+1)/2-a)+1)/2)≤4*G:=by
 have hr:=p.polar low
 exact ⟨hr,by linarith only[hr,p.wronskian,p.second_factor,p.second_wronskian,p.leading_odd]⟩
theorem uA99 (p:Rows) (par:l%2=j):
  l+2*Z+j≤3*k+10*i+a-a%2:=by
 have si:0≤i:=by have x:=p.site;clear * - x;omega
 have hm:=p.plane
 have hu:=p.plane_upper
 have ha:=p.leading
 have hh:=p.middle
 have hj:0≤j∧j≤1:=by have x:=p.second_source;clear * - x;omega
 have th:θ=2*(d+g)+j:=by linarith only[p.wronskian,p.second_factor]
 let r:=(m+1)/2
 have kr:2*r≤k+2*i:=sub_le_iff_le_add.mp p.determinant
 have δ:0≤2*r-m∧2*r-m≤1:=by dsimp[r];omega
 have cap:l-2*i+j≤max 0 (2*m-θ+j):=by
  have hl:=p.companion
  clear * - hj hl par;omega
 have c4:l-2*i+j≤4*r:=by clear * - cap hj hm hu δ par;omega
 have last (h:4*(Z-i)≤2*m+a+1):l+2*Z+j≤3*k+10*i+a-a%2:=by
  have strict:2*(Z-i)≤2*r+a-a%2:=by
   clear * - h δ ha;omega
  clear * - kr c4 strict;omega
 by_cases z:0<Z
 ·rcases uAmO p z with hA | ⟨wm,br⟩ | hC
  ·apply last;clear * - hA si hj hm;omega
  ·by_cases hi:m+j≤θ
   ·omega
   have ml:0 < m:=by omega
   have pos:1≤θ:=by omega
   obtain ⟨eq,g4⟩:=uBBv p (by omega)
   rcases br with hR|hG
   ·clear * - cap kr ha wm δ hj eq hR pos si th hi;omega
   ·let pa:=(max 0 (θ-r-a)+1)/2
    have g4':j+m+i-a-2*pa≤4*G:=g4
    have rx:r≤θ:=by clear * - hu δ;omega
    have aux:j+2*(a%2)+2*pa≤2*(θ-r)+a+i+7*(2*r-m) ∨
      (θ=r∧i=0∧2*r=m∧a=1∧j=1∧pa=0):=by
     clear * - hj si ha δ rx th eq
     dsimp[pa]
     by_cases hx:θ-r>a
     ·have hp:2*((max 0 (θ-r-a)+1)/2)≤θ-r-a+1:=by omega
      omega
     ·have hp:(max 0 (θ-r-a)+1)/2=0:=by omega
      by_cases tiny:a≤1<;>omega
    clear * - aux r kr δ wm hG g4' hj cap ha ml pos th
    rcases aux with aux | ⟨x0,i0,m0,a1,j1,p0⟩
    ·omega
    ·have gr:r+1≤2*G:=by omega
     omega
  ·apply last;clear * - hC si hj hh;omega
 ·apply last;clear * - z si hm ha;omega
theorem uD2F (p:Rows) (b:ℤ) (bs:0≤ b∧b≤ i)
  (g0:0≤ g) (gg:g=G) (yy:y=j)
  (at_node:e=1→y=(if 0< g then 1 else 0)∧j=(if 0< G then 1 else 0))
  (rel:l≤2*Z-o)
  (boost:b=1→a=0→m+1≤ k+2*i)
  (tiny:i=0→m=0→a=3→h=1→Z=1→2≤ k):
  3*l+18*Z+max (4*b) (b+3*(a%2))≤18*k+4*a+6*d+60*i:=by
 have si:0≤i∧i≤e∧e≤1:=by have H:=p.site;clear * - H;omega
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤y∧y≤1:=by have H:=p.source;clear * - H;omega
 have ht:=p.factor
 have ho:=p.second_factor
 have hθ:=p.wronskian
 have baseZero:=p.zero_cross gg yy at_node
 by_cases no:b=0∧a%2=0
 ·have old:=baseZero
  clear * - baseZero no;omega
 clear baseZero
 let w:=Z-i
 let u:=k+2*i
 let D:=18*u+4*a+12*d+3*y-24*w
 let s:=max (4*b) (b+3*(a%2))
 have kb:m≤u:=by dsimp[u];omega
 have k2:2*((m+1)/2)≤u:=sub_le_iff_le_add.mp kd
 have plus:a=0→m+1≤u:=fun ax=> boost (by omega) ax
 have su:s≤4:=by dsimp[s];omega
 have sb:b=0→s=3:=by dsimp[s];omega
 have fac:a+h=4*d+3*y:=by omega
 suffices good:s≤D by
  dsimp[D,u,w,s] at good
  clear * - good rel ho yy
  omega
 generalize se:s=S at su sb ⊢
 clear se s
 rename' S => s
 have lo: -1≤d:=by clear * - fac hy ha hh si;omega
 have ot:o=2*d+y:=by clear * - ho yy;omega
 have hθ2:θ=2*d+y+2*g:=by clear * - hθ ot;omega
 have oddcase:b=0→a%2=1:=by clear * - no;omega
 have zeroH:0≤u:=hm.trans kb
 clear rel boost ht ho hθ ot no kd
 by_cases z:0<Z
 ·by_cases neg:d=-1
  ·have si1:i=1∧a=0∧h = -1∧y=1:=by clear * - neg fac hy ha hh si;omega
   have k1:=plus si1.2.1
   have pl:=p.polar_lower
   have few:4*w≤3*m:=by
    have cut:=uAmO p z
    clear * - si1 hu hm pl neg hθ2 cut yy gg
    dsimp[w]
    rcases cut with ac|⟨_,hr|hg⟩|ac<;>omega
   clear * - k1 si1 su neg few
   dsimp[D]
   omega
  have dp:0≤d:=by omega
  by_cases wp:1≤w
  ·have first (aa:4*w≤a-i+1-y):s≤D:=by
    have d0:18*u+a+3*h+6*i-6≤D:=by clear * - fac hy aa;dsimp[D];omega
    by_cases up:1≤u
    ·omega
    have eq:u=0∧m=0:=by clear * - kb hm up;omega
    by_cases ii:i=1
    ·by_cases hh0:h = -1
     ·by_cases al:a≤6
      ·dsimp[D];omega
      ·omega
     ·omega
    have i0:i=0:=by omega
    have b0:b=0:=by omega
    have save:=sb b0
    have odd:a%2=1:=oddcase b0
    by_cases small:a+3*h<9
    ·have opt:(a=7∧h=0∧y=1∧w=1)∨(a=3∧h=1∧y=0∧w=1):=by
      have yy0:=p.source
      clear * - small fac yy0 odd i0 aa hh wp
      rcases yy0 with y0|y0 <;> omega
     rcases opt with opt|opt
     ·dsimp[D];omega
     ·have bound:=tiny i0 eq.2 opt.1 opt.2.1 (by dsimp[w] at opt;omega)
      dsimp[u] at eq;omega
    ·omega
   rcases uAmO p z with ac|⟨wm,br⟩|ac
   ·apply first;dsimp[w];omega
   ·have wm':w≤ m:=wm
    have mp:0< m:=by omega
    have pos:1≤θ:=by omega
    rcases br with hr|hg
    ·have pl:=p.polar_lower
     have bound:2*w≤a-i-min ((m+1)/2) (θ-m):=by dsimp[w];omega
     by_cases high:(m+1)/2≤θ-m
     ·have d0:18*(u-m)+a+12*d+3*y+3*i+3*((m+1)/2)≤D:=by dsimp[D];omega
      by_cases a0:a=0
      ·have:=plus a0;omega
      ·omega
     ·have d0:18*(u-m)+6*θ+a+3*h+6*i-6*y≤D:=by dsimp[D];omega
      by_cases ii:i=1
      ·omega
      ·have save:=sb (by omega);omega
    ·have wg:w≤m-g:=by clear * - hg gg;dsimp[w];omega
     by_cases large:3*m≤2*θ
     ·have d0:18*(u-m)+4*a+4*d-y+8*g≤D:=by dsimp[D];omega
      by_cases a0:a=0
      ·have:=plus a0;omega
      by_cases bb:b=1
      ·have hhg:=(at_node (by omega)).1
       by_cases gp:0< g<;>omega
      ·have save:=sb (by omega);omega
     obtain ⟨eq,g4⟩:=uBBv p (by omega)
     clear eq
     by_cases pa:θ-(m+1)/2≤a
     ·have d0:18*(u-m)+a+3*h+6*i≤D:=by dsimp[D];omega
      clear g4
      by_cases a0:a=0
      ·have:=plus a0;omega
      by_cases ii:i=1
      ·omega
      ·have save:=sb (by omega);rcases p.source with y0|y0 <;> omega
     ·have g6:m+(m+1)/2+i-2*d-1≤6*g:=by omega
      have d0:18*(u-m)+4*a+4*d+3*y+4*i-4≤D:=by dsimp[D];omega
      clear g4
      by_cases a0:a=0
      ·have:=plus a0;omega
      by_cases ii:i=1
      ·omega
      ·have save:=sb (by omega);omega
   ·by_cases mn:m=0
    ·apply first;dsimp[w];omega
    have d0:18*u-12*m+a+9*h+12*i-6≤D:=by dsimp[D,w];omega
    omega
  ·dsimp[D]
   by_cases a0:a=0
   ·have:=plus a0;omega
   ·omega
 ·dsimp[D,w]
  by_cases a0:a=0
  ·have:=plus a0;omega
  ·omega
