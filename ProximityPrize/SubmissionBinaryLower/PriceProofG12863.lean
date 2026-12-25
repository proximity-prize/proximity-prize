import ProximityPrize.SubmissionBinaryLower.LocalG128At128x65
import ProximityPrize.SubmissionBinaryLower.PointG12863
import ProximityPrize.SubmissionBinaryLower.PointG128Aux63
import ProximityPrize.SubmissionBinaryLower.PointG128Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG128y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeG128y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<278761000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,duo⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine:=band.fine (by decide)
  have p1:=prices ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨11330132400,7226699137,-23114238005,4720146739,6836977623,-10560988862,-2934514811,160831897,185315252,6096469778,47919821,960,-3640871207,2120,333102028,34905702,244860902⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q0:=prices ⟨583451,536198,-597316,150000,343485,-35677,-101071,0,16162,3126,9013,62088,-188624,0,18737,12488,8468⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128a62p0⟩
  norm_num[Line53.total,Line53.offset] at q0
  have new0:=prices ⟨17624901,17822898,-16741340,3764717,10067647,-5465819,-2839902,0,150000050,8375545,251652,2045821,-5357954,150000000,508031,100735,335964⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_0_63⟩
  norm_num[Line53.total,Line53.offset] at new0
  have new1:=prices ⟨17442149,17883847,-16799001,4145622,9734191,-5063070,-2903155,0,150000050,8549311,252514,1686142,-5276515,150000000,522945,335806,241930⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_1_63⟩
  norm_num[Line53.total,Line53.offset] at new1
  have new2:=prices ⟨17990050,17701117,-16626131,4262410,9475149,-13736960,-2879602,0,385246,50,249928,2052059,-5107979,0,486639,333924,239967⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_2_63⟩
  norm_num[Line53.total,Line53.offset] at new2
  have new3:=prices ⟨17687608,17801984,-16721555,3835024,9981059,-13815484,-2942921,0,480438,16721705,251356,2006372,-5237895,0,479744,78497,342609⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_3_63⟩
  norm_num[Line53.total,Line53.offset] at new3
  have new4:=prices ⟨18001552,17697281,-16622502,4173165,9561409,-13733973,-2982692,0,444628,16622652,249874,2053796,-5104558,0,488341,304742,248558⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_4_63⟩
  norm_num[Line53.total,Line53.offset] at new4
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r6,fit65.high,mn,band.cap,band.cc,band.xx,p1,fine,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p10,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r4,fit65.high,mn,band.cap,band.cc,band.xx,p1,fine,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.area,mn,band.cap,band.cc,band.xx,p1,fine,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.area,mn,band.cap,band.cc,band.xx,p1,fine,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,p2,q0,new0,fee,i0,i1,i2,i3,i4]
    ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.xx,p2,q0,new0,fee,i0,i1,i2,i3]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cc,band.xx,p2,q0,new3,fee,i0,i1]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cc,band.xx,p2,new3,fee,i1,i2]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,p2,new3,fee,i1,i2]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cc,band.xx,p2,crs3,new3,fine,fee,i0]
   ·rw[max_eq_right cut] at fee
    rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·linarith only[b.n0,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,ri,p2,q0,new1,fee,i0,i1,i2,i3,i4]
    ·linarith only[b.n0,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,ri,band.xx,p2,q0,new1,fee,i0,i1,i2,i3]
    ·linarith only[b.n0,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,ri,mn,band.cc,band.xx,p2,q0,new4,fee,i0,i1]
    ·linarith only[b.n0,b.p9,b.p10,b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,ri,mn,band.cc,band.xx,p2,q0,crs3,new4,fee,i1,i2]
    ·linarith only[b.n0,b.p9,b.p10,b.p14,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,ri,band.cc,band.xx,p2,q0,new4,fee,i0,i2]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,ri,mn,band.cc,band.xx,p2,crs3,new2,fine,fee,i0]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·cases sel with
   | psi =>
     simp only[MixFee62] at mfee
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee
      have mixploc6:=duo ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804 ⟨by decide,by decide,by decide,cLocalG128At128x65_6⟩
      norm_num[Line53.total,Line53.offset] at mixploc6
      have mixploc9:=duo ⟨1834375331,1834375331,-1723441011,374817038,1048958641,-1423759679,-269648316,0,28788253,5000,25902847,94901139,-565719207,100,54622078,0,27456196⟩ 16688521 ⟨by decide,by decide,by decide,cLocalG128At128x65_9⟩
      norm_num[Line53.total,Line53.offset] at mixploc9
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n1,b.p10,b.p11,b.p15,b.p16,b.op1,b.tn,b.sn,b.ht,b.ha,b.ixn,b.r4,b.r6,u0,p2,jn,lm,gn,gm,failure,fee,mixploc6,i0,i1,i2,i3,i4]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.tn,b.sn,b.ht,b.ha,b.r4,b.r6,u0,band.xx,p2,jn,lm,gn,gm,failure,fee,mixploc6,i0,i1,i2,i3]
      ·linarith only[mfee,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.tn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixploc6,i0,i1]
      ·linarith only[mfee,b.n1,b.p9,b.p15,b.p16,b.op1,b.tn,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixploc6,i1,i2]
      ·linarith only[mfee,b.n1,b.p14,b.p15,b.p16,b.op1,b.bn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixploc6,i0,i2]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p2,fine,jn,lm,gn,gm,failure,fee,mixploc9,i0]
     ·rw[max_eq_right cut] at fee mfee
      have mixploc1:=duo ⟨1752136721,1785732728,-1677375912,390810479,995062149,311086734,-286522328,0,15000000020,10,25213514,188345043,-533136835,15000010000,51389283,0,11355087⟩ 37565320 ⟨by decide,by decide,by decide,cLocalG128At128x65_1⟩
      norm_num[Line53.total,Line53.offset] at mixploc1
      have mixploc7:=duo ⟨1785591692,1850645180,-1738832886,396746604,1039694916,-1436425521,-286540127,0,39194404,1770546081,26133136,38759511,-563877528,100,55899316,0,9947103⟩ 41793723 ⟨by decide,by decide,by decide,cLocalG128At128x65_7⟩
      norm_num[Line53.total,Line53.offset] at mixploc7
      have mixploc8:=duo ⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩ 44174863 ⟨by decide,by decide,by decide,cLocalG128At128x65_8⟩
      norm_num[Line53.total,Line53.offset] at mixploc8
      have mixploc10:=duo ⟨1809478829,1842678572,-1731296182,395033048,1035206584,-1430223632,-285302699,0,39025186,1731304182,26020374,38592290,-561443253,100,55658002,0,9904089⟩ 41613407 ⟨by decide,by decide,by decide,cLocalG128At128x65_10⟩
      norm_num[Line53.total,Line53.offset] at mixploc10
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,u0,ri,p2,jn,lm,gn,gm,failure,fee,mixploc7,i0,i1,i2,i3,i4]
      ·linarith only[mfee,b.n1,b.p15,b.op1,b.bn,b.un,b.sn,b.ha,b.hb,b.hm,b.ixn,u0,ri,band.xx,p2,jn,lm,gn,failure,fee,mixploc7,mixploc10,i0,i1,i2,i3]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.sn,b.hb,b.r4,u0,ri,mn,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixploc7,mixploc10,i0,i1]
      ·linarith only[mfee,b.n1,b.p8,b.p9,b.p11,b.p15,b.op1,b.bn,b.tn,b.sn,b.hb,b.r4,u0,ri,mn,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixploc10,i1,i2]
      ·linarith only[mfee,b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.op1,b.bn,b.tn,b.sn,b.hb,b.r4,u0,ri,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixploc10,i0,i2]
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.op1,b.bn,b.sn,b.hb,b.r4,u0,ri,mn,band.cc,band.xx,p2,fine,jn,lm,gn,gm,failure,fee,mixploc8,i0]
   | aux =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130 ⟨by decide,by decide,by decide,mixG128_aux_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17811183,17760771,-16682566,5538097,8245902,-13783400,-762262,0,3049343,16682716,250772,2338209,-7434229,1629202,466001,308541,63522⟩ 271530 ⟨by decide,by decide,by decide,mixG128_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.r4,u0,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1,i3,i4]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r4,b.r6,u0,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1,i3]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.p17,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hm,b.r6,u0,mn,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i1,i2]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hm,b.r6,u0,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i1,i2]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.p17,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cc,band.xx,p2,fine,jn,lm,gn,gm,failure,fee,mixp0,i0]
     ·rw[max_eq_right cut] at fee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p11,b.p14,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,u0,ri,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1,i3,i4]
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p11,b.p14,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,u0,ri,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1,i3]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.r4,u0,ri,mn,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1]
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.ixn,u0,ri,mn,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i1,i2]
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p10,b.p11,b.p14,b.p15,b.op1,b.sn,b.ht,b.ha,b.ixn,u0,ri,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i1,i2]
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.r4,u0,ri,mn,band.cc,band.xx,p2,fine,jn,lm,gn,gm,failure,fee,mixp0,i0]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0 ⟨by decide,by decide,by decide,mixG128_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      have mixploc2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n0,b.n3,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.sn,b.ha,b.ixn,b.r6,u0,fit65.range,p2,jn,ln,gn,gm,failure,fee,mixploc2,i0,i1,i2,i3,i4]
      ·linarith only[mfee,b.n0,b.n3,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.sn,b.ha,b.ixn,b.r6,u0,fit65.range,band.xx,p2,jn,ln,gn,gm,failure,fee,mixploc2,i0,i1,i2,i3]
      ·linarith only[mfee,b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.r0,b.r4,b.r6,u0,fit65.range,mn,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,mixploc2,i0,i1]
      ·linarith only[mfee,b.n0,b.n3,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,mixploc2,i1,i2]
      ·linarith only[mfee,b.n0,b.n3,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,mixp0,mixploc2,i2]
      ·linarith only[mfee,b.n0,b.n1,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p2,fine,jn,ln,gm,failure,fee,mixp0,i0]
     ·rw[max_eq_right cut] at fee
      have mixploc2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n0,b.n3,b.p15,b.op1,b.sn,b.ha,b.hb,b.hm,b.ixn,u0,fit65.range,p2,jn,ln,gn,gm,failure,fee,cut,mixploc2,i0,i1,i2,i3,i4]
      ·linarith only[mfee,b.n0,b.n3,b.p15,b.op1,b.sn,b.ha,b.hb,b.hm,b.ixn,u0,fit65.range,band.xx,p2,jn,ln,gn,gm,failure,fee,cut,mixploc2,i0,i1,i2,i3]
      ·linarith only[mfee,b.n0,b.n3,b.p15,b.op1,b.sn,b.ha,b.hb,b.hm,b.ixn,u0,fit65.range,mn,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,cut,mixploc2,i0,i1]
      ·linarith only[mfee,b.n0,b.n3,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,mn,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,cut,mixploc2,i1,i2]
      ·linarith only[mfee,b.n0,b.n3,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,mn,band.cc,band.xx,p2,jn,ln,gm,failure,fee,cut,mixploc2,i0,i2]
      ·linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,mn,band.cc,band.xx,p2,fine,jn,ln,gm,failure,fee,cut,mixp0,i0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.range,mn,band.cap,band.cc,band.xx,p2,q0,fine,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.hm,b.r4,fit65.range,ri,mn,band.cap,band.cc,band.xx,p2,q0,jt,ln,lm,gn,failure,fee]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p9,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,b.r6,mn,band.cap,band.cc,band.xx,p2,fine,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r4,ri,mn,band.cap,band.cc,band.xx,p2,jt,jo,ln,lm,gn,failure,fee]
