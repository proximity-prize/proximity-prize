import ProximityPrize.SubmissionBinaryLower.Pay69PriceFixG128
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofG12863N0
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofG12863N1
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofG12863N2
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.LocalG128At128x65
import ProximityPrize.SubmissionBinaryLower.PointG12863
import ProximityPrize.SubmissionBinaryLower.PointG128Aux63
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG128y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeG128y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279683000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
    ·have sale690:=prices ⟨1000003000,979067899,-939808584,209507160,558129217,-767620377,-146099088,0,18579253,5000,13957234,20000006000,-303493879,100,29598393,8403012,17766363⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashG128x68p57f27873d0⟩
     norm_num[Line53.total,Line53.offset] at sale690
     linarith only[band.cc,band.xx,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.ixn,b.r6,fee,mn,fine,p2,dt0,i0,sale690]
   ·rw[max_eq_right cut] at fee
    rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·have sale690:=prices ⟨1000003000,979067899,-939808584,226235203,541401174,-767620377,-155777000,0,24974362,939816584,13957234,20703202,-296904149,100,30195231,19765492,12981417⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashG128x68pbcabe24ee9⟩
     norm_num[Line53.total,Line53.offset] at sale690
     linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,crs3,ri,fee,p2,i0,i1,i2,i3,i4,sale690]
    ·have sale690:=prices ⟨1000003000,979067899,-939808584,226235203,541401174,-767620377,-155777000,0,24974362,939816584,13957234,20703202,-296904149,100,30195231,19765492,12981417⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashG128x68pbcabe24ee9⟩
     norm_num[Line53.total,Line53.offset] at sale690
     linarith only[band.xx,b.n0,b.n1,b.p9,b.p10,b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,crs3,ri,fee,p2,i0,i1,i2,i3,sale690]
    ·have sale690:=prices ⟨1000003000,979067899,-939808584,226235203,541401174,-767620377,-155777000,0,24974362,939816584,13957234,20703202,-296904149,100,30195231,19765492,12981417⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashG128x68pbcabe24ee9⟩
     norm_num[Line53.total,Line53.offset] at sale690
     linarith only[band.cc,band.xx,b.n0,b.n1,b.p9,b.p10,b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,crs3,ri,fee,mn,p2,i0,i1,sale690]
    ·have sale690:=prices ⟨1000003000,979067899,-939808584,226235203,541401174,-767620377,-155777000,0,24974362,939816584,13957234,20703202,-296904149,100,30195231,19765492,12981417⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashG128x68pbcabe24ee9⟩
     norm_num[Line53.total,Line53.offset] at sale690
     linarith only[band.cc,band.xx,b.n0,b.n1,b.p9,b.p10,b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,crs3,ri,fee,mn,p2,i1,i2,sale690]
    ·have sale690:=prices ⟨1000003000,979067899,-939808584,226235203,541401174,-767620377,-155777000,0,24974362,939816584,13957234,20703202,-296904149,100,30195231,19765492,12981417⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashG128x68pbcabe24ee9⟩
     norm_num[Line53.total,Line53.offset] at sale690
     linarith only[band.cc,band.xx,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,crs3,ri,fee,p2,i0,i2,sale690]
    ·have sale690:=prices ⟨1000003000,979067899,-939808584,231119387,536516990,-767620377,-149924700,0,21613038,5000,13957234,20000006000,-297022631,100,30095226,21401400,12493725⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashG128x68pbce202b0fb⟩
     norm_num[Line53.total,Line53.offset] at sale690
     linarith only[band.cc,band.xx,b.n0,b.n1,b.p9,b.p10,b.p15,b.bn,b.dn,b.un,b.sn,b.hm,b.ixn,crs3,ri,fee,mn,fine,p2,dt0,i0,sale690]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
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
      ·have sale690:=duo ⟨346745692,254693667,-353203072,70069812,219818089,-289871901,-55181758,0,9071115,548877486,5890483,8740577,-117661840,100,11300350,0,5924086⟩ 3191611 ⟨by decide,by decide,by decide,by exact cashG128x68pcc8b6ef431⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.r0,b.r6,u0,fee,p2,jn,lm,gn,failure,mfee,i0,i1,i2,i3,i4,sale690]
      ·have sale690:=duo ⟨346745692,254693667,-353203072,70069812,219818089,-289871901,-55181758,0,9071115,548877486,5890483,8740577,-117661840,100,11300350,0,5924086⟩ 3191611 ⟨by decide,by decide,by decide,by exact cashG128x68pcc8b6ef431⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[band.xx,b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,u0,fee,p2,jn,lm,gn,failure,mfee,i0,i1,i2,i3,sale690]
      ·have sale690:=duo ⟨346745692,254693667,-353203072,70069812,219818089,-289871901,-55181758,0,9071115,548877486,5890483,8740577,-117661840,100,11300350,0,5924086⟩ 3191611 ⟨by decide,by decide,by decide,by exact cashG128x68pcc8b6ef431⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,fee,mn,p2,jn,lm,gn,gm,failure,mfee,i0,i1,sale690]
      ·have sale690:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.p8,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,fee,mn,p2,jn,lm,gn,gm,failure,mfee,i1,i2,sale690]
      ·have sale690:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.p8,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,fee,p2,jn,lm,gn,gm,failure,mfee,i1,i2,sale690]
      ·have aff68_0:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,cashG128x68pba7eeb91ab⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n0,b.n3,b.p8,b.p15,b.p16,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,band.cc,band.xx,u0,fee,mn,fine,p1,jn,lm,gn,gm,failure,mfee,mixploc9,i0,aff68_0]
     ·rw[max_eq_right cut] at fee mfee
      have mixploc1:=duo ⟨1752136721,1785732728,-1677375912,390810479,995062149,311086734,-286522328,0,15000000020,10,25213514,188345043,-533136835,15000010000,51389283,0,11355087⟩ 37565320 ⟨by decide,by decide,by decide,cLocalG128At128x65_1⟩
      norm_num[Line53.total,Line53.offset] at mixploc1
      have mixploc7:=duo ⟨1785591692,1850645180,-1738832886,396746604,1039694916,-1436425521,-286540127,0,39194404,1770546081,26133136,38759511,-563877528,100,55899316,0,9947103⟩ 41793723 ⟨by decide,by decide,by decide,cLocalG128At128x65_7⟩
      norm_num[Line53.total,Line53.offset] at mixploc7
      have mixploc8:=duo ⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩ 44174863 ⟨by decide,by decide,by decide,cLocalG128At128x65_8⟩
      norm_num[Line53.total,Line53.offset] at mixploc8
      have mixploc10:=duo ⟨1809478829,1842678572,-1731296182,395033048,1035206584,-1430223632,-285302699,0,39025186,1731304182,26020374,38592290,-561443253,100,55658002,0,9904089⟩ 41613407 ⟨by decide,by decide,by decide,cLocalG128At128x65_10⟩
      norm_num[Line53.total,Line53.offset] at mixploc10
      have pG690:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
      norm_num[Line53.total,Line53.offset] at pG690
      have pG691:=duo ⟨354804608,252005935,-350660378,75426437,212369103,-287779541,-54487467,0,7253747,350668378,5852440,8534891,-116346527,100,11793789,0,1394870⟩ 9437257 ⟨by decide,by decide,by decide,cashG128x68pa3edb7a9d0⟩
      norm_num[Line53.total,Line53.offset] at pG691
      have pG692:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,cashG128x68pbb416f52ec⟩
      norm_num[Line53.total,Line53.offset] at pG692
      have pG693:=duo ⟨1660271081,1200317896,-1667240063,355173458,1013116031,-1368273489,-265343617,0,39054142,2259356318,27812778,41250345,-547497431,100,53797982,0,7300436⟩ 44434597 ⟨by decide,by decide,by decide,cost128G69at148⟩
      norm_num[Line53.total,Line53.offset] at pG693
      have pG694:=duo ⟨1657809279,1201138933,-1668016794,358648643,1010280011,-1368912654,-259546257,0,34743297,1698210929,27824399,40557854,-553123009,100,55977368,0,6677761⟩ 44853281 ⟨by decide,by decide,by decide,cost128G69at2048⟩
      norm_num[Line53.total,Line53.offset] at pG694
      rcases band.envelope128 rfl with ⟨r71,gm69,mass69⟩
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n0,b.p15,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,fit65.gap,u0,ri,fee,p2,jn,lm,gn,failure,mfee,mixploc7,i0,i1,i2,i3,i4,aff68_0,pG693]
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have newA:=r71 i0
       right;left;linarith only[b.n0,b.p8,b.p15,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,fit65.gap,band.xx,u0,ri,fee,p2,jn,lm,gn,failure,mfee,mixploc10,i0,i2,i3,aff68_0,pG693,newA]
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.p8,b.p9,b.p15,b.dn,b.sn,b.ha,b.hb,b.r0,fit65.gap,band.cc,band.xx,u0,ri,fee,mn,p2,jn,ln,lm,gn,failure,mfee,mixploc10,i0,i1,aff68_0,pG693]
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       rcases gm69 with lo|hi|newA|⟨newA,q⟩
       ·linarith only[i0,lo]
       ·linarith only[i1,hi]
       ·right;left;linarith only[b.n0,b.p8,b.p9,b.p15,b.sn,b.ha,b.hb,b.r0,band.cc,band.xx,u0,fee,mn,p1,jn,lm,gn,gm,failure,mfee,mixploc10,i0,aff68_0,pG692,pG693,newA]
       rcases q with ⟨newC,newB⟩|⟨newC,newB⟩|⟨newC,newB⟩|⟨newC,newB⟩|⟨newC,newB⟩
       ·right;left;linarith only[b.n0,b.p15,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,u0,fee,p1,jn,lm,gn,failure,mfee,mixploc10,aff68_0,pG692,pG694,newA,newB,newC]
       ·right;left;linarith only[b.n0,b.p8,b.p11,b.p15,b.dn,b.sn,b.ha,b.hb,b.ixn,band.cc,band.xx,u0,fee,p1,jn,lm,gn,failure,mfee,mixploc10,aff68_0,pG692,pG694,newA,newB,newC]
       ·right;left;linarith only[b.n0,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,mfee,mixploc10,aff68_0,pG692,pG694,newA,newB,newC]
       ·right;left;linarith only[b.n0,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,mfee,mixploc10,aff68_0,pG692,pG694,newA,newB,newC]
       ·right;left;linarith only[b.n0,b.p8,b.p9,b.p15,b.sn,b.hb,b.r0,b.r4,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,mfee,mixploc10,aff68_0,pG692,pG694,newA,newB,newC]
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have aff68_1:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,cashG128x68pba7eeb91ab⟩
       norm_num[Line53.total,Line53.offset] at aff68_1
       have sale690:=duo ⟨354804608,252005935,-350660378,75426437,212369103,-287779541,-54487467,0,7253747,350668378,5852440,8534891,-116346527,100,11793789,0,1394870⟩ 9437257 ⟨by decide,by decide,by decide,by exact cashG128x68pa3edb7a9d0⟩
       norm_num[Line53.total,Line53.offset] at sale690
       have sale691:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
       norm_num[Line53.total,Line53.offset] at sale691
       rcases mass69 with lo|newA|newA
       ·linarith only[lo,i0]
       ·right;left;linarith only[b.p8,b.p9,b.p15,b.sn,b.ha,b.hb,b.r0,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,mfee,mixploc10,i0,i2,aff68_0,sale690,sale691,pG694,newA]
       ·linarith only[i1,newA]
      ·have aff68_0:=duo ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ 46951184 ⟨by decide,by decide,by decide,cashG128x68p30fd66c929⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have aff68_1:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,cashG128x68pba7eeb91ab⟩
       norm_num[Line53.total,Line53.offset] at aff68_1
       rcases mass69 with lo|newA|newA
       ·linarith only[lo,i0]
       ·right;left;linarith only[b.p8,b.p9,b.p15,b.tn,b.sn,b.ha,b.hb,b.r0,band.cc,band.xx,u0,fee,mn,p1,jn,lm,gn,gm,failure,mfee,mixploc10,i0,pG690,pG692,pG691,newA]
       ·right;left;linarith only[b.n3,b.p8,b.p9,b.p15,b.dn,b.sn,b.ha,b.hb,b.r0,band.cc,band.xx,u0,fee,mn,fine,p1,jn,ln,lm,gn,failure,mfee,mixploc8,aff68_0,aff68_1,newA]
   | aux =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130 ⟨by decide,by decide,by decide,mixG128_aux_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17811183,17760771,-16682566,5538097,8245902,-13783400,-762262,0,3049343,16682716,250772,2338209,-7434229,1629202,466001,308541,63522⟩ 271530 ⟨by decide,by decide,by decide,mixG128_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.r4,u0,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1,i3,i4]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r4,b.r6,u0,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1,i3]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.p17,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1]
      ·have sale690:=duo ⟨338269380,257520605,-355877459,96929096,195159536,-292072631,4538643,0,87189544,355885459,5930496,18789019,-180294074,167952277,11346267,770611,2183600⟩ 7530052 ⟨by decide,by decide,by decide,by exact cashG128x68p41e19f0c62⟩
       norm_num[Line53.total,Line53.offset] at sale690
       left;linarith only[band.cc,band.xx,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.sn,b.ha,b.hb,b.hm,b.r0,b.r6,u0,fee,mn,p1,jn,lm,gn,gm,failure,mfee,i1,i2,sale690]
      ·have sale690:=duo ⟨338269380,257520605,-355877459,96929096,195159536,-292072631,4538643,0,87189544,355885459,5930496,18789019,-180294074,167952277,11346267,770611,2183600⟩ 7530052 ⟨by decide,by decide,by decide,by exact cashG128x68p41e19f0c62⟩
       norm_num[Line53.total,Line53.offset] at sale690
       left;linarith only[band.cc,band.xx,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.sn,b.ha,b.hb,b.hm,b.r0,b.r6,u0,fee,p1,jn,lm,gn,gm,failure,mfee,i1,i2,i3,sale690]
      ·have sale690:=duo ⟨338269380,257520605,-355877459,96929096,195159536,-292072631,4538643,0,87189544,355885459,5930496,18789019,-180294074,167952277,11346267,770611,2183600⟩ 7530052 ⟨by decide,by decide,by decide,by exact cashG128x68p41e19f0c62⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,fee,mn,fine,p2,jn,lm,gn,gm,failure,mfee,cut,i0,sale690]
     ·rw[max_eq_right cut] at fee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·left;linarith only[mfee,b.n0,b.n1,b.p8,b.p11,b.p14,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,u0,ri,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1,i3,i4]
      ·left;linarith only[mfee,b.n0,b.n1,b.p8,b.p11,b.p14,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,u0,ri,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1,i3]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.r4,u0,ri,mn,band.cc,band.xx,p2,jn,lm,gn,gm,failure,fee,mixp1,i0,i1]
      ·have sale690:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,by exact cashG128x68p4d70966041⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,ri,fee,mn,p2,jn,lm,gn,gm,failure,mfee,i1,i2,sale690]
      ·have sale690:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,by exact cashG128x68p4d70966041⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,ri,fee,p2,jn,lm,gn,gm,failure,mfee,i0,i2,sale690]
      ·have sale690:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,by exact cashG128x68p4d70966041⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,ri,fee,mn,fine,p2,jn,lm,gn,gm,failure,mfee,i0,sale690]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0 ⟨by decide,by decide,by decide,mixG128_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      have mixploc2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·left;linarith only[mfee,b.n0,b.n3,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.sn,b.ha,b.ixn,b.r6,u0,fit65.range,p2,jn,ln,gn,gm,failure,fee,mixploc2,i0,i1,i2,i3,i4]
      ·left;linarith only[mfee,b.n0,b.n3,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.sn,b.ha,b.ixn,b.r6,u0,fit65.range,band.xx,p2,jn,ln,gn,gm,failure,fee,mixploc2,i0,i1,i2,i3]
      ·left;linarith only[mfee,b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.r0,b.r4,b.r6,u0,fit65.range,mn,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,mixploc2,i0,i1]
      ·left;linarith only[mfee,b.n0,b.n3,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,mixploc2,i1,i2]
      ·left;linarith only[mfee,b.n0,b.n3,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,mixp0,mixploc2,i2]
      ·left;linarith only[mfee,b.n0,b.n1,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p2,fine,jn,ln,gm,failure,fee,mixp0,i0]
     ·rw[max_eq_right cut] at fee
      have mixploc2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·left;linarith only[mfee,b.n0,b.n3,b.p15,b.op1,b.sn,b.ha,b.hb,b.hm,b.ixn,u0,fit65.range,p2,jn,ln,gn,gm,failure,fee,cut,mixploc2,i0,i1,i2,i3,i4]
      ·left;linarith only[mfee,b.n0,b.n3,b.p15,b.op1,b.sn,b.ha,b.hb,b.hm,b.ixn,u0,fit65.range,band.xx,p2,jn,ln,gn,gm,failure,fee,cut,mixploc2,i0,i1,i2,i3]
      ·left;linarith only[mfee,b.n0,b.n3,b.p15,b.op1,b.sn,b.ha,b.hb,b.hm,b.ixn,u0,fit65.range,mn,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,cut,mixploc2,i0,i1]
      ·left;linarith only[mfee,b.n0,b.n3,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,mn,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,cut,mixploc2,i1,i2]
      ·left;linarith only[mfee,b.n0,b.n3,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,mn,band.cc,band.xx,p2,jn,ln,gm,failure,fee,cut,mixploc2,i0,i2]
      ·left;linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,mn,band.cc,band.xx,p2,fine,jn,ln,gm,failure,fee,cut,mixp0,i0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.range,mn,band.cap,band.cc,band.xx,p2,q0,fine,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.hm,b.r4,fit65.range,ri,mn,band.cap,band.cc,band.xx,p2,q0,jt,ln,lm,gn,failure,fee]
