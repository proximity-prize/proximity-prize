import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG12863x116
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG12863x189hh0u0r1
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG12863x201
import ProximityPrize.SubmissionBinaryLower.PriceH70Other128
import ProximityPrize.SubmissionBinaryLower.PriceH70Pay128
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
 (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<280606000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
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
    ·have extra71x0:=prices ⟨9790651988,9790651988,-9398112841,2061558050,5614646118,-7676203768,-1511907223,0,216897007,8439392424,139567346,30000000200,-3036124951,10,296325392,71139920,181933758⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG12863x66y0r11⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     linarith only[crs3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.r6,band.cc,band.xx,fee,mn,p2,db0,dt0,du0,ix0,i1,i2,extra71x0]
    ·have extra71x0:=prices ⟨9790651988,9790651988,-9398112841,2061558050,5614646118,-7676203768,-1511907223,0,216897007,8439392424,139567346,30000000200,-3036124951,10,296325392,71139920,181933758⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG12863x66y0r11⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     linarith only[crs3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.bn,b.dn,b.r6,band.cc,band.xx,fee,p2,dt0,du0,ix0,i0,i2,extra71x0]
    ·cases sel with
     | psi =>
       simp only[MixFee62] at mfee
       rw[max_eq_left cut] at mfee
       have ct70a0:=duo ⟨1834375331,1834375331,-1723441011,374817038,1048958641,-1423759679,-269648316,0,28788253,5000,25902847,94901139,-565719207,100,54622078,0,27456196⟩ 16688521 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_9⟩
       norm_num[Line53.total,Line53.offset] at ct70a0
       have ct70a2:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,by exact cashG128x68pba7eeb91ab⟩
       norm_num[Line53.total,Line53.offset] at ct70a2
       linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.gap,band.cc,band.xx,fee,mn,fine,p2,i0,mfee,ct70a0,ct70a2,b.hz]
     | aux =>
       simp only[MixFee62] at mfee
       have ct70a0:=duo ⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩ 15990174 ⟨by decide,by decide,by decide,by exact exPayG128at219⟩
       norm_num[Line53.total,Line53.offset] at ct70a0
       linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.gap,band.cc,band.xx,fee,fine,p1,p2,i0,mfee,ct70a0,b.hz]
     | skip =>
       simp only[MixFee62] at mfee
       have ct70a0:=duo ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0 ⟨by decide,by decide,by decide,by exact exPayG128Skip⟩
       norm_num[Line53.total,Line53.offset] at ct70a0
       have qfine128:=band.fine (by omega)
       have extra71x0:=duo ⟨1000003000,979067899,-939808584,200856165,566780212,-380110302,-232840578,0,67033600,5000,13957234,934592194,-222071168,100,1733688,26931873,14927422⟩ 0 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x125⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       linarith only[fit65.gap,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.r6,band.cc,band.xx,fee,p2,dt0,du0,ix0,i0,ct70a0,band.mn,qfine128,extra71x0]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
      simp only[MixFee62] at mfee
      rw[max_eq_right cut] at mfee
      have qp0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
      norm_num[Line53.total,Line53.offset] at qp0
      have qp1:=duo ⟨1785591692,1850645180,-1738832886,396746604,1039694916,-1436425521,-286540127,0,39194404,1770546081,26133136,38759511,-563877528,100,55899316,0,9947103⟩ 41793723 ⟨by decide,by decide,by decide,cLocalG128At128x65_7⟩
      norm_num[Line53.total,Line53.offset] at qp1
      have qp2:=duo ⟨1809478829,1842678572,-1731296182,395033048,1035206584,-1430223632,-285302699,0,39025186,1731304182,26020374,38592290,-561443253,100,55658002,0,9904089⟩ 41613407 ⟨by decide,by decide,by decide,cLocalG128At128x65_10⟩
      norm_num[Line53.total,Line53.offset] at qp2
      have qp3:=duo ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ 46951184 ⟨by decide,by decide,by decide,cashG128x68p30fd66c929⟩
      norm_num[Line53.total,Line53.offset] at qp3
      have qp4:=duo ⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩ 44174863 ⟨by decide,by decide,by decide,cLocalG128At128x65_8⟩
      norm_num[Line53.total,Line53.offset] at qp4
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.gap,ri,fee,p2,i0,i1,i2,i3,i4,mfee,qp0,qp1]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.gap,band.xx,ri,fee,p2,i0,i1,i2,i3,mfee,qp0,qp2]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.gap,band.cc,band.xx,ri,fee,mn,p2,i0,i1,mfee,qp0,qp2]
      ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.gap,band.cc,band.xx,ri,fee,mn,p2,i1,i2,mfee,qp0,qp2]
      ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.gap,band.cc,band.xx,ri,fee,p2,i0,i2,mfee,qp0,qp2]
      ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.gap,band.cc,band.xx,ri,fee,mn,fine,p2,i0,mfee,qp3,qp4]
    | aux =>
      simp only[MixFee62] at mfee
      have qp0:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,cashG128x68p4d70966041⟩
      norm_num[Line53.total,Line53.offset] at qp0
      have qp1:=duo ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130 ⟨by decide,by decide,by decide,mixG128_aux_0_63⟩
      norm_num[Line53.total,Line53.offset] at qp1
      have qp2:=duo ⟨17811183,17760771,-16682566,5538097,8245902,-13783400,-762262,0,3049343,16682716,250772,2338209,-7434229,1629202,466001,308541,63522⟩ 271530 ⟨by decide,by decide,by decide,mixG128_aux_1_63⟩
      norm_num[Line53.total,Line53.offset] at qp2
      have extra71x0:=duo ⟨1000003000,979067899,-939808584,313045910,454590467,-304331913,-48861516,0,118939880,5000,13957234,970486852,-405206034,69107540,29721463,25637148,4071793⟩ 11517907 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x116⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      linarith only[crs3,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.dn,band.cap,band.cc,band.xx,fee,mn,fine,p2,dt0,du0,mfee,qp0,extra71x0]
    | skip =>
      simp only[MixFee62] at mfee
      have qp0:=duo ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0 ⟨by decide,by decide,by decide,mixG128_skip_0_63⟩
      norm_num[Line53.total,Line53.offset] at qp0
      have qp1:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      norm_num[Line53.total,Line53.offset] at qp1
      have qp2:=duo ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0 ⟨by decide,by decide,by decide,exPayG128Skip⟩
      norm_num[Line53.total,Line53.offset] at qp2
      have extra71x0:=duo ⟨1000003000,979067899,-939808584,200856165,566780212,-380110302,-232840578,0,67033600,5000,13957234,934592194,-222071168,100,1733688,26931873,14927422⟩ 0 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x125⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      linarith only[fit65.gap,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,band.cap,band.cc,band.xx,fee,mn,fine,p2,dt0,du0,qp2,extra71x0]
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
      ·have ct125a0:=duo ⟨1547043801,1011242464,-1607962113,298077543,1013650407,-1311711949,-233512471,0,36738612,1607970113,29294073,56496521,-550744685,711601379,54738284,0,25679665⟩ 16780094 ⟨by decide,by decide,by decide,by exact exPayG128at118⟩
       norm_num[Line53.total,Line53.offset] at ct125a0
       right;right;right;left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,mv.core.plain53.r0,u0,fee,p2,jn,lm,gn,gm,failure,mfee,i0,i1,i2,i3,i4,ct125a0,b.hz,jo]
      ·have ct128a0:=duo ⟨1547043801,1011242464,-1607962113,298077543,1013650407,-1311711949,-233512471,0,36738612,1607970113,29294073,56496521,-550744685,711601379,54738284,0,25679665⟩ 16780094 ⟨by decide,by decide,by decide,by exact exPayG128at118⟩
       norm_num[Line53.total,Line53.offset] at ct128a0
       right;right;right;left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,band.xx,u0,fee,p2,jn,lm,gn,gm,failure,mfee,i0,i1,i2,i3,ct128a0,b.hz,jo]
      ·have ct131a0:=duo ⟨1547043801,1011242464,-1607962113,298077543,1013650407,-1311711949,-233512471,0,36738612,1607970113,29294073,56496521,-550744685,711601379,54738284,0,25679665⟩ 16780094 ⟨by decide,by decide,by decide,by exact exPayG128at118⟩
       norm_num[Line53.total,Line53.offset] at ct131a0
       right;right;right;left;linarith only[b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,mv.core.plain53.r0,band.cc,band.xx,u0,fee,mn,p2,jn,ln,lm,gn,gm,failure,mfee,i0,i1,ct131a0,b.hz,jo]
      ·have sale690:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
       norm_num[Line53.total,Line53.offset] at sale690
       have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       right;right;right;right;left
       linarith only[fit65.gap,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.dn,b.sn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mn,p2,jn,lm,gm,failure,mfee,mixploc6,i1,i2,sale690,extra71x0]
      ·have sale690:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
       norm_num[Line53.total,Line53.offset] at sale690
       have qp0:=duo ⟨1547043801,1011242464,-1607962113,298077543,1013650407,-1311711949,-233512471,0,36738612,1607970113,29294073,56496521,-550744685,711601379,54738284,0,25679665⟩ 16780094 ⟨by decide,by decide,by decide,exPayG128at118⟩
       norm_num[Line53.total,Line53.offset] at qp0
       have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       right;right;right;right;left
       linarith only[fit65.gap,u0,b.n0,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p2,jn,lm,gm,failure,mfee,mixploc6,i1,i2,sale690,extra71x0]
      ·have aff68_0:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,cashG128x68pba7eeb91ab⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have qp0:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,cashG128x68pbb416f52ec⟩
       norm_num[Line53.total,Line53.offset] at qp0
       have top70: x 15-2*x 19≤3840 ∨ 2*joint+1460≤x 15-2*x 19 ∨ 7936≤x 15-2*x 19:=by
        rcases band.strong128 rfl with h|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨_,_,h|h⟩|h
        all_goals first | exact Or.inr (Or.inr h) | exact Or.inr (Or.inl h) | left;linarith only[h]
       rcases top70 with lo|v1|v0
       ·linarith only[lo,i0]
       ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        right;right;right;right;left
        linarith only[u0,b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,fee,mn,jn,lm,gm,failure,mfee,mixploc9,aff68_0,qp0,v1,extra71x0]
       rcases (band.envelope128 rfl).2.2 with lo|newA|newA
       ·linarith only[lo,i0]
       ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        right;right;right;right;left
        linarith only[u0,b.n0,b.n3,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,fee,mn,jn,lm,gm,failure,mfee,mixploc9,aff68_0,v0,newA,extra71x0]
       ·right;left;linarith only[b.n0,b.n3,b.p15,b.p16,b.p17,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,band.cc,band.xx,u0,fee,mn,fine,p1,jn,lm,gn,gm,failure,mfee,mixploc9,aff68_0,newA]
     ·rw[max_eq_right cut] at fee mfee
      have mixploc1:=duo ⟨1752136721,1785732728,-1677375912,390810479,995062149,311086734,-286522328,0,15000000020,10,25213514,188345043,-533136835,15000010000,51389283,0,11355087⟩ 37565320 ⟨by decide,by decide,by decide,cLocalG128At128x65_1⟩
      norm_num[Line53.total,Line53.offset] at mixploc1
      have mixploc7:=duo ⟨1785591692,1850645180,-1738832886,396746604,1039694916,-1436425521,-286540127,0,39194404,1770546081,26133136,38759511,-563877528,100,55899316,0,9947103⟩ 41793723 ⟨by decide,by decide,by decide,cLocalG128At128x65_7⟩
      norm_num[Line53.total,Line53.offset] at mixploc7
      have mixploc8:=duo ⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩ 44174863 ⟨by decide,by decide,by decide,cLocalG128At128x65_8⟩
      norm_num[Line53.total,Line53.offset] at mixploc8
      have mixploc10:=duo ⟨1809478829,1842678572,-1731296182,395033048,1035206584,-1430223632,-285302699,0,39025186,1731304182,26020374,38592290,-561443253,100,55658002,0,9904089⟩ 41613407 ⟨by decide,by decide,by decide,cLocalG128At128x65_10⟩
      norm_num[Line53.total,Line53.offset] at mixploc10
      have hPay70:=duo ⟨1552101571,1009555645,-1606366320,318955481,991459304,-1310398785,-246420667,0,38645700,2372262046,29270197,43411630,-534608688,100,52231992,0,4882698⟩ 46957073 ⟨by decide,by decide,by decide,hPrice145base⟩
      norm_num[Line53.total,Line53.offset] at hPay70
      have pG691:=duo ⟨354804608,252005935,-350660378,75426437,212369103,-287779541,-54487467,0,7253747,350668378,5852440,8534891,-116346527,100,11793789,0,1394870⟩ 9437257 ⟨by decide,by decide,by decide,cashG128x68pa3edb7a9d0⟩
      norm_num[Line53.total,Line53.offset] at pG691
      have pG692:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,cashG128x68pbb416f52ec⟩
      norm_num[Line53.total,Line53.offset] at pG692
      rcases band.envelope128 rfl with ⟨r71,gm69,mass69⟩
      have top70: x 15-2*x 19≤3840 ∨ 2*joint+1460≤x 15-2*x 19 ∨ 7936≤x 15-2*x 19:=by
       rcases band.strong128 rfl with h|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨_,_,h|h⟩|h
       all_goals first | exact Or.inr (Or.inr h) | exact Or.inr (Or.inl h) | left;linarith only[h]
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·have extra71x0:=duo ⟨3011892738,2600947939,-3258174469,579315896,2055243867,-2634559363,-463904892,0,30000000000,4365491133,65281437,96809596,-1113686091,10,109956181,0,2443975⟩ 108644299 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x189hh0u0r1⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       have extra71x1:=duo ⟨12816883297,3000,-16299609573,2191376432,8768351966,-10959727998,-1936788871,0,379479865,30000000120,310790159,460887872,-4654288401,10,437276320,0,0⟩ 484197220 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x194hh0u0r2⟩
       norm_num[Line53.total,Line53.offset] at extra71x1
       have extra71x2:=duo ⟨24119753800,22821408159,-25096510666,4911151660,15563350517,-20474486177,-3754668539,0,567838602,30000005000,456632531,677170546,-8456010864,100,840560609,0,59803153⟩ 759257675 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x201⟩
       norm_num[Line53.total,Line53.offset] at extra71x2
       right;right;right;right;left
       linarith only[u0,ri,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.r3,b.r4,fee,jn,lm,gn,failure,mfee,i0,i1,i3,extra71x0,extra71x1,extra71x2]
      ·have newA:=r71 i0
       have extra71x0:=duo ⟨3011892738,2600947939,-3258174469,579315896,2055243867,-2634559363,-463904892,0,30000000000,4365491133,65281437,96809596,-1113686091,10,109956181,0,2443975⟩ 108644299 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x189hh0u0r1⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       have extra71x1:=duo ⟨12816883297,3000,-16299609573,2191376432,8768351966,-10959727998,-1936788871,0,379479865,30000000120,310790159,460887872,-4654288401,10,437276320,0,0⟩ 484197220 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x194hh0u0r2⟩
       norm_num[Line53.total,Line53.offset] at extra71x1
       have extra71x2:=duo ⟨24119753800,22821408159,-25096510666,4911151660,15563350517,-20474486177,-3754668539,0,567838602,30000005000,456632531,677170546,-8456010864,100,840560609,0,59803153⟩ 759257675 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x201⟩
       norm_num[Line53.total,Line53.offset] at extra71x2
       right;right;right;right;left
       linarith only[u0,ri,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.r3,b.r4,fee,jn,lm,gn,failure,mfee,i0,i3,newA,extra71x0,extra71x1,extra71x2]
      ·have newA:joint≤161:=by
        rcases band.strong128 rfl with h|⟨_,_,h⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|h <;> linarith only[i0,h]
       have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       have extra71x1:=duo ⟨12816883297,3000,-16299609573,2191376432,8768351966,-10959727998,-1936788871,0,379479865,30000000120,310790159,460887872,-4654288401,10,437276320,0,0⟩ 484197220 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x194hh0u0r2⟩
       norm_num[Line53.total,Line53.offset] at extra71x1
       have extra71x2:=duo ⟨24119753800,22821408159,-25096510666,4911151660,15563350517,-20474486177,-3754668539,0,567838602,30000005000,456632531,677170546,-8456010864,100,840560609,0,59803153⟩ 759257675 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x201⟩
       norm_num[Line53.total,Line53.offset] at extra71x2
       have extra71x3:=duo ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x217⟩
       norm_num[Line53.total,Line53.offset] at extra71x3
       right;right;right;right;left
       linarith only[u0,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,fee,jn,lm,gn,failure,mfee,i0,newA,extra71x0,extra71x1,extra71x2,extra71x3]
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       rcases band.strong128 rfl with lo|⟨eq,_,_⟩|⟨newA,newB,newC⟩|⟨newA,newB,newC⟩|⟨newA,newB,newC⟩|⟨newA,newB,newC⟩|⟨newA,newB,newC⟩|⟨v0,v1,_⟩|hi
       ·linarith only[i0,lo]
       ·linarith only[i0,eq]
       ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        have extra71x1:=duo ⟨12816883297,3000,-16299609573,2191376432,8768351966,-10959727998,-1936788871,0,379479865,30000000120,310790159,460887872,-4654288401,10,437276320,0,0⟩ 484197220 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x194hh0u0r2⟩
        norm_num[Line53.total,Line53.offset] at extra71x1
        have extra71x2:=duo ⟨24119753800,22821408159,-25096510666,4911151660,15563350517,-20474486177,-3754668539,0,567838602,30000005000,456632531,677170546,-8456010864,100,840560609,0,59803153⟩ 759257675 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x201⟩
        norm_num[Line53.total,Line53.offset] at extra71x2
        have extra71x3:=duo ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x217⟩
        norm_num[Line53.total,Line53.offset] at extra71x3
        right;right;right;right;left
        linarith only[u0,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,fee,jn,lm,gn,failure,mfee,i0,newC,extra71x0,extra71x1,extra71x2,extra71x3]
       ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        have extra71x1:=duo ⟨12816883297,3000,-16299609573,2191376432,8768351966,-10959727998,-1936788871,0,379479865,30000000120,310790159,460887872,-4654288401,10,437276320,0,0⟩ 484197220 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x194hh0u0r2⟩
        norm_num[Line53.total,Line53.offset] at extra71x1
        have extra71x2:=duo ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x217⟩
        norm_num[Line53.total,Line53.offset] at extra71x2
        right;right;right;right;left
        linarith only[u0,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,fee,jn,lm,gn,failure,mfee,hPay70,newA,newB,newC,extra71x0,extra71x1,extra71x2]
       ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        have extra71x1:=duo ⟨12816883297,3000,-16299609573,2191376432,8768351966,-10959727998,-1936788871,0,379479865,30000000120,310790159,460887872,-4654288401,10,437276320,0,0⟩ 484197220 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x194hh0u0r2⟩
        norm_num[Line53.total,Line53.offset] at extra71x1
        have extra71x2:=duo ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x217⟩
        norm_num[Line53.total,Line53.offset] at extra71x2
        right;right;right;right;left
        linarith only[u0,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,fee,jn,lm,gn,failure,mfee,hPay70,newA,newC,extra71x0,extra71x1,extra71x2]
       ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        have extra71x1:=duo ⟨12816883297,3000,-16299609573,2191376432,8768351966,-10959727998,-1936788871,0,379479865,30000000120,310790159,460887872,-4654288401,10,437276320,0,0⟩ 484197220 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x194hh0u0r2⟩
        norm_num[Line53.total,Line53.offset] at extra71x1
        have extra71x2:=duo ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x217⟩
        norm_num[Line53.total,Line53.offset] at extra71x2
        right;right;right;right;left
        linarith only[u0,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,fee,jn,lm,gn,failure,mfee,hPay70,newA,newB,newC,extra71x0,extra71x1,extra71x2]
       ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        have extra71x1:=duo ⟨12816883297,3000,-16299609573,2191376432,8768351966,-10959727998,-1936788871,0,379479865,30000000120,310790159,460887872,-4654288401,10,437276320,0,0⟩ 484197220 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x194hh0u0r2⟩
        norm_num[Line53.total,Line53.offset] at extra71x1
        have extra71x2:=duo ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x217⟩
        norm_num[Line53.total,Line53.offset] at extra71x2
        right;right;right;right;left
        linarith only[u0,b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,fee,jn,lm,gn,failure,mfee,hPay70,newA,newC,extra71x0,extra71x1,extra71x2]
       ·have extra71x0:=duo ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x217⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        right;right;right;left
        linarith only[fit65.gap,u0,ri,b.n0,b.p8,b.p9,b.p11,b.p15,b.dn,b.sn,b.ha,b.hb,band.cc,band.xx,band.zn,fee,p2,jn,lm,gn,failure,mfee,mixploc10,i1,aff68_0,v1,extra71x0]
       ·linarith only[i1,hi]
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have aff68_1:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,cashG128x68pba7eeb91ab⟩
       norm_num[Line53.total,Line53.offset] at aff68_1
       have sale690:=duo ⟨354804608,252005935,-350660378,75426437,212369103,-287779541,-54487467,0,7253747,350668378,5852440,8534891,-116346527,100,11793789,0,1394870⟩ 9437257 ⟨by decide,by decide,by decide,by exact cashG128x68pa3edb7a9d0⟩
       norm_num[Line53.total,Line53.offset] at sale690
       have sale691:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
       norm_num[Line53.total,Line53.offset] at sale691
       rcases top70 with lo|v1|hi
       ·linarith only[lo,i0]
       ·have extra71x0:=duo ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x217⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        by_contra! nope71
        obtain ⟨no0,no1,no2,no3,no4,no5⟩:=nope71
        linarith only[crs3,u0,ri,b.n0,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,p2,jn,lm,gn,failure,mfee,i1,aff68_0,v1,extra71x0,no3,no4]
       ·linarith only[i1,hi]
      ·have aff68_0:=duo ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ 46951184 ⟨by decide,by decide,by decide,cashG128x68p30fd66c929⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have aff68_1:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,cashG128x68pba7eeb91ab⟩
       norm_num[Line53.total,Line53.offset] at aff68_1
       rcases top70 with lo|v1|v0
       ·linarith only[lo,i0]
       ·have extra71x0:=duo ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x217⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        right;right;right;left
        linarith only[fit65.gap,u0,ri,b.n0,b.p9,b.p10,b.p15,b.dn,b.sn,b.ha,b.r4,band.cc,band.xx,band.zn,fee,p2,jn,lm,gn,failure,mfee,mixploc10,pG691,aff68_0,v1,extra71x0]
       rcases mass69 with lo|newA|newA
       ·linarith only[lo,i0]
       ·have extra71x0:=duo ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x217⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        right;right;right;left
        linarith only[crs3,u0,ri,b.n0,b.p8,b.p9,b.p15,b.dn,b.sn,b.ha,b.hb,b.r0,band.cc,band.xx,band.zn,fee,p2,jn,lm,gn,failure,mfee,mixploc8,aff68_0,v0,newA,extra71x0]
       ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        have extra71x1:=duo ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x217⟩
        norm_num[Line53.total,Line53.offset] at extra71x1
        right;right;right;left
        linarith only[u0,b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,fee,fine,jn,lm,gn,failure,mfee,mixploc8,aff68_0,newA,extra71x0,extra71x1]
   | aux =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130 ⟨by decide,by decide,by decide,mixG128_aux_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17811183,17760771,-16682566,5538097,8245902,-13783400,-762262,0,3049343,16682716,250772,2338209,-7434229,1629202,466001,308541,63522⟩ 271530 ⟨by decide,by decide,by decide,mixG128_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     have qp1:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,cashG128x68p4d70966041⟩
     norm_num[Line53.total,Line53.offset] at qp1
     have qp2:=duo ⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩ 15990174 ⟨by decide,by decide,by decide,exPayG128at219⟩
     norm_num[Line53.total,Line53.offset] at qp2
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·right;left;linarith only[b.n0,b.n1,b.p8,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,mv.core.plain53.r0,u0,fee,p2,jn,lm,gn,gm,failure,mfee,i0,i1,i3,i4,qp1,b.hz,jo]
      ·right;left;linarith only[b.n0,b.n1,b.p8,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,mv.core.plain53.r0,band.xx,u0,fee,p2,jn,lm,gn,gm,failure,mfee,i0,i1,i3,qp1,b.hz,jo]
      ·right;left;linarith only[b.n1,b.p8,b.p14,b.p15,b.p17,b.op1,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,u0,fee,p2,jn,ln,lm,gm,failure,mfee,i0,i1,qp1,b.hz,jo]
      ·right;left
       linarith only[u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.r0,b.r3,b.r6,band.cc,band.xx,band.zn,fee,p2,jn,lm,gm,failure,mfee,qp1,i1,i2]
      ·right;left
       linarith only[crs3,u0,b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.p17,b.dn,b.sn,b.ha,b.r3,band.cc,band.xx,fee,p2,jn,lm,gm,failure,mfee,qp1,qp2,i1,i2]
      ·right;right;right;left;linarith only[b.n0,b.n1,b.p10,b.p14,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r4,band.cc,band.xx,u0,fee,fine,p2,jn,lm,gn,gm,failure,mfee,i0,qp2,b.hz,jo]
     ·rw[max_eq_right cut] at fee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·right;left;linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.r0,u0,ri,fee,p2,jn,lm,gm,failure,mfee,i0,i1,i3,i4,qp1]
      ·right;left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.op1,b.dn,b.sn,b.ht,b.hb,b.r4,band.xx,u0,ri,fee,p2,jn,lm,gm,failure,mfee,i0,i1,i3,qp1]
      ·right;left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.r0,band.cc,band.xx,u0,ri,fee,mn,p2,jn,lm,gn,gm,failure,mfee,i0,i1,qp1]
      ·have sale690:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,by exact cashG128x68p4d70966041⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,ri,fee,mn,p2,jn,lm,gn,gm,failure,mfee,i1,i2,sale690]
      ·have sale690:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,by exact cashG128x68p4d70966041⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,ri,fee,p2,jn,lm,gn,gm,failure,mfee,i0,i2,sale690]
      ·have sale690:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,by exact cashG128x68p4d70966041⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;right;right;left
       linarith only[u0,ri,b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.op1,b.dn,b.ht,b.r3,b.r4,band.cc,band.xx,fee,mn,fine,p2,jn,lm,gm,failure,mfee,qp2,i0]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0 ⟨by decide,by decide,by decide,mixG128_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have qp0:=duo ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0 ⟨by decide,by decide,by decide,exPayG128Skip⟩
     norm_num[Line53.total,Line53.offset] at qp0
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      have mixploc2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·right;right;right;left
       linarith only[u0,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,fee,jn,lm,gm,failure,qp0,mixploc2,i0,i1,i3,i4,band.mn]
      ·right;right;right;left
       linarith only[u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.xx,fee,jn,lm,gm,failure,qp0,mixploc2,i0,i1,i2,i3]
      ·right;right;right;left
       linarith only[u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,jn,lm,gm,failure,qp0,mixploc2,i0,i1,band.mn]
      ·right;right;right;left
       linarith only[u0,b.n0,b.n3,b.p9,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mn,jn,jo,lm,gm,failure,qp0,mixploc2,i1,i2]
      ·right;left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.hb,b.r0,b.r6,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,mixploc2,i0,i2,qp0]
      ·have qfine128:=band.fine (by omega)
       right;right;right;right;left
       linarith only[crs3,u0,b.n0,b.n1,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mn,p2,jn,lm,gm,failure,mixp0,qp0,i0,qfine128]
     ·rw[max_eq_right cut] at fee
      have mixploc2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·right;right;right;left
       linarith only[u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.r0,b.r4,b.r6,fee,jn,lm,gm,failure,qp0,mixploc2,i0,i1,i3,i4,band.mn]
      ·right;right;right;left
       linarith only[u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.xx,fee,jn,lm,gm,failure,qp0,mixploc2,i0,i1,i2,i3]
      ·right;right;right;left
       linarith only[u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,jn,lm,gm,failure,qp0,mixploc2,i0,i1,band.mn]
      ·right;right;right;left
       linarith only[u0,b.n0,b.n3,b.p8,b.p9,b.p11,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mn,jn,jo,lm,gm,failure,qp0,cut,mixploc2,i1,i2]
      ·right;left
       linarith only[u0,b.n0,b.n3,b.p8,b.p9,b.p11,b.p15,b.dn,b.r0,b.r3,band.cc,band.xx,fee,p1,jn,lm,gm,failure,qp0,cut,mixploc2,i0,i2,band.mn]
      ·right;right;right;left
       linarith only[crs3,u0,b.n0,b.p8,b.p9,b.p11,b.p15,b.dn,b.sn,b.ha,b.hb,band.cc,band.xx,fee,mn,fine,p2,jn,jo,lm,gm,failure,mixp0,qp0,cut,i0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.range,mn,band.cap,band.cc,band.xx,p2,q0,fine,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.hm,b.r4,fit65.range,ri,mn,band.cap,band.cc,band.xx,p2,q0,jt,ln,lm,gn,failure,fee]
