import ProximityPrize.SubmissionBinaryLower.SharpG128r102
import ProximityPrize.SubmissionBinaryLower.PointG12863
import ProximityPrize.SubmissionBinaryLower.PointG128Aux63
import ProximityPrize.SubmissionBinaryLower.PointG128Psi63
import ProximityPrize.SubmissionBinaryLower.PointG128Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG128y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeG128y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277833000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
  have p0:=prices ⟨1430718002,1418070731,-1331662267,336617318,763382922,-456230674,-225754711,0,33392610,0,20000000,161645718,-418381178,2120,41122699,28120528,18836770⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨11330132400,7226699137,-23114238005,4720146739,6836977623,-10560988862,-2934514811,160831897,185315252,6096469778,47919821,960,-3640871207,2120,333102028,34905702,244860902⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q0:=prices ⟨583451,536198,-597316,150000,343485,-35677,-101071,0,16162,3126,9013,62088,-188624,0,18737,12488,8468⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128a62p0⟩
  norm_num[Line53.total,Line53.offset] at q0
  have new0:=prices ⟨17624901,17822898,-16741340,3764717,10067647,-5465819,-2839902,0,150000050,8375545,251652,2045821,-5357954,150000000,508031,100735,335964⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_0_63⟩
  norm_num[Line53.total,Line53.offset] at new0
  have new2:=prices ⟨17990050,17701117,-16626131,4262410,9475149,-13736960,-2879602,0,385246,50,249928,2052059,-5107979,0,486639,333924,239967⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_2_63⟩
  norm_num[Line53.total,Line53.offset] at new2
  have new3:=prices ⟨17687608,17801984,-16721555,3835024,9981059,-13815484,-2942921,0,480438,16721705,251356,2006372,-5237895,0,479744,78497,342609⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_3_63⟩
  norm_num[Line53.total,Line53.offset] at new3
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.p17,b.op3,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r6,mn,band.cap,band.cc,band.xx,p1,fine,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p15,b.op3,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,mn,band.cap,band.cc,band.xx,p1,fine,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op3,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,band.xx,p1,fine,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op3,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p1,fine,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,band.xx,p2,q0,new3,fine,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,ri,mn,band.cap,band.cc,band.xx,p0,p2,q0,new2,fee]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·cases sel with
   | psi =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨17787890,17768539,-16689915,4045171,9744876,-13789447,-2853490,0,258582,50,250882,2021520,-5193974,20,481098,152,112339⟩ 376354 ⟨by decide,by decide,by decide,mixG128_psi_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17816978,17758838,-16680737,3974366,9808129,-13781895,-2959310,0,452867,16680887,250745,2025914,-5182949,20,483286,0,132123⟩ 343457 ⟨by decide,by decide,by decide,mixG128_psi_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,band.cap,p2,new0,jn,lm,gn,failure,fee,i0,i2,i3,i4]
      ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,band.xx,p2,new0,jn,lm,gn,failure,fee,i0,i1,i2,i3]
      ·linarith only[b.n1,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,b.r0,b.r6,u0,mn,band.cc,band.xx,p2,new3,jn,lm,gn,failure,fee,i0,i1]
      ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p2,new3,jn,jt,lm,gn,failure,fee,i1,i2]
      ·linarith only[b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p2,new3,jn,lm,gn,failure,fee,i1,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p2,fine,jn,lm,gn,failure,fee,mixp0,i0]
     ·rw[max_eq_right cut] at fee mfee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.ht,b.r4,u0,band.cap,p2,new0,jn,lm,gn,failure,fee,mixp1,i0,i2,i3,i4]
      ·linarith only[mfee,b.n1,b.p8,b.p9,b.p11,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.r4,u0,band.xx,p2,new0,jn,lm,gn,failure,fee,mixp1,i0,i1,i2,i3]
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,mn,band.cc,band.xx,p2,new3,jn,lm,gn,failure,fee,mixp1,i0,i1]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.ht,b.ixn,b.r4,u0,mn,band.cc,band.xx,p2,new3,jn,lm,gn,failure,fee,mixp1,i1,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p14,b.p15,b.op1,b.dn,b.tn,b.ht,b.ixn,b.r4,u0,band.cc,band.xx,p2,new3,jn,lm,gn,failure,fee,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,u0,mn,band.cc,band.xx,p2,fine,jn,lm,gn,failure,fee,cut,mixp0,i0]
   | aux =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130 ⟨by decide,by decide,by decide,mixG128_aux_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17811183,17760771,-16682566,5538097,8245902,-13783400,-762262,0,3049343,16682716,250772,2338209,-7434229,1629202,466001,308541,63522⟩ 271530 ⟨by decide,by decide,by decide,mixG128_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      linarith only[mfee,b.n1,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,b.r6,u0,mn,band.cap,band.cc,band.xx,p2,jn,lm,gn,failure,fee,mixp0,mixp1]
     ·rw[max_eq_right cut] at fee
      linarith only[mfee,b.n1,b.p9,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.ixn,b.r4,u0,ri,mn,band.cap,band.cc,band.xx,p2,jn,lm,gn,failure,fee,mixp0,mixp1]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0 ⟨by decide,by decide,by decide,mixG128_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.hm,b.r0,b.r4,b.r6,u0,mn,band.cap,band.cc,band.xx,p2,new3,jn,lm,gn,failure,fee,mixp0]
     ·rw[max_eq_right cut] at fee
      have row65:=prices ⟨100000060,100396694,-102414250,23024608,61580506,17821528,-17370498,4,2687427,7178512,1539309,11187686,-32773720,10,3107422,615346,2055344⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpG128r102⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[fee,b.n1,b.n3,failure,jn,b.sn,b.ha,band.xx,b.p10,b.dn,b.p14,b.p8,b.bn,band.cap,gn,b.op3,band.cc,b.n0,b.tn,mixp0,mn,b.p11,u0,b.p15,lm,row65]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,mn,band.cap,band.cc,band.xx,p2,q0,fine,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p8,b.p11,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r4,ri,mn,band.cap,band.cc,band.xx,p2,q0,fine,jt,ln,lm,gn,failure,fee]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p9,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,b.r6,mn,band.cap,band.cc,band.xx,p2,fine,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,ri,mn,band.cap,band.cc,band.xx,p2,jt,jo,ln,lm,gn,failure,fee]
