import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.JoinPrices73P
import ProximityPrize.SubmissionBinaryLower.P2048Ray73x483m0
import ProximityPrize.SubmissionBinaryLower.ScoreSiteP64x60
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofP6463x154tr1


import ProximityPrize.SubmissionBinaryLower.JoinPrices73moref2bd063f
import ProximityPrize.SubmissionBinaryLower.JoinPrices73moreae306400
import ProximityPrize.SubmissionBinaryLower.PXFirstPart0N71
import ProximityPrize.SubmissionBinaryLower.JoinPrices73Lot1x1
import ProximityPrize.SubmissionBinaryLower.PXLastPart0N71
import ProximityPrize.SubmissionBinaryLower.PriceLive2x151q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofP6463N0
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.PointP6463
import ProximityPrize.SubmissionBinaryLower.LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.LocalPay71ScoreCaseP32x60x828p2r0
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalP64At64x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteP64y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 27000000
set_option maxRecDepth 7200
theorem activeP64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (boost0:0≤boost) (boostT:boost≤50*dt) (w:WitnessB72 .p P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,ffee,pricesB,prices⟩:=w
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨12859256939,9245665531,-23103251726,5220367568,6331263655,-5125566770,-3579860993,809851801,479509526,1880347632,40492591,960,-2962475517,128888015,110939794,194790788,322391017⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p2 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q2:=prices ⟨53356821,53356821,-47759234,11789958,27552381,-39342337,-11103921,0,2537098,0,1000000,6421537,-11769639,0,325166,809914,1402059⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64a62p2 hp⟩
  norm_num[Line53.total,Line53.offset] at q2
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[gate.crossFour68,fit65.high,b.n0,b.n1,b.p9,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,band.xx,fee,pp,mn,p1,fit65.spread]
   ·rw[max_eq_right cut] at fee
    linarith only[fit65.high,fit65.variation,b.n0,b.n1,b.p9,b.p15,b.p16,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,band.xx,fee,pp,mn,p1,gate.cross15,mv.sn,mv.ha]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.area,fit65.volume,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.area,fit65.volume,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   by_contra unit73
   have miss73:= (not_or.mp unit73).1
   apply miss73
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    by_cases h69:P=64
    ·rcases band.layer64 h69 with hi70|hi70|hi70
     ·have pcast72:(P:ℚ)=64:=by exact_mod_cast h69
      have extra72a68x0:=prices ⟨35492648271,35492648271,-39999997000,7756817757,21045173923,-28801991280,-8235888183,0,2717623603,35823749290,640464282,922047909,-9110958244,10,205638332,711669239,1025566233⟩ ⟨by decide,by decide,by decide,by rw[h69];rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x154tr1⟩
      norm_num[Line53.total,Line53.offset] at extra72a68x0
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.r6,band.cap,band.cc,band.xx,fee,p1,db0,dt0,du0,ix0,hi70,pcast72,extra72a68x0]
     ·linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,fee,pp,p1,p2,q2,hi70]
     ·have price2x95q5:=prices ⟨851484255,423538807,-73340623,143868408,402054236,-545906645,-133956028,0,34835557,382083002,13405010,24134119,-191439248,50160562,9367859,6821578,22251513⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[h69];exact cost702x95q5⟩
      norm_num[Line53.total,Line53.offset] at price2x95q5
      have pcast72:(P:ℚ)=64:=by exact_mod_cast h69
      have extra72a74x0:=prices ⟨35492648271,35492648271,-39999997000,7756817757,21045173923,-28801991280,-8235888183,0,2717623603,35823749290,640464282,922047909,-9110958244,10,205638332,711669239,1025566233⟩ ⟨by decide,by decide,by decide,by rw[h69];rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x154tr1⟩
      norm_num[Line53.total,Line53.offset] at extra72a74x0
      linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r6,band.cc,band.xx,fee,p1,q2,db0,dt0,du0,ix0,hi70,price2x95q5,pcast72,extra72a74x0]
    ·have p69:128≤P:=by unfold Levels53 at lev;omega
     have pp69:128≤(P:ℚ):=by exact_mod_cast p69
     have fine69:=band.fine p69
     have lv72:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
     rcases lv72 with hpp|hpp|hpp|hpp|hpp
     ·have extra72a82x0:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x0
      have extra72a82x1:=prices ⟨372644713,246056075,-345031592,82135787,201027874,-283147661,-82362464,0,25787149,566300322,5768224,8617532,-87062418,772414827,1356221,8990647,9111932⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact cashP128x68pe5fa665aea⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x1
      have extra72a82x2:=prices ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact cashP128x68p071c0ee606⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x2
      have extra72a82x3:=prices ⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact pay71PX143plainx0q3⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x3
      have br72:joint≤550 ∨ 2*joint≤x 15-2*x 19 ∨ 7936≤x 15-2*x 19:=by
       rcases band.price128 hpp with h|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h,_⟩|⟨_,h,_⟩|h
       all_goals first | exact Or.inr (Or.inr h) | (left;linarith only[h,band.cap]) | (right;left;linarith only[h])
      rcases br72 with side72|side72|side72
      ·rcases band.p128 hpp with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2,extra73_0a4c3⟩|extra73_0a5
       ·linarith only[gate.cross15,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cap,band.cc,band.xx,fee,p1,db0,dt0,du0,pp69,extra72a82x0,extra72a82x1,band.mn,extra73_0a0c0]
       ·linarith only[gate.cross15,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cc,band.xx,fee,p1,db0,dt0,du0,pp69,extra72a82x0,extra72a82x1,band.mn,extra73_0a1c0,extra73_0a1c1]
       ·linarith only[gate.cross15,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cc,band.xx,fee,p1,db0,dt0,du0,pp69,extra72a82x0,extra72a82x1,extra72a82x2,band.mn,extra73_0a2c1]
       ·linarith only[gate.cross15,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cc,band.xx,fee,p1,db0,dt0,du0,pp69,extra72a82x0,extra72a82x1,extra72a82x2,extra73_0a3c0,extra73_0a3c2]
       ·linarith only[gate.cross15,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cc,band.xx,fee,p1,db0,dt0,du0,pp69,extra72a82x0,extra72a82x1,extra72a82x2,side72,extra73_0a4c0]
       ·linarith only[gate.cross15,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cc,band.xx,fee,p1,db0,dt0,du0,pp69,extra72a82x0,extra72a82x1,extra72a82x2,side72,extra73_0a5]
      ·linarith only[gate.cross15,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cc,band.xx,fee,p1,db0,dt0,du0,pp69,band.mn,extra72a82x0,extra72a82x1,extra72a82x2,side72]
      ·linarith only[gate.short41b,gate.cross15,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cc,band.xx,fee,p1,p2,db0,dt0,du0,pp69,fine69,extra72a82x3,side72]
     ·have pcast72:(P:ℚ)=256:=by exact_mod_cast hpp
      have extra72a82x0:=prices ⟨18324967,17589418,-16520460,4260859,9389746,-13650004,-3550398,0,862866,50,248347,1969607,-4526584,1175326,198474,290045,477100⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact cLocalP64At256x65_0⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x0
      have extra72a82x1:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x1
      have extra72a82x2:=prices ⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact pay71PX248plainx0q3⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x2
      have extra72a82x3:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x3
      have freshOffer73x11:=prices ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact cashP256x68p0044185d83⟩
      norm_num[Line53.total,Line53.offset] at freshOffer73x11
      rcases band.p256 hpp with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|extra73_0a6
      ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cap,band.cc,band.xx,fee,p1,db0,dt0,du0,pcast72,extra72a82x1,extra72a82x3,freshOffer73x11,extra73_0a0c1]
      ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cc,band.xx,fee,p1,db0,dt0,du0,pcast72,extra72a82x1,extra72a82x3,freshOffer73x11,extra73_0a1c0,extra73_0a1c1]
      ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cc,band.xx,fee,p1,db0,dt0,du0,pcast72,extra72a82x1,extra72a82x3,freshOffer73x11,extra73_0a2c0,extra73_0a2c1]
      ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cc,band.xx,fee,p1,db0,dt0,du0,pcast72,extra72a82x0,extra72a82x1,extra72a82x2,extra72a82x3,extra73_0a3c0,extra73_0a3c2]
      ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cap,band.cc,band.xx,fee,p1,db0,dt0,du0,pcast72,extra72a82x0,extra72a82x1,extra72a82x2,extra72a82x3,extra73_0a4c0]
      ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cap,band.cc,band.xx,fee,p1,db0,dt0,du0,pcast72,extra72a82x0,extra72a82x1,extra72a82x2,extra72a82x3,extra73_0a5c0]
      ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.ixn,b.r6,band.cap,band.cc,band.xx,fee,p1,db0,dt0,du0,pcast72,extra72a82x0,extra72a82x1,extra72a82x2,extra72a82x3,extra73_0a6]
     ·have pcast72:(P:ℚ)=512:=by exact_mod_cast hpp
      have extra72a82x0:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x0
      have extra72a82x1:=prices ⟨1615291687,1417633487,-1586429013,346573513,947435034,-1293992548,-314124744,0,87405177,5000,28971902,43328664,-459508171,3130431077,19063073,36191002,45781479⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact pay71PX176plainx0q3⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x1
      have extra72a82x2:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x2
      exfalso
      apply (not_or.mp unit73).2
      refine ⟨?_,?_,?_⟩
      ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.ixn,b.r6,band.cap,band.cc,band.xx,fee,p1,dt0,du0,band.mn,pcast72,extra72a82x0,extra72a82x1,extra72a82x2,miss73]
      ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.ixn,b.r6,band.cap,band.cc,band.xx,fee,p1,dt0,du0,band.mn,pcast72,extra72a82x0,extra72a82x1,extra72a82x2]
      ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.ixn,b.r6,band.cap,band.cc,band.xx,fee,p1,dt0,du0,band.mn,pcast72,extra72a82x0,extra72a82x1,extra72a82x2]
     ·have qfine512:=band.fine512 (by omega)
      have pcast72:(P:ℚ)=1024:=by exact_mod_cast hpp
      have extra72a82x0:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x0
      have extra72a82x1:=prices ⟨1615002398,1131579059,-1586520287,344122791,949960865,-1294067657,-316103236,0,89797542,5000,28973267,43346964,-458369276,3122079569,18450097,37043138,45574246⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact cost702x151q3⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x1
      linarith only[fit65.gap,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r6,band.cc,band.xx,fee,p1,db0,dt0,du0,ix0,band.mn,qfine512,pcast72,extra72a82x0,extra72a82x1]
     ·have qfine2048:=band.fine2048 (by omega)
      have pcast72:(P:ℚ)=2048:=by exact_mod_cast hpp
      have extra72a82x0:=prices ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At2048x65_0 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x0
      have extra72a82x1:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x1
      linarith only[gate.crossFour68,b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.r6,band.cc,band.xx,fee,du0,ix0,band.mn,qfine2048,pcast72,extra72a82x0,extra72a82x1]
   ·rw[max_eq_right cut] at fee
    by_cases h69:P=64
    ·have hpp:(P:ℚ)=64:=by exact_mod_cast h69
     rcases band.price64 h69 with b710|b710|⟨_,_,b710,b711⟩
     ·rcases band.low6471 h69 with big|b711|⟨b712,b711⟩
      ·linarith only[big,b710]
      ·have extra72a95x0:=prices ⟨35492648271,35492648271,-39999997000,7756817757,21045173923,-28801991280,-8235888183,0,2717623603,35823749290,640464282,922047909,-9110958244,10,205638332,711669239,1025566233⟩ ⟨by decide,by decide,by decide,by rw[h69];rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x154tr1⟩
       norm_num[Line53.total,Line53.offset] at extra72a95x0
       linarith only[b.tn,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p17,b.dn,b.un,band.cap,band.cc,band.xx,fee,mn,p1,dt0,hpp,b711,extra72a95x0]
      ·have extra72a98x0:=prices ⟨35492648271,35492648271,-39999997000,7756817757,21045173923,-28801991280,-8235888183,0,2717623603,35823749290,640464282,922047909,-9110958244,10,205638332,711669239,1025566233⟩ ⟨by decide,by decide,by decide,by rw[h69];rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x154tr1⟩
       norm_num[Line53.total,Line53.offset] at extra72a98x0
       linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.un,band.cc,band.xx,fee,mn,p1,db0,dt0,hpp,b712,b711,extra72a98x0]
     ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,pp,mn,p1,p2,q2,cut,b710,hpp,band.mn,b.n0,b.n1,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,b.bn,b.sn,b.hz,b.en,b.ht,b.ha,b.hb,b.hm,b.ixn]
     ·have extra72a102x0:=prices ⟨35492648271,35492648271,-39999997000,7756817757,21045173923,-28801991280,-8235888183,0,2717623603,35823749290,640464282,922047909,-9110958244,10,205638332,711669239,1025566233⟩ ⟨by decide,by decide,by decide,by rw[h69];rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x154tr1⟩
      norm_num[Line53.total,Line53.offset] at extra72a102x0
      linarith only[b.tn,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.un,band.cc,band.xx,fee,mn,p1,q2,dt0,hpp,b711,extra72a102x0]
    ·have p69:128≤P:=by unfold Levels53 at lev;omega
     have pp69:128≤(P:ℚ):=by exact_mod_cast p69
     have fine69:=band.fine p69
     have lv72:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
     rcases lv72 with hpp|hpp|hpp|hpp|hpp
     ·have extra72a110x0:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x0
      have extra72a110x1:=prices ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact cashP128x68p071c0ee606⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x1
      have extra72a110x2:=prices ⟨372644713,246056075,-345031592,82135787,201027874,-283147661,-82362464,0,25787149,566300322,5768224,8617532,-87062418,772414827,1356221,8990647,9111932⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact cashP128x68pe5fa665aea⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x2
      have extra72a110x3:=prices ⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact pay71PX143plainx0q3⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x3
      have br72:joint≤550 ∨ 2*joint≤x 15-2*x 19 ∨ 7936≤x 15-2*x 19:=by
       rcases band.price128 hpp with h|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h,_⟩|⟨_,h,_⟩|h
       all_goals first | exact Or.inr (Or.inr h) | (left;linarith only[h,band.cap]) | (right;left;linarith only[h])
      rcases br72 with side72|side72|side72
      ·rcases band.p128 hpp with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2,extra73_0a4c3⟩|extra73_0a5
       ·linarith only[gate.cross15,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,pp69,band.mn,extra72a110x0,mv.ht,extra72a110x2,extra73_0a0c0]
       ·linarith only[gate.cross15,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,pp69,band.mn,extra72a110x0,mv.ht,extra72a110x2,extra73_0a1c0,extra73_0a1c1]
       ·linarith only[gate.cross15,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,pp69,band.mn,extra72a110x0,extra72a110x1,extra73_0a2c0,extra73_0a2c1]
       ·linarith only[gate.cross15,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,pp69,band.mn,extra72a110x0,extra72a110x1,extra73_0a3c0,extra73_0a3c2]
       ·linarith only[gate.cross15,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,pp69,band.mn,extra72a110x0,extra72a110x1,side72,extra73_0a4c0]
       ·linarith only[gate.cross15,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,pp69,band.mn,extra72a110x0,extra72a110x1,side72,mv.ht,extra73_0a5]
      ·linarith only[gate.cross15,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,band.xx,fee,p1,db0,dt0,du0,pp69,band.mn,extra72a110x0,extra72a110x2,extra72a110x1,side72]
      ·linarith only[gate.short41b,gate.cross15,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,band.xx,fee,mn,p1,p2,db0,dt0,du0,pp69,fine69,extra72a110x3,side72]
     ·have pcast72:(P:ℚ)=256:=by exact_mod_cast hpp
      have extra72a110x0:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x0
      have extra72a110x1:=prices ⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact pay71PX248plainx0q3⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x1
      have extra72a110x2:=prices ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact cashP256x68p0044185d83⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x2
      have extra72a110x3:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x3
      have extra73_0:=band.fine256 (by omega)
      rcases band.p256 hpp with ⟨extra73_1a0c0,extra73_1a0c1,extra73_1a0c2,extra73_1a0c3,extra73_1a0c4⟩|⟨extra73_1a1c0,extra73_1a1c1,extra73_1a1c2,extra73_1a1c3⟩|⟨extra73_1a2c0,extra73_1a2c1⟩|⟨extra73_1a3c0,extra73_1a3c1,extra73_1a3c2⟩|⟨extra73_1a4c0,extra73_1a4c1,extra73_1a4c2⟩|⟨extra73_1a5c0,extra73_1a5c1,extra73_1a5c2⟩|extra73_1a6
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,band.mn,pcast72,extra72a110x0,extra72a110x2,extra72a110x3,extra73_1a0c1]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,band.mn,pcast72,extra72a110x0,extra72a110x2,extra72a110x3,extra73_1a1c0,extra73_1a1c1]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,band.mn,pcast72,extra72a110x0,extra72a110x2,extra72a110x3,extra73_1a2c0,extra73_1a2c1]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,band.mn,pcast72,extra72a110x0,extra72a110x1,extra72a110x3,extra73_1a3c0,extra73_1a3c2]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,band.mn,pcast72,extra72a110x0,extra72a110x1,extra72a110x3,extra73_1a4c0,extra73_1a4c2]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,band.mn,pcast72,extra72a110x0,extra72a110x1,extra72a110x3,extra73_0,extra73_1a5c0]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,band.mn,pcast72,extra72a110x0,extra72a110x1,extra72a110x3,extra73_0,extra73_1a6]
     ·have pcast72:(P:ℚ)=512:=by exact_mod_cast hpp
      have extra72a110x0:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x0
      have extra72a110x1:=prices ⟨1615291687,1417633487,-1586429013,346573513,947435034,-1293992548,-314124744,0,87405177,5000,28971902,43328664,-459508171,3130431077,19063073,36191002,45781479⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact pay71PX176plainx0q3⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x1
      have extra72a110x2:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x2
      exfalso
      apply (not_or.mp unit73).2
      refine ⟨?_,?_,?_⟩
      ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,band.cap,band.cc,band.xx,fee,p1,dt0,du0,cut,band.mn,pcast72,extra72a110x0,extra72a110x1,extra72a110x2,miss73]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,band.cap,band.cc,band.xx,fee,p1,dt0,du0,cut,band.mn,pcast72,extra72a110x0,extra72a110x1,extra72a110x2]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,band.cap,band.cc,band.xx,fee,p1,dt0,du0,cut,band.mn,pcast72,extra72a110x0,extra72a110x1,extra72a110x2]
     ·have qfine512:=band.fine512 (by omega)
      have pcast72:(P:ℚ)=1024:=by exact_mod_cast hpp
      have extra72a110x0:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x0
      have extra72a110x1:=prices ⟨1615002398,1131579059,-1586520287,344122791,949960865,-1294067657,-316103236,0,89797542,5000,28973267,43346964,-458369276,3122079569,18450097,37043138,45574246⟩ ⟨by decide,by decide,by decide,by rw[hpp];rw[ite_eq_right (by decide)];exact cost702x151q3⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x1
      linarith only[fit65.gap,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,band.mn,qfine512,pcast72,extra72a110x0,extra72a110x1]
     ·have qfine2048:=band.fine2048 (by omega)
      have pcast72:(P:ℚ)=2048:=by exact_mod_cast hpp
      have extra72a110x0:=prices ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At2048x65_0 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x0
      have extra72a110x1:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a110x1
      linarith only[gate.crossFour68,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.bn,b.dn,b.tn,band.cc,band.xx,fee,du0,cut,band.mn,qfine2048,pcast72,extra72a110x0,extra72a110x1]
  intro j l g jn jt jo ln lm gn gm failureB
  have failure:-341516128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0:=by linarith only[failureB,boost0]
  refine ⟨?_,?_⟩
  ·by_contra! contraA73
   obtain ⟨deny73_0,deny73_1,deny73_2,deny73_3,deny73_4,deny73_5,deny73_6,deny73_7⟩:=contraA73
   suffices (1387204070649856-4398279200*(x 1)-80038240*back-3046649318*(x 4)-5673928600*(x 5)+5315231162*(x 6)-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∨     1286300809476992-4080424400*(x 1)-87101680*back-2577184851*(x 4)-2789394400*(x 5)+4978354149*(x 6)-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∨     1387205366649856-4398279200*(x 1)-80038240*back-5478925358*(x 4)-5673928600*(x 5)+5315231162*(x 6)-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∨     1202808589236608-3807119600*(x 1)-93175120*back-2173094689*(x 4)-3814346440*(x 5)+4687838271*(x 6)-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) by
    rcases this with h|h|h|h
    ·exact (not_lt.mpr deny73_0) h
    ·exact (not_lt.mpr deny73_1) h
    ·exact (not_lt.mpr deny73_2) h
    ·exact (not_lt.mpr deny73_3) h
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
     have locpi1:=prices ⟨17575578,17575478,-27278303,4233488,9406263,-13639151,-4438593,0,1366065,18606572,248150,1570668,-3687090,0,25803,187104,503770⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     have locpi2:=prices ⟨1836658619,1757543800,-1650708149,441769508,922158448,-1363920936,-420823663,0,96446820,10,24814520,159354409,-371224258,27307286,0,20249477,51747305⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_2⟩
     norm_num[Line53.total,Line53.offset] at locpi2
     rcases band.layer64 heq with layer|layer|layer
     ·have b710:256*joint≤8768+129*(x 15-2*x 19):=by
       rcases band.low6471 heq with high71|b711|⟨_,b711⟩
       ·linarith only[high71,layer]
       ·linarith only[b711,band.zn,mn]
       exact b711
      have extra72a134x0:=prices ⟨40000003000,40000003000,-39999997000,10394186686,40000000200,-11208968538,-11208968538,0,3618583212,40000000120,1439551578,2072458068,-19500474832,10,1358938645,55949625,2316145263⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x134tr11⟩
      norm_num[Line53.total,Line53.offset] at extra72a134x0
      have extra72a134x1:=prices ⟨35492648271,35492648271,-39999997000,7756817757,21045173923,-28801991280,-8235888183,0,2717623603,35823749290,640464282,922047909,-9110958244,10,205638332,711669239,1025566233⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x154tr1⟩
      norm_num[Line53.total,Line53.offset] at extra72a134x1
      right;right;right
      linarith only[b.tn,u0,b.n0,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,pp,p1,jn,lm,gm,failure,locpi1,layer,b710,extra72a134x0,extra72a134x1]
     ·left;linarith only[b.tn,b.n0,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,fit65.volume,pp,mn,band.cap,band.cc,band.xx,p2,crs3,jn,ln,gm,failure,fee,locpi2,layer]
     ·have aff68_0:=prices ⟨1046053521,344636632,-428701581,204871876,499203123,-704058999,-184621741,0,46488901,531315192,15729169,28317604,-232726524,54667214,9874632,8961198,27725067⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP64x68paa323b16d4⟩
      norm_num[Line53.total,Line53.offset] at aff68_0


      have cap71:256*joint≤9258+132*(x 15-2*x 19) ∨ 32768≤x 15-2*x 19:=by
       rcases band.price64 heq with lo71|hi71|⟨_,_,_,c71⟩
       ·left
        rcases band.low6471 heq with high71|b711|⟨_,b711⟩
        ·linarith only[high71,lo71]
        ·linarith only[b711,band.zn,mn]
        ·linarith only[b711,band.zn,mn]
       ·exact .inr hi71
       ·exact .inl c71
      rcases cap71 with b710|b710
      ·have payPX:=prices ⟨691912950,335061991,36850294,87458330,366304319,-453746648,-92595484,0,22473128,327886613,13685542,24639075,-179832063,419181,13051906,38833,21252323⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pay71PX205fewx0q3⟩
       norm_num[Line53.total,Line53.offset] at payPX
       have extra72a154x0:=prices ⟨35492648271,35492648271,-39999997000,7756817757,21045173923,-28801991280,-8235888183,0,2717623603,35823749290,640464282,922047909,-9110958244,10,205638332,711669239,1025566233⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x154tr1⟩
       norm_num[Line53.total,Line53.offset] at extra72a154x0
       right;right;right
       linarith only[gate.short41b,u0,b.p9,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hm,b.r3,b.r6,band.cc,band.xx,fee,jn,lm,gm,failure,hpp,locpi2,aff68_0,b710,payPX,extra72a154x0]
      ·right;right;left;linarith only[b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.p17,b.tn,b.sn,b.hm,b.r0,b.r6,gate.short41b,band.cc,band.xx,u0,fee,mn,jn,lm,gn,gm,failure,locpi2,b710,hpp,band.mn,layer,b.p8,b.n0,b.p11,b.p12,b.p13,b.p14,band.zn,band.cap,b.bn,b.dn,b.un,b.hz,b.en,b.ht,b.ha,b.hb,b.ixn,cut,jt,jo,ln]


    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
     ·have sale690:=prices ⟨372644713,246056075,-345031592,82135787,201027874,-283147661,-82362464,0,25787149,566300322,5768224,8617532,-87062418,772414827,1356221,8990647,9111932⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP128x68pe5fa665aea⟩
      norm_num[Line53.total,Line53.offset] at sale690
      right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.sn,b.ha,b.hm,b.r6,fit65.size,crs3,u0,fee,p2,jn,lm,gn,gm,failure,hpp,i0,i1,i2,i3,i4,sale690]
     ·have sale690:=prices ⟨372644713,246056075,-345031592,82135787,201027874,-283147661,-82362464,0,25787149,566300322,5768224,8617532,-87062418,772414827,1356221,8990647,9111932⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP128x68pe5fa665aea⟩
      norm_num[Line53.total,Line53.offset] at sale690
      exfalso
      have line73:=pricesB ⟨38105312,38105312,-24986880,0,18236576,-18236576,-4504032,0,2407198,24986880,925248,0,-6981426,0,0,230308,1048417⟩ ⟨by decide,by decide,by decide,by rw[heq];exact P128Price73x294m0⟩
      norm_num[Line53.total,Line53.offset] at line73
      linarith only[b.n0,b.n1,b.p9,b.p11,b.p15,b.p16,b.sn,b.ha,b.r6,band.xx,u0,fee,jn,gm,failure,hpp,i0,i1,i2,i3,sale690,gate.short41b,mv.tn,mv.un,mv.hb,b.p8,boost0,deny73_6,line73]
     ·have sale690:=prices ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP128x68p071c0ee606⟩
      norm_num[Line53.total,Line53.offset] at sale690
      exfalso
      have freshOffer73x1:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at freshOffer73x1
      have line73:=pricesB ⟨38105312,38105312,-24986880,0,18236576,-18236576,-4504032,0,2407198,24986880,925248,0,-6981426,0,0,230308,1048417⟩ ⟨by decide,by decide,by decide,by rw[heq];exact P128Price73x294m0⟩
      norm_num[Line53.total,Line53.offset] at line73
      linarith only[b.p8,b.p9,b.p15,b.p16,b.tn,b.sn,b.hb,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gm,failure,hpp,i0,i1,sale690,band.mn,gate.cross15,mv.un,mv.si,mv.ht,freshOffer73x1,boostT,deny73_4,line73]
     ·have sale690:=prices ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP128x68p071c0ee606⟩
      norm_num[Line53.total,Line53.offset] at sale690
      exfalso
      have line73:=pricesB ⟨38105312,38105312,-24986880,0,18236576,-18236576,-4504032,0,2407198,24986880,925248,0,-6981426,0,0,230308,1048417⟩ ⟨by decide,by decide,by decide,by rw[heq];exact P128Price73x294m0⟩
      norm_num[Line53.total,Line53.offset] at line73
      linarith only[b.p8,b.p10,b.p15,b.p16,b.tn,b.sn,b.ha,b.ixn,b.r0,b.r6,band.cc,band.xx,crs3,u0,fee,jn,lm,gm,hpp,i1,i2,sale690,band.mn,mv.un,mv.ht,boostT,failureB,deny73_0,deny73_4,line73]
     ·have sale690:=prices ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP128x68p071c0ee606⟩
      norm_num[Line53.total,Line53.offset] at sale690
      exfalso
      rcases band.price128 heq with extra73_0a0|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2⟩|⟨extra73_0a2c0,extra73_0a2c1,extra73_0a2c2⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|⟨extra73_0a6c0,extra73_0a6c1,extra73_0a6c2,extra73_0a6c3⟩|⟨extra73_0a7c0,extra73_0a7c1,extra73_0a7c2⟩|extra73_0a8
      ·linarith only[i0,extra73_0a0]
      ·linarith only[i0,extra73_0a1c0]
      ·linarith only[i0,extra73_0a2c0]
      ·linarith only[i0,extra73_0a3c0]
      ·linarith only[i0,extra73_0a4c0]
      ·linarith only[i0,extra73_0a5c0]
      ·linarith only[i0,extra73_0a6c0]
      ·linarith only[b.n1,b.p8,b.p15,b.p16,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,fit65.size,band.cc,band.xx,crs3,u0,fee,p2,jn,lm,gn,gm,failure,hpp,i1,i2,sale690,deny73_1,extra73_0a7c1]
      ·linarith only[i1,extra73_0a8]
     ·have payPX:=prices ⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pay71PX143plainx0q3⟩
      norm_num[Line53.total,Line53.offset] at payPX
      exfalso
      linarith only[b.n1,b.p9,b.p14,b.p15,b.p16,b.p17,b.tn,b.un,b.sn,b.hb,b.r0,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,gm,failure,fine,i0,payPX,hpp,b.n3,u0,deny73_1,deny73_3]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
     ·exfalso
      have freshOffer73x3:=prices ⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PX248plainx0q3⟩
      norm_num[Line53.total,Line53.offset] at freshOffer73x3
      linarith only[b.n1,b.p8,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,crs3,u0,fee,p2,jn,ln,lm,gm,failure,hpp,i0,i1,i3,i4,mv.ht,freshOffer73x3,deny73_3]
     ·have cash_cashP256x68p0044185d83:=prices ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP256x68p0044185d83⟩
      norm_num[Line53.total,Line53.offset] at cash_cashP256x68p0044185d83
      right;left;linarith only[b.tn,b.n1,b.p8,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,fit65.size,band.xx,crs3,u0,fee,p2,jn,ln,lm,gm,failure,hpp,i0,i1,i3,cash_cashP256x68p0044185d83,jo,b.n0,b.n3,b.r4,band.cc,mn]
     ·have sale690:=prices ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP256x68p0044185d83⟩
      norm_num[Line53.total,Line53.offset] at sale690
      exfalso
      have freshOffer73x2:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at freshOffer73x2
      linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.un,b.sn,b.ha,b.hm,b.r0,b.r6,gate.short63,band.cc,band.xx,fee,jn,lm,gm,failure,hpp,i0,i1,sale690,band.mn,b.n0,gate.cross3,u0,freshOffer73x2,deny73_1]
     ·have sale690:=prices ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP256x68p0044185d83⟩
      norm_num[Line53.total,Line53.offset] at sale690
      exfalso
      have freshOffer73x2:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at freshOffer73x2
      linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.sn,b.hm,b.r0,b.r6,gate.short63,band.cc,band.xx,fee,jn,lm,gn,gm,failure,hpp,i0,i2,sale690,band.mn,b.n0,b.hb,gate.crossFour68,u0,freshOffer73x2,deny73_1]
     ·have cash_cashP256x68p0044185d83:=prices ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP256x68p0044185d83⟩
      norm_num[Line53.total,Line53.offset] at cash_cashP256x68p0044185d83
      exfalso
      have freshOffer73x2:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at freshOffer73x2
      linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.sn,b.hm,b.r0,b.r6,gate.short63,band.cc,band.xx,fee,jn,lm,gn,gm,failure,hpp,i0,i2,cash_cashP256x68p0044185d83,band.mn,b.n0,b.hb,gate.crossFour68,u0,freshOffer73x2,deny73_1]
     ·have payPX:=prices ⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pay71PX248plainx0q3⟩
      norm_num[Line53.total,Line53.offset] at payPX
      exfalso
      have freshOffer73x2:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at freshOffer73x2
      have freshOffer73x11:=prices ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashP256x68p0044185d83⟩
      norm_num[Line53.total,Line53.offset] at freshOffer73x11
      linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,gate.crossFour68,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,hpp,i2,payPX,b.p17,i0,freshOffer73x2,freshOffer73x11,deny73_0,deny73_1]
     ·have extra72a211x2:=prices ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashP256x68p0044185d83⟩
      norm_num[Line53.total,Line53.offset] at extra72a211x2
      exfalso
      have line73:=pricesB ⟨34011568588247107126653562977125632,34011568588247107126653562977125632,-51382476219495947300932582589556480,0,38601095460492881271668481545608192,-38601095460492881271668481545608192,-8191853886757291884249182475465728,0,4260418553258822272613946179939394,0,1957116430684654393067891579589632,0,-16009594656826847957510876807162824,0,307277281711440230101097855982865,380838613072345607198063120251724,2272994948460675035918716003746032⟩ ⟨by decide,by decide,by decide,by rw[heq];exact P256Price73x342m0⟩
      norm_num[Line53.total,Line53.offset] at line73
      linarith only[b.tn,gate.crossFour68,u0,b.n0,b.p9,b.p15,b.p16,b.ixn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,failure,hpp,fine256,i0,extra72a211x2,fit65.high,mv.un,mv.ht,b.n1,boost0,deny73_6,line73]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have aff68_0:=prices ⟨1731242079,1176648334,-1644847786,389837557,960025521,-1349847078,-337864643,0,88595797,5000,27477753,41094374,-465315356,3345678127,19233006,36643033,46410039⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP512x68p46387853e5⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     have payPX:=prices ⟨1615291687,1417633487,-1586429013,346573513,947435034,-1293992548,-314124744,0,87405177,5000,28971902,43328664,-459508171,3130431077,19063073,36191002,45781479⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pay71PX176plainx0q3⟩
     norm_num[Line53.total,Line53.offset] at payPX
     exfalso
     have cc73:2*cr+1024≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
     have freshOffer73x1:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x1
     have line73:=pricesB ⟨27461692394263833887684802983152640,19059422861714085076456213544384512,-29282596235206324824694159578951680,4828002149899691636155149266345964,18535616933269201234833700438086676,-23363619083168892870988849704432640,-5189048313232681334246113886893076,0,27932710433035900303461979761602128,0,667328431001825995029379327559680,0,-8970891999464022994424227309795114,0,370399795973683835001675941359381,699615120046944930176589669786122,898407909238075477314625755833204⟩ ⟨by decide,by decide,by decide,by rw[heq];exact P512Price73x352m0⟩
     norm_num[Line53.total,Line53.offset] at line73
     linarith only[b.n0,b.p8,b.p9,b.p10,b.p15,b.p16,b.r0,b.r6,gate.crossFour68,band.xx,fee,jn,gn,gm,failure,hpp,band.mn,payPX,b.p11,b.p14,band.cap,b.ht,ln,aff68_0,freshOffer73x1,cc73,boostT,deny73_4,line73]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17952226,17713731,-16638065,4236130,9511250,-13746780,-3593074,0,912448,50,250106,1679983,-4554459,1075819,176268,368158,457494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have price2x151q3:=prices ⟨1615002398,1131579059,-1586520287,344122791,949960865,-1294067657,-316103236,0,89797542,5000,28973267,43346964,-458369276,3122079569,18450097,37043138,45574246⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cost702x151q3⟩
     norm_num[Line53.total,Line53.offset] at price2x151q3
     have qfine512:=band.fine512 (by omega)
     right;right;right
     linarith only[b.tn,gate.crossFour68,fit65.size,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.sn,b.ha,b.hm,b.r0,b.r6,band.cc,band.xx,fee,p2,jn,lm,gm,failure,hpp,locpi0,price2x151q3,band.mn,qfine512]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have extra72a236x0:=prices ⟨30000003000,3000,-29547674549,1745606342,30000008000,-30000000000,-6229440588,0,3097632815,30000005000,1467349263,1994124966,-13601422574,30000000100,431147447,835403219,1561771521⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x236 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra72a236x0
     right;right;right
     linarith only[b.tn,gate.crossFour68,u0,b.n0,b.p9,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.sn,b.ha,b.r3,b.r6,band.cc,band.xx,fee,p2,jn,jo,lm,gm,failure,hpp,fine2048,locpi0,band.mn,extra72a236x0]
   ·rw[max_eq_right cut] at fee
    have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
     have locpi1:=prices ⟨17575578,17575478,-27278303,4233488,9406263,-13639151,-4438593,0,1366065,18606572,248150,1570668,-3687090,0,25803,187104,503770⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     have locpi2:=prices ⟨1836658619,1757543800,-1650708149,441769508,922158448,-1363920936,-420823663,0,96446820,10,24814520,159354409,-371224258,27307286,0,20249477,51747305⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_2⟩
     norm_num[Line53.total,Line53.offset] at locpi2
     rcases band.layer64 heq with layer|layer|layer
     ·have b710:256*joint≤8768+129*(x 15-2*x 19):=by
       rcases band.low6471 heq with high71|b711|⟨_,b711⟩
       ·linarith only[high71,layer]
       ·linarith only[b711,band.zn,mn]
       exact b711
      have extra72a257x0:=prices ⟨40000003000,40000003000,-39999997000,10394186686,40000000200,-11208968538,-11208968538,0,3618583212,40000000120,1439551578,2072458068,-19500474832,10,1358938645,55949625,2316145263⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x134tr11⟩
      norm_num[Line53.total,Line53.offset] at extra72a257x0
      have extra72a257x1:=prices ⟨35492648271,35492648271,-39999997000,7756817757,21045173923,-28801991280,-8235888183,0,2717623603,35823749290,640464282,922047909,-9110958244,10,205638332,711669239,1025566233⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x154tr1⟩
      norm_num[Line53.total,Line53.offset] at extra72a257x1
      right;right;right
      linarith only[b.tn,u0,b.n0,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,pp,mn,p1,jn,lm,gm,failure,locpi1,layer,b710,extra72a257x0,extra72a257x1]
     ·left;linarith only[b.n0,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ha,b.r4,u0,fit65.volume,pp,mn,band.cap,band.cc,band.xx,p2,crs3,jn,ln,gn,gm,failure,fee,cut,locpi2,layer]
     ·have aff68_0:=prices ⟨1046053521,344636632,-428701581,204871876,499203123,-704058999,-184621741,0,46488901,531315192,15729169,28317604,-232726524,54667214,9874632,8961198,27725067⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP64x68paa323b16d4⟩
      norm_num[Line53.total,Line53.offset] at aff68_0


      have payPX:=prices ⟨802483345,455048475,-115135576,119442856,427444500,-546871355,-119851577,0,30497403,390648797,15379746,27688643,-207864084,470732,13176759,3171287,24274865⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pay71PX213plainx0q3⟩
      norm_num[Line53.total,Line53.offset] at payPX
      have extra72a267x0:=prices ⟨35492648271,35492648271,-39999997000,7756817757,21045173923,-28801991280,-8235888183,0,2717623603,35823749290,640464282,922047909,-9110958244,10,205638332,711669239,1025566233⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofP6463x154tr1⟩
      norm_num[Line53.total,Line53.offset] at extra72a267x0
      by_contra! nope72
      obtain ⟨no0,no1,no2,no3⟩:=nope72
      linarith only[b.tn,u0,b.n0,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,pp,mn,jn,lm,gm,failure,locpi2,layer,aff68_0,payPX,extra72a267x0,no0,no3]


    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
     ·have sale690:=prices ⟨372644713,246056075,-345031592,82135787,201027874,-283147661,-82362464,0,25787149,566300322,5768224,8617532,-87062418,772414827,1356221,8990647,9111932⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP128x68pe5fa665aea⟩
      norm_num[Line53.total,Line53.offset] at sale690
      right;left;linarith only[b.tn,b.n0,b.n1,b.p8,b.p11,b.p15,b.dn,b.sn,b.ha,b.hb,b.ixn,fit65.size,crs3,u0,fee,p2,jn,lm,gm,failure,cut,hpp,i0,i1,i2,i3,i4,sale690]
     ·have sale690:=prices ⟨372644713,246056075,-345031592,82135787,201027874,-283147661,-82362464,0,25787149,566300322,5768224,8617532,-87062418,772414827,1356221,8990647,9111932⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP128x68pe5fa665aea⟩
      norm_num[Line53.total,Line53.offset] at sale690
      exfalso
      have line73:=pricesB ⟨38105312,38105312,-24986880,0,18236576,-18236576,-4504032,0,2407198,24986880,925248,0,-6981426,0,0,230308,1048417⟩ ⟨by decide,by decide,by decide,by rw[heq];exact P128Price73x294m0⟩
      norm_num[Line53.total,Line53.offset] at line73
      linarith only[b.p8,b.p11,b.p15,b.dn,b.sn,b.ha,b.hb,b.ixn,band.xx,fee,jn,lm,gm,failure,cut,hpp,i0,i1,i2,i3,sale690,gate.short41b,mv.un,boostT,failureB,deny73_0,deny73_4,line73]
     ·have sale690:=prices ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP128x68p071c0ee606⟩
      norm_num[Line53.total,Line53.offset] at sale690
      exfalso
      have freshOffer73x1:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at freshOffer73x1
      have line73:=pricesB ⟨38105312,38105312,-24986880,0,18236576,-18236576,-4504032,0,2407198,24986880,925248,0,-6981426,0,0,230308,1048417⟩ ⟨by decide,by decide,by decide,by rw[heq];exact P128Price73x294m0⟩
      norm_num[Line53.total,Line53.offset] at line73
      linarith only[b.p9,b.p15,b.tn,b.sn,b.hb,b.hm,b.ixn,fit65.size,band.cc,band.xx,u0,fee,jn,lm,gm,failure,cut,hpp,i0,i1,sale690,band.mn,gate.short41b,mv.un,freshOffer73x1,boostT,deny73_4,line73]
     ·have sale690:=prices ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP128x68p071c0ee606⟩
      norm_num[Line53.total,Line53.offset] at sale690
      exfalso
      have cc73:2*cr+256≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
      rcases band.price128 heq with extra73_0a0|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2⟩|⟨extra73_0a2c0,extra73_0a2c1,extra73_0a2c2⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|⟨extra73_0a6c0,extra73_0a6c1,extra73_0a6c2,extra73_0a6c3⟩|⟨extra73_0a7c0,extra73_0a7c1,extra73_0a7c2⟩|extra73_0a8
      ·linarith only[i0,extra73_0a0]
      ·linarith only[i0,extra73_0a1c0]
      ·linarith only[b.n1,b.p10,b.p15,b.tn,b.sn,b.ha,b.hm,b.ixn,band.xx,crs3,u0,fee,p2,jn,lm,gm,failure,cut,hpp,sale690,mv.un,i0,cc73,deny73_1,deny73_3,extra73_0a2c1,extra73_0a2c2]
      ·linarith only[b.n1,b.p10,b.p15,b.tn,b.sn,b.ha,b.hm,b.ixn,fit65.size,band.xx,u0,fee,jn,lm,gm,failure,hpp,sale690,band.mn,mv.un,mv.ht,b.p17,cc73,deny73_1,deny73_3,extra73_0a3c0,extra73_0a3c2]
      ·linarith only[b.n1,b.p10,b.p15,b.tn,b.sn,b.ha,b.hm,b.ixn,fit65.size,band.xx,u0,fee,jn,lm,gm,failure,hpp,sale690,mv.un,mv.ht,b.p17,cc73,deny73_1,deny73_3,extra73_0a4c0,extra73_0a4c1,extra73_0a4c2]
      ·linarith only[b.n1,b.p10,b.p15,b.tn,b.sn,b.ha,b.hm,b.ixn,fit65.size,band.xx,u0,fee,jn,lm,gm,failure,hpp,sale690,band.mn,mv.un,mv.ht,b.p17,cc73,deny73_1,deny73_3,extra73_0a5c0,extra73_0a5c2]
      ·linarith only[b.n1,b.p10,b.p15,b.tn,b.sn,b.ha,b.hm,b.ixn,fit65.size,band.xx,u0,fee,jn,lm,gm,failure,cut,hpp,sale690,mv.un,mv.ht,cc73,deny73_1,deny73_3,extra73_0a6c0,extra73_0a6c1,extra73_0a6c2]
      ·linarith only[b.n1,b.p10,b.p15,b.tn,b.sn,b.ha,b.hm,b.ixn,fit65.size,band.xx,crs3,u0,fee,p2,jn,lm,gm,failure,cut,hpp,i1,sale690,band.mn,mv.un,cc73,deny73_1,extra73_0a7c1]
      ·linarith only[i1,extra73_0a8]
     ·have sale690:=prices ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP128x68p071c0ee606⟩
      norm_num[Line53.total,Line53.offset] at sale690
      exfalso
      rcases band.price128 heq with extra73_0a0|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2⟩|⟨extra73_0a2c0,extra73_0a2c1,extra73_0a2c2⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|⟨extra73_0a6c0,extra73_0a6c1,extra73_0a6c2,extra73_0a6c3⟩|⟨extra73_0a7c0,extra73_0a7c1,extra73_0a7c2⟩|extra73_0a8
      ·linarith only[i0,extra73_0a0]
      ·linarith only[i0,extra73_0a1c0]
      ·linarith only[i0,extra73_0a2c0]
      ·linarith only[i0,extra73_0a3c0]
      ·linarith only[i0,extra73_0a4c0]
      ·linarith only[i0,extra73_0a5c0]
      ·linarith only[i0,extra73_0a6c0]
      ·linarith only[b.n1,b.p10,b.p15,b.tn,b.sn,b.ha,b.hm,fit65.size,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,cut,hpp,i0,i2,sale690,mv.si,mv.ht,deny73_1,deny73_3,extra73_0a7c1]
      ·linarith only[b.n1,b.p10,b.p14,b.p15,b.tn,b.sn,b.ha,b.hm,fit65.size,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,cut,hpp,i2,sale690,mv.si,mv.ht,deny73_1,deny73_3,extra73_0a8]
     ·have payPX:=prices ⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pay71PX143plainx0q3⟩
      norm_num[Line53.total,Line53.offset] at payPX
      exfalso
      have cc73:2*cr+256≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
      linarith only[b.n1,b.p10,b.p15,b.tn,b.sn,b.ha,b.hm,b.ixn,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,cut,hpp,fine,i0,band.mn,payPX,cc73,deny73_1,deny73_4]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨18324967,17589418,-16520460,4260859,9389746,-13650004,-3550398,0,862866,50,248347,1969607,-4526584,1175326,198474,290045,477100⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have payPX:=prices ⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pay71PX248plainx0q3⟩
     norm_num[Line53.total,Line53.offset] at payPX
     right;right;right;linarith only[b.n0,b.n1,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,fit65.size,gate.crossFour68,band.cc,band.xx,u0,fee,p2,jn,lm,gn,gm,failure,cut,hpp,fine256,locpi0,band.mn,payPX,b.p8,b.n3,b.p9,b.p11,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.cap,b.bn,b.tn,b.dn,b.un,b.hz,b.en,b.ht,b.hb,mn,jt,jo,ln]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have qfine512:=band.fine512 (by omega)
     have extra72a314x0:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra72a314x0
     have extra72a314x1:=prices ⟨1615291687,1417633487,-1586429013,346573513,947435034,-1293992548,-314124744,0,87405177,5000,28971902,43328664,-459508171,3130431077,19063073,36191002,45781479⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PX176plainx0q3⟩
     norm_num[Line53.total,Line53.offset] at extra72a314x1
     exfalso
     have cc73:2*cr+1024≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
     linarith only[gate.crossFour68,u0,b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.r0,b.r4,band.xx,fee,jn,lm,gm,failure,cut,hpp,locpi0,band.mn,qfine512,extra72a314x0,extra72a314x1,deny73_1,deny73_3,mv.un,cc73]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17952226,17713731,-16638065,4236130,9511250,-13746780,-3593074,0,912448,50,250106,1679983,-4554459,1075819,176268,368158,457494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have price2x151q3:=prices ⟨1615002398,1131579059,-1586520287,344122791,949960865,-1294067657,-316103236,0,89797542,5000,28973267,43346964,-458369276,3122079569,18450097,37043138,45574246⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cost702x151q3⟩
     norm_num[Line53.total,Line53.offset] at price2x151q3
     have qfine512:=band.fine512 (by omega)
     right;right;right
     linarith only[b.tn,gate.crossFour68,fit65.size,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.sn,b.ha,b.hm,band.cc,band.xx,fee,p2,jn,lm,gm,failure,cut,hpp,locpi0,price2x151q3,band.mn,qfine512]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     exfalso
     have cc73:2*cr+4096≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
     have line73:=pricesB ⟨16604605871471151542300055490433524,20128603059807117882536070039501104,-42744728919937876787261436898221376,5020850921912937648743963127175804,16351513538056000744886755321934884,-21372364459968938393630718449110688,-5556896678377006116414192412480888,0,26117672653160440134389536338472559,30653647493040948215944990556344712,550693429558681951024748298846208,0,-7277365460573809462929959025475390,0,208281433418692578835895596318147,416562866837385157671791192636294,865758521064480612428500510382320⟩ ⟨by decide,by decide,by decide,by rw[heq];exact P2048Ray73x483m0⟩
     norm_num[Line53.total,Line53.offset] at line73
     linarith only[b.n0,b.n3,b.p8,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r0,u0,band.xx,band.mn,p1,jn,ln,gn,gm,failure,fee,cut,hpp,fine2048,locpi0,b.p14,cc73,boostT,deny73_5,line73]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    by_cases h69:P=64
    ·have extraWide337:=prices ⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩ ⟨by decide,by decide,by decide,by rw[h69];rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x337r1⟩
     norm_num[Line53.total,Line53.offset] at extraWide337
     linarith only[b.tn,band.cap,band.cc,band.xx,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r6,fit65.area,fit65.range,band.mn,fee,pp,lm,gn,failure,b.p17,b.ht,b.hm,fit65.volume,fit65.variation,gate.cross15,jt,extraWide337]
    ·have p69:128≤P:=by unfold Levels53 at lev;omega
     have pp69:128≤(P:ℚ):=by exact_mod_cast p69
     have fine69:=band.fine p69
     have extraWide341:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 p69⟩
     norm_num[Line53.total,Line53.offset] at extraWide341
     linarith only[b.tn,band.cc,band.xx,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,fit65.area,fee,ln,lm,gn,failure,pp69,fine69,b.p8,b.p14,b.p17,b.ht,b.r3,fit65.high,fit65.variation,gate.cross15,jt,extraWide341]
   ·rw[max_eq_right cut] at fee
    by_cases h69:P=64
    ·have extraWide346:=prices ⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩ ⟨by decide,by decide,by decide,by rw[h69];rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x337r1⟩
     norm_num[Line53.total,Line53.offset] at extraWide346
     linarith only[b.tn,band.cap,band.cc,band.xx,b.p15,b.dn,b.un,b.sn,b.ha,fit65.area,fit65.range,band.mn,fee,pp,lm,gn,failure,cut,b.p8,b.p10,b.ht,b.r0,b.r3,fit65.volume,fit65.variation,gate.cross15,jt,extraWide346]
    ·have p69:128≤P:=by unfold Levels53 at lev;omega
     have pp69:128≤(P:ℚ):=by exact_mod_cast p69
     have fine69:=band.fine p69
     have extraWide350:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 p69⟩
     norm_num[Line53.total,Line53.offset] at extraWide350
     linarith only[b.tn,band.cc,band.xx,b.p15,b.dn,b.un,b.sn,b.ha,fit65.area,band.mn,fee,p2,lm,gn,failure,cut,pp69,b.n0,b.p8,b.p9,b.p14,b.ht,b.r0,b.r3,gate.cross15,jt,band.cap,extraWide350]
