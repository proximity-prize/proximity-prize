import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE128Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE128spread67
import ProximityPrize.SubmissionBinaryLower.BranchE256Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceNativeE1024x69
import ProximityPrize.SubmissionBinaryLower.PriceNativeE128x69
import ProximityPrize.SubmissionBinaryLower.PriceNativeE2048x69
import ProximityPrize.SubmissionBinaryLower.PriceNativeE256x69
import ProximityPrize.SubmissionBinaryLower.PriceNativeE512x69
import ProximityPrize.SubmissionBinaryLower.PriceNativeE64x69
import ProximityPrize.SubmissionBinaryLower.PriceUnitE512x69
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.FreshE12864
import ProximityPrize.SubmissionBinaryLower.LocalE64At64x65
import ProximityPrize.SubmissionBinaryLower.PointE6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeE64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279683000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨37235456310,29995201001,-27622395265,13415769279,9582693234,-3194230371,-13096344322,1001,3194230372,0,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p1 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨3187124529,2864833791,-3672172515,1070463536,1149485084,-440409474,-1300853990,52693436,381760859,0,29245924,66593449,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y61 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p3
  constructor
  ·have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have co_SpanE64new69:=prices ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE64new69⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE64new69
    linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,fit65.volume,mv.core.plain53.r2,gate.crossFour68,band.cap,band.cc,mn,co_SpanE64new69]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have co_SpanE128new69:=prices ⟨14254922,11127084,-10703293,5034487,3735666,-1243889,-5002021,0,1243889,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE128new69⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE128new69
    linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,mv.core.plain53.r2,gate.cross15,gate.crossFour68,band.cap,band.cc,band.mn,hpp,co_SpanE128new69]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have co_SpanE256new69:=prices ⟨14254922,11127084,-10703293,5034487,3735666,-1243889,-5002021,0,1243889,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE256new69⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE256new69
    linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,mv.core.plain53.r2,gate.cross15,gate.crossFour68,band.cap,band.cc,band.mn,hpp,co_SpanE256new69]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have co_SpanE512new69:=prices ⟨14225258,11112254,-10689023,5003962,3754514,-3606159,-4992514,0,1236553,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE512new69⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE512new69
    linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,mv.core.plain53.r2,gate.cross15,gate.crossFour68,band.cap,band.cc,band.mn,hpp,co_SpanE512new69]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have co_SpanE1024new69:=prices ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE1024new69⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE1024new69
    linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,mv.core.plain53.r2,gate.cross15,gate.crossFour68,band.cap,band.cc,band.mn,hpp,co_SpanE1024new69]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have co_SpanE2048new69:=prices ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE2048new69 le_rfl⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE2048new69
    linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,mv.core.plain53.r2,gate.cross15,gate.crossFour68,band.cap,band.cc,band.mn,hpp,co_SpanE2048new69]
  ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.ixn,b.r6,b.r7,fit65.low,ri,mn]
  ·intro db0 dt0 du0 ix0
   have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have fixed1:=prices ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_1_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed1
    have p4:=prices ⟨56186,56186,-61019,24901,25701,-9890,-29787,0,8972,0,1000,3708,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,rE64y62⟩⟩
    norm_num[Line53.total,Line53.offset] at p4

    have fixed0:=prices ⟨48819126,46734500,-44578460,18874260,18147647,-36484871,-21415515,1500000,5669098,50,334244,100,93800,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_0_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed0
    have locpi0:=prices ⟨1947423700,1649501500,-1548511500,554389700,725473000,1669505200,-770690900,0,261579000,5000,23285600,172056500,5000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cLocalE64At64x65_0⟩⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·rcases band.layer64 heq with cut68|cut68|cut68
     ·linarith only[b.n3,b.p8,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.mn,crs3,pp,p2,fixed1,roof,locpi0,cut68]
     ·linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,fit65.variation,band.mn,pp,roof,fixed0,cut68]
     ·linarith only[b.n0,b.p8,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.mn,crs3,pp,p3,fixed1,p4,roof,cut68]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     rcases band.layer64 heq with cut68|cut68|cut68
     ·linarith only[b.n3,b.p9,b.p11,b.p12,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,band.cap,band.cc,band.mn,crs3,pp,p2,fixed1,a0,a1,a2,locpi0,cut68]
     ·linarith only[b.hz,b.n0,b.n1,b.p9,b.p11,b.p12,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,band.cap,band.cc,fit65.variation,band.mn,pp,a0,a1,a2,fixed0,cut68]
     ·linarith only[b.n0,b.p9,b.p11,b.p12,b.p13,b.p14,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,band.cc,band.mn,crs3,pp,p3,fixed1,p4,a0,a1,a2,cut68]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·have co_planE128spread1x66:=prices ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,planE128spread1x66⟩⟩
     norm_num[Line53.total,Line53.offset] at co_planE128spread1x66
     have co_priceE128denx67:=prices ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,priceE128denx67⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE128denx67
     have co_priceE128spreadx67:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,priceE128spreadx67⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE128spreadx67
     linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.dn,b.un,b.sn,b.hm,b.ixn,b.r6,gate.crossFour68,band.cap,band.cc,dt0,hpp,p4,roof,band.mn,co_planE128spread1x66,co_priceE128denx67,co_priceE128spreadx67]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     have co_planE128spread1x66:=prices ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,planE128spread1x66⟩⟩
     norm_num[Line53.total,Line53.offset] at co_planE128spread1x66
     have co_priceE128denx67:=prices ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,priceE128denx67⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE128denx67
     have co_priceE128spreadx67:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,priceE128spreadx67⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE128spreadx67
     linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,gate.crossFour68,band.cap,band.cc,dt0,hpp,p4,a0,a1,a2,band.mn,co_planE128spread1x66,co_priceE128denx67,co_priceE128spreadx67]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·have co_fixed69x2500:=prices ⟨1600002000,2000,-1599999000,491971068,800220847,1600000000,-779460432,17373419,266738949,1600002000,29564160,7651637,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,fixed69x2500⟩⟩
     norm_num[Line53.total,Line53.offset] at co_fixed69x2500
     have co_planE256spread1x66:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_planE256spread1x66
     have co_siteE128x1x60:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_siteE128x1x60
     linarith only[b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.dn,b.un,b.sn,b.hm,b.ixn,gate.crossFour68,band.cap,band.cc,p2,dt0,hpp,p4,roof,band.mn,co_fixed69x2500,co_planE256spread1x66,co_siteE128x1x60]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     have co_fixed69x2500:=prices ⟨1600002000,2000,-1599999000,491971068,800220847,1600000000,-779460432,17373419,266738949,1600002000,29564160,7651637,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,fixed69x2500⟩⟩
     norm_num[Line53.total,Line53.offset] at co_fixed69x2500
     have co_planE256spread1x66:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_planE256spread1x66
     have co_siteE128x1x60:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_siteE128x1x60
     linarith only[b.n1,b.p9,b.p11,b.p12,b.p13,b.p16,b.dn,b.un,b.ixn,b.r6,mv.core.plain53.r2,gate.crossFour68,band.cap,band.cc,p2,dt0,hpp,p4,a0,band.mn,co_fixed69x2500,co_planE256spread1x66,co_siteE128x1x60]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·have co_UnitE512new69:=prices ⟨200002000,195814980,-260045952,68935919,84598156,-33654444,-90825871,0,28127667,2000,2791547,2854896,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,UnitE512new69⟩⟩
     norm_num[Line53.total,Line53.offset] at co_UnitE512new69
     linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.den,band.cc,ri,hpp,fine256,fresh1,roof,band.mn,co_UnitE512new69]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     have co_UnitE512new69:=prices ⟨200002000,195814980,-260045952,68935919,84598156,-33654444,-90825871,0,28127667,2000,2791547,2854896,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,UnitE512new69⟩⟩
     norm_num[Line53.total,Line53.offset] at co_UnitE512new69
     linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p12,b.p13,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.den,band.cc,ri,hpp,fine256,fresh1,a0,a2,band.mn,co_UnitE512new69]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·have co_priceE256gapx67:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE256gapx67
     have co_cashE1024x68p5721477724:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
     norm_num[Line53.total,Line53.offset] at co_cashE1024x68p5721477724
     linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,gate.cross3,band.cap,band.cc,dt0,hpp,fine256,p4,roof,band.mn,co_priceE256gapx67,co_cashE1024x68p5721477724]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     have co_priceE256gapx67:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE256gapx67
     have co_cashE1024x68p5721477724:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
     norm_num[Line53.total,Line53.offset] at co_cashE1024x68p5721477724
     linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,mv.core.plain53.r2,gate.cross3,band.cap,band.cc,dt0,hpp,fine256,p4,band.mn,co_priceE256gapx67,co_cashE1024x68p5721477724]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    linarith only[b.hz,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,fit65.volume,ri,band.cc,band.mn,p2,hpp,fine2048,fresh1]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have fixed0:=prices ⟨48819126,46734500,-44578460,18874260,18147647,-36484871,-21415515,1500000,5669098,50,334244,100,93800,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_0_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed0
    have fixed1:=prices ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_1_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed1
    have p4:=prices ⟨56186,56186,-61019,24901,25701,-9890,-29787,0,8972,0,1000,3708,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,rE64y62⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    have locpi0:=prices ⟨1947423700,1649501500,-1548511500,554389700,725473000,1669505200,-770690900,0,261579000,5000,23285600,172056500,5000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cLocalE64At64x65_0⟩⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    rcases band.layer64 heq with layer|layer|layer
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have aff68_1:=prices ⟨466400316,20939660,-568547085,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p7e9c8d0cf3⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_1
      right;left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p15,b.p16,b.dn,b.un,b.sn,b.hb,b.hm,b.ixn,b.r0,band.cap,band.cc,band.mn,pp,jn,ln,gm,failure,locpi0,layer,roof,gate.crossFour68,aff68_0,aff68_1]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have aff68_1:=prices ⟨466400316,20939660,-568547085,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p7e9c8d0cf3⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_1
      right;left;linarith only[b.n1,b.n3,b.p9,b.p16,b.p17,b.un,b.ixn,b.r0,b.r6,band.cap,band.cc,band.mn,pp,jn,ln,gn,gm,failure,locpi0,layer,a2,gate.crossFour68,mv.core.plain53.r3,aff68_0,aff68_1]
    ·left;linarith only[b.n0,b.p9,b.p13,b.p16,b.op1,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,fit65.volume,mn,band.cap,band.cc,p2,jt,jo,lm,gn,gm,failure,fixed0,layer]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right
      left
      linarith only[b.n3,b.p13,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.hb,b.hm,b.ixn,b.r0,gate.cross15,gate.crossFour68,band.cc,mn,jn,lm,gn,gm,failure,fixed0,fixed1,layer,roof,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right
      left
      linarith only[b.n3,b.p9,b.p12,b.p13,b.p16,b.tn,b.un,b.r0,b.r1,b.r6,mv.core.plain53.r3,gate.cross15,gate.crossFour68,band.cc,mn,jn,lm,gn,gm,failure,fixed0,fixed1,layer,a0,aff68_0]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p8,b.p13,b.p15,b.p16,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,crs3,p2,jn,ln,gn,gm,failure,i0,i1,i2,i3,roof,gate.crossFour68,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.un,b.r0,b.r1,crs3,p2,jn,ln,gn,gm,failure,i0,i1,i3,a0,gate.crossFour68,mv.core.plain53.r0,mv.core.plain53.r2,aff68_0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p8,b.p13,b.p15,b.p16,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,crs3,p2,jn,ln,gn,gm,failure,i0,i1,i2,i3,roof,gate.crossFour68,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.un,b.r0,b.r1,crs3,p2,jn,ln,gn,gm,failure,i0,i1,i3,a0,gate.crossFour68,mv.core.plain53.r0,mv.core.plain53.r2,aff68_0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p13,b.p15,b.p16,b.un,b.ixn,b.r0,b.r4,band.cc,band.mn,crs3,p2,jn,ln,gn,gm,failure,hpp,i0,i1,roof,gate.crossFour68,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p11,b.p13,b.p16,b.un,b.sn,b.ha,b.r0,b.r1,band.cc,band.mn,crs3,u0,p2,jn,ln,gm,failure,hpp,i0,i1,a0,gate.crossFour68,mv.core.plain53.r0,mv.core.plain53.r2,aff68_0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.un,b.r0,b.r4,band.cc,band.mn,crs3,p2,jn,ln,gn,gm,failure,hpp,i1,i2,roof,gate.crossFour68,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p16,b.p17,b.un,b.r0,b.r1,band.cc,band.mn,crs3,p2,jn,ln,gn,gm,failure,hpp,i1,i2,a0,a1,a2,gate.crossFour68,mv.core.plain53.r2,aff68_0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.un,b.r0,b.r4,band.cc,crs3,p2,jn,ln,gn,gm,failure,i0,i2,roof,gate.crossFour68,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p14,b.p16,b.p17,b.un,b.r0,b.r1,band.cc,crs3,p2,jn,ln,gn,gm,failure,i1,i2,a0,a1,a2,gate.crossFour68,mv.core.plain53.r2,aff68_0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p13,b.p15,b.p16,b.un,b.sn,b.hb,b.ixn,b.r0,fit65.low,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine,fresh0,i0,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.un,b.r1,fit65.low,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine,fresh0,i0,a0,a1,a2]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·right
      right
      have co_fixed69x2531:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at co_fixed69x2531
      linarith only[b.n1,b.n3,b.p8,b.p13,b.p15,b.p16,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r0,u0,ri,jn,lm,gn,gm,failure,i0,i1,i2,i3,roof,co_fixed69x2531]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      right
      right
      have co_fixed69x2531:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at co_fixed69x2531
      linarith only[b.n1,b.n3,b.p9,b.p12,b.p13,b.p14,b.p16,b.dn,b.tn,b.ixn,b.r0,b.r6,mv.core.plain53.r2,u0,ri,jn,lm,gm,failure,i0,i1,i3,a0,co_fixed69x2531]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·by_contra! contra69
      obtain ⟨no0,no1,no2⟩:=contra69
      linarith only[b.n3,b.p8,b.p11,b.p13,b.p15,b.p16,b.un,b.sn,b.ha,b.hb,b.ixn,fit65.width,gate.cross3,gate.crossFour68,jn,lm,gn,gm,failure,fresh1,i0,i1,i2,i3,roof,no2,no0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      by_contra! contra69
      obtain ⟨no0,no1,no2⟩:=contra69
      linarith only[b.n3,b.p11,b.p12,b.p13,b.p14,b.p16,b.un,b.sn,b.ha,b.r0,fit65.width,mv.core.plain53.r0,mv.core.plain53.r3,gate.cross3,gate.crossFour68,jn,lm,gn,gm,failure,fresh1,i0,i1,i3,a0,no2,no0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·right
      right
      linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.tn,b.un,b.ixn,b.r0,b.r4,mv.core.plain53.r0,gate.cross3,gate.crossFour68,band.cc,jn,lm,gn,gm,failure,hpp,fresh1,i0,i1,roof,band.mn]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      right
      right
      linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.tn,b.un,b.r0,b.r1,mv.core.plain53.r0,mv.core.plain53.r2,gate.cross3,gate.crossFour68,band.cc,jn,lm,gn,gm,failure,hpp,fresh1,i0,i1,a0,band.mn]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left
      linarith only[b.n1,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,b.r0,b.r4,gate.cross15,gate.crossFour68,band.cc,p2,jn,ln,gm,failure,hpp,fresh1,i0,i2,roof,band.mn]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left
      linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.un,b.r0,mv.core.plain53.r0,gate.cross15,gate.crossFour68,band.cc,p2,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,a0,a1,a2,band.mn]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·right
      right
      linarith only[b.n1,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.tn,b.un,b.ixn,b.r0,gate.cross3,gate.crossFour68,band.cc,jn,lm,gn,gm,failure,hpp,fresh1,i0,i2,roof,band.mn]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      right
      right
      linarith only[b.n1,b.n3,b.p13,b.p16,b.p17,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,mv.core.plain53.r0,mv.core.plain53.r3,gate.cross3,gate.crossFour68,band.cc,jn,lm,gn,gm,failure,hpp,fresh1,i0,i2,band.mn]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,a0,a1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·by_contra! contra69
      obtain ⟨no0,no1,no2⟩:=contra69
      linarith only[b.n3,b.p8,b.p9,b.p13,b.p16,b.un,b.ixn,b.r0,fit65.width,mv.core.plain53.r0,gate.cross3,gate.crossFour68,band.cc,jn,lm,gn,gm,failure,hpp,fine256,fresh1,i0,roof,band.mn,no2,no0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      by_contra! contra69
      obtain ⟨no0,no1,no2⟩:=contra69
      linarith only[b.n3,b.p9,b.p13,b.p16,b.p17,b.un,b.r0,fit65.width,mv.core.plain53.r0,gate.cross3,gate.crossFour68,band.cc,jn,lm,gn,gm,failure,hpp,fine256,fresh1,i0,a0,a1,a2,band.mn,no2,no0]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·right
      right
      linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.tn,b.un,b.r4,mv.core.plain53.r0,gate.cross3,gate.crossFour68,jn,lm,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      by_contra! contra69
      obtain ⟨no0,no1,no2⟩:=contra69
      linarith only[b.n3,b.p11,b.p12,b.p13,b.p14,b.p16,b.un,b.sn,b.ha,b.r0,fit65.width,mv.core.plain53.r0,mv.core.plain53.r3,gate.cross3,gate.crossFour68,jn,lm,gn,gm,failure,fresh1,i0,i1,i3,a0,no2,no0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.op1,b.un,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p13,b.p15,b.p16,b.op1,b.un,b.sn,b.hb,b.ixn,b.r0,band.cc,band.mn,p1,p2,jn,ln,gn,gm,failure,hpp,fresh1,i0,i1,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,b.r6,band.cc,band.mn,p1,p2,jn,ln,gn,gm,failure,hpp,fresh1,i0,i1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p8,b.p13,b.p14,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,band.cc,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,b.r6,band.cc,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·by_contra! contra69
      obtain ⟨no0,no1,no2⟩:=contra69
      linarith only[b.n3,b.p8,b.p9,b.p13,b.p16,b.un,b.ixn,b.r0,fit65.width,mv.core.plain53.r0,gate.cross3,gate.crossFour68,band.cc,jn,lm,gn,gm,failure,hpp,fine256,fresh1,i0,roof,band.mn,no2,no0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      by_contra! contra69
      obtain ⟨no0,no1,no2⟩:=contra69
      linarith only[b.n3,b.p9,b.p13,b.p16,b.p17,b.un,b.r0,fit65.width,mv.core.plain53.r0,gate.cross3,gate.crossFour68,band.cc,jn,lm,gn,gm,failure,hpp,fine256,fresh1,i0,a0,a1,a2,band.mn,no2,no0]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    rcases band.p1024 heq with ⟨i0,i1,i2,i3,i4⟩|i0
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.op1,b.un,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right
      left
      linarith only[b.n0,b.n3,b.p13,b.p15,b.p16,b.p17,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,fit65.low,fit65.range,gate.crossFour68,band.cc,jn,lm,gn,gm,failure,hpp,fine256,i0,roof,aff68_0,band.mn]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right
      left
      linarith only[b.n0,b.n3,b.p9,b.p12,b.p13,b.p16,b.un,b.r0,b.r1,fit65.low,fit65.range,mv.core.plain53.r0,gate.crossFour68,band.cc,jn,lm,gn,gm,failure,hpp,fine256,i0,a0,a2,aff68_0,band.mn]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    left
    linarith only[b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.un,b.r0,b.r6,mv.core.plain53.r2,mv.core.plain53.r3,gate.cross15,gate.crossFour68,band.cc,p2,jn,ln,gn,gm,failure,hpp,fine2048,fresh1,band.mn]
  ·linarith only[b.p13,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r4,b.r6,b.r7,fit65.low,fit65.range,fit65.volume,mn,band.cc,p2,jn,ln,lm,gn,failure]
