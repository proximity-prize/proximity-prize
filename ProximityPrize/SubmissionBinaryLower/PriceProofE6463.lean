import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.FreshE12864
import ProximityPrize.SubmissionBinaryLower.LocalE64At64x65
import ProximityPrize.SubmissionBinaryLower.PointE6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteE64y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeE64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<278761000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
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
  ·linarith only[b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,b.r7,fit65.range,mn,band.cc,p1]
  ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.ixn,b.r6,b.r7,fit65.low,ri,mn]
  ·intro db0 dt0 du0 ix0
   have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have fixed1:=prices ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_1_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed1
    have p4:=prices ⟨56186,56186,-61019,24901,25701,-9890,-29787,0,8972,0,1000,3708,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,rE64y62⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.gap,ri,mn,band.cap,band.cc,p3,fixed1,p4,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n0,b.n1,b.p9,b.p11,b.p12,b.p13,b.p16,b.dn,b.tn,b.un,b.ixn,fit65.gap,ri,mn,band.cap,band.cc,p3,fixed1,p4,a0,a1,a2]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n1,b.p8,b.p9,b.p11,b.p13,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.gap,ri,band.cap,band.cc,band.mn,p3,crs3,hpp,p4,fresh0,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n1,b.p9,b.p11,b.p12,b.p13,b.p16,b.dn,b.tn,b.un,b.ixn,fit65.gap,ri,band.cap,band.cc,band.mn,p3,crs3,hpp,p4,fresh0,a0,a1,a2]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.p8,b.p9,b.p11,b.p13,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,ri,band.cap,band.cc,band.mn,p2,p3,crs3,hpp,fine256,p4,fresh1,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.p9,b.p11,b.p12,b.p13,b.p16,b.dn,b.tn,b.un,b.ixn,ri,band.cap,band.cc,band.mn,p2,p3,crs3,hpp,fine256,p4,fresh1,a0,a1,a2]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.p8,b.p9,b.p11,b.p13,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,ri,band.cap,band.cc,band.mn,p2,p3,crs3,hpp,fine256,p4,fresh1,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.p9,b.p11,b.p12,b.p13,b.p16,b.dn,b.tn,b.un,b.ixn,ri,band.cap,band.cc,band.mn,p2,p3,crs3,hpp,fine256,p4,fresh1,a0,a1,a2]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.p8,b.p9,b.p11,b.p13,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,ri,band.cap,band.cc,band.mn,p2,p3,crs3,hpp,fine256,p4,fresh1,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.p9,b.p11,b.p12,b.p13,b.p16,b.dn,b.tn,b.un,b.ixn,ri,band.cap,band.cc,band.mn,p2,p3,crs3,hpp,fine256,p4,fresh1,a0,a1,a2]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    linarith only[b.hz,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,fit65.volume,ri,band.cc,band.mn,p2,hpp,fine2048,fresh1]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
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
     ·linarith only[b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,mn,band.cap,band.cc,p2,crs3,jn,ln,gn,gm,failure,fixed1,locpi0,layer,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n3,b.p11,b.p12,b.p13,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,mn,band.cap,band.cc,p2,crs3,jn,ln,gn,gm,failure,fixed1,locpi0,layer,a0,a1,a2]
    ·linarith only[b.n0,b.p9,b.p13,b.p16,b.op1,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,fit65.volume,mn,band.cap,band.cc,p2,jt,jo,lm,gn,gm,failure,fixed0,layer]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.un,b.r0,b.r4,mn,band.cc,p2,crs3,jn,lm,gn,gm,failure,fixed1,p4,locpi0,layer,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n0,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.r0,b.r1,mn,band.cc,p2,crs3,jn,lm,gn,gm,failure,fixed1,p4,locpi0,layer,a0,a1,a2]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.op1,b.un,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.op1,b.un,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p13,b.p16,b.op1,b.un,b.ixn,b.r0,b.r6,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i1,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p13,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,u0,band.cc,band.mn,p2,crs3,jn,ln,gm,failure,hpp,fresh1,i0,i1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,a0,a1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n3,b.p8,b.p10,b.p13,b.p14,b.p15,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,band.cc,p2,crs3,jn,ln,gn,gm,failure,fresh0,fresh1,i0,i2,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,p2,crs3,jn,ln,gn,gm,failure,fresh0,fresh1,i0,i2,a0,a1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p13,b.p15,b.p16,b.un,b.sn,b.hb,b.ixn,b.r0,fit65.low,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine,fresh0,i0,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.un,b.r1,fit65.low,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine,fresh0,i0,a0,a1,a2]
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
     ·linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.op1,b.un,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p13,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i1,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p13,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,a0,a1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,a0,a1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,a0,a1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine256,fresh0,fresh1,i0,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine256,fresh0,fresh1,i0,a0,a1,a2]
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
     ·linarith only[b.n1,b.n3,b.p13,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.op1,b.un,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p13,b.p15,b.p16,b.op1,b.un,b.sn,b.hb,b.ixn,b.r0,band.cc,band.mn,p1,p2,jn,ln,gn,gm,failure,hpp,fresh1,i0,i1,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,b.r6,band.cc,band.mn,p1,p2,jn,ln,gn,gm,failure,hpp,fresh1,i0,i1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n1,b.n3,b.p8,b.p13,b.p14,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,band.cc,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,b.r6,band.cc,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine256,fresh0,fresh1,i0,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine256,fresh0,fresh1,i0,a0,a1,a2]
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
     ·linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.op1,b.un,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine256,fresh0,fresh1,i0,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine256,fresh0,fresh1,i0,a0,a1,a2]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.un,b.r0,b.r6,b.r7,fit65.volume,band.cc,band.mn,p1,crs3,jn,ln,gn,gm,failure,hpp,fine2048,fresh1]
  ·linarith only[b.p13,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r4,b.r6,b.r7,fit65.low,fit65.range,fit65.volume,mn,band.cc,p2,jn,ln,lm,gn,failure]
  ·linarith only[b.p9,b.p13,b.p14,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,fit65.spread,mn,band.cc,p2,p3,jt,jo,ln,lm,gn,failure]
