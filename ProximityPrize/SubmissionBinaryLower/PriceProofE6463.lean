import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.FreshE12864
import ProximityPrize.SubmissionBinaryLower.PointE6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteE64y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeE64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277380000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p0:=prices ⟨2134684448,1864998440,-1743547347,695469029,747325351,-286468707,-846041884,28009386,248301374,0,20000000,65359571,663623,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p0 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨37235456310,29995201001,-27622395265,13415769279,9582693234,-3194230371,-13096344322,1001,3194230372,0,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p1 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨3187124529,2864833791,-3672172515,1070463536,1149485084,-440409474,-1300853990,52693436,381760859,0,29245924,66593449,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y61 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p3
  constructor
  ·linarith only[b.n0,b.p13,b.p14,b.p16,b.p17,b.op3,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,b.r7,mn,band.cc,p1,low]
  ·linarith only[b.hz,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.ixn,b.r6,b.r7,ri,mn,low]
  ·intro db0 dt0 du0 ix0
   rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
   ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p13,b.p16,b.cor,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cc,p0,p2,roof]
   ·unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    linarith only[b.n0,b.n3,b.p9,b.p11,b.p12,b.p13,b.p16,b.cor,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,mn,band.cc,p0,p2,a0,a1,a2]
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
    rcases band.layer64 heq with layer|layer|layer
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n0,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ha,b.ixn,b.r4,mn,band.cap,band.cc,p2,crs3,jn,lm,gn,failure,fixed1,p4,layer,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n0,b.p9,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.r0,b.r1,mn,band.cap,band.cc,p2,crs3,jn,lm,gn,failure,fixed1,p4,layer,a0,a1,a2]
    ·linarith only[b.n0,b.p9,b.p13,b.p16,b.op1,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,mn,band.cap,band.cc,p1,p2,jt,jo,lm,gn,gm,failure,fixed0,layer]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·linarith only[b.n3,b.p8,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.tn,b.un,b.sn,b.ha,b.hm,b.r6,mn,band.cc,p2,crs3,jn,lm,gn,failure,fixed1,layer,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.r0,b.r1,mn,band.cc,p2,crs3,jn,lm,gn,failure,fixed1,layer,a0,a1,a2]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.un,b.ixn,b.r0,band.cap,band.cc,band.mn,p3,crs3,jn,lm,gn,failure,hpp,p4,fresh0,fresh1,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n0,b.n1,b.p11,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r1,band.cap,band.cc,band.mn,p3,crs3,jn,lm,gn,failure,hpp,p4,fresh0,fresh1,a0,a1,a2]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.un,b.ixn,b.r0,band.cap,band.cc,band.mn,p3,crs3,jn,lm,gn,failure,hpp,p4,fresh0,fresh1,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n0,b.n1,b.p11,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r1,band.cap,band.cc,band.mn,p3,crs3,jn,lm,gn,failure,hpp,p4,fresh0,fresh1,a0,a1,a2]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.un,b.ixn,b.r0,band.cap,band.cc,band.mn,p3,crs3,jn,lm,gn,failure,hpp,p4,fresh0,fresh1,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n0,b.n1,b.p11,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r1,band.cap,band.cc,band.mn,p3,crs3,jn,lm,gn,failure,hpp,p4,fresh0,fresh1,a0,a1,a2]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.un,b.ixn,b.r0,band.cap,band.cc,band.mn,p3,crs3,jn,lm,gn,failure,hpp,p4,fresh0,fresh1,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n0,b.n1,b.p11,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r1,band.cap,band.cc,band.mn,p3,crs3,jn,lm,gn,failure,hpp,p4,fresh0,fresh1,a0,a1,a2]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.ixn,b.r0,band.cc,band.mn,p3,crs3,jn,lm,gn,failure,hpp,fine,fresh0,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n0,b.n1,b.p11,b.p14,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.ixn,b.r1,band.cc,band.mn,p3,crs3,jn,lm,gn,failure,hpp,fine,fresh0,a0,a1,a2]
  ·linarith only[b.p13,b.p16,b.cor,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,b.r7,mn,band.cc,p2,low,jt,ln,lm,gn,failure]
  ·linarith only[b.p9,b.p13,b.p16,b.s,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,mn,band.cc,p2,p3,jt,jo,ln,lm,gn,failure]
