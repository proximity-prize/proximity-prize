import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.LocalF128At512x65
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.ReceiptF69N1
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.ScoreBands69
import ProximityPrize.SubmissionBinaryLower.LevelBidsF128x72
import ProximityPrize.SubmissionBinaryLower.FreshF12864
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofE6463x88y0r5
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF12863x169y0r1
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF12863x239
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x97y0r12
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.PayF128L70N3
import ProximityPrize.SubmissionBinaryLower.LevelBidsF256x72
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofF12863N1
import ProximityPrize.SubmissionBinaryLower.LevelBidsF512x72
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofP6463N0
import ProximityPrize.SubmissionBinaryLower.ReceiptF69N4
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.LevelBidsF1024x72
import ProximityPrize.SubmissionBinaryLower.LevelBidsF2048x72

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 32000000
set_option maxRecDepth 9000
private theorem splitF128x72 {z y j c x:ℚ} (b:Band53 128 z y j c x) :
 (y=256∧j≤1∧z=0∧c≤0∧x≤0) ∨ (y=512∧j≤278∧z=0∧c≤0∧j≤128) ∨
 (y=768∧j≤278∧(y=768∧z≤128∧j≤161)) ∨
 (1024≤y∧y≤3840∧2*j+160≤y∧(y=1024∧z≤128∧j≤256)) ∨
 (1024≤y∧y≤3840∧2*j+160≤y∧(y=1280∧z≤256∧j≤249)) ∨
 (1024≤y∧y≤3840∧2*j+160≤y∧(y=1536∧z≤256∧j≤316)) ∨
 (1024≤y∧y≤3840∧2*j+160≤y∧(y=1792∧z≤384∧j≤350)) ∨
 (1024≤y∧y≤3840∧2*j+160≤y∧(y=2048∧z≤384∧j≤550∧4*j+z≤2200)) ∨
 (2304≤y∧2*j+1370≤y) ∨ (2304≤y∧2*j+1460≤y) ∨ (6400≤y∧7936≤y):=by
 rcases b.price128 rfl with lo|⟨a,u,v⟩|⟨a,u,v⟩|⟨a,u,v⟩|⟨a,u,v⟩|⟨a,u,v⟩|⟨a,u,v,c4⟩|⟨a,u,_⟩|a
 ·rcases b.p128 rfl with t|⟨a,r,s,t⟩|t|t|t|t
  ·exact .inl t
  ·exact .inr (.inl ⟨a,r,s,t,(b.envelope128 rfl).1 a⟩)
  all_goals linarith
 ·exact .inr (.inr (.inl ⟨a,by linarith, a,u.le,v⟩))
 ·exact .inr (.inr (.inr (.inl ⟨by linarith,by linarith,by linarith,a,u,v⟩)))
 ·exact .inr (.inr (.inr (.inr (.inl ⟨by linarith,by linarith,by linarith,a,u.le,v⟩))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith,by linarith,by linarith,a,u,v⟩)))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith,by linarith,by linarith,a,u.le,v⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith,by linarith,by linarith,a,u,v,c4⟩)))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,u⟩))))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨by linarith,a⟩))))))))))

private theorem priceLevel128x72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitnessF72 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,bonus72,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only [Fee53] at fee
  have fine:=band.fine (by decide)
  have rate0:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalF128At128x65_1⟩)
  norm_num[Line53.total,Line53.offset] at rate0
  have rate1:=prices ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF128x68p76ca51c093⟩)
  norm_num[Line53.total,Line53.offset] at rate1
  have rate2:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF128x68p836a443d35⟩)
  norm_num[Line53.total,Line53.offset] at rate2
  have rate3:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF128x68p86cb2384ee⟩)
  norm_num[Line53.total,Line53.offset] at rate3
  have rate4:=prices ⟨31253521,15626886,-24569925,5493721,6791841,-12284962,-2111486,0,2125247,50,0,5000000000,-4785072,20,310782,0,118067⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certF128fresh428 (P:=128) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate4
  have rate5:=prices _ fresh128v10
  norm_num[Line53.total,Line53.offset] at rate5
  have rate6:=prices _ fresh128v2
  norm_num[Line53.total,Line53.offset] at rate6
  have rate7:=prices _ fresh128v8
  norm_num[Line53.total,Line53.offset] at rate7
  have rate8:=prices ⟨183951573,175655592,-164982765,40908008,95409795,-136317204,-12548954,0,27762189,50,2480091,32553608,-67308317,20,4352937,946013,1568619⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_2_64 (P:=128) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate8
  have rate9:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩)
  norm_num[Line53.total,Line53.offset] at rate9
  have rate10:=prices ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x169y0r1⟩)
  norm_num[Line53.total,Line53.offset] at rate10
  have rate11:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (P:=128) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate11
  have rate12:=prices ⟨10000003000,9790651988,-9398112841,2111823569,5564380600,-3751021171,-435316256,0,1805253344,120,139567346,10240736040,-4113875264,10,276279973,0,100291852⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x66y0r11⟩)
  norm_num[Line53.total,Line53.offset] at rate12
  have rate13:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (P:=128) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate13
  have rate14:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 (P:=128) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate14
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[band.cc,fee,b.n3,b.un,b.sn,b.tn,b.n0,rate4,b.ha,rate11,b.p8,b.r4,b.p15,mv.core.plain53.r0,b.p11,b.p16,fine,b.p10,gate.short41b,mn,b.n1]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,fee,b.n3,rate11,mn,b.p8,b.ha,b.tn,b.un,gate.short41b,b.sn,fine,band.cc,b.r0,cut,b.hb,b.n1,b.p15,b.p11,rate4]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[band.cc,fee,b.n3,b.un,b.tn,fine,rate13,b.p8,b.p9,band.cap,b.p15,mv.core.plain53.r0,b.p11,b.p16,b.dn,b.p10,gate.short41b,rate14,mn]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cap,fee,b.n3,rate13,rate14,b.p8,b.dn,b.tn,b.un,gate.short41b,band.cc,b.p10,cut,b.p9,fine,b.p15,b.p11,mn]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[band.cc,fee,band.xx,rate2,b.un,b.tn,mv.core.plain53.r0,mn,rate14,b.p8,b.p9,band.cap,b.p15,rate12,b.p11,b.p16,b.dn,b.p10,fine,rate9,rate13]
   ·rw[max_eq_right cut] at fee
    rcases splitF128x72 band with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3,j1⟩|⟨i0,i1,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|improve|improve|⟨i0,improve⟩
    ·linarith only[b.n0,fee,i3,rate13,b.p15,b.un,b.p8,b.dn,rate6,b.ixn,rate2,b.sn,b.n1,b.p14,rate0,b.hb,b.p9,i1,i0,i4,b.tn,b.p11]
    ·have bonus:=bonus72 rfl i0 i2
     rw[max_eq_right cut] at bonus
     linarith only[b.n0,rate13,bonus,band.xx,b.hb,b.un,b.sn,b.dn,rate6,b.p11,b.ixn,rate2,b.p8,b.p14,b.n1,rate0,b.p9,b.tn,j1,i0,i3,b.p15]
    ·linarith only[b.n0,rate13,fee,band.xx,b.hb,b.un,b.sn,b.tn,rate6,b.p11,b.ixn,rate2,b.p8,mn,band.cc,rate0,b.p9,u0,improve,b.n1,b.p15]
    ·linarith only[b.n0,improve,fee,b.hb,b.un,b.sn,b.dn,rate6,b.ixn,b.p8,b.p15,band.cc,rate0,b.p9,rate13,rate2,b.tn,b.n1,b.p11,band.xx]
    ·linarith only[b.n0,fee,band.xx,b.hb,b.un,b.sn,b.tn,rate6,b.ixn,mn,b.p8,b.p15,band.cc,b.n1,b.p9,improve,rate2,rate13,u0,rate0,b.p11]
    ·linarith only[b.n0,fee,band.xx,b.hb,b.un,b.sn,b.tn,rate6,b.ixn,improve,b.p8,b.p15,band.cc,b.n1,b.p9,rate2,rate13,u0,rate0,b.p11]
    ·linarith only[b.n0,fee,band.xx,b.hb,b.un,b.sn,b.tn,rate6,b.ixn,mn,b.p8,b.p15,band.cc,b.n1,b.p9,improve,rate2,rate13,u0,rate0,b.p11]
    ·linarith only[b.n0,fee,band.xx,b.p14,b.sn,b.tn,b.dn,rate7,b.ixn,rate13,b.p8,b.p15,band.cc,b.n1,b.un,rate0,rate2,improve,b.hb,b.p11,b.ha]
    ·linarith only[b.n0,fee,band.xx,mn,b.un,b.sn,eqdt,rate5,b.ixn,rate4,b.p8,b.p15,band.cc,b.n1,b.p9,rate0,rate2,rate8,u0,improve,b.hb,b.p11]
    ·linarith only[b.n0,fee,band.xx,mn,b.un,b.sn,eqdt,rate5,b.ixn,rate4,b.p8,b.p15,band.cc,b.n1,b.p9,rate0,rate2,rate8,u0,improve,b.hb,b.p11]
    ·linarith only[b.tn,fee,band.xx,rate2,b.un,b.sn,b.dn,mn,b.ixn,fine,b.p8,b.p15,b.p11,b.n3,rate13,b.p9,rate5,b.n1,improve,rate8,b.hb,band.cc]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  constructor
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases splitF128x72 band with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3,j1⟩|⟨i0,i1,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|improve|improve|⟨i0,improve⟩
    ·linarith only[b.r0,i1,fee,b.r6,i3,band.zn,b.sn,u0,b.ha,b.tn,l1,jn,i4,rate2,gn,b.r3,b.p9,b.dn,b.n3,b.r4,b.p16,bad3,b.n1,hbad,rate9,i0,b.p15]
    ·have bonus:=bonus72 rfl i0 i2
     rw[max_eq_left cut] at bonus
     linarith only[b.tn,jn,bonus,band.xx,b.r6,band.zn,b.sn,u0,b.r3,bad3,rate2,l1,b.r4,b.r0,i0,b.p9,b.dn,b.n3,b.n1,b.p16,rate9,j1,gn,hbad,b.ha,i3,b.p15]
    ·linarith only[bad3,gn,fee,band.xx,band.cc,b.sn,u0,mn,rate9,b.r3,l1,b.r6,jn,b.r0,rate2,b.r4,b.p9,b.tn,b.dn,b.ha,b.p16,b.n1,i0,improve,hbad,b.n3,b.p15]
    ·linarith only[b.r6,jn,fee,band.xx,band.cc,b.sn,u0,bad3,gn,improve,l1,b.r0,rate2,b.r4,b.p9,b.dn,b.tn,b.ha,b.p16,rate9,b.r3,hbad,b.n3,b.n1,b.p15]
    ·linarith only[bad3,jn,fee,b.r6,band.cc,gn,b.sn,u0,b.n1,improve,b.r3,l1,b.tn,b.r0,mn,b.r4,b.p9,b.dn,b.n3,b.ha,b.p16,band.xx,hbad,rate9,rate2,b.p15]
    ·linarith only[gn,fee,band.xx,band.cc,b.dn,b.sn,u0,jn,rate9,b.r3,l1,b.r6,b.r0,improve,b.r4,b.p9,b.tn,b.n3,b.ha,b.p16,bad3,hbad,b.n1,rate2,b.p15]
    ·linarith only[b.n3,bad3,fee,band.xx,b.r0,band.cc,rate2,b.ha,improve,jn,gn,b.sn,u0,b.n1,b.dn,l1,b.r3,b.p9,b.r4,b.p16,b.r6,mn,b.p15,hbad,b.tn,rate9]
    ·linarith only[b.n3,bad3,fee,band.xx,b.ha,band.cc,rate2,b.r0,jn,b.r6,b.sn,u0,improve,b.n1,b.dn,l1,b.r3,b.p9,gn,b.p16,b.p15,b.r4,hbad,b.tn,rate9]
    ·linarith only[rate5,gn,fee,band.xx,b.r0,band.cc,b.dn,rate10,b.ha,rate2,jn,b.sn,u0,b.n1,l1,bad3,b.r3,b.p9,b.r6,b.tn,rate9,b.p16,b.r4,hbad,improve,mn,b.p15]
    ·linarith only[rate5,jn,fee,bad3,b.r0,band.cc,b.dn,band.xx,rate2,rate10,b.tn,b.sn,u0,b.n1,l1,b.r3,rate9,b.p9,gn,b.ha,b.p16,b.r4,b.r6,hbad,improve,mn,b.p15]
    ·linarith only[rate10,fee,rate2,b.r4,rate5,b.sn,u0,l1,band.xx,gn,b.r6,fine,b.n1,jn,b.r3,b.ha,b.p9,improve,b.r0,bad3,b.p16,band.cc,b.dn,hbad,b.n0,rate9,b.p15]
   ·rw[max_eq_right cut] at fee
    rcases splitF128x72 band with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3,j1⟩|⟨i0,i1,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|⟨i0,i1,i2,improve⟩|improve|improve|⟨i0,improve⟩
    ·linarith only[i0,fee,i3,band.zn,b.n0,u0,i4,l1,bad4,b.r3,b.n3,rate6,bad3,b.p8,b.p15,rate2,b.r0,b.p9,b.r4,hbad,b.dn,jn,gn,rate9,i1]
    ·have bonus:=bonus72 rfl i0 i2
     rw[max_eq_right cut] at bonus
     linarith only[gn,bonus,band.xx,rate6,b.n1,u0,rate2,l1,b.p14,b.r3,b.n3,i0,bad3,b.p8,b.p15,jn,b.r0,b.p9,b.r4,hbad,b.dn,i3,bad4,b.n0,j1]
    ·linarith only[gn,fee,band.xx,b.r4,b.n0,u0,rate2,l1,rate6,b.r3,b.n3,bad4,mn,b.p8,b.p15,band.cc,b.r0,b.p9,hbad,b.dn,i0,improve,jn,bad3,rate9]
    ·linarith only[fee,band.xx,b.n1,gn,u0,rate2,l1,b.r3,improve,b.n3,b.p15,band.cc,bad4,b.p10,b.p9,b.r4,hbad,bad3,b.dn,jn,rate6,b.n0]
    ·linarith only[gn,fee,b.n1,mn,u0,rate2,l1,rate6,b.r3,b.n3,band.xx,bad3,b.p15,band.cc,improve,b.p10,b.p9,b.r4,hbad,jn,b.dn,bad4,b.n0]
    ·linarith only[gn,fee,band.xx,b.r4,improve,u0,rate2,l1,b.r3,b.n3,b.p15,band.cc,rate6,b.p10,b.p9,hbad,b.n1,b.dn,jn,bad3,b.n0,bad4]
    ·linarith only[gn,fee,band.xx,b.r4,improve,u0,b.dn,l1,b.r3,b.n3,jn,mn,b.p15,band.cc,rate6,b.p10,b.p9,hbad,b.n1,bad4,bad3,b.n0,rate2]
    ·linarith only[bad3,fee,band.xx,b.r4,gn,u0,b.dn,improve,jn,b.r3,b.n3,rate2,b.p8,b.p15,band.cc,bad4,b.p9,hbad,b.n0,l1,b.r0,rate7,rate6]
    ·linarith only[fee,band.xx,bad3,gn,u0,b.dn,l1,b.r3,rate5,mn,b.tn,b.p15,band.cc,rate10,bad4,b.p9,b.r4,hbad,rate1,jn,rate2,improve,rate7,b.p10]
    ·linarith only[fee,b.tn,mn,bad3,u0,b.dn,l1,gn,b.r3,rate5,band.xx,b.p15,band.cc,rate10,bad4,b.p9,b.r4,hbad,rate1,jn,rate2,improve,rate7,b.p10]
    ·linarith only[b.n0,fee,band.xx,rate13,u0,b.r0,b.r4,b.r3,fine,jn,rate14,b.p8,b.p15,l1,bad3,b.p9,rate5,hbad,improve,gn,b.dn,rate2,band.cc,bad4,b.p14]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.un,fine,fee,band.xx,jn,band.cc,l1,rate3,hn,fit65.range,b.sn,b.ha,b.p15,b.r0,b.hz,gn,band.cap,b.n3,b.p16,gate.cross15,rate14,hbad,u0,b.r3,b.r6,b.r4,mn]
   ·rw[max_eq_right cut] at fee
    linarith only[b.tn,u0,fee,band.xx,b.r3,b.r4,rate3,b.n3,hn,b.p15,rate14,fit65.range,b.ha,gate.cross15,band.cc,b.sn,gn,hbad,b.un,l1,band.cap,cut,mn,b.hz,fine]

private theorem priceLevel256x72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitnessF72 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,bonus72,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only [Fee53] at fee
  have fine:=band.fine256 (by decide)
  have spare:joint+256≤x 15-2*x 19:=by
   rcases band.over256 (by unfold Levels53;omega) (by decide) with a|a
   ·linarith only[a,mn,band.zn]
   ·linarith only[a,mn,fine]
  have rate0:=prices ⟨1844988375,1754765740,-1648080002,400776380,960988897,-1361758257,-124899274,0,15000000020,2447019879,24775198,334084937,-683053285,10000,44769469,11870376,15612409⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalF128At256x65_0⟩)
  norm_num[Line53.total,Line53.offset] at rate0
  have rate1:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalF128At256x65_1⟩)
  norm_num[Line53.total,Line53.offset] at rate1
  have rate2:=prices ⟨2000030000,1643999641,-1999970000,461743088,1182929814,-1644665883,-146475438,0,320855956,10,32387089,208888559,-825161208,10000,55900878,17427601,18309430⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF256L70x1480x1⟩)
  norm_num[Line53.total,Line53.offset] at rate2
  have rate3:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF256x68p3adbdd4aa1⟩)
  norm_num[Line53.total,Line53.offset] at rate3
  have rate4:=prices _ fresh256v0
  norm_num[Line53.total,Line53.offset] at rate4
  have rate5:=prices _ fresh256v5
  norm_num[Line53.total,Line53.offset] at rate5
  have rate6:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩)
  norm_num[Line53.total,Line53.offset] at rate6
  have rate7:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (P:=256) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate7
  have rate8:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (P:=256) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate8
  have rate9:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 (P:=256) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate9
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.tn,band.cc,fee,rate8,b.un,b.sn,mn,rate7,b.n3,b.r6,b.p8,b.p9,b.n1,b.r0,b.p16,b.p15,b.n0,b.hb,fine,gate.short41b,b.ha]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,fee,b.n3,b.hm,b.tn,gate.short41b,band.cc,b.hb,cut,b.p9,b.sn,b.un,mn,rate7,b.n0,rate8,b.p15,fine]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.tn,band.cc,fee,spare,b.un,b.sn,b.dn,rate9,b.n3,b.ixn,b.p8,b.p9,mn,b.p11,b.p15,rate8,fine,b.hb,gate.short41b,b.p17]
   ·rw[max_eq_right cut] at fee
    linarith only[fee,b.n3,b.ixn,b.p8,rate9,b.p11,b.tn,b.dn,band.cc,b.hb,cut,b.p9,b.sn,b.un,mn,rate8,spare,fine,gate.short41b,b.p15]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.tn,band.cc,fee,spare,b.un,b.sn,b.dn,rate1,b.n3,b.ixn,b.p8,b.p9,mn,b.p11,b.p15,b.n0,rate9,b.hb,rate6,rate7,b.p17]
   ·rw[max_eq_right cut] at fee
    rcases band.p256 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·linarith only[i4,i3,fee,b.p14,b.p8,rate4,b.un,rate6,b.p11,rate0,b.tn,rate8,b.p9,b.dn,b.n1,b.p10,i1,b.n3,b.p15,i0]
    ·linarith only[i3,fee,band.xx,b.p14,b.p8,rate4,b.un,rate6,b.p11,rate8,b.tn,b.n1,b.p9,b.dn,rate0,b.p10,i1,b.n3,b.p15,i0]
    ·linarith only[band.cc,b.n1,fee,band.xx,mn,b.p8,b.n0,b.un,rate6,b.p11,rate8,b.tn,rate3,b.p9,b.dn,i0,b.p10,i1,b.n3,b.p15]
    ·linarith only[band.cc,i2,fee,band.xx,b.p8,b.n0,b.un,rate6,rate8,mn,b.p10,b.tn,rate3,b.p9,b.dn,b.n1,i0,b.n3,b.p15,b.p11]
    ·linarith only[band.cc,i2,fee,band.xx,b.p8,rate8,b.un,b.n0,b.p11,rate5,b.p10,b.tn,b.n1,b.p9,b.dn,rate1,mn,i0,b.n3,b.p15]
    ·linarith only[band.cc,i2,fee,band.xx,b.p8,b.n1,b.un,b.p11,mn,b.p10,b.n0,b.tn,rate8,b.p9,b.dn,rate5,i0,b.n3,rate1,b.p15]
    ·linarith only[band.cc,fine,fee,b.p11,b.p8,b.un,ri,mn,b.p10,b.tn,rate8,b.p9,b.dn,b.n1,rate1,band.xx,i0,b.n3,rate5,b.p15]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  constructor
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.p256 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·linarith only[i4,b.r6,fee,i3,u0,rate9,b.sn,rate6,l1,b.n3,i0,b.ha,i1,rate4,b.n0,b.r0,b.p9,jn,b.p14,b.p16,bad4,b.dn,gn,hbad,b.p15,b.r4,b.r3]
    ·linarith only[rate8,fee,band.xx,u0,rate3,b.sn,rate6,l1,b.n3,i3,b.ha,i1,i0,jn,bad4,b.r0,b.p9,b.dn,b.p14,b.r6,b.p16,gn,b.n0,hbad,b.p15,b.r4,b.r3]
    ·linarith only[gn,band.cc,fee,band.xx,u0,rate3,b.sn,rate6,l1,b.n3,i0,b.ha,i1,b.n0,jn,b.r6,b.r0,b.p9,b.p14,b.r4,b.p16,bad4,hbad,b.p15,b.dn,rate8,b.r3]
    ·linarith only[b.r6,b.n0,fee,band.xx,u0,rate3,b.sn,band.cc,rate8,b.n3,gn,b.ha,i2,bad4,jn,b.r0,b.p9,band.zn,b.r4,b.p16,rate6,l1,hbad,b.p15,b.dn,i0,b.r3]
    ·linarith only[b.r3,bad4,fee,band.xx,u0,b.sn,band.cc,l1,rate8,b.r6,b.ha,i2,gn,b.dn,b.r0,b.p9,rate3,b.r4,b.p16,rate1,rate6,b.n0,hbad,b.p15,jn,band.zn,i0]
    ·linarith only[band.cc,rate1,bad4,band.xx,u0,b.ha,b.sn,fee,b.p14,rate4,rate3,b.r3,i2,gn,jn,b.r6,b.r0,b.p9,b.r4,b.p16,b.n0,hbad,b.p15,b.dn,i0,l1,rate6]
    ·linarith only[bad3,b.r4,fee,band.xx,u0,fine,rate2,b.p10,rate4,l1,b.r3,rate6,jn,gd,b.r0,b.p9,band.zn,rate1,b.p16,b.n0,hbad,b.p15,b.dn,i0,band.cc,b.r6]
   ·rw[max_eq_right cut] at fee
    rcases band.p256 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·linarith only[b.r3,i4,fee,i3,b.r0,b.p8,bad4,b.p15,i0,u0,b.n0,b.n1,bad3,rate4,gn,b.r4,b.dn,b.p9,b.p14,l1,b.n3,jn,rate6,hbad,i1]
    ·linarith only[b.r4,fee,band.xx,gn,b.r3,i3,b.n0,bad3,b.p10,b.p15,u0,i0,b.n1,b.p9,b.n3,rate6,bad4,b.dn,rate4,l1,band.zn,jn,hbad,i1]
    ·linarith only[b.p14,l1,fee,band.xx,u0,rate4,b.p10,bad4,jn,bad3,rate6,b.r3,b.p9,gn,b.n3,b.p15,b.r4,b.dn,band.cc,i0,b.n1,b.n0,hbad,i1]
    ·linarith only[u0,i2,b.p8,band.xx,gn,b.r0,b.r3,b.n3,rate5,bad3,rate6,b.p14,b.dn,b.n0,b.p15,b.r4,rate4,b.p9,band.cc,l1,bad4,jn,fee,hbad,i0]
    ·linarith only[fee,bad4,band.xx,b.p8,b.p9,b.n0,b.r4,gn,u0,rate6,band.cc,b.n3,b.r0,bad3,b.p15,b.r3,rate5,b.p14,rate4,l1,b.dn,i2,jn,hbad,i0]
    ·linarith only[band.cc,i2,rate5,band.xx,rate3,b.n3,b.p14,b.dn,jn,b.r3,gn,rate1,u0,bad4,bad3,b.p15,b.p10,b.p9,b.r4,l1,b.n0,fee,hbad,i0]
    ·linarith only[band.cc,b.r0,fee,rate1,b.n0,rate2,b.dn,bad4,b.n3,band.xx,b.r4,b.r3,gn,u0,b.p15,fine,b.p8,b.p9,bad3,rate5,mn,jn,l1,hbad,i0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[hn,hbad,fee,band.xx,b.un,b.sn,b.r6,rate3,b.n3,l1,gn,spare,b.ha,b.n0,band.zn,b.r0,b.hb,b.dn,b.p16,rate9,b.r4,band.cc,b.p15,b.tn,fine,fit65.range]
   ·rw[max_eq_right cut] at fee
    linarith only[b.ha,fee,band.xx,b.un,b.n0,gn,b.hb,rate3,fit65.range,band.cc,hn,rate9,cut,b.n3,jn,b.p15,l1,spare,b.sn,b.r4,fit65.low,mn,fine,hbad]

private theorem priceLevel512x72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitnessF72 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,bonus72,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only [Fee53] at fee
  have fine:=band.fine512 (by decide)
  have rate0:=prices ⟨330308591,260175610,-358389192,76160308,217995206,-294139514,-23957575,0,51482554,588284029,5968076,8931342,-151110234,45598077,11685848,4843979,2994697⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF512x68p04c170f886⟩)
  norm_num[Line53.total,Line53.offset] at rate0
  have rate1:=prices ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF512x68p9ed7eb5a8b⟩)
  norm_num[Line53.total,Line53.offset] at rate1
  have rate2:=prices _ fresh512v0
  norm_num[Line53.total,Line53.offset] at rate2
  have rate3:=prices _ fresh512v3
  norm_num[Line53.total,Line53.offset] at rate3
  have rate4:=prices ⟨1000003000,979067899,-939808584,214083219,553553158,-767620377,-65023847,0,141292295,857634504,13957234,1011887032,-389633812,100,28933054,10022723,8127981⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x100⟩)
  norm_num[Line53.total,Line53.offset] at rate4
  have rate5:=prices ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x223⟩)
  norm_num[Line53.total,Line53.offset] at rate5
  have rate6:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (P:=512) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate6
  have rate7:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (P:=512) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate7
  have rate8:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 (P:=512) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate8
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[mn,band.cc,fee,b.tn,b.un,b.sn,gate.short41b,fine,b.ha,rate6,b.p8,b.r0,b.p17,b.n3,b.hb,b.p15,b.n0,b.p9,b.n1,rate7]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cc,rate7,fee,b.un,b.sn,b.n0,b.ha,b.tn,cut,b.r0,b.p8,b.p15,b.n1,b.p9,b.n3,rate6,fine,gate.short41b,mn,b.hb]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[mn,band.cc,fee,b.tn,b.un,b.sn,b.dn,gate.short41b,b.ixn,rate8,b.p8,b.p9,b.p17,b.n3,b.hb,b.p15,rate7,b.p11,fine,band.cap]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cc,band.cap,fee,b.un,rate7,b.p11,b.tn,cut,b.p10,mn,b.p8,b.p15,rate8,b.p9,b.n3,b.dn,fine,gate.short41b]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[mn,band.cc,fee,b.tn,b.un,b.sn,b.dn,b.n1,b.ixn,rate6,b.p8,b.p9,b.p17,rate7,b.hb,b.p15,b.n0,b.p11,fine,rate1,band.cap]
   ·rw[max_eq_right cut] at fee
    rcases band.p512 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
    ·linarith only[b.p15,fee,rate0,b.tn,rate1,i3,b.un,b.p11,b.n0,b.p10,i4,b.p9,b.n1,b.dn,b.p14,b.n3,rate7,b.p8,i1,i0]
    ·linarith only[b.hb,b.p8,fee,band.xx,b.tn,b.sn,i2,i3,b.un,rate0,b.p11,b.n0,i0,b.p9,rate1,b.dn,b.n1,b.n3,rate7,b.p15,i1,b.ixn]
    ·linarith only[b.p15,fee,band.xx,b.tn,rate0,b.un,mn,b.p11,b.n0,b.p10,rate1,b.p9,b.dn,b.n1,b.n3,rate7,i0,b.p8,i1,band.cc]
    ·linarith only[b.p15,i0,fee,band.xx,b.tn,i1,b.un,b.p11,b.n0,rate4,b.p14,b.p9,band.cc,b.dn,b.n1,rate3,b.p10,b.p8,rate1,rate7]
    ·linarith only[b.p15,fee,band.xx,b.tn,b.sn,mn,b.p11,b.un,b.n0,band.cc,b.hb,fine,b.p9,rate4,b.dn,b.n1,rate3,rate7,i0,b.p8,rate1,b.ixn]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  constructor
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.p9,b.p11,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hb,b.hm,b.r6,u0,band.cc,mn,band.cap,band.xx,rate5,rate1,rate7,fine,fee,jn,l1,gn,hbad,bad3]
   ·rw[max_eq_right cut] at fee
    rcases band.p512 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
    ·linarith only[b.p10,b.n0,fee,rate1,jn,l1,b.n3,b.n1,b.r3,rate0,gn,b.dn,bad4,b.p15,b.p9,b.r4,i0,i3,u0,rate2,b.p14,i1,hbad,i4]
    ·linarith only[b.n1,u0,fee,band.xx,jn,rate1,b.p9,gn,b.n0,b.dn,b.r3,b.r4,b.p15,l1,b.n3,rate0,bad4,b.p14,rate2,b.p10,i0,i1,hbad,i3]
    ·linarith only[b.n1,b.dn,fee,band.xx,jn,b.n3,l1,gn,b.p8,bad4,rate0,band.cc,b.p15,mn,b.r3,b.p9,b.n0,b.r4,u0,rate2,i0,b.r0,i1,hbad,rate1]
    ·linarith only[b.n0,fee,band.xx,jn,rate3,fine,i0,b.r4,b.n3,gn,b.p10,bad4,b.p15,b.p14,l1,band.cc,b.p9,b.dn,ri,rate2,u0,b.n1,hbad,b.r3]
    ·linarith only[band.cc,b.r0,fee,band.xx,jn,b.n3,l1,b.n1,b.p14,b.p8,b.n0,bad4,rate2,b.p15,fine,b.p9,b.dn,b.r4,u0,rate3,i0,gn,rate7,hbad,b.r3]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[fine,b.p15,fit65.low,b.n0,mn,rate8,b.n3,l1,gn,b.un,b.sn,fit65.range,b.r0,b.hb,rate1,b.r6,b.p16,b.ha,hbad,b.r4,fee,jn,hn,band.cap,band.cc]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cc,b.n3,band.cap,rate1,b.n0,rate8,l1,b.r4,gn,hn,b.p9,cut,b.p15,fit65.range,b.sn,mn,fine,fee,b.ha,b.r3,jn,hbad,b.un]

private theorem priceLevel1024x72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitnessF72 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,bonus72,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only [Fee53] at fee
  have fine:=band.fine512 (by decide)
  have rate0:=prices ⟨1854965632,1751438221,-1644932047,389078244,970096608,-1359167832,-120301282,0,263457629,10,24728100,165067781,-682479752,10000,47009072,14440552,15037660⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalF128At1024x65_0⟩)
  norm_num[Line53.total,Line53.offset] at rate0
  have rate1:=prices ⟨1481846933,987160488,-1382869081,308431379,826438033,-1134862392,-98321879,0,213407881,10,23112251,153464397,-573901893,10000,39576161,15632734,12290235⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF1024L70x1521x1⟩)
  norm_num[Line53.total,Line53.offset] at rate1
  have rate2:=prices ⟨1482516838,986937068,-1382657717,307496525,827198958,-1134688463,-98966257,0,2000000020,2000000010,23109089,154114030,-574647185,9919,39495863,15182756,12370782⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF1024t69⟩)
  norm_num[Line53.total,Line53.offset] at rate2
  have rate3:=prices ⟨336678728,3000,-539874901,96724126,340065584,-141366857,-29303976,0,60122042,5000,10865626,16229704,-230282616,100,21381814,11623815,3662997⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF1024x68p09980c0cdd⟩)
  norm_num[Line53.total,Line53.offset] at rate3
  have rate4:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF1024x68p90f6fabd81⟩)
  norm_num[Line53.total,Line53.offset] at rate4
  have rate5:=prices _ fresh1024v0
  norm_num[Line53.total,Line53.offset] at rate5
  have rate6:=prices _ fresh1024v1
  norm_num[Line53.total,Line53.offset] at rate6
  have rate7:=prices ⟨11531089173,30000003000,-29999997000,-1333246917,22480715911,-21147452994,-1333254917,0,2193752587,30000005000,1580890758,2355349723,-12086784487,30000000100,562662618,1612144097,166656924⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x239⟩)
  norm_num[Line53.total,Line53.offset] at rate7
  have rate8:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (P:=1024) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate8
  have rate9:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (P:=1024) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate9
  have rate10:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 (P:=1024) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate10
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[band.cc,fee,b.un,b.sn,rate9,band.zn,b.p11,b.n3,b.ha,b.p8,b.hm,mn,b.p15,b.hb,mv.core.plain53.r0,b.tn,b.n0,rate8,gate.short41b,fine,b.p16]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cc,b.p10,fee,b.tn,gate.short41b,b.p8,b.n0,b.p15,b.un,b.sn,b.ha,b.hm,band.zn,rate8,rate9,b.n3,b.p11,mn,fine,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[band.cc,fee,b.un,b.sn,b.dn,band.zn,b.n3,b.ixn,b.p8,b.p9,mn,b.p15,b.hb,mv.core.plain53.r0,b.tn,rate10,b.p11,rate9,gate.short41b,fine,b.p16]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cc,b.p10,fee,b.tn,gate.short41b,b.p8,rate10,b.p15,b.un,b.p9,band.zn,rate9,b.dn,b.n3,b.p11,mn,fine,cut]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[band.cc,fee,b.un,b.sn,b.dn,band.zn,b.p11,b.n3,b.ixn,b.n1,b.p8,b.p9,mn,b.p15,b.hb,mv.core.plain53.r0,b.tn,b.n0,rate9,rate4,fine,b.p16]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cc,b.p10,fee,band.xx,rate4,b.p8,b.p15,b.un,b.n1,rate1,b.tn,b.p9,band.zn,rate9,b.dn,b.n3,b.p11,mn,fine,rate0]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  constructor
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[band.cc,fee,band.xx,u0,rate4,b.sn,b.n1,b.dn,b.r3,l1,bad3,b.n3,b.p14,b.p15,b.r0,b.p9,b.r6,b.r4,b.p16,mn,hbad,jn,rate7,b.ha,fine,b.n0,gn]
   ·rw[max_eq_right cut] at fee
    rcases band.p1024 rfl with ⟨i0,i1,i2,i3,i4⟩|i0
    ·linarith only[rate4,fee,i4,b.r4,i1,i3,jn,b.n1,b.n3,u0,b.dn,b.p10,b.p15,gn,rate2,b.p9,rate5,hbad,i0,b.r3,l1,b.p14,b.n0,bad4]
    ·linarith only[fee,rate0,band.xx,b.n3,mn,b.p10,rate9,rate6,b.r4,u0,b.dn,b.p15,band.cc,rate1,jn,b.p9,bad4,hbad,i0,b.r3,fine,l1,b.n0,gn]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[gate.cross15,band.cc,fee,band.xx,b.un,hn,b.sn,b.hz,band.zn,b.n0,gn,l1,rate3,rate10,b.p15,b.r0,mn,b.p16,b.hb,b.ha,hbad,b.ht,fit65.range,b.n3,fine,b.r6,b.r4]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cc,b.ha,fee,band.xx,b.un,b.n3,b.sn,b.p15,fit65.range,b.n0,hn,mn,cut,gn,rate3,b.hb,b.hz,band.zn,hbad,rate10,b.tn,gate.cross15,fine,b.r4,l1]

private theorem priceLevel2048x72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitnessF72 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,bonus72,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only [Fee53] at fee
  have fine:=band.fine2048 (by decide)
  have rate0:=prices ⟨1879395631,1743290564,-1637224063,378150079,974681939,-1352824999,-91327260,0,311835695,988365557,24612776,388090543,-708007152,2794503183,46113589,0,17538693⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalF128At2048x65_0 (P:=2048) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate0
  have rate1:=prices ⟨2400030000,2069770608,-2399970000,547530629,1427598617,-1975122225,-171906574,0,2400000020,10,38399087,259148029,-997262084,9990,69299856,25140336,21488322⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF2048L70x1529x1⟩)
  norm_num[Line53.total,Line53.offset] at rate1
  have rate2:=prices _ fresh2048v0
  norm_num[Line53.total,Line53.offset] at rate2
  have rate3:=prices ⟨183910287,175669361,-164995791,40731832,95596691,-136327923,-12792565,0,28379758,99453849,2480286,32488805,-67651025,66033,4314398,807123,1599071⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_1_64 (P:=2048) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate3
  have rate4:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (P:=2048) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate4
  have rate5:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ (Eligible53.toF72 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 (P:=2048) (by decide)⟩)
  norm_num[Line53.total,Line53.offset] at rate5
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[band.cc,fee,b.tn,b.un,b.sn,rate4,gate.short41b,mn,b.n3,b.ha,b.p8,b.r3,fine,b.p17,rate5,b.n0,band.zn,b.p15,b.p11,b.r4]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cc,fee,b.hb,b.hm,b.sn,b.un,b.p15,rate4,fine,rate5,mn,cut,b.p9,b.n3,b.tn,b.p14,gate.short41b,b.n0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[band.cc,rate5,fee,b.tn,b.un,b.dn,gate.short41b,mn,b.n3,b.p8,b.p9,b.p17,rate4,fine,band.zn,b.p15,b.p11,b.p10]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cc,fee,b.tn,b.p10,b.un,b.p15,b.p8,rate4,rate5,fine,cut,b.p9,b.n3,b.dn,b.p14,gate.short41b,mn,b.p11]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[band.cc,rate1,band.xx,b.tn,b.un,b.dn,fee,mn,rate4,b.p8,b.p9,fine,b.n3,b.p17,rate0,band.zn,b.p15,b.p11,b.n1,b.p10]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cc,rate1,fee,band.xx,b.tn,b.p10,b.un,b.p15,b.p8,rate0,fine,rate3,mn,b.n3,b.p9,rate4,b.dn,b.p14,b.p11,b.n1]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  constructor
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.mass2048x69 rfl with c0|c0
    ·linarith only[jn,fee,band.xx,rate1,b.p14,b.dn,gd,bad3,b.r6,b.r4,b.r3,u0,rate4,b.p9,l1,fine,b.n1,b.p16,b.p10,b.n0,b.r0,hbad,b.p15,c0,mn,rate2]
    ·linarith only[band.cc,b.p10,fee,band.xx,rate3,b.r4,b.dn,fine,ln,bad5,b.n3,b.r6,b.r0,b.p9,rate5,b.r3,mn,b.p16,u0,b.n0,jn,hbad,b.p15,c0,gd,rate2]
   ·rw[max_eq_right cut] at fee
    rcases band.mass2048x69 rfl with c0|c0
    ·linarith only[rate1,fee,band.xx,b.r3,fine,c0,b.n1,jn,mn,cut,gd,u0,b.n0,rate4,b.p15,b.r4,hbad,b.p9,b.p8,l1,b.p14,b.r0,b.dn,bad3,rate2]
    ·linarith only[cut,fee,band.xx,b.p10,b.n3,jn,mn,b.n0,band.cc,b.p15,b.r3,gd,b.p8,ln,b.dn,b.r0,b.p9,rate3,u0,bad5,rate5,c0,fine,hbad,rate2]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.r0,fine,fit65.range,band.xx,b.p14,b.sn,b.ha,b.r3,hn,l1,b.r4,rate5,gn,b.p8,mn,b.n3,band.cc,b.p16,b.un,b.n0,b.r6,fee,hbad,b.p15,rate1,u0]
   ·rw[max_eq_right cut] at fee
    linarith only[band.cc,b.r0,fit65.range,band.xx,b.un,b.p8,hbad,fee,b.sn,l1,fine,b.ha,b.n3,rate5,b.p15,b.n0,b.dn,b.r4,b.hb,gn,rate1,b.p14,mn,hn,cut]

theorem activeF128y60 {P:ℤ} (hp:128≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitnessF72 P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
  rcases levels with rfl|rfl|rfl|rfl|rfl
  ·exact priceLevel128x72 gate fit65 src fan72 low crs3 mv u0 ri le w
  ·exact priceLevel256x72 gate fit65 src fan72 low crs3 mv u0 ri le w
  ·exact priceLevel512x72 gate fit65 src fan72 low crs3 mv u0 ri le w
  ·exact priceLevel1024x72 gate fit65 src fan72 low crs3 mv u0 ri le w
  ·exact priceLevel2048x72 gate fit65 src fan72 low crs3 mv u0 ri le w
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
