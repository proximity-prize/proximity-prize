import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.LevelBidsA72
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofA3263x273
import ProximityPrize.SubmissionBinaryLower.ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.PriceLiveA64x89q3N70
import ProximityPrize.SubmissionBinaryLower.PriceLiveA1024x142q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofA6463N0
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.FreshA6464
import ProximityPrize.SubmissionBinaryLower.LocalA64At2048x65
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.LocalA64At64x65
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
open B6407NativePlace
set_option maxHeartbeats 24000000
private theorem activeA64y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have pr0:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr1:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr4:=prices ⟨150000450,148511328,-149999900,68406235,56042090,-124447726,-20755365,1500000,13373600,50,652645,3549490,-49375322,14958004,3488550,5381365,1285139⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_0_64 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr4
  have pr9:=prices ⟨18650133,17480972,-16417866,4930079,8636101,8635801,0,0,5406240,50,246812,3655024,-8176213,2601200,398850,25955,433533⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalA64At64x65_0⟩
  norm_num[Line53.total,Line53.offset] at pr9
  have pr10:=prices ⟨1452297203,1754129611,-1647478201,510369286,850900773,-1361263040,-12191001,0,554642103,2199970842,24766195,139784649,-806519407,266238200,35239227,0,44371367⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalA64At64x65_1⟩
  norm_num[Line53.total,Line53.offset] at pr10
  have pr12:=prices ⟨1197589063,1008973608,-1202757534,342029668,634894335,-976908003,2984285,0,278904382,714577672,23202853,59152591,-585074977,140218744,38806904,26435584,23369774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cost70A64x89q3⟩
  norm_num[Line53.total,Line53.offset] at pr12
  have pr13:=prices ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA64x0x60⟩
  norm_num[Line53.total,Line53.offset] at pr13
  have pr14:=prices ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA64x1x60⟩
  norm_num[Line53.total,Line53.offset] at pr14
  have pr23:=prices ⟨1314582838,795421664,-1286980293,380685263,673396329,-1054065592,2832986,0,335320407,768694958,22096229,63208986,-627548314,165340445,39842895,18277291,27556724⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashA64x68pc3cb81c612⟩
  norm_num[Line53.total,Line53.offset] at pr23
  have payA64wx72Rate:=prices ⟨100100128,100100128,-113899006,32913748,60231895,-93129563,-1000000,0,27734631,152670489,2132392,5596723,-55523226,13839870,3434207,2396927,2306644⟩ payA64wx72
  norm_num[Line53.total,Line53.offset] at payA64wx72Rate
  constructor
  ·right
   linarith only[b.n0,b.n1,b.p10,b.p14,b.p15,b.p17,b.un,b.sn,b.ha,b.ixn,b.r4,gate.short41b,gate.short63,band.cc,mn,fee,pr0,pr13]
  ·linarith only[b.n1,b.p8,b.p10,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.short41b,band.cc,mn,fee,pr0,pr13]
  ·intro eqdb eqdt eqdu eqix
   rcases band.layer64 rfl with layer64|layer64|layer64
   ·linarith only[b.n1,b.p8,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,band.cc,mn,band.cap,band.xx,fee,pr9,pr10,pr13,payA64wx72Rate,layer64]
   ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r0,b.r6,gate.short41b,gate.crossFour68,band.cc,mn,band.cap,band.xx,fee,pr4,pr13,layer64]
   ·linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r6,band.cc,mn,band.xx,fee,pr4,pr12,pr13,pr14,payA64wx72Rate,layer64]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases band.layer64 rfl with layer64|layer64|layer64
   ·linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.ixn,b.r6,u0,fit65.size,band.cc,mn,band.cap,band.xx,fee,pr1,pr9,pr13,payA64wx72Rate,jn,l1,hbad,bad3,layer64]
   ·linarith only[b.n0,b.n1,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,gate.crossFour68,fit65.variation,band.cc,mn,band.cap,band.xx,fee,pr4,jn,l1,hbad,bad5,layer64]
   ·rcases band.sharp64 rfl with sharp64|sharp64|sharp64
    ·linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,fit65.size,band.cc,mn,band.xx,fee,pr1,pr13,payA64wx72Rate,jn,l1,hbad,bad3,bad4,layer64,sharp64]
    ·linarith only[b.n0,b.n1,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,gate.crossFour68,fit65.variation,band.cc,mn,band.xx,fee,pr4,jn,l1,hbad,bad5,layer64,sharp64]
    ·linarith only[b.n1,b.p8,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,fit65.size,band.cc,mn,band.xx,fee,pr1,pr12,pr13,payA64wx72Rate,jn,l1,gn,hbad,bad3,bad4,sharp64]
  ·linarith only[b.n0,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,gate.crossFour68,fit65.low,fit65.range,band.cc,mn,band.cap,band.xx,fee,pr1,pr4,pr13,pr23,hn,l1,gn,hbad]

private theorem activeA128y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine:=band.fine (by decide)
  have tiny128Prem:joint≤128 ∨ 768≤x 15-2*x 19:=by
   rcases band.p128 rfl with ⟨_,i,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|a
   ·left;linarith only[i]
   ·exact .inl ((band.envelope128 rfl).1 a)
   all_goals right;linarith only[a]
  have half128Prem:=band.strong128 rfl
  have mid128Prem:=(band.envelope128 rfl).2.2
  have pr0:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr1:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr15:=prices ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cost70A128x108q3⟩
  norm_num[Line53.total,Line53.offset] at pr15
  have pr16:=prices ⟨1861387531,1714236277,-1642905854,498890462,858617053,-1357500495,0,0,499773498,1642935864,24697785,359825042,-807726815,242416276,42570387,10479192,40401046⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalA64At128x65_1⟩
  norm_num[Line53.total,Line53.offset] at pr16
  have pr17:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr17
  have pr24:=prices ⟨1856333212,1750982119,-1644500558,507145820,851673963,-1358812763,0,0,479419312,10,24721644,351891787,-798233262,233610604,42686987,14497267,38933434⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalA64At128x65_0⟩
  norm_num[Line53.total,Line53.offset] at pr24
  have pr25:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashA128x68pdd6a721d8c⟩
  norm_num[Line53.total,Line53.offset] at pr25
  have pr26:=prices ⟨1630545684,1210231624,-1676618815,492780433,883226749,-1375991182,0,0,405588424,1075365550,27953100,82737355,-817905366,202265692,54364509,31596451,33710932⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashA128x68p7fe7469eb5⟩
  norm_num[Line53.total,Line53.offset] at pr26
  constructor
  ·right
   linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.p17,b.tn,b.un,b.sn,b.ha,b.hb,b.hm,gate.short41b,gate.short63,fit65.variation,band.cc,mn,fee,pr0]
  ·linarith only[b.n1,b.p8,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,gate.short41b,fit65.area,fit65.volume,band.cc,mn,fee,pr0]
  ·intro eqdb eqdt eqdu eqix
   rcases band.p128 rfl with p128|p128|p128|p128|p128|p128
   ·linarith only[b.n1,b.p8,b.p11,b.p14,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,fee,pr0,pr1,pr16,pr17,pr25,p128]
   ·linarith only[b.n1,b.p8,b.p11,b.p14,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,band.xx,fee,pr0,pr1,pr16,pr17,pr25,p128]
   ·linarith only[b.n1,b.p8,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,band.cc,mn,band.xx,fee,pr0,pr1,pr16,pr17,pr25,p128]
   ·linarith only[b.n1,b.p8,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,band.cc,mn,band.xx,fee,pr0,pr1,pr16,pr17,pr25,p128]
   ·linarith only[b.n1,b.p8,b.p11,b.p14,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,band.cc,band.xx,fee,pr0,pr1,pr16,pr17,pr25,p128]
   ·linarith only[b.n1,b.p8,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,band.cc,mn,band.xx,fee,pr0,pr1,pr17,pr24,pr26,fine,p128]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases band.p128 rfl with p128|p128|p128|p128|p128|p128
   ·linarith only[b.n0,b.n1,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,fee,pr1,pr25,jn,l1,gn,hbad,bad1,bad5,p128]
   ·rcases tiny128Prem with tiny128|tiny128
    ·linarith only[b.n0,b.n1,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.xx,fee,pr1,pr25,jn,l1,gn,hbad,bad1,bad5,p128,tiny128]
    ·linarith only[p128,tiny128]
   ·linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,fee,pr1,pr25,jn,l1,gn,hbad,bad1,bad5,p128]
   ·rcases half128Prem with half128|half128|half128|half128|half128|half128|half128|half128|half128
    ·linarith only[p128,half128]
    ·linarith only[p128,half128]
    ·linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.cc,band.xx,fee,pr1,pr25,jn,l1,gn,hbad,bad1,bad5,p128,half128]
    ·linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,fee,pr1,pr25,jn,l1,gn,hbad,bad1,bad5,half128]
    ·linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,fee,pr1,pr25,jn,l1,gn,hbad,bad1,bad5,half128]
    ·linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,fee,pr1,pr25,jn,l1,gn,hbad,bad1,bad5,half128]
    ·linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,fee,pr1,pr25,jn,l1,gn,hbad,bad1,bad5,half128]
    ·linarith only[b.n0,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,fee,pr1,pr15,pr25,jn,l1,gn,hbad,bad1,bad5,p128,half128]
    ·linarith only[p128,half128]
   ·rcases mid128Prem with mid128|mid128|mid128
    ·linarith only[p128,mid128]
    ·linarith only[b.n0,b.p8,b.p10,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.r6,gate.crossFour68,u0,band.cc,band.xx,fee,pr1,pr15,jn,l1,gn,hbad,bad1,bad3,bad5,p128,mid128]
    ·linarith only[p128,mid128]
   ·rcases band.middle128 rfl with middle128|middle128|middle128
    ·linarith only[p128,middle128]
    ·linarith only[b.n0,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,fee,pr1,pr15,fine,jn,l1,gn,hbad,bad1,bad3,bad5,middle128]
    ·linarith only[b.n0,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,fee,pr1,pr15,jn,l1,gn,hbad,bad1,bad3,bad5,p128,middle128]
  ·linarith only[b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,gate.crossFour68,fit65.low,fit65.range,band.cc,mn,band.cap,band.xx,fee,pr1,pr26,fine,hn,ln,l1,gn,hbad]

private theorem activeA256y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine256:=band.fine256 (by decide)
  have pr0:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr1:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr17:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr17
  have pr18:=prices ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalA64At256x65_0⟩
  norm_num[Line53.total,Line53.offset] at pr18
  have pr19:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashA256x68p95f3ae9b55⟩
  norm_num[Line53.total,Line53.offset] at pr19
  have pr29:=prices ⟨30000003000,10182116803,-29999997000,8000,20091064901,-20091056901,0,883298192,2048360083,5000,1715912579,740547820,-12875021252,1518340946,679118502,2248206590,227595565⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA6463x175⟩
  norm_num[Line53.total,Line53.offset] at pr29
  constructor
  ·right
   linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.hb,b.hm,b.r6,gate.short41b,gate.short63,fit65.variation,band.cc,mn,fee,pr0]
  ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,fit65.area,fit65.volume,band.cc,mn,fee,pr0]
  ·intro eqdb eqdt eqdu eqix
   linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cc,mn,band.cap,band.xx,fee,pr0,pr1,pr17,pr18,pr19]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases band.p256 rfl with p256|p256|p256|p256|p256|p256|p256
   ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.tn,b.sn,b.ha,b.hb,gate.cross3,u0,band.cc,mn,band.xx,fee,pr19,pr29,jn,l1,gn,hbad,bad3,p256]
   ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.tn,b.sn,b.ha,b.hb,gate.cross3,u0,band.cc,band.xx,fee,pr19,pr29,jn,l1,gn,hbad,bad3,p256]
   ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.tn,b.sn,b.ha,b.hb,gate.cross3,u0,band.cc,mn,band.xx,fee,pr19,pr29,jn,l1,gn,hbad,bad3,p256]
   ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.tn,b.sn,b.ha,b.hb,gate.cross3,u0,band.cc,mn,band.xx,fee,pr19,pr29,jn,l1,gn,hbad,bad3,p256]
   ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.tn,b.sn,b.ha,b.hb,gate.cross3,u0,band.cc,mn,band.xx,fee,pr19,pr29,jn,l1,gn,hbad,bad3,p256]
   ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.tn,b.sn,b.ha,b.hb,gate.cross3,u0,band.cc,mn,band.xx,fee,pr19,pr29,jn,l1,gn,hbad,bad3,p256]
   ·linarith only[b.n0,b.p8,b.p10,b.p11,b.p15,b.dn,b.sn,b.ha,b.ixn,gate.cross3,gate.crossFour68,u0,band.cc,mn,band.xx,fee,pr18,pr19,pr29,fine256,jn,l1,gd,hbad,bad3,p256]
  ·linarith only[b.n0,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,gate.crossFour68,fit65.low,fit65.range,band.cc,mn,band.cap,band.xx,fee,pr1,pr19,fine256,hn,l1,gn,hbad]

private theorem activeA512y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine512:=band.fine512 (by decide)
  have pr0:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr1:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr17:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr17
  have pr20:=prices ⟨1862931600,1748791500,-1642443400,496408000,860750500,-1357098500,0,0,454013300,5000,24691005,362235100,-803183250,222827600,46243500,20390300,37136300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalA64At512x65_0⟩
  norm_num[Line53.total,Line53.offset] at pr20
  have pr30:=prices ⟨1575128074,1228713971,-1694103795,490793641,899601780,-1390379421,0,0,393908558,5000,28214704,42004858,-826227739,197970351,55032830,37058930,32995042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashA512x68p9fc0872810⟩
  norm_num[Line53.total,Line53.offset] at pr30
  have pr31:=prices ⟨27843561767,30000003000,-29999997000,6312647538,17390205442,-23702836980,782101259,0,3558134681,5000,908615435,1352544232,-15324306193,30000000100,1241315727,1691468797,352309526⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA6463x183⟩
  norm_num[Line53.total,Line53.offset] at pr31
  have payA512wx72Rate:=prices ⟨101000128,101000128,-152536755,50050016,76154164,-126054100,-3739767,0,80000032,240000032,1840160,7868840,-70567996,17980223,4549849,2489367,2996703⟩ payA512wx72
  norm_num[Line53.total,Line53.offset] at payA512wx72Rate
  constructor
  ·right
   linarith only[b.n0,b.n1,b.p15,b.p17,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r4,gate.short41b,gate.short63,fit65.variation,band.cc,mn,fee,pr0]
  ·linarith only[b.n1,b.p9,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,gate.short41b,fit65.area,fit65.volume,band.cc,mn,fee,pr0]
  ·intro eqdb eqdt eqdu eqix
   linarith only[b.n1,b.p9,b.p14,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,band.cc,mn,band.cap,band.xx,fee,pr0,pr1,pr17,pr20,pr30]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases band.p512 rfl with p512|p512|p512|p512|p512
   ·linarith only[b.n0,b.p9,b.p11,b.p15,b.p16,b.dn,b.sn,b.hb,b.ixn,b.r4,b.r6,u0,mn,fee,pr1,pr17,pr31,payA512wx72Rate,jn,l1,gn,hbad,bad3,bad4,p512]
   ·linarith only[b.n0,b.p15,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,u0,band.xx,fee,pr1,pr17,pr30,pr31,payA512wx72Rate,jn,l1,gn,hbad,bad3,bad4,p512]
   ·linarith only[b.n0,b.p9,b.p15,b.dn,b.tn,b.sn,b.hb,b.ixn,b.r4,ri,u0,band.cc,mn,band.xx,fee,pr1,pr17,pr30,pr31,jn,l1,hbad,bad3,bad4,p512]
   ·linarith only[b.n0,b.p9,b.p15,b.dn,b.tn,b.sn,b.hb,b.ixn,b.r4,ri,u0,band.cc,mn,band.xx,fee,pr1,pr17,pr30,pr31,jn,l1,hbad,bad3,bad4,p512]
   ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.dn,b.tn,b.sn,b.hb,b.ixn,b.r4,ri,u0,band.cc,mn,band.xx,fee,pr30,pr31,fine512,jn,l1,hbad,bad3,p512]
  ·linarith only[b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,gate.crossFour68,fit65.low,fit65.range,band.cc,mn,band.cap,band.xx,fee,pr1,payA512wx72Rate,fine512,hn,ln,l1,gn,hbad]

private theorem activeA1024y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine512:=band.fine512 (by decide)
  have pr0:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr1:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr17:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr17
  have pr21:=prices ⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cost70A1024x142q3⟩
  norm_num[Line53.total,Line53.offset] at pr21
  have pr32:=prices ⟨18639843,17484404,-16421113,4946886,8621966,-13568252,0,0,4505203,50,246860,3638874,-8037976,2213976,464825,214595,368996⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalA64At1024x65_0⟩
  norm_num[Line53.total,Line53.offset] at pr32
  constructor
  ·right
   linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.p17,b.tn,b.un,b.sn,b.ha,b.hb,b.hm,gate.short41b,gate.short63,fit65.variation,band.cc,mn,fee,pr0]
  ·linarith only[b.n1,b.p8,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,gate.short41b,fit65.area,fit65.volume,band.cc,mn,fee,pr0]
  ·intro eqdb eqdt eqdu eqix
   linarith only[b.n1,b.p8,b.p11,b.p14,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,band.cc,mn,band.xx,fee,pr0,pr1,pr17,pr21,pr32,fine512]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases band.p1024 rfl with p1024|p1024
   ·linarith only[b.n0,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.xx,fee,pr1,pr21,jn,l1,gn,hbad,bad1,bad3,bad5,p1024]
   ·linarith only[b.n0,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,fee,pr1,pr21,fine512,jn,l1,gn,hbad,bad1,bad3,bad5,p1024]
  ·linarith only[b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,gate.crossFour68,fit65.low,fit65.range,band.cc,mn,band.xx,fee,pr1,pr21,fine512,hn,ln,l1,gn,hbad]

private theorem activeA2048y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine2048:=band.fine2048 (by decide)
  have pr0:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr1:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr5:=prices ⟨18533909,17519734,-16454536,5119912,8476445,-13595756,0,0,5459152,9861370,247361,3472599,-8027680,2623074,359132,11189,437176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_1_64 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr5
  have pr33:=prices ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalA64At2048x65_0 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr33
  have payA2048wx72Rate:=prices ⟨110000128,10000128,-156189383,27295096,104917354,-131312370,-1000000,0,513699644,40000032,6125135,24035142,-78999936,10699181,6240359,10736404,1523292⟩ payA2048wx72
  norm_num[Line53.total,Line53.offset] at payA2048wx72Rate
  constructor
  ·right
   linarith only[b.n0,b.n1,b.p10,b.p11,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.ixn,b.r4,b.r6,gate.short41b,gate.short63,fit65.variation,band.cc,mn,fee,pr0]
  ·linarith only[b.n1,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r4,b.r6,gate.short41b,fit65.area,fit65.volume,band.cc,mn,fee,pr0]
  ·intro eqdb eqdt eqdu eqix
   linarith only[b.n1,b.n3,b.p8,b.p11,b.p14,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,gate.short41b,gate.cross15,band.cc,mn,band.xx,fee,pr1,pr33,fine2048]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases band.mass2048x69 rfl with mass2048x69|mass2048x69
   ·linarith only[b.n0,b.p8,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.ixn,b.r6,gate.crossFour68,u0,mn,band.xx,fee,pr1,pr33,payA2048wx72Rate,fine2048,jn,ln,gd,hbad,bad1,bad5,mass2048x69]
   ·linarith only[b.n0,b.p8,b.p10,b.p11,b.p15,b.p16,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r6,gate.cross15,u0,band.cc,mn,band.xx,fee,pr1,pr5,fine2048,jn,ln,gd,hbad,bad0,bad5,mass2048x69]
  ·linarith only[b.n0,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,gate.crossFour68,fit65.low,fit65.range,band.cc,mn,band.xx,fee,pr1,pr5,payA2048wx72Rate,fine2048,hn,l1,gn,hbad]

theorem activeA64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have split:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl
  ·exact activeA64y72 gate fit65 src low crs3 mv u0 ri le w
  ·exact activeA128y72 gate fit65 src low crs3 mv u0 ri le w
  ·exact activeA256y72 gate fit65 src low crs3 mv u0 ri le w
  ·exact activeA512y72 gate fit65 src low crs3 mv u0 ri le w
  ·exact activeA1024y72 gate fit65 src low crs3 mv u0 ri le w
  ·exact activeA2048y72 gate fit65 src low crs3 mv u0 ri le w
