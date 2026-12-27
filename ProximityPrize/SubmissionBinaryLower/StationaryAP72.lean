import ProximityPrize.SubmissionBinaryLower.StationaryFG72
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.Join70A32
import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.StationaryE64Fit65
import ProximityPrize.SubmissionBinaryLower.Join70A64
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.StableA6463
import ProximityPrize.SubmissionBinaryLower.StationaryA128Fit65
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x97y0r12
import ProximityPrize.SubmissionBinaryLower.LocalPay71ScoreCaseP32x60x828p2r0
import ProximityPrize.SubmissionBinaryLower.BranchF32Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreCaseP32x60
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.StationaryP64Fit65
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.Join70P64
import ProximityPrize.SubmissionBinaryLower.PriceSiteP64y60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteP64x60
import ProximityPrize.SubmissionBinaryLower.ScoreBands69
import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h128
import ProximityPrize.SubmissionBinaryLower.StationaryP128Bound64
import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h256
import ProximityPrize.SubmissionBinaryLower.Join70P128
import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h512
import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h1024

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12500000
set_option maxRecDepth 7800
variable {x:ℕ→ℚ} {z back:ℚ}

theorem fitA32x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have rate0:=prices ⟨8002633,16322330,-25704523,6426356,6426506,-12852262,-1576027,1375455,3240322,28455583,0,5000000000,-6166884,1555351,569652,0,259222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A32u457w1⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨7844588,16200099,-25212982,6303470,6303620,-12606491,-1540868,1178919,3195229,27570969,0,5000000000,-6047606,1533706,553360,0,255614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A32u457w2⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨150000450,94397333,-142556882,35639446,35639596,-50427410,-8932888,14147025,17324501,150000050,0,5000000000,-34253239,8315757,3365987,0,1385956⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A32u467⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planA32rangex66⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨275626986,87813618,-134840195,33710274,33710424,-67420097,-5769009,0,19752046,23182935,0,5000000000,-32129864,9480978,2106880,0,1580160⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceA32variationi0b0x68⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨1635884991,1106800508,-1243534802,400281737,635087849,-403432423,-199862855,-117403056,235924632,0,0,5000000000,-381407727,113243844,24574548,0,18873971⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x1x60⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨143378272,109703944,-269915584,74603930,64694292,-139298182,-26419073,0,13356907,0,0,5000000000,-49593833,7907488,4217432,4598336,1309219⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x2x60⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA32_0_63⟩
 norm_num[Line53.total,Line53.offset] at rate8
 have rate9:=prices ⟨313513874,156757107,-245700146,61425261,61425411,-48528507,-11275821,0,35991297,50,0,20000000500,-58545712,17275831,3839066,0,2879300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA32_1_63⟩
 norm_num[Line53.total,Line53.offset] at rate9
 constructor
 ·linarith only[band.cc,b.n3,fee,band.xx,rate7,b.p16,b.p9,b.p15,gate.cross15,gate.short41b,band.cap,b.r0,mn,b.p11,b.p10,rate8,b.p8,rate5]
 ·rcases band.p32 rfl with ⟨w7x0,w7x1,w7x2⟩|⟨w7x0,w7x1,w7x2⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|w7x0
  ·linarith only[band.cc,fee,rate1,b.p15,band.cap,b.p8,w7x2,b.p11,gate.cross15,b.n0,b.p9,b.p17,mn,b.p10,rate2,b.n1]
  ·linarith only[band.cc,fee,w7x2,b.p15,b.p17,b.p8,b.n0,mn,b.p11,b.p9,gate.cross15,w7x0,b.n1,rate1,b.p10,rate0]
  ·linarith only[band.cc,fee,w7x2,b.p15,b.n0,b.p8,mn,b.p17,b.p11,b.p9,gate.cross15,w7x0,b.n1,rate1,b.p10,gate.short41b]
  ·linarith only[band.cc,b.p16,fee,gate.cross15,b.r0,b.p8,w7x3,b.p11,w7x2,b.p10,b.p9,w7x1,b.n1,rate1,b.n0,gate.short41b,b.p15]
  ·linarith only[band.cc,fee,w7x2,b.p15,b.p17,b.p8,mn,rate0,b.p11,gate.short41b,b.p10,b.p9,rate4,rate1,b.n0,gate.cross15]
  ·linarith only[rate7,rate4,fee,band.xx,mn,b.p15,b.p17,b.n1,band.cap,b.p11,b.p10,b.p9,w7x0,gate.short63,band.cc,b.p8]
 ·linarith only[band.cc,b.n3,fee,band.xx,b.n0,b.p9,rate7,b.p15,fan72,rate6,band.cap,b.p17,mn,b.p11,b.p10,rate8,b.p8]
 ·linarith only[band.cc,rate3,gate.cross22,band.xx,rate5,b.p16,b.p9,fee,b.p15,b.r0,rate7,band.cap,mn,b.p11,b.p10,gate.short63,b.p8,b.n0]
 ·linarith only[band.cc,rate3,fee,b.n0,b.p9,band.cap,b.p15,fan72,rate6,rate4,b.p17,mn,b.p11,b.p10,rate9,b.p8]
 ·linarith only[band.cc,rate3,fee,band.xx,b.n0,b.p9,rate7,b.p15,fan72,rate6,band.cap,b.p17,mn,b.p11,b.p10,rate8,b.p8]
 ·linarith only[band.cc,b.n3,fee,band.xx,b.n0,b.p9,rate7,b.p15,fan72,rate6,band.cap,b.p17,mn,b.p11,b.p10,rate8,b.p8]
 ·linarith only[band.cc,rate3,fee,band.xx,b.p16,b.p9,rate5,b.p15,rate8,b.r0,gate.short41b,gate.cross15,mn,b.p11,b.p10,band.cap,b.p8,rate7]
 ·linarith only[band.cc,rate3,fee,band.xx,b.n0,b.p16,b.p9,b.p13,rate7,b.p11,fan72,b.r2,rate6,band.cap,b.p17,mn,b.r0,rate4]
 ·linarith only[band.cc,b.n3,fee,band.xx,rate8,b.p16,b.r1,b.p13,b.n0,b.p11,gate.short41b,rate7,band.cap,b.hz,mn,b.p17,b.r2,gate.cross15]
 ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
  ·linarith only[band.cc,fee,b.n0,b.p9,b.n1,b.p15,w2x0,gate.short41b,band.cap,b.p17,mn,b.p11,b.p10,gate.cross15,b.p8,rate2]
  ·linarith only[band.cc,b.p11,fee,band.xx,b.p14,b.n1,gate.short41b,b.p15,b.p16,b.n0,b.r0,b.p8,b.p10,rate7,w2x0,b.p9]
  ·linarith only[band.cc,b.r0,fee,b.n0,b.p16,b.p9,rate1,rate4,b.n1,gate.short41b,b.p15,mn,b.p11,b.p10,w2x0,b.p8,gate.cross15]
 ·left;linarith only[band.cc,rate3,fee,band.xx,b.n0,b.p16,b.p9,b.p13,rate7,b.p11,fan72,b.r2,rate6,band.cap,b.p17,mn,b.r0,rate4]

theorem fitA64x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have rate0:=prices ⟨35266273,2633261,-30632811,7871164,7445842,-6243104,-1569501,0,4774206,50,0,5000000000,-7063509,2291615,333643,0,381933⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capA64rangex65⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨43193467,94397333,-142556882,35639446,35639596,-71278441,-7553772,14147025,20905573,127658064,0,5000000000,-33966754,10034671,2220044,0,1672442⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A64u735w1⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨51536180,94734527,-143797368,39756202,32143083,-71898684,-11779729,0,11495864,70042072,0,5000000000,-29243568,5974807,2149175,1903317,995798⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A64u735w2⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨51348654,94734527,-143797368,40017746,31881538,-71898684,-11330658,0,11162989,50,0,5000000000,-28872650,5846412,2038613,2034089,974399⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A64u735w3⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨69400428,29696908,-38972872,7330552,24161883,-11020369,-10233386,-6120820,3328937,50,0,5000000000,-7057190,1597886,765644,0,266311⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceA64gapi0b0x68⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices _ ratedA64x72
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA64x0x60⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA64x1x60⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨775119238,287542544,-459250669,218250967,159723995,-377974362,-69291427,14229108,36960874,50,0,150000500,-141549677,21716055,11130582,14631780,3542137⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA64_0_63⟩
 norm_num[Line53.total,Line53.offset] at rate8
 have rate9:=prices ⟨313513874,156757107,-245700146,61425261,61425411,-49899751,-11504097,0,37419610,50,0,20000000500,-58431447,17961421,3382006,0,2993565⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA64_2_63⟩
 norm_num[Line53.total,Line53.offset] at rate9
 constructor
 ·linarith only[b.r0,mn,fee,b.p14,band.cc,b.p9,b.p8,b.p15,gate.short41b,rate5,b.p16,b.n3,b.n0,band.cap,b.p10,b.p11]
 ·rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
  ·linarith only[b.p17,mn,fee,band.xx,w5x0,band.cc,b.p9,rate2,b.p15,gate.crossFour68,b.p11,b.p8,w5x1,b.p10,rate0,b.n0,rate1]
  ·linarith only[b.p10,mn,fee,band.xx,rate1,band.cc,w5x2,gate.crossFour68,w5x1,b.p15,b.p8,rate0,b.p17,rate2,b.p11,b.n0,b.p9]
  ·linarith only[w5x0,rate8,fee,band.xx,band.cc,b.p8,gate.short41b,b.p11,b.p9,b.n3,b.p10,b.n1,b.p17,gate.crossFour68,b.n0,b.p14,band.cap,b.p15]
  ·linarith only[b.p10,mn,fee,band.xx,rate1,band.cc,gate.cross15,gate.short41b,w5x2,rate6,b.p15,rate2,b.p8,b.p11,b.n0,b.p17,b.p9]
 ·linarith only[b.p15,mn,fee,rate6,band.cc,b.p9,b.p11,rate4,rate5,b.p16,b.n3,b.p8,band.cap,b.p10,rate7,b.r0,fan72]
 ·linarith only[rate6,fee,mn,band.cc,b.p9,b.p8,b.p15,band.cap,rate1,b.p16,rate0,gate.short63,b.r0,gate.cross15,b.p10,b.p11,b.n0]
 ·linarith only[b.p17,rate9,fee,mn,band.cc,b.p9,b.p8,b.p15,rate4,rate6,rate0,b.n0,band.cap,b.p10,b.p11,fan72]
 ·linarith only[b.p15,mn,fee,band.cap,band.cc,b.p9,b.p11,rate4,rate5,b.p16,b.n3,b.p8,rate6,b.p10,rate7,b.r0,fan72]
 ·linarith only[b.p15,mn,fee,b.p14,band.cc,b.p9,b.p11,rate4,rate5,b.p16,b.n3,b.p8,band.cap,b.p10,rate7,b.r0,fan72]
 ·linarith only[b.r0,mn,fee,band.cc,b.p9,b.p8,b.p15,gate.short41b,rate5,b.p16,rate0,b.n0,band.cap,b.p10,b.p11,rate6]
 ·linarith only[b.p17,mn,rate8,band.xx,band.cap,band.cc,b.p9,b.r0,b.p11,rate4,b.p13,rate3,b.p16,fee,b.n0,b.r2,rate6,fan72]
 ·linarith only[b.p17,mn,fee,band.xx,rate5,band.cc,b.p9,b.r0,b.p11,b.p13,rate8,b.p16,b.n3,rate6,b.r2,gate.cross15,band.cap,gate.short41b]
 ·rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
  ·linarith only[b.p17,fee,mn,band.cc,b.p9,b.p8,b.p15,w5x1,rate1,gate.short41b,b.n0,gate.cross15,w5x0,b.p10,b.p11,b.n1]
  ·linarith only[b.p10,b.n1,fee,mn,band.cc,gate.cross15,w5x2,w5x1,b.p15,gate.short41b,b.p11,b.p17,b.p8,b.n0,rate1,b.p9]
  ·linarith only[w5x0,rate8,fee,band.xx,band.cc,b.p8,gate.short41b,b.p11,b.p9,b.n3,b.p10,b.n1,b.p17,gate.crossFour68,b.n0,b.p14,band.cap,b.p15]
  ·linarith only[b.p10,rate2,fee,band.xx,band.cc,rate3,w5x2,gate.short63,b.p15,b.p8,b.p11,mn,b.n0,b.p17,b.p9,gate.short41b]
 ·left;linarith only[b.p17,mn,rate8,band.xx,band.cap,band.cc,b.p9,b.r0,b.p11,rate4,b.p13,rate3,b.p16,fee,b.n0,b.r2,rate6,fan72]

theorem fitA128x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine (by decide)
 have rate0:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-5098531,-1124719,0,3844184,50,0,5000000000,-5834925,1845204,305504,0,307531⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capA128highx65 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x0x60 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x2x60 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stA128range0x64 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1280x66 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1281x66 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate6
 constructor
 ·linarith only[band.cc,band.cap,fee,b.p10,b.p17,b.n3,gate.short41b,fine,rate4,b.p11,b.p8,b.p15,b.p9,rate1,mn]
 ·rcases station128x72 band with ⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5,w5x6⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩
  ·linarith only[rate1,w5x1,fee,b.p10,b.p15,rate5,b.p11,w5x0,b.r0,rate4,w5x3,b.p16,b.p9,b.p8,gate.short63,b.p14]
  ·linarith only[w5x4,fee,b.p10,w5x0,rate5,b.p11,rate4,b.p15,b.p8,w5x3,b.p16,b.p9,b.r0,rate1,b.p14,gate.short63]
  ·linarith only[band.cc,w5x4,fee,b.p10,b.p15,rate5,b.p11,b.r0,gate.short63,mn,b.p16,w5x0,b.p9,b.p8,rate1,rate4]
  ·linarith only[band.cc,w5x5,fee,b.p10,b.p15,rate5,b.p11,gate.short63,b.r0,w5x4,b.p16,w5x0,b.p9,b.p8,rate1,rate4]
  ·linarith only[band.cc,w5x5,fee,b.p10,b.p15,rate5,b.p11,gate.short63,b.r0,mn,b.p16,w5x3,b.p9,b.p8,rate1,rate4]
  ·linarith only[band.cc,w5x5,fee,b.p10,b.p15,rate5,b.p11,gate.short63,b.r0,w5x4,b.p16,w5x3,b.p9,b.p8,rate1,rate4]
  ·linarith only[band.cc,w5x5,fee,b.p10,b.p15,rate5,b.p11,gate.short63,b.r0,mn,b.p16,w5x3,b.p9,b.p8,rate1,rate4]
  ·linarith only[band.cc,w5x5,fee,b.p10,rate5,b.p11,rate4,b.p15,gate.short63,b.p8,w5x6,w5x3,b.p9,b.r0,rate1,b.p16]
  ·linarith only[band.cc,w5x1,fee,b.p10,rate5,b.p11,rate4,b.p15,gate.short63,b.p8,mn,w5x0,b.p9,b.r0,rate1,b.p16]
  ·linarith only[band.cc,w5x1,rate4,b.p10,rate5,b.p11,mn,b.p15,b.p8,gate.short63,fee,w5x0,b.p9,b.r0,rate1,b.p16]
  ·linarith only[band.cc,rate6,fee,band.xx,b.p10,mn,rate3,b.r0,b.p11,gate.short63,b.p15,b.p8,fine,w5x1,b.p9,b.n0,b.p16]
 ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,mn,fine,rate6,rate2,fan72,fee]
 ·linarith only[band.cc,fee,b.p10,b.p17,band.cap,rate6,rate0,rate4,b.p11,b.p8,mn,b.p15,b.p9,rate1,gate.short63]
 ·linarith only[band.cc,rate2,fee,b.p10,b.p17,band.cap,rate6,mn,rate4,b.p11,b.p8,fan72,b.p15,b.p9,b.n0,rate0]
 ·linarith only[band.cc,band.cap,fee,b.p10,b.p17,rate6,b.n0,rate0,b.n1,b.p11,b.p8,rate2,b.p15,b.p9,fan72,mn]
 ·linarith only[band.cc,rate3,fee,band.xx,b.p10,b.p17,b.n3,b.n0,fine,rate4,b.p11,b.p8,rate2,b.p15,b.p9,fan72,mn]
 ·linarith only[band.cc,band.cap,fee,b.p10,b.p17,gate.short63,gate.short41b,rate4,b.p11,b.p8,fine,b.p15,b.p9,rate1,mn]
 ·linarith only[band.cc,rate3,fee,band.xx,b.p17,fine,fan72,rate6,b.r0,b.n3,rate2,b.p16,b.p11,b.p9,b.p13,b.n0,b.r2,mn]
 ·linarith only[band.cc,rate3,fee,band.xx,b.p17,b.n3,gate.short41b,b.n0,rate6,b.r0,b.r2,fine,b.p16,b.p11,b.p9,b.p13,mn]
 ·rcases band.over128 (by unfold Levels53;omega) (by decide) with w6x0|w6x0
  ·linarith only[band.cc,fee,b.p10,b.p17,gate.short63,w6x0,rate6,b.n1,b.p11,b.p8,mn,b.p15,b.p9,b.n0,rate5]
  ·linarith only[band.cc,rate6,b.p10,gate.short63,b.r0,b.p11,b.p15,fee,b.n1,b.p8,fine,w6x0,b.p9,mn,b.n0,b.p16]
 ·left;linarith only[band.cc,rate3,fee,band.xx,b.p17,fine,fan72,rate6,b.r0,b.n3,rate2,b.p16,b.p11,b.p9,b.p13,b.n0,b.r2,mn]

theorem fitA256x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine256 (by decide)
 have rate0:=prices ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x0x60 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x2x60 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stA128range0x64 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1280x66 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 constructor
 ·linarith only[band.cc,band.cap,fee,b.p10,b.p17,b.n3,gate.short41b,fine,rate3,b.p11,b.p8,b.p15,b.p9,rate0,mn]
 ·rcases band.p256 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
  ·linarith only[rate3,w2x1,fee,b.p10,b.p15,rate4,b.p11,gate.short63,w2x0,b.r0,w2x3,b.p16,b.p9,b.p8,rate0,b.p14]
  ·linarith only[gate.short63,w2x1,fee,b.p10,w2x0,rate4,b.p11,rate3,b.p15,b.p8,w2x3,b.p16,b.p9,b.r0,rate0,b.p14]
  ·linarith only[band.cc,w2x1,fee,b.p10,b.p15,rate4,b.p11,gate.short63,b.r0,mn,b.p16,w2x0,b.p9,b.p8,rate0,rate3]
  ·linarith only[band.cc,w2x2,fee,b.p10,rate4,b.p11,mn,b.p15,b.p8,rate3,gate.short63,w2x0,b.p9,b.r0,rate0,b.p16]
  ·linarith only[band.cc,fee,b.p10,w2x2,b.p11,rate3,b.p15,gate.short63,b.p8,mn,rate4,w2x0,b.p9,b.r0,rate0,b.p16]
  ·linarith only[band.cc,w2x2,gate.short63,b.p10,b.r0,b.p11,rate3,b.p15,fee,b.p8,rate4,w2x0,b.p9,mn,rate0,b.p16]
  ·linarith only[band.cc,fine,fee,b.p10,gate.short63,b.r0,b.p11,rate0,b.p15,b.p8,rate4,w2x0,b.p9,rate3,mn,b.p16]
 ·linarith only[band.cc,fine,fee,b.p10,b.p17,b.n3,b.n0,rate4,b.n1,b.p11,b.p8,rate1,b.p15,b.p9,fan72,mn]
 ·linarith only[band.cc,fee,b.p10,b.p17,band.cap,rate4,fine,rate3,b.p11,b.p8,mn,b.p15,b.p9,rate0,gate.short63]
 ·linarith only[band.cc,rate1,fee,b.p10,b.p17,band.cap,rate4,mn,rate3,b.p11,b.p8,fan72,b.p15,b.p9,b.n0,fine]
 ·linarith only[band.cc,band.cap,fee,b.p10,b.p17,rate4,b.n0,fine,b.n1,b.p11,b.p8,rate1,b.p15,b.p9,fan72,mn]
 ·linarith only[band.cc,rate2,fee,band.xx,b.p10,b.p17,b.n3,b.n0,fine,rate3,b.p11,b.p8,rate1,b.p15,b.p9,fan72,mn]
 ·linarith only[band.cc,band.cap,fee,b.p10,b.p17,gate.short63,gate.short41b,fine,rate3,b.p11,b.p8,b.p15,b.p9,rate0,mn]
 ·linarith only[band.cc,rate2,fee,band.xx,b.p17,rate4,fan72,fine,b.r0,b.n3,rate1,b.p16,b.p11,b.p9,b.p13,b.n0,b.r2,mn]
 ·linarith only[band.cc,rate2,fee,band.xx,b.p17,b.n3,gate.short41b,b.n0,fine,b.r0,b.r2,rate4,b.p16,b.p11,b.p9,b.p13,mn]
 ·linarith only[band.cc,band.cap,fee,b.p10,b.p17,gate.short63,fine,b.n1,b.p11,b.p8,mn,b.p15,b.p9,b.n0,rate4]
 ·left;linarith only[band.cc,rate2,fee,band.xx,b.p17,rate4,fan72,fine,b.r0,b.n3,rate1,b.p16,b.p11,b.p9,b.p13,b.n0,b.r2,mn]

theorem fitA512x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine512 (by decide)
 have rate0:=prices ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x0x60 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x2x60 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stA128range0x64 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1280x66 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 constructor
 ·linarith only[band.cc,fine,fee,b.p10,b.p16,b.n3,b.p15,gate.short41b,rate3,b.p8,b.r0,b.p14,b.p9,rate0,b.p11,mn]
 ·rcases band.p512 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
  ·linarith only[rate3,w2x1,fee,b.p10,b.p15,rate4,b.p11,gate.short63,w2x0,b.r0,w2x3,b.p16,b.p9,b.p8,rate0,b.p14]
  ·linarith only[rate0,w2x1,fee,b.p10,rate4,b.p11,rate3,b.p15,b.p8,b.p14,w2x3,w2x0,b.p9,b.r0,gate.short63,b.p16]
  ·linarith only[band.cc,w2x1,fee,b.p10,b.p8,b.p11,gate.short63,b.p15,gate.short41b,rate3,rate4,w2x0,b.p9,b.r0,mn,b.p16]
  ·linarith only[band.cc,w2x1,fee,b.p10,w2x0,b.r0,b.p11,rate3,b.p15,gate.short41b,b.p14,b.p8,rate4,b.p9,gate.short63,b.p16]
  ·linarith only[band.cc,fine,fee,b.p10,b.n0,b.r0,b.p11,gate.short63,b.p15,b.p8,gate.short41b,rate4,w2x0,b.p9,mn,b.p16]
 ·linarith only[band.cc,fine,fee,b.p10,b.n3,b.p17,b.n0,b.n1,b.p8,rate1,b.p11,rate4,b.p9,fan72,b.p15,mn]
 ·linarith only[band.cc,fine,fee,b.p10,b.p16,gate.short63,b.p15,rate4,rate3,b.r0,b.p8,b.p14,b.p9,rate0,b.p11,mn]
 ·linarith only[band.cc,rate1,fee,b.p10,fine,b.p17,rate4,rate3,b.p8,fan72,b.p11,b.p14,b.p9,b.n0,b.p15,mn]
 ·linarith only[band.cc,fine,fee,b.p10,rate4,b.p17,b.n0,b.n1,b.p8,rate1,b.p11,b.p14,b.p9,fan72,b.p15,mn]
 ·linarith only[band.cc,rate2,fee,band.xx,b.p10,b.p16,b.n3,b.p15,b.n0,rate3,b.p8,rate1,b.r0,fine,b.p9,fan72,b.p11,mn]
 ·linarith only[band.cc,fine,fee,b.p10,b.p16,gate.short63,b.p15,gate.short41b,rate3,b.p8,b.r0,b.p14,b.p9,rate0,b.p11,mn]
 ·linarith only[band.cc,fee,band.xx,b.p16,b.n3,b.p17,fine,rate4,b.r2,b.r0,fan72,b.n0,rate2,b.p9,b.p13,mn,b.p11,rate1]
 ·linarith only[band.cc,rate2,fee,band.xx,b.p16,b.n3,b.p17,b.n0,gate.short41b,fine,b.r0,b.r2,rate4,b.p9,b.p13,b.p11,mn]
 ·linarith only[band.cc,gate.short63,fee,b.p10,b.p16,fine,b.p15,rate4,b.r0,b.p8,b.n1,b.p14,b.p9,b.n0,b.p11,mn]
 ·left;linarith only[band.cc,fee,band.xx,b.p16,b.n3,b.p17,fine,rate4,b.r2,b.r0,fan72,b.n0,rate2,b.p9,b.p13,mn,b.p11,rate1]

theorem fitA1024x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine512 (by decide)
 have rate0:=prices ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x0x60 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x2x60 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stA128range0x64 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1280x66 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 constructor
 ·linarith only[band.cc,fine,fee,b.p10,b.p17,b.n3,gate.short41b,rate0,rate3,b.p11,b.p8,b.p14,b.p9,b.p15,mn]
 ·linarith only[band.cc,gate.short63,fee,b.p10,b.p17,fine,rate4,rate0,rate3,b.p11,b.p8,b.p14,b.p9,b.p15,mn]
 ·linarith only[band.cc,fine,fee,b.p10,b.p17,b.n3,b.n0,fan72,b.n1,b.p11,b.p8,rate1,rate4,b.p9,b.p15,mn]
 ·linarith only[band.cc,gate.short63,fee,b.p10,b.p17,fine,rate4,rate0,rate3,b.p11,b.p8,b.p14,b.p9,b.p15,mn]
 ·linarith only[band.cc,fine,fee,b.p10,b.p17,fan72,rate4,b.n0,rate3,b.p11,b.p8,rate1,b.p14,b.p9,b.p15,mn]
 ·linarith only[band.cc,fine,fee,b.p10,b.p17,rate4,b.n0,fan72,b.n1,b.p11,b.p8,rate1,b.p14,b.p9,b.p15,mn]
 ·linarith only[band.cc,rate2,fee,band.xx,b.p10,b.p17,b.n3,b.n0,fan72,rate3,b.p11,b.p8,rate1,fine,b.p9,b.p15,mn]
 ·linarith only[band.cc,gate.short63,fee,b.p10,b.p17,fine,gate.short41b,rate0,rate3,b.p11,b.p8,b.p14,b.p9,b.p15,mn]
 ·linarith only[band.cc,fine,rate2,band.xx,b.p17,b.n3,fee,b.n0,rate4,b.p16,b.r0,rate1,fan72,b.p9,b.p13,b.p11,b.r2,mn]
 ·linarith only[band.cc,rate2,fee,band.xx,b.p17,b.n3,gate.short41b,b.n0,fine,b.p16,b.r0,b.r2,rate4,b.p9,b.p13,b.p11,mn]
 ·linarith only[band.cc,gate.short63,fee,b.p10,b.p17,mn,fine,b.n0,b.p11,b.p8,b.n1,b.p14,b.p9,b.p15,rate4]
 ·left;linarith only[band.cc,fine,rate2,band.xx,b.p17,b.n3,fee,b.n0,rate4,b.p16,b.r0,rate1,fan72,b.p9,b.p13,b.p11,b.r2,mn]

theorem fitA2048x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine2048 (by decide)
 have rate0:=prices ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x0x60 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x2x60 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stA128range0x64 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1280x66 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 constructor
 ·linarith only[band.cc,fine,fee,b.p10,b.n3,gate.short41b,b.p11,rate3,b.p16,b.p8,b.r0,b.p14,b.p9,rate0,b.p15,mn]
 ·linarith only[band.cc,gate.short41b,fee,b.p10,fine,rate4,gate.short63,b.p11,b.p16,b.r0,b.p8,b.p14,b.p9,b.n0,b.p15,mn]
 ·linarith only[band.cc,fine,fee,b.p10,b.n3,b.n0,b.p15,b.n1,b.p8,rate1,b.p11,rate4,b.p9,fan72,b.p17,mn]
 ·linarith only[band.cc,gate.short41b,fee,b.p10,fine,rate4,b.p11,rate3,b.p16,b.r0,b.p8,b.p14,b.p9,rate0,b.p15,mn]
 ·linarith only[band.cc,fine,fee,b.p10,b.p11,rate4,fan72,rate3,b.p8,rate1,b.p15,b.p14,b.p9,b.n0,b.p17,mn]
 ·linarith only[band.cc,fine,fee,b.p10,rate4,b.n0,b.p15,b.n1,b.p8,rate1,b.p11,b.p14,b.p9,fan72,b.p17,mn]
 ·linarith only[band.cc,fine,fee,b.p10,b.n3,rate1,b.p11,rate3,b.p16,b.p8,fan72,b.r0,rate4,b.p9,b.n0,b.p15,mn]
 ·linarith only[band.cc,fine,fee,b.p10,rate4,gate.short41b,b.p11,rate3,b.p16,b.p8,b.r0,b.p14,b.p9,b.n0,b.p15,mn]
 ·linarith only[band.cc,fee,b.n3,rate1,b.p11,rate3,b.p16,b.r2,b.r0,fine,b.n0,mn,b.p9,b.p13,rate4,b.p17,fan72]
 ·linarith only[band.cc,rate2,fee,band.xx,b.n3,gate.short41b,b.n0,b.p11,fine,b.p16,b.r0,b.r2,rate4,b.p9,b.p13,b.p17,mn]
 ·linarith only[band.cc,b.r0,fee,b.p10,rate4,fine,b.p11,gate.short63,b.p16,b.p8,b.n1,b.p14,b.p9,b.n0,b.p15,mn]
 ·left;linarith only[band.cc,fee,b.n3,rate1,b.p11,rate3,b.p16,b.r2,b.r0,fine,b.n0,mn,b.p9,b.p13,rate4,b.p17,fan72]

theorem stationAx72 {P:ℤ} (lev:Levels53 P) (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact fitA32x72 base gate src fan72 ri le w
 ·exact fitA64x72 base gate src fan72 ri le w
 ·exact fitA128x72 base gate src fan72 ri le w
 ·exact fitA256x72 base gate src fan72 ri le w
 ·exact fitA512x72 base gate src fan72 ri le w
 ·exact fitA1024x72 base gate src fan72 ri le w
 ·exact fitA2048x72 base gate src fan72 ri le w

theorem fitP32x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have rate0:=prices ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseP32x60x824⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseP32x60x828p2r0⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨55502320,95342122,-143797368,34764203,37135081,-71898684,-20737866,0,2292444,64318174,0,5000000000,-20320583,20,1728489,518347,1975273⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP32variationi0b2x68⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨208886676,109817879,-415363707,100737469,106944434,-97864184,-64681041,0,6327776,44851929,0,5000000000,-52198629,13765039,3525289,1745602,5476782⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x0x60⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x1x60⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x2x60⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableP32_0_63⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨313513874,156757107,-245700146,59354617,63496056,-28343495,-34990237,0,3129308,50,0,150000500,-34793326,0,2985078,853988,3381850⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableP32_1_63⟩
 norm_num[Line53.total,Line53.offset] at rate7
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,b.p9,b.p15,b.p17,b.n3,rate5,b.p16,b.p11,rate6,rate3,gate.short41b,b.p10,b.r0,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,gate.short41b,b.p14,rate2,b.n3,b.p11,b.p9,b.p10,rate6,b.p15,cut,mn,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,band.cap,fee,band.xx,b.p9,b.p15,w6x0,b.p17,rate1,b.p16,b.n0,b.p11,b.n1,b.r0,b.p10,gate.short63,mn]
    ·linarith only[w2x0,w6x0]
    ·linarith only[band.cc,b.n1,fee,band.xx,gate.short63,w6x0,rate1,w6x1,b.p17,b.n0,b.p16,b.p11,w6x2,b.p9,b.p10,b.r0,b.p15]
    ·linarith only[w6x2,b.n1,fee,band.xx,b.p15,w6x0,rate1,b.p14,b.p17,b.n0,b.p16,b.p11,gate.short63,b.p9,b.p10,b.r0,band.cap]
    ·linarith only[band.cc,band.cap,fee,band.xx,b.p9,b.p15,w6x0,b.p17,rate1,b.p16,b.n0,b.p11,b.n1,gate.short41b,b.p10,b.r0,mn]
   ·linarith only[band.cc,fee,band.xx,w2x0,b.p9,b.n1,b.r0,b.n0,b.p15,gate.short41b,b.p8,b.p11,b.p16,b.p10,b.p14,rate5]
   ·linarith only[band.cc,w2x0,fee,band.xx,b.p9,b.p15,mn,b.p17,rate1,b.p16,b.n0,b.p11,b.n1,gate.short41b,b.p10,b.r0,rate2]
  ·rw[max_eq_right cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,band.cap,fee,band.xx,b.p9,mn,w6x0,b.n1,gate.short63,b.p10,b.p11,cut,b.n0,b.p15,rate1,b.p8]
    ·linarith only[w6x0,w2x0]
    ·linarith only[gate.short63,rate1,fee,band.xx,b.p10,cut,b.p8,b.p9,b.p15,w6x2,band.cc,b.p11,b.n0,w6x0,w6x1,b.n1]
    ·linarith only[w6x2,rate1,fee,band.xx,b.p10,cut,b.p8,b.p9,b.p15,b.n1,gate.short63,b.p11,b.n0,w6x0,w6x1,band.cap]
    ·linarith only[band.cc,band.cap,fee,band.xx,gate.short41b,mn,w6x0,b.n1,b.p9,b.p10,b.p11,cut,b.n0,b.p15,rate1,b.p8]
   ·linarith only[band.cc,cut,mn,band.xx,w2x0,b.p8,b.p15,rate5,b.n0,fee,b.n1,gate.short41b,b.p10,b.p11,b.p9]
   ·linarith only[band.cc,w2x0,fee,band.xx,gate.short41b,rate2,mn,b.n1,b.p9,b.p10,b.p11,cut,b.n0,b.p15,rate1,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate5,fee,band.xx,rate4,b.n0,b.n3,b.p14,b.p9,b.p16,b.p8,b.p11,b.p15,band.cap,b.p10,fan72,b.r0,rate6]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,mn,fee,band.xx,rate6,fan72,b.n3,b.p9,b.n0,b.p10,b.p11,cut,band.cap,b.p15,rate1,rate4,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,b.p14,b.p15,b.p9,rate5,rate7,b.p16,b.p11,b.p8,gate.short63,rate0,b.p10,b.r0,b.n0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,b.n0,mn,b.p11,b.p9,gate.short63,b.p10,rate0,b.p15,rate5,cut,rate7,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,rate4,b.p15,rate5,b.p17,rate0,rate7,b.p16,b.n0,b.p11,fan72,b.p10,b.p9,b.r0,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,rate5,fan72,b.n0,rate0,b.p10,mn,b.p11,cut,rate4,b.p15,rate7,b.p9,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,rate4,b.n0,rate0,b.p14,b.p9,b.p16,b.p8,b.p11,b.p15,rate7,b.p10,fan72,b.r0,rate5]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,mn,fee,band.xx,rate5,fan72,rate0,b.n0,b.p9,b.p10,b.p11,cut,band.cap,b.p15,rate7,rate4,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate5,fee,band.xx,rate4,b.n0,b.n3,rate6,b.p9,b.p16,b.p8,b.p11,b.p15,band.cap,b.p10,fan72,b.r0,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,mn,fee,band.xx,band.cap,rate6,fan72,b.n3,b.p9,b.n0,b.p10,b.p11,cut,b.p15,rate1,rate4,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,band.cap,fee,band.xx,b.p15,gate.short41b,gate.short63,b.p9,rate1,b.p16,rate2,b.p11,w2x0,mn,b.p17,b.p10,b.r0]
   ·linarith only[band.cc,band.xx,w2x0,b.p9,b.p8,b.r0,b.n0,b.p15,gate.short41b,b.n3,b.p11,b.p16,b.p10,b.p14,rate5,fee]
   ·linarith only[band.cc,w2x0,fee,band.xx,b.p15,gate.short41b,b.p9,rate1,b.p16,b.n1,b.p11,rate2,mn,b.p17,b.p10,b.r0,b.n0]
  ·rw[max_eq_right cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,band.cap,fee,band.xx,b.p11,mn,gate.short63,rate2,b.p9,b.p10,w2x0,cut,gate.short41b,b.p15,rate1,b.p8]
   ·linarith only[band.cc,cut,mn,band.xx,w2x0,b.p8,b.p15,rate5,b.n0,b.n3,gate.short41b,b.p10,b.p11,fee,b.p9]
   ·linarith only[band.cc,w2x0,fee,band.xx,b.p11,b.n0,mn,rate2,b.n1,b.p9,b.p10,cut,gate.short41b,b.p15,rate1,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,rate0,b.r3,b.p14,fan72,b.p17,rate7,b.p16,b.n0,b.p11,b.p13,rate5,b.r0,b.p9,rate4]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,rate5,rate0,rate7,b.n0,b.p17,fan72,b.p11,rate4,mn,cut,b.p9,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,rate6,b.r3,mn,b.n3,b.p17,gate.short41b,b.p16,b.n0,b.p11,b.p13,rate5,b.r2,b.hz,gate.cross15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,rate5,mn,b.n3,b.n0,rate6,b.p13,gate.cross15,b.r1,gate.short41b,cut,b.p17,b.p16,b.hz,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,band.cap,fee,band.xx,b.p17,gate.short63,b.n1,w6x0,rate1,b.n0,b.p8,b.p15,b.p9,b.p10,b.p11,mn]
    ·linarith only[w2x0,w6x0]
    ·linarith only[band.cc,fee,band.xx,b.p17,w6x0,rate1,b.n1,b.n0,b.p9,b.p8,gate.short63,w6x1,w6x2,b.p10,b.p11,b.p15]
    ·linarith only[w6x2,fee,band.xx,b.p17,w6x0,rate1,b.n1,b.n0,b.p9,b.p8,gate.short63,w6x1,band.cap,b.p10,b.p11,b.p15]
    ·linarith only[band.cc,w2x0,fee,band.xx,b.p17,gate.short41b,w6x0,b.p15,rate1,b.n0,b.p8,b.n1,b.p9,b.p10,b.p11,mn]
   ·linarith only[band.cc,fee,band.xx,w2x0,b.p9,b.n1,b.r0,b.n0,b.p15,gate.short41b,rate5,b.p11,b.p16,b.p10,b.p14,b.p8]
   ·linarith only[band.cc,w2x0,fee,band.xx,b.p17,gate.short41b,rate2,b.p15,rate5,b.n0,b.p8,b.n1,b.p9,b.p10,b.p11,b.p14]
  ·rw[max_eq_right cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,band.cap,fee,band.xx,gate.short63,mn,rate1,b.n1,b.p9,b.p10,b.p11,cut,b.n0,b.p15,w6x0,b.p8]
    ·linarith only[w6x0,w2x0]
    ·linarith only[gate.short63,fee,band.xx,b.p10,b.p15,b.p8,band.cc,b.p9,cut,w6x2,rate1,b.p11,b.n1,w6x0,w6x1,b.n0]
    ·linarith only[w6x2,fee,band.xx,b.p10,b.p15,b.p8,band.cap,b.p9,cut,b.n0,rate1,b.p11,b.n1,w6x0,w6x1,gate.short63]
    ·linarith only[band.cc,w2x0,fee,band.xx,w6x0,mn,rate1,b.n1,b.p9,b.p10,b.p11,cut,b.n0,b.p15,gate.short41b,b.p8]
   ·linarith only[band.cc,cut,mn,band.xx,w2x0,b.p8,b.p15,rate5,b.n0,fee,b.n1,gate.short41b,b.p10,b.p11,b.p9]
   ·linarith only[band.cc,w2x0,fee,band.xx,rate2,mn,rate5,b.n1,b.p9,b.p10,b.p11,cut,b.n0,b.p15,gate.short41b,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,band.cap,fee,band.xx,rate0,b.r3,b.p14,fan72,b.p17,rate7,b.p16,b.n0,b.p11,b.p13,rate5,b.r0,b.p9,rate4]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,band.cap,fee,band.xx,rate5,rate0,rate7,b.n0,b.p17,fan72,b.p11,rate4,mn,cut,b.p9,b.p8]

theorem fitP64x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have rate0:=prices ⟨35266273,2633261,-30632811,7575410,7741595,-15316406,-5080118,0,616732,11450859,0,5000000000,-3505199,828468,103768,176691,426684⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64rangex65⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨276216666,88108458,-134840195,32258905,35161792,-67420097,-23000984,0,3691220,32970528,0,5000000000,-15196810,20,328127,1588746,1519686⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64variationx65⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64volumex65⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨34805262,2399847,-30426064,7450674,7762958,17529310,-4931132,2357837,852111,50,0,5000000000,-3821275,1085719,248994,89960,425911⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P64u298low⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨86774549,38383218,-47500848,14066687,24316731,-27838845,-13772407,-5271987,1649294,16911715,0,5000000000,-7722151,20,574557,460158,673916⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64gapi0b0x68⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64lowi0b0x68⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (P:=64) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices _ ratedP64x72
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP64x0x60⟩
 norm_num[Line53.total,Line53.offset] at rate8
 have rate9:=prices ⟨318909531,204880126,-321993049,82544294,125419409,-153391497,-76910391,-24254499,10101325,0,0,5000000000,-38959972,20,1255291,4726359,3293293⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP64x1x60⟩
 norm_num[Line53.total,Line53.offset] at rate9
 have rate10:=prices ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperP640x66⟩
 norm_num[Line53.total,Line53.offset] at rate10
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate2,fee,band.xx,b.p11,b.n3,b.p15,gate.short41b,b.p8,b.p16,rate8,b.p9,band.cap,gate.cross15,b.p10,rate5,b.r0,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p15,fee,band.xx,gate.cross15,b.p11,cut,band.cap,rate7,b.p9,gate.short41b,rate8,b.n3,b.p8,mn,b.p10,rate5]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p16,fee,band.xx,b.p11,b.n1,rate7,b.p10,b.r0,gate.crossFour68,b.p14,b.p9,b.n0,b.p15,w5x1,rate3,b.p8,rate10]
   ·linarith only[band.cc,w5x2,fee,band.xx,b.p10,b.p8,b.p14,b.p11,b.n1,b.n0,b.p16,gate.crossFour68,b.p9,w5x0,rate10,b.p15,b.r0,rate7]
   ·linarith only[band.cc,w5x0,fee,band.xx,gate.short63,band.cap,b.p17,b.p10,gate.short41b,b.p9,b.p16,b.p14,b.r0,b.p15,b.p11,rate2,gate.cross15,b.n1,b.n0]
   ·linarith only[band.cc,w5x2,fee,band.xx,gate.cross15,b.p14,b.p10,rate10,b.n1,b.p16,b.p11,b.p9,w5x1,b.n0,b.p8,b.p15,b.r0,rate7]
  ·rw[max_eq_right cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,fee,band.xx,b.p8,b.p11,cut,b.p10,gate.crossFour68,rate3,rate7,b.p15,b.p9,mn,b.n0,w5x1,b.n1,rate10]
   ·linarith only[band.cc,w5x2,fee,band.xx,b.p10,b.p8,b.p11,b.n0,b.n1,cut,gate.crossFour68,b.p9,b.p15,mn,rate10,w5x0,rate7]
   ·linarith only[band.cc,w5x0,fee,band.xx,b.p8,band.cap,b.p17,b.p10,b.p9,b.p15,gate.cross15,rate2,b.n1,mn,b.n0,gate.short63,b.p11,gate.short41b]
   ·linarith only[band.cc,w5x2,fee,band.xx,b.p10,b.p8,cut,rate10,b.p11,mn,gate.cross15,b.p9,b.p15,b.n0,b.n1,w5x1,rate7]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate9,fee,band.xx,b.p9,b.n3,b.p15,rate4,b.p11,b.p16,gate.cross3,b.p17,band.cap,mn,b.p10,rate5,b.r0,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p15,fee,band.xx,rate4,b.p11,cut,gate.cross3,rate9,b.p9,band.cap,b.p14,b.n3,b.p8,mn,b.p10,rate5]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cap,fee,band.xx,rate1,b.p11,b.p15,b.p8,rate0,b.p16,rate8,b.p9,band.cc,gate.short41b,mn,b.p10,b.n0,b.r0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p15,fee,band.xx,gate.short41b,b.p11,rate1,cut,rate0,b.p9,band.cap,rate8,b.p8,mn,b.p10,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.n0,fee,band.xx,band.cap,b.p9,rate9,b.p15,b.p11,b.p16,fan72,b.p17,rate10,rate4,b.p10,rate8,b.r0,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p15,fee,band.xx,rate4,b.p11,cut,band.cap,b.n0,b.p9,fan72,b.p14,rate10,b.p8,mn,b.p10,rate8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate9,fee,band.xx,b.p9,rate8,b.p15,rate4,b.p11,b.p16,gate.cross3,b.p17,band.cap,fan72,b.p10,rate5,b.r0,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p15,fee,band.xx,rate4,b.p11,cut,gate.cross3,fan72,b.p9,band.cap,b.p14,rate8,b.p8,mn,b.p10,rate5]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate9,fee,band.xx,b.p9,b.n3,b.p15,rate4,b.p11,b.p16,gate.cross3,b.p17,band.cap,mn,b.p10,rate5,b.r0,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p15,fee,band.xx,rate4,b.p11,cut,gate.cross3,rate9,b.p9,band.cap,b.p14,b.n3,b.p8,mn,b.p10,rate5]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p16,fee,band.xx,b.p15,rate7,gate.crossFour68,b.p11,b.p10,rate8,w5x0,b.p14,b.p9,rate3,b.p17,w5x1,b.n0,b.r0]
   ·linarith only[band.cc,w5x2,fee,band.xx,b.p10,rate8,b.p14,b.p11,gate.crossFour68,b.p8,b.p16,b.n0,b.p9,rate3,w5x1,b.p15,b.r0,rate7]
   ·linarith only[band.cc,w5x0,fee,band.xx,gate.short63,band.cap,b.p17,b.p10,gate.short41b,b.p9,b.p16,b.p14,b.r0,b.p15,b.p11,rate2,gate.cross15,b.n1,b.n0]
   ·linarith only[band.cc,w5x2,fee,band.xx,rate7,b.p8,b.p14,b.p10,rate10,gate.short41b,rate0,b.p16,b.p11,b.p9,b.n0,b.p15,b.r0,gate.cross15]
  ·rw[max_eq_right cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,fee,band.xx,b.p8,b.p11,cut,b.p10,b.n0,rate7,w5x0,b.p15,b.p9,w5x1,mn,rate3,rate8,gate.crossFour68]
   ·linarith only[band.cc,fee,band.xx,b.p10,b.p8,b.p11,w5x2,gate.crossFour68,cut,rate7,b.n0,b.p9,b.p15,mn,rate3,rate8,w5x1]
   ·linarith only[band.cc,w5x0,fee,band.xx,b.p8,band.cap,b.p17,b.p10,b.p9,b.p15,gate.cross15,rate2,b.n1,mn,b.n0,gate.short63,b.p11,gate.short41b]
   ·linarith only[band.cc,w5x2,fee,band.xx,b.p10,b.p8,cut,rate10,b.p11,mn,rate7,rate0,b.p9,gate.short41b,b.p15,b.n0,gate.cross15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.n0,fee,band.xx,band.cap,gate.crossFour68,b.p13,b.r3,b.p9,b.p16,rate9,rate6,rate1,rate10,rate8,rate2,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p17,fee,band.xx,gate.crossFour68,rate2,cut,band.cap,b.n0,b.p9,rate1,rate9,b.p11,b.p8,mn,rate8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate8,fee,band.xx,mn,b.n3,b.p11,b.p13,b.r0,b.r3,b.p16,gate.short41b,b.p17,gate.cross15,rate6,band.cap,rate2,b.p9]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p17,fee,band.xx,gate.cross15,b.p8,rate6,cut,band.cap,b.p15,rate8,gate.short41b,b.p11,b.n3,mn,b.p10,rate2]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,fee,band.xx,b.p15,rate10,b.p8,b.p10,gate.cross15,w5x0,b.p14,b.p9,b.n1,b.p17,w5x1,b.n0,b.p11,rate7]
   ·linarith only[band.cc,w5x2,fee,band.xx,b.p10,b.p15,b.p14,gate.cross15,rate10,b.p8,b.n0,b.p9,b.n1,w5x1,b.p17,b.p11,rate7]
   ·linarith only[band.cc,w5x0,fee,band.xx,gate.short63,band.cap,b.p17,b.p10,gate.short41b,b.p9,b.p16,b.p14,b.r0,b.p15,b.p11,rate2,gate.cross15,b.n1,b.n0]
   ·linarith only[band.cc,w5x2,fee,band.xx,b.p8,b.p14,b.p10,gate.short63,rate10,b.p16,b.p11,b.p9,gate.cross15,b.n0,b.n1,b.p15,b.r0,rate7]
  ·rw[max_eq_right cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,fee,band.xx,b.p8,b.p11,cut,b.p10,b.n0,mn,w5x0,b.p15,b.p9,rate7,b.n1,gate.cross15,rate10,w5x1]
   ·linarith only[band.cc,w5x2,fee,band.xx,b.p10,b.p8,b.p11,rate7,rate10,cut,b.n0,b.p9,b.p15,mn,gate.cross15,b.n1,w5x1]
   ·linarith only[band.cc,w5x0,fee,band.xx,b.p8,band.cap,b.p17,b.p10,b.p9,b.p15,gate.cross15,rate2,b.n1,mn,b.n0,gate.short63,b.p11,gate.short41b]
   ·linarith only[band.cc,w5x2,fee,band.xx,b.p10,b.p8,cut,b.p11,mn,rate10,b.p9,gate.short63,b.p15,b.n0,b.n1,gate.cross15,rate7]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,b.n0,fee,band.xx,band.cap,gate.crossFour68,b.p13,b.r3,b.p9,b.p16,rate9,rate6,rate1,rate10,rate8,rate2,b.p14]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,b.p17,fee,band.xx,gate.crossFour68,rate2,cut,band.cap,b.n0,b.p9,rate1,rate9,b.p11,b.p8,mn,rate8]

theorem fitP128x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine (by decide)
 have rate0:=prices ⟨150000450,87518778,-134840195,33166443,34254254,-67420097,-21485530,0,2522329,50,0,5000000000,-16368365,4438472,564222,1343151,1680345⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certP128tall84 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact joined71x92h128⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices _ ratedP128x72
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨250123908,115228183,-420346023,103865173,107965017,-211830150,-68976822,0,9436059,158556276,0,5000000000,-50642028,12338526,1932798,3865596,5284064⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x0x60 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨31351801,15676026,-24569925,6014660,6270902,-3106489,-3958896,0,544855,50,0,5000000000,-2990960,746944,110522,237265,306188⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP128high0x64 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP128range0x64 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate7
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.r0,fee,band.xx,b.p11,gate.short41b,b.p9,fine,rate7,rate4,b.p16,b.n0,b.p15,b.p10,b.p17,b.p14,rate1]
  ·rw[max_eq_right cut] at fee
   linarith only[mn,fee,band.xx,b.p9,b.p14,rate3,rate7,gate.short41b,b.p8,cut,band.cap,b.p10,b.p11,b.p15,band.cc,rate1]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p128 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|w2x0
   ·linarith only[b.p16,b.r0,fee,w2x4,w2x0,b.p15,b.p10,w2x1,b.p17,b.p14,gate.short63,b.p11,w2x3,b.n1,b.p9,b.n0,rate3]
   ·linarith only[b.p16,b.r0,fee,band.xx,w2x0,b.p15,b.p10,w2x1,b.p17,b.p14,gate.short63,b.p11,w2x3,b.n1,b.p9,b.n0,rate3]
   ·linarith only[b.p16,b.r0,fee,band.xx,w2x0,b.p15,b.p10,w2x1,b.p17,b.p14,gate.short63,b.p11,band.cc,b.n1,b.p9,b.n0,rate3]
   ·linarith only[b.p16,b.n1,fee,band.xx,w2x1,b.p15,b.p10,w2x2,b.p17,b.p14,b.p11,b.r0,b.p9,gate.short63,b.n0,rate3,band.cc]
   ·linarith only[b.p16,fee,band.xx,rate0,b.p15,b.p10,b.p17,b.p14,b.p11,b.r0,band.cc,b.p9,b.n1,gate.short63,b.n0,rate3,w2x2]
   ·linarith only[fine,b.p8,fee,band.xx,w2x0,b.p15,b.p10,mn,b.p9,b.p16,b.p11,band.cc,b.r0,b.n0,rate4,gate.short63,rate0]
  ·rw[max_eq_right cut] at fee
   rcases band.p128 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|w2x0
   ·linarith only[b.n0,fee,w2x4,rate3,mn,b.n1,b.p15,b.p9,w2x0,w2x3,w2x1,cut,b.p10,gate.short63,b.p8,b.p11]
   ·linarith only[b.n0,fee,band.xx,w2x3,b.n1,w2x2,b.p15,b.p9,w2x0,w2x1,rate3,cut,b.p10,gate.short63,b.p8,b.p11]
   ·linarith only[b.n0,fee,band.xx,band.cc,gate.short63,b.n1,b.p15,b.p9,w2x0,w2x1,rate3,cut,b.p10,mn,b.p8,b.p11]
   ·linarith only[band.cc,b.n0,fee,band.xx,rate3,b.p11,b.n1,b.p15,b.p9,gate.short63,cut,b.p10,mn,w2x1,w2x2,b.p8]
   ·linarith only[band.xx,b.p11,b.p14,b.n1,b.p15,band.cc,b.n0,fee,rate0,w2x2,b.p8,cut,b.p10,gate.short63,rate3,b.p9]
   ·linarith only[band.xx,b.n0,fee,b.p9,rate0,b.p15,b.p8,band.cc,w2x0,mn,cut,b.p10,gate.short63,fine,rate4,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p8,fee,band.xx,fan72,rate5,b.p9,mn,b.n3,band.cap,b.p16,b.n0,b.p11,b.p10,b.p15,b.p14,b.r0,rate1]
  ·rw[max_eq_right cut] at fee
   linarith only[mn,fee,band.xx,b.p9,b.p14,b.n0,fan72,b.n3,rate5,b.p8,cut,band.cap,b.p10,b.p11,b.p15,band.cc,rate1]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,fee,band.xx,rate7,b.p9,b.p14,gate.short63,rate3,band.cap,b.p16,b.p11,b.p15,b.p10,band.cc,b.p17,rate0,rate4]
  ·rw[max_eq_right cut] at fee
   linarith only[mn,fee,band.xx,b.p9,rate3,rate0,band.cc,rate7,b.p8,cut,band.cap,b.p10,gate.short63,b.p11,b.p15,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p14,b.p8,fee,band.xx,rate7,fan72,rate5,b.p9,band.cc,band.cap,b.p16,b.n0,b.p11,b.p10,b.p15,rate0,b.r0,rate3]
  ·rw[max_eq_right cut] at fee
   linarith only[mn,fee,band.xx,b.p9,rate3,rate0,b.n0,fan72,rate7,rate5,b.p8,cut,band.cap,b.p10,b.p11,b.p15,band.cc]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p8,fee,band.xx,fan72,rate5,b.p9,mn,b.n3,b.p16,b.n0,b.p11,b.p10,b.p15,b.p14,b.r0,b.n1]
  ·rw[max_eq_right cut] at fee
   linarith only[mn,fee,band.xx,b.p9,b.p14,b.n0,fan72,b.n3,rate5,b.p8,cut,b.p10,b.p11,b.p15,band.cc,b.n1]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p8,fee,band.xx,fan72,rate5,b.p9,mn,b.n3,band.cap,b.p16,b.n0,b.p11,b.p10,b.p15,b.p14,b.r0,rate1]
  ·rw[max_eq_right cut] at fee
   linarith only[mn,fee,band.xx,b.p9,b.p14,b.n0,fan72,b.n3,rate5,b.p8,cut,band.cap,b.p10,b.p11,b.p15,band.cc,rate1]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.r0,fee,band.xx,b.p11,fine,gate.short41b,b.p9,gate.short63,rate7,band.cap,b.p16,mn,b.p15,b.p10,b.p17,rate4]
  ·rw[max_eq_right cut] at fee
   linarith only[mn,fee,band.xx,b.p9,fine,gate.short63,rate7,gate.short41b,b.p8,cut,band.cap,b.p10,b.p11,b.p15,band.cc,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[rate2,fee,band.xx,rate7,rate6,rate5,b.p9,band.cc,band.cap,b.p16,b.n0,b.p13,gate.crossFour68,b.p17,rate0,b.r3,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[mn,fee,band.xx,b.p9,rate3,rate0,b.n0,fan72,rate7,rate5,b.p8,cut,band.cap,b.p11,b.p17,band.cc]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,fine,b.hz,mn,gate.short41b,b.n3,rate4,b.p16,b.n0,b.p11,b.p13,rate0,b.p17,gate.crossFour68,b.r3,b.r2]
  ·rw[max_eq_right cut] at fee
   linarith only[mn,fee,band.xx,b.r1,gate.short41b,b.n0,fine,b.n3,b.p11,cut,rate4,b.p16,b.p13,gate.crossFour68,b.p17,b.hz,band.cc,rate0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.over128 (by unfold Levels53;omega) (by decide) with w6x0|w6x0
   ·linarith only[b.p15,b.p11,fee,band.xx,b.p8,b.n1,gate.short63,b.p9,b.p14,rate0,band.cc,b.n0,b.p10,b.p17,rate3,w6x0]
   ·linarith only[fine,b.p8,fee,band.xx,b.p9,b.p15,b.p10,mn,w6x0,b.p16,rate0,rate4,band.cc,b.r0,b.n0,gate.short63,b.p11]
  ·rw[max_eq_right cut] at fee
   rcases band.over128 (by unfold Levels53;omega) (by decide) with w6x0|w6x0
   ·linarith only[mn,fee,band.xx,b.p9,rate3,b.n0,b.n1,rate0,gate.short63,b.p8,cut,b.p10,band.cc,b.p11,b.p15,w6x0]
   ·linarith only[fee,b.p11,band.xx,rate0,cut,b.p8,band.cc,w6x0,b.p9,b.p15,b.p10,rate4,gate.short63,fine,b.n0,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[rate2,fee,band.xx,rate7,rate6,rate5,b.p9,band.cc,band.cap,b.p16,b.n0,b.p13,gate.crossFour68,b.p17,rate0,b.r3,mn]
  ·rw[max_eq_right cut] at fee
   left;linarith only[mn,fee,band.xx,b.p9,rate3,rate0,b.n0,fan72,rate7,rate5,b.p8,cut,band.cap,b.p11,b.p17,band.cc]

theorem fitP256x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine256 (by decide)
 have rate0:=prices ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact joined71x92h256⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices _ ratedP256x72
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨250123908,115228183,-420346023,103865173,107965017,-211830150,-68976822,0,9436059,158556276,0,5000000000,-50642028,12338526,1932798,3865596,5284064⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x0x60 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP128range0x64 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,band.xx,rate2,b.p9,b.p11,b.p16,b.n0,b.r0,b.p17,gate.short41b,rate4,b.p10,b.p14,b.p15,rate0]
  ·rw[max_eq_right cut] at fee
   linarith only[rate1,band.cap,fee,band.xx,b.p9,b.p14,b.p8,mn,b.p10,b.p11,band.cc,gate.short41b,rate4,cut,b.p15,rate0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.over256 (by unfold Levels53;omega) (by decide) with w4x0|w4x0
   ·linarith only[band.cc,w4x0,fee,band.xx,mn,b.p9,b.n1,b.p16,b.r0,gate.short63,b.n0,b.p8,b.p15,b.p10,b.p14,b.p11,rate1]
   ·linarith only[b.p17,rate1,fee,band.xx,b.p15,b.p14,band.cc,w4x0,b.p11,b.n1,b.p16,b.p9,b.r0,gate.short63,b.p10,b.n0,fine]
  ·rw[max_eq_right cut] at fee
   rcases band.over256 (by unfold Levels53;omega) (by decide) with w4x0|w4x0
   ·linarith only[b.n0,w4x0,fee,band.xx,b.p9,b.p14,b.p8,mn,gate.short63,b.p10,b.p11,band.cc,rate1,b.n1,cut,b.p15]
   ·linarith only[fee,band.xx,b.n1,w4x0,b.p8,b.p15,b.p9,rate1,b.p10,cut,band.cc,b.n0,gate.short63,b.p11,mn,fine]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,mn,b.p9,b.p16,b.r0,fan72,b.n0,b.p8,b.p15,rate3,b.n3,b.p10,b.p14,b.p11,rate0]
  ·rw[max_eq_right cut] at fee
   linarith only[b.n0,band.cap,fee,band.xx,b.p9,b.p14,b.p8,mn,fan72,rate3,b.p10,b.p11,band.cc,b.n3,cut,b.p15,rate0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.n0,band.cap,fee,band.xx,fine,b.p9,rate4,b.p16,gate.short63,b.p11,b.r0,b.p17,band.cc,rate1,b.p10,b.p14,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cap,fee,band.xx,b.p9,mn,b.p8,fine,gate.short63,band.cc,b.p10,b.p11,b.n0,rate1,rate4,cut,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,b.p14,b.p9,b.n1,b.p16,b.r0,fan72,b.n0,b.p8,b.p15,rate3,b.p10,fine,b.p11,rate1]
  ·rw[max_eq_right cut] at fee
   linarith only[b.n0,band.cap,fee,band.xx,b.p9,fine,b.p8,mn,fan72,rate3,b.p10,b.p11,band.cc,rate1,b.n1,cut,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,mn,b.p9,b.p16,b.r0,fan72,b.n0,b.p8,b.p15,rate3,b.n3,b.p10,b.p14,b.p11,b.n1]
  ·rw[max_eq_right cut] at fee
   linarith only[b.n0,fee,band.xx,b.p9,b.p14,b.p8,mn,fan72,rate3,b.p10,b.p11,band.cc,b.n3,cut,b.p15,b.n1]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,mn,b.p9,b.p16,b.r0,fan72,b.n0,b.p8,b.p15,rate3,b.n3,b.p10,b.p14,b.p11,rate0]
  ·rw[max_eq_right cut] at fee
   linarith only[b.n0,band.cap,fee,band.xx,b.p9,b.p14,b.p8,mn,fan72,rate3,b.p10,b.p11,band.cc,b.n3,cut,b.p15,rate0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,gate.short63,b.p9,b.p11,b.p16,fine,b.r0,b.p17,gate.short41b,rate4,b.p10,b.p14,b.p15,rate1]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,band.cap,fee,band.xx,b.p9,b.p8,mn,gate.short63,b.p10,b.p11,band.cc,gate.short41b,rate4,cut,b.p15,rate1]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,b.p13,b.p14,b.p9,b.n1,b.p16,b.r3,b.n0,b.p17,rate3,b.n3,gate.crossFour68,fine,rate1]
  ·rw[max_eq_right cut] at fee
   linarith only[b.n0,band.cap,fee,band.xx,b.p9,fine,b.p8,mn,fan72,rate3,b.p11,band.cc,rate1,rate4,cut,b.p17]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate2,fee,band.xx,b.p13,mn,b.hz,b.p16,gate.short41b,b.r3,b.n0,b.p17,gate.crossFour68,b.n3,rate1,fine,rate0]
  ·rw[max_eq_right cut] at fee
   linarith only[b.n0,rate2,fee,band.xx,b.p11,band.cc,b.hz,mn,gate.short41b,b.r0,b.p16,fine,b.n3,gate.crossFour68,cut,b.p17,rate1]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,b.p14,b.p9,b.p8,gate.short63,b.n1,b.n0,b.p11,b.p17,b.p10,fine,b.p15,rate1]
  ·rw[max_eq_right cut] at fee
   linarith only[b.n0,band.cap,fee,band.xx,b.p9,b.p8,mn,b.n1,b.p10,b.p11,band.cc,rate1,fine,gate.short63,cut,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,band.cap,fee,band.xx,b.p13,b.p14,b.p9,b.n1,b.p16,b.r3,b.n0,b.p17,rate3,b.n3,gate.crossFour68,fine,rate1]
  ·rw[max_eq_right cut] at fee
   left;linarith only[b.n0,band.cap,fee,band.xx,b.p9,fine,b.p8,mn,fan72,rate3,b.p11,band.cc,rate1,rate4,cut,b.p17]

theorem fitP512x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine512 (by decide)
 have rate0:=prices ⟨31204381,15602316,-24569925,6043689,6241874,-12284962,-3962981,0,594662,15672942,0,5000000000,-3021694,681746,123867,247734,297179⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u76big (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨31204381,15602316,-24569925,6043698,6241864,-12284962,-3963022,0,594707,18403019,0,5000000000,-3021671,742901,123862,247752,297170⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u76short (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u89big (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨150000450,87223937,-134840195,33166565,34254132,-67420097,-21748423,0,150000050,85907344,0,5000000000,-16583148,387933,679645,1359275,1631132⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u89tiny (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact joined71x92h512⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨250123908,115228183,-420346023,103865173,107965017,-211830150,-68976822,0,9436059,158556276,0,5000000000,-50642028,12338526,1932798,3865596,5284064⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x0x60 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP128range0x64 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate8
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,band.xx,rate8,b.p11,gate.short41b,b.p9,b.n0,b.p16,b.r0,b.p10,rate6,b.p15,b.p14,b.p17,rate4]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,fee,band.xx,b.p9,rate6,b.p14,b.p8,cut,mn,gate.short41b,rate8,b.p15,b.p10,b.p11,band.cc,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p512 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
   ·linarith only[rate3,fee,w2x4,b.r0,rate1,b.p10,w2x3,w2x0,b.p14,rate8,b.p11,gate.short63,b.p15,b.p9,w2x1,b.p17,b.p16]
   ·linarith only[rate3,fee,band.xx,b.r0,w2x1,b.p10,w2x3,w2x0,b.p14,b.p11,b.p15,b.p9,rate0,gate.short63,b.p17,b.p16,rate6]
   ·linarith only[rate2,fee,band.xx,rate6,w2x1,b.p10,band.cc,w2x0,b.p14,b.r0,b.p11,b.p15,b.p9,rate0,gate.short63,b.p17,b.p16]
   ·linarith only[rate2,fee,band.xx,w2x0,fine,b.p10,rate6,band.cc,rate0,b.p14,b.r0,b.p11,b.p15,b.p9,gate.short63,b.p17,b.p16]
   ·linarith only[rate6,fee,band.xx,w2x0,fine,b.p10,rate2,band.cc,b.p9,b.p14,b.p15,b.p11,b.r0,rate0,gate.short63,b.p17,b.p16]
  ·rw[max_eq_right cut] at fee
   rcases band.p512 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
   ·linarith only[rate1,b.p15,fee,w2x4,rate3,mn,b.p11,b.p9,b.p14,w2x1,cut,b.p10,gate.short63,w2x3,b.p8,rate8]
   ·linarith only[b.p11,b.p15,fee,band.xx,rate3,rate0,gate.short63,b.p9,w2x0,w2x1,b.p8,cut,b.p10,w2x3,w2x2,rate6]
   ·linarith only[w2x1,band.cc,fee,band.xx,gate.short63,mn,b.p11,b.p8,w2x0,b.p15,cut,b.p10,rate6,rate0,rate2,b.p9]
   ·linarith only[b.p15,band.cc,fee,band.xx,rate6,w2x1,b.p8,rate0,w2x0,b.p11,cut,b.p10,gate.short63,rate2,fine,b.p9]
   ·linarith only[rate0,fee,band.xx,b.p9,rate2,b.p8,gate.short63,w2x0,rate6,band.cc,cut,b.p10,mn,fine,b.p15,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,band.xx,b.n3,b.p11,rate7,b.p9,b.n0,fan72,b.p16,b.r0,b.p10,mn,b.p15,b.p14,b.p17,rate4]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,fee,band.xx,b.p9,b.n0,b.p14,b.p8,cut,fan72,mn,rate7,b.n3,b.p15,b.p10,b.p11,band.cc,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[fine,fee,band.xx,rate8,b.p11,band.cc,b.p9,b.r0,b.p16,rate6,gate.short63,b.p10,mn,b.p15,b.p14,b.p17,rate2]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,fee,band.xx,b.p9,rate6,b.p14,b.p8,cut,gate.short63,mn,rate8,band.cc,b.p15,b.p10,rate2,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,rate0,fee,band.xx,rate8,b.p11,rate7,b.p9,b.n0,fan72,b.p16,band.cc,b.p10,mn,b.p15,b.p14,b.p17,fine]
  ·rw[max_eq_right cut] at fee
   linarith only[rate0,fee,band.xx,b.p9,b.n0,b.p14,b.p8,cut,fan72,mn,rate7,rate8,band.cc,b.p15,b.p10,fine,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,b.n3,b.p11,rate7,b.p9,b.n0,fan72,b.p16,b.r0,b.p10,mn,b.p15,b.p14,b.p17,b.n1]
  ·rw[max_eq_right cut] at fee
   linarith only[fee,band.xx,b.p9,b.n0,b.p14,b.p8,cut,fan72,mn,rate7,b.n3,b.p15,b.p10,b.p11,band.cc,b.n1]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,band.xx,b.n3,b.p11,rate7,b.p9,b.n0,fan72,b.p16,b.r0,b.p10,mn,b.p15,b.p14,b.p17,rate4]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,fee,band.xx,b.p9,b.n0,b.p14,b.p8,cut,fan72,mn,rate7,b.n3,b.p15,b.p10,b.p11,band.cc,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,band.xx,rate8,b.p11,gate.short41b,b.p9,rate6,b.p16,b.r0,gate.short63,b.p10,mn,b.p15,b.p14,b.p17]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,fee,band.xx,b.p9,rate6,b.p14,b.p8,cut,mn,gate.short41b,rate8,band.cc,b.p15,b.p10,b.p11,gate.short63]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate0,fee,band.xx,rate8,b.r3,rate7,b.p9,b.n0,rate5,b.p16,gate.crossFour68,b.p13,mn,b.p14,b.p17,fine]
  ·rw[max_eq_right cut] at fee
   linarith only[rate0,fee,band.xx,b.p9,b.n0,b.p14,b.p8,cut,fan72,mn,rate7,rate8,band.cc,b.p17,fine,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[gate.short41b,fine,fee,band.xx,b.n3,b.r3,gate.crossFour68,b.n0,rate0,b.p16,band.cc,b.hz,b.p13,mn,b.p11,rate6,b.p17,b.r2]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,fee,band.xx,b.p15,b.n0,rate6,b.hz,cut,mn,gate.short41b,b.n3,b.p17,b.p10,gate.crossFour68,rate0,band.cc]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[rate2,rate0,fee,band.xx,gate.short63,b.p8,band.cc,b.p9,b.n0,b.p11,b.p10,mn,b.p15,b.p14,b.p17,fine]
  ·rw[max_eq_right cut] at fee
   linarith only[rate0,fee,band.xx,b.p9,b.n0,fine,b.p8,cut,rate2,mn,b.p14,band.cc,gate.short63,b.p10,b.p15,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,rate0,fee,band.xx,rate8,b.r3,rate7,b.p9,b.n0,rate5,b.p16,gate.crossFour68,b.p13,mn,b.p14,b.p17,fine]
  ·rw[max_eq_right cut] at fee
   left;linarith only[rate0,fee,band.xx,b.p9,b.n0,b.p14,b.p8,cut,fan72,mn,rate7,rate8,band.cc,b.p17,fine,b.p11]

theorem fitP1024x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine512 (by decide)
 have rate0:=prices ⟨31204381,15602316,-24569925,6043689,6241874,-12284962,-3962981,0,594662,15672942,0,5000000000,-3021694,681746,123867,247734,297179⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u76big (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨31204381,15602316,-24569925,6043698,6241864,-12284962,-3963022,0,594707,18403019,0,5000000000,-3021671,742901,123862,247752,297170⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u76short (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u89big (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨150000450,87223937,-134840195,33166565,34254132,-67420097,-21748423,0,150000050,85907344,0,5000000000,-16583148,387933,679645,1359275,1631132⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u89tiny (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact joined71x92h1024⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨250123908,115228183,-420346023,103865173,107965017,-211830150,-68976822,0,9436059,158556276,0,5000000000,-50642028,12338526,1932798,3865596,5284064⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x0x60 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP128range0x64 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate8
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,band.xx,rate8,b.p11,gate.short41b,b.p9,b.n0,b.p16,b.r0,b.p10,rate6,b.p15,b.p14,b.p17,rate4]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,fee,band.xx,b.p9,rate6,b.p14,b.p8,mn,gate.short41b,rate8,b.p15,b.p10,b.p11,cut,band.cc,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p1024 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|w2x0
   ·linarith only[rate3,fee,w2x4,b.r0,rate1,b.p10,w2x3,w2x0,b.p14,b.p11,b.p15,b.p9,w2x1,gate.short63,b.p17,b.p16,rate6]
   ·linarith only[rate2,fee,band.xx,w2x0,fine,b.p10,rate6,band.cc,rate0,b.p14,b.r0,b.p11,b.p15,b.p9,gate.short63,b.p17,b.p16]
  ·rw[max_eq_right cut] at fee
   rcases band.p1024 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|w2x0
   ·linarith only[gate.short63,b.p15,fee,w2x4,rate3,b.p11,mn,w2x3,rate6,b.p9,w2x1,b.p8,cut,b.p10,rate1,w2x2]
   ·linarith only[b.p15,band.cc,fee,band.xx,rate6,mn,b.p8,rate0,w2x0,b.p11,cut,b.p10,gate.short63,rate2,fine,b.p9]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,band.xx,b.n3,b.p11,rate7,b.p9,b.n0,fan72,b.p16,b.r0,b.p10,mn,b.p15,b.p14,b.p17,rate4]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,fee,band.xx,b.p9,b.n0,b.p14,b.p8,fan72,mn,rate7,b.n3,b.p15,b.p10,b.p11,cut,band.cc,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[rate2,fine,fee,band.xx,rate8,b.p11,band.cc,b.p9,b.r0,b.p16,rate6,b.p10,mn,b.p15,b.p14,b.p17,gate.short63]
  ·rw[max_eq_right cut] at fee
   linarith only[rate6,fee,band.xx,b.p9,fine,b.p14,b.p8,mn,rate2,rate8,band.cc,b.p15,b.p10,gate.short63,cut,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,rate0,fee,band.xx,rate8,b.p11,rate7,b.p9,b.n0,fan72,b.p16,band.cc,b.p10,mn,b.p15,b.p14,b.p17,fine]
  ·rw[max_eq_right cut] at fee
   linarith only[rate0,fee,band.xx,b.p9,b.n0,b.p14,b.p8,fan72,mn,rate7,b.p15,band.cc,fine,b.p10,rate8,cut,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,b.n3,b.p11,rate7,b.p9,b.n0,fan72,b.p16,b.r0,b.p10,mn,b.p15,b.p14,b.p17,b.n1]
  ·rw[max_eq_right cut] at fee
   linarith only[fee,band.xx,b.p9,b.n0,b.p14,b.p8,fan72,mn,rate7,b.n3,b.p15,b.p10,b.p11,cut,band.cc,b.n1]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,band.xx,b.n3,b.p11,rate7,b.p9,b.n0,fan72,b.p16,b.r0,b.p10,mn,b.p15,b.p14,b.p17,rate4]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,fee,band.xx,b.p9,b.n0,b.p14,b.p8,fan72,mn,rate7,b.n3,b.p15,b.p10,b.p11,cut,band.cc,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[rate6,gate.short63,fee,band.xx,rate8,b.p11,gate.short41b,b.p9,fine,band.cc,b.p16,b.r0,b.p10,mn,b.p15,b.p14,b.p17]
  ·rw[max_eq_right cut] at fee
   linarith only[gate.short63,fee,band.xx,b.p9,fine,b.p14,b.p8,mn,gate.short41b,rate8,band.cc,b.p15,b.p10,b.p11,cut,rate6]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate0,fee,band.xx,gate.crossFour68,b.r3,rate7,b.p9,b.n0,rate5,b.p16,rate6,b.p13,mn,b.p14,b.p17,fine]
  ·rw[max_eq_right cut] at fee
   linarith only[rate0,fee,band.xx,b.p9,b.n0,b.p14,b.p8,fan72,mn,rate7,band.cc,b.p17,rate8,cut,b.p11,fine]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[gate.short41b,fine,fee,band.xx,b.n3,b.r3,gate.crossFour68,b.n0,rate0,b.p16,band.cc,b.hz,b.p13,mn,b.p11,rate6,b.p17,b.r2]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,fee,band.xx,b.hz,b.n0,rate6,b.p8,mn,gate.short41b,b.n3,b.p17,gate.crossFour68,b.p11,cut,rate0,band.cc]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[fine,rate0,fee,band.xx,b.p8,band.cc,b.p9,b.n0,gate.short63,rate2,b.p11,b.p10,mn,b.p15,b.p14,b.p17]
  ·rw[max_eq_right cut] at fee
   linarith only[rate0,fee,band.xx,b.p9,b.n0,b.p14,b.p8,mn,gate.short63,band.cc,b.p15,b.p10,rate2,fine,cut,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,rate0,fee,band.xx,gate.crossFour68,b.r3,rate7,b.p9,b.n0,rate5,b.p16,rate6,b.p13,mn,b.p14,b.p17,fine]
  ·rw[max_eq_right cut] at fee
   left;linarith only[rate0,fee,band.xx,b.p9,b.n0,b.p14,b.p8,fan72,mn,rate7,band.cc,b.p17,rate8,cut,b.p11,fine]

theorem fitP2048x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine2048 (by decide)
 have rate0:=prices ⟨31204381,15602316,-24569925,6043689,6241874,-12284962,-3962981,0,594662,15672942,0,5000000000,-3021694,681746,123867,247734,297179⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u76big (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u89big (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨250123908,115228183,-420346023,103865173,107965017,-211830150,-68976822,0,9436059,158556276,0,5000000000,-50642028,12338526,1932798,3865596,5284064⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x0x60 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP128range0x64 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.r0,fee,band.xx,b.p9,b.p14,fine,mn,gate.short41b,b.p16,b.n3,b.p15,b.p11,rate4,rate2,b.p8,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,b.p15,b.p14,mn,b.p8,gate.short41b,rate4,b.n3,b.p10,b.p9,rate2,b.p11,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p9,b.r0,fee,band.xx,gate.short41b,b.p14,fine,b.n0,b.p16,rate0,b.p8,b.p15,band.cc,b.p11,gate.short63,mn,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[rate0,fee,band.xx,b.p15,b.p14,mn,b.p8,b.p11,gate.short41b,gate.short63,band.cc,b.n0,b.p10,b.p9,fine,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.r0,fee,band.xx,b.n0,b.p14,fine,fan72,rate3,b.p16,b.n3,b.p9,b.p8,b.p11,rate4,b.p15,mn,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[b.p15,b.p9,fee,band.xx,band.cc,b.p14,mn,b.p8,rate3,fan72,b.p11,b.n3,b.p10,rate4,b.n0,fine,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,fee,band.xx,b.p9,b.p14,fine,mn,b.n0,b.p16,b.p15,band.cc,b.p11,rate4,gate.short41b,rate2,b.p8,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[b.n0,fine,fee,band.xx,b.p15,b.p14,mn,b.p8,gate.short41b,rate4,band.cc,b.p10,b.p9,rate2,b.p11,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p8,b.r0,fee,band.xx,b.n0,b.p14,fine,fan72,rate3,b.p16,b.p15,b.p9,band.cc,b.p11,rate0,rate2,mn,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[fan72,rate0,fee,band.xx,b.p15,b.p14,mn,b.p8,b.p11,rate3,band.cc,rate2,b.p10,b.p9,b.n0,fine,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.r0,fee,band.xx,b.n0,b.p14,fan72,rate3,b.p16,b.n3,b.p9,b.p8,b.p11,b.n1,b.p15,mn,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[b.p15,b.n1,band.xx,band.cc,b.p14,mn,b.p8,rate3,fan72,b.p11,b.n3,b.p10,b.p9,b.n0,fee,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.r0,fee,band.xx,b.n0,b.p14,fine,fan72,rate3,b.p16,b.n3,b.p9,b.p8,b.p11,rate4,b.p15,mn,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,rate4,fee,band.xx,band.cc,b.p14,mn,b.p8,rate3,fan72,b.p11,b.n3,b.p10,b.p9,b.n0,b.p15,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.r0,fee,band.xx,b.p9,b.p14,fine,gate.short41b,b.p16,rate2,b.p15,mn,b.p11,rate4,b.n0,b.p8,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[b.n0,fee,band.xx,b.p15,b.p14,mn,b.p8,gate.short41b,rate4,fine,b.p10,band.cc,b.p9,rate2,b.p11,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,mn,fee,band.xx,b.p17,b.p14,b.p13,fine,rate0,rate3,b.p16,rate2,b.n3,b.p9,gate.crossFour68,b.r3,b.n0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,b.p17,fan72,mn,b.p14,rate3,b.n0,rate0,b.p8,b.p9,rate2,b.p11,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p17,gate.short41b,fee,band.xx,b.n0,b.p13,fine,b.r2,gate.crossFour68,b.p16,rate0,b.n3,b.r3,band.cc,b.p11,b.hz,rate2,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[gate.short41b,fine,fee,band.xx,b.p17,mn,b.p8,gate.crossFour68,rate0,b.n0,band.cc,b.n3,b.hz,rate2,b.p11,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,fee,band.xx,b.p9,b.p14,fine,rate1,gate.short63,b.p16,rate0,mn,b.p15,band.cc,b.p11,b.n0,b.p8,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[rate0,fee,band.xx,b.p15,b.p14,b.n0,b.p8,b.p11,rate1,gate.short63,band.cc,mn,b.p10,b.p9,fine,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,mn,fee,band.xx,b.p17,b.p14,b.p13,fine,rate0,rate3,b.p16,rate2,b.n3,b.p9,gate.crossFour68,b.r3,b.n0]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,fine,fee,band.xx,b.p17,fan72,mn,b.p14,rate3,b.n0,rate0,b.p8,b.p9,rate2,b.p11,cut]

theorem stationPx72 {P:ℤ} (lev:Levels53 P) (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact fitP32x72 base gate src fan72 ri le w
 ·exact fitP64x72 base gate src fan72 ri le w
 ·exact fitP128x72 base gate src fan72 ri le w
 ·exact fitP256x72 base gate src fan72 ri le w
 ·exact fitP512x72 base gate src fan72 ri le w
 ·exact fitP1024x72 base gate src fan72 ri le w
 ·exact fitP2048x72 base gate src fan72 ri le w

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
