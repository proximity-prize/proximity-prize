import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.StationaryAP72
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.StationaryE64Fit65
import ProximityPrize.SubmissionBinaryLower.Join70E32
import ProximityPrize.SubmissionBinaryLower.JoinRow71x757h32
import ProximityPrize.SubmissionBinaryLower.JoinRow71x781h32
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert1x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert2x66
import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.StableE3263
import ProximityPrize.SubmissionBinaryLower.PriceNativeE64x69
import ProximityPrize.SubmissionBinaryLower.Join70E64
import ProximityPrize.SubmissionBinaryLower.JoinRow71x1045h64
import ProximityPrize.SubmissionBinaryLower.BranchE64Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchF32Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.StableE6463
import ProximityPrize.SubmissionBinaryLower.JoinRow71x887h128
import ProximityPrize.SubmissionBinaryLower.JoinRow71x896h128
import ProximityPrize.SubmissionBinaryLower.JoinRow71x898h128
import ProximityPrize.SubmissionBinaryLower.BranchE128Cert0x66
import ProximityPrize.SubmissionBinaryLower.StableE12863
import ProximityPrize.SubmissionBinaryLower.ScoreBands69
import ProximityPrize.SubmissionBinaryLower.JoinRow71x887h256
import ProximityPrize.SubmissionBinaryLower.JoinRow71x898h256
import ProximityPrize.SubmissionBinaryLower.BranchE256Cert0x66
import ProximityPrize.SubmissionBinaryLower.StationaryE256Bound64
import ProximityPrize.SubmissionBinaryLower.JoinRow71x887h512
import ProximityPrize.SubmissionBinaryLower.JoinRow71x935h512
import ProximityPrize.SubmissionBinaryLower.JoinRow71x941h512
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofE6463x88y0r5

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12500000
set_option maxRecDepth 7800
variable {x:ℕ→ℚ} {z back:ℚ}

theorem fitE32x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have rate0:=prices ⟨204682818,102332689,-116503898,56988830,34193528,-11150482,-52429539,0,13677321,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,capE32denx65⟩⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨500000450,116756135,-187178156,56383545,48054641,-104437587,-59505004,11884430,13734331,53410724,0,5000000000,558776,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,capE32spreadx65⟩⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨150000450,11728999,29228822,18326214,10995958,-17592923,-16859933,0,4398293,35185996,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,certJoin70E32u553cv⟩⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨233979526530,30036126392,-400472138467,121300362699,78935728534,-23435075389,-112679138830,18725364100,23849893854,10,0,-35597070228,848207729,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,joined71x757h32⟩⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,joined71x781h32⟩⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,peakE32den1x66⟩⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,peakE32gap1x66⟩⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨228331811,109155732,-136448701,56819618,37708716,-66580389,-54969961,1643961,15412189,80554161,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,peakE32gap2x66⟩⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨500000450,338353210,-413396877,170975940,117119327,-243099613,-166231801,13307648,44368934,220602186,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE32spread0x66⟩⟩
 norm_num[Line53.total,Line53.offset] at rate8
 have rate9:=prices ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE32spread2x66⟩⟩
 norm_num[Line53.total,Line53.offset] at rate9
 have rate10:=prices ⟨285267800,132620323,-143324356,72449621,46318817,-117511566,-69160102,11106749,19552365,116883530,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE32volume0x66⟩⟩
 norm_num[Line53.total,Line53.offset] at rate10
 have rate11:=prices ⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,priceE32rangei0b0x68⟩⟩
 norm_num[Line53.total,Line53.offset] at rate11
 have rate12:=prices ⟨3043779282,1552694167,-4572197481,1390858616,1034454662,-992803314,-1374491190,170018314,323669303,657364105,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE32x0x60⟩⟩
 norm_num[Line53.total,Line53.offset] at rate12
 have rate13:=prices ⟨49418186956,29640489420,-29692604089,15451326300,9270795820,-4918366499,-14215220104,0,3708318289,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE32x1x60⟩⟩
 norm_num[Line53.total,Line53.offset] at rate13
 have rate14:=prices ⟨3841928214,2115855192,-2345176817,1166506008,786092945,-990726757,-1115400716,246281655,278202680,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE32x2x60⟩⟩
 norm_num[Line53.total,Line53.offset] at rate14
 have rate15:=prices ⟨194682818,92332689,-100466933,50738830,30443528,-48709034,-46679539,0,12177321,37558602,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stE32gap0x64⟩⟩
 norm_num[Line53.total,Line53.offset] at rate15
 have rate16:=prices ⟨157439337,28708200,-185136344,60427665,39249377,-99676442,-56097491,9602809,12518540,87817156,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stableE32_0_63⟩⟩
 norm_num[Line53.total,Line53.offset] at rate16
 have rate17:=prices ⟨319817940,159896971,-247709093,65171688,58683459,-20439507,-70872284,10614011,17503286,50,0,150000500,257874,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stableE32_1_63⟩⟩
 norm_num[Line53.total,Line53.offset] at rate17
 constructor
 ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
  ·linarith only[band.cc,band.cap,b.p11,rate3,b.p17,b.p13,b.r0,rate11,b.n3,gate.cross15,b.p16,gate.crossFour68,mn,b.p9,w2x0,b.r2]
  ·linarith only[band.cc,gate.crossFour68,b.n3,gate.short41b,b.n1,b.p13,b.r3,b.p17,b.n0,mn,b.p16,b.r0,b.p11,rate9,w2x0,band.cap,b.p9]
  ·linarith only[band.cc,w2x0,b.p11,gate.cross15,b.p17,b.p13,b.r0,rate11,b.n3,rate12,b.p16,rate16,mn,b.p9,rate5,b.r2]
 ·rcases cut_disjunction base.row with w0x0|⟨w0x0,w0x1,w0x2⟩
  ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,band.cap,w0x0,b.n1,b.p17,b.p13,rate11,b.n0,w6x0,b.p16,b.p11,b.p15,rate4,mn,b.p9,b.p10,gate.crossFour68]
    ·linarith only[w2x0,w6x0]
    ·linarith only[band.cc,w6x0,b.n1,rate11,b.p13,w6x2,rate4,w6x1,b.p16,b.n0,b.p15,w0x0,b.p17,b.p9,b.p10,gate.crossFour68,b.p11]
    ·linarith only[w6x0,band.cap,b.p15,rate11,b.p13,w6x2,rate4,w6x1,b.p16,b.n0,b.n1,w0x0,b.p17,b.p9,b.p10,gate.crossFour68,b.p11]
    ·linarith only[band.cc,w2x0,w0x0,b.n1,b.p17,b.p13,rate11,b.n0,w6x0,b.p16,b.p11,b.p15,rate4,mn,b.p9,b.p10,gate.crossFour68]
   ·linarith only[band.cc,mn,b.r3,b.n1,b.p9,b.p17,gate.short41b,b.n0,b.p16,b.r0,b.n3,rate9,w2x0,band.cap,gate.crossFour68,b.p13,b.p11]
   ·linarith only[band.cc,w2x0,w0x0,b.n1,b.p17,b.p13,rate11,b.p16,b.p11,b.p15,rate4,mn,rate16,b.p9,b.p10,gate.crossFour68,rate1]
  ·unfold terminalSmall.Predicate33 at w0x0
   unfold terminalSmall.Predicate35 at w0x1
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,b.p11,b.n1,b.p13,w0x0,gate.crossFour68,b.p12,b.r0,b.p16,w6x0,band.cap,w0x2,rate11,mn,rate4,b.n0,b.p9]
    ·linarith only[w2x0,w6x0]
    ·linarith only[band.cc,b.p11,b.n0,b.n1,rate4,w0x0,b.p13,b.r0,w6x0,b.p16,rate11,w6x2,w0x2,gate.crossFour68,w6x1,b.p9,b.p12]
    ·linarith only[w6x2,b.p11,b.p12,b.p13,w0x0,b.n1,b.n0,rate11,b.r0,w6x1,b.p16,w6x0,band.cap,w0x2,gate.crossFour68,rate4,b.p9]
    ·linarith only[b.p12,b.p11,b.n1,band.cc,w0x0,b.n0,gate.crossFour68,b.r0,b.p13,b.p16,rate4,w6x0,w0x2,rate11,mn,w2x0,b.p9]
   ·linarith only[band.cc,b.p11,b.n0,gate.short41b,w2x0,w0x2,b.p10,b.p9,b.p16,b.n1,b.p15,rate9,b.r0,gate.crossFour68,band.cap,b.n3,b.p17,b.r2]
   ·linarith only[band.cc,b.p11,b.n1,w0x2,rate11,w2x0,w0x1,b.p17,b.p16,mn,b.p9,w0x0,rate1,rate16,gate.crossFour68,b.r2,rate4]
 ·rcases cut_disjunction base.row with w0x0|⟨w0x0,w0x1,w0x2⟩
  ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,band.cap,w0x0,fan72,b.p17,b.p13,b.n0,b.n3,w6x0,b.p16,b.p11,b.p15,rate2,mn,b.p9,b.p10,rate5]
    ·linarith only[w2x0,w6x0]
    ·linarith only[band.cc,w6x0,fan72,b.n0,b.p13,w6x2,rate2,w6x1,b.p16,b.n3,b.p15,w0x0,b.p17,b.p9,b.p10,rate5,b.p11]
    ·linarith only[w6x0,band.cap,b.p15,b.n0,b.p13,w6x2,rate2,w6x1,b.p16,b.n3,fan72,w0x0,b.p17,b.p9,b.p10,rate5,b.p11]
    ·linarith only[band.cc,band.cap,w0x0,fan72,b.p17,b.p13,b.n0,b.n3,w6x0,b.p16,b.p11,b.p15,rate2,mn,b.p9,b.p10,rate5]
   ·linarith only[band.cc,mn,b.r3,b.n1,b.p9,b.p17,gate.short41b,b.n0,b.p16,b.r0,b.n3,rate9,w2x0,band.cap,gate.crossFour68,b.p13,b.p11]
   ·linarith only[band.cc,w2x0,w0x0,fan72,b.p17,b.p13,b.n0,b.n3,b.p14,b.p16,b.p11,b.p15,rate2,mn,b.p9,b.p10,rate5]
  ·unfold terminalSmall.Predicate33 at w0x0
   unfold terminalSmall.Predicate35 at w0x1
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,b.p11,b.n3,fan72,b.p13,w0x0,rate5,b.p12,b.r0,b.p16,w6x0,band.cap,w0x2,mn,rate2,b.n0,b.p9]
    ·linarith only[w2x0,w6x0]
    ·linarith only[band.cc,b.p11,b.n0,fan72,rate2,w0x0,b.p13,b.r0,b.n3,w6x0,b.p16,w6x2,w0x2,rate5,w6x1,b.p9,b.p12]
    ·linarith only[w6x2,b.p11,b.p12,b.p13,w0x0,fan72,b.n0,b.r0,w6x1,b.p16,w6x0,band.cap,w0x2,rate5,rate2,b.n3,b.p9]
    ·linarith only[b.p12,b.p11,b.n3,fan72,band.cc,w0x0,rate5,b.r0,b.p13,b.p16,rate2,w6x0,w0x2,b.n0,mn,band.cap,b.p9]
   ·linarith only[band.cc,b.p11,b.n0,gate.short41b,w2x0,w0x2,b.p10,b.p9,b.p16,b.n1,b.p15,rate9,b.r0,gate.crossFour68,band.cap,b.n3,b.p17,b.r2]
   ·linarith only[band.cc,b.p11,b.n3,b.p14,w0x2,b.n0,w2x0,w0x1,b.p17,b.p16,mn,b.p9,w0x0,fan72,rate5,b.r2,rate2]
 ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
  ·linarith only[band.cc,band.cap,b.p11,rate17,b.p17,b.p13,b.r0,rate11,b.p16,gate.cross15,gate.crossFour68,mn,b.p9,w2x0,b.r2,rate12]
  ·linarith only[band.cc,gate.crossFour68,b.n3,gate.short41b,b.n1,b.p13,b.r3,b.p17,b.n0,mn,b.p16,b.r0,b.p11,rate9,w2x0,band.cap,b.p9]
  ·linarith only[band.cc,w2x0,b.p11,gate.crossFour68,b.p17,b.p13,b.r0,rate11,b.p16,b.n1,mn,rate16,b.p9,gate.cross15,b.r2,rate12]
 ·linarith only[band.cc,band.cap,b.p11,fan72,b.p17,b.p13,b.r0,rate9,rate4,b.p16,gate.crossFour68,mn,b.p9,b.n1,b.r2,b.n0]
 ·rcases cut_disjunction base.row with w0x0|⟨w0x0,w0x1,w0x2⟩
  ·rcases band.medium68 rfl with w4x0|w4x0|⟨w4x0,w4x1,w4x2⟩
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,band.cap,w0x0,fan72,b.p17,b.p13,b.n3,b.n0,w6x0,b.p16,b.p11,b.p15,rate2,mn,b.p9,b.p10,rate5]
    ·linarith only[w6x0,w4x0]
    ·linarith only[band.cc,w6x0,fan72,b.n3,b.p13,w6x2,rate2,w6x1,b.p16,b.n0,b.p15,w0x0,b.p17,b.p9,b.p10,rate5,b.p11]
    ·linarith only[w6x0,band.cap,b.p15,b.n3,b.p13,w6x2,rate2,w6x1,b.p16,b.n0,fan72,w0x0,b.p17,b.p9,b.p10,rate5,b.p11]
    ·linarith only[band.cc,band.cap,w0x0,fan72,b.p17,b.p13,b.n3,b.n0,w6x0,b.p16,b.p11,b.p15,rate2,mn,b.p9,b.p10,rate5]
   ·rcases band.band66 rfl with w5x0|w5x0|⟨w5x0,w5x1⟩
    ·linarith only[w5x0,w4x0]
    ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
     ·linarith only[w2x0,w5x0]
     ·linarith only[band.cc,mn,b.r3,b.n1,b.p9,b.p17,gate.short41b,b.n0,b.p16,b.r0,b.n3,rate9,w2x0,band.cap,gate.crossFour68,b.p13,b.p11]
     ·linarith only[band.cc,fan72,b.p13,b.p11,w2x0,w5x0,b.p9,b.p16,rate5,w0x0,b.p17,rate2,mn,b.p10,b.n0,b.n3,b.p15]
    ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
     ·linarith only[w6x0,w4x0]
     ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·linarith only[w2x0,w6x0]
      ·linarith only[band.cc,w5x1,gate.crossFour68,b.p13,gate.short41b,b.p17,b.r3,rate9,b.p16,b.n0,b.n1,w2x0,mn,b.p9,rate10,b.p11,b.r0]
      ·linarith only[band.cc,fan72,b.p13,b.p11,w2x0,w6x0,b.p9,b.p16,rate5,w0x0,b.p17,rate2,mn,b.p10,b.n0,b.n3,b.p15]
     ·linarith only[w4x0,w6x0]
     ·linarith only[w6x0,w4x0]
     ·linarith only[band.cc,b.p9,fan72,b.p13,w6x0,w4x0,rate5,b.p16,w0x0,b.p17,b.p11,rate2,mn,b.p10,b.n0,b.n3,b.p15]
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[w4x0,w6x0]
    ·linarith only[w4x1,w6x0]
    ·linarith only[w6x0,w4x0]
    ·linarith only[w6x0,w4x0]
    ·linarith only[band.cc,w6x0,b.n3,fan72,w0x0,mn,b.n0,b.p13,rate2,b.r0,b.p9,b.p16,b.p11,b.p17,w4x0,rate5]
  ·unfold terminalSmall.Predicate33 at w0x0
   unfold terminalSmall.Predicate35 at w0x1
   rcases band.medium68 rfl with w4x0|w4x0|⟨w4x0,w4x1,w4x2⟩
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,b.p11,b.n0,fan72,b.p13,w0x0,b.n3,rate5,b.p12,b.r0,b.p16,w6x0,band.cap,w0x2,mn,rate2,b.p9]
    ·linarith only[w4x0,w6x0]
    ·linarith only[band.cc,b.p11,b.n0,fan72,rate2,w0x0,b.p13,b.r0,w6x0,b.p16,b.n3,w6x2,w0x2,rate5,w6x1,b.p9,b.p12]
    ·linarith only[w6x2,b.p11,b.n3,b.p12,b.p13,w0x0,fan72,b.n0,b.r0,w6x1,b.p16,w6x0,band.cap,w0x2,rate5,rate2,b.p9]
    ·linarith only[band.cc,b.n3,fan72,b.n0,w0x0,w0x2,w0x1,b.p17,b.p16,w6x0,band.cap,b.p11,b.r2,mn,rate5,b.p9,rate2]
   ·rcases band.band66 rfl with w5x0|w5x0|⟨w5x0,w5x1⟩
    ·linarith only[w5x0,w4x0]
    ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
     ·linarith only[w2x0,w5x0]
     ·linarith only[band.cc,b.p11,b.n0,gate.short41b,w2x0,w0x2,b.p10,b.p9,b.p16,b.n1,b.p15,rate9,b.r0,gate.crossFour68,band.cap,b.n3,b.p17,b.r2]
     ·linarith only[b.p12,b.p11,w5x0,b.p13,w0x0,rate2,b.n0,b.p9,rate5,b.p16,b.r0,w0x2,w2x0,mn,fan72,b.n3,band.cc]
    ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
     ·linarith only[w4x0,w6x0]
     ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·linarith only[w6x0,w2x0]
      ·linarith only[band.cc,b.p11,b.r2,gate.crossFour68,b.n1,rate10,rate9,b.n0,b.p9,b.p16,b.p15,w0x2,b.r0,w5x1,b.p10,gate.short41b,w2x0,b.p17]
      ·linarith only[b.p12,b.p11,w6x0,b.p13,w0x0,rate2,b.n0,b.p9,rate5,b.p16,b.r0,w0x2,w2x0,mn,fan72,b.n3,band.cc]
     ·linarith only[w6x0,w4x0]
     ·linarith only[w4x0,w6x0]
     ·linarith only[b.p12,b.p11,w4x0,b.p13,w0x0,rate2,b.n0,b.p9,rate5,b.p16,b.r0,w0x2,w6x0,mn,fan72,b.n3,band.cc]
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[w4x0,w6x0]
    ·linarith only[w6x0,w4x1]
    ·linarith only[w6x0,w4x0]
    ·linarith only[w6x0,w4x0]
    ·linarith only[band.cc,b.p11,b.p12,b.p13,w0x0,b.p9,b.n0,w4x0,rate2,b.p16,b.r0,w6x0,w0x2,b.n3,mn,rate5,fan72]
 ·rcases cut_disjunction base.row with w0x0|⟨w0x0,w0x1,w0x2⟩
  ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,band.cap,w0x0,fan72,b.p17,b.p13,rate11,b.n0,w6x0,b.p16,b.p11,b.p15,rate2,mn,b.p9,b.p10,rate5]
    ·linarith only[w2x0,w6x0]
    ·linarith only[band.cc,w6x0,fan72,rate11,b.p13,w6x2,rate2,w6x1,b.p16,b.n0,b.p15,w0x0,b.p17,b.p9,b.p10,rate5,b.p11]
    ·linarith only[w6x0,band.cap,b.p15,rate11,b.p13,w6x2,rate2,w6x1,b.p16,b.n0,fan72,w0x0,b.p17,b.p9,b.p10,rate5,b.p11]
    ·linarith only[band.cc,band.cap,w0x0,fan72,b.p17,b.p13,rate11,b.n0,w6x0,b.p16,b.p11,b.p15,rate2,mn,b.p9,b.p10,rate5]
   ·linarith only[band.cc,mn,b.r3,b.n1,b.p9,b.p17,gate.short41b,b.n0,b.p16,b.r0,b.n3,rate9,w2x0,band.cap,gate.crossFour68,b.p13,b.p11]
   ·linarith only[band.cc,w2x0,w0x0,fan72,b.p17,b.p13,rate11,b.n0,b.p14,b.p16,b.p11,b.p15,rate2,mn,b.p9,b.p10,rate5]
  ·unfold terminalSmall.Predicate33 at w0x0
   unfold terminalSmall.Predicate35 at w0x1
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,b.p11,fan72,b.p13,w0x0,rate5,b.p12,b.r0,b.p16,w6x0,band.cap,w0x2,rate11,mn,rate2,b.n0,b.p9]
    ·linarith only[w2x0,w6x0]
    ·linarith only[band.cc,b.p11,b.n0,fan72,rate2,w0x0,b.p13,b.r0,w6x0,b.p16,rate11,w6x2,w0x2,rate5,w6x1,b.p9,b.p12]
    ·linarith only[w6x2,b.p11,b.p12,b.p13,w0x0,fan72,b.n0,rate11,b.r0,w6x1,b.p16,w6x0,band.cap,w0x2,rate5,rate2,b.p9]
    ·linarith only[b.p12,b.p11,fan72,band.cc,w0x0,b.n0,rate5,b.r0,b.p13,b.p16,rate2,w6x0,w0x2,rate11,mn,band.cap,b.p9]
   ·linarith only[band.cc,b.p11,b.n0,gate.short41b,w2x0,w0x2,b.p10,b.p9,b.p16,b.n1,b.p15,rate9,b.r0,gate.crossFour68,band.cap,b.n3,b.p17,b.r2]
   ·linarith only[band.cc,b.p11,b.p14,b.n0,w0x2,rate11,w2x0,w0x1,b.p17,b.p16,mn,b.p9,w0x0,fan72,rate5,b.r2,rate2]
 ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
  ·linarith only[band.cc,band.cap,b.p11,rate3,b.p17,b.p13,b.r0,rate11,b.p16,b.n3,gate.short41b,mn,gate.cross15,b.p9,w2x0,b.r2]
  ·linarith only[band.cc,gate.crossFour68,b.n3,gate.short41b,b.n1,b.p13,b.r3,b.p17,b.n0,mn,b.p16,b.r0,b.p11,rate9,w2x0,band.cap,b.p9]
  ·linarith only[band.cc,w2x0,b.r2,rate16,b.p17,b.p13,b.r0,rate11,b.p16,b.p11,gate.short41b,mn,gate.cross15,b.p9,rate1,b.n0]
 ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
  ·linarith only[band.cc,band.cap,rate10,b.p17,b.p13,b.r3,b.p14,b.p16,b.n1,rate7,rate17,b.p9,w2x0,gate.crossFour68,b.n0]
  ·linarith only[band.cc,gate.crossFour68,b.n3,gate.short41b,b.n1,b.p13,b.r3,b.p17,b.n0,mn,b.p16,b.r0,b.p11,rate9,w2x0,band.cap,b.p9]
  ·linarith only[band.cc,w2x0,b.p17,b.p13,b.r3,rate11,rate7,b.p16,b.n3,b.n1,gate.crossFour68,b.p14,b.p9,rate10,b.n0]
 ·rcases cut_disjunction base.row with w0x0|⟨w0x0,w0x1,w0x2⟩
  ·linarith only[band.cc,rate16,w0x0,rate14,b.p17,b.p13,b.n3,b.p16,b.p11,band.cap,rate9,mn,gate.cross15,b.p9,b.n0,gate.short41b]
  ·unfold terminalSmall.Predicate33 at w0x0
   unfold terminalSmall.Predicate35 at w0x1
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
    ·linarith only[band.cc,gate.crossFour68,b.n3,rate10,b.r2,rate5,gate.short41b,b.p17,b.p16,w6x0,band.cap,w0x2,rate11,b.p14,b.p9]
    ·linarith only[w2x0,w6x0]
    ·linarith only[band.cc,gate.crossFour68,rate5,rate10,b.r2,b.p17,b.n3,w6x0,b.p16,rate11,w6x2,w0x2,gate.short41b,b.p14,b.p9]
    ·linarith only[w6x2,gate.crossFour68,b.r2,rate5,rate10,rate11,b.p17,w6x1,b.p16,w6x0,band.cap,w0x2,gate.short41b,b.n3,b.p9]
    ·linarith only[b.p12,gate.crossFour68,b.n3,rate5,band.cc,b.p13,b.n1,b.p17,b.p16,w0x0,rate10,w6x0,w0x2,rate11,b.p14,gate.short41b,b.p9]
   ·linarith only[band.cc,b.p11,b.n0,gate.short41b,w2x0,w0x2,b.p10,b.p9,b.p16,b.n1,b.p15,rate9,b.r0,gate.crossFour68,band.cap,b.n3,b.p17,b.r2]
   ·linarith only[band.cc,gate.short41b,b.p14,b.n3,w0x2,w2x0,rate5,b.p17,b.p16,gate.crossFour68,b.p9,rate11,b.n1,b.r2,rate10]
 ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
  ·rcases station32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
   ·linarith only[band.cc,band.cap,b.p17,b.p11,b.r0,rate11,b.n1,w6x0,b.p16,b.p15,gate.short41b,mn,b.p9,b.p10,gate.cross15,b.n0]
   ·linarith only[w2x0,w6x0]
   ·linarith only[band.cc,w6x0,b.n0,rate11,w6x2,w6x1,b.p16,b.p11,b.r0,b.p15,b.p17,gate.short41b,b.p9,b.p10,b.n1,gate.cross15]
   ·linarith only[w6x0,gate.cross15,b.n0,rate11,w6x2,w6x1,b.p16,b.p11,b.r0,b.p15,b.p17,gate.short41b,b.p9,b.p10,band.cap,b.n1]
   ·linarith only[band.cc,w2x0,b.p17,b.p11,rate11,w6x0,mn,b.p16,b.p15,b.n1,gate.short41b,b.r0,b.p9,b.p10,gate.cross15,b.n0]
  ·linarith only[band.cc,gate.crossFour68,b.n3,gate.short41b,b.n1,b.p13,b.r3,b.p17,b.n0,mn,b.p16,b.r0,b.p11,rate9,w2x0,band.cap,b.p9]
  ·linarith only[band.cc,w2x0,b.p17,b.p11,rate11,mn,rate1,b.p16,b.p15,b.n1,gate.short41b,b.r0,b.p9,b.p10,gate.cross15,b.n0]
 ·rcases band.layer32 rfl with w2x0|w2x0|w2x0
  ·right;linarith only[band.cc,band.cap,b.p11,w2x0,b.p17,b.p13,b.r3,fan72,rate4,b.p16,rate13,b.p14,b.p9,b.n0,b.r2,rate0]
  ·left;linarith only[band.cc,gate.crossFour68,b.n3,gate.short41b,b.n1,b.p13,b.r3,b.p17,b.n0,mn,b.p16,b.r0,b.p11,rate9,w2x0,band.cap,b.p9]
  ·right;linarith only[band.cc,w2x0,b.p11,rate6,b.p17,b.p13,b.r3,rate15,rate8,b.p16,b.n1,mn,b.p9,fan72,b.r2,b.n0]

theorem fitE64x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have rate0:=prices ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,SpanE64new69⟩⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨500000450,425886913,-499999900,209661696,157816877,-115074121,-210776955,7301185,54075937,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,capE64spreadx65⟩⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨22415780,6206914,-25238053,7206393,5413234,-12619027,-7198870,892993,1778479,10823149,0,5000000000,206,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,certJoin70E64u773⟩⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,certJoin70E64u774⟩⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨150000450,73684039,-115214938,51971588,34700569,-11021748,-49342681,-3122418,12013805,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,certJoin70E64u776cv⟩⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨150000450,150000350,-149999900,74650387,57439716,-132089502,-75349813,8955224,17770572,50,0,5000000000,559751,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,certJoin70E64u784hi⟩⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨61962718944,19614952401,-29606339524,8499291166,6303900596,-6118975281,-8562011526,2258112930,2230349347,10,0,-3387169375,60333975,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,joined71x1045h64⟩⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,peakE64denx66⟩⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,peakE64gapx66⟩⟩
 norm_num[Line53.total,Line53.offset] at rate8
 have rate9:=prices ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE64rangex66⟩⟩
 norm_num[Line53.total,Line53.offset] at rate9
 have rate10:=prices ⟨1008817,350,-1793259,484840,412390,3466807,-523727,370137,150826,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,priceE64areai0b0x68⟩⟩
 norm_num[Line53.total,Line53.offset] at rate10
 have rate11:=prices ⟨1005517523,676406247,-717060416,356120739,240905212,-95763555,-339661358,-22444583,82296805,0,0,5000000000,20,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE64x1x60⟩⟩
 norm_num[Line53.total,Line53.offset] at rate11
 have rate12:=prices ⟨32402856,16200099,-25212982,7176745,5430346,-1874773,-7284340,1178919,1961709,50,0,5000000000,370,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stE64high0x64⟩⟩
 norm_num[Line53.total,Line53.offset] at rate12
 have rate13:=prices ⟨113790800,6885905,-101354266,47186337,35590650,-82776387,-47007739,7974662,10863401,71238824,0,150000500,251137,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stableE64_0_63⟩⟩
 norm_num[Line53.total,Line53.offset] at rate13
 have rate14:=prices ⟨2353081449,1076425475,-1210371682,564016062,424499012,-988514474,-567149259,95233252,145784044,540642560,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stableE64_1_63⟩⟩
 norm_num[Line53.total,Line53.offset] at rate14
 constructor
 ·linarith only[band.cc,gate.cross15,b.p11,rate10,band.cap,b.p9,b.r2,b.r0,gate.crossFour68,b.p16,b.n3,rate13,b.p17,rate1,b.p13,mn]
 ·linarith only[band.cc,mn,b.n1,b.p11,band.cap,gate.cross15,b.r2,b.r0,gate.short41b,b.p16,b.p9,rate0,b.p17,rate6,rate12,b.p13]
 ·linarith only[band.cc,b.r0,b.p11,rate7,band.cap,b.p9,b.r2,fan72,mn,b.p16,b.n3,rate11,b.p17,rate4,b.p13,b.p14]
 ·linarith only[band.cc,gate.short41b,b.p9,b.r2,rate10,band.cap,b.p11,b.p13,b.r0,rate13,b.p16,rate2,gate.cross15,b.p17,rate5,mn]
 ·linarith only[band.cc,rate9,b.p11,rate3,band.cap,b.r1,b.r2,b.r0,fan72,b.p16,mn,rate4,b.p17,gate.crossFour68,b.p13,rate5]
 ·linarith only[band.cc,b.r0,b.p11,rate7,band.cap,b.p9,b.r2,fan72,mn,b.p16,rate8,b.n0,b.p17,rate4,b.p13,rate5]
 ·linarith only[band.cc,b.r0,b.p11,rate7,band.cap,b.r1,b.r2,fan72,mn,b.p16,b.n3,b.n0,b.p17,rate4,b.p13,rate5]
 ·linarith only[band.cc,mn,b.p9,b.r2,rate5,band.cap,b.p11,b.p13,b.r0,gate.short41b,b.p16,rate9,rate2,b.p17,rate13,gate.cross15]
 ·linarith only[band.cc,rate2,rate14,band.cap,rate0,gate.crossFour68,b.p9,b.r3,b.n3,b.p16,b.n0,b.p17,rate1,b.p13,b.p14]
 ·linarith only[band.cc,rate2,rate5,band.cap,b.p9,gate.crossFour68,b.n0,b.r3,b.p16,b.n3,gate.short41b,b.p17,rate14,b.p13,b.p14]
 ·linarith only[band.cc,mn,b.p9,gate.cross15,band.cap,b.p11,b.p15,b.r0,gate.crossFour68,b.p16,gate.short41b,b.n0,b.p17,rate6,rate5,b.p10]
 ·rcases band.sharp64 rfl with w2x0|w2x0|w2x0
  ·right;linarith only[band.cc,fan72,b.n1,b.p11,w2x0,band.cap,b.p9,b.r2,b.r3,b.p16,rate8,b.n0,b.p17,rate3,b.p13,b.p14]
  ·left;linarith only[band.cc,b.p9,rate5,b.p13,b.p17,b.r0,b.n0,gate.crossFour68,gate.short63,b.p16,band.cap,b.n1,w2x0,b.p11,rate6,mn,b.r3]
  ·right;linarith only[rate11,b.p17,w2x0,b.r3,rate5,fan72,b.p13,b.n1,b.p16,b.p14,b.r2,b.p9,b.p11,rate3,band.cc,b.n3]

theorem fitE128x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine (by decide)
 have rate0:=prices ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,joined71x887h128⟩⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨3860824311,826056153,-932453802,538075988,360058634,-898118622,-517763914,160536862,137409205,2117315968,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,joined71x896h128⟩⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,joined71x898h128⟩⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE128rangex66⟩⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE128spread1x66⟩⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,priceE128denx67⟩⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,priceE128spreadx67⟩⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE128x0x60 (P:=128) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE128x1x60 (P:=128) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate8
 have rate9:=prices ⟨120618320,10299356,-104591076,50107067,35313432,-11408862,-48691922,8229337,11794156,50,0,20000000500,113243,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stableE128_0_63⟩⟩
 norm_num[Line53.total,Line53.offset] at rate9
 have rate10:=prices ⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stableE128_1_63⟩⟩
 norm_num[Line53.total,Line53.offset] at rate10
 have rate11:=prices ⟨2278871317,1039323764,-1175189937,543944485,415837544,-959781429,-547214650,92465117,134647870,515896669,0,20000000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stableE128_2_63⟩⟩
 norm_num[Line53.total,Line53.offset] at rate11
 constructor
 ·linarith only[band.cc,b.p17,b.r2,b.p13,gate.cross15,gate.crossFour68,rate9,mn,b.r0,b.n3,b.p11,b.p16,b.p9,rate7,rate3,fine]
 ·linarith only[band.cc,band.cap,b.p17,b.r2,rate5,b.p13,fine,rate10,gate.short63,gate.cross15,mn,b.r0,b.p11,b.p16,b.p9,rate3]
 ·linarith only[band.cc,fine,b.p17,b.r2,b.p13,rate0,fan72,mn,b.r0,b.n3,b.p11,b.p16,b.r1,b.n1,rate5,rate8]
 ·linarith only[band.cc,band.cap,b.p17,b.r2,gate.cross15,b.p13,fine,rate10,mn,b.r0,gate.short63,b.p11,b.p16,b.p9,rate3,b.n0]
 ·linarith only[band.cc,fine,b.p17,b.r2,rate5,b.p13,gate.crossFour68,fan72,mn,b.r0,b.p11,b.p16,b.r1,rate3,b.n0,rate7]
 ·linarith only[band.cc,fine,b.p17,b.r2,b.p13,rate0,fan72,mn,b.r0,b.n3,b.p11,b.p16,b.r1,b.n1,b.n0,rate8]
 ·linarith only[band.cc,rate4,b.p17,b.r2,b.p13,rate0,fan72,mn,b.r0,b.n3,b.p11,b.p16,b.r1,rate3,rate5,fine]
 ·linarith only[band.cc,rate7,b.p17,gate.cross15,b.p13,fine,rate9,b.r0,mn,b.p11,rate3,b.r2,b.p16,b.p9,b.n0,gate.short41b]
 ·rcases band.over128 (by unfold Levels53;omega) (by decide) with w6x0|w6x0
  ·linarith only[band.cc,w6x0,b.p17,gate.crossFour68,rate10,b.p13,rate2,rate3,b.p14,b.r3,b.p16,b.p9,band.cap,b.n0,rate6]
  ·linarith only[band.cc,rate11,b.p16,w6x0,b.r3,fine,b.p17,rate10,rate7,b.n0,b.p13,b.p9,rate4,gate.crossFour68,b.p14]
 ·rcases station128x72 band with ⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5,w5x6⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩
  ·linarith only[w5x3,w5x1,b.p17,rate10,rate1,b.p9,rate6,b.p16,gate.crossFour68,rate3,b.p13,mn,gate.short41b,b.r3,b.p14]
  ·linarith only[w5x3,rate3,b.p17,w5x4,b.p9,rate6,b.p16,gate.crossFour68,rate10,rate1,b.p13,w5x0,gate.short41b,b.r3,b.p14]
  ·linarith only[band.cc,b.p17,rate10,w5x4,b.p9,rate6,b.p16,gate.crossFour68,rate2,rate1,b.p13,w5x2,gate.short41b,b.r3,b.p14]
  ·linarith only[band.cc,b.n1,b.p17,b.n0,b.p16,w5x5,b.p9,b.p13,rate10,gate.crossFour68,gate.short41b,rate2,w5x3,b.r3,b.p14]
  ·linarith only[band.cc,b.n1,rate2,b.p17,b.n0,b.p16,w5x5,b.p9,b.p13,rate10,gate.crossFour68,gate.short41b,w5x3,b.r3,b.p14]
  ·linarith only[band.cc,b.n1,rate2,b.p17,b.n0,b.p16,w5x5,b.p9,b.p13,rate10,gate.crossFour68,gate.short41b,w5x3,b.r3,b.p14]
  ·linarith only[band.cc,b.n1,rate2,b.p17,b.n0,b.p16,w5x5,b.p9,b.p13,rate10,gate.crossFour68,gate.short41b,w5x3,b.r3,b.p14]
  ·linarith only[band.cc,rate2,b.p17,b.n1,b.n0,w5x6,b.p9,b.p13,rate10,w5x3,gate.short41b,b.p16,gate.crossFour68,b.r3,b.p14]
  ·linarith only[band.cc,b.n0,b.p17,w5x0,gate.crossFour68,b.p9,w5x1,b.p13,rate10,rate2,gate.short41b,b.p16,b.n1,b.r3,b.p14]
  ·linarith only[band.cc,b.n0,b.p17,w5x0,gate.crossFour68,b.p9,w5x1,b.p13,rate10,rate2,gate.short41b,b.p16,b.n1,b.r3,b.p14]
  ·linarith only[band.cc,fine,rate7,b.p16,rate11,b.r3,gate.crossFour68,b.p17,b.n3,rate4,b.p13,b.p9,gate.short41b,w5x1,b.p14]
 ·linarith only[band.cc,band.cap,b.p17,fine,rate10,b.r0,b.n1,mn,b.p11,gate.cross15,b.p15,b.p16,b.p9,b.p10,gate.short63,b.n0]
 ·right;linarith only[band.cc,rate8,b.p17,b.r2,rate5,b.p13,rate0,fan72,b.p14,b.r3,b.p11,b.p16,b.p9,rate4,b.n0,fine]

theorem fitE256x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine256 (by decide)
 have rate0:=prices ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,certE256fresh644 (P:=256) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,joined71x887h256⟩⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,joined71x898h256⟩⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE256spread0x66 (P:=256) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE256spread1x66 (P:=256) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,priceE256gapx67 (P:=256) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE128x0x60 (P:=256) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE128x1x60 (P:=256) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stE256high0x64 (P:=256) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate8
 have rate9:=prices ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stE256range0x64 (P:=256) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate9
 constructor
 ·linarith only[band.cc,gate.cross15,b.r0,rate0,b.p16,b.p17,b.p13,b.p11,b.n0,b.n3,gate.crossFour68,b.p9,mn,rate6,b.r2,fine]
 ·linarith only[band.cc,fine,b.r0,b.n0,b.p16,b.p17,b.p13,b.p11,gate.cross22,rate8,rate6,b.p9,gate.cross15,mn,b.r2,b.n1]
 ·linarith only[band.cc,band.cap,b.r0,rate5,b.p14,b.p16,b.p17,b.p13,b.p11,b.n3,rate1,b.r1,fan72,mn,rate0,rate7]
 ·linarith only[band.cc,fine,b.r0,rate0,rate6,b.p16,b.p17,b.p13,b.p11,rate8,gate.crossFour68,b.p9,gate.cross15,mn,b.r2,rate9]
 ·linarith only[band.cc,band.cap,b.r0,b.n1,b.p14,b.p16,b.p17,b.p13,b.p11,mn,rate9,b.p9,gate.crossFour68,b.n0,b.r2,rate5]
 ·linarith only[band.cc,band.cap,b.r0,rate5,b.p14,b.p16,b.p17,b.p13,b.p11,b.n3,rate1,b.r1,fan72,mn,rate0,rate7]
 ·linarith only[band.cc,fine,b.r0,fan72,rate5,b.p16,b.p17,b.p13,b.p11,b.n3,rate1,b.r1,mn,gate.cross3,b.r2,rate9]
 ·linarith only[rate6,b.r0,band.cc,b.p16,b.p17,b.p13,b.p11,gate.cross15,rate9,fine,b.n0,mn,b.p9,gate.short41b,b.r2,rate0]
 ·rcases band.p256 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
  ·linarith only[w2x3,w2x1,b.r3,rate5,b.p14,b.p17,b.n0,b.p16,b.n3,b.n1,rate2,b.p9,b.p13,w2x0,gate.crossFour68]
  ·linarith only[w2x3,w2x1,b.r3,rate5,b.p14,b.p17,b.n0,b.p16,b.n3,b.n1,rate2,b.p9,b.p13,w2x0,gate.crossFour68]
  ·linarith only[band.cc,w2x1,b.r3,rate5,b.p14,b.p17,b.n0,b.p16,b.n3,b.n1,b.p9,rate2,gate.crossFour68,w2x0,b.p13]
  ·linarith only[band.cc,w2x2,b.r3,rate5,b.p14,b.p17,b.n0,b.p16,b.n3,b.n1,b.p9,rate2,gate.crossFour68,w2x0,b.p13]
  ·linarith only[band.cc,w2x2,b.r3,b.n1,b.p14,b.p17,b.n0,b.p16,b.n3,gate.crossFour68,b.p9,rate2,rate5,w2x0,b.p13]
  ·linarith only[band.cc,w2x2,rate4,b.n1,b.p14,b.r3,b.p17,b.p9,b.p16,rate3,b.n0,rate2,gate.crossFour68,w2x0,b.p13]
  ·linarith only[band.cc,fine,w2x0,b.p14,b.r3,b.p17,b.p13,b.p9,b.p16,rate3,rate2,rate4,b.n0,gate.crossFour68,b.n1]
 ·rcases band.p256 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
  ·linarith only[w2x3,w2x1,b.r3,b.p14,b.p17,b.n0,b.p16,rate3,b.n1,rate2,b.p9,b.p13,gate.short41b,w2x0,gate.crossFour68]
  ·linarith only[w2x3,w2x1,b.r3,b.n0,b.p14,b.p17,b.p16,b.n1,rate3,gate.short41b,rate2,b.p9,b.p13,w2x0,gate.crossFour68]
  ·linarith only[band.cc,w2x1,b.r3,rate2,b.p14,b.p17,b.p16,rate3,b.n0,gate.short41b,b.p9,b.n1,gate.crossFour68,w2x0,b.p13]
  ·linarith only[band.cc,w2x2,b.r3,rate2,b.p14,b.p17,b.p16,rate3,b.n0,gate.short41b,b.p9,b.n1,gate.crossFour68,w2x0,b.p13]
  ·linarith only[band.cc,w2x2,b.r3,b.n1,b.p14,b.p17,b.p16,rate3,b.n0,gate.short41b,gate.crossFour68,b.p9,rate2,w2x0,b.p13]
  ·linarith only[band.cc,w2x2,rate2,b.n1,b.p14,b.r3,b.p17,b.p9,b.p16,rate3,gate.short41b,b.n0,gate.crossFour68,w2x0,b.p13]
  ·linarith only[band.cc,w2x0,b.p14,b.r3,b.p17,b.p13,b.p9,b.p16,rate3,rate2,fine,b.n0,b.n1,gate.short41b,gate.crossFour68]
 ·linarith only[gate.cross22,rate6,b.r0,rate8,b.p10,fine,b.p16,b.p15,b.p11,b.p8,band.cc,gate.short63,b.n1,b.p9,mn,b.n0]
 ·right;linarith only[band.cc,rate4,b.r3,fan72,b.p14,b.p16,b.p17,b.p13,b.p11,b.n3,b.n1,b.p9,fine,b.n0,b.r2,rate5]

theorem fitE512x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine512 (by decide)
 have rate0:=prices ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,certE256fresh644 (P:=512) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,joined71x887h512⟩⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨25321343927,10386111458,-12548558846,5189775515,3840401881,-7776271685,-5165731875,349191324,1800000000020,10040791473,0,1800000000020,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,joined71x935h512⟩⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨5301686828,2423341544,-2753706240,1299326419,961183006,-2260502405,-1293607833,166213414,1800000000020,2753736250,0,1800000000020,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,joined71x941h512⟩⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE256spread0x66 (P:=512) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE256spread1x66 (P:=512) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,priceE256gapx67 (P:=512) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE128x0x60 (P:=512) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE128x1x60 (P:=512) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate8
 have rate9:=prices ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stE256high0x64 (P:=512) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate9
 have rate10:=prices ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stE256range0x64 (P:=512) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate10
 constructor
 ·linarith only[band.cc,gate.cross15,b.r0,rate0,rate7,mn,gate.crossFour68,b.p13,b.p11,b.p16,b.n3,b.p17,b.n0,b.p9,b.r2,fine]
 ·linarith only[band.cc,fine,b.r0,rate7,b.n1,b.n0,b.p13,b.p11,b.p16,rate9,b.p17,mn,gate.cross22,b.p9,gate.cross15,b.r2]
 ·linarith only[band.cc,fine,b.r0,rate6,b.p14,fan72,rate1,b.p13,b.p11,b.p16,b.n3,b.p17,b.r1,mn,rate0,rate8]
 ·linarith only[band.cc,fine,b.r0,rate0,rate7,gate.cross15,gate.crossFour68,b.p13,b.p11,b.p16,rate9,b.p17,rate10,b.p9,mn,b.r2]
 ·linarith only[band.cc,fine,b.r0,b.n1,b.p14,gate.crossFour68,rate10,b.p13,b.p11,b.p16,mn,b.p17,b.p9,b.n0,b.r2,rate6]
 ·linarith only[band.cc,fine,b.r0,rate6,b.p14,fan72,rate1,b.p13,b.p11,b.p16,b.n3,b.p17,b.r1,mn,rate0,rate8]
 ·linarith only[band.cc,fine,b.r0,fan72,rate6,mn,rate1,b.p13,b.p11,b.p16,b.n3,b.p17,b.r1,gate.cross3,b.r2,rate10]
 ·linarith only[b.r2,rate7,b.r0,rate0,mn,b.p13,b.p11,b.p16,rate10,b.p17,gate.cross15,fine,b.p9,band.cc,b.n0,gate.short41b]
 ·rcases band.p512 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
  ·linarith only[w2x3,w2x1,b.r3,rate6,b.p14,b.p13,rate4,b.p16,b.n0,b.p17,b.p9,b.n1,rate2,mn,gate.crossFour68]
  ·linarith only[w2x3,w2x1,b.r3,rate6,b.p14,rate2,rate4,b.p16,b.n0,b.p17,b.p9,b.n1,gate.crossFour68,w2x0,b.p13]
  ·linarith only[b.n1,w2x1,b.r3,rate4,b.p14,band.cc,gate.crossFour68,b.n3,b.p16,b.n0,b.p17,b.p9,rate6,w2x0,b.p13]
  ·linarith only[band.cc,fine,rate5,rate4,b.p14,b.r3,b.p16,b.p9,b.n0,b.n3,b.p17,b.n1,gate.crossFour68,w2x0,b.p13]
  ·linarith only[band.cc,fine,w2x0,b.p14,b.n0,b.r3,rate5,b.p13,b.p9,b.p16,b.n3,b.p17,b.n1,rate4,gate.crossFour68]
 ·rcases band.p512 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
  ·linarith only[b.n0,w2x1,b.r3,rate10,b.p14,b.p13,rate4,b.p16,w2x3,b.p17,b.p9,gate.short41b,rate3,mn,gate.crossFour68]
  ·linarith only[b.n3,w2x1,b.r3,b.p14,rate3,b.n0,rate4,b.p16,w2x3,b.p17,gate.short41b,b.p9,gate.crossFour68,w2x0,b.p13]
  ·linarith only[b.n1,w2x1,b.r3,rate4,b.p14,band.cc,gate.crossFour68,b.n3,b.p16,b.p17,gate.short41b,b.hz,b.n0,w2x0,b.p13]
  ·linarith only[band.cc,fine,b.n1,rate4,b.p14,b.r3,b.p16,b.hz,b.n0,b.n3,b.p17,gate.short41b,gate.crossFour68,w2x0,b.p13]
  ·linarith only[fine,b.p14,b.r3,band.cc,b.p13,b.hz,b.p16,b.n0,b.n3,b.p17,gate.short41b,b.n1,rate4,w2x0,gate.crossFour68]
 ·linarith only[b.p8,rate7,b.r0,rate9,b.p10,fine,mn,b.n1,b.p11,b.p16,band.cc,b.p15,gate.cross22,gate.short63,b.p9,b.n0]
 ·right;linarith only[band.cc,rate5,b.r3,fan72,b.p14,fine,b.p13,b.p11,b.p16,b.n3,b.p17,b.n1,b.p9,b.n0,b.r2,rate6]

theorem fitE1024x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine512 (by decide)
 have rate0:=prices ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,certE256fresh644 (P:=1024) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,pay71PriceProofE6463x98⟩⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE256spread0x66 (P:=1024) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,priceE256gapx67 (P:=1024) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE128x0x60 (P:=1024) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE128x1x60 (P:=1024) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stE256high0x64 (P:=1024) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stE256range0x64 (P:=1024) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate7
 constructor
 ·linarith only[band.cc,gate.cross15,b.r0,fine,b.p16,gate.crossFour68,rate4,b.p11,b.n3,b.n0,b.p13,b.p9,rate0,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,b.n1,b.p16,rate6,gate.cross15,b.p11,b.n0,gate.cross22,rate4,b.p13,b.p9,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,fan72,b.p14,b.p16,rate3,rate7,b.p11,b.n3,b.p13,b.r1,rate5,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,rate0,rate4,rate7,b.p16,gate.cross15,gate.crossFour68,b.p11,rate6,b.p13,b.p9,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,b.n1,b.p14,b.p16,rate3,rate7,b.p11,gate.crossFour68,b.p13,b.p9,b.n0,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,fan72,b.p14,b.p16,rate3,rate7,b.p11,b.n3,b.p13,b.r1,rate5,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,fan72,b.p14,b.p16,rate3,rate7,b.p11,b.n3,b.p13,b.p9,rate5,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,rate4,b.p16,gate.short41b,gate.cross15,b.p11,rate0,rate7,b.p13,b.p9,b.n0,mn,b.p17,b.r2]
 ·linarith only[band.cc,rate1,b.r3,rate2,b.p14,b.p16,fine,b.n3,gate.short41b,b.p13,b.p9,b.n0,mn,b.p17,gate.crossFour68]
 ·rcases band.p1024 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|w2x0
  ·linarith only[w2x3,w2x1,b.r3,rate2,b.p14,b.p17,b.p16,b.n3,b.n0,gate.short41b,b.p13,b.hz,b.n1,mn,gate.crossFour68]
  ·linarith only[band.cc,fine,b.p13,b.n1,b.p14,b.r3,b.p17,gate.short41b,b.hz,b.p16,b.n3,gate.crossFour68,b.n0,w2x0,rate2]
 ·linarith only[fine,rate4,b.r0,band.cc,b.p10,gate.cross22,b.p16,rate6,b.n1,b.p11,b.p8,gate.short63,b.p9,b.n0,mn,b.p15]
 ·right;linarith only[band.cc,fine,b.r3,fan72,b.p14,b.p16,rate3,rate1,b.p11,b.n3,b.p13,b.p9,b.n0,b.n1,b.p17,b.r2]

theorem fitE2048x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine2048 (by decide)
 have rate0:=prices ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,certE256fresh644 (P:=2048) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE256spread0x66 (P:=2048) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,planE256spread1x66 (P:=2048) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,priceE256gapx67 (P:=2048) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE128x0x60 (P:=2048) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,siteE128x1x60 (P:=2048) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stE256high0x64 (P:=2048) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,stE256range0x64 (P:=2048) (by decide)⟩⟩
 norm_num[Line53.total,Line53.offset] at rate7
 constructor
 ·linarith only[band.cc,gate.cross15,b.r0,rate1,b.p16,gate.crossFour68,fine,b.p11,b.n3,b.n0,b.p13,b.p9,rate0,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,rate6,rate4,b.n1,b.p16,gate.cross15,b.p11,b.n0,gate.cross22,b.p13,b.p9,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,rate5,b.p14,b.p16,rate3,rate7,b.p11,b.n3,b.p13,b.r1,gate.cross3,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,rate0,rate4,gate.cross15,b.p16,rate7,gate.crossFour68,b.p11,rate6,b.p13,b.p9,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,rate6,b.p14,b.p16,rate3,rate7,b.p11,gate.crossFour68,b.p13,b.p9,b.n0,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,fan72,b.p14,b.p16,rate3,rate7,b.p11,b.n3,b.p13,b.r1,gate.cross3,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,rate5,b.p14,b.p16,rate3,rate7,b.p11,b.n3,b.p13,b.p9,gate.cross3,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r0,rate4,b.p16,gate.short41b,gate.cross15,b.p11,rate0,rate7,b.p13,b.p9,b.n0,mn,b.p17,b.r2]
 ·linarith only[band.cc,fine,b.r3,rate1,b.p14,b.p16,rate3,b.n3,b.n1,b.p13,b.p9,b.n0,mn,b.p17,gate.crossFour68]
 ·linarith only[band.cc,fine,b.r3,b.p14,b.p16,gate.crossFour68,b.n3,gate.short41b,b.n1,b.p13,b.hz,b.n0,rate1,b.p17,mn]
 ·linarith only[gate.cross22,rate4,b.r0,b.p8,b.p10,fine,b.p16,rate6,b.n1,b.p11,gate.short63,band.cc,b.p9,b.n0,mn,b.p15]
 ·right;linarith only[band.cc,rate2,b.r3,fan72,b.p14,b.p16,rate3,b.n1,b.p11,b.n3,b.p13,b.p9,b.n0,fine,b.p17,b.r2]

theorem stationEx72 {P:ℤ} (lev:Levels53 P) (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact fitE32x72 base gate src fan72 ri le w
 ·exact fitE64x72 base gate src fan72 ri le w
 ·exact fitE128x72 base gate src fan72 ri le w
 ·exact fitE256x72 base gate src fan72 ri le w
 ·exact fitE512x72 base gate src fan72 ri le w
 ·exact fitE1024x72 base gate src fan72 ri le w
 ·exact fitE2048x72 base gate src fan72 ri le w

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
