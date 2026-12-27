import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.LevelBidsE72
import ProximityPrize.SubmissionBinaryLower.PriceCut72
import ProximityPrize.SubmissionBinaryLower.EvenBidCut72
import ProximityPrize.SubmissionBinaryLower.EighthGuard72
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofE3263x90p0r1
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofE6463x267y2r7
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofE6463x88y0r5
import ProximityPrize.SubmissionBinaryLower.WideEven70
import ProximityPrize.SubmissionBinaryLower.EvenSpan70
import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE128Cert0x66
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
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200

private theorem evenJoint128x70 {P:ℤ} {z y j c x:ℚ} (b:Band53 P z y j c x) (h:P=128):
 3*j≤2*y:=by
 have pp:(P:ℚ)=128:=by exact_mod_cast h
 rcases b.p128 h with ⟨a,d,_⟩|⟨a,d,_⟩|⟨a,d⟩|⟨a,_,d⟩|⟨a,_,d,_⟩|a
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d,b.zn]
 ·linarith only[a,b.mn,b.fine (by omega),pp]

private theorem evenJoint256x70 {P:ℤ} {z y j c x:ℚ} (b:Band53 P z y j c x) (h:P=256):
 2*j+510≤y:=by
 have pp:(P:ℚ)=256:=by exact_mod_cast h
 rcases b.p256 h with ⟨a,d,_⟩|⟨a,d,_⟩|⟨a,d⟩|⟨a,_,d⟩|⟨a,_,d⟩|⟨a,_,d⟩|a
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,b.mn,b.fine256 (by omega),pp]

open B6407NativePlace
set_option maxHeartbeats 24000000
private theorem activeE64y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (th:x 20≤32000 → 0≤672722418-x 1-2756*z-2416*(x 4+x 5)+4836*x 6+2142*x 20 →
  10000000*x 1+22402251*x 4+11199603*x 5-11194708*x 6-1056106*z+1321508*x 20<2818405633208)
 (eg:eighthGuard72 x z) (τ:ℚ) (τ0:0≤τ) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z))
 (extra:EvenSource72 x z db (2*dt+du) back dt τ):
 PriceCut72 (x 1) (x 4) (x 5) (x 6) db dt du ix back τ:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,tightPrem,prices,cutPrices⟩:=Cut72.witness extra
  simp only [uDegree,yDegree] at band fee tightPrem prices cutPrices
  have xpos:=Cut72.nonneg extra
  have profilePrem:32000≤x 20 ∨ 672722418-x 1-2756*z-2416*(x 4+x 5)+4836*x 6+2142*x 20≤0 ∨
    10000000*x 1+22402251*x 4+11199603*x 5-11194708*x 6-1056106*z+1321508*x 20<2818405633208:=by
   rcases le_total (32000:ℚ) (x 20) with q|q
   ·exact .inl q
   right
   rcases le_total (672722418-x 1-2756*z-2416*(x 4+x 5)+4836*x 6+2142*x 20) 0 with f|f
   ·exact .inl f
   exact .inr (th q f)
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have weak64Prem:2432≤x 15-2*x 19 ∨ 2*joint≤x 15-2*x 19+8 ∨
    (768≤x 15-2*x 19∧256*joint≤8768+129*(x 15-2*x 19)):=by
   rcases band.low6471 rfl with lo|lo
   ·rcases band.price64 rfl with h|h|h
    ·exact False.elim (not_lt.mpr h lo)
    ·exact .inl (le_trans (by norm_num) h)
    exact .inl h.2.2.1
   exact .inr lo
  have pr1:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr3:=prices ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,SpanE64new69⟩⟩
  norm_num[Line53.total,Line53.offset] at pr3
  have pr14:=prices ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pointE64_1_63⟩⟩
  norm_num[Line53.total,Line53.offset] at pr14
  have pr16:=prices ⟨48819126,46734500,-44578460,18874260,18147647,-36484871,-21415515,1500000,5669098,50,334244,100,93800,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pointE64_0_63⟩⟩
  norm_num[Line53.total,Line53.offset] at pr16
  have pr17:=prices ⟨1947423700,1649501500,-1548511500,554389700,725473000,1669505200,-770690900,0,261579000,5000,23285600,172056500,5000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cLocalE64At64x65_0⟩⟩
  norm_num[Line53.total,Line53.offset] at pr17
  have pr18:=prices ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x120p0r0⟩⟩
  norm_num[Line53.total,Line53.offset] at pr18
  have pr19:=prices ⟨29360033351,21861400136,-24320391232,9081065351,10732944430,-19814009381,-11847722608,557389189,3881435836,30000000120,335497361,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x267y2r7⟩⟩
  norm_num[Line53.total,Line53.offset] at pr19
  have pr20:=prices ⟨20000003000,18650683194,-19999997000,8072458030,8290186445,-16362644074,-9687214806,698514281,3011785538,16362644194,209426907,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x268p0r0⟩⟩
  norm_num[Line53.total,Line53.offset] at pr20
  have pr38:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
  norm_num[Line53.total,Line53.offset] at pr38
  have pr39:=prices ⟨466400316,20939660,-568547085,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cashE64x68p7e9c8d0cf3⟩⟩
  norm_num[Line53.total,Line53.offset] at pr39
  have pr40:=prices ⟨3000,3000,-19999997000,-8965517041,20000000200,20000000000,-8965517241,4991263100,6896551724,20000000120,2686476449,2234468648,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x253p0r0⟩⟩
  norm_num[Line53.total,Line53.offset] at pr40
  have cutPay64x0Rate:=cutPrices ⟨100000128,63683039,-117934611,43206060,51694242,-94900222,-56793956,2549873,18687691,148143878,1601163,-25234974,0,0,0,3279010,40270536⟩ cutPay64x0
  norm_num[Line53.total,Line53.offset] at cutPay64x0Rate
  have cutPay64x1Rate:=cutPrices ⟨100000128,100000128,-115962914,39104878,58267781,-97372580,-59156008,6913072,20939436,144325431,2279217,-45085142,0,0,0,5254203,62518077⟩ cutPay64x1
  norm_num[Line53.total,Line53.offset] at cutPay64x1Rate
  constructor
  ·right
   linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r7,gate.crossFour68,fit65.volume,band.cc,mn,band.cap,pr3]
  ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.ixn,b.r6,gate.short41b,ri,fit65.low,mv.core.plain53.r2,mn]
  ·intro eqdb eqdt eqdu eqix
   rcases tightPrem with tight|tight|tight
   ·rcases band.layer64 rfl with layer64|layer64|layer64
    ·linarith only[b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,ri,fit65.den,mv.core.plain53.r3,band.cc,mn,band.cap,pr17,pr39,layer64]
    ·linarith only[tight,layer64]
    ·linarith only[b.n0,b.n1,b.p9,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r0,b.r6,fit65.den,mv.core.plain53.r2,band.cc,mn,pr14,pr38,pr39,tight,layer64]
   ·rcases band.layer64 rfl with layer64|layer64|layer64
    ·linarith only[tight,layer64]
    ·linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,gate.crossFour68,fit65.variation,mv.core.plain53.r2,band.cc,mn,band.cap,pr16,layer64]
    ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.gap,mv.core.plain53.r2,band.cc,mn,pr18,pr20,fan72,tight,layer64]
   ·linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.gap,mv.core.plain53.r2,band.cc,mn,pr14,pr19,pr39,fan72,tight]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases band.layer64 rfl with layer64|layer64|layer64
   ·rcases weak64Prem with weak64|weak64|weak64
    ·linarith only[layer64,weak64]
    ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,mv.core.plain53.r3,band.cc,mn,pr39,τ0,fan72,jn,ln,gd,hbad,bad3,bad4,layer64,weak64]
    ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,mv.core.plain53.r3,band.cc,mn,pr39,cutPay64x1Rate,τ0,eg.1,fan72,jn,gd,hbad,bad3,bad4,layer64,weak64]
   ·linarith only[b.n0,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.short41b,gate.cross15,fit65.variation,mv.core.plain53.r3,band.cc,mn,band.cap,pr16,τ0,jn,l1,hbad,bad0,bad5,layer64]
   ·rcases band.sharp64 rfl with sharp64|sharp64|sharp64
    ·rcases tightPrem with tight|tight|tight
     ·rcases band.envelope64 rfl with envelope64|envelope64|envelope64|envelope64
      ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,mv.core.plain53.r3,band.cc,mn,pr39,τ0,fan72,jn,ln,gd,hbad,bad3,bad4,layer64,envelope64]
      ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,mv.core.plain53.r3,band.cc,mn,pr39,τ0,fan72,jn,ln,gd,hbad,bad3,bad4,tight,envelope64]
      ·linarith only[tight,envelope64]
      ·linarith only[tight,envelope64]
     ·linarith only[sharp64,tight]
     ·rcases profilePrem with profile|profile|profile
      ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r6,mv.core.plain53.r3,band.cc,mn,pr19,pr38,τ0,eg.1,jn,l1,hbad,bad3,bad4,tight,profile]
      ·linarith only[b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.tn,b.sn,b.ha,b.r0,b.r6,b.r7,u0,mv.core.plain53.r3,band.cc,mn,pr39,pr40,cutPay64x1Rate,τ0,fan72,jn,l1,gn,hbad,bad3,tight,profile]
      ·linarith only[b.n1,b.n3,b.p13,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,mv.core.plain53.r2,mv.core.plain53.r3,band.cc,mn,pr20,cutPay64x0Rate,cutPay64x1Rate,τ0,jn,l1,gn,hbad,bad3,sharp64,tight,profile]
    ·linarith only[b.n0,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.short41b,gate.cross15,fit65.variation,mv.core.plain53.r3,band.cc,mn,pr16,τ0,jn,l1,hbad,bad0,bad5,layer64,sharp64]
    ·rcases band.envelope64 rfl with envelope64|envelope64|envelope64|envelope64
     ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,mv.core.plain53.r3,band.cc,mn,pr39,τ0,fan72,jn,ln,gd,hbad,bad3,bad4,sharp64,envelope64]
     ·rcases tightPrem with tight|tight|tight
      ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,mv.core.plain53.r3,band.cc,mn,pr39,τ0,fan72,jn,ln,gd,hbad,bad3,bad4,sharp64,tight]
      ·linarith only[envelope64,tight]
      ·rcases profilePrem with profile|profile|profile
       ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,mv.core.plain53.r3,band.cc,mn,pr19,pr38,τ0,eg.1,jn,l1,hbad,bad3,bad4,tight,profile]
       ·linarith only[b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.tn,b.sn,b.ha,b.r0,b.r6,b.r7,u0,mv.core.plain53.r3,band.cc,mn,pr39,pr40,cutPay64x1Rate,τ0,fan72,jn,l1,gn,hbad,bad3,tight,profile]
       ·linarith only[b.n1,b.n3,b.p13,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,mv.core.plain53.r2,mv.core.plain53.r3,band.cc,mn,pr20,cutPay64x0Rate,cutPay64x1Rate,τ0,jn,l1,gn,hbad,bad3,envelope64,tight,profile]
     ·rcases profilePrem with profile|profile|profile
      ·linarith only[b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,mv.core.plain53.r3,band.cc,mn,pr14,pr20,pr38,τ0,eg.1,jn,l1,hbad,bad3,envelope64,profile]
      ·linarith only[b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.tn,b.sn,b.ha,b.r0,b.r6,b.r7,u0,mv.core.plain53.r3,band.cc,mn,cutPay64x1Rate,τ0,eg.1,fan72,jn,l1,gn,hbad,bad3,envelope64,profile]
      ·linarith only[b.n1,b.n3,b.p13,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,mv.core.plain53.r2,mv.core.plain53.r3,band.cc,mn,pr20,cutPay64x0Rate,cutPay64x1Rate,τ0,xpos,jn,l1,gn,hbad,bad3,envelope64,profile]
     ·linarith only[b.n0,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.crossFour68,mv.core.plain53.r3,band.cc,mn,pr18,pr20,cutPay64x1Rate,τ0,eg.1,jn,l1,hbad,bad1,bad3,sharp64,envelope64]
  ·linarith only[b.p13,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,gate.crossFour68,fit65.low,fit65.range,mv.core.plain53.r2,band.cc,mn,band.cap,pr1,pr16,pr38,τ0,jn,ln,l1,gn,hbad]

private theorem activeE128y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine:=band.fine (by decide)
  have pr1:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr5:=prices ⟨404315577830,315755069231,-303812053970,142075992713,106556994035,-35518996678,-142075986713,0,35518996678,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,payE128span⟩⟩
  norm_num[Line53.total,Line53.offset] at pr5
  have pr21:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr21
  have pr23:=prices ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE128spread1x66⟩⟩
  norm_num[Line53.total,Line53.offset] at pr23
  have pr24:=prices ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE128denx67⟩⟩
  norm_num[Line53.total,Line53.offset] at pr24
  have pr25:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE128spreadx67⟩⟩
  norm_num[Line53.total,Line53.offset] at pr25
  have pr26:=prices ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE128rangex66⟩⟩
  norm_num[Line53.total,Line53.offset] at pr26
  have pr27:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
  norm_num[Line53.total,Line53.offset] at pr27
  have pr28:=prices ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x328p0r1⟩⟩
  norm_num[Line53.total,Line53.offset] at pr28
  have pr41:=prices ⟨20000003000,3000,-19999997000,4257456668,10844002953,20000000000,-9489103300,732008685,3876747379,20000000120,586261469,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x300p0r1⟩⟩
  norm_num[Line53.total,Line53.offset] at pr41
  constructor
  ·right
   linarith only[b.n0,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r7,gate.crossFour68,ri,band.cc,mn,band.cap,pr5,pr23,pr25]
  ·linarith only[b.n3,b.p11,b.p13,b.p16,b.p17,b.sn,b.ha,b.ixn,b.r6,gate.short41b,ri,fit65.low,mv.core.plain53.r2,mn]
  ·intro eqdb eqdt eqdu eqix
   rcases band.p128 rfl with p128|p128|p128|p128|p128|p128
   ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r6,fit65.gap,mv.core.plain53.r2,pr24,pr41,eqdt,p128]
   ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,fit65.gap,mv.core.plain53.r2,pr24,pr41,eqdt,p128]
   ·linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,fit65.gap,mv.core.plain53.r2,band.cc,mn,pr24,pr27,pr41,eqdt,p128]
   ·linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,gate.crossFour68,mv.core.plain53.r2,band.cc,mn,pr25,pr27,pr28,pr41,eqdt,p128]
   ·linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r6,gate.crossFour68,mv.core.plain53.r2,band.cc,pr25,pr27,pr28,eqdt,p128]
   ·linarith only[b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r6,gate.crossFour68,mv.core.plain53.r2,band.cc,mn,pr21,pr23,pr24,pr28,fine,eqdt,p128]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases band.p128 rfl with p128|p128|p128|p128|p128|p128
   ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,fit65.gap,mv.core.plain53.r3,band.cc,mn,pr27,pr41,jn,ln,gd,hbad,bad4,p128]
   ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,fit65.gap,mv.core.plain53.r3,band.cc,pr27,pr41,jn,ln,gd,hbad,bad4,p128]
   ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,fit65.gap,mv.core.plain53.r3,band.cc,mn,pr27,pr41,jn,ln,gd,hbad,bad4,p128]
   ·linarith only[b.n0,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,fit65.gap,mv.core.plain53.r3,band.cc,mn,pr27,pr28,jn,l1,gd,hbad,bad3,p128]
   ·linarith only[b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,fit65.gap,mv.core.plain53.r3,band.cc,pr27,pr28,jn,l1,gd,hbad,bad3,p128]
   ·rcases band.middle128 rfl with middle128|middle128|middle128
    ·linarith only[p128,middle128]
    ·linarith only[b.n0,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,fit65.width,mv.core.plain53.r3,band.cc,mn,pr21,pr28,fine,jn,l1,gd,hbad,bad3,middle128]
    ·linarith only[b.n0,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,fit65.width,mv.core.plain53.r3,band.cc,mn,pr21,pr27,pr28,jn,l1,gd,hbad,bad3,middle128]
  ·linarith only[b.p13,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,gate.crossFour68,fit65.low,fit65.range,mv.core.plain53.r2,band.cc,mn,band.cap,pr1,pr26,pr28,fine,jn,ln,l1,gn,hbad]

private theorem activeE256y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine256:=band.fine256 (by decide)
  have pr1:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr8:=prices ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x88y0r5⟩⟩
  norm_num[Line53.total,Line53.offset] at pr8
  have pr30:=prices ⟨1600002000,2000,-1599999000,491971068,800220847,1600000000,-779460432,17373419,266738949,1600002000,29564160,7651637,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x2500⟩⟩
  norm_num[Line53.total,Line53.offset] at pr30
  have pr32:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr32
  have pr33:=prices ⟨12177338636,10879225720,-10466844132,3784341456,4755444875,-8329278540,-5073451004,106376316,1607116076,12832721950,139567346,8380782967,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x177y0r3⟩⟩
  norm_num[Line53.total,Line53.offset] at pr33
  have pr35:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr35
  have pr42:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x2531⟩⟩
  norm_num[Line53.total,Line53.offset] at pr42
  have payE256wx72Rate:=prices ⟨100000128,128,-145120293,32529064,76474947,-109003931,-67470952,8873724,25937974,235755404,3682640,32,0,0,0,0,0⟩ payE256wx72
  norm_num[Line53.total,Line53.offset] at payE256wx72Rate
  have payE256hx72Rate:=prices ⟨100000128,100000128,-120325816,41880102,55955103,-97835125,-58119914,1138296,18404703,20325912,2063414,32,0,0,0,0,0⟩ payE256hx72
  norm_num[Line53.total,Line53.offset] at payE256hx72Rate
  constructor
  ·right
   linarith only[b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r7,gate.crossFour68,band.cc,mn,band.cap,pr8,pr35]
  ·linarith only[b.n3,b.p11,b.p13,b.p16,b.p17,b.sn,b.ha,b.ixn,b.r6,gate.short41b,ri,fit65.low,mv.core.plain53.r2,mn]
  ·intro eqdb eqdt eqdu eqix
   rcases band.p256 rfl with p256|p256|p256|p256|p256|p256|p256
   ·linarith only[b.n1,b.p13,b.p14,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.crossFour68,mv.core.plain53.r3,pr1,pr32,pr42,payE256wx72Rate,p256]
   ·linarith only[b.n1,b.p13,b.p14,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.crossFour68,mv.core.plain53.r3,pr1,pr32,pr42,payE256wx72Rate,p256]
   ·linarith only[b.n1,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.crossFour68,mv.core.plain53.r3,band.cc,mn,pr1,pr32,pr42,payE256wx72Rate,p256]
   ·linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,gate.crossFour68,mv.core.plain53.r2,band.cc,mn,pr1,pr32,pr42,payE256wx72Rate,p256]
   ·linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,gate.cross3,mv.core.plain53.r2,band.cc,mn,pr33,pr35,payE256wx72Rate,payE256hx72Rate,eqdt,p256]
   ·linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,gate.cross3,mv.core.plain53.r2,band.cc,mn,pr33,pr35,payE256wx72Rate,payE256hx72Rate,eqdt,p256]
   ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,gate.cross3,mv.core.plain53.r2,band.cc,mn,pr35,payE256hx72Rate,fine256,eqdt,p256]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases band.p256 rfl with p256|p256|p256|p256|p256|p256|p256
   ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,mn,pr30,pr42,payE256wx72Rate,jn,ln,gd,hbad,bad3,p256]
   ·linarith only[b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,pr1,pr42,payE256wx72Rate,jn,ln,gd,hbad,bad3,p256]
   ·linarith only[b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,mn,pr1,pr42,payE256wx72Rate,jn,ln,gd,hbad,bad3,p256]
   ·linarith only[b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,mn,pr1,pr42,payE256wx72Rate,jn,ln,gd,hbad,bad3,p256]
   ·linarith only[b.n0,b.n1,b.p9,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,mn,pr1,pr42,payE256wx72Rate,jn,ln,gd,hbad,bad3,p256]
   ·linarith only[b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,mn,pr1,payE256hx72Rate,jn,l1,gd,hbad,bad3,bad4,p256]
   ·linarith only[b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,mn,pr1,payE256hx72Rate,fine256,jn,l1,gd,hbad,bad3,bad4,p256]
  ·linarith only[b.p13,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,gate.crossFour68,fit65.low,fit65.range,mv.core.plain53.r2,band.cc,mn,pr1,pr30,pr35,payE256wx72Rate,fine256,jn,ln,l1,gn,hbad]

private theorem activeE512y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine512:=band.fine512 (by decide)
  have pr1:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr10:=prices ⟨404487143022,315840841210,-377297391341,142348376383,106352149241,-109509867761,-142035131730,0,35369747836,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,payE512span⟩⟩
  norm_num[Line53.total,Line53.offset] at pr10
  have pr29:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr29
  have pr31:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr31
  have pr32:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr32
  have pr34:=prices ⟨200002000,195814980,-260045952,68935919,84598156,-33654444,-90825871,0,28127667,2000,2791547,2854896,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,UnitE512new69⟩⟩
  norm_num[Line53.total,Line53.offset] at pr34
  have pr35:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr35
  have pr44:=prices ⟨190863703859,2000,-259999999000,62054614701,119945395299,-182000000000,-111081689440,0,40163378880,260000002000,8150626783,5001218331,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,payE512unit406⟩⟩
  norm_num[Line53.total,Line53.offset] at pr44
  have pr45:=prices ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x443p0r11⟩⟩
  norm_num[Line53.total,Line53.offset] at pr45
  have payE512wx72Rate:=prices ⟨100000128,128,-125841394,34599158,71950255,-106549333,-65400858,0,24252384,1200000032,3147621,4734502,0,0,0,0,0⟩ payE512wx72
  norm_num[Line53.total,Line53.offset] at payE512wx72Rate
  have payE512ux72Rate:=prices ⟨100000128,128,-147258473,2000016,145258569,-147258505,-98000000,25938774,48741495,1200000032,9762862,32,0,0,0,0,0⟩ payE512ux72
  norm_num[Line53.total,Line53.offset] at payE512ux72Rate
  constructor
  ·right
   linarith only[b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r7,gate.crossFour68,band.cc,mn,band.cap,pr10]
  ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.ixn,b.r6,gate.short41b,ri,fit65.low,mv.core.plain53.r3,mn]
  ·intro eqdb eqdt eqdu eqix
   rcases band.p512 rfl with p512|p512|p512|p512|p512
   ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r0,b.r6,mv.core.plain53.r2,mn,pr10,payE512wx72Rate,p512]
   ·linarith only[b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.ixn,b.r0,b.r6,mv.core.plain53.r2,pr10,pr29,pr35,payE512wx72Rate,eqdt,p512]
   ·linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,mv.core.plain53.r2,band.cc,mn,pr10,pr29,pr31,pr32,payE512wx72Rate,p512]
   ·linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,gate.crossFour68,mv.core.plain53.r2,band.cc,pr29,pr31,payE512ux72Rate,fine512,eqdt,p512]
   ·linarith only[b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.crossFour68,mv.core.plain53.r3,band.cc,mn,pr29,pr31,payE512ux72Rate,fine512,eqdt,p512]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases band.p512 rfl with p512|p512|p512|p512|p512
   ·linarith only[b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,u0,mv.core.plain53.r3,band.cc,mn,pr10,pr34,payE512wx72Rate,jn,ln,gd,hbad,bad4,p512]
   ·linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,u0,fit65.gap,mv.core.plain53.r3,pr29,pr34,payE512wx72Rate,jn,ln,gd,hbad,bad4,p512]
   ·linarith only[b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,mn,pr29,pr34,payE512wx72Rate,jn,ln,gd,hbad,bad4,p512]
   ·linarith only[b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,pr29,pr34,pr45,fine512,jn,ln,gd,hbad,bad3,p512]
   ·linarith only[b.n0,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,mn,pr29,pr44,pr45,payE512ux72Rate,fine512,jn,ln,gd,hbad,bad3,p512]
  ·linarith only[b.n0,b.p13,b.p14,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,gate.crossFour68,fit65.low,fit65.range,mv.core.plain53.r2,band.cc,mn,pr1,pr35,payE512wx72Rate,fine512,jn,l1,gn,hbad]

private theorem activeE1024y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine512:=band.fine512 (by decide)
  have pr1:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr12:=prices ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x98⟩⟩
  norm_num[Line53.total,Line53.offset] at pr12
  have pr29:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr29
  have pr35:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr35
  have pr36:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
  norm_num[Line53.total,Line53.offset] at pr36
  have pr46:=prices ⟨260000002000,260000002000,-91291241363,-36552151587,82197782768,-45645621181,-36552157587,0,27458693992,260000002000,12889681123,5630828976,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,payE1024unit433⟩⟩
  norm_num[Line53.total,Line53.offset] at pr46
  constructor
  ·right
   linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r7,gate.crossFour68,band.cc,mn,pr12,pr35,fine512]
  ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.ixn,b.r6,gate.short41b,ri,fit65.low,mv.core.plain53.r3,mn]
  ·intro eqdb eqdt eqdu eqix
   linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,mn,pr29,pr35,pr36,fine512,eqdt]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases band.p1024 rfl with p1024|p1024
   ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,pr36,pr46,jn,l1,gd,hbad,bad3,p1024]
   ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,gate.cross3,mv.core.plain53.r3,band.cc,mn,pr36,pr46,fine512,jn,l1,gd,hbad,bad3,p1024]
  ·linarith only[b.p13,b.p14,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,gate.crossFour68,fit65.low,fit65.range,mv.core.plain53.r2,band.cc,mn,pr1,pr36,fine512,jn,ln,l1,gn,hbad]

private theorem activeE2048y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine2048:=band.fine2048 (by decide)
  have pr1:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr13:=prices ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,SpanE2048new69 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr13
  have pr29:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr29
  have pr31:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr31
  have pr35:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr35
  have pr37:=prices ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x233p0r15 (by decide)⟩⟩
  norm_num[Line53.total,Line53.offset] at pr37
  constructor
  ·right
   linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r7,gate.crossFour68,le,band.cc,mn,pr13,pr31,fine2048]
  ·linarith only[b.n3,b.p11,b.p13,b.p16,b.p17,b.sn,b.ha,b.ixn,b.r6,gate.short41b,ri,fit65.low,mv.core.plain53.r3,mn]
  ·intro eqdb eqdt eqdu eqix
   linarith only[b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,gate.crossFour68,fit65.low,fit65.width,mv.core.plain53.r2,band.cc,mn,pr29,pr35,pr37,fine2048,eqdt]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   linarith only[b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.cross3,gate.crossFour68,fit65.width,mv.core.plain53.r3,band.cc,mn,pr29,pr37,fine2048,jn,ln,gd,hbad,bad0,bad2]
  ·linarith only[b.p13,b.p14,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,gate.crossFour68,fit65.low,fit65.range,mv.core.plain53.r2,band.cc,mn,pr1,pr37,fine2048,jn,ln,l1,gn,hbad]

theorem activeE64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (th:x 20≤32000 → 0≤672722418-x 1-2756*z-2416*(x 4+x 5)+4836*x 6+2142*x 20 →
  10000000*x 1+22402251*x 4+11199603*x 5-11194708*x 6-1056106*z+1321508*x 20<2818405633208)
 (eg:eighthGuard72 x z) (τ:ℚ) (τ0:0≤τ) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z))
 (extra:P=64 → EvenSource72 x z db (2*dt+du) back dt τ):
 PriceCut72 (x 1) (x 4) (x 5) (x 6) db dt du ix back τ:=by
  have split:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl
  ·exact activeE64y72 gate fit65 src fan72 th eg τ τ0 low crs3 mv u0 ri le w (extra rfl)
  ·exact Price71.toCut72 (activeE128y72 gate fit65 src low crs3 mv u0 ri le w) τ0
  ·exact Price71.toCut72 (activeE256y72 gate fit65 src low crs3 mv u0 ri le w) τ0
  ·exact Price71.toCut72 (activeE512y72 gate fit65 src low crs3 mv u0 ri le w) τ0
  ·exact Price71.toCut72 (activeE1024y72 gate fit65 src low crs3 mv u0 ri le w) τ0
  ·exact Price71.toCut72 (activeE2048y72 gate fit65 src low crs3 mv u0 ri le w) τ0
