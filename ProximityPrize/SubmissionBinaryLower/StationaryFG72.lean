import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.StationaryRates72
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.Join70F32
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x97y0r12
import ProximityPrize.SubmissionBinaryLower.BranchF32Cert0x66
import ProximityPrize.SubmissionBinaryLower.PointP6463
import ProximityPrize.SubmissionBinaryLower.ScoreCaseF32x60
import ProximityPrize.SubmissionBinaryLower.StationaryA128Fit65
import ProximityPrize.SubmissionBinaryLower.Join70F64
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.StableF6463
import ProximityPrize.SubmissionBinaryLower.ScoreBands69
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF12863x239
import ProximityPrize.SubmissionBinaryLower.BranchF128Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreCaseF128x60
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG32x60
import ProximityPrize.SubmissionBinaryLower.StationaryG32Bound64
import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseG64x60
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.ScoreGUpper70
import ProximityPrize.SubmissionBinaryLower.BranchG128Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreGRange70
import ProximityPrize.SubmissionBinaryLower.PriceSiteG256y60
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x478gen71s0r18

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12500000
set_option maxRecDepth 7800
variable {x:ℕ→ℚ} {z back:ℚ}
theorem station128x72 {z y j c x:ℚ} (b:Band53 128 z y j c x) :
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


theorem station64x72 {z y j c x:ℚ} (b:Band53 64 z y j c x) :
 (y≤2304∧2*j≤y+8) ∨ (768≤y∧y≤2304∧256*j≤8768+129*y) ∨
 32768≤y ∨ (20*j≤11*y∧2432≤y∧256*j≤9258+132*y):=by
 rcases b.price64 rfl with lo|hi|⟨a,_,u,v⟩
 ·rcases b.low6471 rfl with bad|a|⟨u,v⟩
  ·linarith only[lo,bad]
  ·exact .inl ⟨lo,a⟩
  exact .inr (.inl ⟨u,lo,v⟩)
 ·exact .inr (.inr (.inl hi))
 exact .inr (.inr (.inr ⟨a,u,v⟩))

theorem station32x72 {z y j c x:ℚ} (b:Band53 32 z y j c x) :
 y≤1408 ∨ 7104≤y ∨ (y=2048∧z=0∧j≤1800) ∨ (y=2048∧z=0∧c≤0) ∨ 128*j≤17408+68*y:=by
 rcases b.joint32x71 rfl with a|a|⟨a,u⟩|a
 ·exact .inl a
 ·exact .inr (.inl a)
 ·rcases b.extra32x71 rfl a u with v|v
  ·exact .inr (.inr (.inl ⟨a,u,v⟩))
  exact .inr (.inr (.inr (.inl ⟨a,u,v⟩)))
 exact .inr (.inr (.inr (.inr a)))

theorem fitF32x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have rate0:=prices ⟨10000450,350,-9438278,3809261,3991601,-7800262,-1722341,0,1071348,10200682,0,5000000000,-2760486,20,243760,0,59517⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70F32u1078⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨34911842,2456046,-30632811,7186716,8130290,-15316406,-3117082,0,2145535,10779273,0,5000000000,-5490316,20,478639,0,119194⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70F32u1088⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨11601606892,799835369,-10142051567,2499618374,2571409309,6642918915,-1117701023,785945816,682660580,120,0,200,-1919878594,10,195527790,0,37925588⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF32x60x1109p0r0⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨28886078949,9443040975,-14379743835,3393614698,3796274719,-7189873418,-1433464069,0,863303645,6110813086,0,300000006000,-2664791666,422788451,224683544,85362803,50332503⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF32x60x1115⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨10002246,350,-9390837,3883132,3899354,9237464,-1811685,727739,1053748,50,0,5000000000,-2819822,361264,265927,0,58539⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceF32lowi0b0x68⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32y60p2⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨1058394806,690672626,-864746004,139702363,580286906,-243166492,-264625114,-143172484,32878831,0,0,5000000000,-128742713,52025431,18486171,0,1826602⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF32x1x60⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨176214533,131437626,-293585380,67782817,88957782,-156739959,-30481401,0,19799724,0,0,5000002400,-55536867,320,4587282,1092659,1130337⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF32x2x60⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨32402856,16200099,-25212982,5805843,6801247,-12606491,-2361413,1178919,1786060,27570969,0,5000000000,-5210257,20,558406,0,99223⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperF320x66⟩
 norm_num[Line53.total,Line53.offset] at rate8
 have rate9:=prices ⟨8366787,16316806,-25316356,5916181,6742597,-12658178,-2450356,0,1820678,16010237,0,5000000000,-4911539,20,395570,76939,103283⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperF321x66⟩
 norm_num[Line53.total,Line53.offset] at rate9
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.earlyLine32 rfl with w3x0|w3x0|w3x0
   ·linarith only[band.cc,fee,rate0,w3x0,b.p8,b.p14,band.cap,b.p10,b.p11,b.n3,gate.short41b,rate5,b.p9,b.p17,b.p15]
   ·linarith only[band.cc,rate7,band.xx,b.r0,b.n0,b.n3,b.p15,fee,b.p10,b.p16,gate.short41b,b.p11,b.p9,b.p14,w3x0,b.p8]
   ·linarith only[band.cc,w3x0,fee,band.xx,rate0,rate9,b.p8,gate.short41b,b.p17,b.p10,b.p11,b.n3,rate4,b.p9,gate.cross15,b.p15,b.p14]
  ·rw[max_eq_right cut] at fee
   rcases band.earlyLine32 rfl with w3x0|w3x0|w3x0
   ·linarith only[band.cc,fee,rate0,w3x0,b.p10,gate.short41b,b.p9,band.cap,b.n3,b.p15,mn,rate5,b.p11,b.p8,cut]
   ·linarith only[band.cc,fee,band.xx,gate.short41b,b.p15,b.p10,b.p9,b.n0,cut,b.p11,rate7,b.n3,w3x0,mn,b.p8]
   ·linarith only[band.cc,w3x0,fee,band.xx,rate0,rate9,b.p10,gate.short41b,b.p9,cut,b.p11,b.p15,b.n3,mn,rate4,b.p8,gate.cross15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,gate.short41b,fee,b.p15,b.n1,b.p8,b.p14,rate8,b.p10,b.p11,band.cap,b.n0,w2x0,b.p9,gate.cross15,b.p17]
   ·linarith only[rate7,fee,band.xx,band.cc,gate.short41b,b.p15,b.p17,b.p10,b.n0,b.n1,b.p11,b.p9,b.p14,w2x0,b.p8]
   ·linarith only[band.cc,w2x0,fee,band.xx,gate.cross15,rate9,b.p8,gate.short41b,b.p17,b.p10,b.p11,rate8,b.n0,b.p9,rate1,b.p15,b.p14]
  ·rw[max_eq_right cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[gate.cross15,gate.short41b,fee,band.cap,b.p10,b.n0,b.p9,rate8,w2x0,b.p15,band.cc,b.n1,b.p11,b.p8,mn,cut]
   ·linarith only[mn,b.n1,fee,band.xx,gate.short41b,b.p15,b.p10,b.p9,b.n0,cut,b.p11,rate7,band.cc,w2x0,b.p8]
   ·linarith only[band.cc,w2x0,fee,band.xx,rate1,rate9,b.p10,gate.cross15,b.p9,cut,b.p11,b.p15,rate8,b.n0,mn,gate.short41b,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.n0,fee,band.xx,rate7,rate6,b.p11,b.p14,band.cap,b.p10,b.r0,b.p16,b.n3,fan72,rate1,b.p9,b.p17,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate6,fee,rate1,rate0,b.p10,b.p9,b.n0,b.n3,b.p15,mn,band.cap,fan72,b.p11,b.p8,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p32 rfl with ⟨w7x0,w7x1,w7x2⟩|⟨w7x0,w7x1,w7x2⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|w7x0
   ·linarith only[band.cc,fee,band.xx,rate2,rate9,b.p8,gate.short41b,b.p14,rate5,b.p10,b.p11,w7x2,rate1,b.p9,gate.cross15,b.p17,b.p15]
   ·linarith only[band.cc,rate5,band.xx,b.p11,fee,b.p8,b.p14,rate9,b.p10,gate.short41b,b.p16,rate1,w7x2,b.r0,b.p9,w7x0,b.p15]
   ·linarith only[band.cc,fee,band.xx,b.p11,rate9,b.p8,b.p14,rate0,b.p10,gate.short41b,b.p16,rate1,w7x2,b.r0,b.p9,w7x0,b.p15]
   ·linarith only[rate5,fee,band.xx,b.p11,rate9,b.p8,b.p14,w7x2,b.p10,gate.short41b,b.p16,rate1,b.r0,band.cc,b.p9,w7x0,b.p15]
   ·linarith only[band.cc,fee,band.xx,b.p11,rate9,b.p8,b.p14,w7x2,b.p10,gate.short41b,b.p16,rate1,rate5,b.r0,b.p9,w7x0,b.p15]
   ·linarith only[band.cc,fee,band.xx,b.n0,rate7,b.p8,gate.short41b,b.p14,band.cap,b.p10,b.p16,rate1,b.p11,b.r0,b.p9,w7x0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate2,gate.short63,gate.cross15,band.cap,b.p10,fee,b.p9,rate5,rate1,b.p15,b.n0,b.p11,b.p8,mn,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.crossFour68,band.cc,band.cap,band.xx,rate5,rate7,fan72,fee]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.n1,mn,rate9,fee,band.xx,b.p10,b.p9,rate5,band.cap,b.p15,gate.crossFour68,fan72,b.n0,b.p11,b.p8,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate6,fee,band.xx,rate5,fan72,b.p11,b.p14,band.cap,b.p10,b.n0,b.p16,rate7,b.r0,rate1,b.p9,b.p17,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate6,fee,band.xx,rate5,fan72,b.p10,b.p9,band.cap,rate9,b.p15,mn,rate1,b.n0,b.p11,b.p8,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.n0,fee,band.xx,rate7,rate6,b.p11,b.p14,band.cap,b.p10,b.r0,b.p16,b.n3,fan72,rate1,b.p9,b.p17,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate6,fee,rate0,fan72,b.p10,b.p9,band.cap,b.n3,b.p15,mn,rate1,b.n0,b.p11,b.p8,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.cross15,gate.crossFour68,band.cc,band.cap,band.xx,rate8,rate9,rate2,fee,w2x0]
   ·linarith only[rate7,band.xx,b.r0,b.n0,b.n3,b.p15,fee,b.p10,band.cc,b.p16,gate.short41b,b.p11,b.p9,b.p14,w2x0,b.p8]
   ·linarith only[band.cc,w2x0,fee,rate0,b.p8,rate1,gate.short41b,b.p17,b.p10,b.p11,rate8,b.n0,b.p9,gate.cross15,b.p15,b.p14]
  ·rw[max_eq_right cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,gate.crossFour68,band.cc,mn,band.cap,band.xx,rate8,rate9,rate2,fee,cut,w2x0]
   ·linarith only[fee,band.xx,gate.short41b,b.p15,b.p10,b.p9,b.n0,cut,b.p11,rate7,b.n3,w2x0,mn,band.cc,b.p8]
   ·linarith only[band.cc,w2x0,fee,rate0,b.p10,rate1,b.p9,cut,b.p11,b.p15,rate8,mn,b.n0,gate.short41b,b.p8,gate.cross15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate6,fee,band.xx,rate5,band.cap,b.r0,mn,rate7,b.n3,b.p16,rate9,b.p13,fan72,b.n0,b.p9,b.r2,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate6,fee,band.xx,rate5,band.cap,b.p9,rate7,b.p8,b.p17,mn,b.n0,fan72,b.n1,b.p11,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,gate.short41b,fee,band.xx,b.n0,rate1,b.r2,rate7,b.r0,b.p16,b.n3,b.p13,mn,b.p9,band.cap,b.p17,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,gate.short41b,fee,band.xx,b.n0,rate1,b.p10,b.p15,rate7,b.n3,b.p17,mn,b.p11,b.p8,band.cap,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,fee,b.n0,gate.cross15,b.p8,b.n1,b.p14,rate8,b.p10,b.p11,gate.short41b,band.cap,w2x0,b.p9,b.p17,b.p15]
   ·linarith only[rate7,fee,band.xx,band.cc,w2x0,b.p15,b.p17,b.p10,b.n0,b.n1,b.p11,b.p9,b.p14,gate.short41b,b.p8]
   ·linarith only[b.n1,w2x0,band.xx,band.cc,rate7,b.p8,b.r0,gate.short41b,b.p10,b.p11,b.p16,rate3,b.n0,fee,b.p9,b.p15,b.p14]
  ·rw[max_eq_right cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,fee,b.n1,band.cap,b.p10,gate.cross15,b.p9,rate8,gate.short41b,b.p15,mn,w2x0,b.n0,b.p11,b.p8,cut]
   ·linarith only[mn,b.n1,fee,band.xx,gate.short41b,b.p15,b.p10,b.p9,b.n0,cut,b.p11,rate7,band.cc,w2x0,b.p8]
   ·linarith only[band.cc,w2x0,rate3,band.xx,b.n0,b.p10,rate7,b.p9,cut,b.p11,b.p15,mn,b.n1,fee,gate.short41b,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,rate6,fee,band.xx,rate5,band.cap,b.r0,mn,rate7,b.n3,b.p16,rate9,b.p13,fan72,b.n0,b.p9,b.r2,b.p11]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,rate6,fee,band.xx,rate5,band.cap,b.p9,rate7,b.p8,b.p17,mn,b.n0,fan72,b.n1,b.p11,cut]

theorem fitF64x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have rate0:=prices ⟨35266273,2633261,-30632811,6980509,8336497,-15316406,-2944634,0,2587473,10281452,0,5000000000,-5662033,20,337428,0,143746⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capF64rangex65⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨32402856,16200099,-25212982,5595685,7011406,6939190,-2429754,1178919,2153049,50,0,5000000000,-4877768,20,322372,0,119611⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70F64u354w0⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨34911842,2456046,-30632811,6982769,8334237,-5032273,-2950296,0,2585462,50,0,5000000000,-5653392,20,336105,0,143634⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70F64u360⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨67687430,28840483,-38132058,5780003,25033018,-10426111,-11559606,-6204510,1371013,50,0,5000000000,-5265997,20,745277,0,76165⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planF64gapx66⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨22557412,6278831,-25316356,5656995,7001783,-4221496,-2346552,0,2155822,50,0,5000000000,-4830350,20,309362,0,119765⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceF64areai0b0x68⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p1⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices _ ratedF64x72
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨380730093,109819379,-415363107,91827719,115854784,-147998317,-38161470,0,34896208,0,0,5000002400,-78643705,320,5118518,0,1947018⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF64x0x60⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨1271269658,1015172944,-1211290587,302142515,706380473,-605645304,-292000284,-119596666,100051681,267091658,0,5000000000,-268791915,35337996,25509784,0,5558427⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF64x1x60⟩
 norm_num[Line53.total,Line53.offset] at rate8
 have rate9:=prices ⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_0_63⟩
 norm_num[Line53.total,Line53.offset] at rate9
 have rate10:=prices ⟨313513874,156757107,-245700146,54133908,68716764,-122850073,-22681936,0,20827349,81661753,0,150000500,-47191225,0,3119778,0,1157072⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_1_63⟩
 norm_num[Line53.total,Line53.offset] at rate10
 have rate11:=prices ⟨921810308,360905324,-526093084,201980718,233167213,-435147331,-78871641,0,65472412,50,0,150000500,-165066338,0,11187493,2920647,3718483⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_2_63⟩
 norm_num[Line53.total,Line53.offset] at rate11
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate9,fee,band.xx,b.p8,rate11,b.p15,mn,b.p17,b.p9,gate.short41b,b.n3,b.p10,band.cap,rate5,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate9,fee,band.xx,rate11,b.n3,b.p8,mn,b.p9,b.p15,cut,band.cap,b.p10,gate.short41b,rate5,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p10,fee,w5x1,b.p9,b.p11,gate.short63,b.p17,gate.cross15,b.p15,b.p8,b.n1,b.n0,w5x0,rate1,mn]
   ·linarith only[band.cc,b.p10,fee,b.p15,b.p16,b.p11,b.p8,b.n1,gate.short63,mn,rate1,b.n0,gate.cross15,w5x1,b.p9,w5x2,b.r0]
   ·linarith only[band.cc,fee,band.xx,b.p11,b.n0,b.p10,rate11,b.p9,b.p14,w5x0,b.p15,b.n1,b.p17,b.p8,rate7,band.cap,gate.short41b]
   ·linarith only[band.cc,b.p10,fee,b.p9,b.p8,b.p15,gate.short63,mn,b.p16,b.n0,b.n1,b.p11,rate10,rate6,w5x2,b.r0]
  ·rw[max_eq_right cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p8,fee,b.p11,rate1,b.n0,b.n1,gate.cross15,gate.short63,w5x0,b.p9,cut,b.p15,w5x1,b.p10,mn]
   ·linarith only[band.cc,fee,gate.short63,b.n1,b.p15,b.p8,mn,w5x2,b.p9,cut,gate.cross15,b.n0,w5x1,rate1,b.p11,b.p10]
   ·linarith only[band.cc,fee,band.xx,mn,gate.short41b,b.p10,rate11,b.n1,b.p11,b.n0,b.p17,b.p15,b.p9,b.p8,band.cap,rate7,w5x0]
   ·linarith only[band.cc,b.p8,fee,gate.short63,b.n1,b.p15,mn,w5x2,b.p9,b.n0,b.p11,rate10,b.p10,rate6,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate9,fee,b.r0,rate6,b.p15,b.p14,b.p17,fan72,b.p9,rate8,b.p11,b.p16,b.p10,band.cap,rate3,b.n3]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate9,fee,rate6,b.n3,b.p8,mn,b.p9,fan72,b.p15,cut,band.cap,b.p10,rate8,rate3,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate4,fee,gate.short41b,rate6,b.p15,rate7,b.p17,b.p9,mn,b.p8,b.p10,band.cap,rate2,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate4,fee,rate6,gate.short41b,b.p8,b.p9,rate7,b.p15,cut,band.cap,b.p10,mn,rate2,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate5,fee,rate10,rate6,b.p11,mn,b.p15,fan72,b.p9,b.p8,b.n0,b.p16,b.p10,band.cap,rate3,b.r0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate5,fee,rate6,rate10,b.p8,mn,b.p9,fan72,b.p15,cut,band.cap,b.p10,b.n0,rate3,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p14,fee,rate9,rate6,b.p11,b.p8,b.p15,fan72,b.p9,rate8,rate7,b.p16,b.p10,band.cap,rate3,b.r0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate9,fee,rate6,b.n3,b.p8,mn,b.p9,fan72,b.p15,cut,band.cap,b.p10,rate8,rate3,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate9,fee,b.p8,rate6,b.p11,b.p14,b.p15,fan72,b.p9,rate8,b.n3,b.p16,b.p10,band.cap,rate3,b.r0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate9,fee,rate6,b.n3,b.p8,mn,b.p9,fan72,b.p15,cut,band.cap,b.p10,rate8,rate3,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p10,gate.short63,rate6,w5x1,b.p9,b.p8,b.r0,b.p16,b.p15,gate.cross15,mn,b.p11,b.n0,w5x0,rate1,fee]
   ·linarith only[band.cc,b.p10,gate.short63,b.p15,b.p16,b.p11,b.p8,fee,b.n0,w5x1,mn,rate1,gate.cross15,b.p9,rate6,w5x2,b.r0]
   ·linarith only[band.cc,fee,band.xx,b.p11,b.n0,b.p10,rate11,b.p9,b.p14,w5x0,b.p15,b.n1,b.p17,b.p8,rate7,band.cap,gate.short41b]
   ·linarith only[band.cc,b.p10,fee,b.p9,b.p15,rate10,mn,b.p16,b.n0,gate.short41b,rate0,b.p8,b.p11,rate6,w5x2,b.r0]
  ·rw[max_eq_right cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p8,gate.short63,b.p11,fee,gate.cross15,b.n0,mn,w5x0,b.p9,cut,b.p15,w5x1,rate6,b.p10,rate1]
   ·linarith only[band.cc,gate.short63,b.n0,b.p15,b.p8,mn,w5x2,b.p9,cut,rate1,gate.cross15,w5x1,fee,rate6,b.p11,b.p10]
   ·linarith only[band.cc,fee,band.xx,mn,gate.short41b,b.p10,rate11,b.n1,b.p11,b.n0,b.p17,b.p15,b.p9,b.p8,band.cap,rate7,w5x0]
   ·linarith only[band.cc,b.p8,fee,rate0,b.n0,b.p15,rate10,w5x2,b.p9,b.p11,mn,b.p10,rate6,gate.short41b,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate11,fee,band.xx,b.p17,b.p11,mn,b.r2,band.cap,fan72,b.p9,b.p13,b.n1,b.n0,b.p16,rate7,rate3,b.r0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate11,fee,band.xx,b.n0,band.cap,b.p8,mn,b.p9,fan72,b.p17,cut,rate7,b.n1,rate3,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate11,band.xx,band.cap,rate9,b.p11,mn,b.r2,b.p17,b.p9,b.p13,gate.short41b,b.r0,b.p16,fee,rate5,b.n3]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate11,band.xx,band.cap,rate9,b.n3,b.p8,mn,b.p15,b.p17,cut,fee,b.p10,gate.short41b,rate5,b.p11]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p10,fee,w5x1,gate.cross15,b.p9,b.p8,mn,rate1,b.p17,b.n0,b.n1,b.p15,w5x0,b.p11,gate.short63]
   ·linarith only[gate.short63,b.p10,fee,b.p15,b.p16,w5x1,b.n1,band.cc,mn,b.p8,b.n0,b.r0,b.p11,b.p9,w5x2,gate.cross15,rate1]
   ·linarith only[band.cc,fee,band.xx,b.p11,b.n0,b.p10,rate11,b.p9,b.p14,w5x0,b.p15,b.n1,b.p17,b.p8,rate7,band.cap,gate.short41b]
   ·linarith only[band.cc,b.p10,fee,b.p9,b.p17,w5x2,gate.short63,mn,b.n0,rate10,b.n1,b.p15,b.p8,rate6,b.p11]
  ·rw[max_eq_right cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p8,gate.short63,b.p11,cut,b.n1,mn,fee,rate1,b.p9,w5x0,b.p15,gate.cross15,w5x1,b.p10,b.n0]
   ·linarith only[band.cc,gate.short63,fee,b.n1,b.p15,b.p8,mn,gate.cross15,b.p9,b.n0,rate1,cut,w5x1,w5x2,b.p11,b.p10]
   ·linarith only[band.cc,fee,band.xx,mn,gate.short41b,b.p10,rate11,b.n1,b.p11,b.n0,b.p17,b.p15,b.p9,b.p8,band.cap,rate7,w5x0]
   ·linarith only[band.cc,b.p8,fee,gate.short63,b.n1,b.p15,mn,b.p9,w5x2,b.p11,rate10,b.p10,rate6,b.n0,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,rate11,fee,band.xx,b.p17,b.p11,mn,b.r2,band.cap,fan72,b.p9,b.p13,b.n1,b.n0,b.p16,rate7,rate3,b.r0]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,rate11,fee,band.xx,b.n0,band.cap,b.p8,mn,b.p9,fan72,b.p17,cut,rate7,b.n1,rate3,b.p11]

theorem fitF128x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine (by decide)
 have rate0:=prices ⟨31253521,15626886,-24569925,5493721,6791841,-12284962,-2111486,0,2125247,50,0,5000000000,-4785072,20,310782,0,118067⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certF128fresh428 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨67103848,28548717,-37845610,5713127,24868432,-10310571,-11425853,-6233022,1256697,50,0,5000000000,-5260980,20,791655,0,69814⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planF128gapx66 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices _ ratedF128x72
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF128x1x60 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨31351801,15676026,-24569925,5558361,6727201,-4140335,-2111486,0,2155547,50,0,5000000000,-4839612,20,311792,0,119750⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stF128highx65 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨32703153,1351701,-29139949,6711650,7858924,-4773312,-2588584,0,2485638,50,0,5000000000,-5634475,20,372970,0,138088⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stF128range0x64 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate7
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p10,fee,rate4,b.r0,b.p8,b.p11,b.p9,mn,b.p16,fine,b.n3,band.cap,b.n0,gate.short41b,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p8,fee,cut,b.p15,fine,b.n0,mn,rate4,band.cap,b.p9,b.p11,gate.short41b,b.n3,b.p10]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station128x72 band with ⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5,w5x6⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩
   ·linarith only[w5x3,fee,gate.short63,b.r0,b.p11,w5x0,rate4,b.p16,b.p8,w5x1,b.n0,rate2,b.p10,b.p15,b.p14,b.p9]
   ·linarith only[w5x3,fee,rate4,b.r0,gate.short63,b.p9,w5x0,b.p16,b.p8,w5x4,b.n0,rate2,b.p10,b.p11,w5x2,b.p15]
   ·linarith only[band.cc,w5x3,fee,rate4,b.r0,b.p11,b.p9,w5x2,b.p16,b.p8,w5x4,b.n0,rate2,b.p10,gate.short63,b.p15]
   ·linarith only[band.cc,fee,b.p11,rate2,w5x5,w5x0,rate4,b.p15,b.p9,b.p17,b.n0,b.p10,gate.short63,w5x4,b.p8]
   ·linarith only[rate4,gate.short63,b.p11,rate2,w5x5,w5x3,fee,b.p15,b.p9,b.p17,b.n0,b.p10,band.cc,mn,b.p8]
   ·linarith only[band.cc,fee,gate.short63,b.p11,rate2,w5x5,w5x3,rate4,b.p15,b.p9,b.p17,b.n0,b.p10,w5x4,b.p8]
   ·linarith only[band.cc,fee,gate.short63,w5x3,b.p11,rate2,w5x5,b.p8,rate4,b.p15,mn,b.p17,b.p9,b.n0,b.p10]
   ·linarith only[band.cc,fee,rate4,w5x3,b.p11,rate2,w5x5,b.p8,b.p15,w5x6,b.p17,b.p9,b.n0,gate.short63,b.p10]
   ·linarith only[band.cc,w5x1,fee,rate4,rate0,b.p11,rate2,b.p8,b.p15,mn,b.p17,b.p9,b.n0,gate.short63,b.p10]
   ·linarith only[band.cc,w5x1,fee,rate4,rate0,b.p11,rate2,b.p8,b.p15,mn,b.p17,b.p9,b.n0,gate.short63,b.p10]
   ·linarith only[band.cc,fee,rate4,gate.short63,b.p8,fine,mn,b.p9,b.p11,rate2,rate0,b.p10,b.p15,b.p17,w5x1]
  ·rw[max_eq_right cut] at fee
   rcases station128x72 band with ⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5,w5x6⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩
   ·linarith only[w5x3,mn,fee,cut,b.p11,w5x1,rate2,b.n0,rate4,b.p8,w5x0,gate.short63,b.p9,b.p15,b.p10]
   ·linarith only[w5x3,gate.short63,fee,cut,b.p11,w5x4,b.n0,rate4,b.p8,w5x0,w5x2,rate2,b.p9,b.p15,b.p10]
   ·linarith only[band.cc,rate4,fee,mn,b.p11,cut,b.n0,gate.short63,b.p8,w5x0,w5x4,rate2,b.p9,b.p15,b.p10]
   ·linarith only[band.cc,fee,w5x4,w5x0,b.p9,b.p11,rate4,b.p10,w5x5,b.p8,gate.short63,rate2,b.p15,b.n0,cut]
   ·linarith only[band.cc,fee,w5x4,w5x3,b.p9,b.p11,rate4,b.p10,w5x5,b.p8,gate.short63,rate2,b.p15,b.n0,cut]
   ·linarith only[band.cc,fee,w5x4,w5x3,b.p9,w5x5,b.p11,b.p10,rate4,b.p8,cut,rate2,gate.short63,b.n0,b.p15]
   ·linarith only[band.cc,gate.short63,fee,mn,w5x3,b.p9,w5x5,b.p11,b.p10,rate4,b.p8,cut,rate2,b.p15,b.n0]
   ·linarith only[band.cc,gate.short63,fee,w5x3,b.p9,w5x6,b.p11,b.p14,b.p10,rate4,b.p8,cut,rate2,b.p15,b.n0]
   ·linarith only[band.cc,w5x1,fee,mn,rate0,b.p9,b.p11,rate2,b.p10,b.p15,b.p8,cut,gate.short63,rate4,b.n0]
   ·linarith only[band.cc,w5x1,fee,mn,rate0,b.p9,b.p11,rate2,b.p10,b.p15,b.p8,cut,gate.short63,rate4,b.n0]
   ·linarith only[band.cc,b.p10,fee,fine,gate.short63,b.p8,rate2,rate4,mn,b.p15,b.p11,rate0,w5x1,cut,b.p9]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p10,fee,rate4,b.r0,b.p11,b.p9,b.p17,fan72,b.p16,fine,b.n3,band.cap,rate3,rate5,b.p15,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p8,fee,cut,b.p15,b.p14,mn,rate3,b.p11,fan72,rate4,band.cap,b.p9,rate5,b.n3,b.p10]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p10,fee,rate4,b.p8,rate6,b.p9,b.p15,mn,b.p11,b.n0,band.cap,rate0,gate.short63,b.p17]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p8,fee,cut,b.p15,mn,b.n0,rate6,rate4,band.cap,b.p9,b.p11,rate0,gate.short63,b.p10]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p10,fee,rate4,b.p11,b.p8,band.cap,b.p17,rate3,b.n0,rate6,b.p9,rate0,b.p15,fan72,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p8,fee,b.p11,b.p15,mn,fan72,cut,b.n0,rate3,rate4,band.cap,b.p9,rate6,rate0,b.p10]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p10,fee,rate4,b.r0,b.p11,b.p9,b.p17,fan72,b.p16,fine,b.n3,band.cap,rate3,rate5,b.p15,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p8,fee,cut,b.p15,b.p11,mn,rate3,rate5,fan72,b.p14,band.cap,b.p9,rate4,b.n3,b.p10]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p10,fee,rate4,b.r0,b.p11,b.p9,b.p17,fan72,b.p16,fine,b.n3,band.cap,rate3,rate5,b.p15,b.p14]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p8,fee,cut,b.p15,fine,mn,rate3,rate5,fan72,rate4,band.cap,b.p9,b.p11,b.n3,b.p10]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p10,fee,b.r0,rate7,b.p8,b.p11,b.p9,gate.short63,b.p16,rate4,band.cap,fine,mn,b.p15,b.n0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p8,fee,cut,b.p15,b.n0,fine,rate7,rate4,band.cap,b.p9,b.p11,mn,gate.short63,b.p10]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,rate4,b.r2,b.r0,rate3,band.cap,fine,b.p13,b.p9,b.p16,mn,rate0,b.n0,rate1,b.p11,fan72]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p8,fee,b.p9,cut,fan72,mn,b.n0,rate4,rate0,b.p17,fine,rate7,b.p11,rate3]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,rate4,b.r2,b.p9,b.p17,mn,b.p13,b.r0,b.p16,fine,b.n3,rate0,b.n0,gate.short41b,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p8,fee,b.p15,cut,b.p11,mn,b.n0,rate0,fine,rate4,b.p17,gate.short41b,b.n3,b.p10]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station128x72 band with ⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5,w5x6⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩
   ·linarith only[w5x3,b.n1,fee,gate.short63,b.r0,b.p11,b.p9,b.p14,b.p16,b.p8,w5x1,b.n0,b.p10,b.p15,mn,rate2]
   ·linarith only[w5x3,b.n1,fee,b.r0,b.p11,b.p9,w5x0,b.p16,b.p8,w5x4,gate.short63,b.n0,b.p10,b.p15,b.p14,rate2]
   ·linarith only[band.cc,b.n1,fee,b.r0,b.p11,b.p9,w5x2,b.p16,b.p8,w5x4,gate.short63,b.n0,b.p10,b.p15,w5x3,rate2]
   ·linarith only[band.cc,fee,gate.short63,b.r0,b.p11,w5x5,w5x0,rate2,b.p15,b.p9,b.p16,b.n0,b.p10,b.n1,w5x4,b.p8]
   ·linarith only[fee,gate.short63,band.cc,b.p11,w5x5,w5x3,rate2,b.p15,b.p9,b.r0,b.p16,b.n0,b.p10,b.n1,mn,b.p8]
   ·linarith only[band.cc,fee,gate.short63,b.p11,w5x5,w5x3,rate2,b.p15,b.p9,b.r0,b.p16,b.n0,b.n1,b.p10,w5x4,b.p8]
   ·linarith only[band.cc,fee,gate.short63,w5x3,b.p11,w5x5,b.p8,b.p15,rate2,b.r0,b.p9,b.n0,mn,b.p10,b.n1,b.p16]
   ·linarith only[band.cc,fee,b.r0,w5x3,b.p11,w5x5,b.p8,b.p15,rate2,w5x6,b.p9,b.n0,gate.short63,b.p10,b.p16,b.n1]
   ·linarith only[band.cc,w5x1,fee,b.r0,b.n1,b.p11,b.p8,b.p15,rate2,mn,b.p9,b.n0,gate.short63,b.p10,rate0,b.p16]
   ·linarith only[band.cc,w5x1,fee,b.r0,b.n1,b.p11,b.p8,b.p15,rate2,mn,b.p9,b.n0,gate.short63,b.p10,rate0,b.p16]
   ·linarith only[band.cc,b.p8,fee,b.n1,gate.short63,fine,b.p9,rate0,b.p16,b.n0,mn,b.p11,b.p10,b.p15,b.r0,w5x1]
  ·rw[max_eq_right cut] at fee
   rcases station128x72 band with ⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5,w5x6⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩
   ·linarith only[w5x3,mn,fee,cut,b.p11,gate.short63,w5x1,b.n1,b.n0,b.p8,w5x0,rate2,b.p9,b.p15,b.p10]
   ·linarith only[w5x3,rate2,fee,cut,gate.short63,w5x4,b.n0,b.n1,b.p8,w5x0,w5x2,b.p11,b.p9,b.p15,b.p10]
   ·linarith only[band.cc,fee,mn,gate.short63,rate2,b.n0,b.p11,b.n1,b.p8,w5x2,w5x4,cut,b.p9,b.p15,b.p10]
   ·linarith only[band.cc,fee,w5x4,w5x3,b.p9,b.n1,b.p11,b.p10,w5x5,b.p8,b.p15,cut,rate2,b.n0,gate.short63]
   ·linarith only[band.cc,fee,w5x4,w5x3,b.p9,b.n1,b.p11,b.p10,w5x5,b.p8,b.p15,cut,rate2,b.n0,gate.short63]
   ·linarith only[band.cc,cut,fee,w5x4,w5x3,b.p9,w5x5,b.p11,b.n1,b.p10,b.p8,b.p15,rate2,b.n0,gate.short63]
   ·linarith only[band.cc,cut,fee,w5x4,w5x3,b.p9,w5x5,b.p11,b.n1,b.p10,b.p8,b.p15,rate2,b.n0,gate.short63]
   ·linarith only[band.cc,cut,fee,w5x4,w5x3,b.p9,w5x6,b.p11,b.n1,b.p10,b.p8,b.p15,rate2,b.n0,gate.short63]
   ·linarith only[band.cc,w5x1,fee,rate0,rate2,b.n1,b.p11,b.p10,b.p9,b.p8,b.p15,cut,mn,b.n0,gate.short63]
   ·linarith only[band.cc,w5x1,fee,rate0,rate2,b.n1,b.p11,b.p10,b.p9,b.p8,b.p15,cut,mn,b.n0,gate.short63]
   ·linarith only[band.cc,b.p10,fee,fine,b.n1,b.p8,b.n0,b.p9,mn,cut,b.p11,w5x1,rate0,b.p15,gate.short63]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,fee,rate4,b.r2,b.r0,rate3,band.cap,fine,b.p13,b.p9,b.p16,mn,rate0,b.n0,rate1,b.p11,fan72]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,b.p8,fee,b.p9,cut,fan72,mn,b.n0,rate4,rate0,b.p17,fine,rate7,b.p11,rate3]

theorem fitF256x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine256 (by decide)
 have rate0:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨67103848,28548717,-37845610,5713127,24868432,-10310571,-11425853,-6233022,1256697,50,0,5000000000,-5260980,20,791655,0,69814⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planF128gapx66 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices _ ratedF256x72
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF128x1x60 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,rate3,b.n3,b.p8,b.p9,b.p17,gate.short41b,b.n0,b.p11,b.p15,b.p14,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,rate3,b.p10,b.p8,b.p14,b.p9,mn,b.p15,b.n3,cut,b.p11,gate.short41b,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p256 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
   ·linarith only[w2x3,b.p17,fee,w2x0,rate1,w2x1,b.p11,rate3,b.p9,b.p15,b.n0,b.p10,gate.short63,b.p14,b.p8]
   ·linarith only[w2x3,b.p17,fee,gate.short63,w2x0,rate1,w2x1,b.p11,rate3,b.p9,b.p15,b.n0,b.p10,b.p14,b.p8]
   ·linarith only[band.cc,b.p17,fee,gate.short63,w2x0,rate1,w2x1,b.p11,rate3,mn,b.p9,b.p15,b.n0,b.p10,b.p8]
   ·linarith only[band.cc,b.p9,fee,rate3,b.p8,w2x2,rate1,b.p11,mn,gate.short63,b.p15,b.n0,w2x0,b.p17,b.p10]
   ·linarith only[band.cc,b.p9,fee,rate3,b.p8,w2x2,rate1,b.p17,mn,gate.short63,b.p15,b.n0,w2x0,b.p10,b.p11]
   ·linarith only[band.cc,fee,rate3,gate.short63,b.n0,b.p11,w2x2,rate1,b.p17,b.p8,b.p9,w2x0,b.p10,b.p15,mn]
   ·linarith only[band.cc,fee,rate3,b.r0,gate.short63,fine,b.p15,b.n1,b.n0,mn,b.p9,w2x0,b.p10,b.p8,b.p11,b.p16]
  ·rw[max_eq_right cut] at fee
   rcases band.p256 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
   ·linarith only[b.p11,fee,cut,w2x0,w2x2,w2x3,w2x1,b.p10,rate1,b.p9,b.n0,rate3,gate.short63,b.p15,b.p8]
   ·linarith only[w2x3,fee,w2x2,w2x0,b.p11,w2x1,rate1,b.p10,b.p9,b.n0,rate3,b.p15,gate.short63,cut,b.p8]
   ·linarith only[band.cc,fee,mn,w2x0,gate.short63,w2x1,b.p10,b.p9,b.n0,rate3,b.p15,cut,rate1,b.p11,b.p8]
   ·linarith only[band.cc,fee,mn,w2x0,b.p15,b.p9,w2x2,b.p10,rate1,gate.short63,b.n0,cut,rate3,b.p11,b.p8]
   ·linarith only[band.cc,fee,rate1,w2x0,b.p15,b.p8,w2x2,b.n0,b.p10,gate.short63,rate3,b.p9,cut,b.p11,mn]
   ·linarith only[band.cc,b.p9,fee,gate.short63,b.p8,w2x0,mn,rate1,b.n0,b.p10,cut,rate3,b.p15,b.p11,w2x2]
   ·linarith only[band.cc,b.p8,fee,b.p11,fine,rate3,b.p15,b.n0,mn,b.p10,b.n1,cut,gate.short63,w2x0,b.p9]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,rate3,b.p16,b.n3,b.p9,b.r0,b.p15,rate2,rate4,b.p8,fan72,b.p11,b.p14,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,rate3,b.p10,b.p8,b.p14,b.p9,mn,b.p15,b.n3,cut,b.p11,fan72,rate2,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,rate3,band.cap,b.p8,b.p9,b.p17,gate.short63,rate1,b.n0,b.p11,b.p15,b.p14,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,rate3,b.p10,b.p8,b.p14,b.p9,mn,b.p15,band.cap,cut,gate.short63,b.p11,rate1,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,rate3,b.p16,rate1,b.p9,b.r0,b.p15,rate2,b.n0,b.p8,fan72,b.p11,mn,b.p10,b.n1]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,rate3,b.p10,b.p8,b.n1,b.p9,mn,b.p15,rate1,cut,b.p11,fan72,rate2,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,rate3,b.p16,b.n3,b.p9,b.r0,b.p15,rate2,rate4,b.p8,fan72,b.p11,b.p14,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,rate3,b.p10,b.p8,b.p14,b.p9,mn,b.p15,b.n3,cut,b.p11,fan72,rate2,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,rate3,b.p16,b.n3,b.p9,b.r0,b.p15,rate2,rate4,b.p8,fan72,b.p11,b.p14,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,rate3,b.p10,b.p8,b.p14,b.p9,mn,b.p15,b.n3,cut,b.p11,fan72,rate2,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,rate3,b.p16,gate.short63,b.p8,b.p9,b.r0,band.cap,rate1,b.n0,b.p11,b.p15,b.p14,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,rate3,b.p10,b.p8,b.p14,b.p9,mn,b.p15,gate.short63,cut,band.cap,b.p11,rate1,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.n1,fee,rate3,b.p16,rate1,b.p13,b.p9,b.r0,rate0,rate2,band.cap,fan72,b.p11,b.n0,mn,b.r2]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.n1,fee,rate3,b.p8,b.n0,b.p9,mn,b.p17,rate1,cut,b.p11,fan72,rate2,band.cap]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.n1,fee,rate3,b.p16,b.n3,b.p13,b.p9,b.r0,b.p17,gate.short41b,fine,b.p11,b.n0,mn,b.r2]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,rate3,b.p10,b.p11,b.n0,b.p15,mn,b.p17,b.n3,cut,gate.short41b,b.p8,b.n1,fine]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,rate3,band.cap,b.p8,b.p9,b.p17,b.n1,rate1,b.n0,b.p11,b.p15,mn,b.p10,gate.short63]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,rate3,b.p10,b.p8,mn,b.p9,b.n0,b.p15,band.cap,cut,b.n1,b.p11,rate1,gate.short63]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,b.n1,fee,rate3,b.p16,rate1,b.p13,b.p9,b.r0,rate0,rate2,band.cap,fan72,b.p11,b.n0,mn,b.r2]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,b.n1,fee,rate3,b.p8,b.n0,b.p9,mn,b.p17,rate1,cut,b.p11,fan72,rate2,band.cap]

theorem fitF512x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine512 (by decide)
 have rate0:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨67103848,28548717,-37845610,5713127,24868432,-10310571,-11425853,-6233022,1256697,50,0,5000000000,-5260980,20,791655,0,69814⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planF128gapx66 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices _ ratedF512x72
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF128x1x60 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.n3,b.p8,b.p9,b.n0,b.p17,b.p14,b.p11,gate.short41b,b.p15,rate3,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,rate3,b.p10,b.n3,b.p15,b.p14,gate.short41b,b.p9,mn,cut,b.p11,b.p8,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p512 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
   ·linarith only[w2x3,b.p17,fee,rate3,w2x0,b.p11,rate1,w2x1,b.p8,b.p9,gate.short63,b.n0,b.p10,b.p15,b.p14]
   ·linarith only[w2x3,b.p9,fee,rate3,w2x0,b.p11,rate1,w2x1,b.n0,b.p14,b.p15,b.p17,b.p8,gate.short63,b.p10]
   ·linarith only[band.cc,b.p9,fee,rate3,b.p17,b.p15,w2x1,rate1,b.p11,w2x0,mn,gate.short63,b.n0,b.p10,b.p8]
   ·linarith only[band.cc,fee,rate3,w2x0,b.p11,b.n0,w2x2,b.n1,b.p8,gate.short63,w2x1,b.p9,b.p17,b.p10,b.p15]
   ·linarith only[gate.short63,fee,rate3,w2x0,band.cc,b.n0,fine,b.n1,b.p8,mn,b.p9,b.p17,b.p10,b.p11,b.p15]
  ·rw[max_eq_right cut] at fee
   rcases band.p512 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
   ·linarith only[w2x3,fee,rate3,w2x0,b.p11,w2x1,b.p9,b.p10,rate1,mn,b.p8,b.p15,gate.short63,b.n0,cut]
   ·linarith only[w2x3,fee,w2x2,w2x0,rate3,rate1,w2x1,b.p10,gate.short63,b.p15,b.p9,b.p11,cut,b.p8,b.n0]
   ·linarith only[band.cc,b.p9,fee,gate.short63,w2x0,w2x1,mn,b.p10,rate3,rate1,cut,b.p15,b.p11,b.n0,b.p8]
   ·linarith only[band.cc,fee,w2x1,b.p8,gate.short63,b.p11,rate3,w2x0,b.p10,cut,b.p9,b.p15,w2x2,b.n1,b.n0]
   ·linarith only[gate.short63,b.p8,fee,b.p11,fine,mn,b.n0,rate3,b.p10,b.p15,cut,w2x0,b.p9,band.cc,b.n1]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p16,b.n3,b.p8,b.p9,b.r0,b.p15,b.p14,rate4,rate2,fan72,b.p11,rate3,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,rate3,b.p10,b.n3,b.p15,b.p14,rate2,b.p9,mn,cut,b.p11,fan72,b.p8,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,gate.short63,fee,b.p8,b.p9,b.n0,b.p17,b.p14,b.p11,fine,b.n1,b.p15,rate3,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,gate.short63,fee,rate3,b.p10,b.p15,b.p14,fine,b.p9,mn,cut,b.p11,b.n1,b.p8,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.n1,fee,fine,b.p8,b.p9,b.n0,b.p17,b.p14,b.p11,rate2,fan72,b.p15,rate3,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.n1,fee,rate3,b.p10,fine,b.p15,b.p14,rate2,b.p9,mn,cut,b.p11,fan72,b.p8,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p16,b.n3,b.p8,b.p9,b.r0,b.p15,b.p14,rate4,rate2,fan72,b.p11,rate3,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,rate3,b.p10,b.n3,b.p15,b.p14,rate2,b.p9,mn,cut,b.p11,fan72,b.p8,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p16,b.n3,b.p8,b.p9,b.r0,b.p15,b.p14,rate4,rate2,fan72,b.p11,rate3,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,rate3,b.p10,b.n3,b.p15,b.p14,rate2,b.p9,mn,cut,b.p11,fan72,b.p8,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,fine,b.p16,gate.short63,b.p8,b.p9,b.n0,b.r0,b.p14,b.p11,b.n1,b.p15,rate3,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,rate3,b.p10,gate.short63,b.p15,b.p14,b.n1,b.p9,mn,cut,fine,b.p11,b.p8,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,b.p16,fine,b.r0,b.p13,b.p9,b.n0,rate0,b.n1,b.p14,rate2,fan72,b.p11,rate3,mn,b.r2]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.n1,fee,rate3,fine,b.p17,b.n0,rate2,b.p9,mn,cut,b.p11,fan72,b.p8,b.p14]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,gate.short41b,b.p16,b.n3,b.r0,b.p13,b.p9,b.n0,b.p17,b.n1,fine,b.p11,rate3,mn,b.r2]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,rate3,b.p10,b.n3,b.p17,b.n0,fine,b.p15,mn,cut,gate.short41b,b.n1,b.p11,b.p8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,gate.short63,fee,b.p8,b.p9,b.n0,b.p17,b.p14,b.p11,fine,b.n1,b.p15,rate3,b.p10,mn]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,gate.short63,fee,rate3,b.p10,b.p15,b.p14,fine,b.p9,b.n0,cut,b.p11,b.n1,b.p8,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,fee,b.p16,fine,b.r0,b.p13,b.p9,b.n0,rate0,b.n1,b.p14,rate2,fan72,b.p11,rate3,mn,b.r2]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,b.n1,fee,rate3,fine,b.p17,b.n0,rate2,b.p9,mn,cut,b.p11,fan72,b.p8,b.p14]

theorem fitF1024x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine512 (by decide)
 have rate0:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨67103848,28548717,-37845610,5713127,24868432,-10310571,-11425853,-6233022,1256697,50,0,5000000000,-5260980,20,791655,0,69814⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planF128gapx66 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF128x1x60 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨220248125,177328338,-412225163,91945610,114167921,-206112891,-36814070,0,33897631,0,0,5000002400,-78498751,320,5232379,0,1972661⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF128x2x60 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨32703153,1351701,-29139949,6711650,7858924,-4773312,-2588584,0,2485638,50,0,5000000000,-5634475,20,372970,0,138088⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stF128range0x64 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨31351801,15676026,-24569925,5618007,6667555,-12284962,-2095471,0,2143674,16400447,0,5000000000,-4903215,20,332640,0,119090⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperF1280x66 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate6
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p1024 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|w2x0
   ·linarith only[w2x3,w2x1,fee,rate5,w2x2,b.n3,gate.short41b,b.p8,b.p11,w2x0,rate2,b.p10,b.p9,b.p17,b.p15]
   ·linarith only[band.cc,fee,b.n3,gate.short41b,b.p16,rate5,b.p8,mn,b.p11,b.p10,b.r0,fine,b.p9,b.p15,rate2,w2x0]
  ·rw[max_eq_right cut] at fee
   rcases band.p1024 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|w2x0
   ·linarith only[w2x3,w2x1,fee,gate.short41b,b.p10,mn,b.p15,b.p14,b.n3,b.p9,rate2,rate5,cut,b.p11,b.p8]
   ·linarith only[band.cc,fee,b.n3,gate.short41b,b.p9,rate5,rate2,b.p15,b.p10,b.p11,fine,cut,mn,b.p8,w2x0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p1024 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|w2x0
   ·linarith only[w2x3,w2x1,fee,gate.short63,rate5,w2x0,rate0,b.n0,b.p8,b.p11,w2x2,b.p10,b.p9,b.p17,b.p15]
   ·linarith only[band.cc,fee,rate5,b.r0,b.p16,rate0,b.p8,mn,b.p11,rate6,b.p10,gate.short63,fine,b.p9,b.p15,w2x0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,mn,cut,b.p10,gate.short63,b.p14,b.p15,b.p8,b.p9,rate0,b.p11,rate5,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p17,b.r0,rate5,b.p9,b.p16,b.p14,mn,fan72,b.n3,b.p15,b.p10,rate3,rate1,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,mn,cut,b.p10,rate1,b.p14,b.p15,b.p8,b.p9,b.n3,b.p11,rate5,fan72,rate3]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[fine,fee,gate.short63,b.p15,gate.short41b,b.r0,rate5,b.p9,b.p16,b.p14,mn,rate0,b.p11,b.p10,band.cc,b.p8]
  ·rw[max_eq_right cut] at fee
   linarith only[fine,fee,mn,cut,b.p10,band.cc,b.p14,b.p15,b.p8,b.p9,rate0,gate.short41b,b.p11,gate.short63,rate5]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p17,b.p11,rate5,b.p9,b.p14,mn,rate1,fan72,b.p15,b.p10,rate0,b.n0,b.p8]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,mn,cut,b.p10,b.n0,b.p14,b.p15,b.p8,b.p9,fan72,b.p11,rate5,rate1,rate0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p17,b.r0,rate5,b.p9,b.p16,b.p14,mn,fan72,b.n3,b.p15,b.p10,rate3,rate1,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,mn,cut,b.p10,rate1,b.p14,b.p15,b.p8,b.p9,b.n3,b.p11,rate5,fan72,rate3]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p17,b.r0,rate5,b.p9,b.p16,b.p14,mn,fan72,b.n3,b.p15,b.p10,rate3,rate1,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,mn,cut,b.p10,rate1,b.p14,b.p15,b.p8,b.p9,b.n3,b.p11,rate5,fan72,rate3]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,gate.short63,fee,b.p15,b.r0,rate5,b.p9,b.p16,b.p14,mn,rate0,b.p11,b.p10,gate.short41b,fine,b.p8]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,gate.short63,fee,mn,cut,b.p10,fine,b.p14,b.p15,b.p8,b.p9,rate0,b.p11,rate5,gate.short41b]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.r2,rate5,rate1,mn,b.p9,b.p16,rate6,b.n0,fan72,b.p13,b.p11,rate3,rate2,b.r0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,mn,cut,rate2,fan72,b.p17,b.p8,b.p9,rate1,b.p11,rate6,b.n0,rate3]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[rate4,fine,b.r2,b.p17,gate.short41b,b.r0,band.cc,b.p9,b.p16,mn,b.n0,b.p13,b.n3,b.p11,fee,rate2]
  ·rw[max_eq_right cut] at fee
   linarith only[rate4,fine,mn,cut,b.p10,rate2,b.p17,b.p8,b.p15,b.n3,gate.short41b,b.p11,band.cc,b.n0,fee]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p15,gate.short63,b.p9,b.p16,b.p14,b.n0,b.n1,b.r0,b.p11,b.p10,rate0,mn,b.p8]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,b.n0,cut,b.p10,mn,b.p14,b.p15,b.p8,b.p9,gate.short63,b.n1,b.p11,rate0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,fine,fee,b.r2,rate5,rate1,mn,b.p9,b.p16,rate6,b.n0,fan72,b.p13,b.p11,rate3,rate2,b.r0]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,fine,fee,mn,cut,rate2,fan72,b.p17,b.p8,b.p9,rate1,b.p11,rate6,b.n0,rate3]

theorem fitF2048x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine2048 (by decide)
 have rate0:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨67103848,28548717,-37845610,5713127,24868432,-10310571,-11425853,-6233022,1256697,50,0,5000000000,-5260980,20,791655,0,69814⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planF128gapx66 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF128x1x60 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨32703153,1351701,-29139949,6711650,7858924,-4773312,-2588584,0,2485638,50,0,5000000000,-5634475,20,372970,0,138088⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stF128range0x64 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨31351801,15676026,-24569925,5618007,6667555,-12284962,-2095471,0,2143674,16400447,0,5000000000,-4903215,20,332640,0,119090⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperF1280x66 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate5
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p14,b.p15,b.r0,rate4,b.p9,b.p16,gate.short41b,b.n3,b.p11,b.p10,mn,rate2,b.p8]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,cut,b.p10,rate2,b.p14,b.p15,b.p8,b.p9,b.n3,b.p11,gate.short41b,rate4,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[rate5,fee,b.p14,b.p15,band.cc,b.r0,b.n0,b.p9,b.p16,fine,rate0,b.p11,b.p10,mn,gate.short41b,b.p8]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate5,fee,cut,b.p10,b.p14,b.p15,b.p8,b.p9,rate0,gate.short41b,b.p11,fine,b.n0,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p14,b.p17,b.r0,rate4,b.p9,b.p16,rate3,fan72,b.n3,b.p15,b.p10,mn,rate1,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate1,fee,cut,b.p10,b.p11,b.p14,b.p15,b.p8,b.p9,b.n3,fine,rate3,rate4,fan72,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,b.p14,b.p15,b.r0,rate4,b.p9,b.p16,fine,gate.short41b,rate0,b.p11,b.p10,mn,rate5,b.p8]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,gate.short41b,cut,b.p10,rate5,b.p14,b.p15,b.p8,b.p9,rate0,b.p11,fine,rate4,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p14,b.p17,b.p11,rate4,b.p9,rate1,fan72,rate5,b.p15,b.p10,mn,b.n0,b.p8]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fan72,fee,cut,b.p10,b.n0,b.p14,b.p15,b.p8,b.p9,rate5,b.p11,fine,rate4,rate1,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[fine,b.p15,fee,b.p14,b.p17,b.r0,rate4,b.p9,b.p16,band.cc,fan72,b.n3,rate3,b.p10,mn,rate1,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate1,fee,cut,b.p10,b.p11,b.p14,b.p15,b.p8,b.p9,b.n3,fine,rate3,rate4,fan72,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p15,fee,b.p14,b.p17,b.r0,rate4,b.p9,b.p16,rate3,fan72,b.n3,fine,b.p10,mn,rate1,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate1,fee,cut,b.p10,fine,b.p14,b.p15,b.p8,b.p9,b.n3,b.p11,rate3,rate4,fan72,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p14,b.p15,b.r0,rate4,b.p9,b.p16,gate.short41b,b.n0,b.p11,b.p10,mn,rate5,b.p8]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,cut,b.p10,rate5,b.p14,b.p15,b.p8,b.p9,b.n0,b.p11,gate.short41b,rate4,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,fee,b.p17,mn,rate4,b.p9,b.p16,rate3,b.r2,fan72,b.p13,rate5,b.p11,b.n0,rate1,b.r0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,cut,rate1,fan72,b.p17,b.p8,b.p9,rate5,b.p11,rate3,rate4,b.n0,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fine,b.p17,gate.short41b,b.r0,rate5,b.p9,b.p16,fee,b.r2,b.n0,b.p13,b.n3,b.p11,mn,rate2]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,b.p9,cut,b.p10,rate2,b.p15,b.p8,b.n3,gate.short41b,b.p11,fee,rate5,b.n0,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[gate.short63,fee,b.p14,b.p15,band.cc,b.r0,rate0,b.p9,b.p16,fine,b.n1,mn,b.p11,b.p10,b.n0,b.p8]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,cut,b.p10,b.p14,b.p15,b.p8,b.p9,mn,b.n1,b.p11,fine,rate0,gate.short63,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,fine,fee,b.p17,mn,rate4,b.p9,b.p16,rate3,b.r2,fan72,b.p13,rate5,b.p11,b.n0,rate1,b.r0]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,fine,fee,cut,rate1,fan72,b.p17,b.p8,b.p9,rate5,b.p11,rate3,rate4,b.n0,mn]

theorem stationFx72 {P:ℤ} (lev:Levels53 P) (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact fitF32x72 base gate src fan72 ri le w
 ·exact fitF64x72 base gate src fan72 ri le w
 ·exact fitF128x72 base gate src fan72 ri le w
 ·exact fitF256x72 base gate src fan72 ri le w
 ·exact fitF512x72 base gate src fan72 ri le w
 ·exact fitF1024x72 base gate src fan72 ri le w
 ·exact fitF2048x72 base gate src fan72 ri le w

theorem fitG32x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have rate0:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨245977845,109817879,-415363707,93948152,113733752,-70781547,-55979498,0,2561144,0,0,5000000000,-61012905,20,6278476,0,3988781⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x0x60⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x1x60⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG32high0x64⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG32range0x64⟩
 norm_num[Line53.total,Line53.offset] at rate6
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,fee,band.xx,b.p11,b.p16,gate.short41b,b.p8,b.r0,rate0,gate.cross15,b.n3,b.p15,rate1,b.p9,band.cap,w2x0,mn,b.p10]
   ·linarith only[band.cc,b.n3,band.xx,w2x0,gate.short41b,b.p10,b.r0,b.p16,b.p8,b.n0,fee,b.p15,mn,b.p11,rate4,b.p9]
   ·linarith only[band.cc,fee,band.xx,b.p11,b.p16,rate4,b.p8,b.r0,rate0,gate.short41b,b.n3,b.p15,rate1,b.p9,gate.cross15,w2x0,mn,b.p10]
  ·rw[max_eq_right cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,fee,band.xx,gate.short41b,b.p8,b.p10,b.p9,b.p11,mn,b.p15,rate0,b.n3,cut,band.cap,gate.cross15,w2x0,rate1]
   ·linarith only[band.cc,b.n3,mn,band.xx,w2x0,b.p15,b.p9,b.p8,fee,rate4,b.p10,b.p11,cut,b.n0,gate.short41b]
   ·linarith only[rate4,b.p11,fee,band.xx,b.p15,b.p10,b.p9,b.n3,mn,rate0,rate1,b.p8,band.cc,gate.cross15,cut,w2x0,gate.short41b]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,fee,band.xx,b.p16,gate.crossFour68,b.p8,b.r0,rate0,w2x0,rate5,b.n1,b.p15,b.p11,mn,b.p9,band.cap,b.n0,b.p10]
   ·linarith only[band.cc,b.p15,fee,band.xx,w2x0,gate.short41b,b.p10,b.p16,b.p11,b.n1,b.p17,b.n0,b.r0,mn,rate4,b.p9]
   ·linarith only[band.cc,fee,band.xx,b.p16,gate.short41b,b.p8,b.r0,rate0,gate.cross15,b.p11,b.n1,b.p15,b.n0,b.p9,mn,w2x0,rate5,b.p10]
  ·rw[max_eq_right cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,fee,band.xx,gate.crossFour68,b.p8,b.p10,b.p9,b.p11,b.p15,rate0,b.n1,b.n0,cut,band.cap,rate5,w2x0,mn]
   ·linarith only[band.cc,mn,band.xx,w2x0,b.p15,b.p9,b.p8,rate4,cut,b.p10,fee,b.n1,b.p11,b.n0,gate.short41b]
   ·linarith only[band.cc,b.p11,fee,band.xx,b.n0,b.p15,b.p10,b.p9,b.n1,rate5,rate0,cut,b.p8,mn,gate.cross15,w2x0,gate.short41b]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,b.p16,b.n0,b.p11,b.r0,rate4,b.p15,b.n3,b.p17,rate6,rate3,b.p9,band.cap,mn,fan72,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,rate6,b.p8,b.p10,b.p9,b.p11,b.n0,b.p15,rate4,b.n3,rate3,cut,band.cap,mn,fan72]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p32 rfl with ⟨w7x0,w7x1,w7x2⟩|⟨w7x0,w7x1,w7x2⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|w7x0
   ·linarith only[rate5,b.p9,fee,band.xx,band.cc,mn,band.cap,b.p11,w7x2,b.r0,b.p15,b.p16,gate.cross15,b.n1,b.p10,rate0,rate1,b.p8]
   ·linarith only[band.cc,b.p9,fee,band.xx,b.p16,b.p10,rate5,rate0,b.r0,mn,b.p15,w7x0,rate1,b.p17,b.n1,b.p11,gate.cross15,w7x2]
   ·linarith only[band.cc,b.p9,fee,band.xx,b.p16,rate1,b.p10,rate5,rate0,b.p15,w7x0,b.r0,mn,gate.cross15,b.p17,b.n1,b.p11,w7x2]
   ·linarith only[band.cc,b.p9,fee,band.xx,b.p16,b.p10,mn,rate0,b.p15,w7x0,b.r0,gate.short63,rate1,b.p17,rate5,b.p11,gate.cross15,w7x2]
   ·linarith only[band.cc,b.p9,fee,band.xx,b.p10,rate1,rate0,b.p11,w7x0,b.r0,mn,gate.cross15,b.p16,rate5,b.p8,b.p15,gate.short41b,w7x2]
   ·linarith only[band.cc,rate4,fee,band.xx,b.p16,b.p10,gate.short41b,band.cap,b.r0,rate6,w7x0,mn,b.p17,b.p11,b.p15,rate2,b.p9]
  ·rw[max_eq_right cut] at fee
   rcases band.p32 rfl with ⟨w7x0,w7x1,w7x2⟩|⟨w7x0,w7x1,w7x2⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|⟨w7x0,w7x1,w7x2,w7x3⟩|w7x0
   ·linarith only[rate5,fee,band.xx,band.cc,cut,rate0,w7x2,b.p8,mn,b.p9,b.p10,rate1,b.p11,band.cap,b.p15,b.n1,gate.cross15]
   ·linarith only[band.cc,gate.cross15,fee,band.xx,b.p10,cut,b.n1,b.p15,rate1,w7x2,rate0,b.p9,mn,rate5,w7x0,b.p8,b.p11]
   ·linarith only[fee,rate5,b.n1,band.xx,b.p10,cut,w7x0,b.p15,rate0,w7x2,b.p9,rate1,mn,gate.cross15,b.p8,band.cc,b.p11]
   ·linarith only[band.cc,rate5,gate.short63,band.xx,b.p10,w7x2,b.p8,w7x0,fee,rate0,b.p15,b.p9,rate1,cut,mn,gate.cross15,b.p11]
   ·linarith only[band.cc,rate5,fee,band.xx,b.p10,gate.short41b,b.p8,w7x0,mn,rate0,b.p15,b.p9,rate1,cut,w7x2,gate.cross15,b.p11]
   ·linarith only[band.cc,gate.short41b,fee,band.xx,w7x0,cut,rate4,rate6,b.p11,b.p10,b.p15,mn,rate2,b.p9,b.p8,band.cap]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,b.p16,rate3,b.p11,b.r0,rate0,b.p15,rate1,b.p17,rate5,fan72,b.p9,band.cap,mn,b.n0,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,rate5,b.p8,b.p10,b.p9,b.p11,rate3,b.p15,rate0,rate1,fan72,cut,band.cap,mn,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,b.p16,b.n0,b.p11,b.r0,rate4,b.p15,rate2,b.p17,rate6,rate3,b.p9,band.cap,mn,fan72,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,rate6,b.p8,b.p10,b.p9,b.p11,b.n0,b.p15,rate4,rate2,rate3,cut,band.cap,mn,fan72]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,b.p16,b.n0,b.p11,b.r0,rate4,b.p15,b.n3,b.p17,rate6,rate3,b.p9,band.cap,mn,fan72,b.p10]
  ·rw[max_eq_right cut] at fee
   linarith only[fan72,fee,band.xx,band.cc,b.p8,b.p10,b.p9,b.p11,b.n0,b.p15,rate4,b.n3,rate3,cut,band.cap,mn,rate6]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,fee,b.p11,b.p16,gate.crossFour68,b.p8,b.r0,rate0,mn,b.p15,b.n1,b.n0,b.p9,band.cap,w2x0,gate.cross15,b.p10]
   ·linarith only[band.cc,b.n3,band.xx,w2x0,gate.short41b,b.p10,b.r0,b.p16,b.p8,b.p15,fee,b.n0,mn,b.p11,rate4,b.p9]
   ·linarith only[band.cc,fee,band.xx,b.p11,b.p16,gate.short41b,b.p8,b.r0,rate0,gate.cross15,b.n3,b.p15,rate6,b.p9,mn,w2x0,rate4,b.p10]
  ·rw[max_eq_right cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,fee,gate.crossFour68,b.p8,b.p10,b.p9,b.p11,w2x0,b.p15,rate0,gate.cross15,cut,band.cap,b.n0,mn,b.n1]
   ·linarith only[band.cc,b.n3,rate4,band.xx,w2x0,b.p15,b.p9,b.p8,fee,cut,b.p10,b.p11,mn,b.n0,gate.short41b]
   ·linarith only[band.cc,b.p11,fee,band.xx,b.p15,b.p10,b.p9,b.n3,gate.short41b,rate0,mn,b.p8,rate4,gate.cross15,cut,w2x0,rate6]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[rate5,b.p13,fee,band.xx,b.r2,b.p16,b.n3,b.r3,rate4,b.p11,fan72,band.cc,rate1,rate3,b.p9,band.cap,mn,b.n0]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,rate1,b.p8,b.p9,b.p11,rate2,b.p17,rate4,fan72,rate3,cut,band.cap,mn,b.n0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p13,fee,band.xx,b.p11,b.p16,rate6,b.r2,b.r0,b.n0,rate4,b.n3,b.p17,b.p9,band.cap,mn,gate.short41b]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,rate6,b.p8,b.p10,b.p15,gate.short41b,b.p17,b.n0,b.n3,cut,band.cap,b.p11,rate4,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[gate.short63,fee,gate.cross15,b.p8,b.p11,rate0,b.p15,w2x0,b.p17,b.n0,mn,b.p9,band.cap,band.cc,b.n1,b.p10]
   ·linarith only[band.cc,rate4,fee,band.xx,w2x0,gate.short41b,b.p10,b.p8,b.n1,b.p17,b.n0,b.p11,mn,b.p15,b.p9]
   ·linarith only[band.cc,fee,band.xx,b.p16,gate.cross15,b.p8,b.r0,rate0,b.p11,gate.short41b,b.p15,b.n0,b.n1,b.p9,mn,w2x0,rate5,b.p10]
  ·rw[max_eq_right cut] at fee
   rcases band.layer32 rfl with w2x0|w2x0|w2x0
   ·linarith only[band.cc,gate.short63,band.cap,b.p8,b.p10,b.p9,b.p11,w2x0,b.p15,rate0,gate.cross15,b.n1,cut,fee,mn,b.n0]
   ·linarith only[band.cc,mn,band.xx,w2x0,b.p15,b.p9,b.p8,rate4,cut,b.p10,fee,b.n1,b.p11,b.n0,gate.short41b]
   ·linarith only[band.cc,b.p11,fee,band.xx,rate5,b.p15,b.p10,b.p9,gate.short41b,b.n1,rate0,b.n0,b.p8,mn,cut,w2x0,gate.cross15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[rate5,b.p13,fee,band.xx,b.r2,b.p16,b.n3,b.r3,rate4,b.p11,fan72,band.cc,rate1,rate3,b.p9,band.cap,mn,b.n0]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,fee,band.xx,rate1,b.p8,b.p9,b.p11,rate2,b.p17,rate4,fan72,rate3,cut,band.cap,mn,b.n0]

theorem fitG64x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have rate0:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨11400971,2506679,-30632811,6922424,8394582,-15316406,-4478297,0,391555,17865810,0,5000000000,-4189957,20,347967,0,310904⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8792⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨10000450,350,-9408920,3667621,4108979,-2694100,-2220490,0,128771,50,0,5000000000,-2114282,20,167500,14751,156964⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG64lowi0b0x68⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨246214661,109817879,-415363707,89907591,117774312,-74978513,-58835977,0,4202724,0,0,5000000000,-58425858,20,5303352,39673,4121495⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x0x60⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x1x60⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨31351801,15676026,-24569925,5207325,7078238,-4487915,-3465380,0,266636,50,0,5000000000,-3502015,20,327461,0,243580⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64high0x64⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨35266273,2633261,-30632811,6883357,8433648,-5457365,-4396366,0,270375,50,0,5000000000,-4176762,20,348011,0,309419⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64range0x64⟩
 norm_num[Line53.total,Line53.offset] at rate8
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,b.n3,rate1,b.p8,b.p9,gate.short41b,b.p16,b.p11,mn,b.p10,rate6,rate2,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p11,fee,band.xx,rate2,b.p10,b.p8,b.n3,b.p9,rate6,gate.short41b,rate1,band.cap,cut,mn,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p10,fee,w5x1,rate0,mn,gate.short63,b.p11,b.p16,gate.short41b,b.p14,b.r0,b.n0,b.p9,b.p8,b.p15]
   ·linarith only[band.cc,w5x2,fee,mn,gate.short63,b.p11,b.p16,gate.short41b,b.n0,w5x0,b.r0,b.p10,b.p8,rate0,b.p9,b.p15]
   ·linarith only[band.cc,mn,fee,band.xx,b.p10,w5x0,b.r0,rate6,b.p16,b.p9,gate.short41b,b.p11,b.n0,b.n1,b.p15,b.p17]
   ·linarith only[band.cc,w5x2,fee,gate.short41b,b.p8,b.p9,b.p11,gate.short63,b.p16,rate0,w5x1,b.p10,b.n0,mn,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p10,fee,mn,gate.short63,rate0,b.p8,b.p14,b.p9,b.p11,w5x1,gate.short41b,cut,b.n0,b.p15]
   ·linarith only[band.cc,w5x2,fee,gate.short63,rate0,b.p8,b.p11,b.p9,b.p10,b.n0,w5x0,mn,b.p15,cut,gate.short41b]
   ·linarith only[band.cc,b.p8,mn,band.xx,gate.short41b,w5x0,b.p9,rate6,cut,fee,b.n1,b.p15,b.p10,b.p11,b.n0]
   ·linarith only[band.cc,w5x2,fee,gate.short63,rate0,b.p8,gate.short41b,b.p15,b.p10,b.n0,w5x1,b.p11,mn,b.p9,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate6,fee,band.xx,b.n3,b.p17,b.n0,b.p11,b.p16,band.cap,b.p9,rate2,b.p15,b.p10,mn,fan72,b.r0,rate5]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,fan72,b.p10,rate2,b.p8,b.n3,b.p9,b.p11,b.n0,rate5,rate6,cut,mn,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p10,fee,w5x1,rate0,mn,rate1,b.p11,b.p16,gate.short41b,b.p14,b.r0,b.n0,b.p9,b.p8,b.p15]
   ·linarith only[band.cc,w5x2,fee,rate1,b.p11,rate0,b.p16,b.n0,w5x0,b.r0,b.p10,b.p8,b.p9,mn,gate.short41b,b.p15]
   ·linarith only[band.cc,b.n3,fee,band.xx,b.p10,w5x0,b.r0,rate6,mn,b.p16,b.p9,gate.short41b,b.p11,b.n0,b.p15,b.p17]
   ·linarith only[band.cc,w5x2,fee,b.p9,b.p8,rate0,gate.short41b,b.p16,b.p11,w5x1,b.p10,b.n0,rate1,mn,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p10,fee,mn,rate1,b.p8,b.p14,b.p9,rate0,b.p11,w5x1,gate.short41b,cut,b.n0,b.p15]
   ·linarith only[band.cc,w5x2,fee,rate1,cut,b.p8,b.p11,b.p9,b.p10,b.n0,w5x0,mn,b.p15,rate0,gate.short41b]
   ·linarith only[band.cc,b.p8,mn,band.xx,gate.short41b,w5x0,b.p9,rate6,cut,b.n3,b.p15,fee,b.p10,b.p11,b.n0]
   ·linarith only[band.cc,w5x2,fee,rate1,b.p11,b.p8,gate.short41b,b.p15,b.p10,b.n0,w5x1,cut,mn,rate0,b.p9]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,rate5,b.p11,b.p9,rate4,b.p16,rate0,b.r0,mn,fan72,b.p10,b.n0,rate6,b.p17,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate0,fee,band.xx,rate5,b.p10,mn,b.p8,rate6,b.p11,b.n0,rate4,fan72,band.cap,cut,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate6,fee,band.xx,rate8,b.p17,mn,b.p11,b.p16,band.cap,b.p9,rate4,b.p15,b.p10,b.n0,fan72,b.r0,rate5]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,band.cap,fee,band.xx,fan72,b.p10,rate4,b.p8,rate8,b.p9,b.p11,b.n0,rate5,rate6,cut,mn,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,b.p15,b.n3,rate2,band.cap,b.p17,b.p16,rate5,b.p9,mn,b.p11,b.p10,b.n0,fan72,b.r0,rate6]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.n0,fee,band.xx,fan72,b.p10,rate2,b.p8,b.n3,b.p9,b.p11,mn,rate5,band.cap,cut,rate6,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p10,fee,w5x1,b.p8,mn,gate.short41b,b.p11,b.p16,rate1,b.p14,b.r0,b.n0,b.p9,b.n3,b.p15]
   ·linarith only[band.cc,w5x2,fee,rate1,gate.short41b,b.n3,b.p16,b.n0,w5x0,b.r0,b.p10,b.p8,b.p11,mn,b.p9,b.p15]
   ·linarith only[band.cc,b.n3,fee,band.xx,b.p10,w5x0,b.r0,rate6,mn,b.p16,b.p9,gate.short41b,b.p11,b.n0,b.p15,b.p17]
   ·linarith only[band.cc,w5x2,fee,b.p9,b.p8,b.n3,gate.short41b,b.p16,b.p11,rate1,b.p10,b.n0,w5x1,mn,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p10,fee,mn,rate1,b.p8,b.p14,b.p9,b.n3,b.p11,w5x1,gate.short41b,cut,b.n0,b.p15]
   ·linarith only[band.cc,w5x2,fee,rate1,cut,b.p8,b.p11,b.p9,b.p10,b.n0,w5x0,mn,b.p15,b.n3,gate.short41b]
   ·linarith only[band.cc,b.p8,mn,band.xx,gate.short41b,w5x0,b.p9,rate6,cut,b.n3,b.p15,fee,b.p10,b.p11,b.n0]
   ·linarith only[band.cc,w5x2,fee,rate1,b.p11,b.p8,gate.short41b,b.p15,b.p10,b.n0,w5x1,cut,mn,b.n3,b.p9]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate6,rate7,band.xx,b.p9,fee,fan72,rate3,b.p11,b.r0,b.p16,band.cap,rate5,mn,b.n0,b.n3,b.p13,b.r3]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fan72,fee,band.xx,rate5,b.p8,rate8,b.p17,b.p11,b.n0,rate2,band.cap,rate6,mn,b.p9,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate6,fee,band.xx,b.n3,band.cap,b.p9,b.p17,b.r0,b.p16,rate2,mn,b.n0,gate.short41b,b.p13,b.r2,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate2,fee,band.xx,gate.short41b,b.p10,b.p11,b.n3,b.p17,b.p8,b.n0,band.cap,rate6,b.p15,mn,cut]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p10,fee,gate.short63,w5x0,w5x1,rate0,mn,b.p11,b.p16,b.n1,b.r0,b.n0,b.p9,b.p8,b.p15]
   ·linarith only[band.cc,w5x2,fee,mn,b.n1,b.p9,gate.short63,b.p16,b.n0,w5x1,b.r0,b.p10,b.p8,b.p11,rate0,b.p15]
   ·linarith only[band.cc,mn,fee,band.xx,b.p10,w5x0,b.p8,rate6,b.p9,gate.short41b,b.p11,b.n0,b.n1,b.p15,b.p17]
   ·linarith only[band.cc,w5x2,gate.short63,band.xx,mn,b.p8,rate0,b.p9,rate6,b.p16,b.p11,fee,b.p10,b.n0,b.n1,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   rcases station64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
   ·linarith only[band.cc,b.p10,fee,mn,gate.short63,b.p8,b.n1,b.p9,rate0,b.p11,w5x1,w5x0,cut,b.n0,b.p15]
   ·linarith only[band.cc,w5x2,fee,b.n1,gate.short63,cut,b.p8,b.p11,b.p9,b.p10,b.n0,w5x1,mn,rate0,b.p15]
   ·linarith only[band.cc,b.p8,mn,band.xx,gate.short41b,w5x0,b.p9,rate6,cut,fee,b.n1,b.p15,b.p10,b.p11,b.n0]
   ·linarith only[band.cc,w5x2,gate.short63,band.xx,b.p11,b.p8,b.n1,b.p9,rate6,b.p10,b.n0,fee,cut,mn,rate0,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,rate6,rate7,band.xx,b.p9,fee,fan72,rate3,b.p11,b.r0,b.p16,band.cap,rate5,mn,b.n0,b.n3,b.p13,b.r3]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,fan72,fee,band.xx,rate5,b.p8,rate8,b.p17,b.p11,b.n0,rate2,band.cap,rate6,mn,b.p9,cut]

theorem fitG128x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine (by decide)
 have rate0:=prices ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u145 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact quota70g147h128small⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨27444720445,8722361722,-13484026484,2981182562,3760848180,-6742014742,-1831803643,0,164975483,13484034484,0,100000006000,-2025762747,100,199347461,0,136486545⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact quota70g158h128mid⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact quota70g158h128strong⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact quota70g158h128top⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices _ ratedG128x72
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate7
 have rate8:=prices ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x1x60 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate8
 have rate9:=prices ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128range0x64 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate9
 have rate10:=prices ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableG128_0_63 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate10
 have rate11:=prices ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1281x66 (P:=128) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate11
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,fee,band.xx,rate0,gate.short41b,b.p17,b.p15,rate6,b.p9,band.cap,band.cc,b.p11,b.p10,b.p16,fine,mn,b.n3]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,rate0,b.p15,b.p8,b.p10,rate6,b.p9,mn,b.n3,gate.short41b,cut,b.p11,fine,band.cap]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases station128x72 band with ⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5,w5x6⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩
   ·linarith only[w5x3,gate.short63,fee,w5x4,b.p9,b.p8,rate3,w5x2,b.r0,rate6,b.p15,b.p10,b.p16,rate2,mn,w5x1,b.p11]
   ·linarith only[w5x3,w5x2,fee,band.xx,rate2,b.p9,rate3,rate6,b.p17,w5x4,b.p15,b.p10,b.p11,w5x0,b.r0,b.p16,gate.short63]
   ·linarith only[band.cc,w5x3,fee,band.xx,rate2,rate6,gate.short63,b.p17,b.p9,rate3,w5x4,b.p15,b.p10,b.p11,w5x0,b.r0,b.p16]
   ·linarith only[band.cc,b.p15,fee,band.xx,rate2,rate3,rate6,b.p17,b.p9,gate.short63,b.r0,w5x5,w5x4,w5x0,b.p10,b.p16,b.p11]
   ·linarith only[band.cc,gate.short63,fee,band.xx,rate2,mn,rate6,b.p17,b.p9,b.r0,rate3,b.p15,w5x5,w5x3,b.p10,b.p16,b.p11]
   ·linarith only[band.cc,b.p9,fee,band.xx,w5x4,w5x5,b.p8,w5x3,b.p15,rate3,b.r0,b.p11,b.p16,b.p10,rate6,gate.short63,b.n1]
   ·linarith only[band.cc,b.p15,fee,band.xx,b.p9,w5x3,rate6,b.p8,w5x5,b.r0,rate3,b.n1,b.p16,b.p10,w5x4,gate.short63,b.p11]
   ·linarith only[band.cc,b.p9,fee,band.xx,w5x3,w5x5,b.p11,rate3,rate6,b.n1,w5x6,b.p16,gate.short63,b.p10,b.p15,b.p17,b.r0]
   ·linarith only[band.cc,w5x1,band.xx,b.n1,b.p10,b.p15,rate4,b.r0,fee,b.p11,mn,b.n0,rate6,gate.short63,b.p17,b.p16,b.p9]
   ·linarith only[band.cc,w5x1,fee,band.xx,b.n1,b.p10,b.p15,rate4,b.r0,mn,b.p11,b.n0,rate6,gate.short63,b.p17,b.p16,b.p9]
   ·linarith only[band.cc,fee,band.xx,rate5,w5x1,rate6,b.p9,mn,b.p17,b.p16,fine,b.p15,rate11,b.r0,b.p11,gate.short63,b.p10]
  ·rw[max_eq_right cut] at fee
   rcases station128x72 band with ⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5⟩|⟨w5x0,w5x1,w5x2,w5x3,w5x4,w5x5,w5x6⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩|⟨w5x0,w5x1⟩
   ·linarith only[w5x3,b.p10,fee,w5x4,rate2,rate3,mn,b.p11,w5x0,gate.short63,w5x1,b.p15,cut,b.p9,b.p8,rate6]
   ·linarith only[w5x3,fee,band.xx,rate2,w5x0,w5x2,b.p11,b.p10,gate.short63,w5x4,b.p9,rate3,rate6,cut,b.p15,b.p8]
   ·linarith only[band.cc,fee,band.xx,rate2,w5x2,mn,b.p11,b.p10,gate.short63,w5x4,rate6,cut,b.p15,rate3,b.p8,b.p9]
   ·linarith only[band.cc,b.p8,fee,band.xx,rate2,b.p9,b.p15,w5x4,cut,gate.short63,b.p11,rate6,w5x5,rate3,w5x0,b.p10]
   ·linarith only[band.cc,b.p8,fee,band.xx,rate2,b.p9,b.p15,gate.short63,cut,rate3,b.p11,rate6,w5x5,w5x4,w5x3,b.p10]
   ·linarith only[band.cc,b.p11,fee,band.xx,b.n1,w5x5,b.p8,gate.short63,rate3,cut,b.p15,b.p9,rate6,w5x4,w5x3,b.p10]
   ·linarith only[band.cc,cut,fee,band.xx,b.n1,rate6,b.p8,mn,rate3,w5x5,b.p15,gate.short63,b.p9,w5x3,b.p11,b.p10]
   ·linarith only[band.cc,cut,fee,band.xx,b.n1,rate6,b.p8,w5x4,rate3,w5x6,b.p15,gate.short63,b.p9,w5x3,b.p11,b.p10]
   ·linarith only[band.cc,cut,fee,band.xx,b.n1,rate6,b.p8,w5x1,rate4,mn,b.p15,b.n0,gate.short63,b.p9,b.p11,b.p10]
   ·linarith only[band.cc,cut,fee,band.xx,b.n1,rate6,b.p8,w5x1,rate4,mn,b.p15,gate.short63,b.p9,b.n0,b.p11,b.p10]
   ·linarith only[band.cc,cut,fee,band.xx,mn,b.p9,fine,b.p10,b.p8,b.p15,rate6,b.p11,rate5,w5x1,rate11,gate.short63]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,fee,band.xx,fan72,rate1,b.p17,b.p15,rate8,b.p9,band.cap,band.cc,b.p11,b.p10,b.p16,mn,b.n1,rate6,b.n3]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,b.n1,b.p15,b.p8,b.p10,fan72,b.p9,mn,b.n3,rate1,cut,rate8,b.p11,rate6,band.cap]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.over128 (by unfold Levels53;omega) (by decide) with w6x0|w6x0
   ·linarith only[b.p9,fee,band.xx,b.p10,b.p11,b.p17,gate.short41b,rate9,rate7,band.cc,w6x0,mn,b.p15,b.p16,b.n0,rate6,b.r0]
   ·linarith only[band.cc,fee,band.xx,gate.short63,w6x0,b.p9,b.p15,b.n0,rate9,b.p16,b.p11,mn,b.p8,rate7,fine,b.r0,b.p10]
  ·rw[max_eq_right cut] at fee
   rcases band.over128 (by unfold Levels53;omega) (by decide) with w6x0|w6x0
   ·linarith only[band.cc,fee,band.xx,b.p15,b.p8,b.p11,rate9,b.p9,w6x0,gate.short41b,cut,mn,b.n0,rate6,rate7,b.p10]
   ·linarith only[band.cc,cut,gate.short63,band.xx,b.n0,rate9,fine,b.p10,b.p8,b.p15,b.p11,fee,b.p9,w6x0,rate7,mn]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,fee,band.xx,b.n0,rate1,b.p17,b.p15,fan72,b.p9,band.cap,band.cc,b.p11,b.p10,b.p16,rate5,mn,rate6,rate9]
  ·rw[max_eq_right cut] at fee
   linarith only[rate9,fee,band.xx,mn,b.p15,b.p8,b.p10,fan72,b.p9,band.cc,b.n0,rate1,cut,rate5,b.p11,rate6,band.cap]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,fee,band.xx,rate8,rate1,b.p17,b.p15,fan72,b.p9,band.cap,band.cc,b.p11,b.p10,b.p16,gate.crossFour68,mn,rate6,b.n3]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,rate8,b.p15,b.p8,b.p10,fan72,b.p9,mn,b.n3,rate1,cut,gate.crossFour68,b.p11,rate6,band.cap]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,fee,band.xx,rate0,rate1,b.p17,b.p15,rate8,b.p9,band.cap,band.cc,b.p11,b.p10,b.p16,gate.crossFour68,mn,rate6,b.n3]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,rate0,b.p15,b.p8,b.p10,rate8,b.p9,mn,b.n3,rate1,cut,gate.crossFour68,b.p11,rate6,band.cap]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,fee,band.xx,gate.short41b,b.p17,b.p15,fine,b.p9,band.cap,band.cc,b.p11,b.p10,b.p16,gate.short63,mn,rate6,rate9]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,fine,b.p15,b.p8,b.p10,mn,b.p9,rate9,gate.short41b,cut,gate.short63,b.p11,rate6,band.cap]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r3,b.r2,fee,band.xx,rate5,rate1,rate8,b.p11,fan72,b.p9,fine,band.cc,b.p13,b.p16,b.n0,mn,rate9,rate7]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,fine,b.p17,b.p8,fan72,b.p9,b.n0,rate5,rate1,cut,mn,b.p11,rate6,rate8]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.r0,b.r2,fine,band.xx,rate10,gate.short41b,b.p17,b.p11,rate7,b.p9,fee,band.cc,b.p13,b.p16,b.n0,mn,b.n3]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.n0,fine,band.xx,rate10,b.p17,b.p11,b.p10,rate7,b.p15,mn,b.n3,gate.short41b,cut,b.p8,fee]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.over128 (by unfold Levels53;omega) (by decide) with w6x0|w6x0
   ·rcases (band.envelope128 rfl).2.2 with w3x0|w3x0|w3x0
    ·linarith only[b.p9,fee,band.xx,mn,rate6,b.p10,b.p8,b.p17,w3x0,rate3,b.n0,band.cc,w6x0,b.p15,gate.short63,b.p11]
    ·rcases band.middle128 rfl with w4x0|w4x0|⟨w4x0,w4x1⟩
     ·linarith only[b.p9,fee,band.xx,rate6,b.p10,b.p8,b.p17,w3x0,b.n0,band.cc,w4x0,gate.short63,b.p15,mn,b.n1,b.p11]
     ·linarith only[fee,band.xx,rate5,b.p10,b.p15,b.p9,b.r0,gate.short63,w4x0,b.p11,band.cc,rate6,b.p8,w3x0,mn,b.p16,b.n0]
     ·linarith only[rate4,w4x1,fee,band.xx,b.p8,b.p10,band.cc,b.p9,gate.short63,b.p11,rate5,rate6,b.p16,b.p15,b.n0,mn,b.r0]
    ·linarith only[band.cc,fee,band.xx,mn,b.p10,b.p15,b.p9,gate.short63,rate5,b.p11,b.r0,b.p8,fine,w3x0,rate6,b.p16,b.n0]
   ·rcases band.middle128 rfl with w4x0|w4x0|⟨w4x0,w4x1⟩
    ·linarith only[w6x0,w4x0]
    ·linarith only[band.cc,fee,band.xx,gate.short63,w4x0,fine,b.p15,mn,b.p17,rate6,rate5,b.p8,b.p11,b.n0,b.p9,b.p10]
    ·linarith only[rate4,w4x1,fee,band.xx,b.p8,b.p10,band.cc,b.p9,gate.short63,b.p11,rate5,rate6,b.p16,b.p15,b.n0,mn,b.r0]
  ·rw[max_eq_right cut] at fee
   rcases band.over128 (by unfold Levels53;omega) (by decide) with w6x0|w6x0
   ·rcases (band.envelope128 rfl).2.2 with w3x0|w3x0|w3x0
    ·linarith only[band.cc,fee,band.xx,rate6,b.p15,b.p8,b.p11,mn,b.p9,b.n0,rate3,cut,w6x0,w3x0,gate.short63,b.p10]
    ·rcases band.middle128 rfl with w4x0|w4x0|⟨w4x0,w4x1⟩
     ·linarith only[band.cc,band.xx,fee,b.p15,b.p8,b.p11,w3x0,b.p9,gate.short63,mn,b.n0,cut,b.n1,w4x0,rate6,b.p10]
     ·linarith only[band.cc,b.p15,fee,band.xx,b.p9,w3x0,b.p11,b.n0,rate6,b.p8,mn,cut,w4x0,gate.short63,rate5,b.p10]
     ·linarith only[rate4,w4x1,fee,band.xx,rate6,band.cc,b.p8,b.p9,b.n0,b.p11,cut,mn,b.p15,gate.short63,rate5,b.p10]
    ·linarith only[band.cc,b.p15,fee,band.xx,mn,gate.short63,b.n0,rate6,b.p8,b.p11,cut,w3x0,fine,rate5,b.p9,b.p10]
   ·rcases band.middle128 rfl with w4x0|w4x0|⟨w4x0,w4x1⟩
    ·linarith only[w4x0,w6x0]
    ·linarith only[band.cc,b.p15,fee,band.xx,w4x0,fine,rate6,b.p10,b.p8,cut,gate.short63,mn,b.p9,b.p11,b.n0,rate5]
    ·linarith only[rate4,w4x1,fee,band.xx,rate6,band.cc,b.p8,b.p9,b.n0,b.p11,cut,mn,b.p15,gate.short63,rate5,b.p10]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[b.r3,b.r2,fee,band.xx,rate5,rate1,rate8,b.p11,fan72,b.p9,fine,band.cc,b.p13,b.p16,b.n0,mn,rate9,rate7]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,fee,band.xx,fine,b.p17,b.p8,fan72,b.p9,b.n0,rate5,rate1,cut,mn,b.p11,rate6,rate8]

theorem fitG256x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine256 (by decide)
 have rate0:=prices ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u145 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact quota70g147h256three⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices _ ratedG256x72
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x1x60 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128range0x64 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate6
 have rate7:=prices ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableG128_0_63 (P:=256) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate7
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p9,fee,band.xx,mn,b.p10,band.cap,band.cc,b.p11,b.p17,b.p16,fine,gate.short41b,rate0,b.n3,rate4,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[fee,band.xx,b.p8,fine,band.cap,b.p9,b.n3,band.cc,gate.short41b,cut,mn,b.p10,rate0,b.p11,rate4,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p256 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
   ·linarith only[w2x2,b.p9,fee,w2x4,b.p11,b.n0,b.p10,w2x1,b.n1,b.p16,b.p15,rate4,gate.short63,b.r0,w2x0,b.p8,w2x3]
   ·linarith only[b.p17,fee,band.xx,b.r0,b.p10,w2x1,b.p9,b.n1,rate4,w2x0,b.p16,b.p15,b.n0,gate.short63,w2x2,w2x3,b.p11]
   ·linarith only[band.cc,b.p17,fee,band.xx,rate4,b.r0,b.p10,w2x1,b.n1,b.p11,w2x0,b.p16,gate.short63,b.p9,mn,b.n0,b.p15]
   ·linarith only[band.cc,b.p17,fee,band.xx,rate4,b.r0,b.p10,w2x2,b.n1,b.p9,b.p16,b.p15,gate.short63,mn,w2x0,b.n0,b.p11]
   ·linarith only[b.p9,b.r0,fee,band.xx,rate4,b.p10,mn,band.cc,b.n0,w2x2,b.p16,b.p15,b.p17,gate.short63,w2x0,b.n1,b.p11]
   ·linarith only[b.p15,b.r0,fee,band.xx,rate4,b.p10,rate2,band.cc,w2x2,b.p16,b.p9,b.n0,mn,gate.short63,w2x0,b.p11,b.p8]
   ·linarith only[b.p15,b.r0,fee,band.xx,rate3,fine,b.p10,rate2,band.cc,b.p16,b.p9,b.n0,mn,gate.cross15,b.p8,gate.short63,w2x0,b.p11]
  ·rw[max_eq_right cut] at fee
   rcases band.p256 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
   ·linarith only[fee,w2x4,w2x1,w2x3,b.p8,w2x0,b.n1,rate4,b.p9,gate.short63,cut,mn,b.p10,b.n0,b.p15,b.p11]
   ·linarith only[rate4,fee,band.xx,w2x0,w2x3,b.p9,b.p8,b.n1,gate.short63,cut,w2x2,b.p10,b.n0,w2x1,b.p15,b.p11]
   ·linarith only[b.p9,fee,band.xx,w2x0,b.p15,cut,b.n1,rate4,gate.short63,w2x1,mn,b.p10,b.n0,b.p11,band.cc,b.p8]
   ·linarith only[b.p9,fee,band.xx,w2x0,b.p15,mn,b.n1,rate4,gate.short63,cut,w2x2,b.p10,b.n0,b.p11,band.cc,b.p8]
   ·linarith only[b.p9,fee,band.xx,w2x0,b.p15,rate4,b.n1,gate.short63,mn,cut,w2x2,b.p10,b.n0,b.p8,b.p11,band.cc]
   ·linarith only[b.p15,fee,band.xx,w2x0,mn,b.n0,cut,rate2,rate4,band.cc,b.p9,w2x2,b.p10,gate.short63,b.p11,b.p8]
   ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,gate.cross15,band.cc,mn,band.xx,fine,rate3,rate2,fee,cut,w2x0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p9,band.cc,fee,band.xx,rate1,b.p10,rate5,band.cap,b.p11,b.p17,b.p16,gate.crossFour68,fan72,mn,b.n3,rate4,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[fee,band.xx,b.p8,rate1,band.cap,b.p9,rate5,b.n3,band.cc,gate.crossFour68,cut,mn,b.p10,fan72,b.p11,rate4,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p9,b.n0,fee,band.xx,b.p10,rate6,band.cap,b.p11,b.p17,b.p16,gate.cross22,band.cc,rate3,mn,fine,gate.short63,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[gate.cross22,fee,band.xx,b.p8,band.cap,b.p9,rate6,fine,mn,b.n0,cut,band.cc,b.p10,rate3,b.p11,gate.short63,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p9,b.r0,fee,band.xx,rate1,b.p10,rate2,band.cap,b.p11,b.p17,b.p16,b.n0,rate3,band.cc,fine,fan72,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[fee,band.xx,b.p8,rate1,band.cap,b.p9,rate2,fine,band.cc,b.n0,cut,mn,b.p10,rate3,b.p11,fan72,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p9,band.cc,fee,band.xx,rate1,b.p10,fan72,band.cap,b.p11,b.p17,b.p16,mn,rate5,gate.crossFour68,b.n3,rate4,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[fee,band.xx,b.p8,rate1,band.cap,b.p9,fan72,b.n3,band.cc,gate.crossFour68,cut,mn,b.p10,rate5,b.p11,rate4,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p9,band.cc,fee,band.xx,rate1,b.p10,rate5,band.cap,b.p11,b.p17,b.p16,gate.crossFour68,rate0,mn,b.n3,rate4,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[fee,band.xx,b.p8,rate1,band.cap,b.p9,rate5,b.n3,band.cc,gate.crossFour68,cut,mn,b.p10,rate0,b.p11,rate4,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p9,band.cc,fee,band.xx,gate.cross15,b.p10,rate6,band.cap,gate.short63,b.p11,b.p17,b.p16,gate.short41b,rate3,mn,fine,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[fee,band.xx,b.p8,band.cap,b.p9,rate6,mn,gate.short63,band.cc,gate.short41b,cut,gate.cross15,b.p10,rate3,b.p11,fine,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p9,band.cc,fee,band.xx,b.p13,rate1,fan72,b.r3,rate5,b.p16,b.r0,rate3,band.cap,mn,rate2,fine,b.n0,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[fee,band.xx,b.p8,rate1,fan72,b.p9,b.n0,rate2,band.cc,rate3,cut,mn,rate5,b.p11,fine,b.p17]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,rate7,fee,band.xx,b.p13,gate.short41b,gate.crossFour68,b.p9,b.p17,b.p16,b.r2,rate3,b.r0,mn,b.n3,fine,b.n0,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[b.p8,b.p15,band.xx,band.cc,gate.short41b,b.p11,b.n0,b.n3,gate.crossFour68,rate7,fee,cut,mn,b.p10,rate3,fine,b.p17]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p9,b.p11,fee,band.cap,b.p10,mn,b.n1,fine,b.p8,b.r0,b.p16,gate.short63,band.cc,rate2,b.n0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[fee,b.p8,band.cap,b.n1,b.p9,b.n0,fine,band.cc,gate.short63,cut,mn,b.p10,rate2,b.p11,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[b.p9,band.cc,fee,band.xx,b.p13,rate1,fan72,b.r3,rate5,b.p16,b.r0,rate3,band.cap,mn,rate2,fine,b.n0,b.p11]
  ·rw[max_eq_right cut] at fee
   left;linarith only[fee,band.xx,b.p8,rate1,fan72,b.p9,b.n0,rate2,band.cc,rate3,cut,mn,rate5,b.p11,fine,b.p17]

theorem fitG512x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine512 (by decide)
 have rate0:=prices ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u145 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r18 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices _ ratedG512x72
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x1x60 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128range0x64 (P:=512) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate6
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,b.p10,b.p9,rate4,b.p11,b.p17,b.p16,fine,gate.short41b,rate0,band.cap,b.n3,mn,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.cap,b.p8,b.n3,mn,b.p9,cut,fine,b.p10,rate0,gate.short41b,b.p11,rate4,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p512 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
   ·linarith only[w2x3,b.r0,fee,b.n0,b.p10,b.p9,w2x2,w2x1,rate4,b.p16,gate.short63,b.p15,b.p11,w2x0,b.n1,b.p8]
   ·linarith only[w2x3,b.r0,fee,b.p16,b.p8,b.p10,b.p15,w2x2,w2x1,b.p9,b.p11,rate4,b.n0,gate.short63,w2x0,b.n1]
   ·linarith only[band.cc,gate.short63,fee,rate4,b.p10,mn,b.r0,b.n0,b.p16,b.p17,b.p15,b.p9,b.p11,b.n1,w2x1,w2x0]
   ·linarith only[band.cc,gate.short63,fee,b.p17,rate4,b.p10,b.p15,b.n0,b.p16,b.p9,fine,b.n1,b.r0,w2x1,w2x0,b.p11]
   ·linarith only[band.cc,b.r0,fee,b.p17,rate4,b.p10,b.p9,b.n0,b.p16,b.p15,fine,b.n1,b.p11,mn,w2x0,gate.short63]
  ·rw[max_eq_right cut] at fee
   rcases band.p512 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|⟨w2x0,w2x1,w2x2,w2x3⟩|⟨w2x0,w2x1⟩|⟨w2x0,w2x1,w2x2⟩|w2x0
   ·linarith only[w2x3,fee,w2x0,b.p9,cut,b.p11,gate.short63,w2x1,mn,b.p10,b.n0,b.p8,rate4,b.p15,b.n1]
   ·linarith only[w2x3,b.p9,fee,b.p15,b.p8,w2x0,b.n1,w2x2,cut,w2x1,b.p10,b.n0,b.p11,rate4,gate.short63]
   ·linarith only[band.cc,b.p9,fee,w2x0,b.p15,b.p8,b.n1,mn,cut,w2x1,b.p10,b.n0,b.p11,rate4,gate.short63]
   ·linarith only[band.cc,b.p15,fee,w2x0,rate4,b.n1,b.p8,w2x1,fine,cut,b.p9,gate.short63,b.p10,b.p11,b.n0]
   ·linarith only[band.cc,fee,w2x0,gate.short63,mn,b.p8,b.n1,b.p9,b.p15,b.n0,cut,b.p11,b.p10,fine,rate4]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,rate3,b.p10,b.p9,rate4,b.p11,b.p17,b.p16,mn,b.r0,rate5,band.cap,b.n3,fine,fan72,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,rate3,band.cap,b.p8,b.n3,mn,b.p9,cut,fine,b.p10,fan72,rate5,b.p11,rate4,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,gate.short63,b.p10,b.p9,rate4,mn,b.p11,b.p17,b.p16,fine,b.n0,band.cap,rate6,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,mn,gate.short63,band.cap,b.p8,rate6,b.p9,cut,fine,b.p10,b.n0,b.p11,rate4,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,rate3,b.p10,b.p9,fan72,b.p11,b.p17,b.p16,fine,b.r0,rate4,band.cap,b.n1,mn,b.n0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,rate3,band.cap,b.p8,b.n1,mn,b.p9,cut,fine,b.p10,rate4,b.n0,b.p11,fan72,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,rate3,b.p10,b.p9,rate4,b.p11,b.p17,b.p16,fine,b.r0,rate0,band.cap,b.n3,mn,fan72,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,rate3,fan72,b.p8,b.n3,mn,b.p9,cut,b.p14,b.p10,fine,gate.crossFour68,b.p11,rate4,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,rate3,b.p10,b.p9,rate4,b.p11,b.p17,b.p16,fine,b.r0,rate0,band.cap,b.n3,mn,fan72,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,rate3,band.cap,b.p8,b.n3,mn,b.p9,cut,fine,b.p10,rate0,gate.crossFour68,b.p11,rate4,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,band.xx,b.p10,b.p9,rate4,b.p11,b.p17,b.p16,b.p14,fine,gate.short63,gate.short41b,rate6,mn,b.r0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,gate.short41b,b.p8,rate6,b.p14,b.p9,cut,mn,b.p10,gate.short63,fine,b.p11,rate4,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p13,fee,band.xx,rate3,b.p9,rate4,b.r3,fan72,b.p16,fine,b.r0,b.n1,rate5,b.p14,mn,b.n0,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,band.xx,rate3,fan72,b.p8,b.n1,mn,b.p9,cut,fine,rate5,b.n0,b.p11,rate4,b.p17]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,b.p13,fee,rate4,b.r0,b.p9,b.p17,b.p16,fine,b.r2,rate1,gate.short41b,b.n3,mn,b.n0,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,b.p8,fee,b.p15,b.n3,mn,b.p11,cut,fine,b.p10,rate2,b.n0,gate.short41b,rate4,b.p17]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[band.cc,fee,b.p14,b.p10,b.p9,rate4,b.p8,b.r0,b.p16,fine,b.p11,gate.short63,b.n1,mn,b.n0,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,b.p14,b.n1,b.p8,mn,b.p9,cut,fine,b.p10,gate.short63,b.n0,b.p11,rate4,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[band.cc,b.p13,fee,band.xx,rate3,b.p9,rate4,b.r3,fan72,b.p16,fine,b.r0,b.n1,rate5,b.p14,mn,b.n0,b.p11]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,fee,band.xx,rate3,fan72,b.p8,b.n1,mn,b.p9,cut,fine,rate5,b.n0,b.p11,rate4,b.p17]

theorem fitG1024x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine512 (by decide)
 have rate0:=prices ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u145 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u147big (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x1x60 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128range0x64 (P:=1024) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate6
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,band.xx,b.p17,b.p9,b.p16,b.p11,gate.short41b,gate.cross15,b.r0,b.n3,rate0,rate4,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,b.p8,b.p11,gate.short41b,b.p10,rate4,gate.cross15,cut,b.n3,rate0,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   rcases band.p1024 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|w2x0
   ·linarith only[w2x3,w2x1,rate4,w2x4,b.p16,b.p9,mn,rate1,b.p17,gate.cross15,b.p11,b.r0,b.p15,fee,gate.short63,b.p10,b.n0,w2x0]
   ·linarith only[band.cc,fine,fee,band.xx,b.p15,rate1,b.p8,w2x0,b.r0,b.p9,rate4,b.n0,mn,gate.cross22,gate.short63,b.p10,b.p16,b.p11]
  ·rw[max_eq_right cut] at fee
   rcases band.p1024 rfl with ⟨w2x0,w2x1,w2x2,w2x3,w2x4⟩|w2x0
   ·linarith only[w2x3,w2x1,fee,w2x4,b.p9,b.p8,b.p11,rate1,b.p15,b.p10,gate.short63,cut,w2x0,b.n0,rate4,mn,gate.cross15]
   ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,gate.cross15,band.cc,mn,band.xx,fine,rate4,rate1,fee,cut,w2x0]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,rate5,fee,band.xx,b.p17,b.p9,b.p16,b.p11,gate.crossFour68,rate3,b.r0,b.n3,rate0,fine,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,gate.crossFour68,fee,band.xx,rate5,b.p8,b.p11,rate3,b.p10,fine,cut,b.n3,rate0,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,band.xx,b.p17,b.p9,b.p16,b.p11,b.n0,rate6,gate.cross15,b.r0,gate.short63,rate4,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,gate.cross15,b.p8,b.p11,b.n0,b.p10,rate4,cut,rate6,gate.short63,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,band.xx,b.p17,b.p9,b.p16,b.p11,b.n0,rate1,rate3,b.r0,rate4,fan72,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,fan72,b.p8,b.p11,rate3,b.p10,b.n0,cut,rate1,rate4,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,gate.crossFour68,fee,band.xx,b.p17,b.p9,b.p16,b.p11,b.p15,rate3,b.r0,b.n3,rate5,fine,band.cc,b.p14,mn,fan72]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,gate.crossFour68,fee,band.xx,fan72,b.p8,b.p11,rate3,b.p10,fine,cut,b.n3,rate5,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,gate.crossFour68,fee,band.xx,b.p17,b.p9,b.p16,b.p11,b.p15,rate3,b.r0,b.n3,rate0,fine,band.cc,b.p14,mn,rate5]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,gate.crossFour68,fee,band.xx,rate5,b.p8,b.p11,rate3,b.p10,fine,cut,b.n3,rate0,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,gate.short63,fee,band.xx,b.p17,b.p9,b.p16,b.p11,rate4,gate.cross15,rate6,gate.short41b,b.r0,fine,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,gate.short63,fee,band.xx,b.p8,b.p11,gate.short41b,b.p10,rate4,gate.cross15,cut,rate6,fine,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[fine,fee,band.xx,fan72,b.p9,b.p16,b.r3,rate1,b.r0,rate5,b.p13,b.n0,rate3,rate4,band.cc,b.p14,mn,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,fan72,b.p8,b.p11,rate3,rate4,cut,rate1,rate5,mn,b.n0,b.p9,b.p17]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[fine,fee,band.xx,b.p17,gate.crossFour68,b.p16,b.r2,b.n3,b.r0,gate.short41b,rate2,b.p9,b.p13,b.n0,rate4,band.cc,mn,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,b.p8,b.hz,b.p11,rate2,rate4,cut,b.n3,b.p17,b.n0,mn,gate.crossFour68,gate.short41b]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fee,b.p17,b.p9,b.p8,b.n0,gate.short63,fine,rate1,b.p11,b.n1,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,rate1,b.p8,b.p11,mn,b.p10,fine,b.n1,cut,gate.short63,b.p14,b.n0,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[fine,fee,band.xx,fan72,b.p9,b.p16,b.r3,rate1,b.r0,rate5,b.p13,b.n0,rate3,rate4,band.cc,b.p14,mn,b.p11]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,fine,fee,band.xx,fan72,b.p8,b.p11,rate3,rate4,cut,rate1,rate5,mn,b.n0,b.p9,b.p17]

theorem fitG2048x72 (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 have b:=base.plain53
 simp only[wall1RowI,lossE,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have fine:=band.fine2048 (by decide)
 have rate0:=prices ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u145 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate0
 have rate1:=prices ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u147big (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate1
 have rate2:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate2
 have rate3:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate3
 have rate4:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate4
 have rate5:=prices ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x1x60 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate5
 have rate6:=prices ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128range0x64 (P:=2048) (by decide)⟩
 norm_num[Line53.total,Line53.offset] at rate6
 constructor
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,band.xx,b.p17,b.p9,b.p11,b.p16,gate.short41b,b.r0,gate.cross15,b.n3,rate0,rate4,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,rate4,b.p8,b.p11,b.p10,gate.short41b,gate.cross15,cut,b.n3,rate0,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,band.xx,b.p15,b.p9,rate4,b.p16,gate.short63,rate1,b.r0,b.p8,gate.cross15,b.n0,band.cc,b.p14,mn,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate1,rate4,band.xx,gate.cross15,b.p8,b.p11,b.p10,gate.short63,fee,cut,b.n0,fine,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,band.xx,b.p17,b.p9,b.p11,b.p16,rate3,b.r0,rate4,b.n3,rate5,fan72,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,fan72,b.p8,b.p11,rate3,b.p10,rate4,cut,b.n3,rate5,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,band.xx,b.p17,b.p9,b.p11,b.p16,rate6,gate.short41b,b.r0,rate4,b.n0,gate.cross15,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,gate.cross15,b.p8,b.p11,rate6,b.p10,rate4,cut,gate.short41b,b.n0,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,band.xx,b.p17,b.p9,b.p11,b.p16,rate1,rate3,b.r0,b.n0,rate4,fan72,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,rate1,fee,band.xx,fan72,b.p8,b.p11,rate3,b.p10,b.n0,cut,rate4,fine,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,band.xx,b.p17,b.p9,b.p11,b.p16,rate3,b.r0,rate4,b.n3,rate0,fan72,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,fan72,b.p8,b.p11,rate3,b.p10,rate4,cut,b.n3,rate0,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,band.xx,b.p17,b.p9,b.p11,b.p16,rate3,b.r0,rate4,b.n3,rate0,fan72,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,fan72,b.p8,b.p11,rate3,b.p10,rate4,cut,b.n3,rate0,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,band.xx,b.p17,b.p9,b.p11,b.p16,gate.cross15,rate6,gate.short41b,b.r0,rate4,b.n0,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,b.n0,b.p8,b.p11,gate.short41b,b.p10,gate.cross15,cut,rate6,rate4,b.p14,mn,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[fine,fee,band.xx,fan72,b.p9,b.p13,b.r3,b.p16,rate1,rate3,b.r0,rate4,b.n0,rate5,b.p14,band.cc,mn,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,fan72,b.p8,b.p11,rate3,rate4,cut,rate1,rate5,mn,b.n0,b.p9,b.p17]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[fine,fee,band.xx,b.p17,rate2,b.p13,b.r2,b.p16,b.r0,gate.crossFour68,b.p9,rate4,b.n0,gate.short41b,band.cc,b.n3,mn,b.p11]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fine,fee,band.xx,b.p8,b.p11,rate2,gate.crossFour68,rate4,cut,b.n3,gate.short41b,b.n0,mn,b.hz,b.p17]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.p10,fine,fee,b.p17,b.p9,b.p8,gate.short63,rate1,b.p11,b.n0,b.n1,band.cc,b.p14,mn,b.p15]
  ·rw[max_eq_right cut] at fee
   linarith only[band.cc,fee,rate1,b.p8,b.p11,b.p10,gate.short63,b.n1,cut,fine,mn,b.p14,b.n0,b.p9,b.p15]
 ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   left;linarith only[fine,fee,band.xx,fan72,b.p9,b.p13,b.r3,b.p16,rate1,rate3,b.r0,rate4,b.n0,rate5,b.p14,band.cc,mn,b.p11]
  ·rw[max_eq_right cut] at fee
   left;linarith only[band.cc,fine,fee,band.xx,fan72,b.p8,b.p11,rate3,rate4,cut,rate1,rate5,mn,b.n0,b.p9,b.p17]

theorem stationGx72 {P:ℤ} (lev:Levels53 P) (base:Core48 x z) (gate:StableGuard72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits72 x z:=by
 rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact fitG32x72 base gate src fan72 ri le w
 ·exact fitG64x72 base gate src fan72 ri le w
 ·exact fitG128x72 base gate src fan72 ri le w
 ·exact fitG256x72 base gate src fan72 ri le w
 ·exact fitG512x72 base gate src fan72 ri le w
 ·exact fitG1024x72 base gate src fan72 ri le w
 ·exact fitG2048x72 base gate src fan72 ri le w

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
