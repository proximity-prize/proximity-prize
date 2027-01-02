import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.Rates85AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.Rates85ZBundle04
import ProximityPrize.SubmissionBinaryLower.Rates85CompanionHaX71
import ProximityPrize.SubmissionBinaryLower.Rates85DropPrice720
import ProximityPrize.SubmissionBinaryLower.Rates85LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG128At128x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At1024x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At2048x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At256x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At512x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG12863x217
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG25663x478gen71s0r18
import ProximityPrize.SubmissionBinaryLower.Rates85ZBundle01
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85PXFirstPart2N71
import ProximityPrize.SubmissionBinaryLower.Rates85PointF3263
import ProximityPrize.SubmissionBinaryLower.Rates85PriceCaseP32y60
import ProximityPrize.SubmissionBinaryLower.Rates85PriceEarly65Part0N71
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive1x105q0N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive1x89q3N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.Rates85ZBundle03
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseP32x60
import ProximityPrize.SubmissionBinaryLower.Rates85StableE6463
import ProximityPrize.SubmissionBinaryLower.Rates85UnitTickets72x0
set_option Elab.async false
set_option linter.all false
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h7:=0x418ddecc713e7b4a1414057a7c870dc2c5b951c2591fa6960aeda58618125b5fcb07011eb3e9b1c2518b9384704b040848d76c610f6ef55d80
private def _h9:=0x803600880810054071000801
private def _hr:=0x2facff2612d70f101185889860d687cab98244e61550a2132914118e007d600d082d898010d622f605265d4a9812001819b8944
open ProximityPrize.SubmissionBinaryLower.Fj ProximityPrize.SubmissionBinaryLower.Fj.O9
private def aAN:=L 0x7cf69418174f8c8fc719cc1354582176d2c3070c8c8e4ef1c0850f85007039826a881c18f59f4d870160401091aed8708848d7da1c01cc14065708770dd9180
private def aMP:=L _h7
private def axr:=L (iY _h9 29 0x7)
private def aCr:=L (iY _h9 28 0xc00000000f)
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open jZ.jY
private abbrev T0(g:ℤ)(z:iW)(d:jA):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem cNy(z:iW)(pay:∀ (d:jA),oU .f 1024 d->0<=T0 1024 z d):gBZ z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(djq (P:=1024) (by decide))⟩
 dsimp only[gBZ,iV,coords,aTA,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hVP(z:iW)(pay:∀ (d:jA),oU .f 2048 d->0<=T0 2048 z d):gB0 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(djq (P:=2048) (by decide))⟩
 dsimp only[gB0,iV,coords,bjs,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem lVt(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=T0 32 z d):kbv z:=by change (0:ℚ)<=0;exact le_rfl
theorem lVu(z:iW)(pay:∀ (d:jA),oU .f 64 d->0<=T0 64 z d):gB1 z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLQ(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=T0 64 z d):cCp z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLR(z:iW)(pay:∀ (d:jA),oU .a 32 d->0<=T0 32 z d):eQy z:=by
 have h:=pay ⟨1635884991,1106800508,-1243534802,400281737,635087849,-403432423,-199862855,-117403056,235924632,0,0,5000000000,-381407727,113243844,24574548,0,18873971⟩ ⟨by decide,by decide,by decide,moM⟩
 dsimp only[eQy,iV,coords,bTg,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hLT(z:iW)(pay:∀ (d:jA),oU .even 128 d->0<=T0 128 z d):a3f z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(ehV (P:=128) (by decide))⟩⟩
 dsimp only[a3f,iV,coords,aw5,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem hMO(z:iW)(pay:∀ (d:jA),oU .even 2048 d->0<=T0 2048 z d):a3f z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(ehV (P:=2048) (by decide))⟩⟩
 dsimp only[a3f,iV,coords,aw5,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem hMP(z:iW)(pay:∀ (d:jA),oU .even 256 d->0<=T0 256 z d):a3f z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(ehV (P:=256) (by decide))⟩⟩
 dsimp only[a3f,iV,coords,aw5,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem hMQ(z:iW)(pay:∀ (d:jA),oU .even 512 d->0<=T0 512 z d):a3f z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(ehV (P:=512) (by decide))⟩⟩
 dsimp only[a3f,iV,coords,aw5,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem hMR(z:iW)(pay:∀ (d:jA),oU .p 32 d->0<=T0 32 z d):c2w z:=by
 have h:=pay ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩ ⟨by decide,by decide,by decide,moW⟩
 dsimp only[c2w,iV,coords,baM,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem lVv(z:iW)(pay:∀ (d:jA),oU .p 32 d->0<=T0 32 z d):kbw z:=by change (0:ℚ)<=0;exact le_rfl
theorem lVw(z:iW)(pay:∀ (d:jA),oU .a 128 d->0<=T0 128 z d):kbx z:=by change (0:ℚ)<=0;exact le_rfl
theorem lVx(z:iW)(pay:∀ (d:jA),oU .a 256 d->0<=T0 256 z d):gB2 z:=by change (0:ℚ)<=0;exact le_rfl
theorem lVy(z:iW)(pay:∀ (d:jA),oU .a 512 d->0<=T0 512 z d):kby z:=by change (0:ℚ)<=0;exact le_rfl
theorem hVQ(z:iW)(pay:∀ (d:jA),oU .a 1024 d->0<=T0 1024 z d):gB3 z:=by change (0:ℚ)<=0;exact le_rfl
theorem hVR(z:iW)(pay:∀ (d:jA),oU .a 2048 d->0<=T0 2048 z d):gB4 z:=by change (0:ℚ)<=0;exact le_rfl
theorem aCp(z:iW)(pay:∀ (d:jA),oU .g 256 d->0<=T0 256 z d):avq z:=by
 have h:=pay ⟨1731899392,300099584,-4801593344,1074685472,1326111200,-2400796672,-657213920,0,44119437,1548093440,0,276301824,-701898516,0,65159508,2704682,48127382⟩ ⟨by decide,by decide,by decide,lfo⟩
 dsimp only[avq,iV,coords,akK,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem lVz(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=T0 32 z d):kbz z:=by change (0:ℚ)<=0;exact le_rfl
theorem hMS(z:iW)(pay:∀ (d:jA),oU .a 64 d->0<=T0 64 z d):gB5 z:=by
 have h:=pay ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩ ⟨by decide,by decide,by decide,moN⟩
 dsimp only[gB5,iV,coords,bTh,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hMT(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=T0 64 z d):gB6 z:=by
 have h:=pay ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,li0⟩⟩
 dsimp only[gB6,iV,coords,dQU,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem lVA(z:iW)(pay:∀ (d:jA),oU .p 256 d->0<=T0 256 z d):kbA z:=by change (0:ℚ)<=0;exact le_rfl
theorem hMU(z:iW)(pay:∀ (d:jA),oU .p 512 d->0<=T0 512 z d):kbB z:=by change (0:ℚ)<=0;exact le_rfl
theorem fsn(z:iW)(pay:∀ (d:jA),oU .p 1024 d->0<=T0 1024 z d):kbC z:=by change (0:ℚ)<=0;exact le_rfl
theorem fso(z:iW)(pay:∀ (d:jA),oU .a 1024 d->0<=T0 1024 z d):kbD z:=by change (0:ℚ)<=0;exact le_rfl
theorem drV(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 32 d C->0<=T0 32 z d+C*z.mix):ciy z:=by
 have h:=pay ⟨1612758065,1132327567,-1587228403,374834672,919831687,1294650360,-285366441,0,89087572,5000,28983862,41669583,-512144064,100,60867585,0,17707771⟩ (18218297) ⟨by decide,by decide,by decide,lrv⟩
 dsimp only[ciy,iV,coords,bvs,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem fsp(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 256 d C->0<=T0 256 z d+C*z.mix):kbE z:=by change (0:ℚ)<=0;exact le_rfl
theorem hMV(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=T0 32 z d):eQz z:=by change (0:ℚ)<=0;exact le_rfl
theorem lVB(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 512 d C->0<=T0 512 z d+C*z.mix):kbF z:=by change (0:ℚ)<=0;exact le_rfl
theorem hMW(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 1024 d C->0<=T0 1024 z d+C*z.mix):gB7 z:=by
 have h:=pay ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ (0) ⟨by decide,by decide,by decide,lj8⟩
 dsimp only[gB7,iV,coords,cC6,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hMY(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 512 d C->0<=T0 512 z d+C*z.mix):gB8 z:=by
 have h:=pay ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ (0) ⟨by decide,by decide,by decide,lkb⟩
 dsimp only[gB8,iV,coords,cC7,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hMZ(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 128 d C->0<=T0 128 z d+C*z.mix):kbG z:=by change (0:ℚ)<=0;exact le_rfl
theorem hM1(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 256 d C->0<=T0 256 z d+C*z.mix):gB9 z:=by change (0:ℚ)<=0;exact le_rfl
theorem fsq(z:iW)(pay:∀ (d:jA),oU .a 256 d->0<=T0 256 z d):kbH z:=by change (0:ℚ)<=0;exact le_rfl
theorem fsr(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 128 d C->0<=T0 128 z d+C*z.mix):dO8 z:=by change (0:ℚ)<=0;exact le_rfl
theorem cpN(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 32 d C->0<=T0 32 z d+C*z.mix):bu9 z:=by
 have h:=pay ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ (0) ⟨by decide,by decide,by decide,lkg⟩
 dsimp only[bu9,iV,coords,bvt,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hM2(z:iW)(pay:∀ (d:jA),oU .p 32 d->0<=T0 32 z d):dO9 z:=by
 have h:=pay ⟨1933399889,1800386943,-1691291443,448730729,948587164,-1397301894,-460499907,0,153713378,1699873056,25421791,37457009,-378947661,100,2360968,36022828,43573551⟩ ⟨by decide,by decide,by decide,l92⟩
 dsimp only[dO9,iV,coords,cC9,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hM3(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=T0 32 z d):dPa z:=by
 have h:=pay ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,mhm⟩⟩
 dsimp only[dPa,iV,coords,dQX,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem fss(z:iW)(pay:∀ (d:jA),oU .f 1024 d->0<=T0 1024 z d):kbI z:=by change (0:ℚ)<=0;exact le_rfl
theorem hM4(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 32 d C->0<=T0 32 z d+C*z.mix):eQA z:=by
 have h:=pay ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ (19289154) ⟨by decide,by decide,by decide,lru⟩
 dsimp only[eQA,iV,coords,cDa,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hM5(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 512 d C->0<=T0 512 z d+C*z.mix):gCa z:=by change (0:ℚ)<=0;exact le_rfl
theorem hM6(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 2048 d C->0<=T0 2048 z d+C*z.mix):gCb z:=by
 have h:=pay ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ (25812724) ⟨by decide,by decide,by decide,lka⟩
 dsimp only[gCb,iV,coords,cDb,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem fsu(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 16 d C->0<=T0 16 z d+C*z.mix):kbJ z:=by change (0:ℚ)<=0;exact le_rfl
theorem ee6(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 32 d C->0<=T0 32 z d+C*z.mix):a6A z:=by
 have h:=pay ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ (22450579) ⟨by decide,by decide,by decide,m0U⟩
 dsimp only[a6A,iV,coords,aEf,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem fxs(z:iW)(pay:∀ (d:jA),oU .even 1024 d->0<=T0 1024 z d):eQB z:=by
 have h:=pay ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,lkY⟩⟩
 dsimp only[eQB,iV,coords,c4l,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hM7(z:iW)(pay:∀ (d:jA),oU .f 32 d->0<=T0 32 z d):kbK z:=by change (0:ℚ)<=0;exact le_rfl
theorem u4b(z:iW)(pay:∀ (d:jA),oU .g 32 d->0<=T0 32 z d):bCm z:=by
 have h:=pay ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩ ⟨by decide,by decide,by decide,l90⟩
 dsimp only[bCm,iV,coords,aN3,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem dsS(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 32 d C->0<=T0 32 z d+C*z.mix):bS1 z:=by
 have h:=pay ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ (0) ⟨by decide,by decide,by decide,maa⟩
 dsimp only[bS1,iV,coords,bTi,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem fxt(z:iW)(pay:∀ (d:jA),oU .a 64 d->0<=T0 64 z d):gCc z:=by change (0:ℚ)<=0;exact le_rfl
theorem fsv(z:iW)(pay:∀ (d:jA),oU .a 2048 d->0<=T0 2048 z d):kbL z:=by change (0:ℚ)<=0;exact le_rfl
theorem bgL(z:iW)(pay:∀ (d:jA),oU .g 256 d->0<=T0 256 z d):bva z:=by change (0:ℚ)<=0;exact le_rfl
theorem aYO(z:iW)(pay:∀ (d:jA),oU .g 512 d->0<=T0 512 z d):F832 z:=by
 have h:=pay ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,(hDc (P:=512) (by decide))⟩
 dsimp only[F832,iV,coords,aN4,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem cLv(z:iW)(pay:∀ (d:jA),oU .g 2048 d->0<=T0 2048 z d):gCd z:=by
 have h:=pay ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,(hDc (P:=2048) (by decide))⟩
 dsimp only[gCd,iV,coords,a6K,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem bNl(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 16 d C->0<=T0 16 z d+C*z.mix):cCq z:=by
 have h:=pay ⟨5000003000,4415238867,-4173774655,1772579655,1676839366,-3449403021,-502399959,0,657929541,2483575175,0,587221704,-1565568141,339949090,137976121,8603078,15331994⟩ (56658165) ⟨by decide,by decide,by decide,l99⟩
 dsimp only[cCq,iV,coords,aAs,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hM8(z:iW)(pay:∀ (d:jA),oU .f 128 d->0<=T0 128 z d):kbM z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ihU:adp .e .psi 128 ⟨4000000500,3916248342,-3760335333,814594028,2256318539,-3070912427,-592487450,0,102633375,3760335363,55841089,447486585,-1234232417,10227046,118436529,0,69169843⟩ 2044215 31423132:=jC [Q 0x4614c408 0x282a3d06989109f3acd53682887041,Q 0x1d19157602032010ba322aed85 0x2816690e0b551e834c4884a71051d5,B3 2 0 (Q 0x1004400 0x3173a84404505b) (Q 0x65a56fa6304dc88 0x3e619a439c495108270ea3d069891494da0a) (B7 0 (Q 0xcdb9b2993a441b921a66c312c1c2 0x30c3ac54867844a9141e62c537cee054ea0b) (Q 0xd654ffb41a433964318fa57a25b1e42 0x3ac110a0b1e19f52283cc58a6f394e20b) (Q 0x25821b45484 0x1f2b293b0580870d108d52a84cc78aad0d4f20d) (B7 1 (P 0xe040) (P 0x1080) (Q 0x1411f45484 0x1f332a21eb48ec96108f52e854c88acd014fa0e) (Q 0x1413345480 0x1f38d2656768b111309153285cc98aed055020f) (Q 0xf9fb040dd361c22ce99064bb600 0x3b258469047a9742a644567a2d114fa0e) (Q 0x2311e148fb0984 0x3ea1a2764b091208f52e854c88acd014fa0e) (Q 0xaa11d4cd7f75dc4 0x3ea1a2764b091208f52e854c88acd014fa0e)) (Q 0x2148c6b58d9e1a7fa7722f84b 0x3e5120444ec14208d52a84cc78aad0d4f20d) (B7 1 (P 0xe040) (P 0x1080) (Q 0x2811f45484 0x1f332a21eb48ec96108f52e854c88acd014fa0e) (Q 0x1413345480 0x1f38d2656768b111309153285cc98aed055020f) (Q 0x5184462dd32b022c933233b3600 0x3b258469047a9742a644567a2d114fa0e) (Q 0x4111e148fb0984 0x3ea1a2764b091208f52e854c88acd014fa0e) (Q 0x24422d0a452ffdc0 0x3ea1a2764b091208f52e854c88acd114fa0e)) (B7 1 (P 0xe040) (P 0x1080) (Q 0x1411f45484 0x1f332a21eb48ec96108f52e854c88acd014fa0e) (Q 0x1413345480 0x1f38d2656768b111309153285cc98aed055020f) (Q 0x5061c00 0x1f332a53e43c3020e38e34aa5d0a991159a6144) (Q 0x1f162000 0x1f30d1654a7c8906041c71ea5d0a991159a6161) (Q 0xe91608040 0x1f332a53e43c3020e38e34aa5d0a991159a6161))),B3 2 0 (Q 0x1004400 0x3173a84404505b) (Q 0xddde645304dc88 0x1f30cd21ce24a884138751e834c48a50154da0a) (B7 0 (Q 0x1b9219f1b90641c2 0x1f38ce21e758a9044a9141e62c5380ce054ea0b) (Q 0x186e60d8ca131cd83187d37118a1642 0x1d60885058f0cfa9141e62c5380cf394e20b) (Q 0xc81186809001dc4 0xf95949d82c043868846a9542663c55810d0d4f20d) (Q 0x4012189e3c957dc4 0x368552d03b058088846a9542663c55810d0d4f20d) (Q 0xbd562cb5d05f0c40113b916f84b 0x8a0827ca76068046a9542663c55810d0d4f20d) (B7 1 (P 0xe040) (P 0x1080) (Q 0x251c0c6bc6228ec2811d1b499261640 0x1d92c234823d4ba153222b4097a2d114fa0e) (Q 0x305bf3ca260c9c4231df758cb8600 0x2a00c2720b10d3a9942e64c57814f49a0a0f) (Q 0xc7acd269a652d7022ef37caf40600 0x1d92c234823d4ba153222b4097a2d115020e) (Q 0x2f51fdb286e4c9f7432c8da760dc0e40 0x29f0c071cb08d2a9742a64456812f45a220e) (Q 0xaeebfd6efa4c259432cfbd43a6ae00 0x29f0c071cb08d2a9742a64456812f45a220e)) (B7 1 (P 0xe040) (P 0x1080) (Q 0x21340c6d81ba096e8115f4bf116ce40 0x1d92c234823d4ba153222b4097a2d114fa0e) (Q 0x305bf3ca260c9c4231df758cb8600 0x2a00c2720b10d3a9942e64c57814f49a0a0f) (Q 0x5061c00 0xf999529f21e181071c71a552e854c88ad025a6144) (Q 0x1f162000 0xf9868b2a53e4483020e38f52e854c88ad025a6161) (Q 0xe91608040 0xf9868b2a53e4483020e38f52e854c88ad025a6161))),B3 2 0 (Q 0x1004400 0x3163a643c4485a) (P 0x1f28cc21a540209c38a2a6d04d46a0b31c4) (B7 0 (Q 0x3346a0709cc19f217f1bd9281c2 0x339e6951082712a3d0698b1494e20a) (Q 0x27a280aba60ccec2170c800d34202 0x209c419d51e834c58a4f354da0a) (Q 0x379c4c5b0e2d3a710901904778710243 0x7c875c67d49a1131e2a31053a830a9846) (Q 0xf2929d45a0ad329179669aa08a081c3 0x53a830eb8d008d526844c78a8f3da5144) (Q 0x30fe8c51eac22ab759034faff853aa43 0x75c810d0a9342263c5479ea7506046) (Q 0x54a59d09b643811218d9a30ae4a03 0x513cf65275caf91008d526844c78a8d114ea0c) (Q 0x974218f6c2a246603 0x713cf65275caf91008d526844c78a8d114ea0c)),Q 0x73753784a05af7e0cd2a590897c84 0xe15ef08961074485040a8740a60c4e6cea5d0315b,Q 0xee5becd8bc900ae0efa1bb4a822b1558e2482441ac816d7e4c1fbc31853880dcabd281 0x18611c386f350545298551e83164,Q 0x12e91568bc900b4007cbe34a82659a5f224827e967d991e0c1fbc31853880dcabd281 0xc308e3cd38682a294c2a8f010b2506,Q 0x829cbb62211631190496aad6601 0x35d661d5106172a3d06985149e6a0a,Q 0x11e049ef42ca0861debffc0642c6ead06a3d5491ed1388f4790284e584318759474964be81 0xc30881c37ca829d1452985518b2507,Q 0x11b15d2042ca0861f730a7d642c6e9615309fc91ed902dfa510284e58431481fe6e66e2e81 0x61643ce1be4412e8628cc2a8c58e02505,Q 0x3141ee5631005 0x7be18886ad9192228e1544a0730627a07] [B2 44 0 (Q 0x585344ce20289a01bdf1e3b92e0400c6 0xf7d701cd085516824c389ec6500161) (Q 0x1d286cec3864336465118e81fb208c6 0x8e0825b2736a2d0498713df0a00),Q 0x232dac5eeb24dfb909676781dd904c5 0xe888c080b62a2503983139f0202,Q 0x585344ce20289a01bdf1e3b92e0400c5 0xf796f9cc08151281cc189cc6101160,B2 44 0 (Q 0x585344ce20289a01bdf1e3b92e0400c7 0xf81709ce08351a82cc38a0c6900162) (B2 30 70 (B2 2 0 (P 0x1d51802058620b2041703) (Q 0x4064c46e685704a45d2f01c0 0x1d4a9141e62c527c882c8e083)) (Q 0xed3fed2608c08 0x74c4020a2021096dd47a0d31228be3)),Q 0x2db7a00c0207560030ad9ca8b4208e83 0x7beb80e9040632586a2d0498513dae20c,B3 3 0 (P 0x3a41040) (Q 0x1368c88fda073baf3189d197fa87f681 0x7c2b88ea16311e16ea3d0698b109af20e) (Q 0x29a60af0da6431124dc048091e0400c6 0x7beb80e6840632586a2d0498713dae20c),Q 0x1f7e8279a02425fc484cd0091914049e7e964b2b0031221d883988240 0x1efb0a398d3505c4e984582a2503,Q 0x180179c1842ccd1f75b490977484 0x3a022c202c97bc57ea1d02983135ad20a] [B2 45 0 (Q 0x76e7dc287906f94c7 0x75b01a02200b36a3505989145f285d) (Q 0x40a75e0541960817cc7 0xeb2ce40580ea3505989145f23a36005948685d),B2 45 0 (Q 0x88d746d508905fd4c9 0x76301a02200b3ea450798d111f385f) (Q 0xf120698d9a955cd489 0xec2d040580ea450798d111f33a560059c87862),B2 45 0 (Q 0x16a7ce290215785b7739d83bf0089 0x10fc0752283cc68a6f9d0005f) (Q 0x9eec14ed086150489 0xec202c06c02a450798d14df4ba55a059c8785f),Q 0x1a003604447 0x3ac802a3505989109f3ace4d65948685d,B2 45 0 (Q 0x11faac7b02155f83b44d78387e00c5 0x1c1217802a2503985135f185b) (B2 46 0 (Q 0x1917d01ec1962b7c86 0x75566a02c01516824c38a0f8dd13014d45908605c) (Q 0x37803604447 0xeb3e340629f01546a0b312202ce4d65948685d))] [Q 0x1000801 0x8d63683cec05f,Q 0x1000801 0x8c634838eb85e,Q 0x101703ff16982 0x1c112351e834c5888f988705e,B2 30 57 (Q 0x405a882b9e97052a68b981c0 0xeb91e10751e834c58a8f99070d2) (B4 1 (Q 0x5648887eed4f6700635c3beed640 0xec08208ab82a4d0898f159f4210) (Q 0x201255744d44 0xebacc40450040d48a0f31a2abe774a9b48705f) (Q 0xa011f276842dc7 0x3b45044254ba153262c3e85d481889062) (Q 0x1010802 0x76c4831e40c5486e862)),Q 0x101d312c03e5c1 0x21221e17ce1548a0f31a223e7,B2 30 44 (Q 0x4069f0f40797050ae7cf61c0 0xec11f10752283cc68aaf9d078d3) (B2 0 83 (Q 0x10229f0da4c1c1 0x2030d3b248042a022a1526844c78acfa1d326e) (B4 1 (Q 0x1020d11dcd09c3 0x84b3ced12210d52e854c98b0fa9c0212) (B2 33 0 (Q 0x30f932440c 0x106109601da20d52e854c98b0fa950a12) (Q 0x80d1fc573fb70559c1be51c3 0xb58f092911a830acd52a233422fbf1)) (Q 0x601544ae5a5dc8 0x3b850442d4da1932e2d3ea5d881c8a064) (Q 0x31248a41c6c33ba801399149172a42 0x770428485c881caa54da1932e2d3ec))),B5 0 (Q 0x94d22045e43b9b9e41 0xeca0212644968845a9342263c467d0e2d4a26e) (B2 30 42 (Q 0x39a552ae1c668e6409608727d55f9c44029a92167982 0x31440a300241437d712538aa2995531a250b) (B2 12 399 (B2 33 0 (Q 0x40a5bd5dc5a708d4ce4c581 0x5807746908270681c8a04aa9d4366644b7d6d1952273) (P 0x582ca06c8892844750d9ce0a2d348)) (B2 33 0 (Q 0x1028a7bbdffdc4 0x2c03ba3484138340e45aa750d99912df5b415489ccaa04a) (Q 0x1212a5629544dcb 0x791f92c141c5d04fd55a2934e293485569e88e851)))) (B2 33 0 (B2 30 42 (P 0x5827746fb0340e25c0) (Q 0xc7b3fa9771200e 0x2c13b830c4038240c55c8b049a9b43265c4a7d4d1551a72)) (P 0x1608e51365282)) (Q 0x34d43ecf847286425532453df23371e43 0x771f4ad040a5ac4b11509153285cca892d1151271) (Q 0xc9f919d6af8a156dee43755516c01a93e2df1a41bc1fe92d108ac7f4075521a0044f94382620ec3 0x8158a0487d25ae24a7154532aa650b),B2 33 0 (B5 0 (Q 0x58c8ad851336d81e3448524c35760b00b9ac1 0xed20362844d69046a95426644577d2e314aa6f) (Q 0x157d29bc960050ab14133820a8b0cd 0xee20512afa56a16b09153285cca8b2d0d51271) (Q 0xc4e307312818e44d 0x700771f4aea40a5ac4b11509153285cca8b2d0d51271) (Q 0x12021cf0b2fcb1bbf760084756851567cccb6aa2b004f740df7de40307f258c429217b2219b9283 0x40cc5424bea2d8a61a245a4e532ea6d0c) (Q 0x72aafee87c2730c1e49f73dc494b1446e7c15291117004307ebaf3691bc1ca2e2d1499af61bade21a00e514b12d360ec3 0x103315092fb22d27254732ea6d0c)) (B5 0 (P 0xe200) (Q 0x157d29bc960050ab14133820a8b0d4 0xf1a0c138fc16d97209f54e894d18c0d0d54a78) (P 0x1629461ca26c2) (P 0x1631471b02701) (P 0x1631471b02701)),B5 0 (Q 0x27b9318cea0fbd0f641 0x1d7404244882cf08951e834c58a8f994926c) (Q 0x9e06ff22c968ccc34b182609210ee0ca 0x1d9408249f32d12d011aa4d0898f159a1a6e) (Q 0x77755fa54568f80a63be284da204d4e50a 0x765020925a2f9cb4046a9342263c5674cd0d4fa6e) (Q 0x1ae8570a38722c59d4a7b460d05b1b54a95fd0b12853657b328fad0b03d938ae0f8a2ac7e4d7041c9909a0f5de283 0x102b127d211da24574df322a5509) (Q 0xa43fd7edb9a8848f531d95bbbe1c0643 0x1da40a24c23ad2542556a550999115df4a6f),B3 4 0 (Q 0x101d43db64180 0x844872cf38551e834c58a8f992205e) (Q 0x202507e2ef580 0x84c882d1389526844c7884fa123060) (B2 33 0 (B5 0 (Q 0x44d225ae794929e01 0xed20412844d69043a95426644577d2e314aa47) (Q 0x266dd89496003291867338220b08d 0xee20612afa56a16b08b53285cca8b2d0d51249) (Q 0x4fd96eda2da88328d3254ce637d77243 0xee20612ab52a650b995165f53a9544924b5845) (Q 0xd79f53f1bd12cc2ea5d82e909a10ba3cb1278da8052ed5ba52a2a00f4edfc1c6402c72f58c42b818fb88b9243 0x81d8a8467d8a91a245a49532ea6d0c) (Q 0x266b5df17f328c1a466b1756ba1079f64886efa80120ae2af376eb00edf6d37c45dac725348428e984f32a6d283 0x103b157d811951c5a49532ea6d0c)) (B5 0 (P 0xe200) (Q 0x266dd89496003291867338220b094 0xf1a0d138fc16d97209954e894d18c0d0d54a50) (P 0x1629461ca26c2) (P 0x1631471b02701) (P 0x1631471b02701))),B3 5 0 (Q 0x1019c3cc13d80 0x84086ace38551a82cc48a6f952185d) (Q 0x98801021f434c40f81a8820c8238bf3ab1815104a 0x168954426705f444298e91aa4d08) (Q 0xc6a6733898544f087 0x3ac8044810f59d51a82cc48a6f9521840),Q 0xeaf320e21c0a250c7aa041b3e835cc668f38090d8b53d4468e02c015382dd48380b15c200105 0x636f8d071c18a330aa2503] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem fXw(z:iW)(J:ℚ)(b:J+512<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):eEp z:=by
 have h:=pay ⟨4000000500,3916248342,-3760335333,814594028,2256318539,-3070912427,-592487450,0,102633375,3760335363,55841089,447486585,-1234232417,10227046,118436529,0,69169843⟩ (2044215) (31423132) ⟨by decide,by decide,by decide,ihU⟩
 dsimp only[eEp,iV,coords,dJW,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (4:ℚ)/2*h+(125692528:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem i13(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):gds z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem dEv(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 256 d C->0<=T0 256 z d+C*z.mix):cWu z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem ezM(z:iW)(pay:∀ (d:jA),oU .f 128 d->0<=T0 128 z d):dIM z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem f5Q(z:iW)(pay:∀ (d:jA),oU .a 512 d->0<=T0 512 z d):eEV z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem f5K(z:iW)(pay:∀ (d:jA),oU .a 1024 d->0<=T0 1024 z d):eEQ z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem aPa(z:iW)(pay:∀ (d:jA),oU .g 32 d->0<=T0 32 z d):a5Z z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem nW6:aeO 128 ⟨81169957,66795237,-113233344,33634581,22982216,-56616657,-32512660,13473442,50451814,106545718,0,822331,120,0,0,0,0⟩:=evC (B3 0 0 (B2 42 0 (B7 0 (Q 0x2010804e22580 0x3dc1a222485056) (B2 30 0 (Q 0x46140406 0x807baa5885845) (Q 0x100d22d80d42 0x348403dd59259085857)) (Q 0x11850101245b01942 0xb290110cf794b8cc) (Q 0x11850101245b01942 0xb290110cf794b8cc) (Q 0x11850101245b01942 0xb290110cf794b8cc) (Q 0x11850101245b01942 0xb290110cf794b8cc) (Q 0x11850101245b01942 0xb290110cf794b8cc)) (Q 0x1913840d 0xc87c8b448905e)) (Q 0x82100804e22580 0x1ec0cd10a72c83052) (Q 0x7e100804e22580 0x1ec0cd10a72c83052)) (B2 40 0 (Q 0x5a0010c600077bf04d80 0xe33d7586808aa84d) (Q 0x80134406 0x16190409a701013c1)) (B2 40 2 (B2 30 51 (B2 11 0 (B2 2 0 (P 0x1d018020902909086c341) (Q 0x19298c79203c2548404 0x1d018020902909086f7580acd)) (Q 0x8f43b1582edf4ad9605403 0xe73de6008108b082)) (B2 31 0 (B2 40 1 (Q 0x1fd20d98f5afa1c0 0x104f756f15f214824e2857) (Q 0xa00c55a536d80 0x1cf104f756322530259084057)) (B2 0 77 (Q 0x6455328404 0x80c188b882386f7502981) (Q 0xef4b2b528404 0x80b188b882386f7502981)))) (B2 33 0 (B3 1 0 (B2 30 42 (Q 0x62cc899922b108668ba7581 0x3a0894403dd616b294b043) (Q 0x327f6469404 0x58459063080418421c09d07baa5932843)) (Q 0x3260318403 0x1cf448500459077b8b254a842) (Q 0x12e48b6008c042f3980 0x2c1112828a3bdc52a790d1842)) (Q 0x12e48b6018aca9ef582 0x2c111e840a6be25367a8d4848))) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem f5l(z:iW)(pay:∀ (d:jA),oU .even 128 d->0<=T0 128 z d):eEl z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ill:a4N .skip 32 ⟨122447167,100855794,-197194099,43182791,56158896,-97852522,-30418555,-372254,29761790,114566569,0,13242396,-27329969,6317799,4466258,0,0⟩ 0 3158897:=aC [L 0x40c81b5c3c406d7345002878dc96322903045803062bc0608d082d89802001819b8944884ca450143c6fb181,L 0x1a3222d70f101b5d71400a1e34a585a01a29028c5803062bc0600500813420b626008006066e250703373942884ca450143c6ab181,L 0xb5c3c406d7dcc029234a3622213291438c4009f600bee1399823420b626008006066e250c52469a181,L 0xb5c3c1412d713e502878e4a988221329060c8a40d959c0c18acfa60b420b6218080006066e2181154cb150543c73bd81,L 0x4f9d284dc8c11ffc50452a18b05c0171931797144f9ce398290d16e460d5cbc8a05c03368e7c07009f39c701c13762c1827008840666d50260ae3268ed81,L 0xa08f076dc111c01dc604a4fee3e5c017193011714a08ea2582d4f7c0460d7e68cfe5c04b9a45c0701411d4481c151731c92700c84096a0c1260ae3268ed80,L 0x215922a0712214b41411ee2ff3870c60c6e881c2417064160998e5ec182ca0a0886044d13971804955eb607049c622261c0181012134a6183105c1c0d708ca09c5180,aAN,aAN,L 0x7cf6941817140527871a49888b582176d2c307045f7a4501c02e4cf74870587e702f1c0124c445a08063d67d361c0581004246bb61c21ea0ef85708462b7911c0,L 0xb5c3c0504bb2d8b01c62e1595b60a2132901843062bc0070170acad81c13420b62070080406066e20605943804d80b856978608b396ca180,L 0x4cae95060447f22cce2061451bc61708e60154c1c2543c7608704471f0e7f20028a378c2080457f73356200d8100a2ad9d61c151470cd570467d7c491c0] [L (iY (iY (iY (iY _h7 268 0x13794d800003e1289) 193 0x226e8b) 109 0xe232b9) 38 0x7),L 0x4403559c20542bde086045b66803e20311ff12be080a3fe257d82320c2438716ed2b2911c1bc1008d971bf1c11100d5670806075cee3dc0,L 0x6254ce327105db8ef18160837bac70f394fb4b9c298545db60846478491c11347335870d541e5659c1421031b50c898135c1bbd170482a9e7adc0,aMP,aMP,L (iY (iY (iY (iY _h7 268 0x5725bf80000a9d56d) 193 0xaad4af) 109 0x6a749d) 0 0x18000000001),L _hr,L (iY _hr 0 0x7)] [B2 45 0 (L 0x75272ac60c5cd79ffb2001bf661807186a2c5490e06dfb30c5115f6596d1c2165b76d06802e06c4e85c2148c1eb36804528803e224faa709b4b5bc980dbd08f067057ab0f299c0) (L 0xe019a8184b5c3c404a4bab1d861c033551221329142328488c601672d95421fe127e6048006066e250b5d48954023c6fc260457e7b2580),B2 45 0 (L 0x8852d050f4391ca1871ee3015472cc0434e98227567d34702ae67e018217e8dde87046040484d29860cd8a29d9801e203d960938c444d80) (L 0x17d67f901c416b878060549756381c62facff261dcf1ec239c0b396ca0608cbdf9d91c1401030337101831109948070092522665c02a10ba2470492522665c0),B2 45 0 (L 0xaa678450c50578291c7269bc1a972da515939822e08c0c2703822cd4d821de3156270478405a6073e60c5a09d39813c407b2605a51593980) (L 0xd8f67c81c44f85a45044811adc5c61b1ecf9610ee861f18273c93746009d23f0d82df281726078002a2d02e613547cccd802d61df0e70444302ebdc0),L 0x4128e3a9c350f20ddcc0b398338cd2c50737a578d895bd43107616661dc01c0f8f96128001e2026a60caa48d8182,B2 45 0 (L 0x1ff368c60d333bdd71c773d344fb72c573ab661c1226cb3c601f13c96f9c02cdc52e170966a50099c15a10043c856e9c21bd96c86700573ab661c0) (L 0x38c41fc618baf8014016608f960ed70f101292eac76185d7c104884ca450935bb3598059cb655087c9ca29812001819b894226b692a60221329140)] [axr,aCr,L 0x14c49db070c6d9981ee2004f520f40718d68b6e38a0627a907a61099bcb10e2022f8f30ba28010c875a6820260b6c9290804ea080b03c152870be4b06f41c18645a4a77009bdf8106201,L 0x4cae95060d08d812a1c07b2dac2071a2375ab19c63d96d61608e60154c1c1119be21c8808b20be719c0160bf0fc08087c3b7bbc201d8100a2ad9d61c34650404d7005868548a201,L 0x7fcda3060e3d78a4e1c06a3fba807184778bb20a06351fdd461054606c9e202c5ff1dc27007a372d782022b826b3108045a08043c856e870d7f578d41c1500bc58770061d25ab6201,B2 30 11 (B2 33 0 (B2 11 0 (L 0x110a5a1435f59fe461c915c1061f86d78b708cc72f618121e6f91c70cc45bb231c4c000909a5318493bdef16013a865331c12ddb6810704c037d731c0) (L 0x8852d050efacff21872dfe0fee71c6e90cc58166397b061173f179980268057807085fa377a1c1181012134a618478d874d60097a099a1c2270b2dc8700dd219881c0)) (L 0xa005c086028400c0068022005803)) (L 0x1c7e4406048852d14316ca3023c0ade18663e396061e0d6931981198e5ec604f73cdd5833ff1ef360854a2cc71c16000484d29984131364060ad4620b580),L 0,L 0x651d588e20150f12b861054ec2671206492588cc703711bbf21c5e72bbd3608f2c88421c21afb0e8600f54dc139c01da2992de80e5ba80801c1e4100abb74291c36e2381e970b360ab411c0,L 0xca8d3c8604b5c3c143981057d67c01855cb521460119913e1882213290607426b900ace5640446a61bf9c01a10345120001819b886088e69eb582,L 0x110a5a01835f59fe4071f79f98f81c72201d72604cc72f601c11899a6c0708494faed82007c363b80705100eb901c2c0100909a5301c27cfcb287704f293931dc1,L 0x8852d1432facff261dee3015589198e5ec6124a7d76d803e1b1dc60488075c9826000484d299821a5ec6b60052469a181,L 0x4057cdc60510a5a1435f59fe461f79f98f989331cbd860462669b1821253ebb6701f0d8ee1814403ae460b000242694c608bbc1b4d81] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem bHr(z:iW)(J:ℚ)(b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:jA)(C E:ℤ),u9u .skip 32 d C E->0<=T0 32 z d+C*z.mix+E*J):eE2 z:=by
 have h:=pay ⟨122447167,100855794,-197194099,43182791,56158896,-97852522,-30418555,-372254,29761790,114566569,0,13242396,-27329969,6317799,4466258,0,0⟩ (0) (3158897) ⟨by decide,by decide,by decide,ill⟩
 dsimp only[eE2,iV,coords,cf7,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (4:ℚ)/1*h+(3158897:ℚ)/1*b
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem igY:Rules53 .p 512 ⟨111254767,99858686,-245700226,60477525,62372713,-122850098,-39380708,0,7942232,291684130,0,11495972,-30634324,239944,1405654,2415602,2960837⟩:=rC [Q 0x46148405 0x9c98920e212c952e81885041,Q 0x735a186021048020640c1ed584 0xc911531641c4240e74885859,P 0x1c2b1d4a9080ac70646c4c40930c2,Q 0x2b790a001d1ade3ab52c40084 0x6388840a7948484198723a26a97,Q 0xd8ccc86c660050442d08e183 0x4cac652841c2a9c098323225a02,Q 0x5e864044e0617b5e2562efc45 0xc811271025cc390513903100,Q 0x930fb3ddd439acfc962c80085 0xc811271261c8f89c81885058,Q 0xfe103e6e339d82 0xf702f9cf21420260c8d898b59020c6] [B2 44 0 (Q 0x15eb2f52a0043 0x2c57b8178e491598523225a00) (Q 0xc00731262d41 0x58a7242acc291912deea00),Q 0x1071f63d8a6002062dfae601c1 0x58a7266148c896f7104055,Q 0x51900158c00c45bf5cd80 0x1cf11530e46c427b8b1904856,Q 0x57b52158a200204b10b3615c0 0x2c4228218e44c1917129eda07] [B2 45 0 (Q 0x7010ab4116980 0x16388bc0731247c4e7c48088505a) (Q 0x8010b7da7635dc2 0xb1ce988bc0731247c4e7c28008505a),B2 45 0 (Q 0x2019f9d28540 0x16488dc0731a48c447c88088605c) (Q 0x400218be06a6a1600 0xb24ea88dc0731a48c447c68088605c),B2 45 0 (P 0x5922348605cc0731a48c507c881c0) (Q 0x80113816a1542 0xb24ea88dc0731a48c507c68008605c),Q 0x18128405 0x1f01c014931241c425969a08505a,B2 45 0 (P 0x58a70444c8b894f80840589878080) (Q 0x8874737b71b80083 0x74562a011138026148d898f7c84058)] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0x5012bfcb08181 0x16408c0b6708a7cc5925111f1a0b,Q 0x700fc57230181 0x16388b0b4708a74c4923141f120a,B2 30 204 (Q 0x8b3be7d604c08 0xeb08040443421add98f21a22be5) (Q 0x40117a550543 0x3aa804404c790d115f1aca4d65948685d),B2 30 179 (B2 11 0 (B2 2 0 (P 0x1d71802090210e08ac781) (Q 0xd61c1dc5c1f021e2ae4601c0 0xeb20411c1156f4c890f151f30d2)) (Q 0xbb8fa2e9c15012bfccbb183 0x3003aa474424c790d14df2a0d)) (B2 31 0 (Q 0x3c10aa7746ed85 0xeaaca404600b508198f21a29be57469ac8605d) (B2 31 1 (B2 0 333 (Q 0x3004401 0x8076043a0429cc7cd60cc) (Q 0x6897dd53301d6e5d102 0x100eb906186b310214f9932222abe774aa7d369ab)) (Q 0xc00d46cbc3585 0x2cb3ac600b508299121e2a3e67488108705e))),Q 0x7c4fe0d869528a70a7187f086 0x16408c0b670d004c5925111f1269,B2 33 0 (B5 0 (Q 0xa42b1001616531614c09 0xeb2c240632c48cc792b151f338053a9b086846) (B2 30 170 (Q 0x53adc7550d608c 0x1da10081889ad29952622bbe874ea8137849) (Q 0x10248d615f182 0xec880702b15031129952622bbe75409bca8049)) (Q 0xae8f50c4025720a7c981 0x588245091c599325e2b3e774ca7d37048) (Q 0x6d8150510285747a0181 0xecb8058a81a654988aef9d872a04de55088049) (Q 0x6d8150510285747a0181 0xecb8058a81a654988aef9d872a04de55088049)) (Q 0x20badd0529d8b651b00e 0x2c1284251c32123913324d4597d2a893884b),Q 0x12470b54d4910efc602009c0 0xb194c08a0b282ce14c392113df0267,Q 0x2d7f510916bfa80070866485 0xb1c2d14e116828e0cc4923141f1243,Q 0x970894b800408ffc84 0x16308a41270661c9089ef8521059,Q 0x381b154618e60d619922192021614e60d61980771d949607c03 0x630225043e048330a47c4e] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem a2r(z:iW)(pay:∀ (d:jA),oU .p 512 d->0<=T0 512 z d):a2F z:=by
 have h:=pay ⟨111254767,99858686,-245700226,60477525,62372713,-122850098,-39380708,0,7942232,291684130,0,11495972,-30634324,239944,1405654,2415602,2960837⟩ ⟨by decide,by decide,by decide,igY⟩
 dsimp only[a2F,iV,coords,aJ7,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem f5X(z:iW)(pay:∀ (d:jA),oU .f 64 d->0<=T0 64 z d):eE6 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ikp:aeO 256 ⟨505081015,302383695,-413469835,202003482,148559984,-151191573,-200065637,-16060050,49180269,10,0,32120106,420885,0,0,0,0⟩:=evC (B3 0 0 (B2 42 0 (B2 30 0 (B2 31 0 (Q 0x1000a09e9544 0x4d32152a60085056) (B2 11 0 (Q 0x11f250806 0x18029622e214cc8cb) (Q 0x1004eb03a3984 0xc006489b52c66485857))) (B2 31 1 (Q 0x200c849132581 0x6006889a630a5485056) (B2 31 3 (Q 0x11f250806 0x60069082632a5885857) (Q 0x11f250806 0x3484130952c66485857)))) (B2 31 0 (P 0x18019228d90a9e22617ce) (P 0x2866ac0))) (Q 0x102200849132580 0x19a2598229139665083052) (Q 0xfe100849132580 0x19a2598229139665083052)) (B2 40 0 (B2 0 0 (Q 0x4817fbb5c030020179e61600201 0x3244931951a71cc804e) (B2 0 1 (Q 0x4817fbb5c030020179e61600202 0x32849b1a51c720c884f) (B2 33 0 (Q 0x4817fbb5c030020179e61600203 0x32c4a31b51e724c9050) (Q 0x4817fbb5c030020179e6160020a 0x6909b52c740cc857)))) (Q 0x7f1006c79ebd80 0x64091612718a728c4046648204d)) (B2 40 2 (B2 30 102 (B2 33 0 (B2 31 0 (Q 0x648f510627e516600404 0x3a03484104352e53504980) (P 0x74069082626814c016321215c3)) (P 0x1d61b02210594321e1245)) (Q 0x26a2015e2d2e14e01 0x1cd1a02010194a52868483855)) (B2 33 0 (B4 0 (Q 0x994b50a21cd241fec44 0xb08e83134003184594952c994d1843) (Q 0xa53ec6802073c02104503d36dc1 0x3155303502c94f406748d288d) (Q 0x12c0d9b981e324841a405 0xe8b1440234c46a9748469084858) (Q 0x4503d36dc4236d9210081878084 0x31352c3482b9c129a894d188c)) (B4 0 (Q 0x4236109dbe45bf1fd4213c48b 0x75d001441b223d892d153a9b0d504a) (Q 0xa008397cb7300715398f886e603 0xeca0128c36d8aadc53e6b08a056) (Q 0xbf632559c83d08ec1614904c 0x761009451b4c514f113090b55211ab) (Q 0x74af0aadcb3c020f8ec4b201c7 0xe0a2c28836589ada53a6a889054)))) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem bHs(z:iW)(pay:∀ (d:jA),oU .even 256 d->0<=T0 256 z d):bRd z:=by
 have h:=pay ⟨505081015,302383695,-413469835,202003482,148559984,-151191573,-200065637,-16060050,49180269,10,0,32120106,420885,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,ikp⟩⟩
 dsimp only[bRd,iV,coords,a9V,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem cUo(z:iW)(pay:∀ (d:jA),oU .p 32 d->0<=T0 32 z d):cyr z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
open Fj Fj.O9
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows
open jZ.jY
theorem fF4(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):ezA z:=by change (0:ℚ)<=0;exact le_rfl
theorem fF5(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):ezB z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
end
