import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.Rates85AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.Rates85AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.Rates85CompanionHaX71
import ProximityPrize.SubmissionBinaryLower.Rates85DropPrice720
import ProximityPrize.SubmissionBinaryLower.Rates85LocalA64At64x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG128At128x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At1024x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At2048x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At256x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At512x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG12863x217
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG25663x478gen71s0r18
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x227tr4
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85PXFirstPart2N71
import ProximityPrize.SubmissionBinaryLower.Rates85PointF3263
import ProximityPrize.SubmissionBinaryLower.Rates85PriceCaseP32y60
import ProximityPrize.SubmissionBinaryLower.Rates85PriceEarly65Part0N71
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive0x129q3N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive0x130q3N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive1x105q0N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive1x89q3N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseF128x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseP32x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.Rates85StableE6463
import ProximityPrize.SubmissionBinaryLower.Rates85UnitTickets72x0
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uCLe (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤T0 1024 z d):F784 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=1024) (by decide))⟩
 dsimp only [F784,holds,coords,R784,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLf (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤T0 2048 z d):F785 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=2048) (by decide))⟩
 dsimp only [F785,holds,coords,R785,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLg (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F786 z:=by
 have h:=pay ⟨3841928214,2115855192,-2345176817,1166506008,786092945,-990726757,-1115400716,246281655,278202680,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDNc⟩⟩
 dsimp only [F786,holds,coords,R786,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLh (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F787 z:=by
 have h:=pay ⟨1271269658,1015172944,-1211290587,302142515,706380473,-605645304,-292000284,-119596666,100051681,267091658,0,5000000000,-268791915,35337996,25509784,0,5558427⟩ ⟨by decide,by decide,by decide,uDNf⟩
 dsimp only [F787,holds,coords,R787,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx7 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F788 z:=by
 have h:=pay ⟨2353081449,1076425475,-1210371682,564016062,424499012,-988514474,-567149259,95233252,145784044,540642560,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDd2⟩⟩
 dsimp only [F788,holds,coords,R788,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx8 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F789 z:=by
 have h:=pay ⟨1635884991,1106800508,-1243534802,400281737,635087849,-403432423,-199862855,-117403056,235924632,0,0,5000000000,-381407727,113243844,24574548,0,18873971⟩ ⟨by decide,by decide,by decide,uDNU⟩
 dsimp only [F789,holds,coords,R789,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx9 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F790 z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=128) (by decide))⟩⟩
 dsimp only [F790,holds,coords,R790,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyA (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F790 z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=2048) (by decide))⟩⟩
 dsimp only [F790,holds,coords,R790,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyB (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F790 z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=256) (by decide))⟩⟩
 dsimp only [F790,holds,coords,R790,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyC (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F790 z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=512) (by decide))⟩⟩
 dsimp only [F790,holds,coords,R790,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyD (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F791 z:=by
 have h:=pay ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩ ⟨by decide,by decide,by decide,uDNk⟩
 dsimp only [F791,holds,coords,R791,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLi (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F792 z:=by
 have h:=pay ⟨3275035500,2773539577,-2668628273,1064955168,1119008856,-546596060,-739983691,0,128019346,5000,0,6000,-503663631,100,11174093,51152140,50919473⟩ ⟨by decide,by decide,by decide,uCgU⟩
 dsimp only [F792,holds,coords,R792,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLj (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F793 z:=by
 have h:=pay ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,(uAH3 (P:=128) (by decide))⟩
 dsimp only [F793,holds,coords,R793,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLk (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F794 z:=by
 have h:=pay ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,(uAH3 (P:=256) (by decide))⟩
 dsimp only [F794,holds,coords,R794,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLl (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F795 z:=by
 have h:=pay ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,(uAH3 (P:=512) (by decide))⟩
 dsimp only [F795,holds,coords,R795,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLm (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F796 z:=by
 have h:=pay ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,(uAH3 (P:=1024) (by decide))⟩
 dsimp only [F796,holds,coords,R796,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLn (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F797 z:=by
 have h:=pay ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,(uAH3 (P:=2048) (by decide))⟩
 dsimp only [F797,holds,coords,R797,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAs (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤T0 256 z d):F798 z:=by
 have h:=pay ⟨1731899392,300099584,-4801593344,1074685472,1326111200,-2400796672,-657213920,0,44119437,1548093440,0,276301824,-701898516,0,65159508,2704682,48127382⟩ ⟨by decide,by decide,by decide,uBR6⟩
 dsimp only [F798,holds,coords,R798,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLo (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F799 z:=by
 have h:=pay ⟨3043779282,1552694167,-4572197481,1390858616,1034454662,-992803314,-1374491190,170018314,323669303,657364105,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDNa⟩⟩
 dsimp only [F799,holds,coords,R799,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyE (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F800 z:=by
 have h:=pay ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩ ⟨by decide,by decide,by decide,uDNX⟩
 dsimp only [F800,holds,coords,R800,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyF (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F801 z:=by
 have h:=pay ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBVJ⟩⟩
 dsimp only [F801,holds,coords,R801,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLp (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F802 z:=by
 have h:=pay ⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩ ⟨by decide,by decide,by decide,uCgR⟩
 dsimp only [F802,holds,coords,R802,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyG (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F803 z:=by
 have h:=pay ⟨1615291687,1417633487,-1586429013,346573513,947435034,-1293992548,-314124744,0,87405177,5000,28971902,43328664,-459508171,3130431077,19063073,36191002,45781479⟩ ⟨by decide,by decide,by decide,uCgQ⟩
 dsimp only [F803,holds,coords,R803,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgB (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F804 z:=by
 have h:=pay ⟨1615002398,1131579059,-1586520287,344122791,949960865,-1294067657,-316103236,0,89797542,5000,28973267,43346964,-458369276,3122079569,18450097,37043138,45574246⟩ ⟨by decide,by decide,by decide,uBh4⟩
 dsimp only [F804,holds,coords,R804,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgC (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F805 z:=by
 have h:=pay ⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩ ⟨by decide,by decide,by decide,uBh6⟩
 dsimp only [F805,holds,coords,R805,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATy (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤T0 32 z d+C*z.mix):F806 z:=by
 have h:=pay ⟨1612758065,1132327567,-1587228403,374834672,919831687,1294650360,-285366441,0,89087572,5000,28983862,41669583,-512144064,100,60867585,0,17707771⟩ (18218297) ⟨by decide,by decide,by decide,uBh3⟩
 dsimp only [F806,holds,coords,R806,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgD (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤T0 256 z d+C*z.mix):F807 z:=by
 have h:=pay ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ (0) ⟨by decide,by decide,by decide,uBX1⟩
 dsimp only [F807,holds,coords,R807,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyH (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F808 z:=by
 have h:=pay ⟨2017870472,1236265091,-2322243505,640883560,697261361,-1163415306,-809773289,12581560,281417656,1972824275,27213467,23962430,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBh5⟩⟩
 dsimp only [F808,holds,coords,R808,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLq (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤T0 512 z d+C*z.mix):F809 z:=by
 have h:=pay ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ (48656917) ⟨by decide,by decide,by decide,uBX4⟩
 dsimp only [F809,holds,coords,R809,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C → 0≤T0 1024 z d+C*z.mix):F810 z:=by
 have h:=pay ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ (0) ⟨by decide,by decide,by decide,uBWq⟩
 dsimp only [F810,holds,coords,R810,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyJ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤T0 512 z d+C*z.mix):F811 z:=by
 have h:=pay ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ (0) ⟨by decide,by decide,by decide,uBWv⟩
 dsimp only [F811,holds,coords,R811,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyK (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤T0 128 z d+C*z.mix):F812 z:=by
 have h:=pay ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ (0) ⟨by decide,by decide,by decide,uBWo⟩
 dsimp only [F812,holds,coords,R812,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyL (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F813 z:=by
 have h:=pay ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ (26014189) ⟨by decide,by decide,by decide,uBWt⟩
 dsimp only [F813,holds,coords,R813,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgE (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F814 z:=by
 have h:=pay ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,uBXt⟩
 dsimp only [F814,holds,coords,R814,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgF (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤T0 128 z d+C*z.mix):F815 z:=by
 have h:=pay ⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩ (44174863) ⟨by decide,by decide,by decide,uBWp⟩
 dsimp only [F815,holds,coords,R815,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgG (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤T0 32 z d+C*z.mix):F816 z:=by
 have h:=pay ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ (0) ⟨by decide,by decide,by decide,uBX2⟩
 dsimp only [F816,holds,coords,R816,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyM (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F817 z:=by
 have h:=pay ⟨1933399889,1800386943,-1691291443,448730729,948587164,-1397301894,-460499907,0,153713378,1699873056,25421791,37457009,-378947661,100,2360968,36022828,43573551⟩ ⟨by decide,by decide,by decide,uCgV⟩
 dsimp only [F817,holds,coords,R817,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyN (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F818 z:=by
 have h:=pay ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDB9⟩⟩
 dsimp only [F818,holds,coords,R818,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgH (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤T0 1024 z d):F819 z:=by
 have h:=pay ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,uBXw⟩
 dsimp only [F819,holds,coords,R819,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyO (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F820 z:=by
 have h:=pay ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ (19289154) ⟨by decide,by decide,by decide,uBh2⟩
 dsimp only [F820,holds,coords,R820,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyP (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤T0 512 z d+C*z.mix):F821 z:=by
 have h:=pay ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ (15297580) ⟨by decide,by decide,by decide,uBWu⟩
 dsimp only [F821,holds,coords,R821,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyQ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C → 0≤T0 2048 z d+C*z.mix):F822 z:=by
 have h:=pay ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ (25812724) ⟨by decide,by decide,by decide,uBWs⟩
 dsimp only [F822,holds,coords,R822,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤T0 16 z d+C*z.mix):F823 z:=by
 have h:=pay ⟨4158180365,3708783597,-3483441227,910822056,1967393006,-1552339566,-753687323,0,205291602,721773751,52364543,415283167,-993347641,10,119172177,0,57406570⟩ (0) ⟨by decide,by decide,by decide,uB7z⟩
 dsimp only [F823,holds,coords,R823,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uATz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F824 z:=by
 have h:=pay ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ (22450579) ⟨by decide,by decide,by decide,uDyk⟩
 dsimp only [F824,holds,coords,R824,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyR (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F825 z:=by
 have h:=pay ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBXu⟩⟩
 dsimp only [F825,holds,coords,R825,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyS (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F826 z:=by
 have h:=pay ⟨5364728585,4681786279,-4504698101,1631768072,2054794349,-1247173705,-681693506,81080829,638515140,5000,0,6000,-1418915692,100,88682448,0,35473063⟩ ⟨by decide,by decide,by decide,uCg2⟩
 dsimp only [F826,holds,coords,R826,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem u4b (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F827 z:=by
 have h:=pay ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩ ⟨by decide,by decide,by decide,uCgS⟩
 dsimp only [F827,holds,coords,R827,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyT (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤T0 32 z d+C*z.mix):F828 z:=by
 have h:=pay ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ (0) ⟨by decide,by decide,by decide,uCgr⟩
 dsimp only [F828,holds,coords,R828,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyU (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F829 z:=by
 have h:=pay ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩ ⟨by decide,by decide,by decide,(uBAu (P:=64) (by decide))⟩
 dsimp only [F829,holds,coords,R829,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgJ (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F830 z:=by
 have h:=pay ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩ ⟨by decide,by decide,by decide,(uBAu (P:=2048) (by decide))⟩
 dsimp only [F830,holds,coords,R830,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyV (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤T0 256 z d):F831 z:=by
 have h:=pay ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,(uAjn (P:=256) (by decide))⟩
 dsimp only [F831,holds,coords,R831,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyW (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d → 0≤T0 512 z d):F832 z:=by
 have h:=pay ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,(uAjn (P:=512) (by decide))⟩
 dsimp only [F832,holds,coords,R832,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAt (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤T0 2048 z d):F833 z:=by
 have h:=pay ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,(uAjn (P:=2048) (by decide))⟩
 dsimp only [F833,holds,coords,R833,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT0 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤T0 16 z d+C*z.mix):F834 z:=by
 have h:=pay ⟨5000003000,4415238867,-4173774655,1772579655,1676839366,-3449403021,-502399959,0,657929541,2483575175,0,587221704,-1565568141,339949090,137976121,8603078,15331994⟩ (56658165) ⟨by decide,by decide,by decide,uCgq⟩
 dsimp only [F834,holds,coords,R834,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyX (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F835 z:=by
 have h:=pay ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,(uAjm (P:=128) (by decide))⟩
 dsimp only [F835,holds,coords,R835,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75ek208k182:JRulesB72 .e .psi 128 ⟨4000000500,3916248342,-3760335333,814594028,2256318539,-3070912427,-592487450,0,102633375,3760335363,55841089,447486585,-1234232417,10227046,118436529,0,69169843⟩ 2044215 31423132:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.he.1
  have J:=h.bi
  have K:=h.limit
  have M:=h.q.hr
  have N:=h.cz
  have S:=h.q.he.2
  have j:=h.pay.pos
  have YE:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,n,R,kz,YD,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨D,G,YH,d⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩
  ·have f:0≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by decide) with ⟨YA,O,o,l⟩|⟨YA,O,o,l,YG⟩
   ·rcases h.ucJ with ⟨U,x⟩|⟨U,x⟩|⟨U,x,g,YC⟩|⟨U,x,g,YC⟩|⟨U,x,g,YC⟩|⟨U,x,g,YC⟩|⟨U,x,g,YC⟩
    ·linarith only[A,C,F,J,N,j,un,ue,n,R,YD,D,G,d,l,f,U]
    ·linarith only[A,C,F,B,h.q.hs,J,N,j,un,m,n,R,D,G,d,l,f]
    ·linarith only[A,C,S,F,J,N,j,m,ez,R,D,G,d,l,f,U,x,g]
    ·linarith only[A,C,S,F,J,N,j,m,ez,R,D,G,d,l,f,U,x,g]
    ·linarith only[A,C,S,F,J,N,j,m,ez,R,D,G,d,l,f,U,x,g]
    ·linarith only[A,C,S,F,B,J,N,m,R,D,G,d,l,f,U,x,g,YC]
    ·linarith only[A,C,S,F,B,J,N,m,R,D,G,d,l,f,U,x,g,YC]
   ·linarith only[A,C,F,J,j,h.pay.pole.1,un,ue,n,R,YD,D,G,d,l,YG,f]
  ·have f:-256≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by decide) with ⟨YA,O⟩|⟨YA,O,o⟩
   ·rcases h.noGPay with U|⟨U,x⟩|U
    ·linarith only[A,I,B,YE,h.b0,h.so,az,hz.hw,D,U]
    ·linarith only[A,C,E,I,B,M,J,N,h.pay.floor,yn,ya,ez,n,R,D,G,O,f,x]
    ·rcases h.ucJ with ⟨Q,V⟩|⟨Q,V⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩
     ·linarith only[A,C,E,I,B,J,N,av,yn,ya,ez,n,R,D,G,O,f,U,V]
     ·linarith only[A,C,E,S,F,J,N,K,un,m,ez,n,D,G,O,f,U,V]
     ·linarith only[A,C,E,I,F,B,M,J,N,K,m,R,D,G,O,f,Q,W]
     ·rcases h.zero67 with P|P|P|⟨P,YB⟩|P|P|P
      ·linarith only[A,Q,P]
      ·linarith only[A,V,P]
      ·linarith only[A,C,E,I,F,B,M,J,N,K,m,R,D,G,O,f,Q,P]
      ·linarith only[A,C,E,F,B,M,J,N,K,m,ue,R,D,G,O,f,Q,YB]
      ·linarith only[A,C,E,F,B,M,J,N,m,yn,ya,R,D,G,O,f,Q,W,P]
      ·rcases step53 p (598) with YF|YF
       ·linarith only[A,C,E,I,B,M,J,N,K,m,R,D,G,O,f,Q,P,YF]
       ·linarith only[A,C,E,F,B,M,J,N,un,m,n,R,D,G,O,f,YF]
      ·linarith only[A,C,E,I,F,B,M,J,N,K,m,R,D,G,O,f,Q,P]
     ·linarith only[A,C,E,B,J,N,re,m,ue,yn,ya,R,D,G,O,f,Q,s,W]
     ·rcases h.zero67 with P|P|P|⟨P,YB⟩|P|P|P
      ·linarith only[A,Q,P]
      ·linarith only[A,V,P]
      ·linarith only[A,C,E,I,F,B,M,J,N,K,m,R,D,G,O,f,Q,P]
      ·linarith only[A,C,E,F,B,M,J,N,K,m,ue,R,D,G,O,f,Q,YB]
      ·linarith only[A,C,E,I,F,B,M,J,N,m,R,D,G,O,f,Q,W,P]
      ·linarith only[A,C,E,F,B,M,J,N,K,m,ue,R,D,G,O,f,Q,P]
      ·linarith only[A,C,E,I,F,B,M,J,N,K,m,R,D,G,O,f,Q,P]
     ·rcases h.zero67 with P|P|P|⟨P,YB⟩|P|P|P
      ·linarith only[A,Q,P]
      ·linarith only[A,V,P]
      ·linarith only[A,C,E,I,F,B,M,J,N,K,m,R,D,G,O,f,Q,P]
      ·linarith only[A,C,E,F,B,M,J,N,K,m,ue,R,D,G,O,f,Q,YB]
      ·linarith only[A,C,E,I,F,B,M,J,N,m,R,D,G,O,f,Q,W,P]
      ·linarith only[A,C,E,F,B,M,J,N,K,m,ue,R,D,G,O,f,Q,P]
      ·linarith only[A,C,E,I,F,B,M,J,N,K,m,R,D,G,O,f,Q,P]
   ·rcases h.noGPay with U|⟨U,x⟩|U
    ·linarith only[A,I,B,YE,h.b0,h.so,az,hz.hw,D,U]
    ·linarith only[A,C,E,I,B,M,J,h.pay.floor,yn,ya,ez,n,R,D,G,O,o,f,x]
    ·rcases h.ucJ with ⟨Q,V⟩|⟨Q,V⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩
     ·linarith only[A,C,E,I,B,J,av,yn,ya,ez,n,R,D,G,O,o,f,U,V]
     ·linarith only[A,C,E,S,F,J,K,un,m,ez,n,D,G,O,o,f,U,V]
     ·linarith only[A,C,E,I,F,B,M,J,K,m,R,D,G,O,o,f,Q,W]
     ·linarith only[A,C,E,S,F,B,J,K,un,m,n,R,D,G,O,o,f,W]
     ·linarith only[A,C,E,B,J,re,m,ue,yn,ya,R,D,G,O,o,f,Q,s,W]
     ·rcases h.zero67 with P|P|P|⟨P,YB⟩|P|P|P
      ·linarith only[A,Q,P]
      ·linarith only[A,V,P]
      ·linarith only[A,C,E,I,F,B,M,J,K,m,R,D,G,O,o,f,Q,P]
      ·linarith only[A,C,E,F,B,M,J,K,m,ue,R,D,G,O,o,f,Q,YB]
      ·linarith only[A,C,E,I,F,B,M,J,m,R,D,G,O,o,f,Q,W,P]
      ·linarith only[A,C,E,F,B,M,J,K,m,ue,R,D,G,O,o,f,Q,P]
      ·linarith only[A,C,E,I,F,B,M,J,K,m,R,D,G,O,o,f,Q,P]
     ·linarith only[A,C,E,S,F,J,K,un,m,ez,n,R,D,G,O,o,f,W]
  ·have f:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YA,O⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with U|⟨U,x⟩|U
   ·linarith only[A,I,B,YE,h.b0,h.so,az,hz.hw,D,U]
   ·linarith only[A,C,E,I,B,M,J,N,h.pay.floor,av,ez,n,R,D,G,O,f,x]
   ·rcases h.ucJ with ⟨Q,V⟩|⟨Q,V⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩
    ·linarith only[A,C,E,I,B,YE,M,J,N,av,n,R,D,G,O,f,U,V]
    ·linarith only[A,C,E,S,F,J,N,K,un,m,ez,n,D,G,O,f,U,V]
    ·linarith only[A,C,E,I,F,B,M,J,N,K,m,R,D,G,O,f,Q,W]
    ·linarith only[A,C,E,S,F,B,J,N,K,un,m,n,R,D,G,O,f,W]
    ·linarith only[A,C,E,B,J,N,re,m,ue,yn,ya,R,D,G,O,f,Q,s,W]
    ·linarith only[A,C,E,S,F,J,N,K,un,m,ez,n,D,G,O,f,U,W]
    ·linarith only[A,C,E,S,F,J,N,K,un,m,ez,n,R,D,G,O,f,W]
  ·have f:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YA,O⟩:=ugT (mix) D (by decide)
   linarith only[A,C,E,I,B,J,N,um,m,rb,ez,n,R,D,G,O,f]
  ·have f:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by decide) with ⟨YA,O,o⟩|⟨YA,O,o⟩|⟨YA,O⟩
   ·linarith only[A,C,E,S,F,J,N,j,m,uk,ez,kz,YD,D,G,o,f]
   ·linarith only[A,C,E,S,F,J,j,m,uk,ez,kz,YD,D,G,O,o,f]
   ·linarith only[A,C,E,S,F,J,N,j,m,uk,ez,kz,YD,G,YA,O,f]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 f m hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,x,n,uk,ur,ue,g,l,ay,W,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pole.1
  have D:=h.pay.pos
  have E:=h.q.hi
  have J:=h.q.hL
  have K:=h.q.hv.2
  have N:=h.cz
  have R:=h.q.hv.1
  have S:=h.q.he.1
  have U:=h.b0
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside f hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have V:-512≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨B,F⟩|⟨B,F⟩|⟨B,F,Q⟩|⟨B,F,Q⟩|⟨B,F⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨P,M⟩|⟨P,M,O⟩
   ·rcases hf with I|I
    ·linarith only[A,J,E,K,h.q.hK,h.bi,N,C,h.pay.floor,n,uk,W,f,m,lf,F,M,V,I]
    ·linarith only[A,J,S,E,R,U,j,N,D,C,n,g,l,W,f,B,F,M,V,I]
   ·rcases hf with I|I
    ·linarith only[A,J,E,K,U,j,N,D,d,x,W,f,m,F,P,O,V,I]
    ·linarith only[A,J,S,E,R,U,j,N,D,C,n,g,l,W,f,B,F,O,V,I]
  ·obtain ⟨P,M,O⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with I|I
   ·linarith only[A,J,E,K,U,j,N,D,d,x,W,f,m,B,F,O,V,I]
   ·rcases h.far1 f more B with YA|YA
    ·rcases ubS h.q.hp (by decide) (70) with s|s
     ·rcases step53 e (0) with o|o
      ·linarith only[A,R,h.q.ha,U,j,f,m,B,I,s,o]
      ·linarith only[A,J,E,R,U,j,N,D,C,n,g,l,W,f,B,F,O,V,I,o]
     ·linarith only[A,J,S,E,U,j,N,D,C,n,g,l,W,m,B,F,O,V,I,s]
    ·linarith only[A,J,S,E,R,U,j,N,D,C,n,g,l,W,B,F,O,V,I,YA]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨P,M,O⟩|⟨P,M⟩
   ·rcases hf with I|I
    ·linarith only[A,E,K,U,j,N,D,d,x,W,f,m,B,Q,M,O,V,I]
    ·linarith only[A,S,E,U,N,D,C,un,n,W,f,m,ef,B,Q,M,O,V,I]
   ·linarith only[A,J,E,K,h.bi,N,h.pay.floor,d,x,n,W,m,hw,gr,her,Q,P,M,V]
  ·obtain ⟨P,M⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,J,E,K,h.bi,N,h.pay.floor,d,x,n,W,m,hw,gr,her,B,Q,M,V]
  ·obtain ⟨P,M⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,J,E,K,h.bi,N,h.pay.floor,d,x,n,W,m,hw,gr,her,B,F,M,V]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev W x hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,s,o,uk,d,ue,m,n,ay,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.he.1
  have K:=h.q.hc
  have N:=h.cz
  have P:=h.so
  have Q:=h.b0
  have U:=h.q.hv.2
  have V:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step W with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 J
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩
   ·rcases nu with E|E
    ·linarith only[A,K,I,F,V,Q,P,N,B,C,o,m,n,W,hs,hL,wx0,wx1,wx3,O,E]
    ·rcases ubS h.q.hp (by decide) (95) with f|f
     ·linarith only[A,K,h.q.he.2,U,Q,P,N,B,um,j,W,hs,hL,wx0,wx1,wx3,O,E,f]
     ·linarith only[A,K,I,F,Q,P,N,B,j,s,x,hs,hL,J,wx1,wx3,O,f]
   ·rcases nu with E|E
    ·linarith only[A,K,I,F,V,Q,P,N,B,C,o,m,n,W,hs,wx0,wx1,wx3,wx7,O,E]
    ·linarith only[A,K,F,U,Q,P,N,B,j,s,W,x,hs,wx0,wx1,wx3,wx7,O,E]
   ·rcases nu with E|E
    ·linarith only[A,K,I,F,V,Q,P,N,B,C,o,m,n,W,hs,wx0,wx1,wx3,wx7,O,E]
    ·linarith only[A,K,F,U,Q,P,N,B,j,s,W,x,hs,wx0,wx1,wx3,wx7,O,E]
   ·rcases nu with E|E
    ·linarith only[A,K,I,F,h.q.hs,P,N,B,C,o,d,m,n,hs,rv,lmu,J,wx2,wx5,O,E]
    ·linarith only[A,K,I,F,h.bi,N,B,C,j,uk,d,hs,rv,J,wx0,wx2,wx5,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   have O:=rest3 (by omega)
   norm_num[urn,eSpec] at O
   rcases nu with S|S
   ·linarith only[A,I,F,V,Q,P,N,B,C,o,m,n,g,hs,hL,lmu,J,y71,w71,O,S]
   ·rcases uca nuq with E|⟨E,l⟩
    ·linarith only[A,F,U,Q,P,N,B,j,s,g,x,hs,lmu,J,y71,w71,O,S,E]
    ·linarith only[A,I,F,P,N,B,C,uk,d,g,hs,rv,J,y71,w71,O,S,E,l]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.q.hL
  have J:=h.q.hc
  have K:=h.q.hi
  have M:=h.pay.pos
  have N:=h.cz
  have O:=h.pay.pole.1
  have P:=high.w2
  have S:=h.bi
  have d:=h.b0
  have g:=h.so
  have YD:=h.q.he.2
  have YS:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨C,U,f,YL⟩|⟨C,U,f⟩|⟨C,U,f⟩|⟨C,U⟩|⟨C,U,f,YL⟩|⟨C,U,f⟩|⟨C,U,f,_⟩|⟨C,U⟩
   ·have j:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,m,x,YQ⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,D,YS,h.q.ha,d,g,hg,hw,B,C]
   ·have j:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,m,x⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,D,YS,h.q.ha,d,g,hg,hw,B,C]
   ·have j:-256≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,m,x⟩:=uqj (extra) C (by decide)
    linarith only[A,J,D,d,g,N,M,O,av,yn,ya,hg,ie,hw,B,C,U,f,x,j]
   ·have j:-256≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,m⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (57) with R|R
    ·linarith only[A,J,F,D,d,g,N,M,O,av,yn,ya,hg,B,la,C,U,m,j,R]
    ·rcases h.ueM high with ⟨Q,YA⟩|Q|⟨Q,YA,YI,YH⟩|⟨Q,YA,YI,YH⟩
     ·linarith only[A,J,F,E,K,d,g,N,M,av,ie,B,I,C,U,m,j,R,Q]
     ·linarith only[A,J,F,E,K,S,N,M,ut,av,ie,B,I,C,U,m,j,R,Q]
     ·rcases h.vCases with W|⟨W,o,YF,YE,YO,Yd⟩
      ·rcases ubS h.q.hp (by decide) (58) with s|s
       ·linarith only[A,J,F,K,D,d,g,N,M,ut,hg,B,C,U,m,j,Q,YA,s]
       ·linarith only[A,J,F,E,K,d,g,N,M,ut,I,C,U,m,j,Q,W,s]
      ·linarith only[A,YA,o]
     ·linarith only[A,YD,D,YS,d,g,hg,hw,B,C,YI]
   ·have j:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,m,x,YQ⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (51) with R|R
    ·rcases step53 e (0) with Q|Q
     ·linarith only[A,D,h.q.ha,d,g,hg,ie,B,C,R,Q]
     ·linarith only[A,J,K,D,d,N,M,O,ut,av,hg,B,la,C,U,YL,YQ,j,Q]
    ·linarith only[A,J,E,K,d,g,N,M,ut,av,ie,B,I,C,U,YL,YQ,j,R]
   ·have j:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,m,x⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (44) with R|R
    ·linarith only[A,J,F,YD,D,d,g,N,M,O,av,yn,ya,hg,B,C,f,x,j,R]
    ·rcases step53 k (83) with Q|Q
     ·linarith only[A,J,F,D,d,g,N,M,ut,av,ie,B,I,C,f,x,j,R,Q]
     ·rcases h.ueM high with ⟨W,o⟩|W|⟨W,o,YF,YE⟩|⟨W,o,YF,YE⟩
      ·linarith only[A,J,F,K,d,g,N,M,av,ie,B,I,C,f,x,j,R,Q,o]
      ·rcases h.vCases with s|⟨s,YN,YV,YU,YT,YM⟩
       ·rcases step53 e (0) with YJ|YJ
        ·linarith only[A,J,F,K,S,N,M,ut,av,ie,B,I,C,f,x,j,R,Q,YJ]
        ·linarith only[A,J,F,K,S,N,M,ut,av,B,I,C,f,x,j,R,W,s,YJ]
       ·linarith only[A,J,F,K,S,N,M,O,ie,B,I,C,f,x,j,R,W,s,YM]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with s|s
       ·linarith only[A,ay,o,s]
       ·rcases h.vCases with YJ|⟨YJ,Yf,Yx,Ys,Yo,Yn⟩
        ·linarith only[A,J,F,E,K,S,N,M,ut,ya,hg,B,C,f,x,j,Q,W,s,YJ]
        ·linarith only[A,o,Yf]
      ·linarith only[A,J,F,YD,K,D,d,g,N,h.pay.floor,ut,hg,B,C,f,x,j,W,YF]
   ·have j:-256≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,m,x,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨R,V⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n,YK⟩|⟨R,V,YG,n,YK⟩
    ·linarith only[A,J,E,K,S,N,h.pay.floor,av,ie,B,P,lm,I,C,U,f,x,j,V]
    ·rcases ubS h.q.hp (by decide) (42) with Q|Q
     ·linarith only[A,J,YD,D,S,N,ut,yn,ya,B,P,I,C,U,f,x,j,R,n,Q]
     ·rcases step53 p (399) with W|W
      ·rcases h.vCases with s|⟨s,YN,YV,YU,YT,YM⟩
       ·linarith only[A,J,S,N,ut,ie,B,I,C,U,f,x,j,R,V,n,Q,W,s]
       ·linarith only[A,YS,B,P,I,C,n,W,s,YN]
      ·rcases h.vCases with s|⟨s,YN,YV,YU,YT,YM⟩
       ·linarith only[A,J,E,K,S,N,ut,B,I,C,U,f,x,j,R,V,Q,W,s]
       ·linarith only[A,J,K,S,N,O,ie,B,I,C,U,f,x,j,n,Q,s,YN,YM]
    ·rcases h.vCases with Q|⟨Q,YA,YI,YH,YP,YW⟩
     ·rcases ubS h.q.hp (by decide) (42) with W|W
      ·linarith only[A,YD,h.q.ha,hg,lm,V,Q,W]
      ·linarith only[A,J,K,S,N,ut,B,lm,I,C,U,f,x,j,R,V,n,Q,W]
     ·linarith only[A,YD,K,P,YG,Q,YA]
    ·linarith only[A,J,E,D,S,N,ut,ie,B,lm,I,C,U,f,x,j,R,V,n]
    ·linarith only[A,J,E,D,S,N,ut,ie,B,lm,I,C,U,f,x,j,R,V,n]
   ·have j:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,m⟩:=ued (extra) C (by decide)
    rcases se I C with ⟨R,V⟩|R
    ·simp only at V
     rcases h.vCases with Q|⟨Q,YA,YI,YH,YP,YW⟩
     ·rcases h.ubv high with ⟨W,o⟩|⟨W,o,YF,YE⟩|⟨W,o,YF,YE⟩|⟨W,o,YF,YE,YO⟩|⟨W,o,YF,YE,YO⟩
      ·linarith only[A,J,F,E,S,N,h.pay.floor,av,ie,B,P,lm,I,C,m,V,j,Q,o]
      ·rcases ubS h.q.hp (by decide) (42) with s|s
       ·linarith only[A,J,F,D,S,N,ut,yn,ya,B,P,I,C,m,V,j,W,YF,YE,s]
       ·linarith only[A,J,F,E,K,S,N,ut,B,I,C,m,V,j,Q,W,o,YE,s]
      ·linarith only[A,J,F,K,S,N,ut,yn,ya,B,lm,I,C,m,V,j,Q,W,o,YE]
      ·linarith only[A,J,F,E,D,S,N,ut,ie,B,lm,I,C,m,V,j,W,o,YE]
      ·linarith only[A,J,F,E,D,S,N,ut,ie,B,lm,I,C,m,V,j,W,o,YE]
     ·rcases h.ubv high with ⟨W,o⟩|⟨W,o,YF,YE⟩|⟨W,o,YF,YE⟩|⟨W,o,YF,YE,YO⟩|⟨W,o,YF,YE,YO⟩
      ·linarith only[A,YP,W]
      ·linarith only[A,J,F,K,S,N,O,ie,B,P,I,C,m,V,j,Q,YA,YW,YE]
      ·linarith only[A,YD,K,P,Q,YA,YF]
      ·linarith only[A,ie,P,Q,YA,o]
      ·linarith only[A,ie,P,Q,YA,o]
    ·rcases h.ubv high with ⟨Q,YA⟩|⟨Q,YA,YI,YH⟩|⟨Q,YA,YI,YH⟩|⟨Q,YA,YI,YH,YP⟩|⟨Q,YA,YI,YH,YP⟩
     ·linarith only[A,J,F,E,K,S,N,h.pay.floor,av,ie,B,P,lm,I,U,m,R,j,YA]
     ·linarith only[A,J,F,E,K,D,S,N,ut,B,P,I,U,m,R,j,Q,YA,YH]
     ·linarith only[A,J,F,K,S,N,ut,ie,P,high.w5,lm,I,U,m,R,j,Q,YA,YH]
     ·linarith only[A,J,F,E,D,S,N,ut,ie,B,lm,I,U,m,R,j,Q,YA,YH]
     ·linarith only[A,J,F,E,D,S,N,ut,ie,B,lm,I,U,m,R,j,Q,YA,YH]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   rcases hb2 I with YC|⟨YC,YR⟩|YC
   ·linarith only[A,F,E,K,D,d,g,N,M,O,av,yn,ya,B,I,l,y,y2,j,YC]
   ·rcases ubS h.q.hp (by decide) (89) with YB|YB
    ·linarith only[A,D,d,g,N,M,O,av,yn,ya,B,la,I,l,y,y2,j,YC,YR,YB]
    ·linarith only[A,E,K,d,g,N,M,ut,av,ie,B,I,l,y,y2,j,YC,YR,YB]
   ·rcases h.vCases with YB|⟨YB,m,x,YQ,Ym,Yj⟩
    ·rcases h.ubv high with ⟨R,V⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n,YK⟩|⟨R,V,YG,n,YK⟩
     ·linarith only[A,F,E,S,N,h.pay.floor,av,ie,B,P,lm,I,l,y,y2,j,YC,YB,V]
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·linarith only[A,F,D,S,N,ut,yn,ya,B,P,lm,I,l,y,y2,j,YC,R,n,Q]
      ·linarith only[A,F,E,K,S,N,ut,B,I,l,y,y2,j,YC,YB,R,V,n,Q]
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·linarith only[A,F,S,N,ut,yn,ya,B,lm,I,l,y,y2,j,YC,YB,R,V,n,Q]
      ·linarith only[A,F,K,S,N,ut,B,high.w5,I,l,y,y2,j,YC,YB,R,V,n,Q]
     ·linarith only[A,F,E,D,S,N,ut,ie,B,lm,I,l,y,y2,j,YC,R,V,n]
     ·linarith only[A,F,E,D,S,N,ut,ie,B,lm,I,l,y,y2,j,YC,R,V,n]
    ·rcases h.ubv high with ⟨R,V⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n,YK⟩|⟨R,V,YG,n,YK⟩
     ·linarith only[A,Ym,R]
     ·linarith only[A,F,K,S,N,O,ie,B,P,I,l,y,y2,j,YC,YB,m,Yj,n]
     ·linarith only[A,YD,K,P,YB,m,YG]
     ·linarith only[A,ie,P,YB,m,V]
     ·linarith only[A,ie,P,YB,m,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   rcases hb3 I with YC|⟨YC,YR,Yg⟩|YC
   ·linarith only[A,F,E,K,D,d,g,N,M,O,av,yn,ya,cm,B,I,y,y2,j,YC]
   ·linarith only[A,E,K,d,g,N,M,O,un,av,cm,P,lm,I,y,y2,j,YC,YR]
   ·linarith only[A,F,E,D,S,N,h.pay.floor,ut,av,cm,ie,B,P,lm,I,y,y2,j,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   linarith only[A,F,E,K,d,g,N,M,O,un,av,B,P,lm,I,l,y,y2,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5180j (z:Site74) (J:ℚ) (b:J+512≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5180 z:=by
 have h:=pay ⟨4000000500,3916248342,-3760335333,814594028,2256318539,-3070912427,-592487450,0,102633375,3760335363,55841089,447486585,-1234232417,10227046,118436529,0,69169843⟩ (2044215) (31423132) ⟨by decide,by decide,by decide,jet75ek208k182⟩
 dsimp only [F5180,holds,coords,R5180,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (125692528:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5055 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5055 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj298k4:MixRules62 .psi 256 ⟨1585234,500,-3991974,936825,1846851,-2783536,-647956,0,78173,7191616,29490,530531,-975737,4129,90919,0,63629⟩ 6585:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have E:=h.pay.pos
  have F:=h.q.hv.2
  have G:=h.bi
  have I:=h.q.hL
  have J:=h.q.hr
  have N:=h.cz
  have O:=h.q.he.1
  have U:=h.limit
  have V:=h.pay.pole.1
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,d,P,kz,YD,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,D,YH,S⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases uqn (mix) C (by decide) with ⟨YB,Q,g,W⟩|⟨YB,Q,g,W,YC⟩
   ·rcases h.ucJ with ⟨K,R⟩|⟨K,R⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩
    ·rcases ubS h.modT (by decide) (0) with M|M
     ·linarith only[B,h.q.hi,A,G,f,N,E,j,d,C,D,S,W,K,M]
     ·linarith only[B,G,f,N,E,re,un,j,d,P,C,D,S,W,M]
    ·rcases h.neg hz with M|⟨M,n⟩
     ·rcases step53 i (0) with x|x
      ·linarith only[B,A,G,f,N,E,un,s,d,P,C,D,S,W,x]
      ·rcases step53 k (-1) with YE|YE
       ·linarith only[B,A,F,J,f,N,E,V,uk,j,D,S,YB,W,YE]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YF|YF
        ·linarith only[B,F,G,N,E,s,j,C,D,S,W,K,M,x,YE]
        ·linarith only[B,F,G,N,E,s,j,C,D,S,W,K,M,x,YE]
     ·linarith only[B,A,G,N,E,un,s,ue,d,YD,C,D,S,W,M]
    ·linarith only[B,A,G,f,N,E,s,j,P,C,D,S,W,K,R,o]
    ·linarith only[B,A,G,f,N,E,s,j,P,C,D,S,W,K,R,o]
    ·linarith only[B,A,G,f,N,E,s,j,P,C,D,S,W,K,R,o]
    ·linarith only[B,A,G,f,N,E,s,j,P,C,D,S,W,K,R,o]
    ·linarith only[B,A,G,f,N,s,j,P,C,D,S,W,K,R,o,YA]
   ·rcases h.ucJ with ⟨K,R⟩|⟨K,R⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩
    ·linarith only[B,A,G,f,E,re,j,d,P,C,D,S,W,YC,K]
    ·linarith only[B,G,f,E,re,un,s,j,d,P,C,D,S,W,YC]
    ·linarith only[B,A,G,f,E,s,j,P,C,D,S,W,YC,K,R,o]
    ·linarith only[B,A,G,f,E,s,j,P,C,D,S,W,YC,K,R,o]
    ·linarith only[B,A,G,f,E,s,j,P,C,D,S,W,YC,K,R,o]
    ·linarith only[B,A,G,f,E,s,j,P,C,D,S,W,YC,K,R,o]
    ·linarith only[B,A,G,f,s,j,P,C,D,S,W,YC,K,R,o,YA]
  ·rcases uhz (mix) C (by decide) with ⟨YB,Q⟩|⟨YB,Q,g⟩
   ·rcases h.noGPay with K|⟨K,R⟩|K
    ·linarith only[O,A,F,h.b0,f,az,hz.hw,C,K]
    ·linarith only[B,I,O,J,G,N,h.pay.floor,av,j,d,P,hz.hw,C,D,Q,R]
    ·rcases h.ucJ with ⟨M,n⟩|⟨M,n⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩
     ·linarith only[B,I,O,J,G,N,av,j,d,P,hz.hw,C,D,Q,K,n]
     ·linarith only[B,I,O,J,G,N,U,un,s,j,d,C,D,Q,K,n]
     ·linarith only[B,I,A,F,J,G,N,U,re,s,P,C,D,Q,M,m]
     ·linarith only[B,I,A,F,J,G,N,U,s,j,P,C,D,Q,M,m]
     ·linarith only[B,I,A,F,J,G,N,s,j,P,C,D,Q,M,l,m]
     ·rcases h.zero67 with x|x|x|⟨x,YG⟩|x|x|x
      ·linarith only[M,x]
      ·linarith only[n,x]
      ·linarith only[B,I,O,A,F,J,G,N,U,s,P,C,D,Q,M,x]
      ·linarith only[B,I,A,F,J,G,N,U,s,j,P,C,D,Q,M,YG]
      ·linarith only[B,I,A,F,J,G,N,s,j,P,C,D,Q,M,m,x]
      ·linarith only[B,I,A,F,J,G,N,U,s,j,P,C,D,Q,M,x]
      ·linarith only[B,I,A,F,J,G,N,U,s,j,P,C,D,Q,M,x]
     ·linarith only[B,I,A,F,J,G,N,U,s,j,P,C,D,Q,M,m]
   ·rcases h.noGPay with K|⟨K,R⟩|K
    ·linarith only[O,A,F,h.b0,f,az,hz.hw,C,K]
    ·linarith only[B,I,O,J,G,h.pay.floor,av,j,d,P,hz.hw,C,D,Q,g,R]
    ·rcases h.ucJ with ⟨M,n⟩|⟨M,n⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩
     ·linarith only[B,I,O,J,G,av,j,d,P,hz.hw,C,D,Q,g,K,n]
     ·linarith only[B,I,O,J,G,U,un,s,j,d,C,D,Q,g,K,n]
     ·linarith only[B,I,A,F,J,G,U,re,s,P,C,D,Q,g,M,m]
     ·linarith only[B,I,A,F,J,G,U,s,j,P,C,D,Q,g,M,m]
     ·linarith only[B,I,A,F,J,G,s,j,P,C,D,Q,g,M,l,m]
     ·linarith only[B,I,A,F,G,U,un,s,j,d,P,C,D,Q,g,m]
     ·linarith only[B,I,A,F,J,G,U,s,j,P,C,D,Q,g,M,m]
  ·obtain ⟨YB,Q⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with K|⟨K,R⟩|K
   ·linarith only[O,A,F,h.b0,f,az,hz.hw,C,K]
   ·linarith only[B,I,O,J,G,N,h.pay.floor,av,j,d,P,hz.hw,C,D,Q,R]
   ·linarith only[B,I,O,A,J,G,N,V,j,d,az,hz.hw,C,D,Q,K]
  ·obtain ⟨YB,Q⟩:=ugT (mix) C (by decide)
   linarith only[B,I,O,A,G,N,V,s,rb,j,d,hz.hw,C,D,Q]
  ·rcases uqo (mix) C (by decide) with ⟨YB,Q,g⟩|⟨YB,Q,g⟩|⟨YB,Q⟩
   ·linarith only[B,I,h.q.he.2,G,N,E,V,s,uk,j,kz,YD,C,D,g]
   ·linarith only[B,I,h.q.he.2,G,E,V,s,uk,j,kz,YD,C,D,Q,g]
   ·linarith only[B,I,h.q.he.2,G,N,E,V,s,uk,j,kz,YD,D,YB,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 R S hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,j,f,g,m,d,l,ue,n,o,ay,U,rb⟩:=h.basics
  have A:=h.q.he.1
  have D:=h.q.hL
  have E:=h.pay.pole.1
  have I:=h.pay.pos
  have K:=h.q.hv.1
  have M:=h.cz
  have N:=h.bi
  have V:=h.q.hi
  have s:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,Q⟩|⟨B,C,Q⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨O,F⟩|⟨O,F,P⟩
   ·rcases hf with J|J
    ·rcases ubV hb0 (by decide) (-49) with W|W
     ·linarith only[D,A,K,N,M,E,x,d,U,R,S,lf,C,F,J,W]
     ·linarith only[D,A,V,N,M,E,h.pay.floor,x,d,n,o,U,R,S,C,F,J,W]
    ·linarith only[D,A,K,N,s,M,I,E,m,n,o,U,R,S,B,C,F,J]
   ·rcases hf with J|J
    ·linarith only[D,A,K,N,s,M,I,j,f,U,R,S,C,O,P,J]
    ·linarith only[D,A,K,N,s,M,I,E,m,n,o,U,R,S,B,C,P,J]
  ·obtain ⟨O,F,P⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with J|J
   ·linarith only[D,A,K,N,s,M,I,j,f,U,R,S,B,C,P,J]
   ·linarith only[D,A,K,N,s,M,I,E,m,n,o,U,R,S,B,C,P,J]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨O,F,P⟩|⟨O,F⟩
   ·linarith only[A,V,N,s,M,I,j,f,U,R,S,gr,B,Q,F,P]
   ·linarith only[D,A,V,N,M,h.pay.floor,j,f,m,U,R,S,hw,gr,Q,O,F]
  ·obtain ⟨O,F⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[D,A,V,N,M,h.pay.floor,j,f,m,U,R,S,hw,gr,B,Q,F]
  ·obtain ⟨O,F⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[D,A,V,N,M,h.pay.floor,j,f,m,U,R,S,hw,gr,B,C,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev P O hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,s,j,W,o,S,x,f,d,U,V,ay,n,l⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hv.1
  have I:=h.q.hc
  have J:=h.cz
  have K:=h.bi
  have N:=h.so
  have m:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=m;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·linarith only[I,B,D,K,N,J,A,C,S,U,V,P,O,hs,hL,wx0,wx1,wx3,E]
    ·linarith only[I,B,D,K,N,J,A,j,W,P,O,hs,hL,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,K,N,J,A,W,S,U,V,P,O,hs,wx0,wx1,wx3,wx7,E]
    ·linarith only[I,B,D,K,N,J,A,j,W,P,O,hs,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,K,N,J,A,C,S,U,V,P,O,hs,wx0,wx1,wx3,wx7,E]
    ·linarith only[I,B,D,K,N,J,A,j,W,P,O,hs,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,m,K,N,J,A,C,S,f,O,hs,lmu,F,wx2,wx5,E]
    ·linarith only[I,B,h.q.hi,m,K,N,J,A,C,f,O,hs,F,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[B,D,K,N,J,A,C,S,U,V,n,O,hk,hL,lmu,F,y71,w71,Q]
   ·linarith only[B,h.q.hi,m,h.q.hs,K,J,A,C,f,n,O,hs,lmu,F,y71,w71,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.q.hc
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.pay.pos
  have M:=h.bi
  have P:=h.pay.pole.1
  have Q:=high.w2
  have n:=h.q.hi
  have x:=h.so
  have YE:=h.q.hv.2
  have YK:=high.w5
  have YM:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨E,O,R,YF⟩|⟨E,O,R⟩|⟨E,O,R⟩|⟨E,O⟩|⟨E,O,R,YF⟩|⟨E,O,R⟩|⟨E,O,R,_⟩|⟨E,O⟩
   ·obtain ⟨s,U,V,YA⟩:=compatibleMain67x0 (extra) E (by decide)
    linarith only[B,YE,h.q.ha,h.b0,x,hg,hw,A,E]
   ·obtain ⟨s,U,V⟩:=compatibleMain67x1 (extra) E (by decide)
    linarith only[B,YE,h.q.ha,h.b0,x,hg,hw,A,E]
   ·obtain ⟨s,U,V⟩:=uqj (extra) E (by decide)
    linarith only[D,B,h.b0,x,J,K,P,av,hg,j,hw,A,la,E,O,R,V]
   ·obtain ⟨s,U⟩:=uqk (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (115) with S|S
    ·rcases step53 i (0) with N|N
     ·linarith only[D,I,B,h.b0,J,K,P,un,av,hg,A,la,E,O,U,S,N]
     ·linarith only[D,I,B,x,J,K,l,av,yn,ya,hg,j,A,la,E,O,U,N]
    ·linarith only[D,I,C,n,M,x,J,K,l,av,j,A,F,E,O,U,S]
   ·obtain ⟨s,U,V,YA⟩:=uql (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (102) with S|S
    ·rcases step53 i (0) with N|N
     ·linarith only[D,B,h.b0,J,K,P,un,av,hg,A,la,E,O,YF,YA,S,N]
     ·linarith only[D,B,x,J,K,l,av,yn,ya,hg,j,A,la,E,O,YF,YA,N]
    ·linarith only[D,C,n,M,x,J,K,l,av,j,A,F,E,O,YF,YA,S]
   ·obtain ⟨s,U,V⟩:=uqm (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (89) with S|S
    ·linarith only[D,I,B,x,J,K,P,av,yn,ya,hg,j,A,la,E,R,V,S]
    ·rcases h.cash67 with N|⟨N,f⟩
     ·rcases h.ueM high with ⟨m,YD⟩|m|⟨m,YD,YI,YH⟩|⟨m,YD,YI,YH⟩
      ·linarith only[N,m]
      ·linarith only[D,I,C,n,M,J,K,l,j,A,F,E,R,V,S,N,m]
      ·linarith only[D,I,C,B,M,x,J,K,l,hg,j,A,E,R,V,N,YD]
      ·linarith only[D,I,YM,B,h.b0,x,J,h.pay.floor,l,hg,j,A,E,R,V,N,YI]
     ·linarith only[D,I,C,B,M,x,J,K,av,j,A,F,E,R,V,S,N]
   ·obtain ⟨s,U,V,_⟩:=uiO (extra) E (by decide)
    rcases h.ubv high with ⟨S,W⟩|⟨S,W,YJ,YC⟩|⟨S,W,YJ,YC⟩|⟨S,W,YJ,YC,YO⟩|⟨S,W,YJ,YC,YO⟩
    ·rcases h.uCases with N|⟨N,f,YB,o,YL⟩
     ·linarith only[D,C,B,M,J,h.pay.floor,j,A,Q,lm,F,E,O,R,V,W,N]
     ·rcases ubS h.q.hp (by decide) (86) with m|m
      ·linarith only[D,B,M,J,h.pay.floor,uv,j,A,lm,F,E,O,R,V,W,YB,m]
      ·linarith only[D,C,B,M,J,h.pay.floor,uv,j,A,YK,F,E,O,R,V,W,m]
    ·rcases ubS h.q.hp (by decide) (85) with N|N
     ·rcases step53 i (0) with m|m
      ·linarith only[D,B,M,J,l,yn,ya,hg,A,E,O,R,V,S,YJ,YC,N,m]
      ·linarith only[D,B,M,J,l,j,A,Q,F,E,O,R,V,S,W,YC,m]
     ·linarith only[D,C,n,M,J,l,j,A,F,E,O,R,V,S,W,YC,N]
    ·rcases ubS h.q.hp (by decide) (84) with N|N
     ·linarith only[YM,YE,h.q.ha,hg,lm,W,N]
     ·rcases h.ueM high with ⟨m,YD⟩|m|⟨m,YD,YI,YH⟩|⟨m,YD,YI,YH⟩
      ·linarith only[S,m]
      ·rcases ubS h.q.hp (by decide) (85) with YG|YG
       ·linarith only[D,YM,M,J,l,A,Q,lm,F,E,O,R,V,S,W,YC,YG]
       ·linarith only[n,A,Q,F,W,YJ,m,YG]
      ·linarith only[D,n,M,J,l,j,A,F,E,O,R,V,S,W,YD,YI,YH]
      ·rcases ubS h.q.hp (by decide) (85) with YG|YG
       ·linarith only[YM,YE,hg,lm,W,YD,YG]
       ·linarith only[D,n,M,J,l,j,Q,YK,lm,F,E,O,R,V,S,W,YH]
    ·linarith only[D,C,B,M,J,l,j,A,lm,F,E,O,R,V,S,W,YC]
    ·rcases ubS h.q.hp (by decide) (85) with N|N
     ·linarith only[B,YE,hg,j,A,lm,W,N]
     ·linarith only[D,C,n,M,J,l,j,A,lm,F,E,O,R,V,S,YC,N]
   ·obtain ⟨s,U⟩:=ued (extra) E (by decide)
    rcases se F E with ⟨S,W⟩|S
    ·simp only at W
     rcases h.ubv high with ⟨N,f⟩|⟨N,f,YB,o⟩|⟨N,f,YB,o⟩|⟨N,f,YB,o,YL⟩|⟨N,f,YB,o,YL⟩
     ·linarith only[D,I,C,B,M,J,h.pay.floor,av,j,A,Q,lm,F,E,U,W,f]
     ·linarith only[D,I,C,B,M,J,l,j,A,Q,F,E,U,W,N,f,o]
     ·linarith only[D,I,n,M,J,l,j,Q,YK,lm,F,E,U,W,N,f,o]
     ·linarith only[D,I,C,B,M,J,l,j,A,lm,F,E,U,W,N,f,o]
     ·linarith only[D,I,C,B,M,J,l,j,A,lm,F,E,U,W,N,f,o]
    ·rcases h.ubv high with ⟨N,f⟩|⟨N,f,YB,o⟩|⟨N,f,YB,o⟩|⟨N,f,YB,o,YL⟩|⟨N,f,YB,o,YL⟩
     ·linarith only[D,I,C,B,M,J,h.pay.floor,av,j,A,Q,lm,F,O,U,S,f]
     ·linarith only[D,I,C,B,M,J,l,j,A,Q,F,O,U,S,N,f,o]
     ·linarith only[D,I,n,M,J,l,j,Q,YK,lm,F,O,U,S,N,f,o]
     ·linarith only[D,I,C,B,M,J,l,j,A,lm,F,O,U,S,N,f,o]
     ·linarith only[D,I,C,B,M,J,l,j,A,lm,F,O,U,S,N,f,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 F with g|⟨g,YN⟩|g
   ·linarith only[I,C,B,M,x,J,K,P,av,j,A,la,F,d,y,y2,g]
   ·linarith only[C,B,M,x,J,K,P,av,j,A,la,F,d,y,y2,g,YN]
   ·rcases h.ubv high with ⟨s,U⟩|⟨s,U,V,YA⟩|⟨s,U,V,YA⟩|⟨s,U,V,YA,YP⟩|⟨s,U,V,YA,YP⟩
    ·linarith only[I,C,B,M,J,h.pay.floor,av,j,A,Q,lm,F,d,y,y2,g,U]
    ·linarith only[I,C,B,M,J,l,j,A,Q,F,d,y,y2,g,s,U,YA]
    ·linarith only[I,n,M,J,l,j,Q,YK,lm,F,d,y,y2,g,s,U,YA]
    ·linarith only[I,C,B,M,J,l,j,A,lm,F,d,y,y2,g,s,U,YA]
    ·linarith only[I,C,B,M,J,l,j,A,lm,F,d,y,y2,g,s,U,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 F with g|⟨g,YN,YQ⟩|g
   ·linarith only[I,C,B,M,x,J,K,P,av,cm,j,A,la,F,y,y2,g]
   ·linarith only[C,B,M,x,J,K,P,av,cm,j,Q,lm,la,F,y,y2,YN]
   ·linarith only[I,C,B,M,J,P,h.pay.floor,av,cm,j,A,Q,lm,F,y,y2,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[I,C,B,M,x,J,K,P,av,yn,ya,j,A,Q,F,d,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5204 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F5204 z:=by
 have h:=pay ⟨1585234,500,-3991974,936825,1846851,-2783536,-647956,0,78173,7191616,29490,530531,-975737,4129,90919,0,63629⟩ (6585) ⟨by decide,by decide,by decide,cast75xj298k4⟩
 dsimp only [F5204,holds,coords,R5204,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5277 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F5277 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5258 (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F5258 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5247 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F5247 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh336k0:Rules53 .g 32 ⟨3974607,2228773,-4134900,1413990,1526502,-2940352,-814330,0,113019,2067470,0,118687,-836933,0,91888,79396,25701⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,x,um,m,uv,av,d,ur,V,s,W,ay,cm,rb⟩:=h.basics
  have C:=h.q.hv.1
  have D:=h.pay.pole.1
  have E:=h.q.hc
  have I:=h.q.hX
  have J:=h.q.hL
  have M:=h.bi
  have Q:=h.q.hr
  have j:=h.q.hi
  have o:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨S,G,K,n,f,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,A,P,O⟩|⟨B,A⟩|⟨B,A⟩|⟨B,A⟩|⟨B,A⟩
  ·rcases ubS h.q.hp (by decide) (0) with F|F
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with N|N
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
     ·linarith only[E,j,C,M,h.so,D,R,G,K,B,A,P,O]
     ·linarith only[E,j,C,M,D,h.limit,R,W,G,K,B,A,P,O,U]
    ·linarith only[o,C,h.limit,W,S,F,N]
   ·linarith only[E,o,j,M,h.so,m,S,G,B,A,P,O,F]
  ·rcases h.noGPay with F|⟨F,l⟩|F
   ·linarith only[E,J,I,C,Q,M,D,x,s,W,G,K,B,A,F]
   ·linarith only[E,J,I,C,Q,M,R,V,G,K,B,A,F]
   ·linarith only[E,J,I,C,Q,M,D,R,V,G,K,B,A]
  ·linarith only[E,J,I,C,Q,M,D,R,V,G,K,B,A]
  ·linarith only[E,J,I,C,Q,M,D,R,V,G,K,B,A]
  ·rcases ubS h.q.hp (by decide) (3) with F|F
   ·linarith only[C,S,f,B,F]
   ·rcases h.cash67 with N|⟨N,g⟩
    ·linarith only[E,J,I,o,j,M,h.so,m,S,n,A,F,N]
    ·linarith only[E,J,I,h.b0,M,h.so,d,S,n,B,A,F,N]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 P s hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,f,j,N,O,V,U,W,m,R,S,x,M,o⟩:=h.basics
  have C:=h.q.he.2
  have D:=h.q.hv.2
  have E:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hL
  have Q:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,J⟩|⟨A,B,J⟩|⟨A,B⟩
  ·rcases hf with K|K
   ·linarith only[I,F,C,E,D,Q,h.so,h.pay.pole.1,N,U,M,P,B,K]
   ·linarith only[I,F,C,E,h.q.hv.1,Q,h.so,h.pay.pole.1,V,R,S,M,P,A,B,K]
  ·linarith only[I,F,C,E,D,Q,h.so,N,O,M,gr,her,A,B]
  ·linarith only[I,F,C,E,D,Q,h.so,N,O,M,gr,her,A,J]
  ·linarith only[I,F,C,E,D,Q,N,O,M,hw,ef,gr,A,J]
  ·linarith only[I,F,C,E,D,Q,N,O,M,hw,ef,gr,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev P ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,d,f,W,V,U,g,x,j,R,S,ay,o,l⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.pay.pole.1
  have E:=h.q.hc
  have K:=h.so
  have N:=h.bi
  have Q:=h.q.hv.1
  have n:=h.q.hi
  have s:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step P with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,F⟩|⟨D,F,I,O⟩|⟨D,F,I,O⟩|⟨D,F,I⟩
   ·rcases nu with C|C
    ·linarith only[E,A,n,Q,N,K,B,U,R,S,P,hk,hL,hX,D,F,C]
    ·linarith only[E,A,s,N,K,f,W,V,P,hk,hL,hX,D,F,C]
   ·rcases nu with C|C
    ·linarith only[E,A,n,Q,N,K,B,U,R,S,P,hk,D,F,I,O,C]
    ·linarith only[E,A,s,N,K,f,W,V,P,hk,D,F,I,O,C]
   ·rcases nu with C|C
    ·linarith only[E,A,n,Q,N,K,B,U,R,S,P,hk,D,F,I,O,C]
    ·linarith only[E,A,s,N,K,f,W,V,P,hk,D,F,I,O,C]
   ·rcases nu with C|C
    ·linarith only[E,A,N,K,B,m,d,U,j,R,S,P,hs,lmu,xmu,I,C]
    ·linarith only[E,n,N,K,B,m,x,j,hk,rv,J,D,F,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[A,Q,N,K,B,U,R,S,o,hk,hs,hX,lmu,xmu,J,y,D]
   ·linarith only[A,N,K,m,W,V,j,o,hk,rv,lmu,xmu,J,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,g,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.2
  have E:=h.q.hc
  have I:=h.q.hX
  have K:=h.q.hv.1
  have M:=h.q.hi
  have N:=h.q.hv.2
  have Q:=h.bi
  have R:=h.q.hL
  have S:=h.so
  have U:=high.w2
  have W:=h.pay.pole.1
  have YB:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket n with F|⟨F,V⟩|⟨F,V⟩|⟨F,V⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,D,J,m⟩|⟨C,D,J⟩|⟨C,D,J⟩|⟨C,D⟩|⟨C,D,J,m⟩|⟨C,D,J⟩|⟨C,D,J,_⟩|⟨C,D⟩
   ·linarith only[K,N,h.q.ha,YB,S,n,hw,A,C]
   ·linarith only[K,N,h.q.ha,YB,S,n,hw,A,C]
   ·linarith only[E,I,B,K,YB,S,j,g,n,hw,A,la,C,D,J]
   ·linarith only[E,R,I,B,M,K,YB,S,j,g,n,A,la,C,D]
   ·rcases ubS h.q.hp (by decide) (12) with P|P
    ·linarith only[E,B,K,S,W,g,yn,ya,n,A,la,C,D,J,m,P]
    ·rcases ubS h.q.hp (by decide) (22) with O|O
     ·linarith only[E,B,M,Q,S,W,un,g,n,A,C,D,J,m,P]
     ·linarith only[E,M,N,Q,S,j,uv,ie,F,C,D,J,m,O]
   ·rcases ubS h.q.hp (by decide) (10) with P|P
    ·linarith only[B,K,N,h.q.ha,YB,S,n,A,C,P]
    ·rcases h.cash67 with O|⟨O,f⟩
     ·rcases h.vCases with o|⟨o,YD,YJ,YI,YH,YC⟩
      ·linarith only[E,R,M,K,YB,S,j,yn,ya,n,A,la,C,D,J,O]
      ·linarith only[E,R,B,M,Q,S,W,n,A,C,D,J,o,YD,YC]
     ·linarith only[E,R,B,M,Q,S,g,n,A,la,C,D,J,P,O]
   ·rcases h.vCases with P|⟨P,YA,YM,YL,YK,YF⟩
    ·rcases h.ubv high with ⟨O,f⟩|⟨O,f,s,l⟩|⟨O,f,s,l⟩|⟨O,f,s,l,YE⟩|⟨O,f,s,l,YE⟩
     ·linarith only[E,I,B,N,Q,g,A,U,d,F,C,D,J,P,O]
     ·rcases step53 p (53) with o|o
      ·linarith only[E,I,K,N,Q,j,A,F,C,D,J,O,f,s,l,o]
      ·linarith only[E,I,K,Q,j,yn,ya,A,U,d,F,C,D,J,O,s]
     ·linarith only[E,I,B,Q,j,yn,ya,A,d,F,C,D,J,P,O,f]
     ·linarith only[E,I,N,Q,j,ie,A,d,F,C,D,J,P,O,f]
     ·linarith only[E,I,N,Q,j,ie,A,d,F,C,D,J,P,O,f]
    ·linarith only[E,I,B,M,Q,W,A,U,F,C,D,J,P,YA,YF]
   ·rcases se F C with ⟨P,YA⟩|P
    ·simp only at YA
     linarith only[E,R,I,B,M,Q,j,uv,A,U,high.w5,d,F,C,YA]
    ·linarith only[E,R,I,B,M,Q,j,uv,A,U,high.w5,d,F,D,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 F with x|⟨x,YG⟩|x
   ·linarith only[R,I,B,M,K,YB,S,j,g,A,la,F,V,y,x]
   ·linarith only[I,B,M,K,YB,S,j,g,A,la,F,V,y,x,YG]
   ·linarith only[R,I,B,M,Q,j,uv,A,U,high.w5,d,F,V,y,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,I,B,M,Q,S,j,g,cm,A,U,d,la,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,I,B,M,Q,S,j,g,A,U,d,la,F,V,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5005 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F5005 z:=by
 have h:=pay ⟨3974607,2228773,-4134900,1413990,1526502,-2940352,-814330,0,113019,2067470,0,118687,-836933,0,91888,79396,25701⟩ ⟨by decide,by decide,by decide,cast75xh336k0⟩
 dsimp only [F5005,holds,coords,R5005,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp598k1:EvenRules53 128 ⟨81169957,66795237,-113233344,33634581,22982216,-56616657,-32512660,13473442,50451814,106545718,0,822331,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,P,l,L,d,av,uk,g,ue,R,x,O,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have C:=h.q.he.2
  have K:=h.bi
  have N:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,U,F,j,S,f,ar⟩:=h.noG hz
  rcases cost with J|J|J
  ·rcases h.vCases with G|⟨G,s,o,n,m,V⟩
   ·rcases h.ucJ with ⟨I,D⟩|⟨I,D⟩|⟨I,D,E,M⟩|⟨I,D,E,M⟩|⟨I,D,E,M⟩|⟨I,D,E,M⟩|⟨I,D,E,M⟩
    ·linarith only[B,A,h.q.hv.1,K,h.so,R,O,U,F,f,J,I]
    ·rcases ubS h.q.hp (by decide) (0) with Q|Q
     ·linarith only[B,A,h.q.hv.1,h.q.hs,K,P,L,R,F,J,Q]
     ·linarith only[B,C,A,h.b0,h.so,P,L,O,J,G,D,Q]
    ·linarith only[B,C,A,K,P,L,O,F,J,G,D,E]
    ·linarith only[B,C,A,K,P,L,O,F,J,G,D,E]
    ·linarith only[B,C,A,K,P,L,O,F,J,G,D,E]
    ·linarith only[B,C,A,K,P,L,O,F,J,G,D,E]
    ·linarith only[B,C,A,K,P,L,O,F,J,G,D,E]
   ·linarith only[B,A,K,h.so,N,R,W,j,J,G,V]
  ·linarith only[B,h.q.he.1,A,K,N,L,R,O,F,f,hz.hw,J]
  ·linarith only[B,C,A,h.b0,h.so,N,L,R,W,S,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 D C hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,L,M,E,K,S,N,F,I,B,J,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with A|A
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pole.1,F,I,B,D,C,A]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,E,B,D,C,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,l,M,d,j,uk,g,ue,O,x,S,J,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=high.eq
  have F:=h.q.hv.1
  have I:=h.q.he.1
  have P:=h.q.hi
  have Q:=h.so
  have W:=h.bi
  have f:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have K:=high.hi
  have N:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨R,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with L|L
  ·rcases ubS h.q.hp (by decide) (51) with E|E
   ·rcases step53 i (0) with C|C
    ·rcases step53 e (0) with B|B
     ·linarith only[F,h.q.ha,f,Q,K,D,L,E,C,B]
     ·linarith only[f,Q,A,M,O,J,K,D,la,L,E,C,B]
    ·linarith only[F,f,Q,A,M,O,J,K,N,D,la,L,C]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with C|C
    ·rcases ubV hb0 (by decide) (1) with B|B
     ·linarith only[F,h.q.ha,f,Q,A,j,O,J,K,N,hw,D,B]
     ·linarith only[I,P,W,Q,A,M,S,J,N,D,E,C,B]
    ·rcases step53 k (77) with B|B
     ·linarith only[I,F,f,Q,m,M,J,K,N,E,C,B]
     ·linarith only[P,f,Q,A,M,J,K,N,L,E,C,B]
  ·rcases h.vCases with E|⟨E,V,s,o,n,U⟩
   ·rcases high.step66 (0) P I A with C|C|C
    ·rcases ubS h.q.hp (by decide) (42) with B|B
     ·linarith only[h.q.he.2,F,h.q.ha,W,A,M,O,J,K,high.w2,R,L,B]
     ·linarith only[I,W,M,O,S,J,N,D,R,L,E,C,B]
    ·linarith only[I,P,F,W,A,j,O,J,K,D,high.w2,L,C]
    ·linarith only[I,W,A,M,S,J,K,N,high.w5,R,L,E,C]
   ·linarith only[P,W,A,O,J,K,N,D,high.w2,L,E,V,U]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5166 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F5166 z:=by
 have h:=pay ⟨81169957,66795237,-113233344,33634581,22982216,-56616657,-32512660,13473442,50451814,106545718,0,822331,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp598k1⟩⟩
 dsimp only [F5166,holds,coords,R5166,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76tb1133k5:uAos .skip 32 ⟨122447167,100855794,-197194099,43182791,56158896,-97852522,-30418555,-372254,29761790,114566569,0,13242396,-27329969,6317799,4466258,0,0⟩ 0 3158897:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,S,n,f,uv,av,g,ur,ue,yn,P,ay,cm,rb⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.q.hc
  have D:=h.cz
  have E:=h.q.hi
  have G:=h.limit
  have M:=h.q.he.1
  have O:=h.q.hL
  have Q:=h.bi
  have m:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,J,K,s,U,l,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  rcases cost with ⟨A,F,d,x⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩
  ·have N:0≤yJ+2*z:=by clear * - jet A h;have:=h.cz;omega
   rcases h.vCases with I|⟨I,W,YD,YC,YB,YA⟩
   ·rcases ubS h.q.hp (by decide) (0) with V|V
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
     ·linarith only[C,E,Q,D,B,o,J,K,U,A,F,N,I,R]
     ·linarith only[C,E,Q,D,B,G,o,P,J,K,A,F,N,I,R]
    ·linarith only[C,h.q.he.2,E,h.b0,h.so,D,G,n,f,P,A,F,N,I,V]
   ·linarith only[C,E,Q,D,B,S,P,j,J,s,A,F,N,I,W]
  ·have N:-64≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,O,M,E,m,Q,D,B,G,S,P,J,K,A,N]
  ·have N:-64≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.noGPay with I|⟨I,W⟩|I
   ·linarith only[C,O,M,h.q.hv.1,Q,D,n,f,P,j,K,l,A,N,I]
   ·linarith only[C,O,M,E,m,Q,D,G,S,P,J,K,A,N,I]
   ·linarith only[C,O,M,E,m,Q,D,B,G,S,P,J,K,A,N]
  ·have N:-64≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,O,M,E,m,Q,D,B,G,S,P,J,K,A,N]
  ·have N:-64≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,O,E,h.b0,h.so,D,G,f,g,P,j,s,U,A,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 I N hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,U,j,Q,P,V,m,f,n,W,M,x,O,s⟩:=h.basics
  have B:=h.q.hv.2
  have D:=h.q.hi
  have E:=h.q.hL
  have F:=h.limit
  have S:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  have K:-64≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,R⟩|⟨A,C,R⟩|⟨A,C⟩
  ·rcases hf with J|J
   ·linarith only[E,D,B,h.b0,h.so,S,F,Q,P,M,O,I,N,A,K,J]
   ·linarith only[E,D,B,h.b0,h.so,S,h.pay.pole.1,U,V,M,O,I,N,A,K,J]
  ·linarith only[E,D,B,h.b0,h.so,S,F,Q,P,M,O,I,N,her,A,K]
  ·linarith only[E,D,B,h.b0,h.so,S,F,Q,P,M,O,I,N,ef,her,K]
  ·linarith only[E,D,B,h.bi,S,F,Q,P,M,O,I,N,hw,her,A,K]
  ·linarith only[E,D,B,h.bi,S,F,Q,P,M,O,I,N,hw,her,A,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,g,W,j,n,l,x,ue,d,S,ay,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hv.2
  have E:=h.q.hi
  have J:=h.q.hc
  have O:=h.so
  have P:=h.cz
  have Q:=h.b0
  have R:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step V with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 I
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨B,K⟩,N⟩|⟨⟨B,K,f,o⟩,N⟩|⟨⟨B,K,f,o⟩,N⟩|⟨⟨B,K,f⟩,N⟩
   ·rcases nu with F|F
    ·linarith only[J,E,C,Q,O,P,A,m,n,S,V,U,hk,hL,B,N,F]
    ·linarith only[J,E,C,Q,O,P,R,W,j,S,V,U,hk,hL,B,N,F]
   ·rcases nu with F|F
    ·linarith only[J,E,C,Q,O,P,A,m,n,S,V,U,hk,B,K,N,F]
    ·linarith only[J,E,C,Q,O,P,R,W,j,S,V,U,hk,B,K,N,F]
   ·rcases nu with F|F
    ·linarith only[J,E,C,Q,O,P,A,m,n,S,V,U,hk,B,K,N,F]
    ·linarith only[J,E,C,Q,O,P,R,W,j,S,V,U,hk,B,K,N,F]
   ·linarith only[J,E,Q,O,P,A,R,W,x,S,U,hk,rv,I,B,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=rest3 (by omega)
   norm_num[urn,urj] at N
   rcases nu with B|B
   ·linarith only[h.q.he.2,E,Q,O,P,A,m,n,S,s,U,hk,rv,lmu,I,N,B]
   ·linarith only[E,C,Q,O,P,R,W,j,S,s,U,hk,rv,lmu,I,N,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,V,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have F:=h.pay.pole.1
  have I:=h.q.hi
  have J:=h.cz
  have M:=h.q.hv.2
  have N:=h.q.he.1
  have P:=high.w2
  have R:=h.q.hL
  have U:=h.b0
  have W:=h.so
  have f:=h.q.ha
  have x:=h.bi
  have YA:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have o:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm D
   simp only[Main,urn,urj] at jm
   rcases one with ⟨B,E,j,YD⟩|⟨B,E,j⟩|⟨B,E,j⟩|⟨B,E⟩|⟨B,E,j,YD⟩|⟨B,E,j⟩|⟨B,E,j,_⟩|⟨B,E⟩
   ·have O:-64≤yJ:=by clear * - jm B;omega
    linarith only[YA,M,f,U,W,hg,hw,A,B]
   ·have O:-64≤yJ:=by clear * - jm B;omega
    linarith only[YA,M,f,U,W,hg,hw,A,B]
   ·have O:-64≤yJ:=by clear * - jm B;omega
    linarith only[C,YA,U,W,J,F,un,av,V,hg,o,hw,A,B,E,O]
   ·have O:-64≤yJ:=by clear * - jm B;omega
    linarith only[C,R,I,M,U,W,J,F,un,av,V,hg,o,A,B,O]
   ·have O:-32≤yJ:=by clear * - jm B;omega
    rcases h.vCases with K|⟨K,l,YG,YF,YE,YB⟩
    ·linarith only[C,N,I,f,U,W,J,s,av,V,hg,A,B,E,O,K]
    ·linarith only[C,I,M,U,W,J,F,V,hg,o,A,B,E,O,l,YB]
   ·have O:32≤yJ:=by clear * - jm B;omega
    rcases ubS h.q.hp (by decide) (11) with K|K
    ·rcases h.vCases with Q|⟨Q,S,g,d,YC,YH⟩
     ·rcases step53 i (0) with m|m
      ·linarith only[C,R,f,U,J,s,av,V,hg,A,la,B,O,K,Q,m]
      ·linarith only[C,R,M,f,U,W,J,s,av,V,hg,o,A,B,O,m]
     ·linarith only[h.q.he.2,hg,A,B,K,S,d]
    ·linarith only[C,R,I,M,U,W,J,s,uv,V,o,A,D,B,O,K]
   ·have O:-64≤yJ:=by clear * - jm B;omega
    rcases h.vCases with K|⟨K,l,YG,YF,YE,YB⟩
    ·rcases h.ubv high with ⟨Q,S⟩|⟨Q,S,g,d⟩|⟨Q,S,g,d⟩|⟨Q,S,g,d,YC⟩|⟨Q,S,g,d,YC⟩
     ·linarith only[C,N,I,x,J,av,V,A,P,lm,D,B,E,O,K,Q]
     ·rcases ubS h.q.hp (by decide) (10) with m|m
      ·linarith only[C,YA,f,x,J,s,V,P,lm,D,B,E,O,Q,g,m]
      ·linarith only[C,N,I,x,J,s,V,A,D,B,E,O,K,Q,S,m]
     ·linarith only[C,I,f,x,J,s,V,A,lm,D,B,E,O,K,Q,S]
     ·linarith only[C,N,x,J,s,V,o,A,lm,D,B,E,O,K,Q,S]
     ·linarith only[C,N,x,J,s,V,o,A,lm,D,B,E,O,K,Q,S]
    ·linarith only[C,I,x,J,F,V,o,A,P,D,B,E,O,K,l,YB]
   ·have O:-64≤yJ:=by clear * - jm B;omega
    rcases se D B with ⟨K,l⟩|K
    ·simp only at l
     linarith only[C,R,I,M,x,J,s,uv,V,o,A,P,high.w5,D,B,O]
    ·linarith only[C,R,I,M,x,J,s,uv,V,o,A,P,high.w5,D,K,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   linarith only[R,N,I,U,W,J,F,un,av,V,o,A,P,D,n,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   linarith only[R,N,I,U,W,J,F,un,av,V,cm,o,A,P,D,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   linarith only[R,N,I,U,W,J,F,un,av,V,cm,o,A,P,n,O]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6003 (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 32 d C E → 0≤T0 32 z d+C*z.mix+E*J):F6003 z:=by
 have h:=pay ⟨122447167,100855794,-197194099,43182791,56158896,-97852522,-30418555,-372254,29761790,114566569,0,13242396,-27329969,6317799,4466258,0,0⟩ (0) (3158897) ⟨by decide,by decide,by decide,jet76tb1133k5⟩
 dsimp only [F6003,holds,coords,R6003,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/1*h + (3158897:ℚ)/1*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa1372k7:Rules53 .p 512 ⟨111254767,99858686,-245700226,60477525,62372713,-122850098,-39380708,0,7942232,291684130,0,11495972,-30634324,239944,1405654,2415602,2960837⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have C:=h.q.hi
  have D:=h.q.hc
  have E:=h.q.he.1
  have F:=h.q.hL
  have G:=h.q.he.2
  have I:=h.q.hX
  have K:=h.bi
  have N:=h.cz
  have O:=h.pay.pole.1
  have R:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,P,Q,g,o,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,J,V⟩|⟨A,B,J,V,YC⟩|⟨A,B⟩|⟨A,B,J⟩|⟨A,B⟩|⟨A,B,J⟩|⟨A,B,J⟩|⟨A,B⟩
  ·rcases h.vCases with U|⟨U,YB,YG,YF,YE,YD⟩
   ·rcases ubS h.q.hp (by decide) (0) with M|M
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YA|YA
     ·rcases h.ucJ with ⟨f,S⟩|⟨f,S⟩|⟨f,S,W,s⟩|⟨f,S,W,s⟩|⟨f,S,W,s⟩|⟨f,S,W,s⟩|⟨f,S,W,s⟩
      ·linarith only[D,C,K,N,re,P,Q,o,A,B,J,V,U,f]
      ·linarith only[D,C,h.q.hK,K,N,re,n,Q,A,B,J,V,U,f]
      ·linarith only[G,A,M,S,W]
      ·linarith only[G,A,M,S,W]
      ·linarith only[G,A,M,S,W]
      ·linarith only[G,A,M,S,W]
      ·linarith only[G,A,M,S,W]
     ·linarith only[D,C,K,N,O,h.limit,re,ya,P,Q,A,B,J,V,U,YA]
    ·linarith only[D,G,C,h.b0,h.so,N,n,uk,Q,B,J,V,U,M]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
    ·linarith only[D,C,K,N,O,m,l,P,g,A,B,J,V,U]
    ·linarith only[ya,YB,M]
  ·linarith only[D,C,K,O,m,P,Q,g,o,A,B,J,V,YC]
  ·rcases h.noGPay with U|⟨U,YB⟩|U
   ·linarith only[E,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,A,U]
   ·linarith only[D,F,I,E,C,R,K,N,m,P,Q,A,B,U]
   ·rcases h.ucJ with ⟨M,j⟩|⟨M,j⟩|⟨M,j,d,x⟩|⟨M,j,d,x⟩|⟨M,j,d,x⟩|⟨M,j,d,x⟩|⟨M,j,d,x⟩
    ·linarith only[D,F,I,E,C,R,K,N,m,P,Q,A,B,M]
    ·linarith only[D,F,I,C,K,N,h.limit,m,n,uv,l,P,A,B,j]
    ·linarith only[D,F,I,E,C,R,K,N,m,n,P,Q,A,B]
    ·linarith only[D,F,I,E,C,R,K,N,m,n,P,Q,A,B]
    ·linarith only[D,F,I,E,C,R,K,N,m,n,P,Q,A,B]
    ·linarith only[D,F,I,E,C,R,K,N,m,n,P,Q,A,B]
    ·linarith only[D,F,I,E,C,R,K,N,m,n,P,Q,A,B]
  ·linarith only[D,F,I,E,C,R,K,O,m,P,Q,A,B,J]
  ·linarith only[D,F,I,E,C,R,K,N,O,m,P,Q,A,B]
  ·linarith only[D,F,G,C,K,N,n,uk,l,g,o,A,B,J]
  ·linarith only[D,F,I,G,C,K,n,uk,l,g,o,A,B,J]
  ·linarith only[D,F,I,G,C,K,N,n,uk,l,g,o,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,R,P,N,Q,U,S,f,j,V,W,o,M,n⟩:=h.basics
  have D:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hX
  have O:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·rcases hf with I|I
   ·linarith only[O,F,D,E,h.b0,h.so,h.cz,h.pay.pole.1,N,S,M,K,J,A,I]
   ·linarith only[O,F,D,E,h.b0,h.so,h.cz,h.pay.pole.1,R,U,M,K,J,B,A,I]
  ·linarith only[O,F,D,E,h.b0,h.so,h.cz,P,N,M,K,J,gr,A,C]
  ·linarith only[F,D,E,h.b0,h.cz,P,N,M,K,J,ef,gr,B,A,C]
  ·linarith only[O,F,h.q.he.2,E,h.bi,h.cz,N,Q,M,J,hw,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,m,j,d,f,g,n,x,V,W,ay,o,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hi
  have F:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,I⟩|⟨E,I,P,R⟩|⟨E,I,P,R⟩|⟨E,I,P⟩
   ·rcases nu with D|D
    ·rcases ubS h.q.hp (by decide) (268) with U|U
     ·linarith only[F,h.q.hv.1,O,K,N,A,f,V,W,S,Q,hk,hL,hX,E,I,D,U]
     ·linarith only[F,B,C,O,K,N,j,f,Q,hk,hL,hX,J,E,I,D,U]
    ·linarith only[F,B,C,O,K,N,m,j,S,Q,hk,hL,hX,E,I,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,K,N,A,f,V,W,S,Q,hk,E,I,P,R,D]
    ·linarith only[F,B,C,O,K,N,m,j,S,Q,hk,E,I,P,R,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,K,N,A,f,V,W,S,Q,hk,E,I,P,R,D]
    ·linarith only[F,B,C,O,K,N,m,j,S,Q,hk,E,I,P,R,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,h.q.hr,O,K,N,A,n,V,W,Q,hk,lmu,xmu,J,P,D]
    ·linarith only[F,B,C,h.q.hr,O,K,N,A,x,Q,hk,J,E,I,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[B,C,O,K,N,A,f,V,W,o,Q,hs,hX,lmu,xmu,J,y,E]
   ·linarith only[B,C,O,K,N,A,s,n,o,Q,hs,lmu,xmu,J,y,E]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,d,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have D:=h.q.he.1
  have F:=h.q.hX
  have I:=h.pay.pole.1
  have K:=h.cz
  have M:=h.q.hL
  have O:=h.q.hi
  have S:=h.q.hv.1
  have U:=h.bi
  have V:=high.w2
  have W:=h.so
  have f:=h.b0
  have YC:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with J|⟨J,l⟩|⟨J,l⟩|⟨J,l⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,E,N,g⟩|⟨B,E,N⟩|⟨B,E,N⟩|⟨B,E⟩|⟨B,E,N,g⟩|⟨B,E,N⟩|⟨B,E,N,_⟩|⟨B,E⟩
   ·linarith only[S,YC,h.q.ha,f,W,x,hw,A,B]
   ·linarith only[S,YC,h.q.ha,f,W,x,hw,A,B]
   ·linarith only[C,F,S,f,W,K,I,d,yn,ya,x,j,hw,A,B,E,N]
   ·linarith only[C,M,F,D,O,f,W,K,I,d,yn,ya,x,j,A,B,E]
   ·rcases ubS h.q.hp (by decide) (204) with R|R
    ·linarith only[C,S,f,W,K,I,d,yn,ya,x,j,A,B,E,N,g,R]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[C,D,O,f,W,K,o,d,j,A,J,B,E,N,g,R]
     ·linarith only[C,D,O,f,W,K,o,d,ya,x,j,A,B,E,N,g,P]
   ·rcases ubS h.q.hp (by decide) (179) with R|R
    ·rcases step53 i (0) with P|P
     ·rcases step53 e (0) with Q|Q
      ·linarith only[S,h.q.ha,f,W,x,A,B,R,P,Q]
      ·rcases h.vCases with m|⟨m,YI,YO,YH,YN,YM⟩
       ·linarith only[C,M,f,W,K,o,d,x,A,la,B,E,N,P,Q,m]
       ·linarith only[h.q.he.2,x,A,B,R,YI,YH]
     ·linarith only[C,M,S,f,W,K,I,d,yn,ya,x,j,A,B,E,N,P]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[C,M,D,O,U,K,o,d,ay,j,A,J,B,E,N,R,P]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Q|Q
      ·rcases step53 k (333) with m|m
       ·linarith only[S,f,W,ay,j,A,J,B,R,Q,m]
       ·linarith only[C,M,O,U,W,K,o,uv,j,J,B,E,N,R,m]
      ·linarith only[C,M,D,O,f,W,K,o,uv,ya,x,j,A,B,E,N,Q]
   ·rcases h.vCases with R|⟨R,YF,YR,YQ,YP,YL⟩
    ·rcases h.ubv high with ⟨P,n⟩|⟨P,n,YB,YA⟩|⟨P,n,YB,YA⟩|⟨P,n,YB,YA,YG⟩|⟨P,n,YB,YA,YG⟩
     ·linarith only[C,F,D,U,K,d,j,A,V,lm,J,B,E,N,R,P]
     ·rcases ubS h.q.hp (by decide) (170) with Q|Q
      ·linarith only[C,F,S,YC,U,K,o,yn,ya,x,V,lm,B,E,N,P,Q]
      ·linarith only[C,F,D,O,U,K,o,A,J,B,E,N,R,P,n,Q]
     ·linarith only[C,F,O,U,K,o,yn,ya,A,lm,J,B,E,N,R,P,n]
     ·linarith only[C,F,D,U,K,o,j,A,lm,J,B,E,N,R,P,n]
     ·linarith only[C,F,D,U,K,o,j,A,lm,J,B,E,N,R,P,n]
    ·linarith only[C,F,O,U,K,I,j,A,V,J,B,E,N,R,YF,YL]
   ·rcases se J B with ⟨R,YF⟩|R
    ·simp only at YF
     rcases h.vCases with P|⟨P,n,YB,YA,YG,YK⟩
     ·rcases h.ubv high with ⟨Q,s⟩|⟨Q,s,YE,YD⟩|⟨Q,s,YE,YD⟩|⟨Q,s,YE,YD,YJ⟩|⟨Q,s,YE,YD,YJ⟩
      ·linarith only[C,M,F,D,U,K,d,j,A,V,lm,J,B,E,P,Q]
      ·rcases ubS h.q.hp (by decide) (170) with m|m
       ·linarith only[C,M,F,S,YC,U,K,o,yn,ya,x,V,lm,B,E,Q,m]
       ·linarith only[C,M,F,D,O,U,K,o,A,J,B,E,P,Q,s,m]
      ·linarith only[C,M,F,O,U,K,o,yn,ya,A,lm,J,B,E,P,Q,s]
      ·linarith only[C,M,F,D,U,K,o,j,A,lm,J,B,E,P,Q,s]
      ·linarith only[C,M,F,D,U,K,o,j,A,lm,J,B,E,P,Q,s]
     ·linarith only[C,M,F,O,U,K,I,j,A,V,J,B,E,P,n,YK]
    ·linarith only[C,M,F,D,O,U,K,o,d,j,A,V,lm,J,E,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,F,D,O,f,W,K,I,un,d,j,A,V,J,l,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,F,D,O,f,W,K,I,un,d,cm,j,A,V,J,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,F,D,O,f,W,K,I,d,yn,ya,cm,j,A,lm,l,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6006 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F6006 z:=by
 have h:=pay ⟨111254767,99858686,-245700226,60477525,62372713,-122850098,-39380708,0,7942232,291684130,0,11495972,-30634324,239944,1405654,2415602,2960837⟩ ⟨by decide,by decide,by decide,cast76xa1372k7⟩
 dsimp only [F6006,holds,coords,R6006,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa165k0:Rules53 .f 64 ⟨8414256,8414256,-9233999,1817156,5790603,-7607618,-481318,0,2653722,12916869,169871,832004,-4145474,0,270906,0,102065⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,U,uv,av,uk,ur,d,yn,g,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.hi
  have D:=h.q.hL
  have I:=h.pay.pos
  have K:=h.limit
  have N:=h.q.hr
  have P:=h.q.he.1
  have Q:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,R,M,kz,x,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨G,E,YD,W⟩|⟨G,E⟩|⟨tn71,E⟩
  ·rcases ubS h.q.hp (by decide) (4) with V|V
   ·rcases h.ucJ with ⟨J,O⟩|⟨J,O⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩
    ·rcases ubS h.modT (by decide) (0) with F|F
     ·linarith only[A,Q,C,B,h.b0,h.so,I,uk,R,E,W,J,F]
     ·linarith only[A,C,h.b0,h.so,I,o,d,R,M,G,E,W,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
     ·linarith only[A,C,B,I,o,U,R,M,x,G,E,W]
     ·linarith only[A,C,B,I,K,o,U,g,R,M,G,E,W,F]
    ·linarith only[A,Q,C,I,U,s,M,G,E,W,J,O,f]
    ·linarith only[A,Q,C,I,U,s,M,G,E,W,J,O,f]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[Q,G,O,f,F]
     ·linarith only[A,C,h.b0,h.so,I,o,U,uv,s,G,E,W,F]
    ·linarith only[A,Q,C,U,s,M,G,E,W,J,O,f,S]
    ·linarith only[A,Q,C,B,U,M,G,E,W,J,O,f,S]
   ·linarith only[A,C,h.b0,h.so,I,h.pay.pole.1,U,uv,s,G,E,W,V]
  ·rcases h.noGPay with V|⟨V,YC⟩|V
   ·linarith only[A,D,B,h.q.hv.2,I,um,U,M,az,hz.hw,G,E,V]
   ·rcases h.cash67 with J|⟨J,O⟩
    ·linarith only[V,J]
    ·linarith only[A,D,P,C,B,N,ur,yn,g,M,G,E,YC,O]
   ·rcases h.ucJ with ⟨J,O⟩|⟨J,O⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩
    ·linarith only[A,D,P,B,h.q.hv.2,N,av,R,M,G,E,V,O]
    ·linarith only[A,D,Q,C,K,o,U,s,R,G,E,V,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
     ·linarith only[A,D,P,C,B,N,U,ay,M,G,E,J,S,F]
     ·linarith only[A,D,B,K,o,U,g,R,M,hz.hw,G,E,S,F]
    ·rcases h.zero67 with F|F|F|⟨F,m⟩|F|F|F
     ·linarith only[J,F]
     ·linarith only[O,F]
     ·linarith only[A,D,P,B,K,o,U,d,R,M,G,E,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
      ·linarith only[A,D,C,B,N,U,ay,R,M,G,E,J,m,j]
      ·linarith only[A,D,P,B,K,o,U,g,R,M,G,E,m,j]
     ·linarith only[A,D,C,B,o,U,R,M,hz.hw,G,E,S,F]
     ·linarith only[A,D,P,C,B,K,o,U,R,M,G,E,F]
     ·linarith only[A,D,C,B,K,o,U,R,M,hz.hw,G,E,F]
    ·linarith only[A,D,B,re,U,d,yn,g,M,G,E,J,f,S]
    ·rcases h.zero67 with F|F|F|⟨F,m⟩|F|F|F
     ·linarith only[J,F]
     ·linarith only[O,F]
     ·linarith only[A,D,P,C,B,N,K,U,M,G,E,J,F]
     ·linarith only[A,D,B,N,K,U,d,R,M,G,E,J,m]
     ·linarith only[A,D,P,N,U,d,R,M,G,E,J,S,F]
     ·linarith only[A,D,C,B,N,K,U,R,M,G,E,J,F]
     ·linarith only[A,D,C,B,N,K,U,R,M,G,E,J,F]
    ·rcases h.zero67 with F|F|F|⟨F,m⟩|F|F|F
     ·linarith only[J,F]
     ·linarith only[O,F]
     ·linarith only[A,D,P,C,B,N,K,U,M,G,E,J,F]
     ·linarith only[A,D,B,N,K,U,d,R,M,G,E,J,m]
     ·linarith only[A,D,P,C,B,N,U,M,G,E,J,S,F]
     ·linarith only[A,D,C,B,N,K,U,R,M,G,E,J,F]
     ·linarith only[A,D,C,B,N,K,U,R,M,G,E,J,F]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases ubS h.q.hp (by decide) (7) with V|V
   ·linarith only[B,s,x,tf,V]
   ·rcases ubV hb0 (by decide) (-2) with J|J
    ·linarith only[A,D,C,I,U,uv,uk,s,kz,x,E,J]
    ·rcases h.cash67 with F|⟨F,m⟩
     ·rcases step53 k (0) with j|j
      ·linarith only[A,D,B,h.b0,h.so,I,U,x,E,V,J,F,j]
      ·rcases h.neg hz with n|⟨n,l⟩
       ·linarith only[A,D,C,I,U,s,kz,E,tf,F,j,n]
       ·linarith only[A,D,C,I,U,s,E,V,J,F,n,l]
     ·rcases h.fix with j|⟨j,YA,YG⟩
      ·linarith only[F,j]
      ·rcases h.uCases with n|⟨n,l,YB,YF,YE⟩
       ·linarith only[A,D,Q,C,h.b0,h.so,I,E,V,J,F,YA,n]
       ·linarith only[A,D,Q,C,uk,E,V,J,F,m,YA,n,YB]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 I M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,W,R,O,N,S,f,V,j,P,Q,o,J,n⟩:=h.basics
  have B:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hL
  have U:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,A⟩|⟨C,A⟩
  ·rcases hf with K|K
   ·rcases more (by omega) with D|D
    ·linarith only[F,U,E,h.b0,h.so,B,h.pay.pole.1,S,P,Q,J,I,M,A,K,D]
    ·linarith only[F,E,h.b0,h.so,B,R,O,N,J,I,M,C,A,D]
   ·rcases more (by omega) with D|D
    ·linarith only[F,U,E,h.q.hv.1,h.b0,h.so,B,h.pay.pole.1,S,P,Q,J,I,C,A,D]
    ·linarith only[F,E,h.b0,h.so,B,R,O,N,J,I,M,C,A,D]
  ·linarith only[F,U,E,h.b0,h.so,B,O,N,J,I,M,gr,C,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev f W hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,g,U,n,s,uk,m,l,d,j,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hi
  have D:=h.q.hc
  have I:=h.pay.pole.1
  have J:=h.so
  have K:=h.b0
  have N:=h.q.he.1
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step f with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,O⟩|⟨E,O,V,R⟩|⟨E,O,V,R⟩|⟨E,O,V⟩
   ·rcases nu with C|C
    ·linarith only[D,N,B,S,K,J,A,I,s,d,j,f,hk,hL,E,O,C]
    ·linarith only[D,B,K,J,A,g,U,n,f,W,hk,hL,E,O,C]
   ·rcases nu with C|C
    ·linarith only[D,N,B,S,K,J,A,I,s,d,j,f,hk,E,O,R,C]
    ·linarith only[D,B,K,J,A,g,U,n,f,W,hk,E,O,R,C]
   ·rcases nu with C|C
    ·linarith only[D,N,B,S,K,J,A,I,s,d,j,f,hk,E,O,R,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (32) with P|P
     ·rcases step53 k (10) with Q|Q
      ·linarith only[D,S,K,J,A,g,U,f,W,hk,E,O,R,C,Q]
      ·linarith only[D,B,K,J,A,U,n,f,W,hk,E,O,R,C,Q]
     ·linarith only[D,N,S,K,J,h.pay.floor,h.limit,g,U,j,W,hk,F,O,R,P]
   ·rcases nu with C|C
    ·linarith only[D,N,B,h.q.hr,K,J,A,I,s,m,hk,rv,lmu,F,V,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[D,B,K,J,A,un,U,m,l,W,hk,F,E,V]
     ·linarith only[D,B,K,J,A,h.limit,U,m,l,j,W,hk,F,E,V,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[N,B,K,J,A,I,un,s,m,d,j,o,hs,lmu,F,y,E]
   ·rcases uca nuq with C|⟨C,x⟩
    ·linarith only[N,B,K,J,A,U,n,o,W,hk,lmu,F,y,E,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[B,K,J,A,un,U,m,l,o,W,hk,F,y,E,C]
     ·rcases step53 e (0) with Q|Q
      ·linarith only[B,A,h.limit,U,uk,m,j,o,W,hk,F,y,C,x,P,Q]
      ·linarith only[B,K,J,A,U,n,l,o,hk,rv,F,y,C,x,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have C:=h.q.he.1
  have E:=h.pay.pos
  have F:=h.q.hv.1
  have J:=h.q.hi
  have Q:=h.pay.pole.1
  have R:=h.q.hL
  have U:=h.b0
  have V:=h.so
  have j:=high.w2
  have x:=h.q.hv.2
  have YC:=h.q.ha
  have YE:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have m:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,K,N,YI⟩|⟨D,K,N⟩|⟨D,K,N⟩|⟨D,K⟩|⟨D,K,N,YI⟩|⟨D,K,N⟩|⟨D,K,N,_⟩|⟨D,K⟩
   ·linarith only[F,x,YC,U,V,g,hw,A,D]
   ·linarith only[F,x,YC,U,V,g,hw,A,D]
   ·linarith only[B,F,U,V,E,Q,av,yn,ya,g,m,hw,A,D,K,N]
   ·rcases ubS h.q.hp (by decide) (28) with O|O
    ·linarith only[B,R,F,U,V,E,Q,av,yn,ya,g,m,A,D,K,O]
    ·rcases h.cash67 with P|⟨P,n⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
      ·rcases step53 k (35) with S|S
       ·linarith only[F,U,V,ay,m,A,I,D,O,M,S]
       ·rcases h.vCases with W|⟨W,YO,YN,YS,YR,YQ⟩
        ·linarith only[B,R,C,J,E,l,I,D,K,O,P,S,W]
        ·linarith only[B,R,J,E,Q,m,A,I,D,K,O,W,YO,YQ]
      ·linarith only[B,R,C,J,U,V,E,l,ya,g,m,A,D,K,P,M]
     ·rcases h.uCases with M|⟨M,o,YA,YH,YG⟩
      ·rcases ubS h.modT (by decide) (0) with S|S
       ·linarith only[P,M,S]
       ·linarith only[B,R,C,J,U,V,E,m,I,D,K,O,M,S]
      ·linarith only[B,R,C,J,F,U,V,E,uv,g,A,D,K,P,YA]
   ·rcases ubS h.q.hp (by decide) (25) with O|O
    ·linarith only[B,F,U,V,E,Q,av,yn,ya,g,m,A,D,K,YI,O]
    ·linarith only[B,C,J,U,V,E,l,av,m,A,I,D,K,YI,O]
   ·rcases ubS h.q.hp (by decide) (22) with O|O
    ·rcases step53 i (0) with P|P
     ·linarith only[B,R,F,U,E,Q,un,av,g,A,la,D,N,O,P]
     ·linarith only[B,R,F,U,V,E,l,av,yn,ya,g,m,A,D,N,P]
    ·rcases h.cash67 with P|⟨P,n⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
      ·linarith only[B,R,C,J,E,l,ay,m,A,I,D,N,O,P,M]
      ·linarith only[B,R,C,J,U,V,E,l,ya,g,m,A,D,N,P,M]
     ·rcases h.uCases with M|⟨M,o,YA,YH,YG⟩
      ·linarith only[B,R,C,J,U,V,E,m,I,D,N,O,P,M]
      ·linarith only[B,R,C,J,F,U,V,E,uv,g,A,D,N,P,YA]
   ·rcases h.ubv high with ⟨O,f⟩|⟨O,f,YB,s⟩|⟨O,f,YB,s⟩|⟨O,f,YB,s,YU⟩|⟨O,f,YB,s,YU⟩
    ·rcases h.cash67 with P|⟨P,n⟩
     ·linarith only[O,P]
     ·rcases ubS h.q.hp (by decide) (21) with M|M
      ·linarith only[B,av,yn,ya,m,A,j,d,I,D,K,N,O,n,M]
      ·rcases h.fix with S|⟨S,YP,YV⟩
       ·linarith only[P,S]
       ·rcases h.uCases with W|⟨W,YO,YN,YS,YR⟩
        ·linarith only[B,C,J,A,d,I,D,K,N,O,n,M,YP,W]
        ·linarith only[B,C,J,um,A,d,I,D,K,N,O,n,YP,YN]
    ·rcases h.ueM high with ⟨P,n⟩|P|⟨P,n,YT,YL⟩|⟨P,n,YT,YL⟩
     ·linarith only[O,P]
     ·rcases ubS h.q.hp (by decide) (21) with M|M
      ·rcases step53 p (194) with S|S
       ·rcases step53 i (0) with W|W
        ·linarith only[F,YC,D,YB,s,M,S,W]
        ·rcases ubS h.q.hp (by decide) (20) with YF|YF
         ·linarith only[YE,F,x,YC,g,d,YF]
         ·linarith only[B,F,l,m,A,I,D,K,N,O,s,P,W,YF]
       ·rcases step53 i (0) with W|W
        ·linarith only[B,F,YC,l,g,A,D,K,N,O,YB,M,S,W]
        ·linarith only[B,F,YC,l,m,j,d,I,D,K,N,O,S,W]
      ·linarith only[B,C,J,l,m,A,I,D,K,N,O,s,P,M]
     ·rcases h.vCases with M|⟨M,o,YA,YH,YG,YJ⟩
      ·linarith only[B,C,J,l,A,I,D,K,N,O,f,n,YL,M]
      ·linarith only[n,o]
     ·rcases h.vCases with M|⟨M,o,YA,YH,YG,YJ⟩
      ·linarith only[B,J,l,A,I,D,K,N,O,f,YB,n,YL,M]
      ·linarith only[n,o]
    ·rcases ubS h.q.hp (by decide) (20) with P|P
     ·linarith only[YE,x,YC,g,d,f,P]
     ·rcases h.vCases with M|⟨M,o,YA,YH,YG,YJ⟩
      ·rcases ubS h.q.hp (by decide) (21) with S|S
       ·rcases step53 e (0) with W|W
        ·linarith only[J,g,j,d,f,YB,S,W]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YF|YF
         ·rcases step53 k (53) with YK|YK
          ·linarith only[YE,A,d,I,D,f,M,YK]
          ·linarith only[B,J,l,A,I,D,K,N,O,s,P,M,W,YK]
         ·linarith only[YE,ya,g,d,f,M,S,YF]
       ·linarith only[B,J,l,A,high.w5,I,D,K,N,O,f,s,M,S]
      ·linarith only[YE,J,j,YB,M,o]
    ·rcases ubS h.q.hp (by decide) (21) with P|P
     ·linarith only[F,x,g,m,A,d,f,P]
     ·rcases h.vCases with M|⟨M,o,YA,YH,YG,YJ⟩
      ·linarith only[B,C,l,m,A,d,I,D,K,N,O,s,P,M]
      ·linarith only[m,j,f,M,o]
    ·rcases ubS h.q.hp (by decide) (21) with P|P
     ·linarith only[F,x,g,m,A,d,f,P]
     ·rcases h.vCases with M|⟨M,o,YA,YH,YG,YJ⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with S|S
       ·linarith only[B,C,l,m,A,d,I,D,K,N,O,s,P,M]
       ·linarith only[B,C,F,l,ya,m,high.w5,d,I,D,K,N,O,s,S]
      ·linarith only[m,j,f,M,o]
   ·rcases se I D with ⟨O,f⟩|O
    ·simp only at f
     linarith only[B,R,C,Q,h.pay.floor,av,yn,ya,m,A,j,d,I,D,f]
    ·linarith only[B,R,C,Q,h.pay.floor,av,yn,ya,m,A,j,d,I,K,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,C,J,U,V,E,Q,av,yn,ya,m,A,d,I,YD,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,C,J,U,V,E,Q,av,yn,ya,cm,m,A,d,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.cash67 with YM|⟨YM,YW⟩
   ·linarith only[R,C,J,U,V,E,l,yn,ya,A,j,d,I,YD,y,YM]
   ·linarith only[R,C,J,U,V,E,un,av,m,A,d,I,YD,y,YM]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6010 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F6010 z:=by
 have h:=pay ⟨8414256,8414256,-9233999,1817156,5790603,-7607618,-481318,0,2653722,12916869,169871,832004,-4145474,0,270906,0,102065⟩ ⟨by decide,by decide,by decide,cast76xa165k0⟩
 dsimp only [F6010,holds,coords,R6010,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb617k0:EvenRules53 256 ⟨505081015,302383695,-413469835,202003482,148559984,-151191573,-200065637,-16060050,49180269,10,0,32120106,420885,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,M,um,V,uv,av,j,ur,ue,yn,Q,s,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.limit
  have E:=h.bi
  have F:=h.so
  have O:=h.q.hv.2
  have U:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,d,K,n,f,o,x⟩:=h.noG hz
  rcases cost with J|J|J
  ·rcases h.vCases with G|⟨G,I,S,R,l,g⟩
   ·rcases ubS h.q.hp (by decide) (0) with L|L
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[B,h.q.hi,C,E,F,A,m,M,K,J,P]
     ·rcases step53 i (0) with N|N
      ·linarith only[B,C,E,A,D,M,Q,K,J,L,P,N]
      ·linarith only[B,C,h.q.hr,E,F,A,M,Q,W,x,J,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with P|P
     ·linarith only[B,h.b0,E,F,A,M,s,o,J,G,L,P]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with N|N
      ·linarith only[B,U,C,h.b0,E,F,A,M,J,L,N]
      ·linarith only[B,U,C,E,F,A,D,M,Q,W,J,N]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with L|L
    ·linarith only[B,h.q.hi,E,F,A,M,W,n,J,G,L]
    ·linarith only[Q,I,L]
  ·rcases h.ucJ with ⟨G,I⟩|⟨G,I⟩|⟨G,I,S,R⟩|⟨G,I,S,R⟩|⟨G,I,S,R⟩|⟨G,I,S,R⟩|⟨G,I,S,R⟩
   ·linarith only[B,C,E,F,D,M,Q,W,K,hz.hw,J,G]
   ·linarith only[B,U,h.q.hi,E,F,D,M,V,Q,W,J,I]
   ·linarith only[B,C,O,E,F,D,M,V,Q,K,hz.hw,J]
   ·linarith only[B,C,O,E,F,D,M,V,Q,K,hz.hw,J]
   ·linarith only[B,C,O,E,F,D,M,V,Q,K,hz.hw,J]
   ·linarith only[B,C,O,E,F,D,M,V,Q,K,hz.hw,J]
   ·linarith only[B,h.q.he.1,C,O,E,F,D,M,V,Q,K,J]
  ·linarith only[B,U,E,F,A,D,M,j,Q,W,f,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 K R hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,J,n,j,O,g,o,m,P,f,I,d,x,s⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have C:=h.q.hc
  have L:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with F|F
  ·rcases step53 k (0) with E|E
   ·linarith only[C,B,h.q.hv.1,h.bi,h.so,A,L,Q,J,I,K,F,E]
   ·rcases step53 k (1) with D|D
    ·linarith only[C,B,h.q.hi,h.bi,h.so,A,L,J,P,I,K,F,E]
    ·rcases h.vCases with M|⟨M,N,W,V,U,S⟩
     ·linarith only[C,B,h.q.hi,h.bi,h.so,A,L,J,I,K,F,D,M]
     ·linarith only[C,B,h.q.hi,h.q.hv.2,h.bi,h.so,A,J,I,K,F,D,N]
  ·linarith only[C,B,h.bi,h.so,A,L,J,O,I,K,R,hw,F]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,N,um,o,uv,av,uk,ur,ue,yn,M,ay,m,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have C:=h.q.he.2
  have F:=h.q.hv.2
  have I:=h.bi
  have K:=h.q.hv.1
  have P:=h.q.hc
  have R:=h.so
  have S:=high.w2
  have n:=high.w5
  have g:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have j:=high.hi
  have s:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨W,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with Q|Q
  ·rcases ubS h.q.hp (by decide) (102) with E|E
   ·rcases h.vCases with D|⟨D,J,YB,d,YA,l⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with L|L
     ·linarith only[C,K,h.b0,R,B,N,m,j,A,la,Q,E,L]
     ·linarith only[C,K,F,h.b0,R,M,j,A,Q,E,L]
    ·linarith only[C,j,A,Q,E,J,d]
   ·linarith only[C,K,h.b0,I,R,B,N,M,m,j,A,Q,E]
  ·rcases h.vCases with E|⟨E,V,YF,YE,YD,YC⟩
   ·rcases h.bucket j with D|⟨D,J⟩|⟨D,J⟩|⟨D,J⟩
    ·rcases h.ubv high.toHigh53 with ⟨L,O⟩|⟨L,O,U,f⟩|⟨L,O,U,f⟩|⟨L,O,U,f,x⟩|⟨L,O,U,f,x⟩
     ·linarith only[P,F,I,N,M,s,A,n,W,Q,E,D,L]
     ·linarith only[P,I,N,o,M,A,S,W,Q,E,D,O,U]
     ·linarith only[P,C,I,N,o,M,A,n,W,Q,E,D,O]
     ·linarith only[P,F,I,N,o,M,s,A,n,W,Q,E,D]
     ·linarith only[P,F,I,N,o,M,s,A,n,W,Q,E,D]
    ·linarith only[C,K,F,I,R,B,N,M,A,W,la,D,J]
    ·linarith only[C,K,F,I,R,B,N,M,m,A,W,la,D]
    ·linarith only[C,K,F,I,R,B,N,M,m,A,W,la,J]
   ·rcases h.bucket j with D|⟨D,J⟩|⟨D,J⟩|⟨D,J⟩
    ·linarith only[P,C,g,I,B,N,M,A,S,Q,E,V,D]
    ·linarith only[C,g,I,R,B,N,M,A,S,E,V,D,J]
    ·linarith only[C,g,I,R,B,N,M,m,A,S,E,V,D]
    ·linarith only[C,g,I,R,B,N,M,m,A,S,E,V,J]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6016 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F6016 z:=by
 have h:=pay ⟨505081015,302383695,-413469835,202003482,148559984,-151191573,-200065637,-16060050,49180269,10,0,32120106,420885,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb617k0⟩⟩
 dsimp only [F6016,holds,coords,R6016,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb471k0:Rules53 .p 32 ⟨56227268,47673114,-67385903,17904589,19821301,-37725750,-11855188,2436261,3119215,89584603,0,-4872514,-10169646,0,952494,687492,716219⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,S,uv,av,uk,ur,d,Q,ya,x,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hi
  have E:=h.q.hv.1
  have G:=h.bi
  have I:=h.q.hL
  have J:=h.q.hX
  have W:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,O,M,kz,s,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,C,F,N⟩|⟨B,C,F,N,l⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩
  ·rcases h.cash67 with K|⟨K,U⟩
   ·rcases h.ucJ with ⟨V,P⟩|⟨V,P⟩|⟨V,P,R,j⟩|⟨V,P,R,j⟩|⟨V,P,R,j⟩|⟨V,P,R,j⟩|⟨V,P,R,j⟩
    ·linarith only[K,V]
    ·rcases step53 i (0) with g|g
     ·linarith only[A,E,h.b0,G,o,S,Q,O,M,kz,B,C,F,N]
     ·linarith only[A,E,W,h.q.hK,h.so,S,Q,f,B,C,F,N,K,g]
    ·linarith only[A,D,G,S,Q,x,f,M,B,C,F,N,K,P,R]
    ·linarith only[A,D,G,S,Q,x,f,M,B,C,F,N,K,P,R]
    ·linarith only[A,D,G,S,Q,x,f,M,B,C,F,N,K,P,R]
    ·linarith only[A,D,G,S,Q,x,f,M,B,C,F,N,K,P,R]
    ·linarith only[A,D,G,S,Q,x,f,M,B,C,F,N,K,P,R]
   ·linarith only[A,D,E,G,h.so,d,Q,O,M,B,C,F,N,K]
  ·linarith only[A,D,E,G,h.so,S,d,Q,O,M,B,C,F,l]
  ·rcases h.ucJ with ⟨K,U⟩|⟨K,U⟩|⟨K,U,n,m⟩|⟨K,U,n,m⟩|⟨K,U,n,m⟩|⟨K,U,n,m⟩|⟨K,U,n,m⟩
   ·linarith only[A,I,J,h.q.he.1,D,E,G,d,Q,O,M,B,C,K]
   ·linarith only[A,I,J,D,G,h.limit,o,S,uv,x,f,O,B,C,U]
   ·linarith only[A,I,J,D,E,W,G,o,S,Q,O,M,B,C]
   ·linarith only[A,I,J,D,E,W,G,o,S,Q,O,M,B,C]
   ·linarith only[A,I,J,D,E,W,G,o,S,Q,O,M,B,C]
   ·linarith only[A,I,J,D,E,W,G,o,S,Q,O,M,B,C]
   ·linarith only[A,I,J,D,E,W,G,o,S,Q,O,M,B,C]
  ·linarith only[A,I,J,D,E,G,h.pay.pole.1,ur,d,Q,O,M,B,F]
  ·linarith only[A,I,J,D,E,G,h.pay.pole.1,ur,d,Q,O,M,B,C]
  ·linarith only[A,I,D,G,h.so,S,uk,Q,f,kz,s,B,C,F]
  ·linarith only[A,I,J,D,G,h.so,S,uk,Q,f,kz,s,B,F]
  ·linarith only[A,I,J,D,G,h.so,S,uk,Q,f,kz,s,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F E hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,R,W,J,D,M,S,V,f,Q,U,K,I,m⟩:=h.basics
  have N:=h.q.hi
  have O:=h.q.hX
  have P:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·linarith only[h.q.hL,O,P,N,h.b0,h.so,J,D,M,S,K,I,F,E,gr,A]
  ·linarith only[h.q.hL,O,P,N,h.b0,h.so,J,D,M,K,I,F,E,gr,A,C]
  ·linarith only[O,P,N,h.bi,J,D,M,K,I,F,E,ef,gr,B,A,C]
  ·linarith only[h.q.hL,O,N,h.bi,h.pay.pole.1,R,D,Q,I,E,hw,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev Q P hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,U,s,V,W,R,j,o,x,S,n,f,m,g⟩:=h.basics
  have A:=h.q.he.1
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,F⟩|⟨C,F,K,O⟩|⟨C,F,K,O⟩|⟨C,F,K⟩
   ·rcases nu with E|E
    ·linarith only[I,A,D,N,B,U,R,S,Q,P,hk,hs,hL,hX,C,F,E]
    ·linarith only[I,A,D,N,V,W,R,f,Q,P,hk,hs,hL,hX,C,F,E]
   ·rcases nu with E|E
    ·linarith only[I,A,D,N,B,U,R,S,Q,P,hk,hs,C,F,K,O,E]
    ·linarith only[I,A,D,N,V,W,R,f,Q,P,hk,hs,C,F,K,O,E]
   ·rcases nu with E|E
    ·linarith only[I,A,D,N,B,U,R,S,Q,P,hk,hs,C,F,K,O,E]
    ·linarith only[I,A,D,N,V,W,R,f,Q,P,hk,hs,C,F,K,O,E]
   ·linarith only[I,A,D,h.q.hr,N,B,U,j,S,P,hs,J,C,F,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[A,D,h.q.ha,N,V,R,S,m,P,hk,hs,hL,lmu,xmu,J,y,C]
   ·linarith only[A,D,h.q.hr,N,B,U,j,S,m,P,hs,lmu,xmu,J,y,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,d,uk,ur,ue,o,ya,s,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have E:=h.q.hi
  have F:=h.q.he.1
  have I:=h.q.hX
  have M:=h.q.hL
  have O:=h.q.hv.1
  have Q:=high.w2
  have R:=h.so
  have S:=h.bi
  have U:=h.b0
  have YC:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,x⟩|⟨J,x⟩|⟨J,x⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,D,K,n⟩|⟨C,D,K⟩|⟨C,D,K⟩|⟨C,D⟩|⟨C,D,K,n⟩|⟨C,D,K⟩|⟨C,D,K,_⟩|⟨C,D⟩
   ·linarith only[O,h.q.hv.2,YC,U,R,hg,hw,A,C]
   ·linarith only[O,h.q.hv.2,YC,U,R,hg,hw,A,C]
   ·linarith only[B,I,O,U,R,j,d,o,ya,hg,f,hw,A,C,D,K]
   ·linarith only[B,M,I,F,E,U,R,j,d,o,hg,f,A,la,C,D]
   ·rcases ubS h.q.hp (by decide) (12) with P|P
    ·linarith only[B,O,U,j,d,o,ya,hg,f,A,la,C,D,K,n,P]
    ·rcases h.cash67 with N|⟨N,V⟩
     ·rcases step53 k (19) with m|m
      ·linarith only[B,O,U,R,j,s,f,A,J,C,D,K,n,P,N,m]
      ·linarith only[B,E,S,R,j,o,f,J,C,D,K,n,P,N,m]
     ·linarith only[B,F,E,U,R,d,o,f,A,J,C,D,K,n,P,N]
   ·rcases ubS h.q.hp (by decide) (11) with P|P
    ·rcases step53 i (0) with N|N
     ·linarith only[B,M,O,YC,U,j,d,o,hg,A,la,C,D,K,P,N]
     ·linarith only[B,M,O,U,R,j,d,o,hg,f,A,la,C,D,K,N]
    ·rcases h.uCases with N|⟨N,V,YA,YB,YF⟩
     ·linarith only[B,M,F,E,U,R,h.pay.pole.1,s,f,A,J,C,D,K,P,N]
     ·rcases ubS h.q.hp (by decide) (12) with m|m
      ·linarith only[B,M,O,U,R,uv,s,hg,f,A,C,D,K,V,YA,m]
      ·linarith only[B,M,F,E,U,R,uv,s,A,J,C,D,K,N,V,m]
   ·rcases h.ubv high with ⟨P,W⟩|⟨P,W,g,YD⟩|⟨P,W,g,YD⟩|⟨P,W,g,YD,YG⟩|⟨P,W,g,YD,YG⟩
    ·linarith only[B,I,E,O,S,d,o,s,f,A,l,J,C,D,K,P]
    ·rcases ubS h.q.hp (by decide) (10) with N|N
     ·linarith only[B,I,O,YC,S,j,o,hg,A,Q,C,D,K,P,g,N]
     ·rcases step53 p (79) with m|m
      ·linarith only[B,I,E,S,j,s,f,A,J,C,D,K,P,W,g,N]
      ·linarith only[B,I,E,S,j,s,f,A,J,C,D,K,P,W,g,N]
    ·rcases ubS h.q.hp (by decide) (10) with N|N
     ·linarith only[h.q.he.2,YC,hg,A,Q,l,W,N]
     ·linarith only[B,I,E,S,j,s,f,A,Q,high.w5,J,C,D,K,P,W]
    ·linarith only[B,I,F,E,S,j,s,f,A,l,J,C,D,K,P,W]
    ·linarith only[B,I,F,E,S,j,s,f,A,l,J,C,D,K,P,W]
   ·rcases se J C with ⟨P,W⟩|P
    ·simp only at W
     rcases h.ubv high with ⟨N,V⟩|⟨N,V,YA,YB⟩|⟨N,V,YA,YB⟩|⟨N,V,YA,YB,YF⟩|⟨N,V,YA,YB,YF⟩
     ·linarith only[B,M,I,E,O,S,d,o,s,f,A,l,J,C,D,N]
     ·linarith only[B,M,I,F,E,S,j,o,f,A,Q,J,C,D,N,V]
     ·linarith only[B,M,I,E,S,j,s,f,A,Q,high.w5,J,C,D,N,V]
     ·linarith only[B,M,I,F,E,S,j,s,f,A,l,J,C,D,N,V]
     ·linarith only[B,M,I,F,E,S,j,s,f,A,l,J,C,D,N,V]
    ·linarith only[B,M,I,F,E,S,j,d,o,s,f,A,l,J,D,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,I,F,E,U,R,j,d,o,f,Q,l,la,J,x,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,I,F,E,U,R,j,d,o,cm,f,Q,l,la,J,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with YE|YE
   ·linarith only[M,I,F,E,U,R,j,d,o,A,Q,l,la,x,y,YE]
   ·linarith only[M,I,F,E,S,R,j,d,o,cm,f,A,Q,l,y,YE]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6026 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F6026 z:=by
 have h:=pay ⟨56227268,47673114,-67385903,17904589,19821301,-37725750,-11855188,2436261,3119215,89584603,0,-4872514,-10169646,0,952494,687492,716219⟩ ⟨by decide,by decide,by decide,cast76xb471k0⟩
 dsimp only [F6026,holds,coords,R6026,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa213k0:MixRules62 .psi 128 ⟨980846,500,-3078642,578344,1086724,-1664928,-402049,0,54103,3777691,17223,228205,-569761,5108,52277,0,40085⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.hv.2
  have E:=h.q.hL
  have G:=h.bi
  have I:=h.q.he.1
  have J:=h.limit
  have K:=h.cz
  have M:=h.pay.pos
  have N:=h.q.hr
  have x:=h.pay.pole.1
  have d:=h.so
  have YD:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,S,O,kz,YF,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨D,F,YK,f⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩
  ·rcases uqn (mix) D (by decide) with ⟨YB,g,YI,l⟩|⟨YB,g,YI,l,YL⟩
   ·rcases h.ucJ with ⟨V,s⟩|⟨V,s⟩|⟨V,s,YA,YC⟩|⟨V,s,YA,YC⟩|⟨V,s,YA,YC⟩|⟨V,s,YA,YC⟩|⟨V,s,YA,YC⟩
    ·rcases ubS h.modT (by decide) (0) with R|R
     ·linarith only[A,YD,B,G,d,K,M,n,S,D,F,f,V,R]
     ·rcases step53 k (-1) with Q|Q
      ·linarith only[A,B,C,N,d,K,M,re,uk,D,F,f,R,Q]
      ·linarith only[A,G,d,K,M,o,n,S,O,D,F,f,R,Q]
    ·rcases ubS h.q.hp (by decide) (0) with R|R
     ·rcases step53 i (0) with Q|Q
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
       ·linarith only[A,N,G,K,M,re,o,j,S,O,D,F,f,Q]
       ·linarith only[A,G,K,M,J,re,o,j,ya,S,O,D,F,f,Q,P]
      ·rcases step53 b (0) with P|P
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YE|YE
        ·linarith only[A,C,N,K,M,x,n,S,hz.hw,D,F,f,Q,P]
        ·linarith only[A,C,N,K,M,x,n,S,hz.hw,D,F,f,Q,P]
       ·rcases step53 k (-1) with YE|YE
        ·linarith only[B,C,N,d,D,P,YE]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YJ|YJ
         ·linarith only[A,C,N,G,K,M,x,n,S,D,F,f,Q,YE]
         ·linarith only[A,C,N,G,K,M,x,n,S,D,F,f,Q,YE]
     ·linarith only[A,h.q.hi,G,d,K,M,o,j,n,S,D,F,f,R]
    ·linarith only[A,G,d,K,M,o,j,n,S,O,D,F,f,s,YA]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with R|R
     ·rcases ubS h.q.hp (by decide) (0) with Q|Q
      ·linarith only[YD,D,s,YA,Q]
      ·linarith only[A,C,G,K,M,j,uv,n,O,kz,F,f,V,Q]
     ·linarith only[A,B,G,d,K,M,j,ya,n,O,D,F,f,V,s,R]
    ·linarith only[A,I,G,K,M,j,av,n,O,D,F,f,V,s,YA]
    ·rcases h.neg hz with R|⟨R,U⟩
     ·linarith only[A,G,d,K,j,n,S,O,D,F,f,V,s,YA,YC]
     ·linarith only[A,YD,h.q.hi,G,K,o,j,av,n,D,F,f,s,YC,R]
    ·linarith only[A,B,G,d,K,j,n,O,D,F,f,V,s,YA,YC]
   ·rcases h.cash67 with V|⟨V,s⟩
    ·rcases h.ucJ with ⟨R,U⟩|⟨R,U⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩
     ·linarith only[V,R]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
      ·linarith only[A,B,G,d,M,o,j,ay,n,S,D,F,f,l,U,Q]
      ·rcases step53 k (-1) with P|P
       ·linarith only[A,I,B,C,d,M,re,j,D,F,f,l,V,P]
       ·linarith only[A,G,d,M,o,j,n,S,O,D,F,f,l,P]
     ·linarith only[A,G,d,M,o,j,n,S,O,D,F,f,l,U,m]
     ·linarith only[A,C,G,M,j,uv,n,O,D,F,f,l,V,U,m]
     ·linarith only[A,I,G,M,j,av,n,O,D,F,f,l,V,U,m]
     ·linarith only[A,G,d,j,n,S,O,D,F,f,l,V,U,m,W]
     ·linarith only[A,B,G,d,j,n,O,D,F,f,l,V,U,m,W]
    ·linarith only[A,B,G,d,M,o,n,S,O,D,F,f,l,V]
  ·rcases uhz (mix) D (by decide) with ⟨YB,g⟩|⟨YB,g,YI⟩
   ·rcases h.noGPay with V|⟨V,s⟩|V
    ·linarith only[I,B,C,h.b0,d,az,hz.hw,D,V]
    ·linarith only[A,E,C,G,K,h.pay.floor,re,av,n,S,O,hz.hw,D,F,s]
    ·rcases h.ucJ with ⟨R,U⟩|⟨R,U⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩
     ·linarith only[A,E,C,G,K,re,av,n,S,O,hz.hw,D,F,V,U]
     ·linarith only[A,E,C,G,K,J,o,j,uv,n,S,D,F,V,U]
     ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YH⟩|Q|Q|Q
      ·linarith only[R,Q]
      ·linarith only[U,Q]
      ·linarith only[A,E,B,C,N,G,K,o,j,S,O,D,F,W,Q]
      ·linarith only[A,E,I,B,C,N,G,K,J,j,O,D,F,R,Q]
      ·linarith only[A,E,B,C,N,G,K,J,o,j,S,O,D,F,YH]
      ·linarith only[A,E,I,B,C,N,G,K,j,O,D,F,R,m,Q]
      ·linarith only[A,E,B,C,N,G,K,J,o,j,S,O,D,F,Q]
      ·linarith only[A,E,B,C,N,G,K,J,o,j,S,O,D,F,Q]
     ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YH⟩|Q|Q|Q
      ·linarith only[R,Q]
      ·linarith only[U,Q]
      ·linarith only[A,E,I,N,G,K,o,j,n,S,O,D,F,W,Q]
      ·linarith only[A,E,I,B,N,G,K,J,j,n,O,D,F,R,Q]
      ·linarith only[A,E,I,B,N,G,K,J,j,n,O,D,F,R,YH]
      ·linarith only[A,E,B,C,N,G,K,j,n,O,D,F,R,W,Q]
      ·linarith only[A,E,B,C,N,G,K,J,j,n,O,D,F,R,Q]
      ·linarith only[A,E,B,C,N,G,K,J,j,n,O,D,F,R,Q]
     ·linarith only[A,E,B,C,N,G,K,j,n,O,D,F,R,m,W]
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YH⟩|Q|Q|Q
      ·linarith only[R,Q]
      ·linarith only[U,Q]
      ·rcases h.ucM with P|P|P|P|⟨P,YG⟩|P|P|P
       ·linarith only[R,P]
       ·linarith only[U,P]
       ·linarith only[A,E,I,N,G,K,o,j,n,S,O,D,F,W,P]
       ·linarith only[A,E,I,B,C,N,G,K,J,j,O,D,F,R,P]
       ·linarith only[A,E,I,B,N,G,K,J,j,n,O,D,F,R,YG]
       ·linarith only[A,E,I,B,N,G,K,j,n,O,D,F,R,W,P]
       ·linarith only[A,E,I,B,N,G,K,J,j,n,O,D,F,R,P]
       ·linarith only[A,E,I,B,N,G,K,J,j,n,O,D,F,R,P]
      ·rcases h.ucM with P|P|P|P|⟨P,YG⟩|P|P|P
       ·linarith only[R,P]
       ·linarith only[U,P]
       ·linarith only[A,E,B,C,N,G,K,o,j,S,hz.hw,D,F,W,P]
       ·linarith only[A,E,I,B,N,G,K,J,j,n,O,D,F,R,P]
       ·linarith only[A,E,I,B,C,G,K,J,o,j,S,O,D,F,P]
       ·linarith only[A,E,I,B,C,G,K,o,j,S,O,D,F,W,P]
       ·linarith only[A,E,I,B,C,G,K,J,o,j,S,O,D,F,P]
       ·linarith only[A,E,I,B,C,G,K,J,o,j,S,O,D,F,P]
      ·linarith only[A,E,I,B,C,G,K,o,j,S,O,D,F,W,Q]
      ·linarith only[A,E,I,B,C,G,K,J,o,j,S,O,D,F,Q]
      ·linarith only[A,E,I,B,C,G,K,J,o,j,S,O,D,F,Q]
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YH⟩|Q|Q|Q
      ·linarith only[R,Q]
      ·linarith only[U,Q]
      ·rcases h.ucM with P|P|P|P|⟨P,YG⟩|P|P|P
       ·linarith only[R,P]
       ·linarith only[U,P]
       ·linarith only[A,E,I,N,G,K,o,j,n,S,D,F,m,W,P]
       ·linarith only[A,E,I,B,N,G,K,J,j,n,O,D,F,R,P]
       ·linarith only[A,E,B,C,N,G,K,J,o,j,S,O,D,F,YG]
       ·linarith only[A,E,B,C,G,K,o,j,S,O,hz.hw,D,F,W,P]
       ·linarith only[A,E,B,C,G,K,J,o,j,S,O,hz.hw,D,F,P]
       ·linarith only[A,E,B,C,G,K,J,o,j,S,O,hz.hw,D,F,P]
      ·rcases h.ucM with P|P|P|P|⟨P,YG⟩|P|P|P
       ·linarith only[R,P]
       ·linarith only[U,P]
       ·linarith only[A,E,B,C,N,G,K,o,j,S,hz.hw,D,F,W,P]
       ·linarith only[A,E,I,B,C,N,G,K,J,j,O,D,F,R,P]
       ·linarith only[A,E,I,B,C,G,K,J,o,j,S,O,D,F,P]
       ·linarith only[A,E,I,B,C,G,K,o,j,S,O,D,F,W,P]
       ·linarith only[A,E,I,B,C,G,K,J,o,j,S,O,D,F,P]
       ·linarith only[A,E,I,B,C,G,K,J,o,j,S,O,D,F,P]
      ·linarith only[A,E,I,B,C,G,K,o,j,S,O,D,F,W,Q]
      ·linarith only[A,E,I,B,C,G,K,J,o,j,S,O,D,F,Q]
      ·linarith only[A,E,I,B,C,G,K,J,o,j,S,O,D,F,Q]
   ·rcases h.noGPay with V|⟨V,s⟩|V
    ·linarith only[I,B,C,h.b0,d,az,hz.hw,D,V]
    ·linarith only[A,E,C,G,h.pay.floor,re,av,n,S,O,hz.hw,D,F,g,s]
    ·rcases h.ucJ with ⟨R,U⟩|⟨R,U⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩
     ·linarith only[A,E,C,G,re,av,n,S,O,hz.hw,D,F,g,V,U]
     ·linarith only[A,E,C,G,J,o,j,uv,n,S,D,F,g,V,U]
     ·linarith only[A,E,B,C,N,G,J,o,j,S,O,D,F,g,W]
     ·linarith only[A,E,B,C,G,J,o,j,n,S,O,D,F,g,W]
     ·linarith only[A,E,B,C,N,G,j,n,O,D,F,g,R,m,W]
     ·linarith only[A,E,B,C,G,J,o,j,n,S,O,D,F,g,W]
     ·linarith only[A,E,B,C,G,J,o,j,n,S,O,D,F,g,W]
  ·obtain ⟨YB,g⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with V|⟨V,s⟩|V
   ·linarith only[I,B,C,h.b0,d,az,hz.hw,D,V]
   ·rcases h.cash67 with R|⟨R,U⟩
    ·linarith only[V,R]
    ·linarith only[A,E,B,C,G,K,re,S,O,az,hz.hw,D,F,V,U]
   ·rcases h.ucJ with ⟨R,U⟩|⟨R,U⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩
    ·linarith only[A,E,C,G,K,re,av,n,S,O,hz.hw,D,F,V,U]
    ·linarith only[A,E,C,G,K,J,o,j,uv,n,S,D,F,V,U]
    ·linarith only[A,E,B,C,N,G,K,J,o,j,S,O,D,F,W]
    ·linarith only[A,E,B,C,G,K,J,o,j,n,S,O,D,F,W]
    ·linarith only[A,E,B,C,N,G,K,j,n,O,D,F,R,m,W]
    ·linarith only[A,E,B,C,G,K,J,o,j,n,S,O,D,F,W]
    ·linarith only[A,E,B,C,G,K,J,o,j,n,S,O,D,F,W]
  ·obtain ⟨YB,g⟩:=ugT (mix) D (by decide)
   linarith only[A,E,I,B,C,G,K,x,j,rb,S,O,D,F]
  ·rcases uqo (mix) D (by decide) with ⟨YB,g,YI⟩|⟨YB,g,YI⟩|⟨YB,g⟩
   ·rcases h.cash67 with V|⟨V,s⟩
    ·linarith only[A,E,YD,B,G,K,M,j,n,kz,YF,D,F,V]
    ·linarith only[A,E,h.q.hi,G,K,M,av,uk,n,kz,YF,D,F,V,s]
   ·linarith only[A,E,YD,G,M,x,j,uk,n,kz,YF,D,F,g]
   ·rcases ubS h.q.hp (by decide) (31) with V|V
    ·linarith only[B,n,YF,YB,V]
    ·linarith only[A,E,h.q.hi,G,K,M,j,uv,uk,n,kz,YF,F,V]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 m U hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,f,l,ur,ue,yn,ya,ay,W,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hL
  have C:=h.pay.pos
  have F:=h.cz
  have I:=h.bi
  have J:=h.q.hi
  have K:=h.q.he.1
  have N:=h.q.hv.1
  have R:=h.q.hv.2
  have S:=h.so
  have s:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨E,D⟩|⟨E,D⟩|⟨E,D,j⟩|⟨E,D,j⟩|⟨E,D⟩
  ·rcases ulh (ucN mix hp) E (by decide) with ⟨V,o⟩|⟨V,o,YA⟩
   ·rcases hf with M|M
    ·rcases ubV hb0 (by decide) (-49) with Q|Q
     ·linarith only[B,J,R,I,F,A,un,l,W,m,U,lf,D,M,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (255) with n|n
      ·rcases ubS h.q.hp (by decide) (127) with O|O
       ·linarith only[B,R,h.q.ha,I,F,A,h.pay.floor,un,l,W,m,U,D,M,Q,O]
       ·rcases h.bucket m with P|⟨P,x⟩|⟨P,x⟩|⟨P,x⟩
        ·linarith only[h.q.hc,B,s,J,h.q.hK,I,F,A,h.pay.floor,f,l,U,D,Q,O,P]
        ·linarith only[B,J,R,h.q.hK,I,F,A,h.pay.floor,f,l,U,D,M,Q,P,x]
        ·linarith only[B,s,J,h.q.hK,I,F,A,h.pay.floor,f,l,W,U,D,M,Q,P]
        ·linarith only[B,J,R,h.q.hK,I,F,A,h.pay.floor,f,l,U,D,M,Q,P,x]
      ·linarith only[B,s,J,I,F,A,h.pay.floor,un,l,ya,W,m,U,D,M,Q,n]
    ·linarith only[B,K,N,I,S,F,C,A,f,l,yn,ya,W,m,U,D,M]
   ·rcases hf with M|M
    ·rcases step53 k (512) with Q|Q
     ·linarith only[B,K,J,I,S,F,C,um,g,W,m,U,D,V,M]
     ·linarith only[B,s,J,I,F,g,uv,W,m,U,lf,E,D,M,Q]
    ·linarith only[B,K,N,I,S,F,C,A,f,yn,ya,W,m,U,D,V,M]
  ·obtain ⟨V,o,YA⟩:=uet (ucN mix hp) E (by decide)
   rcases hf with M|M
   ·linarith only[B,K,I,S,F,C,um,g,uv,W,m,U,E,D,M]
   ·rcases h.far1 m more E with Q|Q
    ·rcases ubS h.q.hp (by decide) (70) with n|n
     ·rcases step53 i (0) with O|O
      ·linarith only[B,N,I,S,F,C,A,un,f,W,m,E,D,M,n,O]
      ·rcases ubS h.q.hp (by decide) (69) with P|P
       ·linarith only[s,N,R,h.q.ha,h.b0,S,m,E,M,P]
       ·linarith only[B,N,I,S,F,C,un,g,f,W,U,E,D,M,O,P]
     ·rcases h.bucket m with O|⟨O,d⟩|⟨O,d⟩|⟨O,d⟩
      ·rcases h.cash67 with P|⟨P,x⟩
       ·linarith only[h.q.hc,B,K,J,I,S,F,C,g,U,E,D,n,O,P]
       ·linarith only[h.q.hc,B,K,J,I,S,F,C,f,U,E,D,M,n,O,P]
      ·linarith only[B,K,N,I,S,F,C,A,f,yn,ya,U,E,D,M,O,d]
      ·linarith only[B,K,N,I,S,F,C,A,f,yn,ya,W,U,E,D,M,O]
      ·linarith only[B,K,N,I,S,F,C,A,f,yn,ya,U,E,D,M,O,d]
    ·linarith only[B,K,N,I,S,F,C,A,f,yn,ya,W,U,E,D,M,Q]
  ·rcases umh (ucN mix hp) E (by decide) with ⟨V,o,YA⟩|⟨V,o⟩
   ·linarith only[K,J,I,S,F,C,g,uv,W,m,U,gr,E,j,o]
   ·linarith only[B,J,R,I,F,h.pay.floor,g,uv,f,W,U,hw,gr,her,j,V]
  ·obtain ⟨V,o⟩:=uqh (ucN mix hp) E (by decide)
   rcases h.cash67 with M|⟨M,YB⟩
   ·linarith only[B,J,I,F,h.pay.floor,un,g,uv,f,W,U,hw,gr,her,E,j]
   ·linarith only[B,J,I,F,C,uv,f,W,U,hw,ef,gr,E,j,M,YB]
  ·obtain ⟨V,o⟩:=uqi (ucN mix hp) E (by decide)
   linarith only[B,J,R,I,F,A,h.pay.floor,uv,f,W,U,hw,gr,her,E,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev Q O hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,j,W,f,m,g,o,x,U,V,ay,n,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have E:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  have N:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with D|D
    ·linarith only[E,C,N,K,I,J,A,B,m,U,V,Q,O,hs,hL,wx0,wx1,D]
    ·linarith only[E,C,K,I,J,A,j,W,f,Q,O,hs,hL,wx0,wx1,D]
   ·rcases nu with D|D
    ·linarith only[E,C,N,K,I,J,A,B,m,U,V,Q,O,hs,wx0,wx1,wx3,D]
    ·linarith only[E,C,K,I,J,A,j,W,f,Q,O,hs,wx0,wx1,wx3,D]
   ·rcases nu with D|D
    ·linarith only[E,C,N,K,I,J,A,B,m,U,V,Q,O,hs,wx0,wx1,wx3,D]
    ·rcases step53 k (21) with S|S
     ·linarith only[E,N,K,I,J,A,j,W,Q,O,hk,wx0,wx1,wx3,D,S]
     ·linarith only[E,h.q.hi,K,I,J,A,W,f,Q,O,hs,wx0,wx1,wx3,D,S]
   ·rcases nu with D|D
    ·linarith only[E,C,h.q.hi,h.q.hr,K,I,J,A,B,o,U,V,O,hs,lmu,F,wx2,D]
    ·linarith only[E,C,h.q.hi,h.q.hr,K,I,J,A,B,o,O,hs,F,wx0,wx2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with P|P
   ·linarith only[C,N,K,I,J,A,B,m,U,V,n,O,hs,hL,lmu,F,y71,P]
   ·rcases uca nuq with D|⟨D,d⟩
    ·linarith only[C,K,I,J,A,j,W,f,n,O,hs,lmu,F,y71,P,D]
    ·linarith only[C,K,I,J,A,B,s,x,n,O,hs,rv,F,y71,P,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hc
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.pay.pos
  have M:=h.bi
  have N:=h.pay.pole.1
  have R:=high.w2
  have V:=h.q.hi
  have j:=h.q.he.2
  have o:=h.so
  have YL:=h.b0
  have YM:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have m:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨D,P,U,YJ⟩|⟨D,P,U⟩|⟨D,P,U⟩|⟨D,P⟩|⟨D,P,U,YJ⟩|⟨D,P,U⟩|⟨D,P,U,_⟩|⟨D,P⟩
   ·obtain ⟨l,d,YG,YF⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[B,YM,h.q.ha,YL,o,hg,hw,A,D]
   ·obtain ⟨l,d,YG⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[B,YM,h.q.ha,YL,o,hg,hw,A,D]
   ·obtain ⟨l,d,YG⟩:=uqj (extra) D (by decide)
    linarith only[E,B,YL,o,J,K,N,av,yn,ya,hg,m,hw,A,D,P,U]
   ·obtain ⟨l,d⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (57) with O|O
    ·rcases step53 i (0) with Q|Q
     ·linarith only[j,B,h.q.ha,YL,hg,A,la,D,O,Q]
     ·linarith only[E,I,B,o,J,K,ut,av,yn,ya,hg,m,A,la,D,P,Q]
    ·rcases h.cash67 with Q|⟨Q,YC⟩
     ·rcases h.ueM high with ⟨S,W⟩|S|⟨S,W,x,n⟩|⟨S,W,x,n⟩
      ·linarith only[Q,S]
      ·linarith only[E,I,C,V,M,J,K,ut,m,A,F,D,P,O,Q,S]
      ·linarith only[E,I,C,B,M,o,J,K,ut,hg,m,A,D,P,Q,W]
      ·linarith only[j,B,YM,YL,o,hg,hw,A,D,x]
     ·rcases h.uCases with S|⟨S,W,x,n,YK⟩
      ·linarith only[E,I,C,V,M,o,J,K,m,F,D,P,O,Q,S]
      ·linarith only[E,I,C,B,M,o,J,K,uv,hg,m,A,D,P,Q,x]
   ·obtain ⟨l,d,YG,YF⟩:=uql (extra) D (by decide)
    rcases h.cash67 with O|⟨O,f⟩
    ·rcases ubS h.q.hp (by decide) (51) with Q|Q
     ·linarith only[E,B,o,J,K,ut,yn,ya,hg,m,A,la,D,P,YJ,O,Q]
     ·linarith only[E,C,V,M,o,J,K,ut,m,F,D,P,YJ,O,Q]
    ·linarith only[E,C,B,M,o,J,K,av,yn,ya,hg,m,A,D,P,YJ,O]
   ·obtain ⟨l,d,YG⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (44) with O|O
    ·linarith only[E,I,B,o,J,K,N,av,yn,ya,hg,m,A,la,D,U,O]
    ·rcases step53 i (0) with Q|Q
     ·rcases step53 k (83) with S|S
      ·linarith only[C,B,YL,o,D,O,Q,S]
      ·rcases h.cash67 with YA|⟨YA,YB⟩
       ·rcases h.vCases with YD|⟨YD,YP,Ym,Yj,Yf,YT⟩
        ·linarith only[E,I,C,YL,M,J,K,ut,F,D,U,O,S,YA,YD]
        ·linarith only[E,I,YL,M,J,K,N,m,A,F,D,U,O,YD,YP,YT]
       ·linarith only[E,I,YL,M,o,J,av,m,A,F,D,U,O,S,YA,YB]
     ·linarith only[E,I,B,M,o,J,K,um,ut,m,F,D,U,O,Q]
   ·obtain ⟨l,d,YG,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨O,f⟩|⟨O,f,YH,YE⟩|⟨O,f,YH,YE⟩|⟨O,f,YH,YE,YR⟩|⟨O,f,YH,YE,YR⟩
    ·rcases h.cash67 with Q|⟨Q,YC⟩
     ·linarith only[O,Q]
     ·linarith only[E,C,V,M,J,av,m,A,R,lm,F,D,P,U,O,YC]
    ·rcases ubS h.q.hp (by decide) (42) with Q|Q
     ·rcases step53 p (373) with S|S
      ·linarith only[j,B,YM,A,F,D,f,YE,Q,S]
      ·linarith only[E,M,J,ut,yn,ya,m,A,R,F,D,P,U,O,f,Q,S]
     ·rcases step53 p (399) with S|S
      ·rcases h.ueM high with ⟨YA,YB⟩|YA|⟨YA,YB,YQ,YI⟩|⟨YA,YB,YQ,YI⟩
       ·linarith only[j,un,A,F,D,O,f,Q,S,YB]
       ·linarith only[E,B,M,J,ut,m,A,F,D,P,U,O,YE,Q,S,YA]
       ·rcases h.vCases with YD|⟨YD,YP,Ym,Yj,Yf,YT⟩
        ·rcases ubS h.q.hp (by decide) (43) with YO|YO
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YN|YN
          ·linarith only[ay,YB,YN]
          ·linarith only[E,M,J,ut,ya,m,A,F,D,P,U,O,f,YI,YD,YO,YN]
         ·linarith only[E,M,J,ut,m,A,F,D,P,U,O,f,S,YI,YD,YO]
        ·linarith only[YB,YP]
       ·linarith only[E,M,J,ut,m,A,F,D,P,U,O,f,YH,S,YB,YI]
      ·rcases h.ueM high with ⟨YA,YB⟩|YA|⟨YA,YB,YQ,YI⟩|⟨YA,YB,YQ,YI⟩
       ·linarith only[O,YA]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YD|YD
        ·linarith only[E,V,M,J,ut,m,A,F,D,P,U,O,f,Q,S,YA]
        ·linarith only[ya,YA,YD]
       ·linarith only[E,V,M,J,ut,m,A,F,D,P,U,O,f,YH,YB,YI]
       ·linarith only[E,V,M,J,ut,m,A,F,D,P,U,O,f,YH,YB,YI]
    ·rcases h.vCases with Q|⟨Q,YC,Yo,Yn,YV,YU⟩
     ·linarith only[E,j,M,J,ut,yn,ya,A,lm,F,D,P,U,O,f,YE,Q]
     ·linarith only[j,V,R,YH,Q,YC]
    ·linarith only[E,C,B,M,J,ut,m,A,lm,F,D,P,U,O,f,YE]
    ·linarith only[E,C,B,M,J,ut,m,A,lm,F,D,P,U,O,f,YE]
   ·obtain ⟨l,d⟩:=ued (extra) D (by decide)
    rcases se F D with ⟨O,f⟩|O
    ·simp only at f
     rcases h.vCases with Q|⟨Q,YC,Yo,Yn,YV,YU⟩
     ·rcases h.ubv high with ⟨S,W⟩|⟨S,W,x,n⟩|⟨S,W,x,n⟩|⟨S,W,x,n,YK⟩|⟨S,W,x,n,YK⟩
      ·linarith only[E,I,C,M,J,h.pay.floor,av,m,A,R,lm,F,D,f,Q,W]
      ·linarith only[E,I,C,B,M,J,ut,m,A,R,F,D,f,S,W,n]
      ·linarith only[E,I,j,M,J,ut,yn,ya,A,lm,F,D,f,Q,S,W,n]
      ·linarith only[E,I,C,B,M,J,ut,m,A,lm,F,D,f,S,W,n]
      ·linarith only[E,I,C,B,M,J,ut,m,A,lm,F,D,f,S,W,n]
     ·rcases h.ubv high with ⟨S,W⟩|⟨S,W,x,n⟩|⟨S,W,x,n⟩|⟨S,W,x,n,YK⟩|⟨S,W,x,n,YK⟩
      ·linarith only[YV,S]
      ·linarith only[E,I,V,M,J,N,m,A,R,F,D,f,Q,YC,YU,n]
      ·linarith only[j,V,R,Q,YC,x]
      ·linarith only[m,R,Q,YC,W]
      ·linarith only[m,R,Q,YC,W]
    ·rcases h.cash67 with Q|⟨Q,YC⟩
     ·rcases h.ubv high with ⟨S,W⟩|⟨S,W,x,n⟩|⟨S,W,x,n⟩|⟨S,W,x,n,YK⟩|⟨S,W,x,n,YK⟩
      ·linarith only[Q,S]
      ·linarith only[E,I,C,M,J,ut,yn,ya,m,A,R,F,P,O,Q,W,n]
      ·linarith only[E,I,V,M,J,ut,m,R,high.w5,lm,F,P,O,Q,W,n]
      ·linarith only[E,I,C,B,M,J,ut,m,A,lm,F,P,O,Q,W,n]
      ·linarith only[E,I,C,B,M,J,ut,m,A,lm,F,P,O,Q,W,n]
     ·linarith only[E,I,C,V,M,J,av,m,A,R,lm,F,P,O,Q,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 F with s|⟨s,YS⟩|s
   ·linarith only[I,C,B,M,o,J,K,N,av,yn,ya,m,A,F,g,y,s]
   ·linarith only[C,B,M,o,J,K,N,av,yn,ya,m,A,F,g,y,s,YS]
   ·rcases h.ubv high with ⟨l,d⟩|⟨l,d,YG,YF⟩|⟨l,d,YG,YF⟩|⟨l,d,YG,YF,Ys⟩|⟨l,d,YG,YF,Ys⟩
    ·linarith only[I,C,V,M,J,h.pay.floor,av,m,A,R,lm,F,g,y,s,d]
    ·rcases h.vCases with O|⟨O,f,YH,YE,YR,YW⟩
     ·linarith only[I,C,B,M,J,ut,m,A,R,F,g,y,s,l,d,YF]
     ·linarith only[I,V,M,J,N,m,A,R,F,g,y,s,YF,O,f,YW]
    ·rcases h.vCases with O|⟨O,f,YH,YE,YR,YW⟩
     ·linarith only[I,j,M,J,ut,yn,ya,A,lm,F,g,y,s,l,d,YF,O]
     ·linarith only[j,V,R,YG,O,f]
    ·linarith only[I,C,B,M,J,ut,m,A,lm,F,g,y,s,l,d,YF]
    ·linarith only[I,C,B,M,J,ut,m,A,lm,F,g,y,s,l,d,YF]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 F with s|⟨s,YS,Yx⟩|s
   ·linarith only[I,C,B,M,o,J,K,N,av,yn,ya,cm,m,A,F,y,s]
   ·linarith only[C,V,M,o,J,K,N,av,yn,ya,cm,m,lm,F,y,s,YS]
   ·linarith only[I,C,M,J,N,h.pay.floor,ut,av,cm,m,A,R,lm,F,y,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases ubV hb0 (by decide) (26) with s|s
   ·linarith only[I,C,B,M,o,J,K,N,av,yn,ya,m,A,R,F,g,y]
   ·linarith only[I,C,B,M,o,J,K,N,av,yn,ya,cm,m,A,R,y,s]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6037 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤T0 128 z d+C*z.mix):F6037 z:=by
 have h:=pay ⟨980846,500,-3078642,578344,1086724,-1664928,-402049,0,54103,3777691,17223,228205,-569761,5108,52277,0,40085⟩ (0) ⟨by decide,by decide,by decide,cast76xa213k0⟩
 dsimp only [F6037,holds,coords,R6037,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76db1009k0:JRulesB72 .d .psi 2048 ⟨36123717,6389896,-101494547,22350618,28396780,-50747259,-13772646,8846377,1873136,79106098,0,-7781472,-15060430,51014,1440583,0,1033135⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨re,l,um,j,uv,av,uk,ur,ue,f,ya,s,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.q.hv.2
  have F:=h.q.hv.1
  have G:=h.bi
  have I:=h.q.hL
  have J:=h.cz
  have M:=h.q.he.1
  have N:=h.pay.pole.1
  have V:=h.q.hr
  have g:=h.q.hi
  have YA:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,S,P,kz,YC,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,D,YI,R⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases uqn (mix) C (by omega) with ⟨o,n,YB,YG⟩|⟨o,n,YB,YG,YM⟩
   ·rcases h.vCases with Q|⟨Q,YF,YL,YK,YJ,YH⟩
    ·rcases h.ucJ with ⟨K,O⟩|⟨K,O⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩
     ·linarith only[lev,A,B,F,G,YA,J,l,f,m,S,P,C,D,R,K]
     ·rcases ubS h.q.hp (by omega) (0) with d|d
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by omega) (0) with YE|YE
       ·rcases step53 i (0) with x|x
        ·linarith only[lev,A,B,V,G,J,re,j,f,P,C,D,R,Q,K,x]
        ·rcases step53 k (-1) with YD|YD
         ·linarith only[lev,A,B,F,E,V,YA,J,N,uk,s,m,D,R,o,O,YD]
         ·linarith only[lev,A,B,E,G,J,N,f,m,S,C,D,R,d,x,YD]
       ·rcases step53 i (0) with x|x
        ·linarith only[lev,A,B,G,J,h.limit,re,j,ya,P,C,D,R,Q,K,YE,x]
        ·linarith only[lev,A,B,F,V,G,YA,J,N,m,S,C,D,R,YE,x]
      ·linarith only[lev,A,B,E,G,YA,J,j,s,m,C,D,R,Q,K,O,d]
     ·rcases ubS h.q.hp (by omega) (0) with d|d
      ·linarith only[lev,A,h.q.he.2,C,O,U,d]
      ·linarith only[lev,A,B,G,YA,J,j,s,m,az,C,D,R,Q,K,U,d]
     ·linarith only[lev,A,B,g,G,J,j,s,m,P,C,D,R,Q,K,O,U]
     ·linarith only[lev,A,B,h.q.he.2,G,J,j,s,m,P,C,D,R,Q,K,O,U]
     ·linarith only[lev,A,B,g,G,J,j,s,m,P,C,D,R,Q,K,O,U]
     ·linarith only[lev,A,B,h.q.he.2,G,J,j,s,m,P,C,D,R,Q,K,O,U]
    ·rcases h.neg hz with K|⟨K,O⟩
     ·linarith only[lev,A,B,E,G,J,N,f,m,S,P,kz,D,R,Q,YH]
     ·linarith only[lev,A,B,M,g,G,J,N,l,f,S,C,D,R,Q,K]
   ·linarith only[lev,A,B,F,G,YA,N,re,f,m,S,P,C,D,R,YG,lev]
  ·rcases uhz (mix) C (by omega) with ⟨o,n⟩|⟨o,n,YB⟩
   ·rcases h.noGPay with Q|⟨Q,YF⟩|Q
    ·linarith only[lev,A,M,F,E,h.b0,YA,az,hz.hw,C,lev,Q]
    ·linarith only[lev,A,B,I,M,F,G,J,f,s,m,S,P,az,C,D,lev,Q]
    ·rcases h.ucJ with ⟨K,O⟩|⟨K,O⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩
     ·linarith only[lev,A,B,I,M,F,E,G,J,f,s,S,P,az,C,D,lev,K]
     ·linarith only[lev,A,B,I,E,G,J,h.limit,l,j,uv,s,m,S,C,D,lev,O]
     ·linarith only[lev,A,B,I,F,E,V,G,J,l,j,f,S,P,C,D,lev]
     ·linarith only[lev,A,B,I,F,E,V,G,J,j,f,m,P,C,D,lev,K]
     ·linarith only[lev,A,B,I,F,E,V,G,J,j,f,m,P,C,D,lev,K]
     ·linarith only[lev,A,B,I,F,E,V,G,J,l,j,f,S,P,C,D,lev]
     ·linarith only[lev,A,B,I,M,F,E,G,J,l,j,f,S,P,C,D,lev]
   ·linarith only[lev,A,B,I,M,G,N,j,f,m,S,P,hz.hw,C,D,n,lev]
  ·obtain ⟨o,n⟩:=ugc (mix) C (by omega)
   rcases h.noGPay with Q|⟨Q,YF⟩|Q
   ·linarith only[lev,A,M,F,E,h.b0,YA,az,hz.hw,C,lev,Q]
   ·linarith only[lev,A,B,I,M,G,J,f,s,m,S,P,az,hz.hw,C,D,lev,Q]
   ·linarith only[lev,A,B,I,M,G,J,N,j,f,m,S,P,hz.hw,C,D,lev]
  ·obtain ⟨o,n⟩:=ugT (mix) C (by omega)
   rcases h.noGPay with Q|⟨Q,YF⟩|Q
   ·linarith only[lev,A,M,F,E,h.b0,YA,az,hz.hw,C,lev,Q]
   ·linarith only[lev,A,B,I,F,E,G,J,f,s,S,P,az,hz.hw,C,D,lev,Q]
   ·rcases h.ucJ with ⟨K,O⟩|⟨K,O⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩
    ·linarith only[lev,A,B,I,M,G,J,f,s,m,S,P,az,hz.hw,C,D,lev,K]
    ·linarith only[lev,A,B,I,M,G,J,h.limit,l,j,uv,s,m,S,C,D,lev,O]
    ·linarith only[lev,A,B,I,F,E,V,G,J,l,j,f,S,P,C,D,lev]
    ·linarith only[lev,A,B,I,F,E,V,G,J,j,f,m,P,C,D,lev,K]
    ·linarith only[lev,A,B,I,M,F,E,G,J,l,j,f,S,P,C,D,lev]
    ·linarith only[lev,A,B,I,F,E,V,G,J,l,j,f,S,P,C,D,lev]
    ·linarith only[lev,A,B,I,F,E,V,G,J,l,j,f,S,P,C,D,lev]
  ·rcases uqo (mix) C (by omega) with ⟨o,n,YB⟩|⟨o,n,YB⟩|⟨o,n⟩
   ·linarith only[lev,A,B,I,g,G,J,j,av,uk,f,s,m,kz,YC,C,D,lev]
   ·linarith only[lev,A,B,I,g,G,j,av,uk,f,s,m,kz,YC,C,D,n,lev]
   ·linarith only[lev,A,B,I,g,G,J,j,av,uk,f,s,m,kz,YC,D,o,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 V R hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,m,o,S,d,l,ue,U,g,f,n,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hv.2
  have F:=h.q.hL
  have M:=h.cz
  have N:=h.bi
  have P:=h.q.hi
  have Q:=h.q.hc
  have W:=h.so
  have s:=h.q.hv.1
  have x:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside V hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨C,D⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D,O⟩|⟨C,D⟩
  ·rcases ulh (ucN mix hp) C (by omega) with ⟨J,K⟩|⟨J,K,j⟩
   ·rcases hf with I|I
    ·linarith only[lev,A,Q,F,P,E,N,W,M,B,S,d,U,f,V,R,D,lev,I]
    ·linarith only[lev,A,Q,F,x,s,h.q.ha,N,W,M,B,S,U,V,R,C,D,lev,I]
   ·rcases hf with I|I
    ·linarith only[lev,A,Q,F,P,E,N,W,M,B,m,S,f,V,R,D,J,lev,I]
    ·linarith only[lev,A,Q,F,x,s,h.q.ha,N,W,M,B,S,U,V,R,C,D,lev,I]
  ·obtain ⟨J,K,j⟩:=uet (ucN mix hp) C (by omega)
   rcases hf with I|I
   ·linarith only[lev,A,Q,F,E,N,W,M,m,o,S,U,f,V,R,C,D,lev,I]
   ·linarith only[lev,A,Q,F,x,s,h.q.ha,N,W,M,B,S,U,V,R,C,D,lev,I]
  ·rcases umh (ucN mix hp) C (by omega) with ⟨J,K,j⟩|⟨J,K⟩
   ·linarith only[lev,A,P,E,N,W,M,B,m,S,f,n,R,gr,her,C,O,K,lev]
   ·linarith only[lev,A,F,P,E,N,M,B,m,S,f,n,R,hw,gr,her,O,J,lev]
  ·obtain ⟨J,K⟩:=uqh (ucN mix hp) C (by omega)
   linarith only[lev,A,F,P,E,N,M,B,o,U,n,R,hw,gr,her,C,O,lev]
  ·obtain ⟨J,K⟩:=uqi (ucN mix hp) C (by omega)
   linarith only[lev,A,F,P,E,N,M,B,o,U,n,R,hw,gr,her,C,D,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q N hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨l,un,um,W,m,P,uk,n,d,K,ya,j,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have F:=h.so
  have I:=h.cz
  have J:=h.bi
  have S:=h.q.hv.2
  have U:=h.q.hv.1
  have V:=h.q.he.1
  have x:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·rcases h.vCases with O|⟨O,s,YC,YB,YA,o⟩
     ·linarith only[lev,A,D,V,U,x,J,F,I,W,P,K,Q,N,hk,lmu,wx0,wx1,lev,C]
     ·linarith only[lev,A,D,h.q.hi,S,J,F,I,B,K,Q,N,hk,lmu,wx0,wx1,lev,C,s,o]
    ·linarith only[lev,A,D,S,J,F,I,W,m,P,K,j,Q,N,hk,lmu,wx0,wx1,lev,C]
   ·rcases nu with C|C
    ·rcases ubS h.q.hp (by omega) (921) with O|O
     ·linarith only[lev,A,D,U,x,J,F,I,B,P,K,Q,N,hk,wx0,wx1,wx3,lev,C,O]
     ·linarith only[lev,A,D,V,h.q.hi,J,F,I,B,W,P,K,N,hk,E,wx0,wx1,wx3,C,O]
    ·linarith only[lev,A,D,S,J,F,I,W,m,P,K,j,Q,N,hk,wx0,wx1,wx3,lev,C]
   ·rcases nu with C|C
    ·linarith only[lev,A,D,V,U,x,J,F,I,B,P,K,Q,N,hk,lmu,wx0,wx3,lev,C]
    ·linarith only[lev,A,D,S,J,F,I,W,m,P,K,j,Q,N,hk,lmu,wx0,wx3,lev,C]
   ·rcases nu with C|C
    ·linarith only[lev,A,D,h.q.hi,h.q.hr,J,F,I,B,P,n,d,K,N,hs,lmu,E,wx2,lev,C]
    ·linarith only[lev,A,D,J,F,I,B,l,W,n,K,N,hs,rv,E,wx0,wx2,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-2*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   rcases nu with f|f
   ·linarith only[lev,A,V,U,x,J,F,I,B,P,K,g,N,hk,hL,lmu,E,y71,lev,f]
   ·linarith only[lev,A,J,F,I,W,P,n,d,K,j,g,N,hs,rv,lmu,E,y71,lev,f]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,s,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have E:=h.pay.pole.1
  have F:=h.q.hc
  have J:=h.q.hv.1
  have K:=high.w2
  have M:=h.cz
  have O:=h.bi
  have P:=h.q.hL
  have Q:=h.q.he.1
  have U:=h.q.hi
  have g:=h.q.ha
  have l:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,o⟩|⟨D,o⟩|⟨D,o⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY D
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,I,N,YC⟩|⟨C,I,N⟩|⟨C,I,N⟩|⟨C,I⟩|⟨C,I,N,YC⟩|⟨C,I,N⟩|⟨C,I,N,_⟩|⟨C,I⟩
   ·obtain ⟨n,m,YB,YH⟩:=compatibleMain67x0 (extra) C (by omega)
    linarith only[lev,A,J,h.q.hv.2,g,h.b0,l,hg,hw,B,C,lev]
   ·obtain ⟨n,m,YB⟩:=compatibleMain67x1 (extra) C (by omega)
    linarith only[lev,A,J,h.q.hv.2,g,h.b0,l,hg,hw,B,C,lev]
   ·obtain ⟨n,m,YB⟩:=uqj (extra) C (by omega)
    linarith only[lev,A,F,J,l,M,E,d,av,s,hg,f,hw,B,la,C,I,N,lev]
   ·have ineq:=ex rfl rfl D C
    obtain ⟨n,m⟩:=uqk (extra) C (by omega)
    linarith only[lev,A,F,P,Q,J,g,O,l,M,E,av,s,hg,f,B,C,I,lev]
   ·obtain ⟨n,m,YB,YH⟩:=uql (extra) C (by omega)
    linarith only[lev,A,F,Q,J,g,O,l,M,E,av,s,hg,f,B,C,I,YC,lev]
   ·obtain ⟨n,m,YB⟩:=uqm (extra) C (by omega)
    linarith only[lev,A,F,P,Q,J,g,O,l,M,E,av,s,hg,f,B,C,N,lev]
   ·obtain ⟨n,m,YB,_⟩:=uiO (extra) C (by omega)
    rcases h.ubv high with ⟨W,S⟩|⟨W,S,x,YE⟩|⟨W,S,x,YE⟩|⟨W,S,x,YE,YG⟩|⟨W,S,x,YE,YG⟩
    ·linarith only[lev,A,F,U,O,M,uv,av,ay,f,B,K,lm,D,C,I,N,lev,W]
    ·rcases h.vCases with R|⟨R,V,j,YA,YD,YF⟩
     ·linarith only[lev,A,F,Q,J,O,M,d,s,f,B,K,D,C,I,N,lev,W,S]
     ·linarith only[lev,A,F,U,O,M,E,s,f,B,K,D,C,I,N,lev,R,V,YF]
    ·rcases h.vCases with R|⟨R,V,j,YA,YD,YF⟩
     ·linarith only[lev,A,F,h.q.he.2,g,O,M,d,s,B,lm,D,C,I,N,lev,W,S,R]
     ·linarith only[lev,A,h.q.he.2,U,K,x,R,V]
    ·linarith only[lev,A,F,U,O,M,d,ay,f,B,lm,D,C,I,N,lev,W,S,x]
    ·linarith only[lev,A,F,U,O,M,d,ay,f,B,lm,D,C,I,N,lev,W,S,x]
   ·obtain ⟨n,m⟩:=ued (extra) C (by omega)
    rcases se D C with ⟨W,S⟩|W
    ·simp only at S
     rcases h.ubv high with ⟨R,V⟩|⟨R,V,j,YA⟩|⟨R,V,j,YA⟩|⟨R,V,j,YA,YD⟩|⟨R,V,j,YA,YD⟩
     ·linarith only[lev,A,F,P,U,O,M,uv,av,ay,f,B,K,lm,D,C,S,lev,R]
     ·linarith only[lev,A,F,P,Q,J,O,M,d,s,f,B,K,D,C,S,lev,R,V]
     ·linarith only[lev,A,F,P,h.q.he.2,O,M,d,s,ay,B,K,lm,D,C,S,lev,R,V]
     ·linarith only[lev,A,F,P,U,O,M,d,ay,f,B,lm,D,C,S,lev,R,V,j]
     ·linarith only[lev,A,F,P,U,O,M,d,ay,f,B,lm,D,C,S,lev,R,V,j]
    ·linarith only[lev,A,F,P,U,O,M,d,av,s,ay,f,B,K,lm,D,I,W,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,P,Q,J,O,l,M,E,d,av,s,f,B,K,D,o,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,P,Q,J,O,l,M,E,d,av,s,cm,f,B,K,D,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,P,Q,O,l,M,E,un,av,s,f,B,K,lm,D,o,y,lev]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6055 (z:Site74) (J:ℚ) (b:J+4096≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 2048 d C E → 0≤d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6055 z:=by
 have h:=pay ⟨36123717,6389896,-101494547,22350618,28396780,-50747259,-13772646,8846377,1873136,79106098,0,-7781472,-15060430,51014,1440583,0,1033135⟩ (0) (0) ⟨by decide,by decide,by decide,jet76db1009k0⟩
 dsimp only [F6055,holds,coords,R6055,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt1043k0:MixRules62 .psi 256 ⟨322308464,293989247,-289994746,52937158,289652083,-30063857,-141427449,-63971700,44774549,299777497,0,153728982,-44774419,14394672,9034032,0,987588⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,um,j,uv,av,uk,d,ue,yn,f,l,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have C:=h.q.he.1
  have D:=h.q.hi
  have F:=h.limit
  have G:=h.pay.pole.1
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.bi
  have S:=h.q.hr
  have m:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,s,M,g,o,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,E,YB,Q⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩
  ·rcases uqn (mix) B (by decide) with ⟨W,U,x,YA⟩|⟨W,U,x,YA,YD⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
    ·rcases h.ucJ with ⟨O,N⟩|⟨O,N⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩
     ·linarith only[A,C,D,S,h.q.hs,K,J,d,M,o,E,Q,P,O]
     ·linarith only[A,C,D,S,h.q.hs,K,J,n,j,M,B,E,Q,P]
     ·linarith only[A,D,K,J,n,j,l,M,g,B,E,Q,P,N,R]
     ·linarith only[A,C,D,K,J,n,j,l,M,B,E,Q,P,N,R]
     ·linarith only[A,C,D,K,J,n,j,l,M,B,E,Q,P,N,R]
     ·linarith only[A,D,K,J,n,j,l,M,g,B,E,Q,P,N,R]
     ·linarith only[A,D,K,J,n,j,l,M,g,B,E,Q,P,N,R]
    ·rcases ubS h.q.hp (by decide) (0) with O|O
     ·linarith only[A,m,K,h.so,J,G,F,f,s,M,B,E,Q,P,O]
     ·linarith only[A,C,D,h.b0,h.so,J,G,F,j,f,M,B,E,Q,O]
   ·linarith only[A,C,D,h.q.hs,K,G,F,d,f,M,o,B,E,Q,YA]
  ·rcases uhz (mix) B (by decide) with ⟨W,U⟩|⟨W,U,x⟩
   ·rcases h.noGPay with P|⟨P,YC⟩|P
    ·linarith only[C,m,h.q.hv.2,h.b0,h.so,az,hz.hw,B,P]
    ·linarith only[A,I,C,D,S,K,J,F,d,f,M,hz.hw,B,E,P]
    ·rcases h.ucJ with ⟨O,N⟩|⟨O,N⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩
     ·linarith only[A,I,C,D,S,K,J,F,d,f,M,hz.hw,B,E,O]
     ·linarith only[A,I,D,K,J,F,n,j,uv,f,ez,s,B,E,N]
     ·linarith only[A,I,C,D,K,J,F,n,j,f,s,M,hz.hw,B,E]
     ·linarith only[A,I,C,D,m,S,K,J,F,n,j,f,M,B,E]
     ·linarith only[A,I,C,D,m,S,K,J,F,n,j,f,M,B,E]
     ·linarith only[A,I,C,D,K,J,F,n,j,f,s,M,hz.hw,B,E]
     ·linarith only[A,I,C,D,K,J,F,n,j,f,s,M,hz.hw,B,E]
   ·linarith only[A,I,C,D,S,K,G,F,d,f,M,hz.hw,B,E,U]
  ·obtain ⟨W,U⟩:=ugc (mix) B (by decide)
   linarith only[A,I,C,D,S,K,J,G,F,d,f,M,hz.hw,B,E]
  ·obtain ⟨W,U⟩:=ugT (mix) B (by decide)
   linarith only[A,I,C,D,S,K,J,G,F,d,f,M,hz.hw,B,E]
  ·rcases uqo (mix) B (by decide) with ⟨W,U,x⟩|⟨W,U,x⟩|⟨W,U⟩
   ·rcases ubS h.q.hp (by decide) (31) with P|P
    ·linarith only[m,ez,o,B,P]
    ·linarith only[A,I,D,K,h.so,J,G,F,n,uk,f,g,B,E,P]
   ·linarith only[A,I,D,h.b0,h.so,G,F,j,f,ez,g,o,B,E,U]
   ·linarith only[A,I,D,h.b0,h.so,J,G,F,j,f,ez,g,o,E,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 N S hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,n,o,R,j,W,s,m,x,f,O,l,P,g⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.limit
  have E:=h.q.hi
  have K:=h.q.he.1
  have M:=h.q.hL
  have Q:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨F,I⟩|⟨F,I,V⟩
   ·linarith only[M,K,E,h.b0,h.so,Q,A,D,R,O,P,N,S,gr,B,C]
   ·linarith only[M,K,E,h.b0,h.so,Q,A,D,R,O,P,N,S,gr,B,C]
  ·obtain ⟨F,I,V⟩:=uet (ucN mix hp) B (by decide)
   linarith only[M,K,E,h.b0,h.so,Q,A,D,R,O,P,N,S,gr,B,C]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨F,I,V⟩|⟨F,I⟩
   ·rcases hf with U|U
    ·linarith only[K,E,h.b0,h.so,Q,A,D,R,O,P,N,S,J,F,I,U]
    ·linarith only[K,E,h.q.hv.1,h.b0,h.so,Q,A,W,O,P,N,gr,J,F,I,U]
   ·linarith only[M,E,h.bi,Q,A,D,R,O,P,N,S,hw,gr,her,J,F]
  ·obtain ⟨F,I⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[M,E,h.bi,Q,A,D,R,O,P,N,S,hw,gr,her,B,J]
  ·obtain ⟨F,I⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[M,E,h.bi,Q,A,D,R,O,P,N,S,hw,gr,her,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev P N hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,n,d,U,x,V,o,f,g,s,K,ay,j,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have E:=h.q.hc
  have F:=h.limit
  have I:=h.q.hi
  have J:=h.cz
  have O:=h.bi
  have S:=h.so
  have W:=h.q.hr
  have m:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=W;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with D|D
  ·specialize eqn D
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 D
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·linarith only[E,B,m,h.q.ha,O,S,J,A,V,K,P,N,hs,hL,wx0,wx1,C]
    ·linarith only[E,B,I,O,S,J,A,F,U,K,P,N,hs,hL,wx0,wx1,C]
   ·rcases nu with C|C
    ·linarith only[E,B,m,h.q.ha,O,S,J,A,V,K,P,N,hs,wx0,wx1,wx3,C]
    ·linarith only[E,B,I,O,S,J,A,F,U,K,P,N,hs,wx0,wx1,wx3,C]
   ·rcases nu with C|C
    ·linarith only[E,B,m,h.q.ha,O,S,J,A,V,K,P,N,hs,wx0,wx1,wx3,C]
    ·linarith only[E,B,I,O,S,J,A,F,U,K,P,N,hs,wx0,wx1,wx3,C]
   ·linarith only[E,B,I,W,O,J,A,F,n,o,K,N,hs,D,wx0,wx2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[B,I,W,h.q.hs,h.b0,S,J,A,F,f,K,j,hk,lmu,D,y71,Q]
   ·linarith only[B,I,W,h.q.hs,O,J,A,F,f,K,j,N,hs,lmu,D,y71,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,av,uk,ur,ue,yn,W,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hv.1
  have E:=h.q.hc
  have F:=h.pay.pole.1
  have I:=h.q.hi
  have K:=h.q.hL
  have M:=h.cz
  have P:=high.w2
  have S:=h.bi
  have f:=h.so
  have x:=h.b0
  have YD:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have m:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with J|⟨J,d⟩|⟨J,d⟩|⟨J,d⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨B,N,O,YC⟩|⟨B,N,O⟩|⟨B,N,O⟩|⟨B,N⟩|⟨B,N,O,YC⟩|⟨B,N,O⟩|⟨B,N,O,_⟩|⟨B,N⟩
   ·obtain ⟨o,n,YB,YI⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[D,h.q.hv.2,YD,x,f,g,hw,A,B]
   ·obtain ⟨o,n,YB⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[D,h.q.hv.2,YD,x,f,g,hw,A,B]
   ·obtain ⟨o,n,YB⟩:=uqj (extra) B (by decide)
    linarith only[E,D,x,f,M,F,j,W,g,m,hw,A,la,B,N,O]
   ·obtain ⟨o,n⟩:=uqk (extra) B (by decide)
    linarith only[E,K,C,D,x,f,M,F,j,W,g,m,A,la,B,N]
   ·obtain ⟨o,n,YB,YI⟩:=uql (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (102) with R|R
    ·linarith only[E,D,YD,x,f,M,F,av,W,g,m,A,B,N,YC,R]
    ·linarith only[E,C,I,D,x,f,M,F,j,W,g,A,B,N,YC,R]
   ·obtain ⟨o,n,YB⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (89) with R|R
    ·linarith only[E,K,D,YD,x,f,M,F,av,W,g,m,A,B,O,R]
    ·rcases h.ueM high with ⟨Q,V⟩|Q|⟨Q,V,l,YA⟩|⟨Q,V,l,YA⟩
     ·linarith only[E,K,C,I,D,x,f,M,av,W,g,A,B,O,R,Q]
     ·linarith only[E,K,C,I,S,M,F,j,W,m,A,J,B,O,R,Q]
     ·linarith only[E,K,C,I,D,x,f,M,un,j,W,g,A,B,O,V]
     ·linarith only[E,K,h.q.he.2,I,D,x,f,M,un,j,W,g,A,B,O,l]
   ·obtain ⟨o,n,YB,_⟩:=uiO (extra) B (by decide)
    rcases h.ubv high with ⟨R,U⟩|⟨R,U,YF,YE⟩|⟨R,U,YF,YE⟩|⟨R,U,YF,YE,YH⟩|⟨R,U,YF,YE,YH⟩
    ·linarith only[E,C,I,S,M,av,W,m,A,P,s,J,B,N,O,R]
    ·rcases ubS h.q.hp (by decide) (85) with Q|Q
     ·linarith only[E,D,YD,S,M,un,j,W,g,A,P,s,B,N,O,Q]
     ·linarith only[E,C,I,S,M,un,j,W,m,A,J,B,N,O,U,Q]
    ·linarith only[E,I,S,M,un,j,W,m,P,high.w5,s,J,B,N,O,U]
    ·rcases ubS h.q.hp (by decide) (85) with Q|Q
     ·linarith only[D,h.q.hv.2,g,m,A,s,U,Q]
     ·linarith only[E,C,I,S,M,un,j,W,m,A,s,J,B,N,O,Q]
    ·linarith only[E,C,I,S,M,un,j,W,m,A,s,J,B,N,O,U]
   ·obtain ⟨o,n⟩:=ued (extra) B (by decide)
    rcases se J B with ⟨R,U⟩|R
    ·simp only at U
     rcases h.ubv high with ⟨Q,V⟩|⟨Q,V,l,YA⟩|⟨Q,V,l,YA⟩|⟨Q,V,l,YA,YG⟩|⟨Q,V,l,YA,YG⟩
     ·linarith only[E,K,C,I,S,M,av,W,m,A,P,s,J,B,U,Q]
     ·linarith only[E,K,C,I,D,S,M,un,j,W,A,P,J,B,U,V]
     ·linarith only[E,K,I,S,M,un,j,W,m,P,high.w5,s,J,B,U,V]
     ·linarith only[E,K,C,I,S,M,un,j,W,m,A,s,J,B,U,V]
     ·linarith only[E,K,C,I,S,M,un,j,W,m,A,s,J,B,U,V]
    ·linarith only[E,K,C,I,S,M,F,j,W,m,A,P,s,J,N,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[K,C,I,D,S,f,M,F,j,W,A,P,s,J,d,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[K,C,I,D,S,f,M,F,j,W,cm,A,P,s,J,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[K,C,I,D,S,f,M,F,j,W,cm,A,P,s,d,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6076 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F6076 z:=by
 have h:=pay ⟨322308464,293989247,-289994746,52937158,289652083,-30063857,-141427449,-63971700,44774549,299777497,0,153728982,-44774419,14394672,9034032,0,987588⟩ (0) ⟨by decide,by decide,by decide,cast76xt1043k0⟩
 dsimp only [F6076,holds,coords,R6076,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76e296k3:JRulesB72 .e .psi 256 ⟨100000500,97895237,-95070155,19994775,57198323,-77192957,-14599955,0,2355770,77449097,1409826,21299153,-31252133,110145,3017361,0,1788284⟩ 0 772061:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.limit
  have J:=h.bi
  have K:=h.q.hr
  have M:=h.cz
  have N:=h.q.he.1
  have O:=h.q.he.2
  have j:=h.pay.pos
  have s:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,m,P,kz,YD,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨E,G,YI,l⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩
  ·have V:0≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqn (mix) E (by decide) with ⟨YB,o,YG,YH⟩|⟨YB,o,YG,YH,YJ⟩
   ·rcases h.ucJ with ⟨U,d⟩|⟨U,d⟩|⟨U,d,YA,YC⟩|⟨U,d,YA,YC⟩|⟨U,d,YA,YC⟩|⟨U,d,YA,YC⟩|⟨U,d,YA,YC⟩
    ·linarith only[A,C,F,J,M,j,g,ue,m,P,YD,E,G,l,V,U]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·linarith only[A,C,F,B,J,M,j,g,n,m,P,kz,E,G,l,V]
     ·linarith only[A,C,F,B,J,M,j,I,g,n,ya,m,P,E,G,l,V,Q]
    ·linarith only[A,C,O,F,J,M,j,n,ez,P,E,G,l,V,U,d,YA]
    ·linarith only[A,C,O,F,J,M,j,n,ez,P,E,G,l,V,U,d,YA]
    ·linarith only[A,C,O,F,J,M,j,n,ez,P,E,G,l,V,U,d,YA]
    ·linarith only[A,C,O,F,B,J,M,n,P,E,G,l,V,U,d,YA,YC]
    ·linarith only[A,C,O,F,B,J,M,n,P,E,G,l,V,U,d,YA,YC]
   ·linarith only[A,C,F,J,j,h.pay.pole.1,g,ue,m,P,YD,E,G,l,YH,V]
  ·have V:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uhz (mix) E (by decide) with ⟨YB,o⟩|⟨YB,o,YG⟩
   ·rcases h.noGPay with U|⟨U,d⟩|U
    ·linarith only[A,N,B,s,h.b0,h.so,az,hz.hw,E,U]
    ·linarith only[A,C,D,N,B,s,K,J,M,h.pay.floor,yn,ya,m,P,E,G,V,d]
    ·rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩
     ·linarith only[A,C,D,N,B,s,J,M,av,yn,ya,m,P,E,G,V,U,W]
     ·linarith only[A,C,D,O,F,J,M,I,g,n,ez,m,E,G,V,U,W]
     ·rcases h.zero67 with S|S|S|⟨S,YF⟩|S|S|S
      ·linarith only[A,Q,S]
      ·linarith only[A,W,S]
      ·linarith only[A,C,D,N,F,B,K,J,M,I,n,P,E,G,V,Q,f]
      ·linarith only[A,C,D,F,B,K,J,M,I,g,n,m,P,E,G,V,YF]
      ·linarith only[A,C,D,N,F,B,K,J,M,n,P,E,G,V,Q,f,S]
      ·linarith only[A,C,D,F,B,K,J,M,I,re,n,P,E,G,V,Q,S]
      ·linarith only[A,C,D,F,B,K,J,M,I,re,n,P,E,G,V,Q,S]
     ·linarith only[A,C,D,O,F,B,J,M,I,g,n,m,P,E,G,V,f]
     ·linarith only[A,C,D,B,J,M,re,g,n,ue,yn,ya,P,E,G,V,x,f]
     ·rcases step53 p (1791) with S|S
      ·rcases h.zero67 with R|R|R|⟨R,YE⟩|R|R|R
       ·linarith only[A,Q,R]
       ·linarith only[A,W,R]
       ·linarith only[A,C,D,N,F,B,K,J,M,I,n,P,E,G,V,Q,R]
       ·linarith only[A,C,D,F,B,K,J,M,I,g,n,ue,P,E,G,V,YE]
       ·linarith only[A,C,D,N,F,B,K,J,M,n,P,E,G,V,Q,f,R]
       ·linarith only[A,C,D,F,B,K,J,M,I,g,n,ue,P,E,G,V,R]
       ·linarith only[A,C,D,F,B,K,J,M,I,g,n,ue,P,E,G,V,R]
      ·linarith only[A,C,D,F,B,K,J,M,g,n,m,P,E,G,V,S]
     ·rcases h.neg hz with S|⟨S,YF⟩
      ·rcases h.zero67 with R|R|R|⟨R,YE⟩|R|R|R
       ·linarith only[A,Q,R]
       ·linarith only[A,W,R]
       ·linarith only[A,C,D,N,F,B,K,J,M,I,n,P,E,G,V,Q,R]
       ·linarith only[A,C,D,F,B,K,J,M,I,g,n,ue,P,E,G,V,YE]
       ·linarith only[A,C,D,N,B,K,J,M,n,P,E,G,V,Q,f,S,R]
       ·linarith only[A,C,D,F,B,K,J,M,I,n,P,E,G,V,Q,S,R]
       ·linarith only[A,C,D,F,B,K,J,M,I,g,n,ue,P,E,G,V,R]
      ·rcases h.zero67 with R|R|R|⟨R,YE⟩|R|R|R
       ·linarith only[A,Q,R]
       ·linarith only[A,W,R]
       ·linarith only[A,C,D,N,F,K,J,M,I,g,n,m,E,G,V,S,R]
       ·linarith only[A,C,D,F,K,J,M,I,g,n,ue,m,E,G,V,S,YE]
       ·linarith only[A,C,D,N,F,K,J,M,g,n,yn,ya,m,E,G,V,S,R]
       ·linarith only[A,C,D,F,K,J,M,I,g,n,ue,m,E,G,V,S,R]
       ·linarith only[A,C,D,F,K,J,M,I,g,n,ue,m,E,G,V,S,R]
   ·rcases h.noGPay with U|⟨U,d⟩|U
    ·linarith only[A,N,B,s,h.b0,h.so,az,hz.hw,E,U]
    ·linarith only[A,C,D,N,B,s,K,J,h.pay.floor,yn,ya,m,P,E,G,o,V,d]
    ·rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩
     ·linarith only[A,C,D,N,B,s,J,av,yn,ya,m,P,E,G,o,V,U,W]
     ·linarith only[A,C,D,O,F,J,I,g,n,ez,m,E,G,o,V,U,W]
     ·linarith only[A,C,D,N,F,B,K,J,I,n,P,E,G,o,V,Q,f]
     ·linarith only[A,C,D,O,F,B,J,I,g,n,m,P,E,G,o,V,f]
     ·linarith only[A,C,D,B,J,re,g,n,ue,yn,ya,P,E,G,o,V,x,f]
     ·rcases h.zero67 with S|S|S|⟨S,YF⟩|S|S|S
      ·linarith only[A,Q,S]
      ·linarith only[A,W,S]
      ·linarith only[A,C,D,N,F,B,K,J,I,n,P,E,G,o,V,Q,S]
      ·linarith only[A,C,D,F,B,K,J,I,g,n,ue,P,E,G,o,V,YF]
      ·linarith only[A,C,D,N,F,B,K,J,n,P,E,G,o,V,Q,f,S]
      ·linarith only[A,C,D,F,B,K,J,I,g,n,ue,P,E,G,o,V,S]
      ·linarith only[A,C,D,F,B,K,J,I,g,n,ue,P,E,G,o,V,S]
     ·linarith only[A,C,D,O,F,J,I,g,n,ez,m,P,E,G,o,V,f]
  ·have V:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YB,o⟩:=ugc (mix) E (by decide)
   rcases h.noGPay with U|⟨U,d⟩|U
   ·linarith only[A,N,B,s,h.b0,h.so,az,hz.hw,E,U]
   ·linarith only[A,C,D,N,B,s,K,J,M,h.pay.floor,av,m,P,E,G,V,d]
   ·rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩
    ·linarith only[A,C,D,N,B,s,K,J,M,av,m,P,E,G,V,U,W]
    ·linarith only[A,C,D,O,F,J,M,I,g,n,ez,m,E,G,V,U,W]
    ·linarith only[A,C,D,N,F,B,K,J,M,I,n,P,E,G,V,Q,f]
    ·linarith only[A,C,D,O,F,B,J,M,I,g,n,m,P,E,G,V,f]
    ·linarith only[A,C,D,B,J,M,re,g,n,ue,yn,ya,P,E,G,V,x,f]
    ·linarith only[A,C,D,O,F,J,M,I,g,n,ez,m,E,G,V,U,f]
    ·linarith only[A,C,D,O,F,J,M,I,g,n,ez,m,P,E,G,V,f]
  ·have V:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YB,o⟩:=ugT (mix) E (by decide)
   rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (383) with U|U
   ·linarith only[A,C,D,N,B,J,M,h.pay.pole.1,n,rb,ez,m,P,E,G,V]
   ·linarith only[A,C,D,O,B,J,M,h.pay.floor,I,um,n,ya,ez,P,E,G,V,U]
  ·have V:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqo (mix) E (by decide) with ⟨YB,o,YG⟩|⟨YB,o,YG⟩|⟨YB,o⟩
   ·linarith only[A,C,D,O,F,J,M,j,n,uk,ez,kz,YD,E,G,V]
   ·linarith only[A,C,D,O,F,J,j,n,uk,ez,kz,YD,E,G,o,V]
   ·linarith only[A,C,D,O,F,J,M,j,n,uk,ez,kz,YD,G,YB,V]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 s o hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,l,m,uk,ur,ue,d,g,ay,j,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.pay.pos
  have E:=h.q.hL
  have I:=h.q.hi
  have K:=h.cz
  have M:=h.q.he.1
  have N:=h.q.hv.2
  have P:=h.so
  have Q:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside s hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have O:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,F⟩|⟨C,F⟩|⟨C,F,n⟩|⟨C,F,n⟩|⟨C,F⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨R,W⟩|⟨R,W,YA⟩
   ·rcases hf with J|J
    ·rcases ubV hb0 (by decide) (-49) with V|V
     ·linarith only[A,E,N,h.q.hK,h.bi,K,B,h.pay.floor,f,l,m,j,o,lf,F,O,J,V]
     ·rcases ubS h.q.hp (by decide) (255) with U|U
      ·linarith only[A,E,h.q.he.2,N,h.q.hK,h.bi,K,B,h.pay.floor,f,m,j,s,F,O,J,V,U]
      ·linarith only[A,E,I,h.q.hK,h.bi,K,B,h.pay.floor,un,l,m,j,o,F,O,J,V,U]
    ·linarith only[A,E,M,I,Q,P,K,D,B,f,m,d,g,j,s,C,F,O,J]
   ·rcases hf with J|J
    ·linarith only[A,E,I,Q,P,K,D,B,un,l,j,s,o,F,R,O,J]
    ·linarith only[A,E,M,I,Q,P,K,D,B,f,m,d,g,j,s,C,F,O,J]
  ·obtain ⟨R,W,YA⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with J|J
   ·linarith only[A,E,I,Q,P,K,D,B,un,l,j,s,o,C,F,O,J]
   ·rcases h.far1 s more C with V|V
    ·rcases ubS h.q.hp (by decide) (140) with U|U
     ·linarith only[A,E,h.q.he.2,h.q.hv.1,Q,P,K,D,f,m,d,g,j,s,C,F,O,J,U]
     ·rcases h.bucket s with S|⟨S,x⟩|⟨S,x⟩|⟨S,x⟩
      ·linarith only[A,h.q.hc,E,M,I,Q,P,K,D,f,m,o,C,F,O,J,U,S]
      ·linarith only[A,E,M,I,Q,P,K,D,B,f,m,d,g,C,F,O,J,S,x]
      ·linarith only[A,E,M,I,Q,P,K,D,B,f,m,d,g,j,C,F,O,J,S]
      ·linarith only[A,E,M,I,Q,P,K,D,B,f,m,d,g,C,F,O,J,S,x]
    ·linarith only[A,E,M,I,Q,P,K,D,B,f,m,d,g,j,C,F,O,J,V]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨R,W,YA⟩|⟨R,W⟩
   ·linarith only[A,I,N,Q,P,K,D,f,l,j,o,gr,her,C,n,W,O]
   ·linarith only[A,E,I,N,h.bi,K,B,h.pay.floor,f,m,j,o,hw,gr,her,n,R,O]
  ·obtain ⟨R,W⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,E,I,N,h.bi,K,B,h.pay.floor,f,m,j,o,hw,gr,her,C,n,O]
  ·obtain ⟨R,W⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,E,I,N,h.bi,K,B,h.pay.floor,f,m,j,o,hw,gr,her,C,F,O]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q m hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,g,S,f,U,x,s,l,V,W,ay,n,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.hi
  have J:=h.q.he.1
  have K:=h.q.hc
  have N:=h.cz
  have o:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step Q with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 I
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩
   ·rcases nu with E|E
    ·linarith only[A,K,J,F,o,N,C,B,S,U,V,W,Q,hk,hs,hL,wx0,wx1,O,E]
    ·linarith only[A,K,F,o,N,C,B,j,f,Q,m,hk,hs,hL,wx0,wx1,O,E]
   ·rcases nu with E|E
    ·linarith only[A,K,J,F,o,N,C,B,S,U,V,W,Q,hk,hs,wx0,wx1,wx3,O,E]
    ·linarith only[A,K,F,h.b0,h.so,N,C,B,j,f,Q,m,hk,wx0,wx1,wx3,O,E]
   ·rcases nu with E|E
    ·linarith only[A,K,J,F,o,N,C,B,S,U,V,W,Q,hk,hs,wx0,wx1,wx3,O,E]
    ·linarith only[A,K,F,h.b0,h.so,N,C,B,j,f,Q,m,hk,wx0,wx1,wx3,O,E]
   ·rcases nu with E|E
    ·linarith only[A,K,J,F,h.q.hr,h.b0,h.so,N,C,B,U,s,hk,rv,lmu,I,wx2,O,E]
    ·linarith only[A,K,J,F,h.q.hr,h.q.hs,o,N,C,S,s,hk,rv,I,wx0,wx2,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have O:=rest3 (by omega)
   norm_num[urn,eSpec] at O
   rcases nu with P|P
   ·linarith only[A,J,F,h.q.hv.1,h.b0,h.so,N,C,B,U,V,W,n,hk,hL,lmu,I,y71,O,P]
   ·rcases uca nuq with E|⟨E,d⟩
    ·linarith only[A,F,o,N,C,B,j,f,n,m,hk,hs,lmu,I,y71,O,P,E]
    ·linarith only[A,J,F,h.q.hs,h.b0,h.so,N,C,S,x,n,hk,rv,I,y71,O,P,E]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hv.1
  have E:=h.q.hi
  have F:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.he.1
  have M:=h.cz
  have N:=h.pay.pos
  have P:=high.w2
  have U:=h.bi
  have f:=h.q.he.2
  have j:=h.b0
  have m:=h.so
  have YE:=h.pay.pole.1
  have YI:=h.q.ha
  have YM:=h.q.hv.2
  have YQ:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YA⟩|⟨I,YA⟩|⟨I,YA⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨C,Q,R,YL⟩|⟨C,Q,R⟩|⟨C,Q,R⟩|⟨C,Q⟩|⟨C,Q,R,YL⟩|⟨C,Q,R⟩|⟨C,Q,R,_⟩|⟨C,Q⟩
   ·have W:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,l,YH,YG⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,D,YM,YI,j,m,hg,hw,B,C]
   ·have W:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,l,YH⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,D,YM,YI,j,m,hg,hw,B,C]
   ·have W:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,l,YH⟩:=uqj (extra) C (by decide)
    linarith only[A,F,D,j,m,M,N,o,av,yn,ya,hg,ie,hw,B,C,Q,R,W]
   ·have W:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,l⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (115) with S|S
    ·rcases step53 e (0) with O|O
     ·linarith only[A,D,YI,j,m,hg,ie,B,C,S,O]
     ·rcases ubS h.q.hp (by decide) (114) with V|V
      ·linarith only[A,f,D,YM,YI,j,m,hg,B,C,V]
      ·rcases h.vCases with d|⟨d,YT,Yn,YS,Ym,Yj⟩
       ·linarith only[A,F,J,E,j,M,N,o,av,hg,B,la,C,Q,W,O,V,d]
       ·linarith only[A,f,hg,B,C,S,YT,YS]
    ·linarith only[A,F,J,K,E,j,m,M,N,o,av,ie,B,I,C,Q,W,S]
   ·have W:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,l,YH,YG⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (102) with S|S
    ·linarith only[A,F,D,j,m,M,N,o,av,yn,ya,hg,B,la,C,Q,YL,W,S]
    ·linarith only[A,F,K,E,j,m,M,N,o,av,ie,B,I,C,Q,YL,W,S]
   ·have W:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,l,YH⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (89) with S|S
    ·rcases step53 i (0) with O|O
     ·linarith only[A,f,D,YI,j,hg,B,la,C,S,O]
     ·rcases ubS h.q.hp (by decide) (88) with V|V
      ·linarith only[A,f,D,YM,YI,j,m,hg,B,C,V]
      ·linarith only[A,F,J,D,j,m,M,N,o,av,ie,B,I,C,R,W,O,V]
    ·rcases h.ueM high with ⟨O,n⟩|O|⟨O,n,YC,g⟩|⟨O,n,YC,g⟩
     ·linarith only[A,F,J,K,E,j,m,M,N,av,ie,B,I,C,R,W,S,O]
     ·rcases ubS h.q.hp (by decide) (90) with V|V
      ·rcases step53 e (0) with d|d
       ·linarith only[A,F,J,E,D,U,M,N,o,av,ie,B,I,C,R,W,S,O]
       ·linarith only[A,F,J,E,U,M,N,un,o,av,B,I,C,R,W,S,O,d]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with d|d
       ·linarith only[A,F,J,K,E,U,M,h.pay.floor,o,av,ie,B,I,C,R,W,O,V]
       ·linarith only[A,ya,O,d]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·linarith only[A,ay,n,V]
      ·rcases ubS h.q.hp (by decide) (90) with d|d
       ·rcases step53 e (0) with YR|YR
        ·linarith only[A,D,j,m,hg,ie,B,C,n,d,YR]
        ·linarith only[A,F,J,f,E,j,m,M,N,o,ya,hg,B,C,R,W,O,V,d]
       ·linarith only[A,F,J,E,D,j,m,M,N,o,ie,I,C,R,W,O,d]
     ·linarith only[A,F,J,f,E,D,j,m,M,h.pay.floor,o,hg,B,C,R,W,O,YC]
   ·have W:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,l,YH,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨S,s⟩|⟨S,s,YF,YD⟩|⟨S,s,YF,YD⟩|⟨S,s,YF,YD,YW⟩|⟨S,s,YF,YD,YW⟩
    ·linarith only[A,F,E,U,M,h.pay.floor,uv,av,ie,B,P,lm,I,C,Q,R,W,s]
    ·rcases ubS h.q.hp (by decide) (85) with O|O
     ·rcases step53 p (834) with V|V
      ·rcases step53 i (0) with d|d
       ·linarith only[A,D,YI,C,YF,YD,O,V,d]
       ·linarith only[A,F,f,D,U,M,o,B,P,I,C,Q,R,W,S,s,YD,d]
      ·linarith only[A,F,U,M,un,o,av,hg,B,P,lm,C,Q,R,W,YF,O,V]
     ·rcases h.ueM high with ⟨V,YK⟩|V|⟨V,YK,YN,YJ⟩|⟨V,YK,YN,YJ⟩
      ·linarith only[A,S,V]
      ·linarith only[A,F,K,E,U,M,o,ie,B,I,C,Q,R,W,S,YD,O,V]
      ·linarith only[A,F,E,U,M,o,ie,B,I,C,Q,R,W,S,s,YF,O,YJ]
      ·linarith only[A,F,E,U,M,o,ie,B,I,C,Q,R,W,S,s,YF,O,YJ]
    ·rcases ubS h.q.hp (by decide) (85) with O|O
     ·rcases h.vCases with V|⟨V,YK,YN,YJ,YV,YU⟩
      ·linarith only[A,F,E,U,M,o,yn,ya,B,lm,I,C,Q,R,W,S,YD,O,V]
      ·linarith only[A,f,hg,B,P,YF,O,V]
     ·rcases h.vCases with V|⟨V,YK,YN,YJ,YV,YU⟩
      ·linarith only[A,F,E,U,M,o,B,YQ,I,C,Q,R,W,S,s,YD,O,V]
      ·linarith only[A,E,B,P,I,YF,O,V,YK]
    ·linarith only[A,F,K,D,U,M,o,ie,B,lm,I,C,Q,R,W,S,s,YD]
    ·linarith only[A,F,K,D,U,M,o,ie,B,lm,I,C,Q,R,W,S,s,YD]
   ·have W:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YB,l⟩:=ued (extra) C (by decide)
    rcases se I C with ⟨S,s⟩|S
    ·simp only at s
     rcases h.ubv high with ⟨O,n⟩|⟨O,n,YC,g⟩|⟨O,n,YC,g⟩|⟨O,n,YC,g,YO⟩|⟨O,n,YC,g,YO⟩
     ·linarith only[A,F,J,E,U,M,h.pay.floor,uv,av,ie,B,P,lm,I,C,s,W,n]
     ·linarith only[A,F,J,E,D,U,M,o,B,P,lm,I,C,s,W,O,n,g]
     ·linarith only[A,F,J,f,E,U,M,un,o,uv,B,P,YQ,I,C,s,W,g]
     ·linarith only[A,F,J,K,D,U,M,o,ie,B,lm,I,C,s,W,O,n,g]
     ·linarith only[A,F,J,K,D,U,M,o,ie,B,lm,I,C,s,W,O,n,g]
    ·rcases h.ubv high with ⟨O,n⟩|⟨O,n,YC,g⟩|⟨O,n,YC,g⟩|⟨O,n,YC,g,YO⟩|⟨O,n,YC,g,YO⟩
     ·linarith only[A,F,J,E,U,M,h.pay.floor,uv,av,ie,B,P,lm,I,Q,S,W,n]
     ·linarith only[A,F,J,E,D,U,M,o,B,P,lm,I,Q,S,W,O,n,g]
     ·linarith only[A,F,J,f,E,U,M,un,o,uv,B,P,YQ,I,Q,S,W,g]
     ·linarith only[A,F,J,K,D,U,M,o,ie,B,lm,I,Q,S,W,O,n,g]
     ·linarith only[A,F,J,K,D,U,M,o,ie,B,lm,I,Q,S,W,O,n,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   rcases hb2 I with x|⟨x,YP⟩|x
   ·linarith only[A,J,K,E,j,m,M,N,YE,o,av,yn,ya,B,I,YA,y,W,x]
   ·linarith only[A,K,E,j,m,M,N,YE,o,av,yn,ya,B,I,YA,y,W,x,YP]
   ·rcases h.ubv high with ⟨YB,l⟩|⟨YB,l,YH,YG⟩|⟨YB,l,YH,YG⟩|⟨YB,l,YH,YG,Yf⟩|⟨YB,l,YH,YG,Yf⟩
    ·linarith only[A,J,E,U,M,h.pay.floor,uv,av,ie,B,P,lm,I,YA,y,W,x,l]
    ·linarith only[A,J,E,D,U,M,o,B,P,lm,I,YA,y,W,x,YB,l,YG]
    ·linarith only[A,J,f,E,U,M,un,o,uv,B,P,YQ,I,YA,y,W,x,YG]
    ·linarith only[A,J,K,D,U,M,o,ie,B,lm,I,YA,y,W,x,YB,l,YG]
    ·linarith only[A,J,K,D,U,M,o,ie,B,lm,I,YA,y,W,x,YB,l,YG]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   rcases hb3 I with x|⟨x,YP,Yo⟩|x
   ·linarith only[A,J,K,E,j,m,M,N,YE,o,av,yn,ya,cm,B,I,y,W,x]
   ·linarith only[A,K,E,j,m,M,N,o,av,yn,ya,cm,P,lm,I,y,W,x,YP]
   ·linarith only[A,J,K,E,D,U,M,h.pay.floor,o,av,cm,B,P,lm,I,y,W,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   rcases ubV hb0 (by decide) (26) with x|x
   ·linarith only[A,J,K,E,D,j,m,M,N,o,av,yn,ya,B,P,I,YA,y,W]
   ·linarith only[A,J,K,E,D,j,m,M,N,YE,av,yn,ya,cm,B,P,y,W,x]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6088 (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6088 z:=by
 have h:=pay ⟨100000500,97895237,-95070155,19994775,57198323,-77192957,-14599955,0,2355770,77449097,1409826,21299153,-31252133,110145,3017361,0,1788284⟩ (0) (772061) ⟨by decide,by decide,by decide,jet76e296k3⟩
 dsimp only [F6088,holds,coords,R6088,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (3088244:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa27k16:Rules53 .a 512 ⟨61026966,61026966,-71451515,18671394,46712357,-65383611,4573101,0,40671162,145185630,1409826,25642698,-43941849,13557053,2512337,0,2259507⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.cz
  have J:=h.limit
  have K:=h.q.hr
  have M:=h.pay.pos
  have N:=h.pay.pole.1
  have R:=h.q.hi
  have W:=h.q.he.1
  have n:=h.q.he.2
  have g:=h.so
  have l:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,P,O,kz,d,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨C,D,U,S⟩|⟨C,D,U,S,YC⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D,U⟩|⟨C,D⟩
  ·rcases ubS h.q.hp (by decide) (8) with m|m
   ·rcases ubS h.q.hp (by decide) (3) with Q|Q
    ·rcases ubS h.q.hp (by decide) (1) with G|G
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YB|YB
      ·linarith only[A,R,I,M,N,o,ue,P,O,d,C,D,S]
      ·linarith only[A,R,I,M,N,J,o,ue,ya,P,O,C,D,S,YB]
     ·linarith only[A,R,l,g,I,M,N,V,uv,s,C,D,S,G]
    ·linarith only[A,R,F,l,g,I,M,V,uv,s,C,D,S,Q]
   ·linarith only[A,R,F,l,g,I,h.pay.floor,V,uv,s,az,C,D,S,m]
  ·linarith only[A,R,l,g,M,N,o,ue,P,O,C,D,S,YC]
  ·rcases h.noGPay with m|⟨m,YD⟩|m
   ·linarith only[W,B,F,l,g,az,hz.hw,C,m]
   ·linarith only[A,E,W,B,F,K,I,P,O,az,C,D,m,YD]
   ·rcases h.ucJ with ⟨Q,f⟩|⟨Q,f⟩|⟨Q,f,x,j⟩|⟨Q,f,x,j⟩|⟨Q,f,x,j⟩|⟨Q,f,x,j⟩|⟨Q,f,x,j⟩
    ·linarith only[A,E,B,K,I,av,s,P,O,hz.hw,C,D,Q,f]
    ·linarith only[A,E,n,B,I,J,o,V,s,P,C,D,m,f]
    ·linarith only[A,E,B,F,K,I,J,o,V,P,O,C,D,j]
    ·linarith only[A,E,n,R,B,I,J,o,V,P,O,C,D,j]
    ·linarith only[A,E,B,K,I,re,V,s,O,C,D,Q,x,j]
    ·rcases h.zero67 with G|G|G|⟨G,YA⟩|G|G|G
     ·linarith only[Q,G]
     ·linarith only[f,G]
     ·linarith only[A,E,W,B,F,K,I,J,V,O,C,D,Q,G]
     ·linarith only[A,E,B,F,K,I,J,o,V,P,O,C,D,YA]
     ·linarith only[A,E,B,K,I,o,V,s,P,O,C,D,j,G]
     ·linarith only[A,E,B,F,K,I,J,o,V,P,O,C,D,G]
     ·linarith only[A,E,B,F,K,I,J,o,V,P,O,C,D,G]
    ·rcases h.zero67 with G|G|G|⟨G,YA⟩|G|G|G
     ·linarith only[Q,G]
     ·linarith only[f,G]
     ·linarith only[A,E,W,B,F,K,I,J,V,O,C,D,Q,G]
     ·linarith only[A,E,B,F,K,I,J,o,V,P,O,C,D,YA]
     ·linarith only[A,E,B,K,I,re,V,s,O,C,D,Q,j,G]
     ·linarith only[A,E,B,F,K,I,J,o,V,P,O,C,D,G]
     ·linarith only[A,E,B,F,K,I,J,o,V,P,O,C,D,G]
  ·linarith only[A,E,W,B,F,N,V,rb,P,O,C,D,U]
  ·linarith only[A,E,W,B,F,I,N,V,rb,P,O,C,D]
  ·linarith only[A,E,n,R,l,g,I,M,V,uk,s,d,C,U]
  ·linarith only[A,E,n,R,l,g,M,V,uk,s,d,C,D,U]
  ·linarith only[A,E,n,R,l,g,I,M,V,uk,s,d,C,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K P hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,j,W,N,V,Q,m,f,n,R,S,x,O,s⟩:=h.basics
  have C:=h.q.he.1
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.pay.pole.1
  have M:=h.q.hL
  have U:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·linarith only[M,C,I,h.q.hK,U,D,h.pay.floor,N,Q,R,S,O,K,P,A,E]
   ·linarith only[M,C,I,h.b0,h.so,U,D,J,N,Q,R,S,O,K,B,A,E]
  ·rcases hf with E|E
   ·linarith only[M,C,I,h.b0,h.so,U,D,W,N,O,K,P,B,F,E]
   ·linarith only[M,C,I,h.b0,h.so,U,D,J,N,Q,R,S,O,K,A,F,E]
  ·linarith only[C,I,h.b0,h.so,U,D,N,V,O,K,P,gr,B,A,F]
  ·linarith only[M,C,I,U,J,h.pay.floor,N,Q,O,K,P,hw,gr,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U S hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,m,V,g,W,uk,o,x,f,j,ay,n,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have J:=h.q.hc
  have N:=h.cz
  have O:=h.so
  have P:=h.b0
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,K⟩|⟨F,K,R,Q⟩|⟨F,K,R,Q⟩|⟨F,K,R⟩
   ·rcases nu with D|D
    ·linarith only[J,B,E,s,P,O,N,A,C,W,f,j,U,hs,hL,F,K,D]
    ·linarith only[J,B,E,P,O,N,A,m,V,U,S,hk,hL,F,K,D]
   ·rcases nu with D|D
    ·linarith only[J,B,E,s,P,O,N,A,C,W,f,j,U,hs,F,K,Q,D]
    ·linarith only[J,B,E,P,O,N,A,m,V,U,S,hk,F,K,Q,D]
   ·rcases nu with D|D
    ·linarith only[J,B,E,s,P,O,N,A,C,W,f,j,U,hs,F,K,Q,D]
    ·linarith only[J,B,E,P,O,N,A,m,V,U,S,hk,F,K,Q,D]
   ·rcases nu with D|D
    ·linarith only[J,B,E,h.q.hr,P,O,N,A,C,W,o,S,hk,lmu,I,R,D]
    ·linarith only[J,B,E,h.q.hr,P,O,N,A,C,o,S,hk,I,F,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[B,E,h.q.hs,P,O,N,A,C,W,f,j,n,hs,rv,lmu,I,y,F]
   ·rcases uca nuq with D|⟨D,d⟩
    ·linarith only[B,E,P,O,N,A,m,V,n,S,hk,lmu,I,y,F,D]
    ·linarith only[B,E,N,A,C,V,x,n,S,hk,hs,I,y,F,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,d,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have I:=h.q.hc
  have J:=h.pay.pos
  have M:=h.q.hL
  have N:=h.cz
  have Q:=h.q.hi
  have R:=high.w2
  have U:=h.b0
  have W:=h.so
  have YB:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,f⟩|⟨F,f⟩|⟨F,f⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,K,O,YA⟩|⟨D,K,O⟩|⟨D,K,O⟩|⟨D,K⟩|⟨D,K,O,YA⟩|⟨D,K,O⟩|⟨D,K,O,_⟩|⟨D,K⟩
   ·linarith only[B,h.q.hv.2,YB,U,W,hg,hw,A,D]
   ·linarith only[B,h.q.hv.2,YB,U,W,hg,hw,A,D]
   ·linarith only[I,B,U,W,N,J,E,d,yn,ya,hg,n,hw,A,D,K,O]
   ·linarith only[I,M,C,Q,B,U,W,N,J,E,d,yn,ya,hg,A,D,K]
   ·linarith only[I,C,Q,B,U,W,N,J,E,d,yn,ya,hg,A,D,K,YA]
   ·rcases ubS h.q.hp (by decide) (179) with S|S
    ·rcases step53 e (0) with P|P
     ·linarith only[B,YB,U,W,hg,n,A,D,S,P]
     ·rcases ubS h.q.hp (by decide) (178) with s|s
      ·linarith only[h.q.he.2,B,h.q.hv.2,YB,U,W,hg,A,D,s]
      ·linarith only[I,M,Q,U,N,J,un,o,d,hg,A,la,D,O,P,s]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[I,M,C,Q,N,J,o,d,ay,n,A,F,D,O,S,P]
     ·rcases step53 k (333) with s|s
      ·linarith only[I,M,B,U,W,N,J,um,o,n,F,D,O,S,s]
      ·rcases step53 e (0) with YE|YE
       ·linarith only[I,M,Q,B,N,J,o,d,n,A,F,D,O,S,s]
       ·linarith only[I,M,Q,U,W,N,J,E,un,uv,F,D,O,S,YE]
   ·rcases h.ubv high with ⟨S,V⟩|⟨S,V,YD,m⟩|⟨S,V,YD,m⟩|⟨S,V,YD,m,YG⟩|⟨S,V,YD,m,YG⟩
    ·linarith only[I,C,B,N,d,n,A,R,g,F,D,K,O,S,V]
    ·rcases ubS h.q.hp (by decide) (170) with P|P
     ·linarith only[I,B,N,o,yn,ya,n,A,R,F,D,K,O,S,m,P]
     ·linarith only[I,C,Q,N,o,n,A,F,D,K,O,S,V,m,P]
    ·rcases ubS h.q.hp (by decide) (170) with P|P
     ·linarith only[h.q.he.2,YB,hg,A,R,g,V,P]
     ·linarith only[I,Q,N,o,A,R,high.w5,g,F,D,K,O,S,V,m]
    ·linarith only[I,C,B,N,o,n,A,g,F,D,K,O,S,V,m]
    ·linarith only[I,C,B,N,o,n,A,g,F,D,K,O,S,V,m]
   ·rcases se F D with ⟨S,V⟩|S
    ·simp only at V
     rcases h.ubv high with ⟨P,j⟩|⟨P,j,YC,x⟩|⟨P,j,YC,x⟩|⟨P,j,YC,x,YF⟩|⟨P,j,YC,x,YF⟩
     ·linarith only[I,M,C,B,N,d,n,A,R,g,F,D,K,P,j]
     ·linarith only[I,M,C,B,N,o,yn,ya,n,A,R,F,D,K,P,x]
     ·linarith only[I,M,Q,N,o,A,R,high.w5,g,F,D,K,P,j,x]
     ·linarith only[I,M,C,B,N,o,n,A,g,F,D,K,P,j,x]
     ·linarith only[I,M,C,B,N,o,n,A,g,F,D,K,P,j,x]
    ·linarith only[I,M,C,B,N,E,h.pay.floor,o,d,n,R,g,F,K,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 F with l|⟨l,YH⟩|l
   ·linarith only[M,C,Q,B,U,W,N,J,E,d,yn,ya,A,F,f,y,l]
   ·linarith only[C,Q,B,U,W,N,J,E,d,yn,ya,A,F,f,y,l,YH]
   ·linarith only[M,C,B,N,E,h.pay.floor,o,d,n,R,g,F,f,y,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,C,Q,U,W,N,J,E,d,yn,ya,cm,A,R,g,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,C,Q,U,N,J,E,un,d,A,R,g,la,F,f,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6106 (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F6106 z:=by
 have h:=pay ⟨61026966,61026966,-71451515,18671394,46712357,-65383611,4573101,0,40671162,145185630,1409826,25642698,-43941849,13557053,2512337,0,2259507⟩ ⟨by decide,by decide,by decide,cast76xa27k16⟩
 dsimp only [F6106,holds,coords,R6106,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb148k8:Rules53 .f 32 ⟨15759446,9995871,-15797831,3722514,7102572,-10824945,-1250414,0,3036197,14713406,183355,2926048,-5266866,0,410827,40130,116775⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,W,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hX
  have C:=h.q.hL
  have D:=h.q.hv.1
  have E:=h.q.he.1
  have G:=h.limit
  have I:=h.bi
  have K:=h.q.hr
  have P:=h.pay.pos
  have R:=h.q.hv.2
  have m:=h.q.hi
  have o:=h.q.he.2
  have YE:=h.so
  have YH:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,S,O,kz,YI,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨J,F,d,x⟩|⟨J,F⟩|⟨tn71,F⟩
  ·rcases h.cash67 with f|⟨f,YK⟩
   ·rcases h.ucJ with ⟨Q,U⟩|⟨Q,U⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩
    ·linarith only[f,Q]
    ·rcases step53 i (0) with N|N
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with M|M
      ·rcases step53 e (0) with g|g
       ·linarith only[A,h.q.hK,h.q.hs,YH,I,YE,P,s,W,S,F,d,x,g]
       ·linarith only[A,YH,I,P,re,W,j,O,J,F,d,x,f,g]
      ·linarith only[A,o,YH,I,P,G,W,ya,j,O,J,F,d,x,f,M]
     ·linarith only[A,D,K,I,YE,P,W,j,J,F,d,x,f,N]
    ·linarith only[A,m,D,I,P,W,j,O,J,F,d,x,f,U,n]
    ·linarith only[A,o,m,I,P,W,j,O,J,F,d,x,f,U,n]
    ·linarith only[A,o,m,I,P,W,j,O,J,F,d,x,f,U,n]
    ·linarith only[A,o,m,I,W,j,O,J,F,d,x,f,U,n,V]
    ·linarith only[A,o,D,I,W,j,O,J,F,d,x,f,U,n,V]
   ·linarith only[A,E,m,I,P,s,ue,S,O,J,F,d,x,f]
  ·rcases h.noGPay with f|⟨f,YK⟩|f
   ·rcases h.ucJ with ⟨Q,U⟩|⟨Q,U⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩
    ·linarith only[A,C,B,E,D,K,I,P,av,j,S,O,J,F,U]
    ·linarith only[A,C,B,E,D,YE,P,G,W,j,J,F,f,Q,U]
    ·linarith only[A,C,B,E,D,K,I,G,W,j,O,J,F,Q,V]
    ·linarith only[A,C,B,D,I,G,s,W,j,S,O,J,F,f,V]
    ·linarith only[A,C,B,D,K,I,re,W,j,O,J,F,Q,n,V]
    ·rcases h.zero67 with N|N|N|⟨N,YC⟩|N|N|N
     ·linarith only[Q,N]
     ·linarith only[U,N]
     ·rcases h.ucM with M|M|M|M|⟨M,YA⟩|M|M|M
      ·linarith only[Q,M]
      ·linarith only[U,M]
      ·linarith only[A,C,B,K,I,re,s,W,S,O,J,F,f,V,M]
      ·linarith only[A,C,B,E,I,G,s,W,j,S,O,hz.hw,J,F,M]
      ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,YA]
      ·linarith only[A,C,B,E,D,K,I,W,j,O,J,F,Q,V,M]
      ·linarith only[A,C,B,E,D,R,I,G,s,W,S,O,J,F,M]
      ·linarith only[A,C,B,E,D,K,I,G,W,j,O,J,F,Q,M]
     ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,YC]
     ·linarith only[A,C,B,E,D,K,I,W,j,O,J,F,Q,V,N]
     ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,N]
     ·linarith only[A,C,B,D,R,I,G,s,W,S,O,hz.hw,J,F,N]
    ·rcases h.zero67 with N|N|N|⟨N,YC⟩|N|N|N
     ·linarith only[Q,N]
     ·linarith only[U,N]
     ·linarith only[A,C,B,E,I,G,s,W,j,S,O,hz.hw,J,F,N]
     ·rcases h.ucM with M|M|M|M|⟨M,YA⟩|M|M|M
      ·linarith only[Q,M]
      ·linarith only[U,M]
      ·linarith only[A,C,B,K,I,re,s,W,S,O,J,F,f,V,M]
      ·linarith only[A,C,B,E,D,R,K,I,G,W,O,J,F,Q,M]
      ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,YA]
      ·linarith only[A,C,B,E,K,I,W,j,O,hz.hw,J,F,Q,V,M]
      ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,M]
      ·linarith only[A,C,B,D,R,I,G,s,W,S,O,hz.hw,J,F,M]
     ·linarith only[A,C,B,E,D,K,I,W,j,O,J,F,Q,V,N]
     ·rcases h.ucM with M|M|M|M|⟨M,YA⟩|M|M|M
      ·linarith only[Q,M]
      ·linarith only[U,M]
      ·linarith only[A,C,B,K,I,re,s,W,S,O,J,F,f,V,M]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
       ·linarith only[A,C,B,D,K,I,s,W,ay,S,O,J,F,f,V,g]
       ·linarith only[A,C,B,E,D,I,G,s,W,j,S,O,J,F,M]
      ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,YA]
      ·linarith only[A,C,B,E,D,K,I,W,j,O,J,F,Q,V,M]
      ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,M]
      ·linarith only[A,C,B,D,R,I,G,s,W,S,O,hz.hw,J,F,M]
     ·linarith only[A,C,B,D,R,I,G,s,W,S,O,hz.hw,J,F,N]
   ·linarith only[A,C,B,E,D,K,I,P,av,j,S,O,J,F,YK]
   ·rcases h.ucJ with ⟨Q,U⟩|⟨Q,U⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩
    ·linarith only[A,C,B,E,D,K,I,av,j,S,O,J,F,f,U]
    ·linarith only[A,C,B,m,I,G,s,W,uv,j,S,J,F,f,U]
    ·linarith only[A,C,B,E,D,K,I,G,W,j,O,J,F,Q,V]
    ·rcases h.zero67 with N|N|N|⟨N,YC⟩|N|N|N
     ·linarith only[Q,N]
     ·linarith only[U,N]
     ·linarith only[A,C,B,D,I,G,s,W,j,S,O,J,F,V,N]
     ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,YC]
     ·linarith only[A,C,B,K,I,re,s,W,j,S,O,J,F,V,N]
     ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,N]
     ·linarith only[A,C,B,E,D,K,I,G,W,j,O,J,F,Q,N]
    ·linarith only[A,C,B,D,K,I,re,W,j,O,J,F,Q,n,V]
    ·rcases h.zero67 with N|N|N|⟨N,YC⟩|N|N|N
     ·linarith only[Q,N]
     ·linarith only[U,N]
     ·linarith only[A,C,B,E,R,I,G,s,W,S,O,hz.hw,J,F,N]
     ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,YC]
     ·linarith only[A,C,B,E,D,K,I,W,j,O,J,F,Q,V,N]
     ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,N]
     ·linarith only[A,C,B,D,R,I,G,s,W,S,O,hz.hw,J,F,N]
    ·rcases h.zero67 with N|N|N|⟨N,YC⟩|N|N|N
     ·linarith only[Q,N]
     ·linarith only[U,N]
     ·linarith only[A,C,B,E,I,G,s,W,j,S,O,hz.hw,J,F,N]
     ·rcases h.ucM with M|M|M|M|⟨M,YA⟩|M|M|M
      ·linarith only[Q,M]
      ·linarith only[U,M]
      ·linarith only[A,C,B,K,I,re,s,W,S,O,J,F,V,YC,M]
      ·linarith only[A,C,B,E,D,K,I,G,W,j,O,J,F,Q,M]
      ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,YA]
      ·linarith only[A,C,B,E,K,I,W,j,O,hz.hw,J,F,Q,V,M]
      ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,M]
      ·linarith only[A,C,B,D,R,I,G,s,W,S,O,hz.hw,J,F,M]
     ·linarith only[A,C,B,E,D,K,I,W,j,O,J,F,Q,V,N]
     ·linarith only[A,C,B,E,K,I,G,s,W,j,S,O,J,F,N]
     ·rcases h.ucM with M|M|M|M|⟨M,YA⟩|M|M|M
      ·linarith only[Q,M]
      ·linarith only[U,M]
      ·linarith only[A,C,B,K,I,re,s,W,S,O,J,F,V,N,M]
      ·linarith only[A,C,B,E,D,K,I,G,W,j,O,J,F,Q,M]
      ·linarith only[A,C,B,D,R,I,G,s,W,S,O,hz.hw,J,F,YA]
      ·linarith only[A,C,B,D,R,I,s,W,S,O,hz.hw,J,F,V,M]
      ·linarith only[A,C,B,D,R,I,G,s,W,S,O,hz.hw,J,F,M]
      ·linarith only[A,C,B,D,R,I,G,s,W,S,O,hz.hw,J,F,M]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases ubS h.q.hp (by decide) (3) with f|f
   ·linarith only[D,j,YI,tf,f]
   ·rcases ubV hb0 (by decide) (-2) with Q|Q
    ·linarith only[A,C,B,o,m,I,YE,P,W,uk,j,YI,F,Q]
    ·rcases h.neg hz with N|⟨N,YC⟩
     ·rcases h.cash67 with M|⟨M,YA⟩
      ·rcases h.vCases with g|⟨g,YJ,YN,YT,YS,YM⟩
       ·rcases step53 k (0) with l|l
        ·rcases h.ucJ with ⟨YF,YB⟩|⟨YF,YB⟩|⟨YF,YB,YD,YG⟩|⟨YF,YB,YD,YG⟩|⟨YF,YB,YD,YG⟩|⟨YF,YB,YD,YG⟩|⟨YF,YB,YD,YG⟩
         ·linarith only[M,YF]
         ·linarith only[A,C,B,D,I,YE,P,W,F,f,Q,N,M,l]
         ·linarith only[D,R,YH,YE,tf,l,YB,YD]
         ·linarith only[D,R,YH,YE,tf,l,YB,YD]
         ·linarith only[D,R,YH,YE,tf,l,YB,YD]
         ·linarith only[D,R,YH,YE,tf,l,YB,YD]
         ·linarith only[D,R,YH,YE,tf,l,YB,YD]
        ·linarith only[A,C,B,o,m,I,P,W,F,tf,N,M,g,l]
       ·linarith only[A,C,B,m,I,P,h.pay.pole.1,j,kz,F,tf,N,g,YM]
      ·rcases h.fix with g|⟨g,YJ,YN⟩
       ·linarith only[M,g]
       ·rcases h.uCases with l|⟨l,YR,YL,YQ,YP⟩
        ·linarith only[A,C,B,o,m,I,YE,P,F,f,Q,M,YJ,l]
        ·linarith only[A,C,B,o,m,I,uk,F,tf,N,M,YA,YJ,l,YL]
     ·rcases h.vCases with M|⟨M,YA,YW,YV,YU,YO⟩
      ·linarith only[A,C,B,m,I,P,um,W,YI,F,f,Q,N,M]
      ·linarith only[A,C,B,m,I,P,h.pay.pole.1,j,F,tf,N,YC,M,YO]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,V,f,Q,P,R,j,W,m,S,U,s,N,o⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨D,A⟩|⟨D,A⟩
  ·rcases hf with O|O
   ·rcases more (by omega) with E|E
    ·linarith only[J,I,h.q.he.1,F,h.bi,h.so,C,B,V,R,N,K,M,A,O,E]
    ·linarith only[J,I,F,h.bi,h.so,C,B,Q,P,N,K,M,D,A,E]
   ·rcases more (by omega) with E|E
    ·linarith only[J,I,h.q.he.1,F,h.bi,h.so,C,B,R,S,U,N,K,M,D,A,E]
    ·linarith only[J,I,F,h.bi,h.so,C,B,Q,P,N,K,M,D,A,E]
  ·linarith only[J,I,F,h.bi,h.so,C,Q,P,N,K,M,gr,her,D,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev j V hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,l,g,uk,ur,ue,s,x,ay,d,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.hc
  have J:=h.so
  have K:=h.bi
  have N:=h.q.he.1
  have W:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step j with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,O⟩|⟨I,O,R,U⟩|⟨I,O,R,U⟩|⟨I,O,R⟩
   ·rcases nu with E|E
    ·linarith only[D,N,C,K,J,A,B,g,s,x,j,V,hk,hL,hX,I,O,E]
    ·linarith only[D,C,K,J,A,B,f,l,j,V,hk,hL,hX,I,O,E]
   ·rcases nu with E|E
    ·linarith only[D,N,C,K,J,A,B,g,s,x,j,V,hk,I,O,R,U,E]
    ·linarith only[D,C,K,J,A,B,f,l,j,V,hk,I,O,R,U,E]
   ·rcases nu with E|E
    ·linarith only[D,N,C,K,J,A,B,g,s,x,j,V,hk,I,O,R,U,E]
    ·rcases h.cash67 with P|⟨P,n⟩
     ·rcases step53 k (4) with S|S
      ·linarith only[D,W,h.q.hv.2,J,A,f,j,V,hk,I,O,R,U,E,P,S]
      ·rcases ubS h.q.hp (by decide) (7) with Q|Q
       ·linarith only[D,h.q.he.2,K,A,f,j,V,hk,I,O,R,U,E,P,S,Q]
       ·rcases step53 k (5) with m|m
        ·linarith only[D,W,J,A,f,V,hk,hs,F,O,R,U,P,Q,m]
        ·linarith only[D,C,K,J,A,f,V,hs,F,O,R,U,P,Q,m]
     ·rcases ubS h.q.hp (by decide) (7) with S|S
      ·linarith only[D,W,K,J,um,g,j,V,hk,I,O,R,U,E,P,n,S]
      ·rcases step53 k (5) with Q|Q
       ·linarith only[D,W,h.b0,J,A,um,V,hk,F,O,R,U,P,S,Q]
       ·linarith only[D,C,K,J,l,g,V,hk,F,O,R,U,P,n,S,Q]
   ·rcases nu with E|E
    ·linarith only[D,C,K,J,A,B,un,ur,s,x,V,hk,rv,lmu,xmu,F,R,E]
    ·rcases uca nuq with P|⟨P,n⟩
     ·linarith only[D,C,K,J,A,B,f,l,V,hk,F,I,O,R,E,P]
     ·linarith only[D,N,C,K,J,A,B,un,ur,hk,rv,F,I,O,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with I|I
   ·linarith only[N,C,K,J,A,B,un,g,ur,s,x,d,hs,lmu,xmu,F,y,I]
   ·rcases uca nuq with E|⟨E,o⟩
    ·linarith only[C,K,J,A,B,f,l,d,V,hk,lmu,xmu,F,y,I,E]
    ·rcases step53 k (0) with P|P
     ·linarith only[N,W,h.q.hr,K,J,A,f,ur,d,hk,xmu,F,y,E,o,P]
     ·rcases h.cash67 with S|⟨S,YD⟩
      ·rcases h.vCases with Q|⟨Q,YA,YC,YF,YE,YB⟩
       ·linarith only[N,C,h.q.hr,K,A,f,d,hk,xmu,F,y,I,E,P,S,Q]
       ·linarith only[C,K,J,A,B,d,V,hk,rv,xmu,F,y,E,o,Q,YB]
      ·rcases h.fix with Q|⟨Q,YA,YC⟩
       ·linarith only[S,Q]
       ·linarith only[N,C,K,ur,s,x,d,hk,xmu,F,y,I,E,o,P,S,YD,YA]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pos
  have C:=h.q.hc
  have D:=h.q.hv.1
  have F:=h.q.hX
  have I:=h.q.he.1
  have J:=h.q.hi
  have N:=h.q.hL
  have P:=h.bi
  have U:=h.pay.pole.1
  have V:=h.so
  have f:=high.w2
  have x:=h.q.hv.2
  have d:=h.q.he.2
  have YI:=h.b0
  have YN:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with M|⟨M,l⟩|⟨M,l⟩|⟨M,l⟩
  ·specialize one M
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,K,Q,YF⟩|⟨E,K,Q⟩|⟨E,K,Q⟩|⟨E,K⟩|⟨E,K,Q,YF⟩|⟨E,K,Q⟩|⟨E,K,Q,_⟩|⟨E,K⟩
   ·linarith only[D,x,YN,YI,V,hg,hw,A,E]
   ·linarith only[D,x,YN,YI,V,hg,hw,A,E]
   ·linarith only[C,F,D,YI,V,B,U,av,yn,ya,hg,ie,hw,A,E,K,Q]
   ·rcases ubS h.q.hp (by decide) (14) with R|R
    ·rcases step53 i (0) with O|O
     ·linarith only[C,N,F,D,YI,B,U,av,yn,ya,hg,A,la,E,K,R,O]
     ·linarith only[C,N,F,D,V,B,o,av,yn,ya,hg,ie,A,la,E,K,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with O|O
     ·linarith only[C,N,F,I,J,P,V,B,o,av,ie,A,M,E,K,R]
     ·linarith only[C,N,F,I,J,P,V,B,o,uv,ya,hg,ie,A,E,K,O]
   ·rcases ubS h.q.hp (by decide) (12) with R|R
    ·linarith only[C,d,D,V,B,U,av,yn,ya,hg,A,la,E,K,Q,YF,R]
    ·rcases h.cash67 with O|⟨O,S⟩
     ·linarith only[C,I,J,P,V,B,o,ie,M,E,K,Q,YF,R,O]
     ·rcases ubS h.q.hp (by decide) (14) with j|j
      ·linarith only[C,I,J,P,V,B,av,ie,A,M,E,K,Q,YF,R,O]
      ·linarith only[C,I,J,D,P,V,um,A,M,E,K,Q,YF,O,S,j]
   ·rcases h.cash67 with R|⟨R,YD⟩
    ·rcases ubS h.q.hp (by decide) (10) with O|O
     ·linarith only[d,D,x,YN,YI,V,hg,A,E,O]
     ·rcases step53 e (0) with j|j
      ·rcases ubS h.q.hp (by decide) (11) with W|W
       ·linarith only[D,YN,YI,V,hg,ie,A,E,j,W]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
        ·linarith only[C,N,J,D,P,B,o,ay,ie,A,M,E,K,Q,R,W,g]
        ·rcases step53 k (21) with s|s
         ·linarith only[D,YI,V,ie,E,j,W,s]
         ·linarith only[C,N,J,P,B,o,ie,M,E,K,Q,R,j,W,s]
      ·rcases h.ueM high with ⟨W,YC⟩|W|⟨W,YC,YK,YJ⟩|⟨W,YC,YK,YJ⟩
       ·linarith only[R,W]
       ·rcases h.vCases with g|⟨g,YB,YL,YG,YR,YP⟩
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with s|s
         ·linarith only[C,N,J,P,V,B,o,M,E,K,Q,R,O,j,g]
         ·linarith only[ya,W,s]
        ·rcases ubS h.q.hp (by decide) (11) with s|s
         ·linarith only[d,hg,A,E,YB,YG,s]
         ·linarith only[C,N,J,x,P,U,h.pay.floor,A,M,E,K,Q,j,W,YP,s]
       ·rcases h.vCases with g|⟨g,YB,YL,YG,YR,YP⟩
        ·linarith only[C,N,J,P,V,B,o,hg,A,E,K,Q,R,j,YC,g]
        ·linarith only[YC,YB]
       ·linarith only[C,N,d,J,D,YI,V,B,o,hg,A,E,K,Q,R,YK]
    ·rcases h.uCases with O|⟨O,S,n,m,YH⟩
     ·rcases ubS h.q.hp (by decide) (11) with j|j
      ·linarith only[C,N,D,YI,V,B,yn,ya,hg,A,la,E,K,Q,R,O,j]
      ·linarith only[C,N,I,J,P,V,B,ie,M,E,K,Q,R,O,j]
     ·linarith only[C,N,I,J,D,P,V,B,uv,hg,A,E,K,Q,R,n]
   ·rcases h.vCases with R|⟨R,YD,YW,YV,YT,YS⟩
    ·rcases h.ubv high with ⟨O,S⟩|⟨O,S,n,m⟩|⟨O,S,n,m⟩|⟨O,S,n,m,YH⟩|⟨O,S,n,m,YH⟩
     ·rcases h.cash67 with j|⟨j,YQ⟩
      ·linarith only[O,j]
      ·rcases ubS h.q.hp (by decide) (10) with W|W
       ·linarith only[C,F,x,P,av,yn,ya,A,lm,M,E,K,Q,R,O,YQ,W]
       ·linarith only[C,F,I,J,P,av,A,lm,M,E,K,Q,R,O,YQ,W]
     ·rcases step53 p (53) with j|j
      ·rcases ubS h.q.hp (by decide) (10) with W|W
       ·linarith only[d,D,x,A,M,E,S,m,j,W]
       ·linarith only[C,F,P,o,ie,A,M,E,K,Q,R,O,S,m,j,W]
      ·rcases ubS h.q.hp (by decide) (10) with W|W
       ·linarith only[C,F,x,P,o,yn,ya,hg,A,lm,E,K,Q,R,O,j,W]
       ·rcases h.ueM high with ⟨g,YB⟩|g|⟨g,YB,YL,YG⟩|⟨g,YB,YL,YG⟩
        ·linarith only[O,g]
        ·linarith only[C,F,I,J,P,o,A,M,E,K,Q,R,O,S,m,W]
        ·linarith only[C,F,J,P,o,A,M,E,K,Q,R,O,S,n,YB,YG]
        ·rcases ubS h.q.hp (by decide) (11) with s|s
         ·linarith only[C,F,P,o,A,M,E,K,Q,R,O,S,n,YB,YG,s]
         ·linarith only[C,F,J,P,o,A,M,E,K,Q,R,O,S,YL,YG,s]
     ·rcases ubS h.q.hp (by decide) (10) with j|j
      ·linarith only[d,YN,hg,lm,R,S,j]
      ·rcases h.ueM high with ⟨W,YC⟩|W|⟨W,YC,YK,YJ⟩|⟨W,YC,YK,YJ⟩
       ·linarith only[O,W]
       ·linarith only[J,A,M,R,S,n,j,W]
       ·linarith only[C,F,J,P,o,A,M,E,K,Q,R,O,S,YC,YK,YJ]
       ·linarith only[C,F,J,P,o,A,lm,M,E,K,Q,R,O,S,j,YJ]
     ·linarith only[C,F,I,D,P,o,ie,A,lm,M,E,K,Q,O,S,m]
     ·linarith only[C,F,I,D,P,o,ie,A,lm,M,E,K,Q,O,S,m]
    ·rcases h.ubv high with ⟨O,S⟩|⟨O,S,n,m⟩|⟨O,S,n,m⟩|⟨O,S,n,m,YH⟩|⟨O,S,n,m,YH⟩
     ·linarith only[YT,O]
     ·linarith only[C,F,J,P,U,ie,A,f,M,E,K,Q,R,YD,YS,m]
     ·linarith only[d,J,f,R,YD,n]
     ·linarith only[ie,f,R,YD,S]
     ·linarith only[ie,f,R,YD,S]
   ·rcases se M E with ⟨R,YD⟩|R
    ·simp only at YD
     linarith only[C,N,F,I,P,U,h.pay.floor,o,av,ie,A,f,lm,M,E,YD]
    ·rcases h.ubv high with ⟨O,S⟩|⟨O,S,n,m⟩|⟨O,S,n,m⟩|⟨O,S,n,m,YH⟩|⟨O,S,n,m,YH⟩
     ·linarith only[C,N,F,I,J,P,h.pay.floor,av,ie,A,f,lm,M,K,R,S]
     ·linarith only[C,N,F,I,J,D,P,o,A,f,M,K,R,O,S,m]
     ·linarith only[C,N,F,J,P,o,ie,A,f,high.w5,lm,M,K,R,O,m]
     ·linarith only[C,N,F,I,D,P,o,ie,A,lm,M,K,R,O,S,m]
     ·linarith only[C,N,F,I,D,P,o,ie,A,lm,M,K,R,O,S,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,I,J,D,P,V,B,U,av,yn,ya,A,f,M,l,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,I,J,D,P,V,B,U,av,yn,ya,cm,A,f,M,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨YA,YE⟩|⟨YA,YE,YM,YO⟩|⟨YA,YE,YM,YO⟩|⟨YA,YE,YM,YO,YU⟩|⟨YA,YE,YM,YO,YU⟩
   ·linarith only[N,F,I,J,D,P,V,B,av,yn,ya,A,f,M,l,y,YA]
   ·linarith only[N,F,I,J,P,V,B,o,yn,ya,A,f,lm,M,l,y,YA]
   ·linarith only[N,F,J,P,B,un,o,av,A,f,la,M,l,y,YE,YM]
   ·linarith only[N,F,I,D,P,V,B,o,ie,A,lm,M,l,y,YA,YE]
   ·rcases ubV hb0 (by decide) (26) with R|R
    ·linarith only[N,F,I,D,P,V,B,o,ie,A,lm,M,l,y,YA,YE]
    ·linarith only[N,F,I,J,P,V,B,o,cm,ie,A,lm,y,YA,YE,R]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6117 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F6117 z:=by
 have h:=pay ⟨15759446,9995871,-15797831,3722514,7102572,-10824945,-1250414,0,3036197,14713406,183355,2926048,-5266866,0,410827,40130,116775⟩ ⟨by decide,by decide,by decide,cast76xb148k8⟩
 dsimp only [F6117,holds,coords,R6117,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem variation76x628k10:EvenRules53 32 ⟨7384877,7384877,20,45,70,25,-2,0,10,10,0,0,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,O,J,N,M,j,E,I,P,K,L,f,V,R⟩:=h.basics
  have F:=h.q.hv.1
  have G:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,C,D,S,B,W,m⟩:=h.noG hz
  rcases cost with A|A|A
  ·linarith only[h.q.hc,G,h.q.hi,F,h.q.hr,E,I,A]
  ·linarith only[h.q.hc,G,h.q.hi,F,h.q.hr,C,D,A]
  ·linarith only[h.q.hc,G,h.q.hi,F,J,E,B,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 C O hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨M,J,K,I,F,R,B,A,L,D,E,Q,P,N⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,B,A,C,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨P,L,M,J,I,F,N,K,O,A,B,S,E,Q⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have D:=high.hi
  have R:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨C,la,lb⟩:=h.peak high.toHigh53
  linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,F,A,B,E,D,high.eq,C,la]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6135 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F6135 z:=by
 have h:=pay ⟨7384877,7384877,20,45,70,25,-2,0,10,10,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,variation76x628k10⟩⟩
 dsimp only [F6135,holds,coords,R6135,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xEve152plainv0:Rules53 .f 512 ⟨63075215,51101244,-48609257,18305868,21752395,-40058123,-6853422,0,10084699,40362772,0,0,-15978467,0,1085603,0,387872⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,W,l,m,uv,av,x,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hi
  have F:=h.bi
  have J:=h.q.he.2
  have K:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,P,N,d,o,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨E,D,g,M⟩|⟨E,D⟩|⟨tn71,D⟩
  ·rcases h.cash67 with I|⟨I,j⟩
   ·rcases h.vCases with G|⟨G,R,U,V,YB,YA⟩
    ·rcases h.ucJ with ⟨O,Q⟩|⟨O,Q⟩|⟨O,Q,S,f⟩|⟨O,Q,S,f⟩|⟨O,Q,S,f⟩|⟨O,Q,S,f⟩|⟨O,Q,S,f⟩
     ·linarith only[I,O]
     ·rcases step53 i (0) with s|s
      ·linarith only[B,C,A,F,re,m,N,d,E,D,M,I]
      ·linarith only[B,A,h.q.hr,F,h.so,m,n,E,D,M,I,s]
     ·linarith only[B,J,C,A,F,m,N,E,D,M,I,Q,S]
     ·linarith only[B,J,C,A,F,m,N,E,D,M,I,Q,S]
     ·linarith only[B,J,C,A,F,m,N,E,D,M,I,Q,S]
     ·linarith only[B,J,C,A,F,m,N,E,D,M,I,Q,S]
     ·linarith only[B,J,C,A,F,m,N,E,D,M,I,Q,S]
    ·linarith only[B,C,F,W,n,P,d,E,D,M,G]
   ·rcases h.fix with G|⟨G,R,U⟩
    ·linarith only[I,G]
    ·rcases ubS h.modT (by decide) (0) with O|O
     ·linarith only[B,J,C,A,F,h.so,P,E,D,M,I,O]
     ·linarith only[B,C,A,h.q.hs,F,W,P,N,E,D,M]
  ·rcases h.noGPay with I|⟨I,j⟩|I
   ·linarith only[h.q.he.1,A,h.q.hv.2,h.b0,h.so,az,hz.hw,E,I]
   ·rcases h.cash67 with G|⟨G,R⟩
    ·linarith only[I,G]
    ·linarith only[B,K,C,A,h.q.hr,F,W,P,N,E,D]
   ·rcases h.ucJ with ⟨G,R⟩|⟨G,R⟩|⟨G,R,U,V⟩|⟨G,R,U,V⟩|⟨G,R,U,V⟩|⟨G,R,U,V⟩|⟨G,R,U,V⟩
    ·linarith only[B,K,C,A,h.q.hr,F,W,P,N,E,D]
    ·linarith only[B,K,J,C,F,h.limit,W,n,P,E,D,R]
    ·linarith only[B,K,C,A,F,W,P,N,hz.hw,E,D]
    ·linarith only[B,K,C,A,F,W,P,N,hz.hw,E,D]
    ·linarith only[B,K,C,A,F,W,P,N,hz.hw,E,D]
    ·linarith only[B,K,C,A,F,W,P,N,hz.hw,E,D]
    ·linarith only[B,K,C,A,F,W,P,N,hz.hw,E,D]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.neg hz with I|⟨I,j⟩
   ·rcases ubS h.q.hp (by decide) (63) with G|G
    ·linarith only[A,n,o,tf,G]
    ·rcases ubV hb0 (by decide) (-2) with O|O
     ·linarith only[B,K,J,C,A,h.b0,h.so,x,D,I,O]
     ·linarith only[B,K,C,F,h.so,x,n,D,I,G,O]
   ·rcases h.cash67 with G|⟨G,R⟩
    ·linarith only[B,K,C,F,m,n,o,D,tf,I,j,G]
    ·linarith only[B,K,J,C,F,l,n,D,tf,I,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,o,S,m,R,U,s,n,x,P,Q,l,K,g⟩:=h.basics
  have E:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.he.1
  have O:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,A⟩|⟨B,A⟩
  ·rcases hf with D|D
   ·rcases more (by omega) with C|C
    ·linarith only[F,I,E,h.q.hv.1,h.b0,O,U,P,Q,K,J,A,D,C]
    ·linarith only[F,E,h.bi,O,S,R,K,J,M,B,A,C]
   ·rcases more (by omega) with C|C
    ·linarith only[F,I,E,h.q.hv.1,h.b0,O,U,P,Q,K,J,B,A,C]
    ·linarith only[F,I,E,h.bi,O,R,K,J,M,B,A,C]
  ·rcases h.vCases with D|⟨D,j,f,W,V,N⟩
   ·linarith only[F,I,E,h.bi,O,S,K,J,gr,B,A,D]
   ·linarith only[F,E,h.bi,O,K,M,gr,her,B,A,D,N]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev O P hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,m,W,d,U,V,s,o,n,R,S,ay,f,l⟩:=h.basics
  have B:=h.q.hi
  have E:=h.q.hc
  have F:=h.q.he.1
  have N:=h.q.hv.1
  have Q:=h.bi
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step O with D|D
  ·specialize eqn D
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,I⟩|⟨C,I,K,J⟩|⟨C,I,K,J⟩|⟨C,I,K⟩
   ·rcases nu with A|A
    ·linarith only[E,F,B,N,h.b0,j,V,R,S,O,hk,hL,C,I,A]
    ·linarith only[E,B,Q,W,U,O,P,hk,hs,hL,C,I,A]
   ·rcases nu with A|A
    ·linarith only[E,F,B,N,h.b0,j,V,R,S,O,hk,C,I,J,A]
    ·linarith only[E,B,Q,W,U,O,P,hk,hs,C,I,J,A]
   ·rcases nu with A|A
    ·linarith only[E,F,B,N,h.b0,j,V,R,S,O,hk,C,I,J,A]
    ·linarith only[E,B,Q,W,U,O,P,hk,hs,C,I,J,A]
   ·rcases nu with A|A
    ·linarith only[E,F,B,h.q.hr,Q,j,o,R,S,hk,rv,lmu,D,K,A]
    ·linarith only[E,B,Q,m,s,n,P,hk,hs,D,C,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[F,B,N,h.q.hr,h.q.hs,j,V,R,S,f,hk,lmu,D,y,C]
   ·rcases uca nuq with A|⟨A,x⟩
    ·linarith only[F,B,Q,j,U,f,P,hk,lmu,D,y,C,A]
    ·linarith only[B,h.q.hK,Q,m,n,f,P,hk,hs,D,y,C,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hi
  have I:=h.q.he.1
  have M:=h.q.hL
  have Q:=h.so
  have R:=h.b0
  have S:=h.bi
  have j:=h.q.he.2
  have YA:=h.q.hv.2
  have YC:=h.q.ha
  have YF:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have f:=high.hi
  have o:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket f with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,K,J,YB⟩|⟨B,K,J⟩|⟨B,K,J⟩|⟨B,K⟩|⟨B,K,J,YB⟩|⟨B,K,J⟩|⟨B,K,J,_⟩|⟨B,K⟩
   ·linarith only[D,YA,YC,R,Q,f,hw,A,B]
   ·linarith only[D,YA,YC,R,Q,f,hw,A,B]
   ·linarith only[C,D,R,Q,n,f,o,hw,A,la,B,K,J]
   ·linarith only[C,M,I,E,D,R,Q,n,f,A,la,B,K]
   ·linarith only[C,I,E,D,R,Q,n,f,A,la,B,K,YB]
   ·rcases ubS h.q.hp (by decide) (179) with N|N
    ·rcases h.cash67 with P|⟨P,V⟩
     ·rcases h.vCases with O|⟨O,YL,YQ,YK,YP,YO⟩
      ·rcases step53 i (0) with W|W
       ·rcases step53 e (0) with YD|YD
        ·linarith only[D,YC,R,Q,f,A,B,N,W,YD]
        ·linarith only[C,M,E,D,R,l,yn,ya,f,A,la,B,J,P,YD]
       ·linarith only[C,M,D,R,Q,l,yn,ya,f,o,A,B,J,P,W]
      ·linarith only[j,f,A,B,N,YL,YK]
     ·rcases ubS h.modT (by decide) (0) with O|O
      ·linarith only[j,D,YA,R,Q,n,f,A,B,N,P,O]
      ·rcases h.uCases with W|⟨W,YJ,YE,YI,YH⟩
       ·linarith only[C,M,D,R,Q,yn,ya,f,A,la,B,J,N,W]
       ·linarith only[j,D,YA,R,Q,f,A,B,N,YE]
    ·rcases h.uCases with P|⟨P,V,s,d,YG⟩
     ·linarith only[C,M,I,E,S,Q,o,F,B,J,N,P]
     ·rcases ubS h.q.hp (by decide) (180) with O|O
      ·linarith only[C,M,E,D,R,Q,um,f,A,B,J,s,O]
      ·linarith only[C,M,I,E,S,Q,uv,F,B,J,P,O]
   ·rcases h.vCases with N|⟨N,g,YT,YS,YR,YM⟩
    ·rcases h.ubv high with ⟨P,V⟩|⟨P,V,s,d⟩|⟨P,V,s,d⟩|⟨P,V,s,d,YG⟩|⟨P,V,s,d,YG⟩
     ·rcases ubS h.q.hp (by decide) (170) with O|O
      ·linarith only[C,j,S,n,yn,ya,f,A,m,B,K,J,N,O]
      ·rcases h.uCases with W|⟨W,YJ,YE,YI,YH⟩
       ·linarith only[C,I,E,S,A,m,F,B,K,J,N,O,W]
       ·linarith only[C,I,E,S,um,A,m,F,B,K,J,N,YE]
     ·rcases ubS h.q.hp (by decide) (170) with O|O
      ·linarith only[C,j,YC,S,l,f,A,m,B,K,J,N,P,O]
      ·linarith only[C,I,E,S,l,A,F,B,K,J,N,P,V,O]
     ·linarith only[C,E,YC,S,l,A,m,F,B,K,J,N,P,V]
     ·rcases ubS h.q.hp (by decide) (171) with O|O
      ·linarith only[C,S,l,o,A,m,F,B,K,J,N,P,V,O]
      ·linarith only[C,I,E,S,l,high.w5,F,B,K,J,N,P,O]
     ·linarith only[C,I,S,l,o,A,m,F,B,K,J,N,P,V]
    ·linarith only[C,E,S,o,A,YF,F,B,K,J,N,g,YM]
   ·rcases se F B with ⟨N,g⟩|N
    ·simp only at g
     linarith only[C,M,E,S,uv,n,o,A,YF,m,F,B,g]
    ·linarith only[C,M,E,S,uv,n,o,A,YF,m,F,K,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 F with x|⟨x,YN⟩|x
   ·linarith only[M,I,E,D,R,Q,n,A,la,F,U,y,x]
   ·linarith only[I,E,D,R,Q,n,A,la,F,U,y,x,YN]
   ·linarith only[M,E,S,uv,n,o,A,YF,m,F,U,y,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,I,E,R,Q,n,o,A,m,la,F,U,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,I,E,R,Q,n,o,A,m,la,F,U,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6141 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F6141 z:=by
 have h:=pay ⟨63075215,51101244,-48609257,18305868,21752395,-40058123,-6853422,0,10084699,40362772,0,0,-15978467,0,1085603,0,387872⟩ ⟨by decide,by decide,by decide,cast76xEve152plainv0⟩
 dsimp only [F6141,holds,coords,R6141,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb63k8:EvenRules53 512 ⟨39700191,26460310,-32543374,10870631,15460652,-26331142,-15722110,181975,5120082,3432592,614517,290311,5038,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,V,um,R,uv,av,uk,ur,ue,n,ya,W,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have C:=h.q.hc
  have D:=h.pay.pos
  have E:=h.so
  have F:=h.bi
  have N:=h.pay.pole.1
  have l:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨S,x,U,kz,s,o,ar⟩:=h.noG hz
  rcases cost with J|J|J
  ·rcases h.vCases with G|⟨G,I,M,Q,YB,g⟩
   ·rcases ubS h.q.hp (by decide) (2) with d|d
    ·rcases h.cash67 with m|⟨m,YA⟩
     ·rcases ubS h.q.hp (by decide) (0) with P|P
      ·rcases h.ucJ with ⟨L,K⟩|⟨L,K⟩|⟨L,K,O,f⟩|⟨L,K,O,f⟩|⟨L,K,O,f⟩|⟨L,K,O,f⟩|⟨L,K,O,f⟩
       ·linarith only[m,L]
       ·rcases step53 i (0) with j|j
        ·linarith only[C,A,h.q.hr,F,D,V,R,n,U,J,P,j]
        ·linarith only[C,A,h.q.hr,F,E,D,N,n,S,x,J,j]
       ·linarith only[B,J,P,K,O]
       ·linarith only[B,J,P,K,O]
       ·linarith only[B,J,P,K,O]
       ·linarith only[B,J,P,K,O]
       ·linarith only[B,J,P,K,O]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with L|L
       ·linarith only[C,F,E,D,V,R,W,S,o,J,G,P,L]
       ·linarith only[C,B,A,h.b0,F,E,D,V,R,U,J,L]
     ·linarith only[C,A,F,E,D,n,W,S,x,U,o,J,m]
    ·linarith only[C,B,h.q.hi,A,F,E,D,N,R,W,o,J,d]
   ·linarith only[C,h.q.hi,F,E,D,N,n,S,kz,J,G,g]
  ·rcases h.noGPay with G|⟨G,I⟩|G
   ·linarith only[l,A,h.q.hv.2,h.b0,E,o,hz.hw,J,G]
   ·linarith only[C,l,A,F,E,h.pay.floor,V,W,S,U,o,J,I]
   ·linarith only[C,l,A,F,E,N,h.pay.floor,R,W,S,U,o,J]
  ·rcases h.ucJ with ⟨G,I⟩|⟨G,I⟩|⟨G,I,M,Q⟩|⟨G,I,M,Q⟩|⟨G,I,M,Q⟩|⟨G,I,M,Q⟩|⟨G,I,M,Q⟩
   ·linarith only[C,B,h.q.hi,A,F,E,D,uk,n,s,J,G]
   ·linarith only[C,B,A,h.b0,F,E,D,V,R,n,s,J]
   ·linarith only[C,B,A,F,E,h.pay.floor,V,R,W,S,J,I,M]
   ·linarith only[C,B,A,F,E,V,R,W,S,J,I,M,Q]
   ·linarith only[C,B,A,F,E,h.pay.floor,V,R,W,S,J,I,M]
   ·linarith only[C,B,A,F,E,V,R,W,S,J,I,M,Q]
   ·linarith only[C,B,A,F,E,V,R,W,S,J,I,M,Q]
 ·intro k r e w a H G c b v i p T u h lev hb0 K ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,m,l,R,f,av,j,g,n,J,d,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have D:=h.q.hc
  have I:=h.q.hv.2
  have P:=h.so
  have Q:=h.bi
  have W:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with O|O
  ·rcases step53 k (1) with L|L
   ·rcases h.vCases with F|⟨F,x,V,U,s,S⟩
    ·rcases step53 i (0) with N|N
     ·rcases step53 k (0) with E|E
      ·rcases ubV hb0 (by decide) (-1) with M|M
       ·linarith only[D,C,h.q.hK,Q,P,B,A,j,J,K,F,E,M]
       ·linarith only[D,h.q.hv.1,h.b0,P,B,A,m,n,J,K,N,E,M]
      ·linarith only[D,C,h.b0,Q,P,B,A,R,J,K,O,F,E]
     ·rcases step53 k (-1) with E|E
      ·linarith only[D,C,h.q.hv.1,I,h.b0,P,B,A,o,j,J,K,E]
      ·linarith only[D,C,I,Q,P,B,A,R,J,K,O,N,E]
    ·linarith only[D,C,W,I,Q,B,A,J,K,L,V,U,S]
   ·rcases ubS h.q.hp (by decide) (0) with F|F
    ·linarith only[D,C,W,I,Q,B,A,f,J,K,O,L,F]
    ·linarith only[D,C,W,Q,P,B,A,R,J,K,O,L,F]
  ·linarith only[D,C,W,I,Q,P,B,A,f,J,K,hw,O]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,um,n,uv,av,uk,ur,ue,yn,ya,g,s,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have C:=h.pay.pos
  have D:=h.bi
  have E:=high.w5
  have F:=h.q.hv.2
  have J:=h.q.hi
  have L:=h.so
  have Q:=h.q.hc
  have U:=h.q.hv.1
  have V:=h.pay.pole.1
  have f:=high.w2
  have YD:=high.toHigh53
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak YD
  rcases h.vCases with S|⟨S,Z1,Z2,Z3,Z4,Z5⟩
  ·rcases ubV hb0 (by decide) (2) with W|W
   ·rcases ubS h.modT (by decide) (1) with o|o
    ·rcases ubS h.q.hp (by decide) (204) with K|K
     ·linarith only[A,U,h.b0,L,C,V,av,yn,s,d,B,la,W,K]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
      ·linarith only[A,J,h.b0,C,V,n,g,s,B,la,S,W,K,R]
      ·rcases step53 k (307) with O|O
       ·linarith only[A,U,F,L,C,j,n,s,d,W,K,R,O]
       ·linarith only[A,J,D,C,V,n,g,s,d,B,S,W,R,O]
    ·rcases ubS h.q.hp (by decide) (204) with K|K
     ·linarith only[A,U,h.b0,L,C,j,yn,s,d,B,la,W,o,K]
     ·linarith only[A,J,U,D,L,C,j,g,s,d,B,W,o,K]
   ·rcases h.ubv YD with ⟨o,I⟩|⟨o,I,l,YB⟩|⟨o,I,l,YB⟩|⟨o,I,l,YB,YO⟩|⟨o,I,l,YB,YO⟩
    ·rcases h.cash67 with K|⟨K,P⟩
     ·linarith only[o,K]
     ·rcases ubS h.modT (by decide) (173) with R|R
      ·rcases h.bucket d with O|⟨O,YH⟩|⟨O,YH⟩|⟨O,YH⟩
       ·linarith only[Q,F,D,j,g,ie,B,E,x,S,W,P,R,O]
       ·linarith only[A,J,D,L,C,av,yn,B,x,la,S,o,O,YH]
       ·linarith only[A,J,D,L,C,av,yn,s,B,x,la,S,o,O]
       ·linarith only[A,J,D,L,C,av,g,s,B,x,la,S,o,YH]
      ·rcases ubS h.q.hp (by decide) (170) with O|O
       ·linarith only[A,U,F,D,h.pay.floor,j,yn,s,d,B,f,W,P,O]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with N|N
        ·rcases h.bucket d with M|⟨M,YA⟩|⟨M,YA⟩|⟨M,YA⟩
         ·linarith only[Q,D,h.pay.floor,j,g,ie,B,x,S,W,R,O,N,M]
         ·linarith only[A,J,D,L,C,j,yn,B,x,la,S,R,M,YA]
         ·linarith only[A,J,D,L,C,j,yn,s,B,x,la,S,R,M]
         ·linarith only[A,J,D,L,C,j,yn,s,B,x,la,S,R,YA]
        ·rcases h.bucket d with M|⟨M,YA⟩|⟨M,YA⟩|⟨M,YA⟩
         ·linarith only[Q,A,F,D,h.pay.floor,j,B,E,S,W,R,O,N,M]
         ·linarith only[A,J,D,L,C,j,ya,B,E,S,R,N,M,YA]
         ·linarith only[A,J,D,L,C,j,ya,s,B,E,S,R,N,M]
         ·linarith only[A,J,D,L,C,j,ya,s,B,E,S,R,N,YA]
    ·rcases h.bucket d with K|⟨K,P⟩|⟨K,P⟩|⟨K,P⟩
     ·linarith only[Q,U,F,D,j,n,yn,B,f,W,I,l,YB,K]
     ·linarith only[A,U,D,C,j,n,yn,B,f,la,I,l,K,P]
     ·linarith only[A,U,D,C,j,n,yn,s,B,f,la,I,l,K]
     ·linarith only[A,U,F,D,C,j,n,yn,s,B,f,la,l,P]
    ·rcases h.ueM YD with ⟨K,P⟩|K|⟨K,P,YK,YI⟩|⟨K,P,YK,YI⟩
     ·linarith only[o,K]
     ·rcases ubS h.q.hp (by decide) (170) with R|R
      ·linarith only[A,h.q.ha,d,x,S,I,R]
      ·rcases h.bucket d with O|⟨O,YH⟩|⟨O,YH⟩|⟨O,YH⟩
       ·linarith only[J,B,S,I,l,K,R,O]
       ·linarith only[A,J,D,C,j,n,yn,B,x,la,S,K,O,YH]
       ·rcases ubV hb0 (by decide) (7) with N|N
        ·linarith only[A,U,h.b0,L,B,la,l,K,O,N]
        ·linarith only[A,D,C,j,n,yn,s,B,x,S,I,K,O,N]
       ·linarith only[A,J,D,C,j,n,yn,s,B,x,la,S,K,YH]
     ·rcases h.bucket d with R|⟨R,YN⟩|⟨R,YN⟩|⟨R,YN⟩
      ·linarith only[Q,A,D,j,n,g,B,S,W,I,P,YK,YI,R]
      ·linarith only[A,D,L,C,j,n,g,B,S,I,P,YK,R,YN]
      ·linarith only[A,D,L,C,j,n,g,s,B,S,I,P,YK,R]
      ·linarith only[A,D,L,C,j,n,g,s,B,S,I,P,YK,YN]
     ·rcases ubS h.q.hp (by decide) (209) with R|R
      ·rcases ubS h.q.hp (by decide) (208) with O|O
       ·rcases h.bucket d with N|⟨N,YJ⟩|⟨N,YJ⟩|⟨N,YJ⟩
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (67) with M|M
         ·rcases ubS h.q.hp (by decide) (207) with m|m
          ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (66) with YE|YE
           ·rcases ubS h.q.hp (by decide) (206) with YF|YF
            ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (64) with YC|YC
             ·rcases ubS h.q.hp (by decide) (205) with YM|YM
              ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (62) with YL|YL
               ·linarith only[Q,A,D,j,n,g,B,E,S,W,I,YI,N,YL]
               ·linarith only[A,ya,d,B,E,S,I,YM,YL]
              ·linarith only[Q,D,j,n,g,B,E,S,W,I,YI,N,YC,YM]
             ·linarith only[A,ya,d,B,E,S,I,YF,YC]
            ·rcases step53 i (0) with YC|YC
             ·linarith only[Q,A,D,j,n,g,B,E,S,W,YI,N,m,YC]
             ·linarith only[A,S,I,YC]
           ·linarith only[A,ya,d,B,E,S,I,m,YE]
          ·linarith only[Q,J,D,j,n,g,B,S,W,I,YI,N,M,m]
         ·rcases step53 i (0) with m|m
          ·rcases step53 k (441) with YE|YE
           ·linarith only[ya,B,E,S,W,I,N,M,m,YE]
           ·rcases ubV hb0 (by decide) (3) with YF|YF
            ·linarith only[Q,A,h.b0,D,j,n,d,B,S,YI,O,M,YE,YF]
            ·linarith only[Q,A,D,j,n,B,E,S,YI,O,N,M,m,YF]
          ·linarith only[A,S,I,m]
        ·linarith only[A,F,x,I,P,O,N]
        ·linarith only[A,F,x,I,P,O,N]
        ·linarith only[A,F,x,I,P,O,N]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (69) with N|N
        ·rcases h.bucket d with M|⟨M,YA⟩|⟨M,YA⟩|⟨M,YA⟩
         ·linarith only[Q,J,D,j,n,g,B,S,W,I,YI,O,N,M]
         ·linarith only[A,F,x,I,P,R,M]
         ·linarith only[A,F,x,I,P,R,M]
         ·linarith only[A,F,x,I,P,R,M]
        ·rcases step53 i (0) with M|M
         ·linarith only[A,ya,d,B,E,R,N,M]
         ·linarith only[A,S,I,M]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (71) with O|O
       ·rcases h.bucket d with N|⟨N,YJ⟩|⟨N,YJ⟩|⟨N,YJ⟩
        ·linarith only[Q,D,h.pay.floor,j,n,g,B,E,S,W,I,R,O,N]
        ·linarith only[A,J,D,L,C,j,n,g,B,x,S,P,N,YJ]
        ·linarith only[A,J,D,L,C,j,n,g,s,B,x,S,P,N]
        ·linarith only[A,J,D,L,C,j,n,g,s,B,x,S,P,YJ]
       ·rcases ubS h.q.hp (by decide) (210) with N|N
        ·linarith only[A,ya,d,B,E,S,I,O,N]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (73) with M|M
         ·rcases h.bucket d with m|⟨m,YG⟩|⟨m,YG⟩|⟨m,YG⟩
          ·linarith only[Q,D,h.pay.floor,j,n,g,B,E,S,W,I,N,M,m]
          ·linarith only[A,D,L,h.pay.floor,j,n,ya,B,E,S,I,O,m,YG]
          ·linarith only[A,D,L,h.pay.floor,j,n,ya,s,B,E,S,I,O,m]
          ·linarith only[A,D,L,h.pay.floor,j,n,ya,s,B,E,S,I,O,YG]
         ·rcases h.bucket d with m|⟨m,YG⟩|⟨m,YG⟩|⟨m,YG⟩
          ·rcases ubS h.q.hp (by decide) (211) with YE|YE
           ·linarith only[A,ya,d,B,E,S,I,M,YE]
           ·linarith only[Q,A,D,h.pay.floor,j,n,g,B,E,S,W,I,m,YE]
          ·linarith only[A,D,L,h.pay.floor,j,n,ya,B,E,S,I,M,m,YG]
          ·linarith only[A,D,L,h.pay.floor,j,n,ya,s,B,E,S,I,M,m]
          ·linarith only[A,D,L,h.pay.floor,j,n,ya,s,B,E,S,I,M,YG]
    ·rcases h.bucket d with K|⟨K,P⟩|⟨K,P⟩|⟨K,P⟩
     ·linarith only[Q,U,F,D,j,n,g,ie,B,E,x,W,YB,K]
     ·linarith only[A,F,D,L,C,j,n,g,B,x,S,I,K,P]
     ·linarith only[A,F,D,L,C,j,n,g,s,B,x,S,I,K]
     ·linarith only[A,F,D,L,C,j,n,g,s,B,x,S,I,P]
    ·rcases h.bucket d with K|⟨K,P⟩|⟨K,P⟩|⟨K,P⟩
     ·linarith only[Q,U,F,D,j,n,g,ie,B,E,x,W,YB,K]
     ·linarith only[A,F,D,L,C,j,n,g,B,x,S,I,K,P]
     ·linarith only[A,F,D,L,C,j,n,g,s,B,x,S,I,K]
     ·linarith only[A,F,D,L,C,j,n,g,s,B,x,S,I,P]
  ·rcases ubV hb0 (by decide) (2) with W|W
   ·linarith only[A,J,D,L,C,V,yn,s,d,B,S,Z1,Z5,W]
   ·rcases h.ubv YD with ⟨o,I⟩|⟨o,I,l,YB⟩|⟨o,I,l,YB⟩|⟨o,I,l,YB,YO⟩|⟨o,I,l,YB,YO⟩
    ·linarith only[Z4,o]
    ·rcases h.bucket d with K|⟨K,P⟩|⟨K,P⟩|⟨K,P⟩
     ·linarith only[Q,A,F,D,V,yn,B,f,S,Z1,Z5,W,YB,K]
     ·linarith only[A,J,D,L,C,V,yn,B,f,S,Z1,Z5,K,P]
     ·linarith only[A,J,D,L,C,V,yn,s,B,f,S,Z1,Z5,K]
     ·linarith only[A,J,D,L,C,V,yn,s,B,f,S,Z1,Z5,P]
    ·linarith only[A,J,f,S,Z1,l]
    ·linarith only[ie,f,S,Z1,I]
    ·linarith only[ie,f,S,Z1,I]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6164 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F6164 z:=by
 have h:=pay ⟨39700191,26460310,-32543374,10870631,15460652,-26331142,-15722110,181975,5120082,3432592,614517,290311,5038,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb63k8⟩⟩
 dsimp only [F6164,holds,coords,R6164,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb404k1:Rules53 .p 1024 ⟨33125054,22921620,-29015643,5742490,17682996,-23425346,-5676560,0,2194633,4,592921,3790004,-8394844,0,320078,656517,858756⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.pay.pos
  have E:=h.q.hv.1
  have F:=h.q.hL
  have G:=h.bi
  have I:=h.q.he.1
  have J:=h.q.hX
  have M:=h.q.hi
  have Q:=h.q.he.2
  have S:=h.limit
  have U:=h.q.hr
  have V:=h.q.hv.2
  have x:=h.pay.pole.1
  have YA:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,n,P,kz,d,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,C,N,f⟩|⟨B,C,N,f,YB⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩
  ·rcases h.vCases with K|⟨K,l,YL,YK,YJ,YI⟩
   ·rcases h.ucJ with ⟨O,R⟩|⟨O,R⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩
    ·linarith only[A,G,D,re,ue,n,P,d,B,C,N,f,K,O]
    ·rcases ubS h.q.hp (by decide) (0) with g|g
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
      ·linarith only[A,M,G,YA,D,re,o,P,B,C,N,f,K,O]
      ·linarith only[A,M,G,D,S,re,o,ya,P,B,C,N,f,K,O,j]
     ·linarith only[A,Q,M,G,YA,D,o,P,C,N,f,K,O,g]
    ·linarith only[A,Q,M,G,D,o,P,B,C,N,f,K,O,R,m]
    ·linarith only[A,Q,M,G,D,o,P,B,C,N,f,K,O,R,m]
    ·linarith only[A,Q,M,G,D,o,P,B,C,N,f,K,O,R,m]
    ·linarith only[A,E,G,D,o,s,P,B,C,N,f,O,R,m,W]
    ·linarith only[A,E,G,YA,o,s,P,B,C,N,f,O,R,m,W]
   ·linarith only[A,M,G,D,x,un,s,n,kz,B,C,N,f,K]
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with K|K
   ·linarith only[A,M,G,D,x,un,ue,n,P,d,B,C,N,YB]
   ·linarith only[A,Q,M,G,D,S,o,ya,s,n,P,B,C,N,YB,K]
  ·rcases h.noGPay with K|⟨K,l⟩|K
   ·linarith only[I,E,V,h.b0,YA,az,hz.hw,B,K]
   ·rcases h.cash67 with O|⟨O,R⟩
    ·linarith only[K,O]
    ·linarith only[A,F,J,I,M,E,U,G,av,yn,ya,P,B,C,K,R]
   ·rcases h.ucJ with ⟨O,R⟩|⟨O,R⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩
    ·linarith only[A,F,J,I,E,G,av,s,n,P,az,B,C,K,R]
    ·linarith only[A,F,J,M,G,S,un,o,uv,s,n,B,C,K,R]
    ·linarith only[A,F,J,I,E,V,U,G,S,o,P,B,C,O,W]
    ·linarith only[A,F,J,Q,E,G,S,un,o,s,n,P,B,C,W]
    ·linarith only[A,F,J,E,V,U,G,o,s,P,B,C,O,m,W]
    ·rcases h.vCases with g|⟨g,YD,YH,YG,YF,YE⟩
     ·rcases h.zero67 with j|j|j|⟨j,YC⟩|j|j|j
      ·linarith only[O,j]
      ·linarith only[R,j]
      ·linarith only[A,F,J,I,E,V,U,G,S,o,P,B,C,O,j]
      ·linarith only[A,F,J,U,G,S,o,s,P,B,C,O,g,j,YC]
      ·linarith only[A,F,J,I,E,V,U,G,o,P,B,C,O,W,j]
      ·linarith only[A,F,J,U,G,S,o,s,P,hz.hw,B,C,O,g,j]
      ·linarith only[A,F,J,I,E,V,U,G,S,o,P,B,C,O,j]
     ·linarith only[A,F,J,I,M,G,x,un,n,B,C,K,W,g,YD]
    ·linarith only[A,F,J,M,G,S,un,o,uv,s,n,B,C,K,W]
  ·rcases h.noGPay with K|⟨K,l⟩|K
   ·linarith only[I,E,V,h.b0,YA,az,hz.hw,B,K]
   ·linarith only[A,F,J,I,E,U,G,h.pay.floor,av,s,n,P,B,N,l]
   ·linarith only[A,F,J,I,E,U,G,o,s,n,P,az,B,N,K]
  ·rcases h.noGPay with K|⟨K,l⟩|K
   ·linarith only[I,E,V,h.b0,YA,az,hz.hw,B,K]
   ·linarith only[A,F,J,I,E,U,G,h.pay.floor,av,s,n,P,B,C,l]
   ·linarith only[A,F,J,I,E,G,x,o,av,s,n,P,B,C,K]
  ·rcases h.noGPay with K|⟨K,l⟩|K
   ·linarith only[A,F,Q,M,G,D,o,uk,s,kz,d,B,C,N]
   ·linarith only[A,F,M,G,D,av,uk,s,kz,d,B,C,N,K,l]
   ·linarith only[A,F,Q,M,G,YA,D,o,uk,s,d,B,C,N]
  ·linarith only[A,F,J,Q,M,G,D,o,uk,s,kz,d,B,N]
  ·linarith only[A,F,J,Q,M,G,YA,D,o,uk,s,d,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 N d hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,S,n,j,O,P,f,m,o,V,W,g,M,x⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.he.2
  have E:=h.pay.pos
  have J:=h.q.hi
  have K:=h.q.hX
  have Q:=h.bi
  have R:=h.q.hL
  have U:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,B⟩|⟨C,B,I⟩|⟨C,B,I⟩|⟨C,B⟩
  ·rcases hf with F|F
   ·linarith only[R,K,D,J,U,Q,h.so,E,A,O,f,M,N,B,F]
   ·linarith only[R,K,D,J,h.q.hv.1,Q,h.so,E,A,P,V,W,M,N,C,B,F]
  ·linarith only[R,K,D,J,Q,h.so,E,A,S,O,M,gr,her,B,I]
  ·rcases hf with F|F
   ·linarith only[K,D,J,U,Q,h.so,E,A,O,M,N,C,B,I,F]
   ·linarith only[K,D,J,Q,h.so,E,A,S,P,M,N,her,C,B,I,F]
  ·linarith only[R,K,D,J,U,Q,A,h.pay.floor,O,P,M,hw,gr,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,g,um,R,W,f,uk,ur,s,m,n,ay,d,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.q.hi
  have E:=h.q.hc
  have N:=h.so
  have O:=h.bi
  have P:=h.pay.pole.1
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,J⟩|⟨D,J,K,Q⟩|⟨D,J,K,Q⟩|⟨D,J,K⟩
   ·rcases nu with F|F
    ·linarith only[E,B,C,S,O,N,A,R,f,m,n,U,hs,hL,hX,D,J,F]
    ·linarith only[E,B,C,O,N,A,R,W,U,o,hs,hL,hX,D,J,F]
   ·rcases nu with F|F
    ·linarith only[E,B,C,S,O,N,A,R,f,m,n,U,hs,D,J,K,Q,F]
    ·linarith only[E,B,C,O,N,A,R,W,U,o,hs,D,J,K,Q,F]
   ·rcases nu with F|F
    ·linarith only[E,B,C,S,O,N,A,R,f,m,n,U,hs,D,J,K,Q,F]
    ·linarith only[E,B,C,O,N,A,R,W,U,o,hs,D,J,K,Q,F]
   ·rcases nu with F|F
    ·linarith only[E,B,C,O,N,A,P,g,f,s,hs,rv,lmu,xmu,I,K,F]
    ·rcases uca nuq with j|⟨j,YE⟩
     ·linarith only[E,B,C,O,N,A,R,W,o,hs,I,D,J,K,F,j]
     ·rcases h.vCases with V|⟨V,YD,YC,YB,YA,x⟩
      ·linarith only[E,B,C,O,N,A,P,l,s,hs,I,D,J,K,V]
      ·linarith only[E,B,C,O,N,A,P,hs,rv,I,D,J,K,V,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[B,C,S,O,N,A,P,f,m,n,d,hs,hX,lmu,xmu,I,y,D]
   ·linarith only[B,C,O,N,A,R,W,s,d,hs,rv,lmu,xmu,I,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.2
  have C:=h.q.hv.1
  have D:=h.pay.pos
  have E:=h.q.hv.2
  have F:=h.q.hL
  have J:=h.q.hX
  have M:=h.q.hc
  have P:=high.w2
  have Q:=h.pay.pole.1
  have R:=h.q.hi
  have S:=h.bi
  have x:=h.so
  have d:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨K,N,W,YH⟩|⟨K,N,W⟩|⟨K,N,W⟩|⟨K,N⟩|⟨K,N,W,YH⟩|⟨K,N,W⟩|⟨K,N,W,_⟩|⟨K,N⟩
   ·linarith only[C,E,h.q.ha,d,x,hg,hw,A,K]
   ·linarith only[C,E,h.q.ha,d,x,hg,hw,A,K]
   ·rcases h.vCases with O|⟨O,l,YE,YM,YQ,YP⟩
    ·linarith only[M,J,B,C,d,D,Q,s,av,hg,hw,A,la,K,N,W]
    ·linarith only[hg,hw,A,K,l,YM]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
    ·linarith only[M,F,J,B,R,C,d,D,Q,s,av,hg,A,la,K,N]
    ·linarith only[M,F,J,B,R,C,S,x,D,s,av,ya,hg,A,K,N,O]
   ·rcases ubS h.q.hp (by decide) (409) with O|O
    ·rcases h.vCases with V|⟨V,j,YC,n,YF,YK⟩
     ·rcases step53 i (0) with U|U
      ·linarith only[B,C,h.q.ha,d,hg,A,la,K,O,U]
      ·linarith only[M,B,C,x,D,s,av,yn,ya,hg,A,la,K,N,W,YH,U]
     ·linarith only[B,hg,A,K,O,j,n]
    ·linarith only[M,B,R,E,S,x,D,Q,uv,I,K,N,W,YH,O]
   ·rcases ubS h.q.hp (by decide) (358) with O|O
    ·rcases h.vCases with V|⟨V,j,YC,n,YF,YK⟩
     ·rcases ubS h.q.hp (by decide) (357) with U|U
      ·linarith only[B,C,E,h.q.ha,d,x,hg,A,K,U]
      ·rcases h.cash67 with YJ|⟨YJ,YO⟩
       ·linarith only[M,F,B,R,d,D,s,hg,A,la,K,N,W,V,U,YJ]
       ·linarith only[M,F,B,R,C,d,D,av,hg,A,la,K,N,W,O,YJ]
     ·linarith only[B,hg,A,K,O,j,n]
    ·rcases h.cash67 with V|⟨V,j⟩
     ·rcases h.vCases with U|⟨U,f,g,m,YI,YL⟩
      ·linarith only[M,F,B,R,S,x,D,s,I,K,N,W,O,V,U]
      ·linarith only[M,F,R,E,S,D,Q,ie,A,I,K,N,W,O,f,YL]
     ·linarith only[M,F,B,R,S,x,D,uv,A,I,K,N,W,O,V,j]
   ·linarith only[M,J,B,C,E,S,Q,h.pay.floor,av,A,P,lm,I,K,N,W]
   ·rcases se I K with ⟨O,l⟩|O
    ·simp only at l
     rcases h.vCases with V|⟨V,j,YC,n,YF,YK⟩
     ·rcases h.ubv high with ⟨U,f⟩|⟨U,f,g,m⟩|⟨U,f,g,m⟩|⟨U,f,g,m,YI⟩|⟨U,f,g,m,YI⟩
      ·linarith only[M,F,J,B,C,E,S,h.pay.floor,av,A,P,lm,I,K,N,f]
      ·linarith only[M,F,J,B,C,E,S,s,A,P,I,K,N,U,f,m]
      ·linarith only[M,F,J,B,S,s,yn,ya,A,lm,I,K,N,V,U,f,m]
      ·linarith only[M,F,J,C,E,S,s,ie,A,lm,I,K,N,U,f,m]
      ·linarith only[M,F,J,C,E,S,s,ie,A,lm,I,K,N,U,f,m]
     ·rcases h.ubv high with ⟨U,f⟩|⟨U,f,g,m⟩|⟨U,f,g,m⟩|⟨U,f,g,m,YI⟩|⟨U,f,g,m,YI⟩
      ·linarith only[YF,U]
      ·linarith only[M,F,J,B,E,S,Q,A,P,I,K,N,V,j,YK,m]
      ·linarith only[B,R,P,V,j,g]
      ·linarith only[ie,P,V,j,f]
      ·linarith only[ie,P,V,j,f]
    ·rcases h.ubv high with ⟨V,j⟩|⟨V,j,YC,n⟩|⟨V,j,YC,n⟩|⟨V,j,YC,n,YF⟩|⟨V,j,YC,n,YF⟩
     ·linarith only[M,F,J,B,C,E,S,h.pay.floor,av,A,P,lm,I,N,O,j]
     ·linarith only[M,F,J,B,C,E,S,s,A,P,I,N,O,V,YC,n]
     ·linarith only[M,F,J,B,E,S,s,uv,A,P,high.w5,I,N,O,V,n]
     ·linarith only[M,F,J,C,E,S,s,ie,A,lm,I,N,O,V,j,n]
     ·linarith only[M,F,J,C,E,S,s,ie,A,lm,I,N,O,V,j,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[F,J,B,R,S,D,Q,s,av,A,P,lm,la,I,YD,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨o,YB⟩|⟨o,YB,YA,YG⟩|⟨o,YB,YA,YG⟩|⟨o,YB,YA,YG,YN⟩|⟨o,YB,YA,YG,YN⟩
   ·rcases hb3 I with O|⟨O,l,YE⟩|O
    ·linarith only[F,J,B,R,C,d,x,D,av,cm,A,la,I,y,o,O]
    ·linarith only[B,R,d,x,D,av,cm,A,lm,la,I,y,o,O,l,YE]
    ·linarith only[F,J,B,C,E,S,h.pay.floor,av,cm,A,P,lm,I,y,YB,O]
   ·rcases hb3 I with O|⟨O,l,YE⟩|O
    ·linarith only[F,J,B,R,d,D,s,av,yn,ya,cm,A,la,I,y,o,O]
    ·linarith only[B,R,S,D,un,s,av,cm,A,P,I,y,YA,O,l,YE]
    ·linarith only[F,J,B,C,E,S,s,cm,A,P,I,y,o,YA,YG,O]
   ·rcases hb3 I with O|⟨O,l,YE⟩|O
    ·linarith only[F,J,B,C,d,x,h.pay.floor,s,cm,A,I,y,o,YB,YA,O]
    ·linarith only[B,R,C,d,D,un,s,av,cm,A,la,I,y,O,l,YE]
    ·linarith only[F,J,B,E,S,s,uv,cm,A,P,high.w5,I,y,o,YG,O]
   ·linarith only[F,J,E,S,x,D,s,cm,ie,A,lm,I,y,o,YB,YA]
   ·linarith only[F,J,E,S,x,D,s,cm,ie,A,lm,I,y,o,YB,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[F,J,B,R,S,D,Q,s,av,cm,A,P,lm,la,YD,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6179 (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F6179 z:=by
 have h:=pay ⟨33125054,22921620,-29015643,5742490,17682996,-23425346,-5676560,0,2194633,4,592921,3790004,-8394844,0,320078,656517,858756⟩ ⟨by decide,by decide,by decide,cast76xb404k1⟩
 dsimp only [F6179,holds,coords,R6179,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa235k1:MixRules62 .aux 16 ⟨42282144,40032508,-22565415,11306364,14351114,-12928632,-2226036,1124820,6407907,-1445978,606918,4937690,-13380731,2302266,1466436,87588,166298⟩ 383710:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,g,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.hi
  have E:=h.pay.pos
  have G:=h.bi
  have I:=h.q.hL
  have J:=h.q.he.1
  have K:=h.q.hX
  have N:=h.cz
  have P:=h.limit
  have V:=h.q.hr
  have x:=h.pay.pole.1
  have YE:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,o,R,kz,YG,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨D,F,U,S⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩
  ·rcases uqn (mix) D (by decide) with ⟨YA,O,YD,m⟩|⟨YA,O,YD,m,YC⟩
   ·rcases h.neg hz with M|⟨M,W⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
     ·rcases h.ucJ with ⟨Q,d⟩|⟨Q,d⟩|⟨Q,d,YB,YF⟩|⟨Q,d,YB,YF⟩|⟨Q,d,YB,YF⟩|⟨Q,d,YB,YF⟩|⟨Q,d,YB,YF⟩
      ·linarith only[A,C,V,h.q.hs,G,N,E,re,un,uk,g,o,F,U,S,m,Q]
      ·linarith only[A,C,B,h.q.hs,G,N,E,un,n,g,o,D,F,U,S,m,M]
      ·linarith only[A,C,G,N,E,un,n,ay,ez,o,D,F,U,S,m,f,d,YB]
      ·linarith only[A,C,G,N,E,n,ay,ez,R,D,F,U,S,m,f,Q,d,YB]
      ·linarith only[A,C,G,N,E,n,ay,ez,R,D,F,U,S,m,f,Q,d,YB]
      ·linarith only[A,C,G,N,n,ay,ez,R,D,F,U,S,m,f,Q,d,YB,YF]
      ·linarith only[A,C,G,N,n,ay,ez,R,D,F,U,S,m,f,Q,d,YB,YF]
     ·rcases step53 e (0) with Q|Q
      ·linarith only[A,C,h.b0,h.so,N,E,P,n,ya,o,kz,D,F,U,S,m,f,Q]
      ·linarith only[A,C,B,G,N,E,n,o,R,D,F,U,S,m,M,f,Q]
    ·linarith only[A,C,B,V,G,N,E,x,un,g,o,YG,F,U,S,m,M]
   ·rcases h.ucJ with ⟨M,W⟩|⟨M,W⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩
    ·linarith only[A,C,V,h.q.hs,G,E,re,un,g,o,D,F,U,S,m,YC,M]
    ·linarith only[A,C,B,V,G,E,un,n,g,o,R,kz,F,U,S,m,YC]
    ·linarith only[A,YE,C,B,G,E,n,ay,R,D,F,U,S,m,YC,M,W,s]
    ·linarith only[A,YE,C,B,G,E,n,ay,R,D,F,U,S,m,YC,M,W,s]
    ·linarith only[A,YE,C,B,G,E,n,ay,R,D,F,U,S,m,YC,M,W,s]
    ·linarith only[A,C,B,G,n,ay,R,az,D,F,U,S,m,YC,M,W,s,j]
    ·linarith only[A,B,G,h.so,n,ay,R,az,D,F,U,S,m,YC,M,W,s,j]
  ·rcases uhz (mix) D (by decide) with ⟨YA,O⟩|⟨YA,O,YD⟩
   ·rcases h.ucJ with ⟨M,W⟩|⟨M,W⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩
    ·linarith only[A,I,K,J,C,G,N,E,un,g,o,R,az,hz.hw,D,F,O,W]
    ·linarith only[A,I,K,B,G,N,h.pay.floor,P,un,n,ay,rb,ez,o,D,F,O,W]
    ·linarith only[A,I,K,J,C,B,G,N,P,n,g,ay,R,D,F,O,M,j]
    ·linarith only[A,I,K,C,V,G,N,P,re,un,n,g,o,R,D,F,O,j]
    ·linarith only[A,I,K,J,C,B,h.q.ha,G,N,n,g,R,D,F,O,M,s,j]
    ·rcases h.noGPay with f|⟨f,YI⟩|f
     ·rcases h.neg hz with Q|⟨Q,d⟩
      ·rcases h.zero67 with l|l|l|⟨l,YH⟩|l|l|l
       ·linarith only[M,l]
       ·linarith only[W,l]
       ·linarith only[A,I,K,J,C,B,G,N,P,n,g,ay,R,D,F,O,M,l]
       ·linarith only[A,I,K,J,C,B,V,G,N,P,n,g,R,D,F,O,M,YH]
       ·linarith only[A,I,K,J,C,B,V,G,N,n,g,R,D,F,O,M,j,l]
       ·linarith only[A,I,K,J,C,B,V,G,N,P,n,g,R,D,F,O,M,l]
       ·linarith only[A,I,K,J,C,B,V,G,N,P,n,g,R,D,F,O,M,l]
      ·linarith only[A,I,K,J,B,G,N,E,un,n,g,o,D,F,O,j,f,Q]
     ·linarith only[M,f]
     ·rcases h.zero67 with Q|Q|Q|⟨Q,d⟩|Q|Q|Q
      ·linarith only[M,Q]
      ·linarith only[W,Q]
      ·linarith only[A,I,K,J,C,B,G,N,P,n,g,ay,R,D,F,O,M,Q]
      ·linarith only[A,I,K,J,C,B,V,G,N,P,n,g,R,D,F,O,M,d]
      ·linarith only[A,I,K,J,C,B,V,G,N,n,g,R,D,F,O,M,j,Q]
      ·linarith only[A,I,K,J,C,B,V,G,N,P,n,g,R,D,F,O,M,Q]
      ·linarith only[A,I,K,J,C,B,V,G,N,P,n,g,R,D,F,O,M,Q]
    ·rcases h.noGPay with f|⟨f,YI⟩|f
     ·linarith only[A,I,K,J,G,N,E,P,un,n,ay,o,R,D,F,O,j,f]
     ·linarith only[M,f]
     ·linarith only[A,I,K,C,G,N,P,un,n,ue,ay,o,R,D,F,O,j,f]
   ·linarith only[A,I,K,C,G,E,x,un,ue,g,o,R,hz.hw,D,F,O,YD]
  ·obtain ⟨YA,O⟩:=ugc (mix) D (by decide)
   linarith only[A,I,K,J,B,V,h.q.ha,G,N,h.pay.floor,n,av,g,rb,R,D,F,O]
  ·obtain ⟨YA,O⟩:=ugT (mix) D (by decide)
   linarith only[A,I,K,J,B,h.q.hv.2,G,N,h.pay.floor,n,g,rb,o,R,az,D,F,O]
  ·rcases uqo (mix) D (by decide) with ⟨YA,O,YD⟩|⟨YA,O,YD⟩|⟨YA,O⟩
   ·rcases ubS h.q.hp (by decide) (1) with M|M
    ·linarith only[B,ez,YG,D,M]
    ·linarith only[A,I,C,G,h.so,N,E,x,n,uk,g,kz,F,YA,O,YD,M]
   ·linarith only[A,I,K,YE,C,G,E,x,n,uk,g,kz,YG,D,F,O,YD]
   ·linarith only[A,I,K,YE,C,G,N,E,x,n,uk,g,kz,YG,F,YA,O]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 o g hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,V,uk,ur,ue,j,ya,l,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have E:=h.q.hL
  have F:=h.q.hi
  have J:=h.q.hX
  have M:=h.q.hv.1
  have N:=h.cz
  have P:=h.so
  have S:=h.b0
  have W:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside o hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  rcases cost with ⟨D,I⟩|⟨D,I⟩|⟨D,I,f⟩|⟨D,I,f⟩|⟨D,I⟩
  ·rcases ulh (ucN mix hp) D (by decide) with ⟨U,R⟩|⟨U,R,Q⟩
   ·rcases hf with K|K
    ·linarith only[E,J,C,F,h.bi,P,N,B,A,V,uk,j,l,m,o,g,I,R,K]
    ·rcases ubS h.q.hp (by decide) (9) with O|O
     ·linarith only[E,J,C,M,W,S,P,N,B,A,V,j,m,o,D,I,R,K,O]
     ·linarith only[E,J,C,F,M,W,S,P,N,B,A,V,j,m,o,I,R,K,O]
   ·rcases hf with K|K
    ·linarith only[E,J,C,F,S,P,N,B,A,s,V,l,m,o,g,I,U,Q,K]
    ·rcases ubS h.q.hp (by decide) (9) with O|O
     ·linarith only[E,J,C,M,S,P,N,B,A,un,V,j,m,o,D,I,Q,K,O]
     ·linarith only[E,J,C,F,M,S,P,N,B,A,s,V,j,m,I,U,Q,K,O]
  ·obtain ⟨U,R,Q⟩:=uet (ucN mix hp) D (by decide)
   rcases hf with K|K
   ·linarith only[E,J,C,F,S,P,N,B,A,s,uv,j,m,o,D,I,Q,K]
   ·rcases h.far1 o more D with O|O
    ·rcases ubS h.q.hp (by decide) (8) with d|d
     ·linarith only[E,C,M,W,S,P,N,B,A,V,j,m,o,D,I,Q,K,O,d]
     ·rcases h.bucket o with n|⟨n,x⟩|⟨n,x⟩|⟨n,x⟩
      ·linarith only[h.q.hc,E,C,F,S,P,N,B,A,s,V,j,D,I,Q,K,O,d,n]
      ·linarith only[E,C,F,M,W,S,P,N,B,A,V,j,D,I,Q,K,O,n,x]
      ·linarith only[E,C,F,M,W,S,P,N,B,A,V,j,m,D,I,Q,K,O,n]
      ·linarith only[E,C,F,M,W,S,P,N,B,A,V,j,D,I,Q,K,O,n,x]
    ·linarith only[E,J,C,F,M,W,S,P,N,B,A,V,j,m,D,I,Q,K,O]
  ·rcases umh (ucN mix hp) D (by decide) with ⟨U,R,Q⟩|⟨U,R⟩
   ·rcases hf with K|K
    ·linarith only[J,C,F,S,P,N,B,A,s,V,l,m,o,g,D,f,R,Q,K]
    ·linarith only[J,C,F,S,P,N,B,A,s,V,j,m,ef,her,D,f,R,Q,K]
   ·linarith only[E,J,C,F,h.bi,N,B,A,s,V,l,m,g,hw,gr,her,f,U,R]
  ·obtain ⟨U,R⟩:=uqh (ucN mix hp) D (by decide)
   linarith only[E,J,C,F,h.q.hv.2,h.bi,N,A,h.pay.floor,s,V,j,m,hw,gr,her,D,f,R]
  ·obtain ⟨U,R⟩:=uqi (ucN mix hp) D (by decide)
   linarith only[E,J,C,F,h.q.hv.2,h.bi,N,A,h.pay.floor,s,V,j,m,hw,gr,her,D,I,R]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev j d hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,S,f,m,uk,ur,s,U,l,ay,n,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.q.hi
  have E:=h.q.hc
  have J:=h.pay.pole.1
  have K:=h.cz
  have N:=h.so
  have O:=h.b0
  have P:=h.q.hv.2
  have V:=h.q.hv.1
  have g:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step j with D|D
  ·specialize eqn D
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 D
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with I|I
    ·rcases ubS h.q.hp (by decide) (8) with F|F
     ·linarith only[E,B,C,V,g,O,N,K,A,J,m,U,j,hk,hL,hX,wx0,wx1,wx3,I]
     ·linarith only[E,C,O,N,K,A,J,S,f,U,d,hk,hL,hX,D,wx1,wx3,F]
    ·linarith only[E,B,C,P,O,N,K,A,S,f,U,j,hk,hL,hX,wx0,wx1,wx3,I]
   ·rcases nu with I|I
    ·linarith only[E,B,C,V,g,O,N,K,A,J,m,U,j,hk,wx0,wx1,wx2,wx3,wx7,I]
    ·linarith only[E,B,C,P,O,N,K,A,S,f,U,j,hk,wx0,wx1,wx2,wx3,wx7,I]
   ·rcases nu with I|I
    ·rcases ubS h.q.hp (by decide) (5) with F|F
     ·linarith only[B,V,P,g,j,hs,wx0,I,F]
     ·linarith only[E,B,C,O,N,K,A,J,S,m,U,hk,D,wx0,wx1,wx2,wx3,wx7,I,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (4) with F|F
     ·rcases ubS h.q.hp (by decide) (3) with Q|Q
      ·linarith only[E,B,P,O,N,K,A,S,m,U,ay,j,hk,wx0,wx1,wx2,wx3,wx7,I,Q]
      ·linarith only[E,B,C,O,N,K,A,S,f,U,d,hk,D,wx1,wx2,wx3,wx7,Q]
     ·rcases ubS h.q.hp (by decide) (3) with Q|Q
      ·linarith only[E,B,P,O,N,K,A,S,f,j,hk,wx0,wx1,wx2,wx3,wx7,I,F,Q]
      ·linarith only[E,B,C,O,N,K,A,S,f,d,hk,D,wx1,wx2,wx3,wx7,F,Q]
   ·rcases nu with I|I
    ·linarith only[E,B,C,V,O,N,K,A,J,x,m,s,U,hk,lmu,xmu,D,wx2,wx5,I]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
     ·linarith only[E,C,h.q.hr,O,N,K,A,re,S,ur,U,hk,rv,D,wx0,wx1,wx2,wx5]
     ·linarith only[E,C,O,N,K,A,h.limit,re,S,s,l,hk,rv,D,wx0,wx1,wx2,wx5,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-48+3*U67≤yT:=by linarith only[y,um67]
   have w71:-64+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with W|W
   ·linarith only[B,C,V,g,O,N,K,A,S,m,U,n,hs,hL,hX,lmu,D,y71,w71,W]
   ·rcases uca nuq with I|⟨I,o⟩
    ·rcases ubS h.q.hp (by decide) (3) with F|F
     ·linarith only[B,P,O,N,K,A,S,m,U,ay,n,hk,lmu,xmu,D,y71,w71,W,I,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (8) with Q|Q
      ·linarith only[B,C,O,N,K,A,J,S,f,U,n,hk,lmu,xmu,D,y71,w71,W,F]
      ·linarith only[B,C,O,N,K,A,h.pay.floor,S,f,l,n,hk,lmu,xmu,D,y71,w71,W,F,Q]
    ·rcases step53 k (2) with F|F
     ·linarith only[C,O,N,K,A,x,S,s,U,n,hk,rv,xmu,D,y71,w71,W,I,o]
     ·linarith only[B,C,h.bi,K,A,x,S,s,U,n,hk,rv,xmu,D,y71,w71,I,o,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.2
  have D:=h.pay.pos
  have I:=h.q.hX
  have J:=h.q.hc
  have K:=h.cz
  have M:=h.q.hL
  have N:=h.q.hi
  have P:=h.q.hv.2
  have R:=h.pay.pole.1
  have V:=h.b0
  have n:=h.bi
  have s:=high.w2
  have g:=h.q.he.1
  have l:=h.q.ha
  have YD:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YJ⟩|⟨F,YJ⟩|⟨F,YJ⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨E,O,Q,YM⟩|⟨E,O,Q⟩|⟨E,O,Q⟩|⟨E,O⟩|⟨E,O,Q,YM⟩|⟨E,O,Q⟩|⟨E,O,Q,_⟩|⟨E,O⟩
   ·obtain ⟨m,o,W,YO⟩:=compatibleMain67x0 (extra) E (by decide)
    linarith only[B,P,l,V,YD,hg,hw,A,E]
   ·obtain ⟨m,o,W⟩:=compatibleMain67x1 (extra) E (by decide)
    linarith only[B,P,l,V,YD,hg,hw,A,E]
   ·obtain ⟨m,o,W⟩:=uqj (extra) E (by decide)
    linarith only[J,I,C,B,V,K,D,R,x,av,yn,hg,hw,A,la,E,O,Q,W]
   ·obtain ⟨m,o⟩:=uqk (extra) E (by decide)
    linarith only[J,M,I,C,N,B,V,K,D,R,x,av,yn,hg,A,la,E,O,o]
   ·obtain ⟨m,o,W,YO⟩:=uql (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (6) with U|U
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[J,C,N,B,V,K,D,R,av,yn,hg,A,la,E,O,Q,YM,YO,U]
     ·linarith only[C,B,P,V,YD,ya,hg,A,E,U,S]
    ·linarith only[J,N,V,YD,K,D,R,x,uv,ay,ie,A,F,E,O,Q,YM,YO,U]
   ·obtain ⟨m,o,W⟩:=uqm (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (5) with U|U
    ·rcases step53 i (0) with S|S
     ·linarith only[C,B,l,V,hg,A,la,E,U,S]
     ·rcases ubS h.q.hp (by decide) (4) with f|f
      ·linarith only[C,B,P,l,hg,lm,f]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with d|d
       ·rcases step53 b (0) with YG|YG
        ·rcases step53 k (9) with YN|YN
         ·linarith only[B,P,V,YD,ie,E,f,YN]
         ·linarith only[J,M,C,P,K,D,R,av,yn,A,F,O,Q,m,W,S,f,YG,YN]
        ·linarith only[J,M,C,B,K,D,x,av,yn,hg,A,la,E,O,Q,W,S,f,YG]
       ·linarith only[C,B,P,V,YD,ya,hg,A,E,U,d]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[J,M,g,N,n,K,D,x,av,ay,ie,A,F,E,O,Q,W,U,S]
     ·rcases step53 e (0) with f|f
      ·linarith only[J,M,N,B,V,YD,K,D,x,av,ya,hg,A,E,O,Q,W,S,f]
      ·rcases h.vCases with d|⟨d,YP,Yo,Yn,Ym,Yj⟩
       ·linarith only[J,M,N,V,YD,K,D,um,x,F,E,O,Q,W,U,S,f,d]
       ·linarith only[ya,S,YP]
   ·obtain ⟨m,o,W,_⟩:=uiO (extra) E (by decide)
    rcases h.ubv high with ⟨U,j⟩|⟨U,j,YI,YE⟩|⟨U,j,YI,YE⟩|⟨U,j,YI,YE,YR⟩|⟨U,j,YI,YE,YR⟩
    ·linarith only[J,I,C,N,n,K,D,uv,av,ay,A,s,lm,F,E,O,Q,W,j]
    ·rcases ubS h.q.hp (by decide) (4) with S|S
     ·linarith only[C,B,P,l,hg,lm,S]
     ·rcases step53 i (0) with f|f
      ·rcases ubS h.q.hp (by decide) (5) with d|d
       ·linarith only[J,I,B,n,K,un,x,av,yn,hg,A,E,O,Q,W,YI,YE,f,d]
       ·linarith only[J,I,V,n,K,x,ay,ie,A,F,E,O,Q,W,U,j,YI,YE,d]
      ·linarith only[J,I,C,P,n,K,D,x,yn,A,F,E,O,Q,W,U,j,S,f]
    ·rcases h.ueM high with ⟨S,YA⟩|S|⟨S,YA,YH,YC⟩|⟨S,YA,YH,YC⟩
     ·linarith only[U,S]
     ·rcases ubS h.q.hp (by decide) (4) with f|f
      ·linarith only[C,P,l,hg,lm,j,f]
      ·rcases ubS h.q.hp (by decide) (5) with d|d
       ·rcases h.vCases with YG|⟨YG,Yf,YW,YV,YU,YT⟩
        ·linarith only[J,I,C,N,n,K,x,yn,A,lm,F,E,O,Q,W,U,YE,d,YG]
        ·linarith only[C,hg,A,s,YI,d,YG]
       ·linarith only[N,A,s,F,j,YI,S,d]
     ·linarith only[J,I,N,n,K,x,ay,ie,A,F,E,O,Q,W,U,j,YA,YH,YC]
     ·rcases ubS h.q.hp (by decide) (5) with f|f
      ·linarith only[C,P,hg,lm,j,YA,f]
      ·linarith only[J,I,C,N,n,K,D,x,ay,A,s,high.w5,F,E,O,Q,W,U,f]
    ·linarith only[J,I,g,B,n,K,x,ay,ie,A,lm,F,E,O,Q,W,U,j,YE]
    ·linarith only[J,I,g,B,n,K,x,ay,ie,A,lm,F,E,O,Q,W,U,j,YE]
   ·obtain ⟨m,o⟩:=ued (extra) E (by decide)
    rcases se F E with ⟨U,j⟩|U
    ·simp only at j
     rcases h.ubv high with ⟨S,YA⟩|⟨S,YA,YH,YC⟩|⟨S,YA,YH,YC⟩|⟨S,YA,YH,YC,YQ⟩|⟨S,YA,YH,YC,YQ⟩
     ·linarith only[J,M,I,C,n,K,D,h.pay.floor,uv,av,ay,A,s,lm,F,E,o,j,YA]
     ·linarith only[J,M,I,N,n,K,un,x,av,yn,A,s,lm,F,E,o,j,YH,YC]
     ·linarith only[J,M,I,C,N,n,K,x,ay,A,s,high.w5,lm,F,E,o,j,S,YC]
     ·linarith only[J,M,I,g,B,n,K,x,ay,ie,A,lm,F,E,o,j,S,YA,YC]
     ·linarith only[J,M,I,g,B,n,K,x,ay,ie,A,lm,F,E,o,j,S,YA,YC]
    ·linarith only[J,M,I,C,P,n,K,R,h.pay.floor,x,av,yn,A,s,lm,F,O,o,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[M,I,C,N,B,V,K,D,R,x,av,yn,A,lm,la,F,YJ,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases h.ubv high with ⟨YB,YF⟩|⟨YB,YF,YL,YK⟩|⟨YB,YF,YL,YK⟩|⟨YB,YF,YL,YK,YS⟩|⟨YB,YF,YL,YK,YS⟩
   ·linarith only[M,I,C,N,B,V,YD,K,D,av,yn,cm,A,lm,la,F,y,y2,YB]
   ·rcases hb3 F with m|⟨m,o,W⟩|m
    ·linarith only[M,I,C,N,B,l,V,K,D,x,yn,cm,A,la,F,y,y2,YB,m]
    ·linarith only[N,B,l,V,K,D,x,yn,cm,A,la,F,y,y2,YB,YL,m,o,W]
    ·linarith only[M,I,N,n,K,un,x,av,yn,cm,A,s,lm,F,y,y2,YL,YK,m]
   ·linarith only[M,I,C,N,B,l,V,K,D,x,yn,cm,A,lm,la,F,y,y2,YB]
   ·rcases hb3 F with m|⟨m,o,W⟩|m
    ·linarith only[M,I,B,P,V,YD,K,x,ay,cm,ie,A,F,y,y2,YB,YF,YK,m]
    ·linarith only[B,V,YD,K,D,x,ay,cm,ie,A,lm,F,y,y2,YB,YF,m,o,W]
    ·linarith only[M,I,g,B,n,K,x,ay,cm,ie,A,lm,F,y,y2,YB,YF,YK,m]
   ·linarith only[M,I,g,B,V,YD,K,D,x,ay,cm,ie,A,lm,F,y,y2,YB,YF]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[M,I,C,N,B,V,K,D,R,x,av,yn,A,lm,la,F,YJ,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6198 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤T0 16 z d+C*z.mix):F6198 z:=by
 have h:=pay ⟨42282144,40032508,-22565415,11306364,14351114,-12928632,-2226036,1124820,6407907,-1445978,606918,4937690,-13380731,2302266,1466436,87588,166298⟩ (383710) ⟨by decide,by decide,by decide,cast76xa235k1⟩
 dsimp only [F6198,holds,coords,R6198,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa487k3:Rules53 .p 512 ⟨29907692,24769378,-30917723,6136347,18880960,-25017167,-6230498,0,2317476,44376659,618341,4647934,-8820086,0,337784,908646,790522⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have C:=h.pay.pos
  have E:=h.q.hv.1
  have F:=h.bi
  have I:=h.q.hi
  have J:=h.q.hL
  have K:=h.q.hX
  have N:=h.q.hv.2
  have Q:=h.q.he.2
  have S:=h.q.he.1
  have U:=h.q.hr
  have n:=h.limit
  have YA:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,o,O,kz,YB,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,D,M,f⟩|⟨B,D,M,f,s⟩|⟨B,D⟩|⟨B,D,M⟩|⟨B,D⟩|⟨B,D,M⟩|⟨B,D,M⟩|⟨B,D⟩
  ·rcases h.ucJ with ⟨G,P⟩|⟨G,P⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩
   ·rcases h.uCases with R|⟨R,g,l,d,YD⟩
    ·linarith only[A,S,I,F,C,un,ue,o,O,B,D,M,f,G]
    ·linarith only[A,Q,I,F,C,uv,uk,o,B,D,M,f,G,R]
   ·rcases ubS h.q.hp (by decide) (0) with R|R
    ·rcases h.neg hz with V|⟨V,YC⟩
     ·linarith only[A,h.q.hK,h.b0,F,C,re,un,j,o,O,B,D,M,f]
     ·linarith only[A,I,F,C,re,un,j,o,YB,B,D,M,f,V]
    ·linarith only[A,S,I,F,C,un,j,uv,O,B,D,M,f,R]
   ·linarith only[A,Q,I,F,C,j,x,O,B,D,M,f,G,P,W]
   ·linarith only[A,Q,I,F,C,j,x,O,B,D,M,f,G,P,W]
   ·linarith only[A,Q,I,F,C,j,x,O,B,D,M,f,G,P,W]
   ·linarith only[A,E,F,C,j,x,O,B,D,M,f,G,P,W,m]
   ·linarith only[A,E,F,YA,j,x,O,B,D,M,f,G,P,W,m]
  ·rcases h.ucJ with ⟨G,P⟩|⟨G,P⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩
   ·linarith only[A,S,I,F,C,un,ue,o,O,B,D,M,s,G]
   ·linarith only[A,I,E,U,F,C,un,j,o,O,B,D,M,s]
   ·linarith only[A,Q,I,F,C,j,x,O,B,D,M,s,G,P,W]
   ·linarith only[A,Q,I,F,C,j,x,O,B,D,M,s,G,P,W]
   ·linarith only[A,Q,I,F,C,j,x,O,B,D,M,s,G,P,W]
   ·linarith only[A,E,F,C,j,x,O,B,D,M,s,G,P,W,m]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
    ·linarith only[A,I,F,j,ay,x,O,B,D,M,s,G,P,W,m,R]
    ·linarith only[A,E,F,YA,j,x,O,B,D,M,s,G,P,W,m]
  ·rcases h.noGPay with G|⟨G,P⟩|G
   ·linarith only[S,E,N,h.b0,YA,az,hz.hw,B,G]
   ·linarith only[A,J,K,S,E,N,U,F,h.pay.floor,o,O,az,B,D,P]
   ·rcases h.ucJ with ⟨R,g⟩|⟨R,g⟩|⟨R,g,l,d⟩|⟨R,g,l,d⟩|⟨R,g,l,d⟩|⟨R,g,l,d⟩|⟨R,g,l,d⟩
    ·linarith only[A,J,K,S,E,N,U,F,o,O,az,B,D,G,g]
    ·linarith only[A,J,K,I,F,n,un,j,uv,x,o,B,D,G,g]
    ·linarith only[A,J,K,S,E,N,U,F,n,j,O,B,D,R,d]
    ·linarith only[A,J,K,Q,E,F,n,un,j,x,o,O,B,D,d]
    ·linarith only[A,J,K,E,N,U,F,j,x,O,B,D,R,l,d]
    ·rcases h.zero67 with V|V|V|⟨V,YC⟩|V|V|V
     ·linarith only[R,V]
     ·linarith only[g,V]
     ·linarith only[A,J,K,S,E,N,U,F,n,j,O,B,D,R,V]
     ·linarith only[A,J,K,E,N,U,F,n,j,O,B,D,R,V,YC]
     ·linarith only[A,J,K,E,N,U,F,j,O,hz.hw,B,D,R,d,V]
     ·linarith only[A,J,K,E,N,U,F,n,j,O,hz.hw,B,D,R,V]
     ·linarith only[A,J,K,E,N,U,F,n,j,O,hz.hw,B,D,R,V]
    ·linarith only[A,J,K,I,F,n,un,j,uv,x,o,O,B,D,d]
  ·rcases h.cash67 with G|⟨G,P⟩
   ·linarith only[A,J,K,E,N,U,F,j,rb,x,O,B,M,G]
   ·linarith only[A,J,K,S,I,E,U,F,ur,O,az,B,M,G,P]
  ·rcases h.noGPay with G|⟨G,P⟩|G
   ·linarith only[S,E,N,h.b0,YA,az,hz.hw,B,G]
   ·linarith only[A,J,K,N,U,F,h.pay.floor,av,x,o,O,hz.hw,B,D,P]
   ·linarith only[A,J,K,N,F,re,j,x,o,O,az,hz.hw,B,D,G]
  ·linarith only[A,J,Q,I,F,YA,C,j,uk,x,YB,B,D,M]
  ·linarith only[A,J,K,Q,I,F,YA,C,j,uk,x,YB,B,M]
  ·rcases ubS h.q.hp (by decide) (127) with G|G
   ·linarith only[E,x,YB,B,G]
   ·rcases ubV hb0 (by decide) (-3) with R|R
    ·linarith only[A,J,K,Q,I,F,YA,C,j,uk,x,YB,D,R]
    ·rcases h.cash67 with V|⟨V,YC⟩
     ·linarith only[A,J,K,I,F,YA,C,j,x,kz,B,D,G,V]
     ·linarith only[A,J,K,I,F,YA,C,av,uk,x,B,D,G,V,YC]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F E hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,W,J,D,P,R,Q,V,f,S,U,n,I,m⟩:=h.basics
  have K:=h.pay.pos
  have M:=h.q.hi
  have N:=h.q.hX
  have O:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·linarith only[h.q.hL,N,O,M,h.bi,h.so,K,J,D,Q,I,F,E,gr,A]
  ·linarith only[h.q.hL,N,O,M,h.bi,h.so,K,J,D,I,F,E,gr,A,C]
  ·linarith only[N,O,M,h.bi,K,J,D,I,F,E,ef,gr,B,A,C]
  ·linarith only[h.q.hL,N,h.q.he.2,M,h.bi,h.pay.floor,D,P,R,I,E,hw,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev Q f hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,o,m,W,x,S,d,j,g,U,V,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.q.hc
  have O:=h.so
  have R:=h.q.hv.1
  have n:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with N|N
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,J⟩|⟨F,J,K,P⟩|⟨F,J,K,P⟩|⟨F,J,K⟩
   ·rcases nu with E|E
    ·linarith only[I,C,D,R,O,A,B,S,U,V,Q,hk,hs,hL,hX,F,J,E]
    ·linarith only[I,C,D,n,O,A,m,W,Q,f,hk,hL,hX,F,J,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,R,O,A,B,S,U,V,Q,hk,hs,F,J,K,P,E]
    ·linarith only[I,C,D,n,O,A,m,W,Q,f,hk,F,J,K,P,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,R,O,A,B,S,U,V,Q,hk,hs,F,J,K,P,E]
    ·linarith only[I,C,D,n,O,A,m,W,Q,f,hk,F,J,K,P,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,O,A,B,o,S,j,Q,hk,hs,rv,lmu,xmu,K,E]
    ·linarith only[I,C,D,n,O,A,B,o,j,f,hs,N,F,J,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,D,R,n,O,A,B,S,U,V,s,hs,hX,lmu,xmu,N,y,F]
   ·linarith only[C,D,n,O,A,B,W,j,s,hs,rv,lmu,xmu,N,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.1
  have B:=high.eq
  have C:=h.pay.pos
  have D:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hL
  have K:=h.q.hX
  have M:=h.q.hv.1
  have P:=high.w2
  have S:=h.bi
  have U:=h.pay.pole.1
  have V:=h.b0
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with N|⟨N,m⟩|⟨N,m⟩|⟨N,m⟩
  ·specialize one N
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,J,O,YB⟩|⟨E,J,O⟩|⟨E,J,O⟩|⟨E,J⟩|⟨E,J,O,YB⟩|⟨E,J,O⟩|⟨E,J,O,_⟩|⟨E,J⟩
   ·linarith only[M,h.q.hv.2,h.q.ha,V,j,hg,hw,B,E]
   ·linarith only[M,h.q.hv.2,h.q.ha,V,j,hg,hw,B,E]
   ·linarith only[F,K,M,V,j,C,o,av,hg,s,hw,B,la,E,J,O]
   ·linarith only[F,I,K,A,D,M,V,C,U,o,av,hg,B,la,E,J]
   ·rcases h.cash67 with R|⟨R,n⟩
    ·linarith only[F,A,D,V,j,C,o,yn,ya,hg,s,B,E,J,O,YB,R]
    ·rcases h.uCases with Q|⟨Q,f,YC,l,YH⟩
     ·linarith only[F,A,D,V,C,yn,ya,hg,s,B,la,E,J,O,YB,R,Q]
     ·linarith only[F,A,D,M,V,j,C,uv,hg,B,E,J,O,YB,R,YC]
   ·rcases ubS h.q.hp (by decide) (179) with R|R
    ·rcases step53 e (0) with Q|Q
     ·linarith only[M,h.q.ha,V,j,hg,s,B,E,R,Q]
     ·rcases h.cash67 with x|⟨x,YJ⟩
      ·linarith only[F,I,D,V,C,o,av,yn,ya,hg,B,la,E,J,O,Q,x]
      ·linarith only[F,I,D,M,V,j,C,av,hg,B,la,E,J,O,Q,x]
    ·rcases h.cash67 with Q|⟨Q,f⟩
     ·rcases ubS h.q.hp (by decide) (180) with x|x
      ·linarith only[F,I,A,D,S,j,C,o,s,N,E,J,O,R,Q]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with YG|YG
       ·linarith only[F,I,A,D,S,h.pay.floor,o,ay,s,B,N,E,J,O,Q,x,YG]
       ·linarith only[F,I,A,D,S,j,C,o,s,N,E,J,O,Q,x]
     ·rcases h.uCases with x|⟨x,YJ,YI,YN,YM⟩
      ·linarith only[F,I,A,D,S,j,C,s,N,E,J,O,R,Q,x]
      ·linarith only[F,I,A,D,M,V,j,C,uv,hg,B,E,J,O,Q,YI]
   ·rcases h.ubv high with ⟨R,n⟩|⟨R,n,YE,YA⟩|⟨R,n,YE,YA⟩|⟨R,n,YE,YA,YK⟩|⟨R,n,YE,YA,YK⟩
    ·rcases h.cash67 with Q|⟨Q,f⟩
     ·linarith only[R,Q]
     ·linarith only[F,K,A,D,S,av,s,B,P,g,N,E,J,O,n,f]
    ·linarith only[F,K,A,D,M,S,o,B,P,N,E,J,O,R,n,YA]
    ·linarith only[F,K,D,S,o,s,P,high.w5,g,N,E,J,O,R,n,YA]
    ·linarith only[F,K,A,M,S,o,s,B,g,N,E,J,O,R,n,YA]
    ·linarith only[F,K,A,M,S,o,s,B,g,N,E,J,O,R,n,YA]
   ·rcases se N E with ⟨R,n⟩|R
    ·simp only at n
     rcases h.ubv high with ⟨Q,f⟩|⟨Q,f,YC,l⟩|⟨Q,f,YC,l⟩|⟨Q,f,YC,l,YH⟩|⟨Q,f,YC,l,YH⟩
     ·linarith only[F,I,K,A,S,h.pay.floor,av,yn,ya,s,B,P,g,N,E,J,f]
     ·linarith only[F,I,K,A,D,M,S,o,B,P,N,E,J,Q,f,l]
     ·linarith only[F,I,K,D,S,o,s,P,high.w5,g,N,E,J,Q,f,l]
     ·linarith only[F,I,K,A,M,S,o,s,B,g,N,E,J,Q,f,l]
     ·linarith only[F,I,K,A,M,S,o,s,B,g,N,E,J,Q,f,l]
    ·linarith only[F,I,K,A,S,U,h.pay.floor,av,yn,ya,s,B,P,g,N,J,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[I,K,A,D,V,C,U,o,av,B,P,g,la,N,m,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 N with W|⟨W,d,YD⟩|W
   ·linarith only[I,K,A,D,M,V,C,U,o,av,cm,B,la,N,y,W]
   ·linarith only[A,D,M,C,U,o,av,cm,P,g,la,N,y,W,d,YD]
   ·linarith only[I,K,A,S,U,h.pay.floor,av,yn,ya,cm,s,B,P,g,N,y,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨W,d⟩|⟨W,d,YD,YF⟩|⟨W,d,YD,YF⟩|⟨W,d,YD,YF,YL⟩|⟨W,d,YD,YF,YL⟩
   ·linarith only[I,K,A,D,V,C,av,cm,s,B,P,g,la,m,y,W]
   ·linarith only[I,K,A,D,S,j,C,o,yn,ya,cm,B,P,g,m,y,W]
   ·rcases ubV hb0 (by decide) (26) with R|R
    ·linarith only[I,K,D,V,C,un,o,av,B,P,g,la,m,y,d,R]
    ·linarith only[I,K,D,S,C,un,o,av,cm,B,P,g,la,y,d,R]
   ·linarith only[I,K,A,D,S,j,C,o,cm,s,B,g,m,y,W,d]
   ·linarith only[I,K,A,D,S,j,C,o,cm,s,B,g,m,y,W,d]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6231 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F6231 z:=by
 have h:=pay ⟨29907692,24769378,-30917723,6136347,18880960,-25017167,-6230498,0,2317476,44376659,618341,4647934,-8820086,0,337784,908646,790522⟩ ⟨by decide,by decide,by decide,cast76xa487k3⟩
 dsimp only [F6231,holds,coords,R6231,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt839k0:Rules53 .g 1024 ⟨155528756,155528756,-245700226,53975608,68874630,-122850098,-33394841,0,4000000010,333070657,0,52776618,-36468615,4000000002,3489990,0,2500974⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,U,um,W,uv,av,uk,ur,m,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hi
  have E:=h.q.he.1
  have F:=h.cz
  have G:=h.q.hL
  have Q:=h.pay.pole.1
  have S:=h.q.hr
  have V:=h.q.he.2
  have l:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,K,I,d,o,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨D,C,g,O⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩
  ·rcases h.vCases with R|⟨R,s,YE,YD,YC,YB⟩
   ·rcases h.ucJ with ⟨N,J⟩|⟨N,J⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩
    ·linarith only[A,B,F,U,K,I,o,D,C,O,R,N]
    ·rcases step53 i (0) with M|M
     ·linarith only[A,h.q.hs,h.b0,h.bi,F,x,U,W,I,D,C,O,R]
     ·rcases step53 k (-1) with j|j
      ·linarith only[A,l,S,h.b0,h.so,F,Q,uk,n,C,O,M,j]
      ·linarith only[A,h.q.hv.2,S,F,U,W,n,D,C,O,M,j]
    ·linarith only[A,V,B,F,U,W,I,D,C,O,R,J,P]
    ·linarith only[A,V,B,F,U,W,I,D,C,O,R,J,P]
    ·linarith only[A,V,B,F,U,W,I,D,C,O,R,J,P]
    ·linarith only[A,V,B,F,U,W,I,D,C,O,R,J,P]
    ·linarith only[A,V,B,F,U,W,I,D,C,O,R,J,P]
   ·linarith only[A,B,F,Q,U,n,K,d,D,C,O,R]
  ·rcases h.noGPay with R|⟨R,s⟩|R
   ·linarith only[E,l,h.q.hv.2,h.b0,h.so,az,hz.hw,D,R]
   ·linarith only[A,G,E,B,F,U,m,K,I,D,C,R]
   ·rcases h.ucJ with ⟨N,J⟩|⟨N,J⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩
    ·linarith only[A,G,E,B,S,F,U,K,I,D,C,N]
    ·linarith only[A,G,B,F,h.limit,U,W,uv,n,K,D,C,J]
    ·linarith only[A,G,E,B,S,F,U,W,K,I,D,C]
    ·linarith only[A,G,E,B,F,U,W,m,K,I,D,C]
    ·rcases h.zero67 with M|M|M|⟨M,YA⟩|M|M|M
     ·linarith only[N,M]
     ·linarith only[J,M]
     ·linarith only[A,G,E,B,S,F,U,W,K,I,D,C]
     ·linarith only[A,G,E,B,S,F,U,W,K,I,D,C]
     ·linarith only[A,G,E,B,S,F,U,W,K,I,D,C]
     ·linarith only[A,G,E,B,l,F,U,W,K,I,D,C]
     ·linarith only[A,G,E,B,S,F,U,W,K,I,D,C]
    ·rcases step53 a (0) with M|M
     ·linarith only[A,G,B,S,F,x,U,W,av,D,C,P,M]
     ·linarith only[A,G,E,B,F,h.limit,U,W,K,I,D,C,M]
    ·linarith only[A,G,E,B,F,U,W,m,K,I,D,C]
  ·linarith only[A,G,E,B,F,Q,U,m,K,I,D,C]
  ·linarith only[A,G,E,B,F,Q,U,m,K,I,D,C]
  ·linarith only[A,G,V,B,F,Q,W,n,d,o,D,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,Q,m,P,f,R,W,j,n,U,V,x,N,s⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.he.1
  have O:=h.cz
  have S:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩
  ·rcases hf with D|D
   ·linarith only[F,E,h.q.hv.2,S,h.so,O,A,Q,W,N,K,M,C,D]
   ·linarith only[F,I,E,S,h.so,O,A,Q,R,N,K,M,B,C,D]
  ·rcases hf with D|D
   ·linarith only[F,I,E,S,h.so,O,A,P,N,K,M,B,C,D]
   ·linarith only[F,I,E,S,h.so,O,A,R,U,V,N,K,M,B,C,D]
  ·rcases hf with D|D
   ·linarith only[F,I,E,S,h.so,O,A,P,N,K,M,B,J,D]
   ·linarith only[F,I,E,S,O,A,Q,R,N,K,M,ef,B,J,D]
  ·linarith only[F,E,O,A,P,N,K,M,hw,gr,her,B,J]
  ·linarith only[F,E,O,A,P,N,K,M,hw,gr,her,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,s,x,f,o,W,d,j,n,U,V,ay,m,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hi
  have F:=h.q.hc
  have K:=h.cz
  have N:=h.so
  have O:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,J⟩|⟨E,J,R,P⟩|⟨E,J,R,P⟩|⟨E,J,R⟩
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,N,K,A,W,U,V,S,Q,hs,hL,E,J,D]
    ·linarith only[F,B,C,O,N,K,A,f,S,Q,hs,hL,E,J,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,N,K,A,W,U,V,S,Q,hs,E,J,P,D]
    ·linarith only[F,B,C,O,N,K,A,f,S,Q,hs,E,J,P,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,N,K,A,W,U,V,S,Q,hs,E,J,P,D]
    ·linarith only[F,B,C,O,N,K,A,f,S,Q,hs,E,J,P,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,h.q.hr,O,N,K,A,j,U,V,Q,hs,lmu,I,R,D]
    ·linarith only[F,B,C,h.q.hr,h.q.hs,K,A,n,Q,hs,I,E,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[B,C,O,N,K,A,W,U,V,m,Q,hs,hL,lmu,I,y,E]
   ·linarith only[B,C,O,N,K,A,j,m,Q,hs,rv,lmu,I,y,E]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have C:=h.pay.pole.1
  have D:=h.q.hv.1
  have F:=h.q.he.1
  have J:=h.q.hi
  have K:=h.cz
  have N:=h.q.hL
  have R:=high.w2
  have n:=h.q.hv.2
  have x:=h.b0
  have YA:=h.so
  have YE:=high.w5
  have YH:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with I|⟨I,YC⟩|⟨I,YC⟩|⟨I,YC⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,M,Q,YF⟩|⟨E,M,Q⟩|⟨E,M,Q⟩|⟨E,M⟩|⟨E,M,Q,YF⟩|⟨E,M,Q⟩|⟨E,M,Q,_⟩|⟨E,M⟩
   ·linarith only[D,n,h.q.ha,x,YA,l,hw,A,E]
   ·linarith only[D,n,h.q.ha,x,YA,l,hw,A,E]
   ·linarith only[B,D,x,YA,K,C,o,av,l,j,hw,A,E,M,Q]
   ·rcases ubS h.q.hp (by decide) (460) with S|S
    ·linarith only[B,N,D,x,YA,K,C,o,av,l,j,A,E,M,S]
    ·rcases step53 k (563) with U|U
     ·linarith only[B,N,D,x,YA,K,o,s,j,I,E,M,S,U]
     ·rcases h.vCases with O|⟨O,YB,YL,YK,YJ,YG⟩
      ·linarith only[B,N,F,J,K,C,s,yn,ya,A,I,E,M,U,O]
      ·linarith only[B,N,J,K,C,j,A,I,E,M,S,O,YB,YG]
   ·rcases ubS h.q.hp (by decide) (409) with S|S
    ·linarith only[B,D,x,YA,K,C,o,av,l,j,A,E,M,YF,S]
    ·linarith only[B,F,J,x,YA,K,C,s,j,I,E,M,YF,S]
   ·rcases ubS h.q.hp (by decide) (358) with S|S
    ·rcases step53 i (0) with U|U
     ·linarith only[B,N,D,x,K,C,o,av,l,A,la,E,Q,S,U]
     ·linarith only[B,N,D,x,YA,K,C,s,yn,ya,l,j,A,E,Q,U]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
     ·linarith only[B,N,F,J,K,C,s,ay,j,A,I,E,Q,S,U]
     ·linarith only[B,N,F,J,x,YA,K,C,s,j,I,E,Q,S]
   ·rcases h.vCases with S|⟨S,m,YR,YQ,YP,YO⟩
    ·rcases h.ubv high with ⟨U,P⟩|⟨U,P,f,d⟩|⟨U,P,f,d⟩|⟨U,P,f,d,YD⟩|⟨U,P,f,d,YD⟩
     ·linarith only[B,F,J,K,av,A,R,lm,I,E,M,Q,S,U]
     ·rcases ubS h.q.hp (by decide) (341) with O|O
      ·rcases step53 i (0) with V|V
       ·linarith only[B,D,K,o,s,yn,ya,l,A,E,M,Q,f,O,V]
       ·rcases ubS h.q.hp (by decide) (340) with W|W
        ·linarith only[YH,D,n,h.q.ha,l,lm,W]
        ·linarith only[B,D,K,o,s,j,A,I,E,M,Q,P,V,W]
      ·rcases h.ueM high with ⟨V,YI⟩|V|⟨V,YI,YN,YM⟩|⟨V,YI,YN,YM⟩
       ·linarith only[U,V]
       ·linarith only[B,F,J,K,o,s,A,I,E,M,Q,S,O,V]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
        ·linarith only[ay,YI,W]
        ·rcases step53 p (3389) with g|g
         ·linarith only[B,K,o,s,j,A,I,E,M,Q,S,P,O,YM,g]
         ·linarith only[B,F,J,K,o,s,A,I,E,M,Q,S,P,O]
       ·linarith only[B,J,K,o,s,A,I,E,M,Q,S,P,O,YN]
     ·rcases ubS h.q.hp (by decide) (341) with O|O
      ·rcases step53 i (0) with V|V
       ·rcases step53 e (0) with W|W
        ·linarith only[J,l,R,lm,P,f,O,W]
        ·linarith only[B,h.q.ha,x,h.bi,K,o,s,A,lm,I,E,M,Q,S,W]
       ·linarith only[YH,S,P,V]
      ·linarith only[B,J,K,o,s,YE,I,E,M,Q,S,P,O]
     ·rcases ubS h.q.hp (by decide) (341) with O|O
      ·linarith only[D,n,l,j,A,lm,P,O]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
       ·linarith only[F,ay,A,I,P,O,V]
       ·rcases step53 k (853) with W|W
        ·linarith only[B,D,K,o,s,j,YE,I,E,M,Q,O,W]
        ·linarith only[B,F,J,K,o,s,l,A,E,M,Q,S,P,W]
     ·rcases ubS h.q.hp (by decide) (341) with O|O
      ·linarith only[D,n,l,j,A,lm,P,O]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
       ·linarith only[F,ay,A,I,P,O,V]
       ·rcases step53 k (853) with W|W
        ·linarith only[B,D,K,o,s,j,YE,I,E,M,Q,O,W]
        ·linarith only[B,F,J,K,o,s,l,A,E,M,Q,S,P,W]
    ·rcases h.ubv high with ⟨U,P⟩|⟨U,P,f,d⟩|⟨U,P,f,d⟩|⟨U,P,f,d,YD⟩|⟨U,P,f,d,YD⟩
     ·linarith only[YP,U]
     ·linarith only[B,J,K,C,j,A,R,I,E,M,Q,S,m,YO]
     ·linarith only[YH,J,R,S,m,f]
     ·linarith only[j,R,S,m,P]
     ·linarith only[j,R,S,m,P]
   ·rcases se I E with ⟨S,m⟩|S
    ·simp only at m
     rcases h.ubv high with ⟨U,P⟩|⟨U,P,f,d⟩|⟨U,P,f,d⟩|⟨U,P,f,d,YD⟩|⟨U,P,f,d,YD⟩
     ·linarith only[B,N,F,J,K,av,j,A,R,lm,I,E,m,U]
     ·rcases ubS h.q.hp (by decide) (341) with O|O
      ·linarith only[B,N,D,K,o,s,yn,ya,l,A,R,lm,E,m,O]
      ·linarith only[B,N,J,D,K,o,s,j,A,I,E,m,P,O]
     ·rcases h.vCases with O|⟨O,YB,YL,YK,YJ,YG⟩
      ·linarith only[B,N,J,K,o,s,yn,ya,A,lm,I,E,m,P,O]
      ·linarith only[YH,J,R,f,O,YB]
     ·rcases h.vCases with O|⟨O,YB,YL,YK,YJ,YG⟩
      ·rcases ubS h.q.hp (by decide) (341) with V|V
       ·linarith only[D,n,l,j,A,lm,P,V]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
        ·linarith only[F,ay,A,I,P,V,W]
        ·rcases step53 k (1109) with g|g
         ·linarith only[B,N,D,K,o,s,j,YE,I,E,m,V,g]
         ·linarith only[B,N,F,J,K,o,s,l,A,S,m,P,O,g]
      ·linarith only[j,R,P,O,YB]
     ·rcases h.vCases with O|⟨O,YB,YL,YK,YJ,YG⟩
      ·rcases ubS h.q.hp (by decide) (341) with V|V
       ·linarith only[D,n,l,j,A,lm,P,V]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
        ·linarith only[F,ay,A,I,P,V,W]
        ·rcases step53 k (1109) with g|g
         ·linarith only[B,N,D,K,o,s,j,YE,I,E,m,V,g]
         ·linarith only[B,N,F,J,K,o,s,l,A,S,m,P,O,g]
      ·linarith only[j,R,P,O,YB]
    ·linarith only[B,N,F,J,K,C,s,j,A,R,lm,I,M,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,J,x,YA,K,C,o,av,j,A,R,I,YC,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,J,x,YA,K,C,o,av,cm,j,A,R,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,J,x,YA,K,C,o,av,j,A,R,I,YC,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6252 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤T0 1024 z d):F6252 z:=by
 have h:=pay ⟨155528756,155528756,-245700226,53975608,68874630,-122850098,-33394841,0,4000000010,333070657,0,52776618,-36468615,4000000002,3489990,0,2500974⟩ ⟨by decide,by decide,by decide,cast76xt839k0⟩
 dsimp only [F6252,holds,coords,R6252,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
