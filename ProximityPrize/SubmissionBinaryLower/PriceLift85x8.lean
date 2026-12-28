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
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower
open W75
open Lean (RArray)
noncomputable section
namespace uga.Frame
open FQ RationalRows
open ube.ubf
private theorem _l0 {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private theorem _lC {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private abbrev T0 (g:ℤ) (z:wb9) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uCLe (z:wb9) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0<=T0 1024 z d):F784 z:=
 let d:Line53:=⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH4 (P:=1024) (by decide))⟩)
theorem uCLf (z:wb9) (pay:∀ (d:Line53),ub6 .f 2048 d -> 0<=T0 2048 z d):F785 z:=
 let d:Line53:=⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH4 (P:=2048) (by decide))⟩)
theorem uCLg (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F786 z:=
 let d:Line53:=⟨3841928214,2115855192,-2345176817,1166506008,786092945,-990726757,-1115400716,246281655,278202680,0,0,50000000000,100,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDNc⟩⟩)
theorem uCLh (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):F787 z:=
 let d:Line53:=⟨1271269658,1015172944,-1211290587,302142515,706380473,-605645304,-292000284,-119596666,100051681,267091658,0,5000000000,-268791915,35337996,25509784,0,5558427⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNf⟩)
theorem uAx7 (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):Fya z:=
 let d:Line53:=⟨2353081449,1076425475,-1210371682,564016062,424499012,-988514474,-567149259,95233252,145784044,540642560,0,150000500,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDd2⟩⟩)
theorem uAx8 (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F789 z:=
 let d:Line53:=⟨1635884991,1106800508,-1243534802,400281737,635087849,-403432423,-199862855,-117403056,235924632,0,0,5000000000,-381407727,113243844,24574548,0,18873971⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNU⟩)
theorem uAx9 (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):xcl z:=
 let d:Line53:=⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=128) (by decide))⟩⟩)
theorem uAyA (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):xcl z:=
 let d:Line53:=⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=2048) (by decide))⟩⟩)
theorem uAyB (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):xcl z:=
 let d:Line53:=⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=256) (by decide))⟩⟩)
theorem uAyC (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):xcl z:=
 let d:Line53:=⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=512) (by decide))⟩⟩)
theorem uAyD (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):F791 z:=
 let d:Line53:=⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNk⟩)
theorem uCLi (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):F792 z:=
 let d:Line53:=⟨3275035500,2773539577,-2668628273,1064955168,1119008856,-546596060,-739983691,0,128019346,5000,0,6000,-503663631,100,11174093,51152140,50919473⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgU⟩)
theorem uCLj (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F793 z:=
 let d:Line53:=⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH3 (P:=128) (by decide))⟩)
theorem uCLk (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):F794 z:=
 let d:Line53:=⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH3 (P:=256) (by decide))⟩)
theorem uCLl (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):F795 z:=
 let d:Line53:=⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH3 (P:=512) (by decide))⟩)
theorem uCLm (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):F796 z:=
 let d:Line53:=⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH3 (P:=1024) (by decide))⟩)
theorem uCLn (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):F797 z:=
 let d:Line53:=⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAH3 (P:=2048) (by decide))⟩)
theorem zo3 (z:wb9) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):zfX z:=
 let d:Line53:=⟨1731899392,300099584,-4801593344,1074685472,1326111200,-2400796672,-657213920,0,44119437,1548093440,0,276301824,-701898516,0,65159508,2704682,48127382⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBR6⟩)
theorem uCLo (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F799 z:=
 let d:Line53:=⟨3043779282,1552694167,-4572197481,1390858616,1034454662,-992803314,-1374491190,170018314,323669303,657364105,0,50000000000,100,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDNa⟩⟩)
theorem uAyE (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):F800 z:=
 let d:Line53:=⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNX⟩)
theorem uAyF (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):F801 z:=
 let d:Line53:=⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBVJ⟩⟩)
theorem uCLp (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):F802 z:=
 let d:Line53:=⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgR⟩)
theorem uAyG (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):F803 z:=
 let d:Line53:=⟨1615291687,1417633487,-1586429013,346573513,947435034,-1293992548,-314124744,0,87405177,5000,28971902,43328664,-459508171,3130431077,19063073,36191002,45781479⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgQ⟩)
theorem uAgB (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):F804 z:=
 let d:Line53:=⟨1615002398,1131579059,-1586520287,344122791,949960865,-1294067657,-316103236,0,89797542,5000,28973267,43346964,-458369276,3122079569,18450097,37043138,45574246⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBh4⟩)
theorem uAgC (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):F805 z:=
 let d:Line53:=⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBh6⟩)
theorem Xac (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=T0 32 z d+C*z.mix):jO1 z:=
 let d:Line53:=⟨1612758065,1132327567,-1587228403,374834672,919831687,1294650360,-285366441,0,89087572,5000,28983862,41669583,-512144064,100,60867585,0,17707771⟩
 _lC 1 d 18218297 (by decide +kernel) (pay d 18218297 ⟨by decide,by decide,by decide,uBh3⟩)
theorem uAgD (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0<=T0 256 z d+C*z.mix):F807 z:=
 let d:Line53:=⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBX1⟩)
theorem uAyH (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F808 z:=
 let d:Line53:=⟨2017870472,1236265091,-2322243505,640883560,697261361,-1163415306,-809773289,12581560,281417656,1972824275,27213467,23962430,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBh5⟩⟩)
theorem uCLq (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=T0 512 z d+C*z.mix):F809 z:=
 let d:Line53:=⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩
 _lC 1 d 48656917 (by decide +kernel) (pay d 48656917 ⟨by decide,by decide,by decide,uBX4⟩)
theorem uAyI (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C -> 0<=T0 1024 z d+C*z.mix):F810 z:=
 let d:Line53:=⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBWq⟩)
theorem uAyJ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0<=T0 512 z d+C*z.mix):F811 z:=
 let d:Line53:=⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBWv⟩)
theorem uAyK (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=T0 128 z d+C*z.mix):F812 z:=
 let d:Line53:=⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBWo⟩)
theorem uAyL (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):F813 z:=
 let d:Line53:=⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩
 _lC 1 d 26014189 (by decide +kernel) (pay d 26014189 ⟨by decide,by decide,by decide,uBWt⟩)
theorem uAgE (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):F814 z:=
 let d:Line53:=⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBXt⟩)
theorem uAgF (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0<=T0 128 z d+C*z.mix):XkS z:=
 let d:Line53:=⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩
 _lC 1 d 44174863 (by decide +kernel) (pay d 44174863 ⟨by decide,by decide,by decide,uBWp⟩)
theorem joZ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=T0 32 z d+C*z.mix):xd0 z:=
 let d:Line53:=⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBX2⟩)
theorem uAyM (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):F817 z:=
 let d:Line53:=⟨1933399889,1800386943,-1691291443,448730729,948587164,-1397301894,-460499907,0,153713378,1699873056,25421791,37457009,-378947661,100,2360968,36022828,43573551⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgV⟩)
theorem uAyN (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F818 z:=
 let d:Line53:=⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDB9⟩⟩)
theorem uAgH (z:wb9) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0<=T0 1024 z d):F819 z:=
 let d:Line53:=⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBXw⟩)
theorem uAyO (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):F820 z:=
 let d:Line53:=⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩
 _lC 1 d 19289154 (by decide +kernel) (pay d 19289154 ⟨by decide,by decide,by decide,uBh2⟩)
theorem uAyP (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=T0 512 z d+C*z.mix):F821 z:=
 let d:Line53:=⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩
 _lC 1 d 15297580 (by decide +kernel) (pay d 15297580 ⟨by decide,by decide,by decide,uBWu⟩)
theorem uAyQ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C -> 0<=T0 2048 z d+C*z.mix):F822 z:=
 let d:Line53:=⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩
 _lC 1 d 25812724 (by decide +kernel) (pay d 25812724 ⟨by decide,by decide,by decide,uBWs⟩)
theorem uAgI (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):F823 z:=
 let d:Line53:=⟨4158180365,3708783597,-3483441227,910822056,1967393006,-1552339566,-753687323,0,205291602,721773751,52364543,415283167,-993347641,10,119172177,0,57406570⟩
 _lC 2 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uB7z⟩)
theorem VIQ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):qpV z:=
 let d:Line53:=⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩
 _lC 2 d 22450579 (by decide +kernel) (pay d 22450579 ⟨by decide,by decide,by decide,uDyk⟩)
theorem uAyR (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F825 z:=
 let d:Line53:=⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBXu⟩⟩)
theorem uAyS (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F826 z:=
 let d:Line53:=⟨5364728585,4681786279,-4504698101,1631768072,2054794349,-1247173705,-681693506,81080829,638515140,5000,0,6000,-1418915692,100,88682448,0,35473063⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCg2⟩)
theorem u4b (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):xNN z:=
 let d:Line53:=⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgS⟩)
theorem FTQ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=T0 32 z d+C*z.mix):xMG z:=
 let d:Line53:=⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uCgr⟩)
theorem uAyU (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):F829 z:=
 let d:Line53:=⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uBAu (P:=64) (by decide))⟩)
theorem uAgJ (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):F830 z:=
 let d:Line53:=⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uBAu (P:=2048) (by decide))⟩)
theorem qRY (z:wb9) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):xrV z:=
 let d:Line53:=⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjn (P:=256) (by decide))⟩)
theorem zUE (z:wb9) (pay:∀ (d:Line53),ub6 .g 512 d -> 0<=T0 512 z d):qeC z:=
 let d:Line53:=⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjn (P:=512) (by decide))⟩)
theorem jR8 (z:wb9) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0<=T0 2048 z d):F833 z:=
 let d:Line53:=⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjn (P:=2048) (by decide))⟩)
theorem XkI (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0<=T0 16 z d+C*z.mix):F834 z:=
 let d:Line53:=⟨5000003000,4415238867,-4173774655,1772579655,1676839366,-3449403021,-502399959,0,657929541,2483575175,0,587221704,-1565568141,339949090,137976121,8603078,15331994⟩
 _lC 1 d 56658165 (by decide +kernel) (pay d 56658165 ⟨by decide,by decide,by decide,uCgq⟩)
theorem uAyX (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):F835 z:=
 let d:Line53:=⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjm (P:=128) (by decide))⟩)
end uga.Frame
section
namespace ube.ubf
theorem zNM:JRulesB72 .e .psi 128 ⟨4000000500,3916248342,-3760335333,814594028,2256318539,-3070912427,-592487450,0,102633375,3760335363,55841089,447486585,-1234232417,10227046,118436529,0,69169843⟩ 2044215 31423132:=by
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
  obtain ⟨D,G,YH,d⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩:=cost
  ·have f:0<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YA,O,o,l⟩|⟨YA,O,o,l,YG⟩:=uqn (mix) D (by decide)
   ·obtain ⟨U,x⟩|⟨U,x⟩|⟨U,x,g,YC⟩|⟨U,x,g,YC⟩|⟨U,x,g,YC⟩|⟨U,x,g,YC⟩|⟨U,x,g,YC⟩:=h.ucJ
    ·exact ZrW 11 YD D R n ue l N f j C J G d un U A F
    ·exact ZrW 17 h.q.hs D R n l N f j C J G d m A F B un
    ·exact ZiJ 24 g x D R l N f j C J G d m U ez S A F
    ·exact ZiJ 24 g x D R l N f j C J G d m U ez S A F
    ·exact ZiJ 24 g x D R l N f j C J G d m U ez S A F
    ·exact ZiJ 25 g YC x D R l N f C J G d B m U S F A
    ·exact ZiJ 26 g YC x D R l N f C J G d F m U S B A
   ·exact ZrW 12 YD D R n ue YG l f j C J G d h.pay.pole.1 un A F
  ·have f:-256<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YA,O⟩|⟨YA,O,o⟩:=uhz (mix) D (by decide)
   ·obtain U|⟨U,x⟩|U:=h.noGPay
    ·exact Zae 8 I D U az h.so hz.hw h.b0 YE B
    ·exact ZrX 16 O N x h.pay.floor f J G C E yn ya n D R M ez A I B
    ·obtain ⟨Q,V⟩|⟨Q,V⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩:=h.ucJ
     ·exact ZrX 17 O N V U f C E J D R n av G yn ya ez A I B
     ·exact ZiJ 21 D U V O N f J G C E K n ez S m A F un
     ·exact ZdG 9 O N f W C E J G D R I K F m Q M A B
     ·obtain P|P|P|⟨P,YB⟩|P|P|P:=h.zero67
      ·exact yk 8 Q P
      ·exact gk 0 V P
      ·exact ZdG 8 O N f P C E J G K D R F m Q M A I B
      ·exact ZdG 7 O N f YB C E J G D R ue K F B m Q M A
      ·exact ZrX 20 W P D R O N f C E J G yn ya m Q F B M A
      ·obtain YF|YF:=step53 p (598)
       ·exact ZiJ 27 P J K D R O N YF f G C E I B m Q M A
       ·exact ZrW 13 M D R n O N f YF C E J G m A F B un
      ·exact ZdG 6 O P N D R I f J G C E K F B m Q A M
     ·exact ZrX 13 yn ya W J D s R ue re O N f C E G m Q B A
     ·obtain P|P|P|⟨P,YB⟩|P|P|P:=h.zero67
      ·exact yk 8 Q P
      ·exact gk 0 V P
      ·exact ZdG 8 O N f P C E J G K D R F m Q M A I B
      ·exact ZdG 7 O N f YB C E J G D R ue K F B m Q M A
      ·exact ZdG 18 W P O N f J G C E D R I m Q F B A M
      ·exact ZdG 5 O P N f J G C E D R B ue K F m Q A M
      ·exact ZdG 6 O P N D R I f J G C E K F B m Q A M
     ·obtain P|P|P|⟨P,YB⟩|P|P|P:=h.zero67
      ·exact yk 8 Q P
      ·exact gk 0 V P
      ·exact ZdG 8 O N f P C E J G K D R F m Q M A I B
      ·exact ZdG 7 O N f YB C E J G D R ue K F B m Q M A
      ·exact ZdG 20 W P O N f C J G E D R I m Q F B A M
      ·exact ZdG 5 O P N f J G C E D R B ue K F m Q A M
      ·exact ZdG 6 O P N D R I f J G C E K F B m Q A M
   ·obtain U|⟨U,x⟩|U:=h.noGPay
    ·exact Zae 8 I D U az h.so hz.hw h.b0 YE B
    ·exact ZrX 18 o O x h.pay.floor f J G C E yn ya n D R M ez A I B
    ·obtain ⟨Q,V⟩|⟨Q,V⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩:=h.ucJ
     ·exact ZrX 19 o O V U f C E J D R n av G yn ya ez A I B
     ·exact ZiJ 22 D U V o O f J G C E K n ez S m A F un
     ·exact ZdG 15 o O f W C E J G D R I K F m Q M A B
     ·exact ZdG 16 o O f W C E J G D K R n S m F A B un
     ·exact ZrX 14 yn ya W J D s R ue re o O f C E G m Q B A
     ·obtain P|P|P|⟨P,YB⟩|P|P|P:=h.zero67
      ·exact yk 8 Q P
      ·exact gk 0 V P
      ·exact ZdG 13 o O f P C E J G K D R F m Q M A I B
      ·exact ZdG 12 o O f YB C E J G D R ue K F B m Q M A
      ·exact ZdG 19 W P o O f J G C E D R I m Q F B A M
      ·exact ZdG 10 o P O f J G C E D R B ue K F m Q A M
      ·exact ZdG 11 o P O D R I f J G C E K F B m Q A M
     ·exact ZdG 14 o O f W C E J G m D R K n ez S A F un
  ·have f:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YA,O⟩:=ugc (mix) D (by decide)
   obtain U|⟨U,x⟩|U:=h.noGPay
   ·exact Zae 13 I D U az h.so hz.hw h.b0 YE B
   ·exact ZdG 0 O N x h.pay.floor f J G C E av D R ez n M A I B
   ·obtain ⟨Q,V⟩|⟨Q,V⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩|⟨Q,V,s,W⟩:=h.ucJ
    ·exact ZdG 1 O N V U f C E J G av n D R M I YE A B
    ·exact ZiJ 23 D U V O N f J G C E K n ez S m A F un
    ·exact ZdG 3 O N f W C E J G D R I K F m Q M A B
    ·exact ZdG 4 O N f W C E J G D K R n S m F A B un
    ·exact ZrX 15 yn ya W J D s R ue re O N f C E G m Q B A
    ·exact ZdG 17 U W D O N f C J G E K n ez S m A un F
    ·exact ZdG 2 O N f W C E J G m D R K n ez S A F un
  ·have f:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YA,O⟩:=ugT (mix) D (by decide)
   exact ZrW 16 rb m O N f J G C E D R n A um ez I B
  ·have f:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YA,O,o⟩|⟨YA,O,o⟩|⟨YA,O⟩:=uqo (mix) D (by decide)
   ·exact ZrW 14 o N f j C E J G m D uk YD kz ez S A F
   ·exact ZrW 15 o O f j C E J G m D uk YD kz ez S A F
   ·exact ZrW 10 O N f j C E J G m YA uk YD kz ez S A F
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
  have V:-512<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨B,F⟩|⟨B,F⟩|⟨B,F,Q⟩|⟨B,F,Q⟩|⟨B,F⟩:=cost
  obtain ⟨P,M⟩|⟨P,M,O⟩:=ulh (ucN mix hp) B (by decide);obtain I|I:=hf;exact ZgJ 4 lf M h.pay.floor F N V n J h.bi W C uk h.q.hK m A I f K E;exact ZpA 5 B M F j I N V D J W n R C S U g l A E f;obtain I|I:=hf;exact ZrA 24 P F j O N V D J W d m x K U A I E f;exact ZpA 4 B F j I O N V D J W n R C S U g l A E f
  obtain ⟨P,M,O⟩:=uet (ucN mix hp) B (by decide);obtain I|I:=hf;exact ZrA 22 B j O N V D F J W d m x K U A I E f;obtain YA|YA:=h.far1 f more B;obtain s|s:=ubS h.q.hp (by decide) (70);obtain o|o:=step53 e (0);exact Zam 13 R B j m U I h.q.ha f s o;exact ZrY 20 B j I O N V D J W F n R C U g l o A E f;exact ZrY 22 B W j I O N n g l V D F J U C m A s S E;exact ZrY 21 B j I O N V D J W F n R C S U g l A E YA;obtain ⟨P,M,O⟩|⟨P,M⟩:=umh (ucN mix hp) B (by decide);obtain I|I:=hf
  exact ZrA 26 B Q j O N V D W M d m x K U A I E f;exact ZgJ 18 B Q ef I O N V D n m W M C U A S E un f;exact ZgJ 7 M N V h.pay.floor n J h.bi W Q d P hw gr her x m A K E
  obtain ⟨P,M⟩:=uqh (ucN mix hp) B (by decide);exact ZgJ 6 M N V h.pay.floor n J h.bi W Q d B hw gr her x m A K E
  obtain ⟨P,M⟩:=uqi (ucN mix hp) B (by decide);exact ZgJ 5 M N V h.pay.floor n J h.bi W F d B hw gr her x m A K E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step W
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;specialize eqn3 J;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain E|E:=nu;exact Zru 26 hs P E wx3 N O B K hL wx1 o V Q C wx0 I m n A F W;obtain f|f:=ubS h.q.hp (by decide) (95);exact ZgJ 9 wx3 N O B P hs wx1 K hL Q j A um U E f h.q.he.2 wx0 W
  exact ZrA 25 wx3 N O B P hs wx1 K hL Q j A s x J f I F;obtain E|E:=nu;exact Zru 27 hs P E wx7 N O B K wx1 wx3 o V Q C wx0 I m n A F W;exact ZgJ 16 wx7 N O B P hs wx3 K wx1 Q j x s U A E wx0 F W;obtain E|E:=nu;exact ZtX 0 hs P E wx7 N O B K wx1 wx3 o V Q C wx0 I m n A F W;exact ZgJ 17 wx7 N O B P hs wx3 K wx1 Q j x s U A E wx0 F W;obtain E|E:=nu;exact Zru 24 d P h.q.hs lmu E hs o rv wx5 N m n O B wx2 K J I C A F;exact ZrA 27 wx5 N O h.bi B hs rv d uk j wx2 K wx0 I C A J F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-256+2*U67<=yW:=Zaf 12 y2 ur67
  have O:=rest3 (by omega);norm_num[urn,eSpec] at O;obtain S|S:=nu;exact Zru 25 hs P S w71 N y71 lmu hL O B g o V Q C I m n A F J;obtain E|⟨E,l⟩:=uca nuq;exact ZgJ 3 w71 N O B P hs y71 g lmu Q S E J j x s U A F;exact ZgJ 2 w71 N P hs uk d rv S O B y71 g E l J I C A F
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨C,U,f,YL⟩|⟨C,U,f⟩|⟨C,U,f⟩|⟨C,U⟩|⟨C,U,f,YL⟩|⟨C,U,f⟩|⟨C,U,f,_⟩|⟨C,U⟩:=one
   ·have j:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,m,x,YQ⟩:=wcn (extra) C (by decide)
    exact Zaa 8 D h.q.ha C B g YS hw d hg
   ·have j:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,m,x⟩:=wco (extra) C (by decide)
    exact Zaa 15 D h.q.ha C B g YS hw d hg
   ·have j:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,m,x⟩:=uqj (extra) C (by decide)
    exact ZrY 27 hw ie g C B x N j M f J U O av A yn ya d hg D
   ·have j:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,m⟩:=uqk (extra) C (by decide)
    obtain R|R:=ubS h.q.hp (by decide) (57)
    ·exact ZrY 25 g la C B R m N j M J F U O av yn ya A D d hg
    ·obtain ⟨Q,YA⟩|Q|⟨Q,YA,YI,YH⟩|⟨Q,YA,YI,YH⟩:=h.ueM high
     ·exact ZgK 12 C g av B m N j M U J F I d ie Q A R E K
     ·exact ZgJ 8 m N j M J F S U ut av C A B ie R E Q I K
     ·obtain W|⟨W,o,YF,YE,YO,Yd⟩:=h.vCases
      ·obtain s|s:=ubS h.q.hp (by decide) (58)
       ·exact ZgK 13 C s g B m N j J M U F D ut Q A K d YA hg
       ·exact ZrA 23 C g m N j M U J F d ut Q A I s E K W
      ·exact yk 5 YA o
     ·exact Zay 6 YD C g YI B hw YS d hg D
   ·have j:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,m,x,YQ⟩:=uql (extra) C (by decide)
    obtain R|R:=ubS h.q.hp (by decide) (51)
    ·obtain Q|Q:=step53 e (0)
     ·exact Zam 16 D C g ie d B h.q.ha hg R Q
     ·exact ZgK 14 C la B YQ N j M J U YL av D ut O K A d hg Q
    ·exact ZgK 15 C ut av B g YQ N j M J U YL d I A ie R E K
   ·have j:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,m,x⟩:=uqm (extra) C (by decide)
    obtain R|R:=ubS h.q.hp (by decide) (44)
    ·exact ZpA 3 x N j M J F f O g C av A B R YD D d yn ya hg
    ·obtain Q|Q:=step53 k (83)
     ·exact ZgK 17 C ut av B g R ie x N j M J F f I A d Q D
     ·obtain ⟨W,o⟩|W|⟨W,o,YF,YE⟩|⟨W,o,YF,YE⟩:=h.ueM high
      ·exact ZgK 16 C o av B g R ie x N M j f J F d I A Q K
      ·obtain s|⟨s,YN,YV,YU,YT,YM⟩:=h.vCases
       ·obtain YJ|YJ:=step53 e (0)
        ·exact ZgJ 15 x N j M J F S f ut av B C I A R Q ie YJ K
        ·exact ZgJ 14 x N j M J F S f ut av C A B W K I s R YJ
       ·exact ZgJ 13 x N j M J F S f C O A B W R ie s YM I K
      ·obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact Zac 13 ay s o
       ·obtain YJ|⟨YJ,Yf,Yx,Ys,Yo,Yn⟩:=h.vCases
        ·exact ZrY 23 C B x N j M J F S f hg ut W E s ya A K Q YJ
        ·exact yk 5 o Yf
      ·exact ZgK 21 B h.pay.floor YF C g x N j J F f K ut W A d YD D hg
   ·have j:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,m,x,_⟩:=uiO (extra) C (by decide)
    obtain ⟨R,V⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n,YK⟩|⟨R,V,YG,n,YK⟩:=h.ubv high
    ·exact ZgJ 24 P V h.pay.floor av C B lm x N j J S U f ie E A K I
    ·obtain Q|Q:=ubS h.q.hp (by decide) (42)
     ·exact ZpA 2 x N j n J S U f C P B yn ya ut R I A Q YD D
     ·obtain W|W:=step53 p (399)
      ·obtain s|⟨s,YN,YV,YU,YT,YM⟩:=h.vCases
       ·exact ZgK 23 B n C V S ie Q x N j f J U W ut R A s I
       ·exact Zam 2 YS n W C P B YN I s
      ·obtain s|⟨s,YN,YV,YU,YT,YM⟩:=h.vCases
       ·exact ZgK 20 B C V x N j W J S U f ut R A Q E K I s
       ·exact ZgJ 10 x N j n J S U f O C A YM B Q ie s YN I K
    ·obtain Q|⟨Q,YA,YI,YH,YP,YW⟩:=h.vCases
     ·obtain W|W:=ubS h.q.hp (by decide) (42)
      ·exact Zal 13 YD lm V Q W h.q.ha hg
      ·exact ZgJ 11 x N j n J S U f C ut R B lm W V A K I Q
     ·exact Zag 9 YD YG P K YA Q
    ·exact ZgJ 20 V n C B lm x N j J S U f ie D ut R A E I
    ·exact ZgJ 20 V n C B lm x N j J S U f ie D ut R A E I
   ·have j:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,m⟩:=ued (extra) C (by decide)
    obtain ⟨R,V⟩|R:=se I C
    ·simp only at V
     obtain Q|⟨Q,YA,YI,YH,YP,YW⟩:=h.vCases
     ·obtain ⟨W,o⟩|⟨W,o,YF,YE⟩|⟨W,o,YF,YE⟩|⟨W,o,YF,YE,YO⟩|⟨W,o,YF,YE,YO⟩:=h.ubv high
      ·exact ZgJ 25 P o h.pay.floor av C B lm m N j J F S V ie A E Q I
      ·obtain s|s:=ubS h.q.hp (by decide) (42)
       ·exact ZpA 8 YF YE S C P B s m N j J V F ut W yn ya A I D
       ·exact ZgK 24 B YE C o m N j J F S V ut W A s E K I Q
      ·exact ZpA 1 m N YE j J F S V C B lm yn ya ut W o K A I Q
      ·exact ZgJ 21 o YE C B lm m N j J F S V ie D ut W A E I
      ·exact ZgJ 21 o YE C B lm m N j J F S V ie D ut W A E I
     ·obtain ⟨W,o⟩|⟨W,o,YF,YE⟩|⟨W,o,YF,YE⟩|⟨W,o,YF,YE,YO⟩|⟨W,o,YF,YE,YO⟩:=h.ubv high
      ·exact yk 8 YP W
      ·exact ZgK 25 B YE C P m N j S V J F O ie YA A K I YW Q
      ·exact Zag 9 YD YF P K YA Q
      ·exact Zad 0 ie P o YA Q
      ·exact Zad 0 ie P o YA Q
    ·obtain ⟨Q,YA⟩|⟨Q,YA,YI,YH⟩|⟨Q,YA,YI,YH⟩|⟨Q,YA,YI,YH,YP⟩|⟨Q,YA,YI,YH,YP⟩:=h.ubv high
     ·exact ZgJ 26 P YA h.pay.floor av R B lm m N j J F S U ie E A K I
     ·exact ZgK 26 B YH R YA P m N j S U J F E ut Q A K D I
     ·exact ZgJ 19 high.w5 YA YH lm R P ie m N j S U J F ut Q A K I
     ·exact ZgJ 22 YA YH R B lm m N j J F S U ie D ut Q A E I
     ·exact ZgJ 22 YA YH R B lm m N j J F S U ie D ut Q A E I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   obtain YC|⟨YC,YR⟩|YC:=hb2 I
   ·exact ZpA 6 YC g B y2 N j M F l y av D O E d yn ya A K I
   ·obtain YB|YB:=ubS h.q.hp (by decide) (89)
    ·exact ZrY 26 g la YC B YB y2 N j M l y YR O av yn ya A D d I
    ·exact ZgK 18 YC ut av B g y2 N j M l y YR d I A ie YB E K
   ·obtain YB|⟨YB,m,x,YQ,Ym,Yj⟩:=h.vCases
    ·obtain ⟨R,V⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n,YK⟩|⟨R,V,YG,n,YK⟩:=h.ubv high
     ·exact ZgJ 27 P V h.pay.floor av YC B lm y2 N j F S l y ie A E YB I
     ·obtain Q|Q:=ubS h.q.hp (by decide) (85)
      ·exact ZrY 24 lm n S YC P B Q y2 N j F l y yn ya ut R A D I
      ·exact ZgK 27 B n YC V y2 N j F S l y ut R A Q E K I YB
     ·obtain Q|Q:=ubS h.q.hp (by decide) (85)
      ·exact ZpA 0 V n S YC lm Q B y2 N j l y F ut R yn ya A I YB
      ·exact ZgJ 12 y2 N j n S l y F B ut R YC high.w5 Q V A K I YB
     ·exact ZgJ 23 V n YC B lm y2 N j F S l y ie D ut R A E I
     ·exact ZgJ 23 V n YC B lm y2 N j F S l y ie D ut R A E I
    ·obtain ⟨R,V⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n⟩|⟨R,V,YG,n,YK⟩|⟨R,V,YG,n,YK⟩:=h.ubv high
     ·exact yk 8 Ym R
     ·exact ZgJ 0 B n YC P y2 N j S y F l O ie m A K I Yj YB
     ·exact Zag 9 YD YG P K m YB
     ·exact Zad 0 ie P V m YB
     ·exact Zad 0 ie P V m YB
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   obtain YC|⟨YC,YR,Yg⟩|YC:=hb3 I
   ·exact ZpA 7 YC g B y2 N j M F cm y av D O E d yn ya A K I
   ·exact ZgK 19 YC g P lm av y2 N M j cm I y YR d O E un A K
   ·exact ZgJ 1 lm h.pay.floor ut av YC B P y2 N j S y F cm ie A E D I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   exact ZgK 22 B g P lm av y2 N I j M y F l d O E un A K
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qYv (z:wb9) (J:ℚ) (b:J+512<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jvl z:=by
 have h:=pay ⟨4000000500,3916248342,-3760335333,814594028,2256318539,-3070912427,-592487450,0,102633375,3760335363,55841089,447486585,-1234232417,10227046,118436529,0,69169843⟩ (2044215) (31423132) ⟨by decide,by decide,by decide,zNM⟩
 dsimp only [jvl,holds,coords,xD0,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (125692528:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vpw (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):FrH z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem zY2:MixRules62 .psi 256 ⟨1585234,500,-3991974,936825,1846851,-2783536,-647956,0,78173,7191616,29490,530531,-975737,4129,90919,0,63629⟩ 6585:=by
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
  obtain ⟨C,D,YH,S⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain ⟨YB,Q,g,W⟩|⟨YB,Q,g,W,YC⟩:=uqn (mix) C (by decide);obtain ⟨K,R⟩|⟨K,R⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩:=h.ucJ;obtain M|M:=ubS h.modT (by decide) (0);exact Zmn 3 h.q.hi C f G j d N W E B S D M A K;exact Zkk 27 C f P G j d re N W E B S D M un;obtain M|⟨M,n⟩:=h.neg hz;obtain x|x:=step53 i (0);exact Zmn 1 f C P d N W E S B D s A G x un;obtain YE|YE:=step53 k (-1);exact Zmn 4 N W E S B D V f YB uk j F J A YE
  obtain YF|YF:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zmn 5 N W E S B D s K j F G C M x YE;exact Zmn 5 N W E S B D s K j F G C M x YE;exact Zmn 2 ue YD G C d N W E S B D s A M un;exact Zek 14 f C R o P G j N W E S B D s K A;exact Zek 14 f C R o P G j N W E S B D s K A;exact Zek 14 f C R o P G j N W E S B D s K A;exact Zek 14 f C R o P G j N W E S B D s K A;exact Zek 16 f o YA R C P G j N W S B D s K A;obtain ⟨K,R⟩|⟨K,R⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩|⟨K,R,o,YA⟩:=h.ucJ
  exact Zkk 26 C f P d G re j W YC E B S D A K;exact Zmn 0 C f P G j d re W YC E B S D s un;exact Zek 15 f C R o P G j W YC E S B D s K A;exact Zek 15 f C R o P G j W YC E S B D s K A;exact Zek 15 f C R o P G j W YC E S B D s K A;exact Zek 15 f C R o P G j W YC E S B D s K A;exact Zek 17 f o YA R C P G j W YC S B D s K A;obtain ⟨YB,Q⟩|⟨YB,Q,g⟩:=uhz (mix) C (by decide);obtain K|⟨K,R⟩|K:=h.noGPay;exact Zae 9 O C K az f hz.hw h.b0 F A;exact Zek 11 h.pay.floor P R av d C G j hz.hw N Q B I D J O
  obtain ⟨M,n⟩|⟨M,n⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩:=h.ucJ;exact Zek 18 P K n av d C G j hz.hw N Q D B I J O;exact Zek 9 C K n N Q D B I G U j d J O s un;exact Zek 27 N Q m D B I s M U C P re J G F A;exact ZiK 0 N Q m D B I s M U C G P j F A J;exact Zek 25 N Q m D B I s M l C P J j G F A;obtain x|x|x|⟨x,YG⟩|x|x|x:=h.zero67;exact yk 8 M x;exact gk 0 n x;exact Zek 24 N Q x D B I s M U C P O J G F A;exact Zek 23 N Q YG D B I s M U C P j J G F A;exact ZiK 6 m x N Q B I D s M C P j J G F A
  exact Zek 20 x N Q D B I U s M C P j J G F A;exact Zek 21 x N Q U D B I s M C P j J G F A;exact Zek 26 N Q m D B I s M C U P G j F A J;obtain K|⟨K,R⟩|K:=h.noGPay;exact Zae 9 O C K az f hz.hw h.b0 F A;exact Zek 12 h.pay.floor P R av d C G j hz.hw Q g B I D J O;obtain ⟨M,n⟩|⟨M,n⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩|⟨M,n,l,m⟩:=h.ucJ;exact Zek 19 P K n av d C G j hz.hw Q g D B I J O;exact Zek 10 C K n Q g D B I G U j d J O s un;exact ZiK 4 Q g m D B I s M U C P re J G F A
  exact ZiK 5 Q g m D B I s M U C G P j F A J;exact ZiK 2 Q g m D B I s M l C P J j G F A;exact ZiK 1 Q g m D B I C s P U d G j F A un;exact ZiK 3 Q g m D B I s M C U P G j F A J
  obtain ⟨YB,Q⟩:=ugc (mix) C (by decide);obtain K|⟨K,R⟩|K:=h.noGPay;exact Zae 14 O C K az f hz.hw h.b0 F A;exact Zek 13 h.pay.floor P R av d C G j hz.hw N Q B I D J O;exact Zek 22 N Q K D B I az C d G hz.hw j A J O V
  obtain ⟨YB,Q⟩:=ugT (mix) C (by decide);exact Zmn 6 N Q rb C hz.hw d s D B I V G j A O;obtain ⟨YB,Q,g⟩|⟨YB,Q,g⟩|⟨YB,Q⟩:=uqo (mix) C (by decide);exact Zmn 8 h.q.he.2 D C j kz YD uk G N g E B I s V;exact Zmn 9 h.q.he.2 D C j kz YD uk G Q g E B I s V;exact Zmn 7 h.q.he.2 Q D YB j kz YD uk G N E B I s V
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
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,Q⟩|⟨B,C,Q⟩|⟨B,C⟩:=cost
  obtain ⟨O,F⟩|⟨O,F,P⟩:=ulh (ucN mix hp) B (by decide);obtain J|J:=hf;obtain W|W:=ubV hb0 (by decide) (-49);exact ZrZ 15 M F lf C W D J N d S A U K E R x;exact Zsa 17 M F h.pay.floor C W n o N d J S V D U A E x R;exact Zsa 20 B F C s J M I D U E m N n o S K R A;obtain J|J:=hf;exact ZrZ 14 O C s M P I U D f j N J S K A R;exact Zsa 19 B C s J M P I D U E m N n o S K R A
  obtain ⟨O,F,P⟩:=uet (ucN mix hp) B (by decide);obtain J|J:=hf;exact ZrZ 13 B s M P I U C D f j N J S K A R;exact Zsa 11 B s J M P I C D U E m N n o S K R A;obtain ⟨O,F,P⟩|⟨O,F⟩:=umh (ucN mix hp) B (by decide);exact ZrZ 17 B Q s M P I U f j F N S V gr R A;exact ZiL 11 M F h.pay.floor m f j Q D U O hw gr R S A N V
  obtain ⟨O,F⟩:=uqh (ucN mix hp) B (by decide);exact ZiL 10 M F h.pay.floor m f j Q D U B hw gr R S A N V
  obtain ⟨O,F⟩:=uqi (ucN mix hp) B (by decide);exact ZiL 9 M F h.pay.floor m f j C D U B hw gr R S A N V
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=m;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step P
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;exact Zsb 9 E N hs J wx3 A wx1 I hL wx0 C S K U V P O D B;exact ZiL 12 J wx3 A I N hs wx1 W j hL K E O D wx0 B P;obtain E|E:=nu;exact Zsb 10 E N hs J wx7 A W S wx3 I wx1 wx0 K U V P O D B
  exact ZiL 14 J wx7 A I N hs wx3 W j wx1 K E O D wx0 B P;obtain E|E:=nu;exact Zsb 11 E N hs J wx7 A wx3 I wx1 wx0 C S K U V P O D B;exact ZiL 15 J wx7 A I N hs wx3 W j wx1 K E O D wx0 B P;obtain E|E:=nu;exact Zsa 18 J wx5 A I lmu E S f wx2 N hs F K O D C m B;exact ZrZ 16 J wx5 A I N hs wx2 f K O h.q.hi wx0 C m F B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain Q|Q:=nu;exact Zsb 8 Q hk N J w71 A y71 lmu hL n C S K U V O D F B;exact ZiL 8 J w71 A n h.q.hs hs y71 lmu Q f m F O B C K h.q.hi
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,psiSpec] at extra;obtain ⟨E,O,R,YF⟩|⟨E,O,R⟩|⟨E,O,R⟩|⟨E,O⟩|⟨E,O,R,YF⟩|⟨E,O,R⟩|⟨E,O,R,_⟩|⟨E,O⟩:=one
  obtain ⟨s,U,V,YA⟩:=wcn (extra) E (by decide);exact Zaa 9 B h.q.ha E A x YE hw h.b0 hg
  obtain ⟨s,U,V⟩:=wco (extra) E (by decide);exact Zaa 16 B h.q.ha E A x YE hw h.b0 hg
  obtain ⟨s,U,V⟩:=uqj (extra) E (by decide);exact ZiL 2 x la av E A hw j J V K D R O P h.b0 hg B
  obtain ⟨s,U⟩:=uqk (extra) E (by decide);obtain S|S:=ubS h.q.hp (by decide) (115);obtain N|N:=step53 i (0);exact ZkZ 12 E la A S J U K O D I P h.b0 av B un N hg;exact Zsa 14 x la E A J U K l av O D I yn ya hg j N B;exact ZkZ 11 E x A av l J U K D I O M j n F S C
  obtain ⟨s,U,V,YA⟩:=uql (extra) E (by decide);obtain S|S:=ubS h.q.hp (by decide) (102);obtain N|N:=step53 i (0);exact ZkZ 14 E la A S J YA K YF D O P h.b0 av B un N hg;exact Zsa 15 x la E A J YA K l av YF D O yn ya hg j N B;exact ZkZ 13 E x A av l J YA K D O YF M j n F S C
  obtain ⟨s,U,V⟩:=uqm (extra) E (by decide);obtain S|S:=ubS h.q.hp (by decide) (89);exact Zsa 16 la x E j A S J V K D R I P av yn ya B hg;obtain N|⟨N,f⟩:=h.cash67;obtain ⟨m,YD⟩|m|⟨m,YD,YI,YH⟩|⟨m,YD,YI,YH⟩:=h.ueM high;exact yk 8 N m;exact ZiL 16 J V K R D I l N E M A m j n F S C;exact ZkZ 15 E x A J V K D I R l N M j B hg YD C;exact ZkZ 17 A h.pay.floor YI E x J V R D I l N j h.b0 YM B hg;exact ZkZ 16 E av A x J V K D I R F M j B N S C
  obtain ⟨s,U,V,_⟩:=uiO (extra) E (by decide);obtain ⟨S,W⟩|⟨S,W,YJ,YC⟩|⟨S,W,YJ,YC⟩|⟨S,W,YJ,YC,YO⟩|⟨S,W,YJ,YC,YO⟩:=h.ubv high;obtain N|⟨N,f,YB,o,YL⟩:=h.uCases;exact ZkZ 25 h.pay.floor Q W E A lm J V R D O N M j C B F;obtain m|m:=ubS h.q.hp (by decide) (86);exact ZkZ 23 lm W h.pay.floor E M A m j J V D O R uv B F YB;exact ZiL 6 W h.pay.floor J V D O R A E YK uv M j B m C F;obtain N|N:=ubS h.q.hp (by decide) (85);obtain m|m:=step53 i (0);exact Zsa 13 A YC E YJ N J V R D O l S M B yn ya hg m
  exact ZkZ 19 A YC E W Q J V D R l S O M F j m B;exact ZiL 7 W YC E A J V R D O l S N j C M n F;obtain N|N:=ubS h.q.hp (by decide) (84);exact Zaj 26 YM YE W lm N h.q.ha hg;obtain ⟨m,YD⟩|m|⟨m,YD,YI,YH⟩|⟨m,YD,YI,YH⟩:=h.ueM high;exact yk 8 S m;obtain YG|YG:=ubS h.q.hp (by decide) (85);exact ZkZ 24 lm YC E M A Q W J V R D O l S YG YM F;exact ZaC 26 n Q W YJ A YG F m;exact ZkZ 18 A W YH E YI j J V D R l S O YD M n F;obtain YG|YG:=ubS h.q.hp (by decide) (85);exact Zaj 20 YM YE W lm YG YD hg
  exact ZiL 17 YK W YH lm E Q j J V D R l S O M n F;exact ZiL 21 W YC E A lm J V D R l S O M j C B F;obtain N|N:=ubS h.q.hp (by decide) (85);exact Zak 24 B A W lm N j YE hg;exact ZiL 13 J V YC D R l S E A lm M j n O N C F
  obtain ⟨s,U⟩:=ued (extra) E (by decide);obtain ⟨S,W⟩|S:=se F E;simp only at W;obtain ⟨N,f⟩|⟨N,f,YB,o⟩|⟨N,f,YB,o⟩|⟨N,f,YB,o,YL⟩|⟨N,f,YB,o,YL⟩:=h.ubv high;exact ZkZ 26 h.pay.floor Q f av E A lm J U W D I M j B C F;exact ZkZ 20 A o E f Q J U D W l N I M j C F B;exact ZiL 18 YK f o lm E Q j J U D W l N I M n F;exact ZiL 22 f o E A lm J U D W l N I M j C B F;exact ZiL 22 f o E A lm J U D W l N I M j C B F;obtain ⟨N,f⟩|⟨N,f,YB,o⟩|⟨N,f,YB,o⟩|⟨N,f,YB,o,YL⟩|⟨N,f,YB,o,YL⟩:=h.ubv high
  exact ZkZ 27 h.pay.floor Q f av S A lm J U O D I M j B C F;exact ZkZ 21 A o S f Q J U D O l N I M j C F B;exact ZiL 19 YK f o lm S Q j J U D O l N I M n F;exact ZiL 23 f o S A lm J U D O l N I M j C B F;exact ZiL 23 f o S A lm J U D O l N I M j C B F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain g|⟨g,YN⟩|g:=hb2 F;exact ZiL 4 x g A la av J y2 K y I M d P j B F C;exact ZiL 1 x g A la av J y2 K y M d YN P j B F C;obtain ⟨s,U⟩|⟨s,U,V,YA⟩|⟨s,U,V,YA⟩|⟨s,U,V,YA,YP⟩|⟨s,U,V,YA,YP⟩:=h.ubv high;exact ZiL 0 h.pay.floor Q U av g A lm J y2 y I d M j B C F;exact ZkZ 22 A YA g U Q J y2 d y l s I M j C F B;exact ZiL 20 YK U YA lm g Q j J y2 d y l s I M n F;exact ZiL 24 U YA g A lm J y2 d y l s I M j C B F;exact ZiL 24 U YA g A lm J y2 d y l s I M j C B F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain g|⟨g,YN,YQ⟩|g:=hb3 F;exact ZiL 5 x g A la av J y2 K y I M cm P j B F C;exact ZiL 3 x la Q lm av J y2 K cm y F YN P M j B C;exact ZiL 25 Q h.pay.floor g av A lm J y2 cm y I P M j B C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zsa 12 A x Q J y2 F K d y I av yn ya P M j B C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBj (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):qIH z:=by
 have h:=pay ⟨1585234,500,-3991974,936825,1846851,-2783536,-647956,0,78173,7191616,29490,530531,-975737,4129,90919,0,63629⟩ (6585) ⟨by decide,by decide,by decide,zY2⟩
 dsimp only [qIH,holds,coords,qPO,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xhT (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):xI5 z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xM7 (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):jvg z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xRh (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):joz z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem qbA:Rules53 .g 32 ⟨3974607,2228773,-4134900,1413990,1526502,-2940352,-814330,0,113019,2067470,0,118687,-836933,0,91888,79396,25701⟩:=by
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
  obtain ⟨B,A,P,O⟩|⟨B,A⟩|⟨B,A⟩|⟨B,A⟩|⟨B,A⟩:=cost
  obtain F|F:=ubS h.q.hp (by decide) (0);obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zmm 27 j h.so G B K R M O E D A P C;exact Zpf 16 j h.limit U W G B K R M O E D A P C;exact Zag 0 o C S h.limit N W F;exact Zmm 26 B h.so O P E m A G S F o M j;obtain F|⟨F,l⟩|F:=h.noGPay;exact Zpf 15 s W F B M K G Q A J I E D x C;exact Zij 1 Q V G B K R M A E J I F C;exact Zij 0 Q V G B K R M A E J I D C
  exact Zij 2 Q V G B K R M A E J I D C;exact Zij 3 Q V G B K R M A E J I D C;obtain F|F:=ubS h.q.hp (by decide) (3);exact Zai 3 C B f S F;obtain N|⟨N,g⟩:=h.cash67;exact Zij 4 A E J I m N h.so n S F o M j;exact Zij 5 B A h.so d n S F E J I N M h.b0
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
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,J⟩|⟨A,B,J⟩|⟨A,B⟩:=cost
  obtain K|K:=hf;exact ZjL 9 N B h.so U I F h.pay.pole.1 M C Q K D E P;exact Zpg 12 A B h.so K I F h.pay.pole.1 M Q E V h.q.hv.1 C R S P;exact ZjL 5 A h.so B F I M gr her C N O D Q E;exact ZjL 7 A J h.so F I M gr her C N O D Q E;exact ZjL 10 ef M A gr hw J I F N O C Q D E;exact ZjL 11 ef M A gr hw B I F N O C Q D E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step P
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,F⟩|⟨D,F,I,O⟩|⟨D,F,I,O⟩|⟨D,F,I⟩:=eqn;obtain C|C:=nu;exact Zmo 12 C hk K F E B hL hX N n U Q D A R S P;exact ZjM 21 hk K W N C s V f F hX E hL A D P;obtain C|C:=nu;exact Zmo 13 C hk K O E B F I N n U Q D A R S P;exact ZjM 22 hk K W N C s V f O I E F A D P;obtain C|C:=nu;exact Zmo 14 C hk K O E B F I N n U Q D A R S P;exact ZjM 23 hk K W N C s V f O I E F A D P;obtain C|C:=nu;exact Zmo 15 lmu xmu C K hs N j I U d E B m R S A P
  exact ZjL 8 x hk K j m rv N n I F E B D J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zmo 11 hs D hk K N y lmu xmu hX B o U Q A R S J;exact ZjM 20 hk K y xmu W o lmu D N j V rv m J A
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
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,V⟩|⟨F,V⟩|⟨F,V⟩:=h.bucket n
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,D,J,m⟩|⟨C,D,J⟩|⟨C,D,J⟩|⟨C,D⟩|⟨C,D,J,m⟩|⟨C,D,J⟩|⟨C,D,J,_⟩|⟨C,D⟩:=one;exact Zaa 6 K h.q.ha C A S N hw YB n;exact Zaa 13 K h.q.ha C A S N hw YB n;exact ZjM 26 S hw la C A j g J E I YB D B K n;exact ZjM 16 C j g A la S YB D R I E B M K n;obtain P|P:=ubS h.q.hp (by decide) (12);exact Zpg 8 S la m J E W D g C A yn ya P B K n;obtain O|O:=ubS h.q.hp (by decide) (22);exact ZjM 17 C S g A m E W D J P B n Q M un
  exact ZjL 6 C S m J E j uv O ie N D Q F M;obtain P|P:=ubS h.q.hp (by decide) (10);exact Zah 22 B C S YB A P N h.q.ha K n;obtain O|⟨O,f⟩:=h.cash67;obtain o|⟨o,YD,YJ,YI,YH,YC⟩:=h.vCases;exact Zpg 10 yn ya la A C S K M J R D E YB j O n;exact ZjM 19 o S C A J R D E Q M W YC B n YD;exact ZjM 25 S g la C A J D E R P B O Q M n;obtain P|⟨P,YA,YM,YL,YK,YF⟩:=h.vCases;obtain ⟨O,f⟩|⟨O,f,s,l⟩|⟨O,f,s,l⟩|⟨O,f,s,l,YE⟩|⟨O,f,s,l,YE⟩:=h.ubv high;exact Zip 6 U g C A d J I E B D O Q N F P;obtain o|o:=step53 p (53)
  exact Zpg 9 f l C s A J E I D j O o Q N K F;exact Zpg 7 A d C s U Q yn ya J I E D j O K F;exact Zpg 11 J I E D j O C A d Q f B yn ya F P;exact Zip 5 f C A d J I E D j O ie Q N F P;exact Zip 5 f C A d J I E D j O ie Q N F P;exact ZjM 24 A C U J I E W D Q M YA B YF F P;obtain ⟨P,YA⟩|P:=se F C;simp only at YA;exact Zip 1 M high.w5 d A C U j uv Q YA I E R B F;exact Zip 2 M high.w5 d A P U j uv Q D I E R B F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain x|⟨x,YG⟩|x:=hb2 F;exact Zip 4 x j g A la S YB y R I B M K V F;exact ZjM 18 x j g A la S YB y I YG B M K V F;exact Zip 3 M high.w5 d A x U j uv Q y I R V B F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZjM 27 S j g la U A d y I R Q M cm F B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zip 0 S j g la U A d F y I R Q M V B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zDv (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):qHg z:=by
 have h:=pay ⟨3974607,2228773,-4134900,1413990,1526502,-2940352,-814330,0,113019,2067470,0,118687,-836933,0,91888,79396,25701⟩ ⟨by decide,by decide,by decide,qbA⟩
 dsimp only [qHg,holds,coords,qQy,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zYS:EvenRules53 128 ⟨81169957,66795237,-113233344,33634581,22982216,-56616657,-32512660,13473442,50451814,106545718,0,822331,120,0,0,0,0⟩:=by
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
  obtain J|J|J:=cost
  obtain G|⟨G,s,o,n,m,V⟩:=h.vCases;obtain ⟨I,D⟩|⟨I,D⟩|⟨I,D,E,M⟩|⟨I,D,E,M⟩|⟨I,D,E,M⟩|⟨I,D,E,M⟩|⟨I,D,E,M⟩:=h.ucJ;exact ZbK 3 h.q.hv.1 h.so U F J K f A R O I B;obtain Q|Q:=ubS h.q.hp (by decide) (0);exact ZbK 5 h.q.hs R J F Q K A h.q.hv.1 L B P;exact ZbK 0 J D h.so h.b0 O Q C A L B P G;exact ZaY 27 J D E F C G K A O L B P;exact ZaY 27 J D E F C G K A O L B P;exact ZaY 27 J D E F C G K A O L B P;exact ZaY 27 J D E F C G K A O L B P;exact ZaY 27 J D E F C G K A O L B P;exact ZbK 2 R J h.so K N V B W j A G
  exact ZbK 4 h.q.he.1 hz.hw F J f K A R O L N B;exact ZbK 1 h.so R J S h.b0 L N W C A B
 ·intro k r e w a H G c b v i p T u h lev hb0 D C hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,L,M,E,K,S,N,F,I,B,J,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain A|A:=ubV hb0 (by decide) (0)
  exact ZgL 26 h.q.hs I D F A h.so B C h.b0 h.pay.pole.1 h.q.hc h.q.hi;exact ZgL 24 A D B h.so hw h.bi E C h.q.he.2 h.pay.pole.1 h.q.hc h.q.hi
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
  have hw:r+1<=w:=high.hw
  obtain ⟨R,la,lb⟩:=h.peak high.toHigh53
  obtain L|L:=ubV hb0 (by decide) (2)
  obtain E|E:=ubS h.q.hp (by decide) (51);obtain C|C:=step53 i (0);obtain B|B:=step53 e (0);exact Zan 6 F Q f L D h.q.ha C K E B;exact ZgL 18 Q O la L D M f A E C J B K;exact ZgL 17 D la L Q O M f A N F J K C;obtain C|C:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain B|B:=ubV hb0 (by decide) (1);exact ZgL 16 D N Q B hw j O h.q.ha f A J K F;exact ZgL 25 B Q D J W M A C S N E I P;obtain B|B:=step53 k (77);exact ZgL 22 C Q N F f M E B I m J K;exact ZgL 23 E C L Q N f M A B J K P
  obtain E|⟨E,V,s,o,n,U⟩:=h.vCases;obtain C|C|C:=high.step66 (0) P I A;obtain B|B:=ubS h.q.hp (by decide) (42);exact ZgL 27 W L high.w2 R O h.q.ha M A B h.q.he.2 J K F;exact Zsc 0 S B M C L D R O J W N I E;exact ZgL 20 K J D L high.w2 j W O P A C I F;exact ZgL 19 K L high.w5 R J W N M A S C I E;exact ZgL 21 K J D L high.w2 W O A V U N P E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xMX (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):xJX z:=by
 have h:=pay ⟨81169957,66795237,-113233344,33634581,22982216,-56616657,-32512660,13473442,50451814,106545718,0,822331,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zYS⟩⟩
 dsimp only [xJX,holds,coords,xCI,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qcI:uAos .skip 32 ⟨122447167,100855794,-197194099,43182791,56158896,-97852522,-30418555,-372254,29761790,114566569,0,13242396,-27329969,6317799,4466258,0,0⟩ 0 3158897:=by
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
  obtain ⟨A,F,d,x⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩:=cost
  ·have N:0<=yJ+2*z:=by clear*-jet A h;have:=h.cz;omega
   obtain I|⟨I,W,YD,YC,YB,YA⟩:=h.vCases
   ·obtain V|V:=ubS h.q.hp (by decide) (0)
    ·obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zla 1 D U R N J A K o F B C Q E I
     ·exact Zla 2 D N J A K o G R P F B C Q E I
    ·exact Zla 4 D n A N f h.so G P h.b0 F C V h.q.he.2 E I
   ·exact Zla 3 D N P W F B C Q A J S j s E I
  ·have N:-64<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zbo 25 m G A K J P M N O D B C Q E S
  ·have N:-64<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain I|⟨I,W⟩|I:=h.noGPay
   ·exact Zla 5 n l f I A K P N O D C Q j M h.q.hv.1
   ·exact Zbo 27 m G A K J P M N O D I C Q E S
   ·exact Zbo 26 m G A K J P M N O D B C Q E S
  ·have N:-64<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zla 0 m G A K J P M N O D B C Q E S
  ·have N:-64<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zbo 24 h.so g f G A U s j P h.b0 N O D C E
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
  have K:-64<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨A,C⟩|⟨A,C⟩|⟨A,C,R⟩|⟨A,C,R⟩|⟨A,C⟩:=cost
  obtain J|J:=hf;exact ZnE 8 P A Q h.so F M h.b0 K E S N O J B D I;exact ZnE 16 A h.so J M K E S N V B h.b0 h.pay.pole.1 D O U I;exact ZnE 4 P A Q h.so F M h.b0 O I K E S her N B D;exact ZnE 15 h.b0 h.so P ef Q F M O I K E S her N B D;exact ZnE 6 P Q F M O I K E S A h.bi hw her N B D;exact ZnE 7 P Q F M O I K E S A h.bi hw her N B D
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step V
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 I;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨B,K⟩,N⟩|⟨⟨B,K,f,o⟩,N⟩|⟨⟨B,K,f,o⟩,N⟩|⟨⟨B,K,f⟩,N⟩:=wms eqn lo eqn3 ud (by decide);obtain F|F:=nu;exact Zsd 25 F hk O S N P hL U n C Q A B J E V m;exact Zsd 21 j hk W O R S Q N P hL U J F B C E V;obtain F|F:=nu;exact Zsd 26 F hk O S N P K U n C Q A B J E V m;exact Zsd 22 j hk W O R S Q N P K U J F B C E V;obtain F|F:=nu;exact Zsd 27 F hk O S N P K U n C Q A B J E V m;exact Zsd 23 j hk W O R S Q N P K U J F B C E V
  exact ZiM 26 hk O R S Q U rv x W N P A B J I E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have N:=rest3 (by omega);norm_num[urn,urj] at N;obtain B|B:=nu;exact Zsd 20 hk lmu B O n rv U h.q.he.2 S N Q P A m s I E;exact Zsd 24 j hk W O R S lmu B U rv C Q N P s I E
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩:=h.bucket hg
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm D
   simp only[Main,urn,urj] at jm
   obtain ⟨B,E,j,YD⟩|⟨B,E,j⟩|⟨B,E,j⟩|⟨B,E⟩|⟨B,E,j,YD⟩|⟨B,E,j⟩|⟨B,E,j,_⟩|⟨B,E⟩:=one
   ·have O:-64<=yJ:=by clear*-jm B;omega
    exact Zaa 6 YA f B A W M hw U hg
   ·have O:-64<=yJ:=by clear*-jm B;omega
    exact Zaa 13 YA f B A W M hw U hg
   ·have O:-64<=yJ:=by clear*-jm B;omega
    exact ZnE 11 hw o W B A V E O J F C av YA U un hg
   ·have O:-64<=yJ:=by clear*-jm B;omega
    exact ZiM 24 B W A V O R J o av M U F C I hg un
   ·have O:-32<=yJ:=by clear*-jm B;omega
    obtain K|⟨K,l,YG,YF,YE,YB⟩:=h.vCases
    ·exact ZnE 1 av B s W A V O J E U N I C f hg K
    ·exact ZiM 25 B W A V O J E U F o YB C M hg l I
   ·have O:32<=yJ:=by clear*-jm B;omega
    obtain K|K:=ubS h.q.hp (by decide) (11)
    ·obtain Q|⟨Q,S,g,d,YC,YH⟩:=h.vCases
     ·obtain m|m:=step53 i (0)
      ·exact ZnE 3 av B s la K A V O R J Q C f U hg m
      ·exact ZnE 2 av B s W A V O R J U o C M f hg m
     ·exact Zal 1 h.q.he.2 B d A K S hg
    ·exact ZnE 5 uv B s A W V R U O J C K o M D I
   ·have O:-64<=yJ:=by clear*-jm B;omega
    obtain K|⟨K,l,YG,YF,YE,YB⟩:=h.vCases
    ·obtain ⟨Q,S⟩|⟨Q,S,g,d⟩|⟨Q,S,g,d⟩|⟨Q,S,g,d,YC⟩|⟨Q,S,g,d,YC⟩:=h.ubv high
     ·exact ZnE 17 P av B A lm V E O J x I Q C N D K
     ·obtain m|m:=ubS h.q.hp (by decide) (10)
      ·exact ZnE 20 Q g s B x P lm m V E O J D C YA f
      ·exact ZnE 0 A Q s B S V O J E C x m N I D K
     ·exact ZnE 18 Q s V O J E B A lm f C x S I D K
     ·exact ZnE 19 Q S s B A lm V E O J x C o N D K
     ·exact ZnE 19 Q S s B A lm V E O J x C o N D K
    ·exact ZiM 27 A B P V E O J x F o l C YB I D K
   ·have O:-64<=yJ:=by clear*-jm B;omega
    obtain ⟨K,l⟩|K:=se D B
    ·simp only at l
     exact ZnE 9 uv high.w5 s A B P V R O J x C o M D I
    ·exact ZnE 10 uv high.w5 s A K P V R O J x C o M D I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   exact ZnE 12 U A W P V O R av o N J F un n D I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   exact ZnE 13 U A W P V O R av o N J F un cm D I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   exact ZnE 14 U A W P V cm O R av o N J F un n I
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zrg (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 32 d C E -> 0<=T0 32 z d+C*z.mix+E*J):jvk z:=by
 have h:=pay ⟨122447167,100855794,-197194099,43182791,56158896,-97852522,-30418555,-372254,29761790,114566569,0,13242396,-27329969,6317799,4466258,0,0⟩ (0) (3158897) ⟨by decide,by decide,by decide,qcI⟩
 dsimp only [jvk,holds,coords,qqO,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/1*h + (3158897:ℚ)/1*b
end uga.Frame
section
namespace ube.ubf
theorem zOF:Rules53 .p 512 ⟨111254767,99858686,-245700226,60477525,62372713,-122850098,-39380708,0,7942232,291684130,0,11495972,-30634324,239944,1405654,2415602,2960837⟩:=by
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
  obtain ⟨A,B,J,V⟩|⟨A,B,J,V,YC⟩|⟨A,B⟩|⟨A,B,J⟩|⟨A,B⟩|⟨A,B,J⟩|⟨A,B,J⟩|⟨A,B⟩:=cost
  obtain U|⟨U,YB,YG,YF,YE,YD⟩:=h.vCases;obtain M|M:=ubS h.q.hp (by decide) (0);obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨f,S⟩|⟨f,S⟩|⟨f,S,W,s⟩|⟨f,S,W,s⟩|⟨f,S,W,s⟩|⟨f,S,W,s⟩|⟨f,S,W,s⟩:=h.ucJ;exact ZeX 12 C o K A Q P re N B J V D f U;exact ZeX 13 C h.q.hK f n K A Q re N B J V D U;exact Zab 21 G W M A S;exact Zab 21 G W M A S;exact Zab 21 G W M A S;exact Zab 21 G W M A S;exact Zab 21 G W M A S;exact ZbD 12 C h.limit YA ya K A Q P re N B J V D O U
  exact ZeX 21 uk n N B J V D h.so Q C h.b0 M G U;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZeX 18 N B J V D K O A P m l g C U;exact Zac 3 ya M YB;exact ZeX 11 C P g o Q A K V B J YC D O m;obtain U|⟨U,YB⟩|U:=h.noGPay;exact Zae 10 E A U az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact ZeX 14 E C R A Q P K N F I B D U m;obtain ⟨M,j⟩|⟨M,j⟩|⟨M,j,d,x⟩|⟨M,j,d,x⟩|⟨M,j,d,x⟩|⟨M,j,d,x⟩|⟨M,j,d,x⟩:=h.ucJ;exact ZeX 14 E C R A Q P K N F I B D M m;exact Zbo 23 A j N F I B D K n h.limit P l C uv m
  exact ZeX 15 E C R A Q P K N F I B D n m;exact ZeX 15 E C R A Q P K N F I B D n m;exact ZeX 15 E C R A Q P K N F I B D n m;exact ZeX 15 E C R A Q P K N F I B D n m;exact ZeX 15 E C R A Q P K N F I B D n m;exact ZeX 16 E C R A Q P K B F I J D O m;exact ZeX 17 E C R A Q P K N F I B D O m;exact ZeX 19 uk n N F B J D K A o g l C G;exact ZeX 22 uk n B F I J D K A o g l C G;exact ZeX 20 uk n N F I B D K A o g l C G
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
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  obtain I|I:=hf;exact Zse 26 h.cz O F A h.so S N M h.b0 h.pay.pole.1 J D I E K;exact ZiM 16 B A h.so I h.cz O F U J E h.pay.pole.1 M h.b0 K R D;exact ZmL 0 P A N h.so h.cz O F C M h.b0 gr K J D E;exact Zse 27 P B N ef h.cz A F C M h.b0 gr K J D E;exact Zse 25 Q N h.cz M B gr hw her O F A h.bi J h.q.he.2 E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,I⟩|⟨E,I,P,R⟩|⟨E,I,P,R⟩|⟨E,I,P⟩:=eqn;obtain D|D:=nu;obtain U|U:=ubS h.q.hp (by decide) (268);exact ZfU 20 K hk D Q U N hL hX I F f A E O V W h.q.hv.1 S;exact Zsd 10 hk E D f j K N hL hX I F O J U Q B C;exact ZiM 17 m hk j K N hL hX I F O D E Q B C S;obtain D|D:=nu;exact ZfU 21 D hk K N I P R F f E A O V W Q C S B;exact ZiM 18 m hk j K N I P R F O D E Q B C S;obtain D|D:=nu;exact ZfU 22 D hk K N I P R F f E A O V W Q C S B
  exact ZiM 19 m hk j K N I P R F O D E Q B C S;obtain D|D:=nu;exact ZfU 19 hk lmu xmu D K J N P F n h.q.hr A V W O Q B C;exact Zse 23 hk K N E I P F O A x h.q.hr J Q B C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZfU 23 E hs K N lmu y xmu hX f o A O V W Q C J B;exact ZiM 15 N lmu xmu K hs y o E O A J n Q B C s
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,l⟩|⟨J,l⟩|⟨J,l⟩:=h.bucket x
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,E,N,g⟩|⟨B,E,N⟩|⟨B,E,N⟩|⟨B,E⟩|⟨B,E,N,g⟩|⟨B,E,N⟩|⟨B,E,N,_⟩|⟨B,E⟩:=one;exact Zaa 10 S h.q.ha B A W YC hw f x;exact Zaa 17 S h.q.ha B A W YC hw f x;exact Zsd 11 A j W B hw K F E N C d I f yn ya x S;exact Zsd 7 B A W K M F E C d I f yn ya j O x D;obtain R|R:=ubS h.q.hp (by decide) (204);exact Zsd 8 B W j A R K E N g C d I f yn ya S x;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZiM 12 d B A o W K E N g C f J R j D O
  exact Zsd 14 d B o A W K E N g C f P ya j O x D;obtain R|R:=ubS h.q.hp (by decide) (179);obtain P|P:=step53 i (0);obtain Q|Q:=step53 e (0);exact Zan 5 S W B f A h.q.ha P x R Q;obtain m|⟨m,YI,YO,YH,YN,YM⟩:=h.vCases;exact ZiM 13 d B A la W o K M E N C f x P m Q;exact Zal 3 h.q.he.2 B YH A R YI x;exact Zsd 9 B A W K M E N C d I f yn ya x j S P;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zsd 15 d o K M E N C U B A j R D P ay O J
  obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain m|m:=step53 k (333);exact ZaH 8 S W B j A R f Q ay J m;exact Zse 24 W uv o B R j K U M E N C J m O;exact Zsd 16 uv B o W A K M E N C j O f Q ya x D;obtain R|⟨R,YF,YR,YQ,YP,YL⟩:=h.vCases;obtain ⟨P,n⟩|⟨P,n,YB,YA⟩|⟨P,n,YB,YA⟩|⟨P,n,YB,YA,YG⟩|⟨P,n,YB,YA,YG⟩:=h.ubv high;exact ZiM 20 V d B A lm K F E N C U j P J D R;obtain Q|Q:=ubS h.q.hp (by decide) (170);exact Zsd 12 lm P o B V Q K E F N C U x YC yn ya S
  exact ZiM 10 A P o B n K E F N C U O J Q D R;exact Zsd 19 P o K E F N C U B A lm yn ya n O J R;exact ZiM 22 P n o B A lm K E F N C U j J D R;exact ZiM 22 P n o B A lm K E F N C U j J D R;exact ZiM 6 A B V K E F N C U I YF YL J j O R;obtain ⟨R,YF⟩|R:=se J B;simp only at YF;obtain P|⟨P,n,YB,YA,YG,YK⟩:=h.vCases;obtain ⟨Q,s⟩|⟨Q,s,YE,YD⟩|⟨Q,s,YE,YD⟩|⟨Q,s,YE,YD,YJ⟩|⟨Q,s,YE,YD,YJ⟩:=h.ubv high;exact ZiM 21 V d B A lm K M F E C U j Q J D P;obtain m|m:=ubS h.q.hp (by decide) (170)
  exact Zsd 13 lm Q o B V m K M F E C U x YC yn ya S;exact ZiM 11 A Q o B s K M F E C U O J m D P;exact Zsd 18 Q o K M F E C U B A lm yn ya s O J P;exact ZiM 23 Q s o B A lm K M F E C U j J D P;exact ZiM 23 Q s o B A lm K M F E C U j J D P;exact ZiM 9 A B V K M F E C U I n YK J j O P;exact ZiM 14 d V o R A lm K M F E C U j D J O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZiM 7 A W V K M F y l J d j O I f un D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZiM 8 A W V K M F y cm J d j O I f un D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsd 17 K W A lm cm M F y d l f I yn ya j D O
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zj7 (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):zvs z:=by
 have h:=pay ⟨111254767,99858686,-245700226,60477525,62372713,-122850098,-39380708,0,7942232,291684130,0,11495972,-30634324,239944,1405654,2415602,2960837⟩ ⟨by decide,by decide,by decide,zOF⟩
 dsimp only [zvs,holds,coords,zyx,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zWa:Rules53 .f 64 ⟨8414256,8414256,-9233999,1817156,5790603,-7607618,-481318,0,2653722,12916869,169871,832004,-4145474,0,270906,0,102065⟩:=by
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
  obtain ⟨G,E,YD,W⟩|⟨G,E⟩|⟨tn71,E⟩:=cost
  obtain V|V:=ubS h.q.hp (by decide) (4);obtain ⟨J,O⟩|⟨J,O⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩:=h.ucJ;obtain F|F:=ubS h.modT (by decide) (0);exact ZnF 6 W I h.so h.b0 E uk R Q A F C B J;exact ZnF 5 h.b0 h.so G M R d W I E F A C o;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZnF 3 x G M R W I E U A C B o;exact ZdX 2 K F g G M R W I E U A C B o;exact Zcd 2 f O G M W I E s Q U J A C;exact Zcd 2 f O G M W I E s Q U J A C;obtain F|F:=ubS h.q.hp (by decide) (0)
  exact Zab 21 Q f F G O;exact ZnF 0 G h.so W I E h.b0 U F s uv o A C;exact Zcd 3 f S O G M W E s Q C U J A;exact Zcd 4 f S O G M C W B E U J A Q;exact ZnF 1 G h.so W I V s uv U h.pay.pole.1 E h.b0 A C;obtain V|⟨V,YC⟩|V:=h.noGPay;exact Zcd 15 az E V M G hz.hw I D U A um h.q.hv.2 B;obtain J|⟨J,O⟩:=h.cash67;exact yk 6 V J;exact Zpf 24 YC O E ur G M N D yn g C A P B;obtain ⟨J,O⟩|⟨J,O⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩|⟨J,O,f,S⟩:=h.ucJ;exact Zcd 1 O V E D G av R M N P A h.q.hv.2 B
  exact Zcd 13 G V E O D K R s C U A Q o;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpf 27 E S G M P D C F ay U J A B N;exact ZdX 1 g hz.hw F E S G K M R U o D A B;obtain F|F|F|⟨F,m⟩|F|F|F:=h.zero67;exact yk 8 J F;exact gk 0 O F;exact Zcd 8 d E F G K M U R o D A P B;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpf 26 E m D G M C R B j ay U J A N;exact ZdX 0 g j E m G K M D U A R P o B;exact Zcd 6 M S F E G hz.hw R D C U B A o
  exact Zcd 11 C F E K G M D U A R P o B;exact Zcd 5 M F E K G R hz.hw C D B U A o;exact Zpf 25 d yn g E S G f M re D B U J A;obtain F|F|F|⟨F,m⟩|F|F|F:=h.zero67;exact yk 8 J F;exact gk 0 O F;exact Zcd 12 C E F G K M D N U J A P B;exact Zcd 7 d E m G K M D R B U J A N;exact Zcd 16 S F E G M R D d P A U J N;exact Zcd 10 C F E K G M D R B U J A N;exact Zcd 9 F E K G M C D R B A U J N;obtain F|F|F|⟨F,m⟩|F|F|F:=h.zero67;exact yk 8 J F;exact gk 0 O F;exact Zcd 12 C E F G K M D N U J A P B
  exact Zcd 7 d E m G K M D R B U J A N;exact Zcd 17 S F E G M C D P B A U J N;exact Zcd 10 C F E K G M D R B U J A N;exact Zcd 9 F E K G M C D R B A U J N
  have tf:4*(k-r+w)<= -64:=(by omega);obtain V|V:=ubS h.q.hp (by decide) (7);exact Zai 2 B tf x s V;obtain J|J:=ubV hb0 (by decide) (-2);exact ZnF 7 kz E J U x uk uv s I D A C;obtain F|⟨F,m⟩:=h.cash67;obtain j|j:=step53 k (0);exact ZnF 4 x E h.so J V I D B U F A h.b0 j;obtain n|⟨n,l⟩:=h.neg hz;exact ZnF 8 E I D tf s kz U F A j n C;exact ZnF 9 J E V s l I D U F A n C;obtain j|⟨j,YA,YG⟩:=h.fix;exact yk 6 F j;obtain n|⟨n,l,YB,YF,YE⟩:=h.uCases;exact ZnF 2 h.so E J I D h.b0 F V Q A C YA n
  exact Zcd 14 E m J F D YB V A uk C Q YA n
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
  obtain ⟨C,A⟩|⟨C,A⟩:=cost
  obtain K|K:=hf;obtain D|D:=more (by omega);exact ZqU 16 h.so A D B F S M h.pay.pole.1 P Q K E h.b0 J U I;exact ZkC 6 C A D h.so B F h.b0 O M N R J E I;obtain D|D:=more (by omega);exact ZqU 17 h.so A C D F B S h.q.hv.1 h.pay.pole.1 h.b0 P Q E J U I;exact ZkC 6 C A D h.so B F h.b0 O M N R J E I;exact ZkC 5 C h.so A B F h.b0 O N M U J gr I E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step f
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,O⟩|⟨E,O,V,R⟩|⟨E,O,V,R⟩|⟨E,O,V⟩:=eqn;obtain C|C:=nu;exact ZjZ 1 C hk J O A hL s S I E K d j D B f N;exact ZnG 2 hk J O A hL K U W n D g C E B f;obtain C|C:=nu;exact ZjZ 2 C hk J R A O s S I E K d j D B f N;exact ZnG 3 hk J R A O K U W n D g C E B f;obtain C|C:=nu;exact ZjZ 3 C hk J R A O s S I E K d j D B f N;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (32);obtain Q|Q:=step53 k (10)
  exact ZnG 4 hk J C W R A O U D K g E Q S f;exact ZnG 18 U n W J K R A hk O Q D C E B f;exact ZqU 12 hk h.pay.floor J R O h.limit W S U N K D g P j F;obtain C|C:=nu;exact ZqU 14 hk lmu C J V A I s m rv h.q.hr K F D B N;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZkC 4 hk J V A E K U W l D F m B un;exact ZqU 13 hk J V A E K U W l m h.limit P j D F B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZjZ 0 A y lmu J K I E hs m s d j B un o N F;obtain C|⟨C,x⟩:=uca nuq;exact ZnG 1 hk J y A lmu K U o E C F n W N B;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZnG 0 hk J y A E C K U W l o F m B un;obtain Q|Q:=step53 e (0);exact Zmo 27 y A hk C x U uk m o F h.limit P j W Q B;exact ZnG 7 n hk J U l rv y A C x K o F B Q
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
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩:=h.bucket g
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,K,N,YI⟩|⟨D,K,N⟩|⟨D,K,N⟩|⟨D,K⟩|⟨D,K,N,YI⟩|⟨D,K,N⟩|⟨D,K,N,_⟩|⟨D,K⟩:=one;exact Zaa 7 F YC D A V x hw U g;exact Zaa 14 F YC D A V x hw U g;exact ZqU 15 A m V D hw E N K Q B av U yn ya g F;obtain O|O:=ubS h.q.hp (by decide) (28);exact ZqU 18 m V D O A E K R Q B av F U yn ya g;obtain P|⟨P,n⟩:=h.cash67;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain S|S:=step53 k (35);exact ZaH 1 F V D m A O U M ay I S
  obtain W|⟨W,YO,YN,YS,YR,YQ⟩:=h.vCases;exact ZkC 2 D K E R l P B I S O C J W;exact ZnG 8 K E R D Q B A YO O m W YQ I J;exact ZqU 9 D V A K E R m B U l g P C J M ya;obtain M|⟨M,o,YA,YH,YG⟩:=h.uCases;obtain S|S:=ubS h.modT (by decide) (0);exact Zac 2 P S M;exact ZkC 1 D V K E R U S B I M m O C J;exact ZmW 24 D V A K E R P B J U g C uv F YA;obtain O|O:=ubS h.q.hp (by decide) (25);exact ZqU 19 m V D O A E YI K Q B av F U yn ya g;exact ZmW 25 D l V av A YI E K U I B m O C J
  obtain O|O:=ubS h.q.hp (by decide) (22);obtain P|P:=step53 i (0);exact ZmW 27 D la A O N E R Q B U av P F un g;exact ZqU 10 D V A N R E l U av B yn ya g m F P;obtain P|⟨P,n⟩:=h.cash67;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqU 25 N E R D l P B A M ay m O C I J;exact ZqU 11 D V A N E R m B U l g P C J M ya;obtain M|⟨M,o,YA,YH,YG⟩:=h.uCases;exact ZkC 3 D V N E R U P B I m O C M J;exact ZmW 26 D V A N E R P B J U g C uv F YA
  obtain ⟨O,f⟩|⟨O,f,YB,s⟩|⟨O,f,YB,s⟩|⟨O,f,YB,s,YU⟩|⟨O,f,YB,s,YU⟩:=h.ubv high;obtain P|⟨P,n⟩:=h.cash67;exact yk 6 O P;obtain M|M:=ubS h.q.hp (by decide) (21);exact ZqU 20 m n av j D d A M N K O B I yn ya;obtain S|⟨S,YP,YV⟩:=h.fix;exact yk 6 P S;obtain W|⟨W,YO,YN,YS,YR⟩:=h.uCases;exact ZnG 10 N n O K B D A d J M W YP C I;exact ZnG 11 N n O K B D A d YN J um C YP I;obtain ⟨P,n⟩|P|⟨P,n,YT,YL⟩|⟨P,n,YT,YL⟩:=h.ueM high;exact yk 8 O P;obtain M|M:=ubS h.q.hp (by decide) (21)
  obtain S|S:=step53 p (194);obtain W|W:=step53 i (0);exact Zaq 22 F s S D YB M YC W;obtain YF|YF:=ubS h.q.hp (by decide) (20);exact Zaj 6 YE d YF x F YC g;exact ZnG 14 N s K D l O B A P YF m F I W;obtain W|W:=step53 i (0);exact ZnG 5 A D YB M N S K l O B F YC g W;exact ZnG 9 N S K D j d B YC l I O m F W;exact ZnG 13 N s K D l O B A P m M C J I;obtain M|⟨M,o,YA,YH,YG,YJ⟩:=h.vCases;exact ZnG 6 A YL D f N K C l O B n J I M;exact yk 5 n o;obtain M|⟨M,o,YA,YH,YG,YJ⟩:=h.vCases
  exact ZnG 19 YB YL D f A N K B l O J n I M;exact yk 5 n o;obtain P|P:=ubS h.q.hp (by decide) (20);exact Zaj 25 YE x f d P YC g;obtain M|⟨M,o,YA,YH,YG,YJ⟩:=h.vCases;obtain S|S:=ubS h.q.hp (by decide) (21);obtain W|W:=step53 e (0);exact Zap 0 J d YB j f g S W;obtain YF|YF:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YK|YK:=step53 k (53);exact ZbE 13 YE D A d f M I YK;exact ZnG 15 N s K A D l O P B I W J YK M;exact ZaB 19 YE d f M S YF ya g;exact ZnG 16 N s K A D high.w5 l O B S f J I M
  exact Zag 9 YE YB j J o M;obtain P|P:=ubS h.q.hp (by decide) (21);exact Zak 22 F A f d P m x g;obtain M|⟨M,o,YA,YH,YG,YJ⟩:=h.vCases;exact ZnG 12 N s K B l D O A d m M P C I;exact Zad 0 m j f o M;obtain P|P:=ubS h.q.hp (by decide) (21);exact Zak 22 F A f d P m x g;obtain M|⟨M,o,YA,YH,YG,YJ⟩:=h.vCases;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZnG 12 N s K B l D O A d m M P C I;exact ZqU 23 N K s D high.w5 d m F l O B S ya C I;exact Zad 0 m j f o M;obtain ⟨O,f⟩|O:=se I D
  simp only at f;exact ZqU 26 j h.pay.floor D av m d A yn ya f R Q B C I;exact ZqU 27 j h.pay.floor O av m d A yn ya K R Q B C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqU 21 E y R V A U Q d av yn ya m C YD I J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqU 22 E y R V A U Q d av yn ya m C cm I J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YM|⟨YM,YW⟩:=h.cash67;exact ZqU 24 y E V j A d R I U l YM J yn ya YD C;exact ZnG 17 y E R V A d I U YM av m C un YD J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xQO (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):xAb z:=by
 have h:=pay ⟨8414256,8414256,-9233999,1817156,5790603,-7607618,-481318,0,2653722,12916869,169871,832004,-4145474,0,270906,0,102065⟩ ⟨by decide,by decide,by decide,zWa⟩
 dsimp only [xAb,holds,coords,xDl,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zYO:EvenRules53 256 ⟨505081015,302383695,-413469835,202003482,148559984,-151191573,-200065637,-16060050,49180269,10,0,32120106,420885,0,0,0,0⟩:=by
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
  obtain J|J|J:=cost
  obtain G|⟨G,I,S,R,l,g⟩:=h.vCases;obtain L|L:=ubS h.q.hp (by decide) (0);obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zdd 24 h.q.hi m A P K J F E B M C;obtain N|N:=step53 i (0);exact Zdd 27 A B J K L D M P Q E N C;exact Zdd 19 J A F Q x B h.q.hr E M W N C;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zdd 25 h.b0 J A F o E L G B P s M;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);exact Zdd 21 J A N F E h.b0 B L U M C
  exact Zdd 20 J A F D E W N Q B M U C;obtain L|L:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zcj 0 A L B J F E W n h.q.hi M G;exact Zac 3 Q L I;obtain ⟨G,I⟩|⟨G,I⟩|⟨G,I,S,R⟩|⟨G,I,S,R⟩|⟨G,I,S,R⟩|⟨G,I,S,R⟩|⟨G,I,S,R⟩:=h.ucJ;exact Zcj 1 hz.hw J G D F K W E Q B M C;exact Zdd 22 F J V I D Q B E W h.q.hi U M;exact Zcj 2 hz.hw V D K J F Q E O B M C;exact Zcj 2 hz.hw V D K J F Q E O B M C;exact Zcj 2 hz.hw V D K J F Q E O B M C;exact Zcj 2 hz.hw V D K J F Q E O B M C
  exact Zdd 26 h.q.he.1 V D K J F Q E O B M C;exact Zdd 23 f A D J F W E j Q B U M
 ·intro k r e w a H G c b v i p T u h lev hb0 K R hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,J,n,j,O,g,o,m,P,f,I,d,x,s⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have C:=h.q.hc
  have L:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain F|F:=ubV hb0 (by decide) (0)
  obtain E|E:=step53 k (0);exact ZmS 21 h.bi A L h.so K I F E C Q B J h.q.hv.1;obtain D|D:=step53 k (1);exact ZmS 17 A K L I h.so F P C h.bi h.q.hi B J E;obtain M|⟨M,N,W,V,U,S⟩:=h.vCases;exact ZmS 18 A K L I C F h.so h.bi h.q.hi J M B D;exact ZmS 16 A K I N C F h.so J B h.q.hv.2 h.bi D h.q.hi;exact ZmS 20 F A L h.so hw K I h.bi R C O J B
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
  have hw:r+1<=w:=high.hw
  obtain ⟨W,la,lb⟩:=h.peak high.toHigh53
  obtain Q|Q:=ubV hb0 (by decide) (2)
  obtain E|E:=ubS h.q.hp (by decide) (102);obtain D|⟨D,J,YB,d,YA,l⟩:=h.vCases;obtain L|L:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZmS 15 h.b0 la B R L A Q E m C N K j;exact ZaH 27 C h.b0 R Q A E F L M K j;exact Zag 7 C Q d A E J j;exact ZmS 19 Q B A R M I h.b0 N m j E C K;obtain E|⟨E,V,YF,YE,YD,YC⟩:=h.vCases;obtain D|⟨D,J⟩|⟨D,J⟩|⟨D,J⟩:=h.bucket j;obtain ⟨L,O⟩|⟨L,O,U,f⟩|⟨L,O,U,f⟩|⟨L,O,U,f,x⟩|⟨L,O,U,f,x⟩:=h.ubv high.toHigh53;exact ZmS 12 W L A Q n M s P N I F E D
  exact ZmS 8 W O o U A Q S I M E P N D;exact ZmS 14 W o A Q n M P N I O C D E;exact ZmS 13 W o A Q n M s P N I F E D;exact ZmS 13 W o A Q n M s P N I F E D;exact ZmS 9 W B A la R I F K M J D N C;exact ZmS 10 W B A la R I F K M m D N C;exact ZmS 11 W B A la R I F K M m J N C;obtain D|⟨D,J⟩|⟨D,J⟩|⟨D,J⟩:=h.bucket j;exact ZmS 4 A B Q S M P I g N C V D E;exact ZmS 5 A B S R I g M J D V N C E;exact ZmS 6 A B S R I g M m D V N C E;exact ZmS 7 A B S R I g M m J V N C E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qh3 (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):qxJ z:=by
 have h:=pay ⟨505081015,302383695,-413469835,202003482,148559984,-151191573,-200065637,-16060050,49180269,10,0,32120106,420885,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zYO⟩⟩
 dsimp only [qxJ,holds,coords,qrD,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qav:Rules53 .p 32 ⟨56227268,47673114,-67385903,17904589,19821301,-37725750,-11855188,2436261,3119215,89584603,0,-4872514,-10169646,0,952494,687492,716219⟩:=by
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
  obtain ⟨B,C,F,N⟩|⟨B,C,F,N,l⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩:=cost
  obtain K|⟨K,U⟩:=h.cash67;obtain ⟨V,P⟩|⟨V,P⟩|⟨V,P,R,j⟩|⟨V,P,R,j⟩|⟨V,P,R,j⟩|⟨V,P,R,j⟩|⟨V,P,R,j⟩:=h.ucJ;exact yk 8 K V;obtain g|g:=step53 i (0);exact Zeh 6 kz S Q B M O C F N A o E G h.b0;exact Zeh 4 Q C F N A h.so B h.q.hK f E S K W g;exact ZbH 25 f B M R P Q x C F N A S K G D;exact ZbH 25 f B M R P Q x C F N A S K G D;exact ZbH 25 f B M R P Q x C F N A S K G D;exact ZbH 25 f B M R P Q x C F N A S K G D;exact ZbH 25 f B M R P Q x C F N A S K G D;exact ZbH 26 h.so d K O M B Q C F N E A G D
  exact ZbH 27 h.so d S O M B Q C F l E A G D;obtain ⟨K,U⟩|⟨K,U⟩|⟨K,U,n,m⟩|⟨K,U,n,m⟩|⟨K,U,n,m⟩|⟨K,U,n,m⟩|⟨K,U,n,m⟩:=h.ucJ;exact Zeh 3 d K O B M h.q.he.1 Q I J C E A G D;exact ZbH 24 B S U I J C A x G h.limit O f uv o D;exact Zeh 5 W S Q B M O I J C A o E G D;exact Zeh 5 W S Q B M O I J C A o E G D;exact Zeh 5 W S Q B M O I J C A o E G D;exact Zeh 5 W S Q B M O I J C A o E G D;exact Zeh 5 W S Q B M O I J C A o E G D;exact Zeh 7 ur d h.pay.pole.1 O B M Q I J F E A G D
  exact Zeh 8 ur d h.pay.pole.1 O B M Q I J C E A G D;exact Zeh 0 h.so S Q B uk s kz f I C F A G D;exact Zeh 1 h.so S Q B uk s kz f I J F A G D;exact Zeh 2 h.so S Q C B uk s kz f I J A G D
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
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  exact ZiN 23 J A h.so h.b0 h.q.hL O M S D K I gr F E P N;exact ZiN 24 A J h.so O h.q.hL h.b0 C M K D I gr F E P N;exact Zlb 26 B J ef O A C h.bi M K I D gr F E P N;exact ZiN 21 h.pay.pole.1 Q h.q.hL O I gr B hw her A E D R h.bi N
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step Q
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,F⟩|⟨C,F,K,O⟩|⟨C,F,K,O⟩|⟨C,F,K⟩:=eqn;obtain E|E:=nu;exact Zsf 10 E B hk hs hX F hL I S R P C N D Q U A;exact Zsf 7 V hX hL F R f I W N hk hs E C P D A Q;obtain E|E:=nu;exact Zsf 11 E B hk hs K O F I S R P C N D Q U A;exact Zsf 8 V K F O R f I W N hk hs E C P D A Q;obtain E|E:=nu;exact Zsf 12 E B hk hs K O F I S R P C N D Q U A;exact Zsf 9 V K F O R f I W N hk hs E C P D A Q;exact ZiN 22 B S hs P A F C K I j U N J h.q.hr D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact Zsf 13 C V hk hs xmu y lmu hL R S m h.q.ha N P D J A;exact Zsf 6 B S hs P A xmu lmu y j U m C J h.q.hr N D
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
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,x⟩|⟨J,x⟩|⟨J,x⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,D,K,n⟩|⟨C,D,K⟩|⟨C,D,K⟩|⟨C,D⟩|⟨C,D,K,n⟩|⟨C,D,K⟩|⟨C,D,K,_⟩|⟨C,D⟩:=one;exact Zaa 6 O YC C A R h.q.hv.2 hw U hg;exact Zaa 13 O YC C A R h.q.hv.2 hw U hg;exact ZiN 9 A j f R C hw I D K B d o ya U hg O;exact Zlb 27 C j d o A la R M I D B U hg f E F;obtain P|P:=ubS h.q.hp (by decide) (12);exact ZiN 2 C j la f A P K D n B d o ya U O hg;obtain N|⟨N,V⟩:=h.cash67;obtain m|m:=step53 k (19);exact ZiN 0 C A R f P D K n B s j N J U m O
  exact ZiN 15 R o C P f K n D B j N S J m E;exact ZiN 1 C N o d A R K D n U J B P f E F;obtain P|P:=ubS h.q.hp (by decide) (11);obtain N|N:=step53 i (0);exact ZiN 7 C j la A P D M K o B d YC O U N hg;exact ZiN 6 C j d o A la R M D K B U hg f O N;obtain N|⟨N,V,YA,YB,YF⟩:=h.uCases;exact ZiN 3 C h.pay.pole.1 A R U D M K s B J P N f F E;obtain m|m:=ubS h.q.hp (by decide) (12);exact ZiN 5 C V R f A m M D K B s U uv O hg YA;exact ZiN 4 C V A R U D M K s B J uv N m E F
  obtain ⟨P,W⟩|⟨P,W,g,YD⟩|⟨P,W,g,YD⟩|⟨P,W,g,YD,YG⟩|⟨P,W,g,YD,YG⟩:=h.ubv high;exact ZiN 18 O P d C A l f o s I D K B S J E;obtain N|N:=ubS h.q.hp (by decide) (10);exact ZiN 27 g C S Q A N I K D B o j P YC hg O;obtain m|m:=step53 p (79);exact ZiN 10 A g C W N f I D K B s j P S J E;exact ZiN 10 A g C W N f I D K B s j P S J E;obtain N|N:=ubS h.q.hp (by decide) (10);exact ZaB 15 h.q.he.2 A Q W l N YC hg;exact ZiN 16 f high.w5 A C Q W I D K s B S j P J E;exact ZiN 25 W C A l I D K s B S j P f F J E
  exact ZiN 25 W C A l I D K s B S j P f F J E;obtain ⟨P,W⟩|P:=se J C;simp only at W;obtain ⟨N,V⟩|⟨N,V,YA,YB⟩|⟨N,V,YA,YB⟩|⟨N,V,YA,YB,YF⟩|⟨N,V,YA,YB,YF⟩:=h.ubv high;exact ZiN 19 O N d C A l f o s I M D B S J E;exact ZiN 8 A o C V Q I M D B S j f N F E J;exact ZiN 17 f high.w5 A C Q V I M D s B S j N J E;exact ZiN 26 V C A l I M D s B S j N f F J E;exact ZiN 26 V C A l I M D s B S j N f F J E;exact ZiN 20 F j d P A l f o s I M D B S J E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZiN 12 l j o d la Q R I M y x J U f F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZiN 13 l j o d la Q R I M y cm J U f F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YE|YE:=ubV hb0 (by decide) (26);exact ZiN 11 l la YE j A R Q d o I M y U x E F;exact ZiN 14 l YE j o d A cm R Q I S M f y E F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qZz (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):qYQ z:=by
 have h:=pay ⟨56227268,47673114,-67385903,17904589,19821301,-37725750,-11855188,2436261,3119215,89584603,0,-4872514,-10169646,0,952494,687492,716219⟩ ⟨by decide,by decide,by decide,qav⟩
 dsimp only [qYQ,holds,coords,xcB,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qbG:MixRules62 .psi 128 ⟨980846,500,-3078642,578344,1086724,-1664928,-402049,0,54103,3777691,17223,228205,-569761,5108,52277,0,40085⟩ 0:=by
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
  obtain ⟨D,F,YK,f⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩:=cost
  obtain ⟨YB,g,YI,l⟩|⟨YB,g,YI,l,YL⟩:=uqn (mix) D (by decide);obtain ⟨V,s⟩|⟨V,s⟩|⟨V,s,YA,YC⟩|⟨V,s,YA,YC⟩|⟨V,s,YA,YC⟩|⟨V,s,YA,YC⟩|⟨V,s,YA,YC⟩:=h.ucJ;obtain R|R:=ubS h.modT (by decide) (0);exact ZiE 23 D d G n S YD K M f A F R B V;obtain Q|Q:=step53 k (-1);exact ZjR 1 N d D re K M A F f R uk C B Q;exact ZiE 25 d D O S n G K M A F f R Q o;obtain R|R:=ubS h.q.hp (by decide) (0);obtain Q|Q:=step53 i (0);obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact ZjR 0 N D O S re K M A F f j G o Q;exact Znh 24 J P ya D O S re K M A F f j G o Q;obtain P|P:=step53 b (0);obtain YE|YE:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZjR 6 K M A F f x S D hz.hw N P n C Q;exact ZjR 6 K M A F f x S D hz.hw N P n C Q;obtain YE|YE:=step53 k (-1);exact Zad 17 B d C D N P YE;obtain YJ|YJ:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZjR 5 K M A F f x S D N G YE n C Q;exact ZjR 5 K M A F f x S D N G YE n C Q
  exact ZiE 24 n D d S R G h.q.hi K M f A F j o;exact ZiO 6 d D s YA O S n G K M F f A j o;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain Q|Q:=ubS h.q.hp (by decide) (0);exact Zab 21 YD YA Q D s;exact ZjR 4 K M A F f O G Q n kz C uv j V;exact Znh 23 d O D s G n K M f A F j V B R ya;exact ZiO 12 O D YA s av G n K M A F f j V I;obtain R|⟨R,U⟩:=h.neg hz;exact ZiO 8 d YA YC s D O S n G K F f A j V;exact Zdg 10 K YC A F f D s av n YD j G h.q.hi R o;exact ZiO 10 d YA YC s D O G n K A F f B j V
  obtain V|⟨V,s⟩:=h.cash67;obtain ⟨R,U⟩|⟨R,U⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩:=h.ucJ;exact yk 8 V R;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Znh 22 D U d Q ay G n S l M f A F j B o;obtain P|P:=step53 k (-1);exact ZjR 2 I d D re l M A F f j V C P B;exact ZiE 26 d D O S n G l M A F f j P o;exact ZiO 7 d D U m O S n G l M F f A j o;exact ZiO 0 D U m O l M A F f G n C uv j V;exact ZiO 13 O D m U av G n l M A F f j V I;exact ZiO 9 d m W U D O S n G l F f A j V
  exact ZiO 11 d m W U D O G n l A F f B j V;exact ZiE 22 D d O G n S l M f A F V B o;obtain ⟨YB,g⟩|⟨YB,g,YI⟩:=uhz (mix) D (by decide);obtain V|⟨V,s⟩|V:=h.noGPay;exact Zae 8 I D V az d hz.hw h.b0 C B;exact ZiO 14 O s h.pay.floor av S D hz.hw re n C G K A E F;obtain ⟨R,U⟩|⟨R,U⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩:=h.ucJ;exact ZiO 16 O U V av S D hz.hw re n C G K A E F;exact ZiO 1 D V U K A E F j J S G n C uv o;obtain Q|Q|Q|Q|⟨Q,YH⟩|Q|Q|Q:=h.ucM;exact yk 8 R Q;exact gk 0 U Q
  exact Zdg 16 K W D O S j o A E F Q N G C B;exact Zdg 6 K Q A E F J j R D O I N G C B;exact Zdg 2 K YH A E F J D O S N j o G C B;exact ZiO 19 Q m D O I K A E F j R N G C B;exact ZiO 20 Q K A E J F j D O S o N G C B;exact ZiO 25 Q K J A E F j D O S o N G C B;obtain Q|Q|Q|Q|⟨Q,YH⟩|Q|Q|Q:=h.ucM;exact yk 8 R Q;exact gk 0 U Q;exact Zdg 19 K W A E j D G O n S o F Q I N;exact Zdg 5 K Q A E F J j R D O N G n I B;exact Zdg 3 K YH A E F J j R D O N G n B I;exact Zbx 3 W Q K A E F j R D O n G C B N
  exact ZiO 22 Q K A E J F j R D O n N G C B;exact ZiO 27 Q K J A E F j R D O n N G C B;exact Zdg 12 K W A E F j R m D O N n G C B;obtain Q|Q|Q|⟨Q,YH⟩|Q|Q|Q:=h.zero67;exact yk 8 R Q;exact gk 0 U Q;obtain P|P|P|P|⟨P,YG⟩|P|P|P:=h.ucM;exact yk 8 R P;exact gk 0 U P;exact Zdg 8 K W A E F j D O G n S I P N o;exact Zdg 6 K P A E F J j R D O I N G C B;exact Zdg 3 K YG A E F J j R D O N G n B I;exact Zdg 27 W P K F A E j R D O N G n I B;exact ZiO 23 P K A E J F j R D O N G n B I
  exact Zdg 0 P K J A E F j R D O N G n B I;obtain P|P|P|P|⟨P,YG⟩|P|P|P:=h.ucM;exact yk 8 R P;exact gk 0 U P;exact Zdg 9 K W A E F j D hz.hw S N G C B P o;exact Zdg 5 K P A E F J j R D O N G n I B;exact Zdg 4 K P A E F J D O S I j G C B o;exact Zdg 26 W P K F A E j D O S I G o C B;exact ZiO 21 P K A E J F j D O S I G o C B;exact ZiO 26 P K J A E F j D O S I G o C B;exact Zbx 0 W Q K F A E j D O S I G o C B;exact ZiO 24 Q K A E J F j D O S I G o C B;exact Zdg 1 Q K J A E F j D O S I G o C B
  obtain Q|Q|Q|⟨Q,YH⟩|Q|Q|Q:=h.zero67;exact yk 8 R Q;exact gk 0 U Q;obtain P|P|P|P|⟨P,YG⟩|P|P|P:=h.ucM;exact yk 8 R P;exact gk 0 U P;exact Zdg 15 K W A E F G n S I j D m N P o;exact Zdg 5 K P A E F J j R D O N G n I B;exact Zdg 2 K YG A E F J D O S N j o G C B;exact Zbx 5 hz.hw W P D O S K E F A j o G C B;exact ZiO 4 S P J D O hz.hw K A E F j G o C B;exact ZiO 5 S P J D O hz.hw K A E F j G o C B;obtain P|P|P|P|⟨P,YG⟩|P|P|P:=h.ucM;exact yk 8 R P;exact gk 0 U P;exact Zdg 14 K W A E F D hz.hw S N j G C P B o
  exact Zdg 6 K P A E F J j R D O I N G C B;exact Zdg 4 K P A E F J D O S I j G C B o;exact Zbx 1 W P K E F A D O S I j o G C B;exact ZiO 21 P K A E J F j D O S I G o C B;exact ZiO 26 P K J A E F j D O S I G o C B;exact Zbx 2 W Q K E F A D O S I j o G C B;exact ZiO 24 Q K A E J F j D O S I G o C B;exact Zdg 1 Q K J A E F j D O S I G o C B;obtain V|⟨V,s⟩|V:=h.noGPay;exact Zae 8 I D V az d hz.hw h.b0 C B;exact ZiO 15 O s h.pay.floor av S D hz.hw re n C G g A E F
  obtain ⟨R,U⟩|⟨R,U⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩:=h.ucJ;exact ZiO 17 O U V av S D hz.hw re n C G g A E F;exact ZiO 2 D V U g A E F j J S G n C uv o;exact Zdg 23 g W D O S j o A E F J N G C B;exact Zdg 24 g W A E F J D O S n j G C B o;exact Zdg 21 g W A E F j R m D O N n G C B;exact Zdg 20 g W A E F j D O J S G n C B o;exact Zdg 22 g W A E F j D J O S n G C B o
  obtain ⟨YB,g⟩:=ugc (mix) D (by decide);obtain V|⟨V,s⟩|V:=h.noGPay;exact Zae 13 I D V az d hz.hw h.b0 C B;obtain R|⟨R,U⟩:=h.cash67;exact yk 6 V R;exact Zbx 4 re U az S D O hz.hw K A E F V G C B;obtain ⟨R,U⟩|⟨R,U⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩|⟨R,U,m,W⟩:=h.ucJ;exact ZiO 18 O U V av S D hz.hw re n C G K A E F;exact ZiO 3 D V U K A E F j J S G n C uv o;exact Zdg 17 K W D O S j o A E F J N G C B;exact Zdg 18 K W A E F J D O S n j G C B o;exact Zdg 11 K W A E F j R m D O N n G C B
  exact Zdg 7 K W A E F j D O J S G n C B o;exact Zdg 13 K W A E F j D J O S n G C B o
  obtain ⟨YB,g⟩:=ugT (mix) D (by decide);exact ZjR 3 I rb D O S K A E j x F G C B;obtain ⟨YB,g,YI⟩|⟨YB,g,YI⟩|⟨YB,g⟩:=uqo (mix) D (by decide);obtain V|⟨V,s⟩:=h.cash67;exact ZjR 8 YD F D G YF kz n K M A E j V B;exact Zdg 25 s av F D uk YF kz n K G h.q.hi M A E V;exact ZjR 7 YD F D n kz YF uk G g M j x A E;obtain V|V:=ubS h.q.hp (by decide) (31);exact Zai 8 B YB YF n V;exact ZiE 27 h.q.hi uk F YF j uv V n kz G K M A E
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
  obtain ⟨E,D⟩|⟨E,D⟩|⟨E,D,j⟩|⟨E,D,j⟩|⟨E,D⟩:=cost
  obtain ⟨V,o⟩|⟨V,o,YA⟩:=ulh (ucN mix hp) E (by decide);obtain M|M:=hf;obtain Q|Q:=ubV hb0 (by decide) (-49);exact Zrq 8 F lf D Q B W A M m U R I l J un;obtain n|n:=ubS (show (a-a%2)%2=0 by omega) (by decide) (255);obtain O|O:=ubS h.q.hp (by decide) (127);exact Zfm 12 O h.pay.floor D Q I U R l M F h.q.ha B W A un m;obtain P|⟨P,x⟩|⟨P,x⟩|⟨P,x⟩:=h.bucket m;exact Zsg 20 h.pay.floor D Q F f h.q.hc B A O U s l h.q.hK I P J;exact Zsg 17 h.pay.floor D Q F f B x A U R l h.q.hK I M J P
  exact Zsg 19 h.pay.floor D Q F f B W A U s l h.q.hK I M J P;exact Zsg 18 h.pay.floor D Q F f B x A U R l h.q.hK I M J P;exact Zlc 26 h.pay.floor D Q F n ya B W A l un U s I M J m;exact Zrp 4 F D M S l C B W A f I U N yn ya m K;obtain M|M:=hf;obtain Q|Q:=step53 k (512);exact Zrq 5 V D S F C B W I M U J K g um m;exact Zrq 7 F lf D E B W g M m uv U s I J Q;exact Zrp 3 V D S M F C B W f I U N A yn ya m K
  obtain ⟨V,o,YA⟩:=uet (ucN mix hp) E (by decide);obtain M|M:=hf;exact Zrq 0 E S F C D B W I M U uv g um K m;obtain Q|Q:=h.far1 m more E;obtain n|n:=ubS h.q.hp (by decide) (70);obtain O|O:=step53 i (0);exact Zsg 4 E S M n F C B I D W A f N m O un;obtain P|P:=ubS h.q.hp (by decide) (69);exact Zah 2 s E S h.b0 M P R h.q.ha N m;exact Zsg 6 E W M S F C D B g f I un P U N O;obtain O|⟨O,d⟩|⟨O,d⟩|⟨O,d⟩:=h.bucket m;obtain P|⟨P,x⟩:=h.cash67;exact Zrq 1 E S F C D h.q.hc B g P I O n U K J
  exact Zsg 5 E f M S F C D h.q.hc B O P I U J n K;exact Zlc 15 E S M F C B D d f I U N A yn ya O K;exact Zlc 17 E S M F C B D W f I U N A yn ya O K;exact Zlc 16 E S M F C B D d f I U N A yn ya O K;exact Zlc 18 E S M F C B D W f I U N A yn ya Q K;obtain ⟨V,o,YA⟩|⟨V,o⟩:=umh (ucN mix hp) E (by decide);exact Zrq 10 E j S F C W o g uv U K I gr m J;exact Zsg 26 F h.pay.floor f B W j gr V hw her g uv U R I J
  obtain ⟨V,o⟩:=uqh (ucN mix hp) E (by decide);obtain M|⟨M,YB⟩:=h.cash67;exact Zsg 25 F h.pay.floor f B W j E gr hw her g I U uv un J;exact Zfm 13 ef YB W E gr hw f uv U F C j B M I J
  obtain ⟨V,o⟩:=uqi (ucN mix hp) E (by decide);exact Zsg 24 F h.pay.floor f B W D E gr hw her uv U R A I J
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step Q
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain D|D:=nu;exact Zit 12 D I hs J A hL wx1 E wx0 B m U V K O C N Q;exact Zfm 0 J A I hs wx1 E K D O f hL W j C wx0 Q;obtain D|D:=nu;exact Zit 13 D I hs J A wx1 wx3 E wx0 B m U V K O C N Q
  exact Zfm 1 J A I hs wx3 E K D O f wx1 W j C wx0 Q;obtain D|D:=nu;exact Zit 14 D I hs J A wx1 wx3 E wx0 B m U V K O C N Q;obtain S|S:=step53 k (21);exact Zsg 9 hk I K D O J A E wx1 wx3 W j S N wx0 Q;exact Zsg 21 I hs W f O J A E wx1 wx3 D wx0 S K h.q.hi Q;obtain D|D:=nu;exact Zit 10 J A wx2 E lmu D I hs F o K O h.q.hi h.q.hr B U V C;exact Zrq 9 J A I hs wx2 E wx0 O C B o h.q.hr K F h.q.hi
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-256+2*U67<=yW:=Zaf 12 y2 ur67;obtain P|P:=nu;exact Zit 11 P I hs J A y71 lmu hL n B m U V K O C N F;obtain D|⟨D,d⟩:=uca nuq;exact Zsg 27 J A I hs y71 K P O f n lmu W j D F C;exact Zfm 4 rv I hs y71 P K x O J A s n D F B C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,psiSpec] at extra;obtain ⟨D,P,U,YJ⟩|⟨D,P,U⟩|⟨D,P,U⟩|⟨D,P⟩|⟨D,P,U,YJ⟩|⟨D,P,U⟩|⟨D,P,U,_⟩|⟨D,P⟩:=one
  obtain ⟨l,d,YG,YF⟩:=wcn (extra) D (by decide);exact Zaa 8 B h.q.ha D A o YM hw YL hg
  obtain ⟨l,d,YG⟩:=wco (extra) D (by decide);exact Zaa 15 B h.q.ha D A o YM hw YL hg
  obtain ⟨l,d,YG⟩:=uqj (extra) D (by decide);exact Zlc 22 A D o hw m J K E YL P U N av yn ya hg B
  obtain ⟨l,d⟩:=uqk (extra) D (by decide);obtain O|O:=ubS h.q.hp (by decide) (57);obtain Q|Q:=step53 i (0);exact Zar 0 j D la A O h.q.ha YL B hg Q;exact Zlc 27 o la D A J K E I P ut av yn ya hg m B Q;obtain Q|⟨Q,YC⟩:=h.cash67;obtain ⟨S,W⟩|S|⟨S,W,x,n⟩|⟨S,W,x,n⟩:=h.ueM high;exact yk 8 Q S;exact Zfm 2 J K E I P ut Q D M A S m O C V F;exact Zsg 8 D o A J K I P E M m B ut Q hg W C;exact Zay 6 j D o x A hw YM YL hg B;obtain S|⟨S,W,x,n,YK⟩:=h.uCases;exact Zrq 2 D o J K P E I Q M F S O m C V
  exact Zsg 7 D o A J K I P E Q M uv m B hg x C
  obtain ⟨l,d,YG,YF⟩:=uql (extra) D (by decide);obtain O|⟨O,f⟩:=h.cash67;obtain Q|Q:=ubS h.q.hp (by decide) (51);exact Zrp 0 o la D m Q A J K E P YJ ut O yn ya B hg;exact Zrq 3 D o J K YJ E P ut O M F Q m C V;exact Zlc 19 D o A J K P YJ E av M m B yn ya O hg C
  obtain ⟨l,d,YG⟩:=uqm (extra) D (by decide);obtain O|O:=ubS h.q.hp (by decide) (44);exact Zrp 1 o la D m O A J K E I U N av yn ya B hg;obtain Q|Q:=step53 i (0);obtain S|S:=step53 k (83);exact Zak 15 C D O o YL Q S B;obtain YA|⟨YA,YB⟩:=h.cash67;obtain YD|⟨YD,YP,Ym,Yj,Yf,YT⟩:=h.vCases;exact Zrq 6 YL M J K E I U D ut YA F O S C YD;exact Zfm 3 J K E I U N D A YP YT O m YD F M YL;exact Zsg 22 o YB av A D O m J I U E YA F M YL S;exact Zrq 4 D o J K U E I ut um M F O m B Q
  obtain ⟨l,d,YG,_⟩:=uiO (extra) D (by decide);obtain ⟨O,f⟩|⟨O,f,YH,YE⟩|⟨O,f,YH,YE⟩|⟨O,f,YH,YE,YR⟩|⟨O,f,YH,YE,YR⟩:=h.ubv high;obtain Q|⟨Q,YC⟩:=h.cash67;exact yk 6 O Q;exact Zfm 17 R YC av D A lm J U E P O m C M V F;obtain Q|Q:=ubS h.q.hp (by decide) (42);obtain S|S:=step53 p (373);exact ZbP 8 j YE Q D f A S YM B F;exact Zrp 2 m A R M D f Q J S P U E F ut O yn ya;obtain S|S:=step53 p (399);obtain ⟨YA,YB⟩|YA|⟨YA,YB,YQ,YI⟩|⟨YA,YB,YQ,YI⟩:=h.ueM high;exact Zar 13 j f S YB D A Q un O F
  exact Zfm 11 YE J M D m A Q E P U ut O S B YA F;obtain YD|⟨YD,YP,Ym,Yj,Yf,YT⟩:=h.vCases;obtain YO|YO:=ubS h.q.hp (by decide) (43);obtain YN|YN:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay YN YB;exact Zlc 24 A YI D M m f YO J E P U ut O F YN ya YD;exact Zsg 12 A YI D f M YO m J E P U ut O S YD F;exact yk 5 YB YP;exact Zfm 10 YH YI M m D f A J P U S E ut O YB F;obtain ⟨YA,YB⟩|YA|⟨YA,YB,YQ,YI⟩|⟨YA,YB,YQ,YI⟩:=h.ueM high;exact yk 8 O YA
  obtain YD|YD:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zsg 23 f D A Q m J S E P U ut O YA M F V;exact Zac 4 ya YD YA;exact Zsg 10 A f YI D YH m J U E P ut O M V F YB;exact Zsg 11 A f YI D YH m J U E P ut O M V F YB;obtain Q|⟨Q,YC,Yo,Yn,YV,YU⟩:=h.vCases;exact Zrp 6 J YE U E P D A lm yn ya ut O M f j F Q;exact Zag 9 j YH R V YC Q;exact Zfm 6 f YE D A lm J U E P ut O M m B C F;exact Zfm 6 f YE D A lm J U E P ut O M m B C F
  obtain ⟨l,d⟩:=ued (extra) D (by decide);obtain ⟨O,f⟩|O:=se F D;simp only at f;obtain Q|⟨Q,YC,Yo,Yn,YV,YU⟩:=h.vCases;obtain ⟨S,W⟩|⟨S,W,x,n⟩|⟨S,W,x,n⟩|⟨S,W,x,n,YK⟩|⟨S,W,x,n,YK⟩:=h.ubv high;exact Zfm 15 R W h.pay.floor av D A lm J E I f M m Q C F;exact Zsg 13 A n D W R J f E I ut S M m C B F;exact Zrp 5 J n f E I D A lm yn ya ut S M W j F Q;exact Zfm 7 W n D A lm J f E I ut S M m B C F;exact Zfm 7 W n D A lm J f E I ut S M m B C F;obtain ⟨S,W⟩|⟨S,W,x,n⟩|⟨S,W,x,n⟩|⟨S,W,x,n,YK⟩|⟨S,W,x,n,YK⟩:=h.ubv high
  exact yk 8 YV S;exact Zsg 14 A n D R J f E I N YC YU M m V F Q;exact Zag 9 j x R V YC Q;exact Zad 0 m R W YC Q;exact Zad 0 m R W YC Q;obtain Q|⟨Q,YC⟩:=h.cash67;obtain ⟨S,W⟩|⟨S,W,x,n⟩|⟨S,W,x,n⟩|⟨S,W,x,n,YK⟩|⟨S,W,x,n,YK⟩:=h.ubv high;exact yk 8 Q S;exact Zlc 25 A R n O W M m J E I P ut Q yn ya C F;exact Zfm 5 high.w5 W n lm O R m J P E I ut Q M V F;exact Zfm 8 W n O A lm J P E I ut Q M m B C F;exact Zfm 8 W n O A lm J P E I ut Q M m B C F;exact Zfm 18 R YC av O A lm J P E I Q m C M V F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain s|⟨s,YS⟩|s:=hb2 F;exact Zrp 8 s o A J K I y g av M m B N yn ya F C;exact Zlc 20 s o A J K y YS g av M m B N yn ya F C;obtain ⟨l,d⟩|⟨l,d,YG,YF⟩|⟨l,d,YG,YF⟩|⟨l,d,YG,YF,Ys⟩|⟨l,d,YG,YF,Ys⟩:=h.ubv high;exact Zfm 16 R d h.pay.floor av s A lm J I g y M m V C F;obtain O|⟨O,f,YH,YE,YR,YW⟩:=h.vCases;exact Zsg 15 A YF s d R J y I g ut l M m C B F;exact Zsg 16 A YF s R J y I g N f YW M m V F O;obtain O|⟨O,f,YH,YE,YR,YW⟩:=h.vCases
  exact Zrp 7 J YF y I g s A lm yn ya ut l M d j F O;exact Zag 9 j YG R V f O;exact Zfm 9 d YF s A lm J y I g ut l M m B C F;exact Zfm 9 d YF s A lm J y I g ut l M m B C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain s|⟨s,YS,Yx⟩|s:=hb3 F;exact Zrp 9 s o A J K I y cm av M m B N yn ya F C;exact Zlc 21 s o J K cm y YS N av lm F M m V yn ya C;exact Zfm 14 R h.pay.floor s A lm av M m J ut y I cm N C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain s|s:=ubV hb0 (by decide) (26);exact Zlc 23 A o R J F K I av yn ya g y N M m B C;exact Zrp 10 s cm A o R J K av yn ya I y N M m B C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zTJ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0<=T0 128 z d+C*z.mix):qhN z:=by
 have h:=pay ⟨980846,500,-3078642,578344,1086724,-1664928,-402049,0,54103,3777691,17223,228205,-569761,5108,52277,0,40085⟩ (0) ⟨by decide,by decide,by decide,qbG⟩
 dsimp only [qhN,holds,coords,qnT,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zV0:JRulesB72 .d .psi 2048 ⟨36123717,6389896,-101494547,22350618,28396780,-50747259,-13772646,8846377,1873136,79106098,0,-7781472,-15060430,51014,1440583,0,1033135⟩ 0 0:=by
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
  obtain ⟨C,D,YI,R⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain ⟨o,n,YB,YG⟩|⟨o,n,YB,YG,YM⟩:=uqn (mix) C (by omega);obtain Q|⟨Q,YF,YL,YK,YJ,YH⟩:=h.vCases;obtain ⟨K,O⟩|⟨K,O⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩:=h.ucJ;exact ZdP 6 C f YA P G m S J R B D l K F;obtain d|d:=ubS h.q.hp (by omega) (0);obtain YE|YE:=ubS (show (a-a%2)%2=0 by omega) (by omega) (0);obtain x|x:=step53 i (0);exact ZdP 10 V C P re f J R B D j K G Q x;obtain YD|YD:=step53 k (-1);exact ZdP 12 J R B D N s O YA uk m E o V F YD;exact ZdP 8 f J R B D S C d N m E G YD x
  obtain x|x:=step53 i (0);exact ZdP 14 h.limit ya C P re YE J R B D j K G Q x;exact ZdP 3 C YA YE J R B D S m F V N G x;exact ZdP 7 YA O C J R B d m G E D s j K Q;obtain d|d:=ubS h.q.hp (by omega) (0);exact Zab 21 h.q.he.2 U d C O;exact ZdP 13 az C U YA G m d J D R B j K s Q;exact ZdP 4 C O U P J R B D G m g j K s Q;exact ZdP 5 C O U P J R B D G m h.q.he.2 j K s Q;exact ZdP 4 C O U P J R B D G m g j K s Q;exact ZdP 5 C O U P J R B D G m h.q.he.2 j K s Q;obtain K|⟨K,O⟩:=h.neg hz
  exact ZdP 9 f J R B D P S YH G m kz E N Q;exact ZdP 11 M Q f S C J R B D G g N K l;exact Zgi 10 C f YA P S re G m YG lev R B D F N;obtain ⟨o,n⟩|⟨o,n,YB⟩:=uhz (mix) C (by omega);obtain Q|⟨Q,YF⟩|Q:=h.noGPay;exact Zan 27 lev M Q az C YA hz.hw h.b0 E F;exact Zgi 22 D I C lev J S P az f s B Q G m M F;obtain ⟨K,O⟩|⟨K,O⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩:=h.ucJ;exact Zgi 19 M C S P D I lev J az f s B K G E F;exact Zgi 11 C O J D B I G h.limit S m E lev j uv s l
  exact Zgi 17 V f C P S D I lev J B j l G E F;exact Zgi 16 f D I C lev J P m G E F B j K V;exact Zgi 16 f D I C lev J P m G E F B j K V;exact Zgi 17 V f C P S D I lev J B j l G E F;exact Zgi 20 M f C P S D I lev J B j l G E F;exact Zgi 26 hz.hw f C P S G m n D I lev B j N M
  obtain ⟨o,n⟩:=ugc (mix) C (by omega);obtain Q|⟨Q,YF⟩|Q:=h.noGPay;exact Zan 26 lev M Q az C YA hz.hw h.b0 E F;exact Zgi 24 hz.hw C S P az G m J f s D I lev B M Q;exact Zgi 25 hz.hw f C P S G m J D I lev B j N M
  obtain ⟨o,n⟩:=ugT (mix) C (by omega);obtain Q|⟨Q,YF⟩|Q:=h.noGPay;exact Zan 21 M C Q az YA hz.hw h.b0 lev E F;exact Zgi 27 hz.hw C S P J az f s D B I lev Q G E F;obtain ⟨K,O⟩|⟨K,O⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩|⟨K,O,U,W⟩:=h.ucJ;exact ZpL 0 hz.hw C S P az G m J f s D B I lev M K;exact Zgi 23 C O J D B I G h.limit m S M j uv s lev l;exact Zgi 18 V f C P S J D B I lev j l G E F;exact Zgi 15 f J C P m G E F D B I lev j K V;exact Zgi 21 M f C P S J D B I lev j l G E F
  exact Zgi 18 V f C P S J D B I lev j l G E F;exact Zgi 18 V f C P S J D B I lev j l G E F;obtain ⟨o,n,YB⟩|⟨o,n,YB⟩|⟨o,n⟩:=uqo (mix) C (by omega);exact Zgi 13 av D C j uk YC kz m J f s B I lev G g;exact Zgi 14 av D C j uk YC kz m n f s B I lev G g;exact Zgi 12 av D o j uk YC kz m J f s B I lev G g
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
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D,O⟩|⟨C,D⟩:=cost
  obtain ⟨J,K⟩|⟨J,K,j⟩:=ulh (ucN mix hp) C (by omega);obtain I|I:=hf;exact Zld 19 M D W d S U f Q F I V lev B N R E P;exact Zld 18 x C D W I N R M F Q V lev S U h.q.ha s B;obtain I|I:=hf;exact Zld 12 J D W M S R E N I P Q F m B f V lev;exact Zld 18 x C D W I N R M F Q V lev S U h.q.ha s B
  obtain ⟨J,K,j⟩:=uet (ucN mix hp) C (by omega);obtain I|I:=hf;exact Zld 10 S C W m o R E N I M D Q F U f V lev;exact Zld 22 lev x C W I F D V N R M Q S U h.q.ha s B;obtain ⟨J,K,j⟩|⟨J,K⟩:=umh (ucN mix hp) C (by omega);exact Zld 27 C O W M n K gr her lev S R E m B f N P;exact Zld 20 M O F n gr J hw her S m B f lev N R E P
  obtain ⟨J,K⟩:=uqh (ucN mix hp) C (by omega);exact Zld 14 U M O F n C gr hw her B N o R lev E P
  obtain ⟨J,K⟩:=uqi (ucN mix hp) C (by omega);exact Zld 13 U M D F n C gr hw her B lev N o R E P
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step Q
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by omega);obtain C|C:=nu;obtain O|⟨O,s,YC,YB,YA,o⟩:=h.vCases;exact ZpN 18 V C hk F J N I W P U wx1 D lmu wx0 K Q lev x;exact ZpN 21 C hk F I lmu wx1 D wx0 N S J h.q.hi Q lev B K s o;exact ZpN 13 P hk F W m N S C J I wx1 D K j lmu wx0 Q lev
  obtain C|C:=nu;obtain O|O:=ubS h.q.hp (by omega) (921);exact ZpN 22 C O hk F J N I wx3 D wx1 wx0 P U K x Q lev B;exact ZpN 12 hk E wx3 wx1 wx0 C F I D K P W B O N V J h.q.hi;exact ZpN 14 P hk F W m N S C J I wx3 D K j wx1 wx0 Q lev;obtain C|C:=nu;exact ZpN 19 V C hk F J N I lmu wx3 D wx0 P K x U B Q lev;exact ZpN 15 P hk F W m N S C J I wx3 D K j lmu wx0 Q lev;obtain C|C:=nu;exact ZpN 20 I wx2 D lmu C F hs K P N d n J h.q.hi E lev h.q.hr B;exact Zld 25 lev l K wx2 wx0 E F hs N rv n J I D W B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:(-3*H)+3*U67<=yT:=ZtV 1 y um67
  have w71:(-2*H)+2*U67<=yW:=ZtV 2 y2 ur67;obtain f|f:=nu;exact ZpN 17 V f hk F J N I y71 lmu hL g P K x U B E lev;exact ZpN 16 P n F hs y71 lmu f W d rv N J I K j g E lev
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,o⟩|⟨D,o⟩|⟨D,o⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY D;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,I,N,YC⟩|⟨C,I,N⟩|⟨C,I,N⟩|⟨C,I⟩|⟨C,I,N,YC⟩|⟨C,I,N⟩|⟨C,I,N,_⟩|⟨C,I⟩:=one
  obtain ⟨n,m,YB,YH⟩:=wcn (extra) C (by omega);exact Zay 1 lev g C B hg l hw h.b0 h.q.hv.2 J
  obtain ⟨n,m,YB⟩:=wco (extra) C (by omega);exact Zan 16 J g C B hg lev l h.q.hv.2 hw h.b0
  obtain ⟨n,m,YB⟩:=uqj (extra) C (by omega);exact Zld 11 hw la l C B f M N hg lev F s av d I E J
  have ineq:=ex rfl rfl D C
  obtain ⟨n,m⟩:=uqk (extra) C (by omega);exact Zld 15 Q C lev l B P I hg O f M F av s g J E
  obtain ⟨n,m,YB,YH⟩:=uql (extra) C (by omega);exact Zld 16 Q C l B O f M YC hg lev I F av s g J E
  obtain ⟨n,m,YB⟩:=uqm (extra) C (by omega);exact Zld 17 Q C lev l B P hg O f M N F av s g J E
  obtain ⟨n,m,YB,_⟩:=uiO (extra) C (by omega);obtain ⟨W,S⟩|⟨W,S,x,YE⟩|⟨W,S,x,YE⟩|⟨W,S,x,YE,YG⟩|⟨W,S,x,YE,YG⟩:=h.ubv high;exact Zld 26 lev K C B lm av uv f N D M F I O U ay W;obtain R|⟨R,V,j,YA,YD,YF⟩:=h.vCases;exact Zld 21 lev B C s S K N D M O f J F I Q d W;exact Zld 6 B lev C K N D M F I O f U E s V R YF;obtain R|⟨R,V,j,YA,YD,YF⟩:=h.vCases;exact Zld 23 lev N C B lm D M F I s g d W O S h.q.he.2 R;exact Zag 9 h.q.he.2 x K U V R;exact Zld 24 lev S x C B lm N D f M F I O U ay d W
  exact Zld 24 lev S x C B lm N D f M F I O U ay d W
  obtain ⟨n,m⟩:=ued (extra) C (by omega);obtain ⟨W,S⟩|W:=se D C;simp only at S;obtain ⟨R,V⟩|⟨R,V,j,YA⟩|⟨R,V,j,YA⟩|⟨R,V,j,YA,YD⟩|⟨R,V,j,YA,YD⟩:=h.ubv high;exact Zcn 1 K C B lm av uv f S P D lev M F O U ay R;exact Zld 8 B C s V K S P D lev M O f J F Q d R;exact Zld 9 B C K lm V O S P D lev M F s h.q.he.2 ay d R;exact Zcn 0 V j C B lm f S P D lev M F O U ay d R;exact Zcn 0 V j C B lm f S P D lev M F O U ay d R;exact Zld 7 B d av W K lm f M P I D lev F O U s ay
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zld 5 B l K y P o D lev M O f Q s av d E J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zld 4 B l K M y P cm D lev O f Q s av d E J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zld 3 B l K lm s av O f M un D y P Q o lev E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qiY (z:wb9) (J:ℚ) (b:J+4096<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 2048 d C E -> 0<=d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jf8 z:=by
 have h:=pay ⟨36123717,6389896,-101494547,22350618,28396780,-50747259,-13772646,8846377,1873136,79106098,0,-7781472,-15060430,51014,1440583,0,1033135⟩ (0) (0) ⟨by decide,by decide,by decide,zV0⟩
 dsimp only [jf8,holds,coords,qr8,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem zP4:MixRules62 .psi 256 ⟨322308464,293989247,-289994746,52937158,289652083,-30063857,-141427449,-63971700,44774549,299777497,0,153728982,-44774419,14394672,9034032,0,987588⟩ 0:=by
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
  obtain ⟨B,E,YB,Q⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩:=cost
  obtain ⟨W,U,x,YA⟩|⟨W,U,x,YA,YD⟩:=uqn (mix) B (by decide);obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨O,N⟩|⟨O,N⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩:=h.ucJ;exact ZbV 12 h.q.hs P o M Q d E J K O A D C S;exact ZbV 11 h.q.hs P B M Q E J K j n A C D S;exact ZbV 1 R M g B N Q J E K j n A P l D;exact ZbV 0 R M B N Q J E K j n A P l C D;exact ZbV 0 R M B N Q J E K j n A P l C D;exact ZbV 1 R M g B N Q J E K j n A P l D;exact ZbV 1 R M g B N Q J E K j n A P l D
  obtain O|O:=ubS h.q.hp (by decide) (0);exact ZbV 13 K h.so B s M F O Q J E G A m P f;exact Zcu 27 h.so M B Q J j G E h.b0 A F D f O C;exact ZbV 10 h.q.hs B o M d F Q K D E YA G A f C;obtain ⟨W,U⟩|⟨W,U,x⟩:=uhz (mix) B (by decide);obtain P|⟨P,YC⟩|P:=h.noGPay;exact Zae 9 C B P az h.so hz.hw h.b0 h.q.hv.2 m;exact ZbV 5 E I d B F M hz.hw S J K D P A f C;obtain ⟨O,N⟩|⟨O,N⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩|⟨O,N,R,V⟩:=h.ucJ;exact ZbV 5 E I d B F M hz.hw S J K D O A f C
  exact Zcu 25 B N E I J F s ez K j A D f uv n;exact Zcu 26 s B F M hz.hw E I J K j A D f C n;exact ZbV 4 E I J B F M S K j n A D f m C;exact ZbV 4 E I J B F M S K j n A D f m C;exact Zcu 26 s B F M hz.hw E I J K j A D f C n;exact Zcu 26 s B F M hz.hw E I J K j A D f C n;exact ZbV 6 E I d B F M hz.hw S U K D G A f C
  obtain ⟨W,U⟩:=ugc (mix) B (by decide);exact ZbV 3 E I d B F M hz.hw S J K D G A f C
  obtain ⟨W,U⟩:=ugT (mix) B (by decide);exact ZbV 2 E I d B F M hz.hw S J K D G A f C;obtain ⟨W,U,x⟩|⟨W,U,x⟩|⟨W,U⟩:=uqo (mix) B (by decide);obtain P|P:=ubS h.q.hp (by decide) (31);exact Zai 0 m B o ez P;exact ZbV 9 E I P F B h.so J K G g uk n A D f;exact ZbV 7 g E ez h.so F B o I D j G U A h.b0 f;exact ZbV 8 g E ez h.so F W o I D J j G A h.b0 f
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
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩:=cost
  obtain ⟨F,I⟩|⟨F,I,V⟩:=ulh (ucN mix hp) B (by decide);exact Zle 11 B C h.so M R Q A h.b0 S D O P gr N E K;exact Zle 11 B C h.so M R Q A h.b0 S D O P gr N E K
  obtain ⟨F,I,V⟩:=uet (ucN mix hp) B (by decide);exact ZmK 17 B h.so C M R Q A h.b0 S D O P gr N E K;obtain ⟨F,I,V⟩|⟨F,I⟩:=umh (ucN mix hp) B (by decide);obtain U|U:=hf;exact ZmK 18 F J h.so S D U E R I Q A h.b0 O P N K;exact ZmK 19 F J W h.so U Q I A E P h.q.hv.1 h.b0 O gr N K;exact Zle 8 N gr P J F D hw her S M Q R A h.bi O E
  obtain ⟨F,I⟩:=uqh (ucN mix hp) B (by decide);exact Zle 6 N gr P B D hw her S J M Q R A h.bi O E
  obtain ⟨F,I⟩:=uqi (ucN mix hp) B (by decide);exact Zle 7 N gr P B D hw her S C M Q R A h.bi O E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=W;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain D|D:=h.step P
  specialize eqn D;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 D;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;exact Zsh 2 C S hs wx1 O N V J hL A wx0 E h.q.ha K B m P;exact Zsh 0 wx1 S O hs N F C I U hL J A wx0 E K P B;obtain C|C:=nu;exact Zsh 3 C S hs wx3 O N V J wx1 A wx0 E h.q.ha K B m P
  exact Zsh 1 wx3 S O hs N F C I U wx1 J A wx0 E K P B;obtain C|C:=nu;exact Zsh 4 C S hs wx3 O N V J wx1 A wx0 E h.q.ha K B m P;exact Zsh 5 wx3 S O hs N F C I U wx1 J A wx0 E K P B;exact Zle 14 wx2 J wx0 O A o n E F K hs D W N B I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain Q|Q:=nu;exact Zsh 6 h.q.hs y71 lmu Q S hk f J F h.b0 A I W K j D B;exact Zqf 27 y71 f lmu h.q.hs J Q hs F W O A K j D N B I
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
  have hw:r+1<=w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,d⟩|⟨J,d⟩|⟨J,d⟩:=h.bucket g
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY J;simp only[Main,ubq,psiSpec] at extra;obtain ⟨B,N,O,YC⟩|⟨B,N,O⟩|⟨B,N,O⟩|⟨B,N⟩|⟨B,N,O,YC⟩|⟨B,N,O⟩|⟨B,N,O,_⟩|⟨B,N⟩:=one
  obtain ⟨o,n,YB,YI⟩:=wcn (extra) B (by decide);exact Zaa 9 D YD B A f h.q.hv.2 hw x g
  obtain ⟨o,n,YB⟩:=wco (extra) B (by decide);exact Zaa 16 D YD B A f h.q.hv.2 hw x g
  obtain ⟨o,n,YB⟩:=uqj (extra) B (by decide);exact Zle 4 f B la A hw m O j N M F E W x g D
  obtain ⟨o,n⟩:=uqk (extra) B (by decide);exact ZmK 20 B A la f N K j M F E W m D x g C
  obtain ⟨o,n,YB,YI⟩:=uql (extra) B (by decide);obtain R|R:=ubS h.q.hp (by decide) (102);exact ZmK 22 B f m R A YC av N M F E W YD x D g;exact ZmK 21 B f A YC j N M F E I D x W g R C
  obtain ⟨o,n,YB⟩:=uqm (extra) B (by decide);obtain R|R:=ubS h.q.hp (by decide) (89);exact ZmK 24 B f m R A O K av M F E W YD x D g;obtain ⟨Q,V⟩|Q|⟨Q,V,l,YA⟩|⟨Q,V,l,YA⟩:=h.ueM high;exact ZmK 25 B av f A O K M Q E I D x W g R C;exact Zle 10 O K M j F B S E W A Q m R C J I;exact ZmK 23 B f A I O K M j E un x W V D g C;exact ZmK 27 A l B f O K M j un E I W h.q.he.2 x D g
  obtain ⟨o,n,YB,_⟩:=uiO (extra) B (by decide);obtain ⟨R,U⟩|⟨R,U,YF,YE⟩|⟨R,U,YF,YE⟩|⟨R,U,YF,YE,YH⟩|⟨R,U,YF,YE,YH⟩:=h.ubv high;exact Zle 17 P av B A s O N M S R E W J m C I;obtain Q|Q:=ubS h.q.hp (by decide) (85);exact Zle 0 s B S P A Q O M N j un E YD W g D;exact Zle 5 C A B U Q m O M N S j un E W J I;exact Zle 12 high.w5 U B s P m O M N S j un E W J I;obtain Q|Q:=ubS h.q.hp (by decide) (85);exact Zak 24 D A U s Q m h.q.hv.2 g;exact Zle 9 O N M B A s Q S j un E m C W J I
  exact Zle 15 U B A s O M N S j un E W m C J I
  obtain ⟨o,n⟩:=ued (extra) B (by decide);obtain ⟨R,U⟩|R:=se J B;simp only at U;obtain ⟨Q,V⟩|⟨Q,V,l,YA⟩|⟨Q,V,l,YA⟩|⟨Q,V,l,YA,YG⟩|⟨Q,V,l,YA,YG⟩:=h.ubv high;exact Zle 18 P av B A s U K M S Q E W J m C I;exact ZmK 26 A B V P U K M S j un E W D J C I;exact Zle 13 high.w5 V B s P m U K M S j un E W J I;exact Zle 16 V B A s U K M S j un E W m C J I;exact Zle 16 V B A s U K M S j un E W m C J I;exact Zle 19 P R A s N K M j F S E W J m C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zle 1 s f A P y S D K j M F d J I W C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zle 2 s f A P y S D K j M F cm J I W C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zle 3 s f A P y S D cm K j M F d I W C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qie (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):quE z:=by
 have h:=pay ⟨322308464,293989247,-289994746,52937158,289652083,-30063857,-141427449,-63971700,44774549,299777497,0,153728982,-44774419,14394672,9034032,0,987588⟩ (0) ⟨by decide,by decide,by decide,zP4⟩
 dsimp only [quE,holds,coords,qtp,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qty:JRulesB72 .e .psi 256 ⟨100000500,97895237,-95070155,19994775,57198323,-77192957,-14599955,0,2355770,77449097,1409826,21299153,-31252133,110145,3017361,0,1788284⟩ 0 772061:=by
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
  obtain ⟨E,G,YI,l⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩:=cost
  ·have V:0<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,o,YG,YH⟩|⟨YB,o,YG,YH,YJ⟩:=uqn (mix) E (by decide)
   ·obtain ⟨U,d⟩|⟨U,d⟩|⟨U,d,YA,YC⟩|⟨U,d,YA,YC⟩|⟨U,d,YA,YC⟩|⟨U,d,YA,YC⟩|⟨U,d,YA,YC⟩:=h.ucJ
    ·exact ZcC 11 YD E P m ue M V j l C J G g U A F
    ·obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact ZcC 15 kz E P m M V j l C J G n A F B g
     ·exact ZfW 3 I Q ya E P m M V j l C J G n A F B g
    ·exact ZgM 3 E U n d YA P M V j l C J G ez O A F
    ·exact ZgM 3 E U n d YA P M V j l C J G ez O A F
    ·exact ZgM 3 E U n d YA P M V j l C J G ez O A F
    ·exact ZgM 26 U YA n YC d E P M V l C B J G O F A
    ·exact ZgM 27 U YA n YC d E P M V l C J G F B O A
   ·exact ZcC 12 YD E P m ue YH V j l C J G g h.pay.pole.1 A F
  ·have V:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,o⟩|⟨YB,o,YG⟩:=uhz (mix) E (by decide)
   ·obtain U|⟨U,d⟩|U:=h.noGPay
    ·exact Zae 9 N E U az h.so hz.hw h.b0 s B
    ·exact Zgj 27 M d h.pay.floor V G C D m E P K J yn ya s A N B
    ·obtain ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩:=h.ucJ
     ·exact Zgj 22 W U M E P m av V C J G D yn ya s A N B
     ·exact ZgM 4 E U W M V G C D J I m ez O n A F g
     ·obtain S|S|S|⟨S,YF⟩|S|S|S:=h.zero67
      ·exact yk 8 Q S
      ·exact gk 0 W S
      ·exact ZmF 4 Q n M V f G C D E P N J I F K A B
      ·exact ZgM 15 M V YF G C D J I E P m F n g B K A
      ·exact ZmF 0 Q S f n M V G C D J E P N F K A B
      ·exact ZmF 5 Q n M S V G C D E P B J I re F K A
      ·exact ZmF 1 Q n S M E P re V G C D J I F B K A
     ·exact ZgM 18 M V f G C D J E I P m O F B n A g
     ·exact Zgj 24 yn ya f J E x P ue re M V G C D B n g A
     ·obtain S|S:=step53 p (1791)
      ·obtain R|R|R|⟨R,YE⟩|R|R|R:=h.zero67
       ·exact yk 8 Q R
       ·exact gk 0 W R
       ·exact ZmF 3 Q n M V R G C D J I E P F K A N B
       ·exact ZgM 14 M V YE G C D E P B J I ue F n g K A
       ·exact ZmF 9 Q f R n M V G C D E P N J F B K A
       ·exact ZgM 19 M R V G C D E P B J I ue F n g K A
       ·exact ZgM 8 R M E P ue n g V G C D J I F B K A
      ·exact ZcC 13 K E P m M V G S C D J n A F B g
     ·obtain S|⟨S,YF⟩:=h.neg hz
      ·obtain R|R|R|⟨R,YE⟩|R|R|R:=h.zero67
       ·exact yk 8 Q R
       ·exact gk 0 W R
       ·exact ZmF 3 Q n M V R G C D J I E P F K A N B
       ·exact ZgM 14 M V YE G C D E P B J I ue F n g K A
       ·exact ZmF 11 Q f R n M V C D J G E P S N K A B
       ·exact ZmF 6 Q n M R V G C D J I P F E S B K A
       ·exact ZgM 8 R M E P ue n g V G C D J I F B K A
      ·obtain R|R|R|⟨R,YE⟩|R|R|R:=h.zero67
       ·exact yk 8 Q R
       ·exact gk 0 W R
       ·exact ZgM 17 M V R G C D J I m N E n A K F g S
       ·exact ZgM 16 M V YE G C D J I m ue E K n A F S g
       ·exact ZfW 0 M V R G C D J m N E K n yn ya A F g S
       ·exact ZgM 20 M R V G C D J I m ue E K n A F S g
       ·exact ZgM 9 R M V G C D J I m ue E K n A F S g
   ·obtain U|⟨U,d⟩|U:=h.noGPay
    ·exact Zae 9 N E U az h.so hz.hw h.b0 s B
    ·exact ZfW 1 o d h.pay.floor V G C D m E P K J yn ya s A N B
    ·obtain ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩:=h.ucJ
     ·exact Zgj 23 W U o E P m av V C J G D yn ya s A N B
     ·exact ZgM 5 E U W o V G C D J I m ez O n A F g
     ·exact ZmF 8 Q n o V f G C D E P N J I F K A B
     ·exact ZgM 23 o V f G C D J E I P m O F B n A g
     ·exact Zgj 25 yn ya f J E x P ue re o V G C D B n g A
     ·obtain S|S|S|⟨S,YF⟩|S|S|S:=h.zero67
      ·exact yk 8 Q S
      ·exact gk 0 W S
      ·exact ZmF 7 Q n o V S G C D J I E P F K A N B
      ·exact ZgM 21 o V YF G C D E P B J I ue F n g K A
      ·exact ZmF 10 Q f S n o V G C D E P N J F B K A
      ·exact ZgM 24 o S V G C D E P B J I ue F n g K A
      ·exact ZgM 10 S o E P ue n g V G C D J I F B K A
     ·exact ZgM 22 o V f G C D J E P I m ez O n A F g
  ·have V:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,o⟩:=ugc (mix) E (by decide)
   obtain U|⟨U,d⟩|U:=h.noGPay
   ·exact Zae 14 N E U az h.so hz.hw h.b0 s B
   ·exact ZgM 11 M d h.pay.floor V G C D J av m E P K s A N B
   ·obtain ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩|⟨Q,W,x,f⟩:=h.ucJ
    ·exact ZgM 7 W U M V C J G D av m E P K s A N B
    ·exact ZgM 6 E U W M V G C D J I m ez O n A F g
    ·exact ZmF 2 Q n M V f G C D E P N J I F K A B
    ·exact ZgM 13 M V f G C D J E I P m O F B n A g
    ·exact Zgj 26 yn ya f J E x P ue re M V G C D B n g A
    ·exact ZgM 25 U f E M V C J G D I m ez O n A F g
    ·exact ZgM 12 M V f G C D J E P I m ez O n A F g
  ·have V:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,o⟩:=ugT (mix) E (by decide)
   obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (383)
   ·exact ZcC 14 M rb E P m n h.pay.pole.1 V G C D J A ez N B
   ·exact ZfW 2 um n M V h.pay.floor G C D J E P I ez O B U ya A
  ·have V:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,o,YG⟩|⟨YB,o,YG⟩|⟨YB,o⟩:=uqo (mix) E (by decide)
   ·exact ZcC 16 uk n M V j G C D J E YD kz ez A O F
   ·exact ZcC 18 uk n o V j G C D J E YD kz ez A O F
   ·exact ZcC 17 uk n M V j G C D J YB YD kz ez A O F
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
  have O:-1024<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,F⟩|⟨C,F⟩|⟨C,F,n⟩|⟨C,F,n⟩|⟨C,F⟩:=cost
  obtain ⟨R,W⟩|⟨R,W,YA⟩:=ulh (ucN mix hp) C (by decide);obtain J|J:=hf;obtain V|V:=ubV hb0 (by decide) (-49);exact ZnH 15 h.pay.floor lf F V j J m K o O E h.bi h.q.hK N l f B A;obtain U|U:=ubS h.q.hp (by decide) (255);exact ZnH 24 K h.pay.floor F V O m E h.bi f B j A h.q.hK N J U h.q.he.2 s;exact ZnH 25 K h.pay.floor F V O m E h.bi j J U o h.q.hK I B l un A;exact ZnI 13 C F P J K M O D E j m f B Q d g A I s;obtain J|J:=hf;exact Zqd 17 R F P K o O D j E Q l un J I B A s
  exact ZnI 13 C F P J K M O D E j m f B Q d g A I s
  obtain ⟨R,W,YA⟩:=uet (ucN mix hp) C (by decide);obtain J|J:=hf;exact Zqd 14 C P K o O D j F E Q l un J I B A s;obtain V|V:=h.far1 s more C;obtain U|U:=ubS h.q.hp (by decide) (140);exact ZnI 12 m f K O D j F E P C A h.q.hv.1 Q J U h.q.he.2 d g s;obtain S|⟨S,x⟩|⟨S,x⟩|⟨S,x⟩:=h.bucket s;exact ZnH 16 m C J P f K O D F h.q.hc E o U M Q A S I;exact ZnI 2 C P J K M O D E F x m f B Q d g A I S;exact ZnI 4 C P J K M O D E j F m f B Q d g A I S;exact ZnI 3 C P J K M O D E F x m f B Q d g A I S
  exact ZnI 5 C P J K M O D E j F m f B Q d g A I V;obtain ⟨R,W,YA⟩|⟨R,W⟩:=umh (ucN mix hp) C (by decide);exact Zqd 16 l C n P f K O D j W Q A gr her o N I;exact ZgN 2 K O h.pay.floor m n E h.bi f B j R gr hw her o A N I
  obtain ⟨R,W⟩:=uqh (ucN mix hp) C (by decide);exact ZgN 1 K O h.pay.floor m n E h.bi f B j C gr hw her o A N I
  obtain ⟨R,W⟩:=uqi (ucN mix hp) C (by decide);exact ZgN 0 K O h.pay.floor m F E h.bi f B j C gr hw her o A N I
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step Q
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain E|E:=nu;exact Zqe 18 E hk hs N J O C K o hL wx1 U S B wx0 V W A F Q;exact ZnH 27 N m O K o C wx1 hL hk hs E F f j B A wx0 Q;obtain E|E:=nu;exact Zqe 19 E hk hs N J O C K o wx1 wx3 U S B wx0 V W A F Q
  exact ZnH 8 hk h.so N m O K C wx3 wx1 h.b0 f j E F B A wx0 Q;obtain E|E:=nu;exact Zqe 20 E hk hs N J O C K o wx1 wx3 U S B wx0 V W A F Q;exact ZnH 9 hk h.so N m O K C wx3 wx1 h.b0 f j E F B A wx0 Q;obtain E|E:=nu;exact ZnI 7 hk lmu E h.so N J O K C wx2 U s rv I h.q.hr h.b0 B A F;exact Zqd 18 s hk h.q.hs S N J rv h.q.hr O K o C wx2 wx0 A I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have O:=rest3 (by omega);norm_num[urn,eSpec] at O;obtain P|P:=nu;exact Zqe 17 P hk h.so N J y71 lmu hL O C n U h.q.hv.1 h.b0 B V W A F I;obtain E|⟨E,d⟩:=uca nuq;exact ZnH 26 N m O o C n y71 lmu hk hs P E I F f j B A;exact ZgN 7 h.q.hs x hk h.so S y71 P rv N J O C h.b0 n E I A F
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YA⟩|⟨I,YA⟩|⟨I,YA⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨C,Q,R,YL⟩|⟨C,Q,R⟩|⟨C,Q,R⟩|⟨C,Q⟩|⟨C,Q,R,YL⟩|⟨C,Q,R⟩|⟨C,Q,R,_⟩|⟨C,Q⟩:=one
   ·have W:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,l,YH,YG⟩:=wcn (extra) C (by decide)
    exact Zaa 9 D YI C B m YM hw j hg
   ·have W:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,l,YH⟩:=wco (extra) C (by decide)
    exact Zaa 16 D YI C B m YM hw j hg
   ·have W:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,l,YH⟩:=uqj (extra) C (by decide)
    exact ZnI 11 av hw o ie m C B M W F N R Q A D j yn ya hg
   ·have W:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,l⟩:=uqk (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (115)
    ·obtain O|O:=step53 e (0)
     ·exact Zam 15 D C m ie j B YI hg S O
     ·obtain V|V:=ubS h.q.hp (by decide) (114)
      ·exact Zah 15 f C m j B V YM YI D hg
      ·obtain d|⟨d,YT,Yn,YS,Ym,Yj⟩:=h.vCases
       ·exact ZnH 18 av C o la B M W F N Q J hg A E j V O d
       ·exact Zai 23 f C YS B S YT hg
    ·exact ZnH 17 av C B m o M W N Q F J ie S K j A I E
   ·have W:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,l,YH,YG⟩:=uql (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (102)
    ·exact ZnI 8 m av o la C S B M W F N YL Q D A yn ya j hg
    ·exact ZnH 19 av C B m o M W N YL F Q ie S K j A I E
   ·have W:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,l,YH⟩:=uqm (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (89)
    ·obtain O|O:=step53 i (0)
     ·exact Zar 7 f C la B S YI j D hg O
     ·obtain V|V:=ubS h.q.hp (by decide) (88)
      ·exact Zah 24 f C m j B V YM YI D hg
      ·exact ZnH 20 av C B m o M W N R F J V ie D j A I O
    ·obtain ⟨O,n⟩|O|⟨O,n,YC,g⟩|⟨O,n,YC,g⟩:=h.ueM high
     ·exact ZnH 7 C m av B M W F N R J I ie S K j O A E
     ·obtain V|V:=ubS h.q.hp (by decide) (90)
      ·obtain d|d:=step53 e (0)
       ·exact ZnH 23 av o M W F U N R J C B S ie D A O I E
       ·exact ZgN 3 M W N R F J U C o A B E av I S O d un
      ·obtain d|d:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact ZnH 22 av o M W F U h.pay.floor R J C A B ie V K O E I
       ·exact Zac 4 ya d O
     ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact Zac 13 ay V n
      ·obtain d|d:=ubS h.q.hp (by decide) (90)
       ·obtain YR|YR:=step53 e (0)
        ·exact Zam 9 D C m ie j B n hg d YR
        ·exact ZnI 17 O o M W N R F J m C B d f E j A V ya hg
       ·exact Zqd 15 C O m o M W F N R J d ie D j A I E
     ·exact ZnH 11 B O o h.pay.floor YC C m M W R F J E A j D f hg
   ·have W:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,l,YH,_⟩:=uiO (extra) C (by decide)
    obtain ⟨S,s⟩|⟨S,s,YF,YD⟩|⟨S,s,YF,YD⟩|⟨S,s,YF,YD,YW⟩|⟨S,s,YF,YD,YW⟩:=h.ubv high
    ·exact ZgN 8 P s h.pay.floor C B lm av uv ie M W U R F Q A E I
    ·obtain O|O:=ubS h.q.hp (by decide) (85)
     ·obtain V|V:=step53 p (834)
      ·obtain d|d:=step53 i (0)
       ·exact Zaq 23 D YD V C YF O YI d
       ·exact ZgN 12 S s o YD B C P M W F U R Q f A d D I
      ·exact ZnH 10 B P U C YF lm av O M W R V F Q hg o A un
     ·obtain ⟨V,YK⟩|V|⟨V,YK,YN,YJ⟩|⟨V,YK,YN,YJ⟩:=h.ueM high
      ·exact yk 8 S V
      ·exact ZgN 15 S o M W YD R F U Q C A B ie O K V E I
      ·exact ZgN 13 S s YF o YJ C B O ie M W R F U Q A E I
      ·exact ZgN 14 S s YF o YJ C B O ie M W R F U Q A E I
    ·obtain O|O:=ubS h.q.hp (by decide) (85)
     ·obtain V|⟨V,YK,YN,YJ,YV,YU⟩:=h.vCases
      ·exact ZnI 18 S O o YD C lm B M W F U Q R E yn ya A I V
      ·exact ZaB 10 f B YF P O hg V
     ·obtain V|⟨V,YK,YN,YJ,YV,YU⟩:=h.vCases
      ·exact ZgN 16 S o M W YD R F U Q B C YQ O s A E I V
      ·exact ZaB 2 E P YF V B O I YK
    ·exact ZgN 17 S s o YD C B lm M W F U R Q ie D A K I
    ·exact ZgN 17 S s o YD C B lm M W F U R Q ie D A K I
   ·have W:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,l⟩:=ued (extra) C (by decide)
    obtain ⟨S,s⟩|S:=se I C
    ·simp only at s
     obtain ⟨O,n⟩|⟨O,n,YC,g⟩|⟨O,n,YC,g⟩|⟨O,n,YC,g,YO⟩|⟨O,n,YC,g,YO⟩:=h.ubv high
     ·exact ZgN 9 P n h.pay.floor C B lm av uv ie M W U s F J A E I
     ·exact ZnH 12 lm O o g n C B P M W F U s J E A D I
     ·exact ZgN 4 YQ g B C P M W F U s J f uv o un E A I
     ·exact ZgN 18 O n o g C B lm M W F U s J ie D A K I
     ·exact ZgN 18 O n o g C B lm M W F U s J ie D A K I
    ·obtain ⟨O,n⟩|⟨O,n,YC,g⟩|⟨O,n,YC,g⟩|⟨O,n,YC,g,YO⟩|⟨O,n,YC,g,YO⟩:=h.ubv high
     ·exact ZgN 10 P n h.pay.floor S B lm av uv ie M W U Q F J A E I
     ·exact ZnH 13 lm O o g n S B P M W F U Q J E A D I
     ·exact ZgN 5 YQ g B S P M W F U Q J f uv o un E A I
     ·exact ZgN 19 O n o g S B lm M W F U Q J ie D A K I
     ·exact ZgN 19 O n o g S B lm M W F U Q J ie D A K I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   obtain x|⟨x,YP⟩|x:=hb2 I
   ·exact ZnI 14 x m B M K W N J YA y av o YE j yn ya A E I
   ·exact ZnI 6 x m B M K W N YA y YP av o YE j yn ya A E I
   ·obtain ⟨YB,l⟩|⟨YB,l,YH,YG⟩|⟨YB,l,YH,YG⟩|⟨YB,l,YH,YG,Yf⟩|⟨YB,l,YH,YG,Yf⟩:=h.ubv high
    ·exact ZgN 11 P l h.pay.floor x B lm av uv ie M W U y J YA A E I
    ·exact ZnH 14 lm YB o YG l x B P M W U YA y J E A D I
    ·exact ZgN 6 YQ YG B x P M W U YA y J f uv o un E A I
    ·exact ZgN 20 YB l o YG x B lm M W U YA y J ie D A K I
    ·exact ZgN 20 YB l o YG x B lm M W U YA y J ie D A K I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   obtain x|⟨x,YP,Yo⟩|x:=hb3 I
   ·exact ZnI 15 x m B M K W N J cm y av o YE j yn ya A E I
   ·exact ZnI 9 av x o m P M W N y j cm YP lm K yn ya I A E
   ·exact ZnH 21 av lm o h.pay.floor x B P M W U cm y J K E A I D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   obtain x|x:=ubV hb0 (by decide) (26)
   ·exact ZnI 10 av B o m P M K I W N YA y J j yn ya A D E
   ·exact ZnI 16 x cm m B P M K av yn ya W N y J j YE A E D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBL (z:wb9) (J:ℚ) (b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jbp z:=by
 have h:=pay ⟨100000500,97895237,-95070155,19994775,57198323,-77192957,-14599955,0,2355770,77449097,1409826,21299153,-31252133,110145,3017361,0,1788284⟩ (0) (772061) ⟨by decide,by decide,by decide,qty⟩
 dsimp only [jbp,holds,coords,qSd,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (3088244:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zX3:Rules53 .a 512 ⟨61026966,61026966,-71451515,18671394,46712357,-65383611,4573101,0,40671162,145185630,1409826,25642698,-43941849,13557053,2512337,0,2259507⟩:=by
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
  obtain ⟨C,D,U,S⟩|⟨C,D,U,S,YC⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D,U⟩|⟨C,D⟩:=cost
  obtain m|m:=ubS h.q.hp (by decide) (8);obtain Q|Q:=ubS h.q.hp (by decide) (3);obtain G|G:=ubS h.q.hp (by decide) (1);obtain YB|YB:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZrR 16 d C O P ue M D S I R N o A;exact ZpL 22 J YB ya C O P ue M D S I R N o A;exact ZrR 11 g C M G s uv V D S l I N A R;exact ZrR 12 g uv C V M D S l I Q s A F R;exact Zeh 23 g uv h.pay.floor az C V D S m s l I F R A;exact ZrR 17 l g C O P ue M D YC S R N o A;obtain m|⟨m,YD⟩|m:=h.noGPay
  exact Zae 10 W C m az g hz.hw l F B;exact Zeh 24 YD m E D az I P C O K A W F B;obtain ⟨Q,f⟩|⟨Q,f⟩|⟨Q,f,x,j⟩|⟨Q,f,x,j⟩|⟨Q,f,x,j⟩|⟨Q,f,x,j⟩|⟨Q,f,x,j⟩:=h.ucJ;exact Zeh 25 O f av P C s hz.hw Q E D B K I A;exact Zeh 22 C m f E D J s P n I B V A o;exact Zdm 3 j E J C O F D P I V o K A B;exact Zeh 26 O j C E D J P n R I B V A o;exact Zdm 5 Q V j E C x O s B re K D I A;obtain G|G|G|⟨G,YA⟩|G|G|G:=h.zero67;exact yk 8 Q G;exact gk 0 f G;exact Zdm 4 Q V G E J C O F D I W B K A;exact Zeh 27 YA E J C O F D I P B K V o A
  exact Zdm 2 j G C O s E P D B V o I A K;exact Zdm 0 G E J C O F D P B I K V o A;exact Zdm 1 G E J C O F D P B I K V o A;obtain G|G|G|⟨G,YA⟩|G|G|G:=h.zero67;exact yk 8 Q G;exact gk 0 f G;exact Zdm 4 Q V G E J C O F D I W B K A;exact Zeh 27 YA E J C O F D I P B K V o A;exact Zdm 6 Q j G V C O s re E B D I A K;exact Zdm 0 G E J C O F D P B I K V o A;exact Zdm 1 G E J C O F D P B I K V o A;exact ZrR 18 W rb C O P E U V N D A F B;exact ZrR 19 W rb C O P E D V I N A F B;exact ZrR 14 g uk V C d E M U l s n I A R
  exact ZrR 13 g uk V C d E M U l s n D A R;exact ZrR 15 g uk V C d E M D l s n I A R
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
  obtain ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩:=ucN cost hp
  obtain E|E:=hf;exact Zsf 20 Q N h.pay.floor D R S M A P C U h.q.hK E I O K;exact Zsf 24 B h.so E D M A I Q N J h.b0 U R S O C K;obtain E|E:=hf;exact ZpM 19 W B h.so N D M F h.b0 U P C E I O K;exact Zsf 25 A h.so E D M F I Q N J h.b0 U R S O C K;exact ZpM 17 V B h.so N D A F h.b0 U P C O gr K I;exact Zlf 2 h.pay.floor Q M N J A B P C U hw O gr K I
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step U
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,K⟩|⟨F,K,R,Q⟩|⟨F,K,R,Q⟩|⟨F,K,R⟩:=eqn;obtain D|D:=nu;exact ZpO 1 hs D O A hL K F E W s P N f j C U J B;exact Zlf 3 O m hk V A hL K P N S B D F J E U;obtain D|D:=nu;exact ZpO 2 hs D O A K Q F E W s P N f j C U J B;exact Zlf 4 O m hk V A K Q P N S B D F J E U;obtain D|D:=nu;exact ZpO 3 hs D O A K Q F E W s P N f j C U J B;exact Zlf 5 O m hk V A K Q P N S B D F J E U;obtain D|D:=nu;exact Zsf 17 hk lmu D O A R P W o N J h.q.hr C S I B E
  exact ZpM 16 O hk A F R P N S B o h.q.hr C J I E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZpO 4 h.q.hs lmu y O F hs rv W A P f j E N C n B I;obtain D|⟨D,d⟩:=uca nuq;exact Zlf 6 O m hk V A lmu y P N S B F D n I E;exact Zlf 10 A y hk hs F x V D N C n I S E B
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
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,f⟩|⟨F,f⟩|⟨F,f⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,K,O,YA⟩|⟨D,K,O⟩|⟨D,K,O⟩|⟨D,K⟩|⟨D,K,O,YA⟩|⟨D,K,O⟩|⟨D,K,O,_⟩|⟨D,K⟩:=one;exact Zaa 10 B YB D A W h.q.hv.2 hw U hg;exact Zaa 17 B YB D A W h.q.hv.2 hw U hg;exact Zsf 22 hw n W D A J K O N d I E yn ya U hg B;exact Zsf 14 D W A J M K Q d B U N yn ya E hg I C;exact Zsf 15 D W A J K YA Q d B U N yn ya E hg I C;obtain S|S:=ubS h.q.hp (by decide) (179);obtain P|P:=step53 e (0);exact Zam 18 B D W n U A YB hg S P
  obtain s|s:=ubS h.q.hp (by decide) (178);exact Zah 25 h.q.he.2 D W U A s h.q.hv.2 YB B hg;exact Zlf 0 D la d A M J O Q s N hg I U o un P;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zsf 21 d o M J O D N A P ay I n S C F Q;obtain s|s:=step53 k (333);exact ZpM 18 um D o W n S J M O N I F U s B;obtain YE|YE:=step53 e (0);exact Zlf 7 d A o D M J O N s I F S n B Q;exact ZpM 15 D W J uv un M O U N E I Q F S YE
  obtain ⟨S,V⟩|⟨S,V,YD,m⟩|⟨S,V,YD,m⟩|⟨S,V,YD,m,YG⟩|⟨S,V,YD,m,YG⟩:=h.ubv high;exact Zlf 13 R V d D A g S K O N I n B C F;obtain P|P:=ubS h.q.hp (by decide) (170);exact Zsf 18 A S o m D R n P K O N yn ya F I B;exact Zlf 1 A S o m D V K O N I P n C Q F;obtain P|P:=ubS h.q.hp (by decide) (170);exact ZaB 17 h.q.he.2 A R V g P YB hg;exact Zlf 11 high.w5 g S o m A D R V K O N I Q F;exact Zlf 16 S V o m D A g K O N I n B C F;exact Zlf 16 S V o m D A g K O N I n B C F;obtain ⟨S,V⟩|S:=se F D;simp only at V
  obtain ⟨P,j⟩|⟨P,j,YC,x⟩|⟨P,j,YC,x⟩|⟨P,j,YC,x,YF⟩|⟨P,j,YC,x,YF⟩:=h.ubv high;exact Zlf 14 R j d D A g P M K N I n B C F;exact Zsf 19 A P o x D R yn ya M K n N I C B F;exact Zlf 12 high.w5 g P o x A D R j M K N I Q F;exact Zlf 17 P j o x D A g M K N I n B C F;exact Zlf 17 P j o x D A g M K N I n B C F;exact Zlf 8 M h.pay.floor S R g K d N o E n I F C B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain l|⟨l,YH⟩|l:=hb2 F;exact Zsf 26 l W A J M y Q d B U N yn ya E f F C;exact Zsf 16 l W A J y YH Q d B U N yn ya E f F C;exact Zlf 9 M h.pay.floor l R g y d f F N o E n C B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsf 23 M J y W d R A g U yn ya Q N E cm C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zlf 15 R la A g d J M y un F Q U N E f C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xWG (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):xFB z:=by
 have h:=pay ⟨61026966,61026966,-71451515,18671394,46712357,-65383611,4573101,0,40671162,145185630,1409826,25642698,-43941849,13557053,2512337,0,2259507⟩ ⟨by decide,by decide,by decide,zX3⟩
 dsimp only [xFB,holds,coords,xCg,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zXo:Rules53 .f 32 ⟨15759446,9995871,-15797831,3722514,7102572,-10824945,-1250414,0,3036197,14713406,183355,2926048,-5266866,0,410827,40130,116775⟩:=by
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
  obtain ⟨J,F,d,x⟩|⟨J,F⟩|⟨tn71,F⟩:=cost
  obtain f|⟨f,YK⟩:=h.cash67;obtain ⟨Q,U⟩|⟨Q,U⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩:=h.ucJ;exact yk 8 f Q;obtain N|N:=step53 i (0);obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain g|g:=step53 e (0);exact Zlg 14 h.q.hs YE S d P x F h.q.hK A W I YH g s;exact Zlg 17 f W d x P F A J O re j g I YH;exact ZhE 3 o f W J O j d x P F A G M ya I YH;exact Zlg 8 J f YE W d x P F j D A I K N;exact Zbf 14 D J f W U n O j d x P F A I m;exact Zbf 23 o J f W U n O j d x P F A I m
  exact Zbf 23 o J f W U n O j d x P F A I m;exact Zbf 25 f n W V U J O d x F j o I m A;exact Zbf 26 f n W V U J O d x F I j o D A;exact Zlg 10 E J O S ue d x P F I m A s f;obtain f|⟨f,YK⟩|f:=h.noGPay;obtain ⟨Q,U⟩|⟨Q,U⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩:=h.ucJ;exact Zbf 4 U P B F C av S J O K A I j E D;exact Zbf 15 J f Q W F YE U G B P C A j E D;exact Zcv 4 Q W B F V C G J I O j E A K D;exact Zfo 24 f F V J G O I j S B C A D W s;exact Zcv 3 Q W B F V C J n I O j D re K A
  obtain N|N|N|⟨N,YC⟩|N|N|N:=h.zero67;exact yk 8 Q N;exact gk 0 U N;obtain M|M|M|M|⟨M,YA⟩|M|M|M:=h.ucM;exact yk 8 Q M;exact gk 0 U M;exact Zfo 25 f V F J O I B C A S re W K M s;exact Zbf 6 O F M G J hz.hw S j I B C A E W s;exact Zbf 17 B F YA C G J I O j S E W s A K;exact Zcv 5 Q V M W B F C J I O j D E A K;exact Zbf 10 M B F C G J I O R A S E W D s;exact Zbf 27 Q W M B F G C J I O j D E A K;exact Zbf 19 B F YC C G J I O j S E W s A K;exact Zcv 6 Q V N W B F C J I O j D E A K
  exact Zbf 12 N B F G J I O j S C W s E A K;exact Zbf 1 S N F G J O hz.hw B C I R D A W s;obtain N|N|N|⟨N,YC⟩|N|N|N:=h.zero67;exact yk 8 Q N;exact gk 0 U N;exact Zbf 7 O F N G J hz.hw S j I B C A E W s;obtain M|M|M|M|⟨M,YA⟩|M|M|M:=h.ucM;exact yk 8 Q M;exact gk 0 U M;exact Zfo 26 f V F J O I B C A S re W K s M;exact Zcv 2 Q W B F M C G J I O R A K E D;exact Zbf 17 B F YA C G J I O j S E W s A K;exact Zbf 24 hz.hw Q V M W F J O j I B C E A K;exact Zbf 11 M B F G J I O j S C W s E A K
  exact Zbf 0 S M F G J O hz.hw B C I R D A W s;exact Zcv 8 Q V N W B F C J I O j E D A K;obtain M|M|M|M|⟨M,YA⟩|M|M|M:=h.ucM;exact yk 8 Q M;exact gk 0 U M;exact Zfo 26 f V F J O I B C A S re W K s M;obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZhE 2 f V F J O I B C A W S D K g ay s;exact Zbf 18 B F M C G J I O j A W S E s D;exact Zbf 17 B F YA C G J I O j S E W s A K;exact Zcv 7 Q V M W B F C J I O j E D A K;exact Zbf 11 M B F G J I O j S C W s E A K
  exact Zbf 0 S M F G J O hz.hw B C I R D A W s;exact Zbf 1 S N F G J O hz.hw B C I R D A W s;exact Zbf 4 YK P B F C av S J O K A I j E D;obtain ⟨Q,U⟩|⟨Q,U⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩|⟨Q,U,n,V⟩:=h.ucJ;exact Zbf 5 U f B F C av S J O K A I j E D;exact Zbf 16 J f F U B C G S j uv A I m W s;exact Zcv 4 Q W B F V C G J I O j E A K D;obtain N|N|N|⟨N,YC⟩|N|N|N:=h.zero67;exact yk 8 Q N;exact gk 0 U N;exact Zbf 9 N V F J G O I j S B C A D W s;exact Zbf 19 B F YC C G J I O j S E W s A K
  exact Zbf 22 V N B F J I O j S re C W s A K;exact Zbf 12 N B F G J I O j S C W s E A K;exact Zcv 0 Q W N B F G C J I O j D E A K;exact Zcv 3 Q W B F V C J n I O j D re K A;obtain N|N|N|⟨N,YC⟩|N|N|N:=h.zero67;exact yk 8 Q N;exact gk 0 U N;exact Zbf 8 O F N G J hz.hw S R I B C E A W s;exact Zbf 19 B F YC C G J I O j S E W s A K;exact Zcv 6 Q V N W B F C J I O j D E A K;exact Zbf 12 N B F G J I O j S C W s E A K;exact Zbf 1 S N F G J O hz.hw B C I R D A W s;obtain N|N|N|⟨N,YC⟩|N|N|N:=h.zero67;exact yk 8 Q N
  exact gk 0 U N;exact Zbf 7 O F N G J hz.hw S j I B C A E W s;obtain M|M|M|M|⟨M,YA⟩|M|M|M:=h.ucM;exact yk 8 Q M;exact gk 0 U M;exact Zbf 21 V YC F J I O B C S re M A W K s;exact Zcv 1 Q W B F M C G J I O j A K E D;exact Zbf 17 B F YA C G J I O j S E W s A K;exact Zbf 24 hz.hw Q V M W F J O j I B C E A K;exact Zbf 11 M B F G J I O j S C W s E A K;exact Zbf 0 S M F G J O hz.hw B C I R D A W s;exact Zcv 8 Q V N W B F C J I O j E D A K;exact Zbf 12 N B F G J I O j S C W s E A K;obtain M|M|M|M|⟨M,YA⟩|M|M|M:=h.ucM
  exact yk 8 Q M;exact gk 0 U M;exact Zbf 13 N V F J I O B C S re M A K W s;exact Zcv 1 Q W B F M C G J I O j A K E D;exact Zbf 2 S F YA G J O hz.hw B C I R D A W s;exact Zbf 3 S V M F J O hz.hw B C I R D A W s;exact Zfo 27 S M F G J O hz.hw B C I R D A W s;exact Zbf 0 S M F G J O hz.hw B C I R D A W s
  have tf:4*(k-r+w)<= -32:=(by omega);obtain f|f:=ubS h.q.hp (by decide) (3);exact Zai 3 D tf YI j f;obtain Q|Q:=ubV hb0 (by decide) (-2);exact Zlg 9 YE uk W F Q YI B P C j o A I m;obtain N|⟨N,YC⟩:=h.neg hz;obtain M|⟨M,YA⟩:=h.cash67;obtain g|⟨g,YJ,YN,YT,YS,YM⟩:=h.vCases;obtain l|l:=step53 k (0);obtain ⟨YF,YB⟩|⟨YF,YB⟩|⟨YF,YB,YD,YG⟩|⟨YF,YB,YD,YG⟩|⟨YF,YB,YD,YG⟩|⟨YF,YB,YD,YG⟩|⟨YF,YB,YD,YG⟩:=h.ucJ;exact yk 8 M YF;exact Zlg 15 I M W YE F f Q N B P C A D l;exact Zap 18 D YE tf R YD YB YH l
  exact Zap 18 D YE tf R YD YB YH l;exact Zap 18 D YE tf R YD YB YH l;exact Zap 18 D YE tf R YD YB YH l;exact Zap 18 D YE tf R YD YB YH l;exact Zlg 18 M W B F P C tf A I N o m g l;exact Zlg 11 B F P C tf A h.pay.pole.1 I N YM j kz m g;obtain g|⟨g,YJ,YN⟩:=h.fix;exact yk 6 M g;obtain l|⟨l,YR,YL,YQ,YP⟩:=h.uCases;exact Zlg 13 Q F YE B P C A f o I M m YJ l;exact Zbf 20 B F YA C tf I uk m YL A N M o YJ l;obtain M|⟨M,YA,YW,YV,YU,YO⟩:=h.vCases;exact Zlg 16 um YI W F Q f B P C A I N m M
  exact Zlg 12 B F P C tf A h.pay.pole.1 I YC N j M YO m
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
  obtain ⟨D,A⟩|⟨D,A⟩:=cost
  obtain O|O:=hf;obtain E|E:=more (by omega);exact ZnJ 14 h.so A E I C J R M h.q.he.1 h.bi B N O F V K;exact Zmt 15 D A E h.so I C M P Q J B h.bi F N K;obtain E|E:=more (by omega);exact ZnK 14 h.so A D E I C J R M h.q.he.1 h.bi B S U N F K;exact Zmt 15 D A E h.so I C M P Q J B h.bi F N K;exact Zmt 11 P K D h.so Q N gr her M I A C J h.bi F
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step j
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨I,O⟩|⟨I,O,R,U⟩|⟨I,O,R,U⟩|⟨I,O,R⟩:=eqn;obtain E|E:=nu;exact Zph 15 E hk J hX O A hL g V I D N K B s x j C;exact ZnJ 0 hk J hX O A V l f hL B D K E C I j;obtain E|E:=nu;exact Zph 16 E hk J R U A O g V I D N K B s x j C;exact ZnJ 1 hk J R U A V l f O B D K E C I j;obtain E|E:=nu;exact Zph 17 E hk J R U A O g V I D N K B s x j C;obtain P|⟨P,n⟩:=h.cash67;obtain S|S:=step53 k (4);exact ZnJ 26 P f R U A O D V J hk E I h.q.hv.2 S W j
  obtain Q|Q:=ubS h.q.hp (by decide) (7);exact ZnJ 25 P f R U A O hk D K S V E I Q h.q.he.2 j;obtain m|m:=step53 k (5);exact Zmt 13 hs P f J V hk Q R U A O D F m W;exact Zmt 14 hs P f J V Q R A U O m D K F C;obtain S|S:=ubS h.q.hp (by decide) (7);exact ZnK 15 V hk n J K S E R U O g um P D I W j;obtain Q|Q:=step53 k (5);exact Zmt 10 J hk V S R U A O D P h.b0 um F Q W;exact ZnJ 13 J n g l hk S V R U O D P K F Q C;obtain E|E:=nu;exact Zph 14 hk xmu lmu E J R A V rv ur un s x F D K B C
  obtain P|⟨P,n⟩:=uca nuq;exact ZnJ 2 hk J O R A V l f I B D K E C P F;exact Zmt 12 un hk J ur rv O R A I D N K C B F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain I|I:=nu;exact Zph 18 xmu y A lmu I J hs ur g s x K C N B d un F;obtain E|⟨E,o⟩:=uca nuq;exact ZnJ 3 hk J xmu y A V l f lmu B I E d F K C;obtain P|P:=step53 k (0);exact ZnJ 19 K ur f J xmu y A E o d F N W hk h.q.hr P;obtain S|⟨S,YD⟩:=h.cash67;obtain Q|⟨Q,YA,YC,YF,YE,YB⟩:=h.vCases;exact Zlh 0 S f xmu y A E I hk d F N h.q.hr K P C Q;exact ZnJ 4 hk J xmu y A E o d F K B V C rv Q YB;obtain Q|⟨Q,YA,YC⟩:=h.fix;exact yk 6 S Q
  exact Zph 19 xmu y YD ur hk I E s x o d F S N K C P YA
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain M|⟨M,l⟩|⟨M,l⟩|⟨M,l⟩:=h.bucket hg
  specialize one M;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,K,Q,YF⟩|⟨E,K,Q⟩|⟨E,K,Q⟩|⟨E,K⟩|⟨E,K,Q,YF⟩|⟨E,K,Q⟩|⟨E,K,Q,_⟩|⟨E,K⟩:=one;exact Zaa 6 D YN E A V x hw YI hg;exact Zaa 13 D YN E A V x hw YI hg;exact ZnK 17 hw ie V E A F Q B K YI av C U yn ya hg D;obtain R|R:=ubS h.q.hp (by decide) (14);obtain O|O:=step53 i (0);exact ZnK 6 E la A R F K B N av C YI U yn ya O D hg;exact ZnK 12 V av o la E A F K B N yn ya C ie D hg O;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  exact ZnJ 16 av E A V o F B K N C ie R I P M J;exact ZnK 16 uv E o V A F B K N ie I C P O ya hg J;obtain R|R:=ubS h.q.hp (by decide) (12);exact ZnK 18 la V Q YF B K av E C A R d U D yn ya hg;obtain O|⟨O,S⟩:=h.cash67;exact Zmt 7 E O V o Q YF B K ie R I C P M J;obtain j|j:=ubS h.q.hp (by decide) (14);exact ZnC 24 E V av A Q B YF K M C ie R I P O J;exact ZnC 25 E S A V Q YF K P C um O D M j I J;obtain R|⟨R,YD⟩:=h.cash67;obtain O|O:=ubS h.q.hp (by decide) (10);exact Zah 22 d E V YI A O x YN D hg
  obtain j|j:=step53 e (0);obtain W|W:=ubS h.q.hp (by decide) (11);exact Zam 17 D E V ie YI A YN hg W j;obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZnK 19 R o K Q B N E C A W ie D P g ay M J;obtain s|s:=step53 k (21);exact Zak 11 D E V ie YI W j s;exact Zmt 16 R o K Q B N E C P M W ie j s J;obtain ⟨W,YC⟩|W|⟨W,YC,YK,YJ⟩|⟨W,YC,YK,YJ⟩:=h.ueM high;exact yk 8 R W;obtain g|⟨g,YB,YL,YG,YR,YP⟩:=h.vCases;obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Zmt 9 E R V o K Q B N C P M J O g j;exact Zac 4 ya s W;obtain s|s:=ubS h.q.hp (by decide) (11);exact Zal 1 d E YG A s YB hg;exact ZnJ 17 K Q h.pay.floor N E C U P A W YP x J M s j;obtain g|⟨g,YB,YL,YG,YR,YP⟩:=h.vCases;exact ZnC 27 E R o V A K B Q N C P g J hg j YC;exact yk 5 YC YB;exact ZnJ 9 A R o YK E V K Q B N C J YI D d hg;obtain O|⟨O,S,n,m,YH⟩:=h.uCases;obtain j|j:=ubS h.q.hp (by decide) (11);exact ZnK 13 V la E A j K Q B N D YI C R yn ya O hg;exact Zmt 8 E V K Q B N ie j I C P M R O J
  exact ZnC 26 E V A K B Q N C uv D P R I J hg n;obtain R|⟨R,YD,YW,YV,YT,YS⟩:=h.vCases;obtain ⟨O,S⟩|⟨O,S,n,m⟩|⟨O,S,n,m⟩|⟨O,S,n,m,YH⟩|⟨O,S,n,m,YH⟩:=h.ubv high;obtain j|⟨j,YQ⟩:=h.cash67;exact yk 6 O j;obtain W|W:=ubS h.q.hp (by decide) (10);exact ZnK 10 lm YQ E A W F Q K av C O P x yn ya M R;exact ZnJ 18 F Q YQ K av E A lm W C P J O I M R;obtain j|j:=step53 p (53);obtain W|W:=ubS h.q.hp (by decide) (10);exact ZbP 4 d m W E S A j x D M;exact ZnJ 24 O S m o E A P ie W F Q K j C R M
  obtain W|W:=ubS h.q.hp (by decide) (10);exact ZnK 11 lm O o E A W F Q j K hg P x C yn ya R;obtain ⟨g,YB⟩|g|⟨g,YB,YL,YG⟩|⟨g,YB,YL,YG⟩:=h.ueM high;exact yk 8 O g;exact ZnJ 22 O S o m E A F Q K C W I P J M R;exact Zlh 3 O n o YG E S A F Q K C P J YB M R;obtain s|s:=ubS h.q.hp (by decide) (11);exact ZnJ 11 A O o YG E P n S s F Q K C M R YB;exact ZnJ 12 A O YL o YG E S s F Q K C P J M R;obtain j|j:=ubS h.q.hp (by decide) (10);exact Zal 12 d lm S R j YN hg
  obtain ⟨W,YC⟩|W|⟨W,YC,YK,YJ⟩|⟨W,YC,YK,YJ⟩:=h.ueM high;exact yk 8 O W;exact ZaC 11 J S n A j M R W;exact ZnJ 10 A O o YJ E YK F Q K C P S J YC M R;exact ZnJ 27 O o F YJ Q K E C A lm j S P J M R;exact Zlh 1 O S o m E A lm F Q K P ie D C I M;exact Zlh 1 O S o m E A lm F Q K P ie D C I M;obtain ⟨O,S⟩|⟨O,S,n,m⟩|⟨O,S,n,m⟩|⟨O,S,n,m,YH⟩|⟨O,S,n,m,YH⟩:=h.ubv high;exact yk 8 YT O;exact ZnJ 7 A m E f F Q K YD C ie P J U M YS R;exact Zag 9 d n f J YD R;exact Zad 0 ie f S YD R;exact Zad 0 ie f S YD R
  obtain ⟨R,YD⟩|R:=se M E;simp only at YD;exact ZnJ 20 f h.pay.floor E A lm av ie P F YD N o I U C M;obtain ⟨O,S⟩|⟨O,S,n,m⟩|⟨O,S,n,m⟩|⟨O,S,n,m,YH⟩|⟨O,S,n,m,YH⟩:=h.ubv high;exact ZnJ 21 f S h.pay.floor av R A lm F K N ie I C P J M;exact ZnJ 23 O S o m A R f F K N P J I C D M;exact ZnJ 5 A high.w5 O o m lm R f ie F K N P J C M;exact Zlh 2 O S o m R A lm F K N P ie D C I M;exact Zlh 2 O S o m R A lm F K N P ie D C I M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZnK 7 A V f F y B N av yn ya D I P J U l M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZnK 8 A V f F y B N av yn ya D I P J U cm M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨YA,YE⟩|⟨YA,YE,YM,YO⟩|⟨YA,YE,YM,YO⟩|⟨YA,YE,YM,YO,YU⟩|⟨YA,YE,YM,YO,YU⟩:=h.ubv high;exact ZnK 9 A V f F y B M N av yn ya D I P J l YA;exact ZnK 20 YA o F V f A lm y B M N I P J yn ya l;exact ZnJ 6 A YM f la av YE F y B M N P o un l J;exact ZnJ 8 A YA o V YE lm F y P ie D B M N l I;obtain R|R:=ubV hb0 (by decide) (26);exact ZnJ 8 A YA o V YE lm F y P ie D B M N l I;exact ZnJ 15 V YA YE o R A lm cm F y B N ie I P J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qzE (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):qGP z:=by
 have h:=pay ⟨15759446,9995871,-15797831,3722514,7102572,-10824945,-1250414,0,3036197,14713406,183355,2926048,-5266866,0,410827,40130,116775⟩ ⟨by decide,by decide,by decide,zXo⟩
 dsimp only [qGP,holds,coords,qPL,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zwR:EvenRules53 32 ⟨7384877,7384877,20,45,70,25,-2,0,10,10,0,0,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,O,J,N,M,j,E,I,P,K,L,f,V,R⟩:=h.basics
  have F:=h.q.hv.1
  have G:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,C,D,S,B,W,m⟩:=h.noG hz
  obtain A|A|A:=cost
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
  have hw:r+1<=w:=high.hw
  obtain ⟨C,la,lb⟩:=h.peak high.toHigh53
  linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,F,A,B,E,D,high.eq,C,la]
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fi8 (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):jpG z:=by
 have h:=pay ⟨7384877,7384877,20,45,70,25,-2,0,10,10,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zwR⟩⟩
 dsimp only [jpG,holds,coords,jh5,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zqz:Rules53 .f 512 ⟨63075215,51101244,-48609257,18305868,21752395,-40058123,-6853422,0,10084699,40362772,0,0,-15978467,0,1085603,0,387872⟩:=by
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
  obtain ⟨E,D,g,M⟩|⟨E,D⟩|⟨tn71,D⟩:=cost
  obtain I|⟨I,j⟩:=h.cash67;obtain G|⟨G,R,U,V,YB,YA⟩:=h.vCases;obtain ⟨O,Q⟩|⟨O,Q⟩|⟨O,Q,S,f⟩|⟨O,Q,S,f⟩|⟨O,Q,S,f⟩|⟨O,Q,S,f⟩|⟨O,Q,S,f⟩:=h.ucJ;exact yk 8 I O;obtain s|s:=step53 i (0);exact ZfP 27 d E N re M A D m I B F C;exact ZfP 25 E h.so M D F m I B n A h.q.hr s;exact Zau 23 E Q S N M A D m I B J F C;exact Zau 23 E Q S N M A D m I B J F C;exact Zau 23 E Q S N M A D m I B J F C;exact Zau 23 E Q S N M A D m I B J F C;exact Zau 23 E Q S N M A D m I B J F C;exact Zel 7 M D E B F P W n d C G
  obtain G|⟨G,R,U⟩:=h.fix;exact yk 6 I G;obtain O|O:=ubS h.modT (by decide) (0);exact ZfP 24 E h.so M D F B P J O I A C;exact Zel 11 h.q.hs E N P M D B F W C A;obtain I|⟨I,j⟩|I:=h.noGPay;exact Zaq 6 h.q.he.1 E I az h.so hz.hw h.b0 h.q.hv.2 A;obtain G|⟨G,R⟩:=h.cash67;exact yk 6 I G;exact Zel 6 h.q.hr D E N P K B F W C A;obtain ⟨G,R⟩|⟨G,R⟩|⟨G,R,U,V⟩|⟨G,R,U,V⟩|⟨G,R,U,V⟩|⟨G,R,U,V⟩|⟨G,R,U,V⟩:=h.ucJ;exact Zel 6 h.q.hr D E N P K B F W C A;exact ZfP 26 E D R K h.limit P n J B F W C
  exact Zel 12 hz.hw D E N P K B F W C A;exact Zel 12 hz.hw D E N P K B F W C A;exact Zel 12 hz.hw D E N P K B F W C A;exact Zel 12 hz.hw D E N P K B F W C A;exact Zel 12 hz.hw D E N P K B F W C A
  have tf:4*(k-r+w)<= -512:=(by omega);obtain I|⟨I,j⟩:=h.neg hz;obtain G|G:=ubS h.q.hp (by decide) (63);exact Zad 27 A tf o n G;obtain O|O:=ubV hb0 (by decide) (-2);exact Zel 9 D O x h.so h.b0 K A B C I J;exact Zel 10 O D x h.so G n K F I B C;obtain G|⟨G,R⟩:=h.cash67;exact ZbZ 0 D K tf m G B F n j o I C;exact Zel 8 D K tf B F l j n J I C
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
  obtain ⟨B,A⟩|⟨B,A⟩:=cost
  obtain D|D:=hf;obtain C|C:=more (by omega);exact Zcc 21 O A C h.b0 I F U h.q.hv.1 P Q D K E J;exact Znx 9 B A C O M R S F h.bi E K J;obtain C|C:=more (by omega);exact Zcc 22 O A B C I F h.b0 U h.q.hv.1 P Q K E J;exact Znx 10 B A C O R M I F h.bi E K J;obtain D|⟨D,j,f,W,V,N⟩:=h.vCases;exact Znx 6 B O I A F h.bi S K D gr J E;exact Znx 7 B O A F h.bi K gr her M D N E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain D|D:=h.step O
  specialize eqn D;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,I⟩|⟨C,I,K,J⟩|⟨C,I,K,J⟩|⟨C,I,K⟩:=eqn;obtain A|A:=nu;exact Zcz 4 A hk j F I h.b0 hL C V N E R S O B;exact ZrU 20 P hk hs U W I hL Q A B E C O;obtain A|A:=nu;exact Zcz 5 A hk j F J h.b0 I C V N E R S O B;exact ZrU 21 P hk hs U W J I Q A B E C O;obtain A|A:=nu;exact Zcz 6 A hk j F J h.b0 I C V N E R S O B;exact ZrU 22 P hk hs U W J I Q A B E C O;obtain A|A:=nu;exact Zcz 3 hk lmu A j F K Q rv o h.q.hr R S E D B
  exact Znx 8 hs hk n P K C s E Q m D B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact Zcz 7 h.q.hs y lmu C j hk F V N h.q.hr R S f D B;obtain A|⟨A,x⟩:=uca nuq;exact ZrU 12 hk j U P F y lmu Q f C A D B;exact ZrU 27 hs y C hk n P A h.q.hK m f D Q B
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
  have hw:r+1<=w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩:=h.bucket f
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,K,J,YB⟩|⟨B,K,J⟩|⟨B,K,J⟩|⟨B,K⟩|⟨B,K,J,YB⟩|⟨B,K,J⟩|⟨B,K,J,_⟩|⟨B,K⟩:=one;exact Zaa 10 D YC B A Q YA hw R f;exact Zaa 17 D YC B A Q YA hw R f;exact ZrU 23 o n la Q B A hw J K C R f D;exact ZrU 14 Q B A la n K M D C I E R f;exact ZrU 15 Q B A la n YB K D C I E R f;obtain N|N:=ubS h.q.hp (by decide) (179);obtain P|⟨P,V⟩:=h.cash67;obtain O|⟨O,YL,YQ,YK,YP,YO⟩:=h.vCases;obtain W|W:=step53 i (0);obtain YD|YD:=step53 e (0)
  exact Zan 5 D Q B R A YC W f N YD;exact Zcz 2 B la A J M yn ya D C E l f P YD R;exact Zcz 1 B Q A o J M R D C l f P yn ya W;exact Zal 3 j B YK A N YL f;obtain O|O:=ubS h.modT (by decide) (0);exact Zue 3 j B Q R A N YA n f O P D;obtain W|⟨W,YJ,YE,YI,YH⟩:=h.uCases;exact Zcc 20 Q la B N A J M yn ya C D W R f;exact Zay 23 j B Q R A N YA YE D f;obtain P|⟨P,V,s,d,YG⟩:=h.uCases;exact Znx 5 B Q J M S C o N I F P E;obtain O|O:=ubS h.q.hp (by decide) (180);exact ZrU 11 B O Q A J M R D C f E um s
  exact Znx 4 B Q uv P J M S C F O I E;obtain N|⟨N,g,YT,YS,YR,YM⟩:=h.vCases;obtain ⟨P,V⟩|⟨P,V,s,d⟩|⟨P,V,s,d⟩|⟨P,V,s,d,YG⟩|⟨P,V,s,d,YG⟩:=h.ubv high;obtain O|O:=ubS h.q.hp (by decide) (170);exact Zcc 25 J K B S m A f n C O j yn ya N;obtain W|⟨W,YJ,YE,YI,YH⟩:=h.uCases;exact ZrU 24 J K B A m C S O W I E F N;exact ZrU 25 J K B C A m I YE S E um F N;obtain O|O:=ubS h.q.hp (by decide) (170);exact Zcc 23 J B S A m f K l P C O j YC N;exact Zcc 18 A B V J K l P C O I S E F N
  exact Zcc 24 J K B A m V YC l P C S E F N;obtain O|O:=ubS h.q.hp (by decide) (171);exact Zcc 19 A B S V m O o N J K l F P C;exact ZrU 26 J K l B high.w5 P C S O I E F N;exact Zcc 26 V B A m J K S o C l P I F N;exact ZrU 13 A B YF o J K g C S YM E F N;obtain ⟨N,g⟩|N:=se F B;simp only at g;exact ZpH 0 YF B A m n uv o g M C S E F;exact ZpH 1 YF N A m n uv o K M C S E F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain x|⟨x,YN⟩|x:=hb2 F;exact ZrU 19 Q x A la n y M D I E R U F;exact ZrU 16 Q x A la n y YN D I E R U F;exact ZpH 2 YF x A m n uv o y M S U F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrU 17 Q la A n m y M o I R U F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrU 18 Q la A n m y M F o I R U E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vuh (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):ju7 z:=by
 have h:=pay ⟨63075215,51101244,-48609257,18305868,21752395,-40058123,-6853422,0,10084699,40362772,0,0,-15978467,0,1085603,0,387872⟩ ⟨by decide,by decide,by decide,zqz⟩
 dsimp only [ju7,holds,coords,jyJ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qmR:EvenRules53 512 ⟨39700191,26460310,-32543374,10870631,15460652,-26331142,-15722110,181975,5120082,3432592,614517,290311,5038,0,0,0,0⟩:=by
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
  obtain J|J|J:=cost
  obtain G|⟨G,I,M,Q,YB,g⟩:=h.vCases;obtain d|d:=ubS h.q.hp (by decide) (2);obtain m|⟨m,YA⟩:=h.cash67;obtain P|P:=ubS h.q.hp (by decide) (0);obtain ⟨L,K⟩|⟨L,K⟩|⟨L,K,O,f⟩|⟨L,K,O,f⟩|⟨L,K,O,f⟩|⟨L,K,O,f⟩|⟨L,K,O,f⟩:=h.ucJ;exact yk 8 m L;obtain j|j:=step53 i (0);exact ZaE 2 h.q.hr n J U P F j D R V C A;exact Zgu 16 J n E x D N C F h.q.hr S A j;exact Zab 21 B O P J K;exact Zab 21 B O P J K;exact Zab 21 B O P J K;exact Zab 21 B O P J K;exact Zab 21 B O P J K
  obtain L|L:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zgu 17 E J F o S P D R V C L W G;exact Zgu 23 E L J U F h.b0 B D R V C A;exact Zgu 19 E x J U S o F n W D m C A;exact Zgu 24 E o J R W D N A C F h.q.hi d B;exact ZaE 1 n g J E D N C F S kz h.q.hi G;obtain G|⟨G,I⟩|G:=h.noGPay;exact Zae 27 l E G o J hz.hw h.b0 h.q.hv.2 A;exact Zgu 20 E I h.pay.floor o J U V W C F S l A;exact Zgu 18 E h.pay.floor o J U R W N C F S l A;obtain ⟨G,I⟩|⟨G,I⟩|⟨G,I,M,Q⟩|⟨G,I,M,Q⟩|⟨G,I,M,Q⟩|⟨G,I,M,Q⟩|⟨G,I,M,Q⟩:=h.ucJ
  exact Zgu 22 E n uk J s F h.q.hi D G A C B;exact Zgu 21 E n J s F h.b0 D R V A C B;exact Zgu 25 M h.pay.floor J I E W R V F C S B A;exact ZaE 0 M Q J I E W R V C F S B A;exact Zgu 25 M h.pay.floor J I E W R V F C S B A;exact Zgu 26 M Q J I E W R V F C S B A;exact Zgu 27 M Q J I E W R F V C S B A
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
  obtain O|O:=ubV hb0 (by decide) (0)
  obtain L|L:=step53 k (1);obtain F|⟨F,x,V,U,s,S⟩:=h.vCases;obtain N|N:=step53 i (0);obtain E|E:=step53 k (0);obtain M|M:=ubV hb0 (by decide) (-1);exact Zsi 5 J K j M P Q h.q.hK E B A D C F;exact Zsi 0 J K B A n M D P h.b0 m h.q.hv.1 N E;exact Zsi 3 J K R O P B A D C Q h.b0 F E;obtain E|E:=step53 k (-1);exact Zsi 4 J K j B A P h.b0 D o C I E h.q.hv.1;exact Zsi 2 J K R O P B A D Q C I E N;exact Zsi 6 J K S B A D Q V U C I L W;obtain F|F:=ubS h.q.hp (by decide) (0)
  exact Zsj 27 J K f O F B A D Q C I L W;exact Zsi 1 J K R B A P O L D Q F C W;exact Zsj 18 P J O hw K f B A D Q C I W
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
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak YD
  obtain S|⟨S,Z1,Z2,Z3,Z4,Z5⟩:=h.vCases
  obtain W|W:=ubV hb0 (by decide) (2);obtain o|o:=ubS h.modT (by decide) (1);obtain K|K:=ubS h.q.hp (by decide) (204);exact Zsj 16 L av yn la B W C V K h.b0 s U A d;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zsi 15 W s B la n C V S K A h.b0 J R g;obtain O|O:=step53 k (307);exact Zsi 10 R L F C n j W s d K A O U;exact Zsj 10 B W n R g C V s d D A J S O;obtain K|K:=ubS h.q.hp (by decide) (204);exact Zsj 17 L yn la B W C o j K h.b0 s U A d
  exact Zsi 14 W B L g C o j U D s d J K A;obtain ⟨o,I⟩|⟨o,I,l,YB⟩|⟨o,I,l,YB⟩|⟨o,I,l,YB,YO⟩|⟨o,I,l,YB,YO⟩:=h.ubv YD;obtain K|⟨K,P⟩:=h.cash67;exact yk 6 o K;obtain R|R:=ubS h.modT (by decide) (173);obtain O|⟨O,YH⟩|⟨O,YH⟩|⟨O,YH⟩:=h.bucket d;exact Zsi 27 E P W B x g ie D F R j Q S O;exact Zsj 19 la av yn L B x C o D J YH O S A;exact Zsj 20 la av yn L B x C o D J s O S A;exact Zsj 15 L av la B x g C o D J s YH S A;obtain O|O:=ubS h.q.hp (by decide) (170)
  exact Zsi 7 yn P h.pay.floor j B s d D W f F O A U;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain M|⟨M,YA⟩|⟨M,YA⟩|⟨M,YA⟩:=h.bucket d;exact Zsj 14 x h.pay.floor W D ie O B R j Q N g S M;exact Zsj 21 la yn L B x C R j D J YA M S A;exact Zsj 22 la yn L B x C R j D J s M S A;exact Zsj 23 la yn L B x C R j D J s YA S A;obtain M|⟨M,YA⟩|⟨M,YA⟩|⟨M,YA⟩:=h.bucket d;exact Zsi 11 N h.pay.floor B R j Q W E O A D F S M;exact Zsi 24 E L B C R D J j YA M N ya S A
  exact Zsi 25 E L B C R D J j s M N ya S A;exact Zsi 26 E L B C R D J j s YA N ya S A;obtain K|⟨K,P⟩|⟨K,P⟩|⟨K,P⟩:=h.bucket d;exact Zsj 24 I yn YB W l B f n j Q D F U K;exact Zsj 6 B I yn la l f D C n j U P K A;exact Zsj 7 B I yn la l f D C n j U s K A;exact Zsj 8 B yn la l f D F C n j U s P A;obtain ⟨K,P⟩|K|⟨K,P,YK,YI⟩|⟨K,P,YK,YI⟩:=h.ueM YD;exact yk 8 o K;obtain R|R:=ubS h.q.hp (by decide) (170);exact Zal 14 A x I S R h.q.ha d;obtain O|⟨O,YH⟩|⟨O,YH⟩|⟨O,YH⟩:=h.bucket d;exact ZaC 16 J I l B R S K O
  exact Zsj 25 yn C n j la D B x J YH O K S A;obtain N|N:=ubV hb0 (by decide) (7);exact Zar 9 A la l L N B K U h.b0 O;exact Zsi 8 I N D x B yn K C n j s A O S;exact Zsj 26 yn C n j la D B x J s YH K S A;obtain R|⟨R,YN⟩|⟨R,YN⟩|⟨R,YN⟩:=h.bucket d;exact Zsj 11 B YI W YK g n j Q P D I A S R;exact Zsj 0 B L YK g C n j D I YN R S A P;exact Zsj 1 B L YK g C n j D I s R S A P;exact Zsj 2 B L YK g C n j D I s YN S A P;obtain R|R:=ubS h.q.hp (by decide) (209);obtain O|O:=ubS h.q.hp (by decide) (208)
  obtain N|⟨N,YJ⟩|⟨N,YJ⟩|⟨N,YJ⟩:=h.bucket d;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (67);obtain m|m:=ubS h.q.hp (by decide) (207);obtain YE|YE:=ubS (show (a-a%2)%2=0 by omega) (by decide) (66);obtain YF|YF:=ubS h.q.hp (by decide) (206);obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (64);obtain YM|YM:=ubS h.q.hp (by decide) (205);obtain YL|YL:=ubS (show (a-a%2)%2=0 by omega) (by decide) (62);exact Zsj 12 B YI W E n j YL g Q D I A S N
  exact ZbE 17 A E I B YM S YL ya d;exact Zsi 9 I YI D E W B YM n j Q YC g S N;exact ZbE 18 A E I B YF S YC ya d;obtain YC|YC:=step53 i (0);exact ZgO 10 g YI n j B W E m Q D A YC S N;exact gk 8 A I S YC;exact ZbE 19 A E I B m S YE ya d;exact ZgO 4 YI n j Q D W B m I J M g S N;obtain m|m:=step53 i (0);obtain YE|YE:=step53 k (441);exact Zay 4 ya E M B W I S N m YE;obtain YF|YF:=ubV hb0 (by decide) (3);exact Zsi 12 M YI n j B Q d YF O D h.b0 A S YE;exact Zsi 13 M YI n j B YF E O Q D A m S N;exact gk 8 A I S m
  exact Zaj 9 A F I x O P N;exact Zaj 10 A F I x O P N;exact Zaj 11 A F I x O P N;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (69);obtain M|⟨M,YA⟩|⟨M,YA⟩|⟨M,YA⟩:=h.bucket d;exact ZgO 5 YI n j Q D W B O I J N g S M;exact Zaj 12 A F I x R P M;exact Zaj 13 A F I x R P M;exact Zaj 14 A F I x R P M;obtain M|M:=step53 i (0);exact Zch 18 A E B R N ya d M;exact gk 8 A I S M;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (71);obtain N|⟨N,YJ⟩|⟨N,YJ⟩|⟨N,YJ⟩:=h.bucket d
  exact Zsi 22 E h.pay.floor W D I B R n j Q O g S N;exact ZgO 7 g C n j L B x D J P YJ N S A;exact ZgO 8 g C n j L B x D J P s N S A;exact ZgO 9 g C n j L B x D J P s YJ S A;obtain N|N:=ubS h.q.hp (by decide) (210);exact ZbE 20 A E I B N S O ya d;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (73);obtain m|⟨m,YG⟩|⟨m,YG⟩|⟨m,YG⟩:=h.bucket d;exact Zsi 23 E h.pay.floor W D I B N n j Q M g S m;exact Zsi 16 E h.pay.floor B L n j YG m D O ya I S A;exact Zsi 18 E h.pay.floor B L n j s m D O ya I S A
  exact Zsi 20 E h.pay.floor B L n j s YG D O ya I S A;obtain m|⟨m,YG⟩|⟨m,YG⟩|⟨m,YG⟩:=h.bucket d;obtain YE|YE:=ubS h.q.hp (by decide) (211);exact ZbE 21 A E I B YE S M ya d;exact ZgO 6 g h.pay.floor n B j Q W E YE D I A S m;exact Zsi 17 E h.pay.floor B L n j YG m D M ya I S A;exact Zsi 19 E h.pay.floor B L n j s m D M ya I S A;exact Zsi 21 E h.pay.floor B L n j s YG D M ya I S A;obtain K|⟨K,P⟩|⟨K,P⟩|⟨K,P⟩:=h.bucket d;exact ZgO 0 E YB W B x g n j Q D ie F U K;exact ZgO 1 I L B x g C n j P K D F S A
  exact ZgO 2 I L B x g C n j s K D F S A;exact ZgO 3 I L B x g C n j s P D F S A;obtain K|⟨K,P⟩|⟨K,P⟩|⟨K,P⟩:=h.bucket d;exact ZgO 0 E YB W B x g n j Q D ie F U K;exact ZgO 1 I L B x g C n j P K D F S A;exact ZgO 2 I L B x g C n j s K D F S A;exact ZgO 3 I L B x g C n j s P D F S A;obtain W|W:=ubV hb0 (by decide) (2);exact Zsj 9 B W L Z5 yn C V D J s Z1 S A d;obtain ⟨o,I⟩|⟨o,I,l,YB⟩|⟨o,I,l,YB⟩|⟨o,I,l,YB,YO⟩|⟨o,I,l,YB,YO⟩:=h.ubv YD;exact yk 8 Z4 o;obtain K|⟨K,P⟩|⟨K,P⟩|⟨K,P⟩:=h.bucket d
  exact Zsj 13 B YB W f Z5 yn V Q D F Z1 A K S;exact Zsj 3 B L f Z5 yn C V Z1 P K D J A S;exact Zsj 4 B L f Z5 yn C V Z1 s K D J A S;exact Zsj 5 B L f Z5 yn C V Z1 s P D J A S;exact Zag 9 A l f J Z1 S;exact Zad 0 ie f I Z1 S;exact Zad 0 ie f I Z1 S
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem VsX (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):jEE z:=by
 have h:=pay ⟨39700191,26460310,-32543374,10870631,15460652,-26331142,-15722110,181975,5120082,3432592,614517,290311,5038,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qmR⟩⟩
 dsimp only [jEE,holds,coords,jJ7,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zYm:Rules53 .p 1024 ⟨33125054,22921620,-29015643,5742490,17682996,-23425346,-5676560,0,2194633,4,592921,3790004,-8394844,0,320078,656517,858756⟩:=by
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
  obtain ⟨B,C,N,f⟩|⟨B,C,N,f,YB⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩:=cost
  obtain K|⟨K,l,YL,YK,YJ,YI⟩:=h.vCases;obtain ⟨O,R⟩|⟨O,R⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩:=h.ucJ;exact ZmT 21 n d B ue P re G C D N f A O K;obtain g|g:=ubS h.q.hp (by decide) (0);obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZmT 22 YA B P re C D N f A o O K G M;exact Zfg 27 S j ya B P re C D N f A o O K G M;exact Zem 0 C D N f A YA P o O g Q G M K;exact Zkw 8 m R B P C D N f A o O K Q G M;exact Zkw 8 m R B P C D N f A o O K Q G M
  exact Zkw 8 m R B P C D N f A o O K Q G M;exact Zkw 9 m W R B P s G D C N f A o O E;exact Zkw 4 YA m W R B P G s C N f A o O E;exact Zem 1 C D N f A x B G n un s kz M K;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZmT 27 d B P n ue C D N YB A G M x un;exact Zfg 25 C D N YB o n B P s A Q S G M K ya;obtain K|⟨K,l⟩|K:=h.noGPay;exact Zae 11 I B K az YA hz.hw h.b0 V E;obtain O|⟨O,R⟩:=h.cash67;exact yk 6 K O;exact Zfg 26 R B P U F J av yn ya C K A G M I E
  obtain ⟨O,R⟩|⟨O,R⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩|⟨O,R,m,W⟩:=h.ucJ;exact Zkw 20 az R K av n B P F J C A G s I E;exact Zkw 3 B K R F J G S n s M uv C A o un;exact Zkw 22 W S B P U F J C A o O I G V E;exact Zkw 13 F W J B P G S s n Q C A o E un;exact Zkw 12 F W J C B m P U s A o O G V E;obtain g|⟨g,YD,YH,YG,YF,YE⟩:=h.vCases;obtain j|j|j|⟨j,YC⟩|j|j|j:=h.zero67;exact yk 8 O j;exact gk 0 R j;exact Zkw 15 j S B P U F J C A o O G V I E;exact Zkw 14 YC j B G S P s F J C A o O g U
  exact Zkw 21 W j F J C A o O B P U I G V E;exact Zkw 10 P j S B G s hz.hw F J C A o O U g;exact Zkw 16 j F J S C A o O B P I G V U E;exact Zkw 18 K W B F J C A x G M n I YD un g;exact Zkw 19 K W B F J S n s uv C A o G M un;obtain K|⟨K,l⟩|K:=h.noGPay;exact Zae 11 I B K az YA hz.hw h.b0 V E;exact Zkw 7 l F h.pay.floor J N av A n B P U G s I E;exact Zkw 11 F K J N A o n az B P U G s I E;obtain K|⟨K,l⟩|K:=h.noGPay;exact Zaq 12 I B K az YA hz.hw h.b0 V E;exact Zkw 6 l F h.pay.floor J C av A n B P U G s I E
  exact Zkw 17 K B P n F J C A av o x G s I E;obtain K|⟨K,l⟩|K:=h.noGPay;exact ZmT 25 F D C N A o uk B d kz s Q G M;exact Zkw 5 l av B uk d kz s F D C N A K G M;exact ZmT 24 YA o uk B d F D C N A s Q G M;exact ZmT 26 F J D N A o uk B d kz s Q G M;exact ZmT 23 YA C o B uk d F J D A s Q G M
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
  obtain ⟨C,B⟩|⟨C,B,I⟩|⟨C,B,I⟩|⟨C,B⟩:=ucN cost hp
  obtain F|F:=hf;exact ZpW 1 R K E B h.so A M Q f O U F J D N;exact Zqw 21 C B h.so F R K E M P h.q.hv.1 Q A V W J N D;exact ZpW 2 B h.so R K E I O S A M Q gr her D J;obtain F|F:=hf;exact Zrr 26 C h.so B K E I O U Q F J A M D N;exact Zsk 11 C h.so P F E B K I M Q A S N her D J;exact ZiP 2 R K h.pay.floor P B A M C gr hw her Q O D U J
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step U
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,J⟩|⟨D,J,K,Q⟩|⟨D,J,K,Q⟩|⟨D,J,K⟩:=eqn;obtain F|F:=nu;exact Zli 13 F N hs R f S hL A hX J E D O C m n U B;exact ZiP 3 hL A N hs hX J E R O W F o C D B U;obtain F|F:=nu;exact Zli 14 F N hs R f S J A K Q E D O C m n U B;exact ZiP 4 J A N hs K Q E R O W F o C D B U;obtain F|F:=nu;exact Zli 15 F N hs R f S J A K Q E D O C m n U B;exact ZiP 5 J A N hs K Q E R O W F o C D B U;obtain F|F:=nu
  exact Zqw 24 lmu A xmu F I K E N hs f rv O s C P g B;obtain j|⟨j,YE⟩:=uca nuq;exact ZiP 6 D A N hs J K E R O W F o C j I B;obtain V|⟨V,YD,YC,YB,YA,x⟩:=h.vCases;exact ZpW 4 D A N hs J K E O s C P l B I V;exact ZpW 3 D A N hs J K E P O C rv I x B V
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zli 12 hs N D lmu y xmu hX A d f S P O C m n I B;exact Zsk 27 W lmu N hs xmu y R s D rv A d O C I B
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨K,N,W,YH⟩|⟨K,N,W⟩|⟨K,N,W⟩|⟨K,N⟩|⟨K,N,W,YH⟩|⟨K,N,W⟩|⟨K,N,W,_⟩|⟨K,N⟩:=one;exact Zaa 11 C h.q.ha K A x E hw d hg;exact Zaa 18 C h.q.ha K A x E hw d hg;obtain O|⟨O,l,YE,YM,YQ,YP⟩:=h.vCases;exact ZiP 0 hw la K A N J D av s Q W M C d B hg;exact Zab 13 hg K A l YM hw;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zsk 12 K A la F J D av C s Q N M R d hg B;exact Zqw 19 K x A F s av C J D N M S R O ya hg B
  obtain O|O:=ubS h.q.hp (by decide) (409);obtain V|⟨V,j,YC,n,YF,YK⟩:=h.vCases;obtain U|U:=step53 i (0);exact Zar 4 B K la A O h.q.ha d C hg U;exact Zqw 20 la x K A s av C N D W YH M yn ya hg U B;exact Zai 27 B K n A O j hg;exact Zrr 27 K x N D W YH uv E M Q O B S I R;obtain O|O:=ubS h.q.hp (by decide) (358);obtain V|⟨V,j,YC,n,YF,YK⟩:=h.vCases;obtain U|U:=ubS h.q.hp (by decide) (357);exact Zah 26 B K x d A U E h.q.ha C hg;obtain YJ|⟨YJ,YO⟩:=h.cash67
  exact Zsk 14 K la A F D N W d M hg s YJ V U B R;exact Zsk 13 K av la A F D N W M R d O YJ C B hg;exact Zal 4 B K n A O j hg;obtain V|⟨V,j⟩:=h.cash67;obtain U|⟨U,f,g,m,YI,YL⟩:=h.vCases;exact ZpW 0 K x F D N W M s V O B S R I U;exact ZiP 1 F D N W K M Q S A O ie f YL E I R;exact Zsk 15 K j A x uv F D N W M V O B S I R;exact ZiP 10 P h.pay.floor K av A lm N J W M S E C Q B I;obtain ⟨O,l⟩|O:=se I K;simp only at l;obtain V|⟨V,j,YC,n,YF,YK⟩:=h.vCases
  obtain ⟨U,f⟩|⟨U,f,g,m⟩|⟨U,f,g,m⟩|⟨U,f,g,m,YI⟩|⟨U,f,g,m,YI⟩:=h.ubv high;exact ZiP 11 P f h.pay.floor av K A lm F J N M S E C B I;exact Zsk 20 A m K f P F S E J N M s U C B I;exact Zqw 23 m K A lm yn ya F J N M s U S f I B V;exact ZiP 8 f m K A lm F J N M s U S ie E C I;exact ZiP 8 f m K A lm F J N M s U S ie E C I;obtain ⟨U,f⟩|⟨U,f,g,m⟩|⟨U,f,g,m⟩|⟨U,f,g,m,YI⟩|⟨U,f,g,m,YI⟩:=h.ubv high;exact yk 8 YF U;exact Zsk 21 A m K P F J N M Q S E j YK B I V;exact Zag 9 B g P R j V;exact Zad 0 ie P f j V
  exact Zad 0 ie P f j V;obtain ⟨V,j⟩|⟨V,j,YC,n⟩|⟨V,j,YC,n⟩|⟨V,j,YC,n,YF⟩|⟨V,j,YC,n,YF⟩:=h.ubv high;exact ZiP 12 P j h.pay.floor av O A lm F J N M S E C B I;exact Zsk 22 A n O YC P F J N M s V B S E C I;exact ZiP 14 P n A O high.w5 F J N S E uv s V M B I;exact ZiP 9 j n O A lm F J N M s V S ie E C I;exact ZiP 9 j n O A lm F J N M s V S ie E C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsk 18 A la P lm av F D J y s Q YD I S R B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨o,YB⟩|⟨o,YB,YA,YG⟩|⟨o,YB,YA,YG⟩|⟨o,YB,YA,YG,YN⟩|⟨o,YB,YA,YG,YN⟩:=h.ubv high;obtain O|⟨O,l,YE⟩|O:=hb3 I;exact Zsk 26 x O la A av F J D y cm C d o R I B;exact Zsk 25 x av la O A lm l D y YE d cm R o I B;exact ZiP 13 P YB h.pay.floor av O A lm F J y cm S E C B I;obtain O|⟨O,l,YE⟩|O:=hb3 I;exact Zqw 22 O A la F J D av s o yn ya y cm R d I B;exact Zsk 24 A P O YA av l D YE y S R cm s B I un;exact Zsk 23 A YG YA O P F J y cm s o B S E C I
  obtain O|⟨O,l,YE⟩|O:=hb3 I;exact Zsk 17 A h.pay.floor YA O x F J y YB cm s o d B C I;exact Zsk 16 O A la l D YE av C y s un cm R d I B;exact ZiP 15 P YG A O high.w5 F J y S E uv s o cm B I;exact ZiP 7 YB YA x A lm S ie E F J D y cm I s o;exact ZiP 7 YB YA x A lm S ie E F J D y cm I s o
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsk 19 A la P lm av F D cm J y s Q YD S R B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xeR (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):xeH z:=by
 have h:=pay ⟨33125054,22921620,-29015643,5742490,17682996,-23425346,-5676560,0,2194633,4,592921,3790004,-8394844,0,320078,656517,858756⟩ ⟨by decide,by decide,by decide,zYm⟩
 dsimp only [xeH,holds,coords,xkM,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zVN:MixRules62 .aux 16 ⟨42282144,40032508,-22565415,11306364,14351114,-12928632,-2226036,1124820,6407907,-1445978,606918,4937690,-13380731,2302266,1466436,87588,166298⟩ 383710:=by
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
  obtain ⟨D,F,U,S⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩:=cost
  obtain ⟨YA,O,YD,m⟩|⟨YA,O,YD,m,YC⟩:=uqn (mix) D (by decide);obtain M|⟨M,W⟩:=h.neg hz;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨Q,d⟩|⟨Q,d⟩|⟨Q,d,YB,YF⟩|⟨Q,d,YB,YF⟩|⟨Q,d,YB,YF⟩|⟨Q,d,YB,YF⟩|⟨Q,d,YB,YF⟩:=h.ucJ;exact ZiQ 23 g U S h.q.hs o re V m E F G N A uk Q un C;exact ZiQ 10 D g h.q.hs o U S m E F B G N M A n C un;exact ZiQ 14 ez YB o D d U S m E F G N A n f ay un C;exact ZiQ 13 ez D Q n R YB d U S m E F G N f ay A C;exact ZiQ 13 ez D Q n R YB d U S m E F G N f ay A C
  exact ZiQ 15 ez Q YB n YF R D d U S m F G N A f C ay;exact ZiQ 16 ez Q YB n YF R D d U S m F G N A C f ay;obtain Q|Q:=step53 e (0);exact ZiQ 26 h.b0 o n h.so D kz U S m E F N A P f ya Q C;exact ZiQ 12 o f n U S m E F G N A D R C M Q B;exact ZiQ 21 g U S m E o V F B G N A x un YG M C;obtain ⟨M,W⟩|⟨M,W⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩:=h.ucJ;exact ZeR 4 h.q.hs g D U S YC E o re V F G m A un M C;exact ZiQ 22 g U S YC E R o V F G m A n kz C B un
  exact ZiQ 11 D M n W s R U S YE YC E ay F B G m A C;exact ZiQ 11 D M n W s R U S YE YC E ay F B G m A C;exact ZiQ 11 D M n W s R U S YE YC E ay F B G m A C;exact ZeR 7 M s n j R D W az U B S YC G C ay F m A;exact ZiQ 17 h.so M s j R D W az G n U S YC ay F m A B;obtain ⟨YA,O⟩|⟨YA,O,YD⟩:=uhz (mix) D (by decide);obtain ⟨M,W⟩|⟨M,W⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩|⟨M,W,s,j⟩:=h.ucJ;exact ZiQ 18 R W g az D o hz.hw K E F J O I G C N A un;exact ZeR 1 rb D h.pay.floor W G P ez o K F O B I ay N A n un
  exact ZeR 13 M n j D R P g ay K F O I G N A C J B;exact ZiQ 27 K j D R o re F O I g G N A P V n un C;exact ZeR 8 M s n j D R K F O g h.q.ha I G N C A J B;obtain f|⟨f,YI⟩|f:=h.noGPay;obtain Q|⟨Q,d⟩:=h.neg hz;obtain l|l|l|⟨l,YH⟩|l|l|l:=h.zero67;exact yk 8 M l;exact gk 0 W l;exact ZeR 9 M n l D R P g ay K F O I G N A C J B;exact ZeR 12 M n K F O YH I g G N P A D R C V J B;exact ZeR 14 M j l g n K F O I G N D R C V A J B;exact ZeR 10 M n l K F O I g P G N A D R C V B J
  exact ZeR 11 M n l K F O g P I G N A D R C V J B;exact ZeR 5 j g f G K F O E I N A D n o J B Q un;exact yk 8 M f;obtain Q|Q|Q|⟨Q,d⟩|Q|Q|Q:=h.zero67;exact yk 8 M Q;exact gk 0 W Q;exact ZeR 9 M n Q D R P g ay K F O I G N A C J B;exact ZeR 12 M n K F O d I g G N P A D R C V J B;exact ZeR 14 M j Q g n K F O I G N D R C V A J B;exact ZeR 10 M n Q K F O I g P G N A D R C V B J;exact ZeR 11 M n Q K F O g P I G N A D R C V J B;obtain f|⟨f,YI⟩|f:=h.noGPay;exact ZeR 6 j f G D R P o J E K F O ay I N A n un
  exact yk 8 M f;exact ZeR 0 f j D R o ue P K F O ay I G N A C n un;exact ZiQ 19 R g o ue D hz.hw K F YD E I G O A x un C
  obtain ⟨YA,O⟩:=ugc (mix) D (by decide);exact ZeR 3 rb h.pay.floor G D R K n av F g h.q.ha O I N A J V B
  obtain ⟨YA,O⟩:=ugT (mix) D (by decide);exact ZeR 2 rb h.pay.floor g az n o D R K F O I G N A J h.q.hv.2 B;obtain ⟨YA,O,YD⟩|⟨YA,O,YD⟩|⟨YA,O⟩:=uqo (mix) D (by decide);obtain M|M:=ubS h.q.hp (by decide) (1);exact Zai 4 B D YG ez M;exact ZiQ 20 g O F M YA YD h.so E kz uk n x I G N A C;exact ZiQ 25 g K F YD E I D kz YG uk n x G O A YE C;exact ZiQ 24 g K F O E I YA kz YG uk n x G N A YE C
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
  obtain ⟨D,I⟩|⟨D,I⟩|⟨D,I,f⟩|⟨D,I,f⟩|⟨D,I⟩:=cost
  obtain ⟨U,R⟩|⟨U,R,Q⟩:=ulh (ucN mix hp) D (by decide);obtain K|K:=hf;exact Zlj 4 J I P B uk V j l R E h.bi N A m K o g C F;obtain O|O:=ubS h.q.hp (by decide) (9);exact Zlj 6 J I B R j E N V P D A m S M K W O C o;exact Zlj 5 J I B R j E V P K W N S O C M A m o F;obtain K|K:=hf;exact Zlj 0 U I P J Q B E V s A l S N g m K F C o;obtain O|O:=ubS h.q.hp (by decide) (9);exact Zlj 7 J I Q B E j N P D A m S K V O C M o un;exact Zsl 27 U I P K m J B Q j E N V s O C M S A F
  obtain ⟨U,R,Q⟩:=uet (ucN mix hp) D (by decide);obtain K|K:=hf;exact Zsl 5 D j P J I Q B E S N uv s A m C K F o;obtain O|O:=h.far1 o more D;obtain d|d:=ubS h.q.hp (by decide) (8);exact Zlj 3 I O B Q j E N V P D A m S M K W d C o;obtain n|⟨n,x⟩|⟨n,x⟩|⟨n,x⟩:=h.bucket o;exact Zsl 4 D j P V K O I Q d C B E N S s A h.q.hc n F;exact Zsl 0 D P K O I Q B E j N V W S A x C M n F;exact Zsl 2 D P K O I Q B E j N V W S A m C M n F;exact Zsl 1 D P K O I Q B E j N V W S A n x C M F
  exact Zsl 3 D P K J I Q B E j N V W S A m C M O F;obtain ⟨U,R,Q⟩|⟨U,R⟩:=umh (ucN mix hp) D (by decide);obtain K|K:=hf;exact Zlj 13 D f P J Q B V s A l R S N g m K F C o;exact Zsl 18 P D f j ef V K m J Q B her C s R S N A F;exact Zlj 12 J f R B E V s A l h.bi N U m gr hw her g C F
  obtain ⟨U,R⟩:=uqh (ucN mix hp) D (by decide);exact Zlj 9 J f R h.pay.floor j V s A E h.bi N D m gr hw her C h.q.hv.2 F
  obtain ⟨U,R⟩:=uqi (ucN mix hp) D (by decide);exact Zlj 8 J I R h.pay.floor j V s A E h.bi N D m gr hw her C h.q.hv.2 F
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain D|D:=h.step j
  specialize eqn D;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 D;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain I|I:=nu;obtain F|F:=ubS h.q.hp (by decide) (8);exact Zsm 6 hk I N hX wx1 wx3 A U hL K wx0 E m g O J j B V C;exact Zsl 9 hk U N hX wx1 wx3 A F d f S J hL O K E D C;exact Zsm 14 f hk U N S hX wx1 wx3 A hL O K E P I wx0 B C j
  obtain I|I:=nu;exact Zsm 7 hk I N wx2 wx3 wx7 A U wx1 K wx0 E m g O J j B V C;exact Zsm 15 f hk U N S wx2 wx3 wx7 A wx1 O K E P I wx0 B C j;obtain I|I:=nu;obtain F|F:=ubS h.q.hp (by decide) (5);exact Zud 5 B wx0 I hs F P g V j;exact Zsm 4 hk N I U m wx2 wx3 wx0 wx7 F B A K wx1 O S J E D C;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (4);obtain Q|Q:=ubS h.q.hp (by decide) (3);exact Zsm 12 m ay hk U N S wx2 wx3 A wx7 O K wx1 P E I wx0 Q B j
  exact Zsl 23 f hk U N S wx2 wx3 wx7 A wx1 d Q B O K E D C;obtain Q|Q:=ubS h.q.hp (by decide) (3);exact Zsm 16 f hk F N S wx2 wx3 wx7 A wx1 O K E P I wx0 Q B j;exact Zsl 24 f hk F N S wx2 wx3 wx7 A wx1 d Q B O K E D C;obtain I|I:=nu;exact Zsm 9 hk xmu lmu I N wx2 wx5 A D U K E s B O J m C V x;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zlj 1 h.q.hr ur hk U N S rv re wx1 wx2 wx5 A wx0 O K E D C;exact Zlj 18 h.limit s l hk F N S rv re wx1 wx2 wx5 A wx0 O K E D C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-48+3*U67<=yT:=Zaf 19 y um67
  have w71:-64+2*U67<=yW:=Zaf 17 y2 ur67;obtain W|W:=nu;exact Zsm 11 m hs W N S hX y71 w71 lmu hL A U O K V n B g D C;obtain I|⟨I,o⟩:=uca nuq;obtain F|F:=ubS h.q.hp (by decide) (3);exact Zsm 13 m ay hk U N S xmu y71 A w71 O K lmu P n W I D F B;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (8);exact Zsm 5 hk U N xmu y71 w71 A lmu W F B O K f S J n D C;exact Zsm 10 h.pay.floor f N hk S xmu y71 A Q l w71 lmu W F B O K n D C;obtain F|F:=step53 k (2)
  exact Zsm 8 hk W U N rv s xmu y71 w71 A I o O K S n D C x;exact Zsm 17 U xmu y71 w71 A hk rv s S x I o h.bi K n D B F C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YJ⟩|⟨F,YJ⟩|⟨F,YJ⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,auxSpec] at extra;obtain ⟨E,O,Q,YM⟩|⟨E,O,Q⟩|⟨E,O,Q⟩|⟨E,O⟩|⟨E,O,Q,YM⟩|⟨E,O,Q⟩|⟨E,O,Q,_⟩|⟨E,O⟩:=one
  obtain ⟨m,o,W,YO⟩:=wcn (extra) E (by decide);exact Zaa 5 B l E A YD P hw V hg
  obtain ⟨m,o,W⟩:=wco (extra) E (by decide);exact Zaa 12 B l E A YD P hw V hg
  obtain ⟨m,o,W⟩:=uqj (extra) E (by decide);exact Zsl 26 hw la E A I Q W D yn av x R O C K J hg B V
  obtain ⟨m,o⟩:=uqk (extra) E (by decide);exact Zsl 6 E A la I O o D M yn K av x R J C hg N B V
  obtain ⟨m,o,W,YO⟩:=uql (extra) E (by decide);obtain U|U:=ubS h.q.hp (by decide) (6);obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zsl 8 E yn av la A Q YM D YO K O J N R U C B V hg;exact ZaH 17 C E YD V A U P S ya B hg;exact Zsl 7 E A YD Q YM YO D U ie uv x R V ay O K J F N
  obtain ⟨m,o,W⟩:=uqm (extra) E (by decide);obtain U|U:=ubS h.q.hp (by decide) (5);obtain S|S:=step53 i (0);exact Zar 5 C E la A U l V B hg S;obtain f|f:=ubS h.q.hp (by decide) (4);exact Zaj 5 C lm f P B l hg;obtain d|d:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YG|YG:=step53 b (0);obtain YN|YN:=step53 k (9);exact Zak 10 B E YD f ie P V YN;exact Zlj 2 O Q D W yn M K av A m f YG F J R C P YN S;exact Zsl 21 av E x yn la A hg O Q D W M f C K B J S YG;exact ZaH 20 C E YD V A U P d ya B hg
  obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zsl 22 av x O Q D W M E A ie U g n K J S ay F N;obtain f|f:=step53 e (0);exact Zsl 20 av E x YD A O Q W D M K J B V hg S ya f N;obtain d|⟨d,YP,Yo,Yn,Ym,Yj⟩:=h.vCases;exact Zlj 14 um E S YD x O Q W D M V K U f J d F N;exact Zac 3 ya S YP
  obtain ⟨m,o,W,_⟩:=uiO (extra) E (by decide);obtain ⟨U,j⟩|⟨U,j,YI,YE⟩|⟨U,j,YI,YE⟩|⟨U,j,YI,YE,YR⟩|⟨U,j,YI,YE,YR⟩:=h.ubv high;exact Zsl 25 uv j av s E A lm I D Q W ay C n K O N J F;obtain S|S:=ubS h.q.hp (by decide) (4);exact Zaj 5 C lm S P B l hg;obtain f|f:=step53 i (0);obtain d|d:=ubS h.q.hp (by decide) (5);exact Zsl 10 A YE E YI d I Q W yn O n K J x hg av B f un;exact Zlj 20 U j YI x YE E A ie d I Q W ay O K J n V F;exact Zsl 13 A U x yn E j I Q W D O S C n K J P F f
  obtain ⟨S,YA⟩|S|⟨S,YA,YH,YC⟩|⟨S,YA,YH,YC⟩:=h.ueM high;exact yk 8 U S;obtain f|f:=ubS h.q.hp (by decide) (4);exact Zaj 24 C P j lm f l hg;obtain d|d:=ubS h.q.hp (by decide) (5);obtain YG|⟨YG,Yf,YW,YV,YU,YT⟩:=h.vCases;exact Zlj 23 U x YE yn E A lm d I Q W O n K J N C F YG;exact ZaB 9 C A YI s d hg YG;exact ZaC 22 N s j YI A d F S;exact Zsl 19 ie U j x YH YC E A I Q W ay n K O J N YA F;obtain f|f:=ubS h.q.hp (by decide) (5);exact Zaj 15 C P j lm f YA hg
  exact Zlj 22 U x I Q W D A E s high.w5 f C ay O n K J N F;exact Zlj 25 U j x YE E A lm I Q W ay n K O ie g J B F;exact Zlj 25 U j x YE E A lm I Q W ay n K O ie g J B F
  obtain ⟨m,o⟩:=ued (extra) E (by decide);obtain ⟨U,j⟩|U:=se F E;simp only at j;obtain ⟨S,YA⟩|⟨S,YA,YH,YC⟩|⟨S,YA,YH,YC⟩|⟨S,YA,YH,YC,YQ⟩|⟨S,YA,YH,YC,YQ⟩:=h.ubv high;exact Zsl 16 h.pay.floor s YA n E lm A av uv I D j o C ay M K J F;exact Zlj 15 s lm YC E YH A yn av I j o n N M K J x un F;exact Zsl 15 A S YC lm s E high.w5 x I j o ay M n K J N C F;exact Zlj 26 S YA x YC E A lm I j o ay M n K ie g J B F;exact Zlj 26 S YA x YC E A lm I j o ay M n K ie g J B F
  exact Zlj 17 s h.pay.floor yn n U A lm P av I O o M K x R J C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zlj 11 I y D y2 yn M K la A lm av x B R C V YJ F N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain ⟨YB,YF⟩|⟨YB,YF,YL,YK⟩|⟨YB,YF,YL,YK⟩|⟨YB,YF,YL,YK,YS⟩|⟨YB,YF,YL,YK,YS⟩:=h.ubv high;exact Zsl 17 YD yn la A lm av I y D y2 M K B C V cm F YB N;obtain m|⟨m,o,W⟩|m:=hb3 F;exact Zlj 24 YB m x A la I y y2 D M yn l K C cm N B F V;exact Zlj 19 YB m x la YL A W y y2 D yn B K o l V cm F N;exact Zlj 16 s lm YK YL m A yn av I y y2 n N M K x cm un F;exact Zlj 21 YB x la B I y D y2 yn M K A lm l C V cm F N;obtain m|⟨m,o,W⟩|m:=hb3 F
  exact Zsl 14 A YB x YK YF m YD I y y2 M ay K cm V ie P F B;exact Zsl 11 A YB m x YD YF lm ie W y y2 D ay o K cm V F B;exact Zlj 27 YB YF x YK m A lm I y y2 ay M n K ie g cm B F;exact Zsl 12 A YB x YD YF lm I y D y2 ay M K V ie g B cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zlj 10 I y D y2 yn la A lm F M K av x B R C V YJ N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qzG (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0<=T0 16 z d+C*z.mix):qKe z:=by
 have h:=pay ⟨42282144,40032508,-22565415,11306364,14351114,-12928632,-2226036,1124820,6407907,-1445978,606918,4937690,-13380731,2302266,1466436,87588,166298⟩ (383710) ⟨by decide,by decide,by decide,zVN⟩
 dsimp only [qKe,holds,coords,qGF,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qaF:Rules53 .p 512 ⟨29907692,24769378,-30917723,6136347,18880960,-25017167,-6230498,0,2317476,44376659,618341,4647934,-8820086,0,337784,908646,790522⟩:=by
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
  obtain ⟨B,D,M,f⟩|⟨B,D,M,f,s⟩|⟨B,D⟩|⟨B,D,M⟩|⟨B,D⟩|⟨B,D,M⟩|⟨B,D,M⟩|⟨B,D⟩:=cost
  obtain ⟨G,P⟩|⟨G,P⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩:=h.ucJ;obtain R|⟨R,g,l,d,YD⟩:=h.uCases;exact Ziv 23 S B O o ue D C M f A F I un G;exact Ziv 26 D C M f A F B o uv G Q uk I R;obtain R|R:=ubS h.q.hp (by decide) (0);obtain V|⟨V,YC⟩:=h.neg hz;exact ZkQ 0 h.q.hK B O o re D C M f A j un F h.b0;exact Ziv 21 YB B o re D C M f A F j V I un;exact Ziv 25 S B O R D C M f A j uv un F I;exact Zdz 3 W P B O D C M f j G A x Q F I;exact Zdz 3 W P B O D C M f j G A x Q F I
  exact Zdz 3 W P B O D C M f j G A x Q F I;exact Zdz 5 W m P B O F x C D M f A j G E;exact Zdz 0 YA W m P B O F x D M f j G A E;obtain ⟨G,P⟩|⟨G,P⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩|⟨G,P,W,m⟩:=h.ucJ;exact Ziv 24 S B O o ue D C M s A F I un G;exact Ziv 22 U B O o D C M s A F j I E un;exact Zdz 4 W P B O D C M s j G A x Q F I;exact Zdz 4 W P B O D C M s j G A x Q F I;exact Zdz 4 W P B O D C M s j G A x Q F I;exact Zdz 6 W m P B O F x C D M s A j G E
  obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zff 3 O B m x W P D M s j G A F R ay I;exact Zdz 1 YA W m P B O F x D M s j G A E;obtain G|⟨G,P⟩|G:=h.noGPay;exact Zae 10 S B G az YA hz.hw h.b0 N E;exact Zdz 10 J P h.pay.floor K D az A o B O U F S N E;obtain ⟨R,g⟩|⟨R,g⟩|⟨R,g,l,d⟩|⟨R,g,l,d⟩|⟨R,g,l,d⟩|⟨R,g,l,d⟩|⟨R,g,l,d⟩:=h.ucJ;exact Zdz 2 g G J K D A az o B O U F S N E;exact ZbN 27 B G g J n o x uv K D A F I j un;exact Zdz 14 J d n B O U K D j R A S F N E
  exact Zdz 15 J d K F B O n x o Q D A j E un;exact Zdz 13 J d K D B l O U x j R A F N E;obtain V|V|V|⟨V,YC⟩|V|V|V:=h.zero67;exact yk 8 R V;exact gk 0 g V;exact Zdz 11 J V n B O U K D j R A F N S E;exact Zdz 16 V YC B O J D K j R A F n N E U;exact Zdz 20 d V J K D A j R F B O hz.hw N E U;exact Zdz 17 V J K D A n j R F B O hz.hw N E U;exact Zdz 18 V J K n D A j R F B O hz.hw N E U;exact Zdz 9 O d B J K n o x uv D A F I j un;obtain G|⟨G,P⟩:=h.cash67;exact Ziv 20 J rb B O U x K M A F j G N E
  exact Zdz 12 J K M P ur az F B O I A U G S E;obtain G|⟨G,P⟩|G:=h.noGPay;exact Zaq 11 S B G az YA hz.hw h.b0 N E;exact Zdz 7 O P h.pay.floor av o x N F B hz.hw J K D A U;exact Zdz 8 O G j o F az B hz.hw re x N J K D A;exact Ziv 18 YA j uk B YB J C D M A F x Q I;exact Ziv 19 YA j uk B YB J C K M A F x Q I;obtain G|G:=ubS h.q.hp (by decide) (127);exact Zai 10 E B YB x G;obtain R|R:=ubV hb0 (by decide) (-3);exact Ziv 17 YA D j uk R YB J C K A F x Q I;obtain V|⟨V,YC⟩:=h.cash67
  exact Ziv 27 B D YA kz x G J C K A j V F I;exact Zdz 19 B YC av D YA uk x G F J C K A V I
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
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  exact ZqV 22 A h.so Q D J h.q.hL N E O K h.bi I gr F M;exact ZqV 23 A h.so h.q.hL K N h.bi C I E O D J gr F M;exact ZqV 18 B ef A N K C h.bi E O D J I gr F M;exact ZgP 19 h.q.hL N h.pay.floor R A D P I B gr hw her E h.q.he.2 h.bi M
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step Q
  specialize eqn N;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,J⟩|⟨F,J,K,P⟩|⟨F,J,K,P⟩|⟨F,J,K⟩:=eqn;obtain E|E:=nu;exact Zrf 18 hs O hk E hL A hX J I S R F D B U V Q C;exact ZgP 10 hk O hL A n hX J I f C W m E F D Q;obtain E|E:=nu;exact Zrf 19 hs O hk E J A K P I S R F D B U V Q C;exact ZgP 11 hk O J A n K P I f C W m E F D Q;obtain E|E:=nu;exact Zrf 20 hs O hk E J A K P I S R F D B U V Q C;exact ZgP 12 hk O J A n K P I f C W m E F D Q;obtain E|E:=nu
  exact Zsn 14 lmu A xmu E O hk hs Q S rv K I j D B C o;exact ZqV 24 F A O hs J K I n f C B N j D o
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact Zrf 21 hs O F lmu y xmu hX A n S R s D B U V N C;exact ZgP 27 lmu A O hs xmu y n F rv j W B s N D C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain N|⟨N,m⟩|⟨N,m⟩|⟨N,m⟩:=h.bucket hg
  specialize one N;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,J,O,YB⟩|⟨E,J,O⟩|⟨E,J,O⟩|⟨E,J⟩|⟨E,J,O,YB⟩|⟨E,J,O⟩|⟨E,J,O,_⟩|⟨E,J⟩:=one;exact Zaa 10 M h.q.ha E B j h.q.hv.2 hw V hg;exact Zaa 17 M h.q.ha E B j h.q.hv.2 hw V hg;exact ZgP 16 j E o av la B hw s J C K O F hg V M;exact ZgP 22 D la E B I C J K av M F o U V hg A;obtain R|⟨R,n⟩:=h.cash67;exact Zsn 10 E j B J C YB s O o R F V D yn ya hg A;obtain Q|⟨Q,f,YC,l,YH⟩:=h.uCases;exact Zsn 9 E B la J C YB s D O F yn ya R V hg Q A
  exact ZgP 8 E j B J C YB O F V R D uv M hg YC A;obtain R|R:=ubS h.q.hp (by decide) (179);obtain Q|Q:=step53 e (0);exact Zam 18 M E j s V B h.q.ha hg R Q;obtain x|⟨x,YJ⟩:=h.cash67;exact Zsn 13 D la E B av o x I C O yn ya J F V hg Q;exact ZgP 17 j E la B av I C J O D F M V x hg Q;obtain Q|⟨Q,f⟩:=h.cash67;obtain x|x:=ubS h.q.hp (by decide) (180);exact ZqV 20 E j I C S J O F o Q N s R A D;obtain YG|YG:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  exact Zsn 11 I h.pay.floor J O o Q F E S B YG ay s x A D N;exact ZqV 21 E j I C S J O F o Q N s x A D;obtain x|⟨x,YJ,YI,YN,YM⟩:=h.uCases;exact ZqV 19 E j I C S J O F Q N s R A x D;exact ZgP 9 E j B I C O J F V Q D uv M hg YI A;obtain ⟨R,n⟩|⟨R,n,YE,YA⟩|⟨R,n,YE,YA⟩|⟨R,n,YE,YA,YK⟩|⟨R,n,YE,YA,YK⟩:=h.ubv high;obtain Q|⟨Q,f⟩:=h.cash67;exact yk 6 R Q;exact ZqG 0 P n f av E B g J O K F S s A D N;exact ZgP 20 n YA E B P S D J K O F o R A M N;exact ZqG 2 P n YA g E high.w5 s J K O F o R S D N
  exact ZgP 25 n YA E B g J K O F o R S s M A N;exact ZgP 25 n YA E B g J K O F o R S s M A N;obtain ⟨R,n⟩|R:=se N E;simp only at n;obtain ⟨Q,f⟩|⟨Q,f,YC,l⟩|⟨Q,f,YC,l⟩|⟨Q,f,YC,l,YH⟩|⟨Q,f,YC,l,YH⟩:=h.ubv high;exact Zsn 17 P f h.pay.floor S av E s g B I yn ya K J F A N;exact ZgP 21 f l E B P I S D K J F o Q A M N;exact ZqG 3 P f l g E high.w5 s I K J F o Q S D N;exact ZgP 26 f l E B g I K J F o Q S s M A N;exact ZgP 26 f l E B g I K J F o Q S s M A N;exact Zsn 15 P h.pay.floor R S av s g B I yn ya J K F U A N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZgP 13 B la P g av I K V C y o m N U D A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain W|⟨W,d,YD⟩|W:=hb3 N;exact ZgP 23 D la W B I C y K av M o U cm V A N;exact ZgP 18 la W d C cm P g N av M y YD o U D A;exact Zsn 16 P h.pay.floor W S av s g B I yn ya y K cm U A N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨W,d⟩|⟨W,d,YD,YF⟩|⟨W,d,YD,YF⟩|⟨W,d,YD,YF,YL⟩|⟨W,d,YD,YF,YL⟩:=h.ubv high;exact ZqG 1 P la B av g I C cm K V y m W s A D;exact Zsn 12 I j P B g cm K C y S m o W yn ya D A;obtain R|R:=ubV hb0 (by decide) (26);exact ZgP 14 g R B P la av d I C K V y o un m D;exact ZgP 15 g R cm B la P av d I S K C y o un D;exact ZgP 24 d j B g I cm K C y S m o W s D A;exact ZgP 24 d j B g I cm K C y S m o W s D A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xcv (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):xcw z:=by
 have h:=pay ⟨29907692,24769378,-30917723,6136347,18880960,-25017167,-6230498,0,2317476,44376659,618341,4647934,-8820086,0,337784,908646,790522⟩ ⟨by decide,by decide,by decide,qaF⟩
 dsimp only [xcw,holds,coords,xkT,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qbo:Rules53 .g 1024 ⟨155528756,155528756,-245700226,53975608,68874630,-122850098,-33394841,0,4000000010,333070657,0,52776618,-36468615,4000000002,3489990,0,2500974⟩:=by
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
  obtain ⟨D,C,g,O⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩:=cost
  obtain R|⟨R,s,YE,YD,YC,YB⟩:=h.vCases;obtain ⟨N,J⟩|⟨N,J⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩:=h.ucJ;exact Zfq 17 K o R I D C O U N B A F;obtain M|M:=step53 i (0);exact Zso 1 h.q.hs D I x C O W h.bi h.b0 U R A F;obtain j|j:=step53 k (-1);exact Zso 0 C O h.so n l h.b0 Q uk j S M A F;exact Zfq 26 C O D S W n h.q.hv.2 U j M A F;exact ZaQ 27 D J P I C O V W B U R A F;exact ZaQ 27 D J P I C O V W B U R A F;exact ZaQ 27 D J P I C O V W B U R A F;exact ZaQ 27 D J P I C O V W B U R A F
  exact ZaQ 27 D J P I C O V W B U R A F;exact Zfq 27 C O D Q K U n d R B A F;obtain R|⟨R,s⟩|R:=h.noGPay;exact Zae 11 E D R az h.so hz.hw h.b0 h.q.hv.2 l;exact Zfq 19 E m D I K G C U R B A F;obtain ⟨N,J⟩|⟨N,J⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩|⟨N,J,P,f⟩:=h.ucJ;exact Zfq 24 E S D I K G C U N B A F;exact ZqL 0 D J G C W h.limit K n uv B U A F;exact Zfq 25 E S D I K G C W B U A F;exact Zfq 20 E m D I K G C W B U A F;obtain M|M|M|⟨M,YA⟩|M|M|M:=h.zero67;exact yk 8 N M;exact gk 0 J M
  exact Zfq 25 E S D I K G C W B U A F;exact Zfq 25 E S D I K G C W B U A F;exact Zfq 25 E S D I K G C W B U A F;exact Zfq 23 E l D I K G C W B U A F;exact Zfq 25 E S D I K G C W B U A F;obtain M|M:=step53 a (0);exact ZqL 1 G C D P x S W B av M U A F;exact ZqL 2 E h.limit M D I K G C W B U A F;exact Zfq 20 E m D I K G C W B U A F;exact Zfq 21 E m D I K G C Q U B A F;exact Zfq 22 E m D I K G C Q U B A F;exact Zfq 18 G C D W o d n V Q B A F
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
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩:=cost
  obtain D|D:=hf;exact Zkd 7 F C h.so S M h.q.hv.2 A W Q D E O N K;exact ZqM 5 B C h.so D F S A R M E Q I O N K;obtain D|D:=hf;exact Zkd 3 B h.so F C S P A D M I E O N K;exact ZqO 14 B h.so D F C R U V S A M E I O N K;obtain D|D:=hf;exact Zkd 9 B J h.so F S P A D M I E O N K;exact ZqM 4 B J ef D F S R A Q M I E O N K;exact Zkd 13 gr B hw her M F J P A E O N K;exact Zkd 14 gr B hw her M F C P A E O N K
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step S
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,J⟩|⟨E,J,R,P⟩|⟨E,J,R,P⟩|⟨E,J,R⟩:=eqn;obtain D|D:=nu;exact ZmF 22 hs D N hL J W E O U V A S Q C B F K;exact ZgQ 23 N hs hL J O f D E A Q B C S F K;obtain D|D:=nu;exact ZmF 23 hs D N J P W E O U V A S Q C B F K;exact ZgQ 24 N hs J P O f D E A Q B C S F K;obtain D|D:=nu;exact ZmF 24 hs D N J P W E O U V A S Q C B F K;exact ZgQ 25 N hs J P O f D E A Q B C S F K;obtain D|D:=nu;exact ZmF 25 lmu R D N hs U V I j h.q.hr O A Q B C F K
  exact Zkd 12 h.q.hs hs E R n Q B h.q.hr A I C F K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZmF 21 hs E N y lmu hL W O U V A Q C B K m I;exact ZgQ 26 N hs lmu y E O j rv A Q B C K m I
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YC⟩|⟨I,YC⟩|⟨I,YC⟩:=h.bucket l
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,M,Q,YF⟩|⟨E,M,Q⟩|⟨E,M,Q⟩|⟨E,M⟩|⟨E,M,Q,YF⟩|⟨E,M,Q⟩|⟨E,M,Q,_⟩|⟨E,M⟩:=one;exact Zaa 11 D h.q.ha E A YA n hw x l;exact Zaa 18 D h.q.ha E A YA n hw x l;exact ZgQ 18 A j YA E hw Q M C av x l o D B K;obtain S|S:=ubS h.q.hp (by decide) (460);exact ZgQ 10 E YA j A S N M C x av D l o B K;obtain U|U:=step53 k (563);exact Zkd 4 E YA S j N M s I o x U D B K;obtain O|⟨O,YB,YL,YK,YJ,YG⟩:=h.vCases;exact ZqO 15 E A I N M s yn ya C U F J O B K
  exact ZgQ 27 N M E C YG A YB I S j O J B K;obtain S|S:=ubS h.q.hp (by decide) (409);exact ZgQ 11 E YA j A S M YF C x av D l o B K;exact Zkd 5 E YA M YF x s C I S j F J B K;obtain S|S:=ubS h.q.hp (by decide) (358);obtain U|U:=step53 i (0);exact ZgQ 12 E la A S N Q C av x U D o l B K;exact ZqO 16 E YA A Q N s x C yn ya l j D U B K;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqO 21 N Q E s C A U ay j S F I J B K;exact Zkd 6 E YA N Q x s C I S j F J B K
  obtain S|⟨S,m,YR,YQ,YP,YO⟩:=h.vCases;obtain ⟨U,P⟩|⟨U,P,f,d⟩|⟨U,P,f,d⟩|⟨U,P,f,d,YD⟩|⟨U,P,f,d,YD⟩:=h.ubv high;exact ZqM 6 R av E A lm Q M J I U F S B K;obtain O|O:=ubS h.q.hp (by decide) (341);obtain V|V:=step53 i (0);exact ZqO 17 A E f O M Q s o D yn ya l V B K;obtain W|W:=ubS h.q.hp (by decide) (340);exact Zaj 8 YH lm W n D h.q.ha l;exact ZqM 0 D A E P W j M Q s o I V B K;obtain ⟨V,YI⟩|V|⟨V,YI,YN,YM⟩|⟨V,YI,YN,YM⟩:=h.ueM high;exact yk 8 U V;exact ZqM 2 M Q E s o A V J I S O F B K
  obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay W YI;obtain g|g:=step53 p (3389);exact ZqO 18 A YM E P O j M Q g s o S I B K;exact ZgQ 13 A E P M Q s o I O F J S B K;exact ZgQ 19 A P E YN O M Q s o I J S B K;obtain O|O:=ubS h.q.hp (by decide) (341);obtain V|V:=step53 i (0);obtain W|W:=step53 e (0);exact Zap 2 J lm f R P l O W;exact ZqM 3 Q M E A lm h.q.ha h.bi x s o I S W B K;exact gk 8 YH P S V;exact Zkd 8 Q M E YE s O o I P J S B K
  obtain O|O:=ubS h.q.hp (by decide) (341);exact Zak 26 D A P lm O j n l;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zad 15 F A P O V ay I;obtain W|W:=step53 k (853);exact Zkd 10 YE E O j M Q s o D I W B K;exact ZgQ 20 A P E M Q s l o F J S W B K;obtain O|O:=ubS h.q.hp (by decide) (341);exact Zak 26 D A P lm O j n l;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zad 15 F A P O V ay I;obtain W|W:=step53 k (853);exact Zkd 10 YE E O j M Q s o D I W B K
  exact ZgQ 20 A P E M Q s l o F J S W B K;obtain ⟨U,P⟩|⟨U,P,f,d⟩|⟨U,P,f,d⟩|⟨U,P,f,d,YD⟩|⟨U,P,f,d,YD⟩:=h.ubv high;exact yk 8 YP U;exact ZgQ 14 A E R Q M m YO C I j J S B K;exact Zag 9 YH f R J m S;exact Zad 0 j R P m S;exact Zad 0 j R P m S;obtain ⟨S,m⟩|S:=se I E;simp only at m;obtain ⟨U,P⟩|⟨U,P,f,d⟩|⟨U,P,f,d⟩|⟨U,P,f,d,YD⟩|⟨U,P,f,d,YD⟩:=h.ubv high;exact ZqM 7 R av E A lm m N j F I U J B K;obtain O|O:=ubS h.q.hp (by decide) (341);exact ZqO 19 lm E R A O N m s o yn ya l D B K
  exact ZqM 1 D A E P O j N m s o I J B K;obtain O|⟨O,YB,YL,YK,YJ,YG⟩:=h.vCases;exact ZqO 20 N m E A lm yn ya s o I P J O B K;exact Zag 9 YH f R J YB O;obtain O|⟨O,YB,YL,YK,YJ,YG⟩:=h.vCases;obtain V|V:=ubS h.q.hp (by decide) (341);exact Zak 26 D A P lm V j n l;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zad 15 F A P V W ay I;obtain g|g:=step53 k (1109);exact Zkd 11 YE E V j N m s o D I g B K;exact ZgQ 21 A P S N m s l o F J O g B K;exact Zad 0 j R P YB O
  obtain O|⟨O,YB,YL,YK,YJ,YG⟩:=h.vCases;obtain V|V:=ubS h.q.hp (by decide) (341);exact Zak 26 D A P lm V j n l;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zad 15 F A P V W ay I;obtain g|g:=step53 k (1109);exact Zkd 11 YE E V j N m s o D I g B K;exact ZgQ 21 A P S N m s l o F J O g B K;exact Zad 0 j R P YB O;exact ZgQ 22 lm S A R M N s C I j F J B K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZgQ 15 A YA R N y x av o j C J F K YC I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZgQ 16 A YA R N y x av o j C J F K cm I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZgQ 17 A YA R I N y x av o j C J F K YC
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vh3 (z:wb9) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0<=T0 1024 z d):jyg z:=by
 have h:=pay ⟨155528756,155528756,-245700226,53975608,68874630,-122850098,-33394841,0,4000000010,333070657,0,52776618,-36468615,4000000002,3489990,0,2500974⟩ ⟨by decide,by decide,by decide,qbo⟩
 dsimp only [jyg,holds,coords,jxl,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
