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
theorem uCLe (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F784 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=1024) (by decide))⟩
 change 550827862718464+((-189720728)*z.cr+(3003669418*z.db+((-15914790974)*z.dt+(1647707560*z.du+((-757677716)*z.joint+((-9402378)*z.sr+((-268940348)*z.x10+((-569057060)*z.x14+(39832414*z.x15+((-1358850966)*z.x17+(492217427*z.x18+((-1930733221)*z.x19+((-249024102)*z.x27+((-2314335500)*z.x4+((-1896731984)*z.x5+(2278077184*z.x6+(249024102*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLf (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F785 z:=by
 have h:=pay ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,(uAH4 (P:=2048) (by decide))⟩
 change 550878907854848+((-189720728)*z.cr+(3003669418*z.db+((-15914790974)*z.dt+(1647707560*z.du+((-757677716)*z.joint+((-9402378)*z.sr+((-268940348)*z.x10+((-569057060)*z.x14+(39832414*z.x15+((-1358850966)*z.x17+(492217427*z.x18+((-1930733221)*z.x19+((-249024102)*z.x27+((-2314335500)*z.x4+((-1896731984)*z.x5+(2278077184*z.x6+(249024102*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLg (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F786 z:=by
 have h:=pay ⟨3841928214,2115855192,-2345176817,1166506008,786092945,-990726757,-1115400716,246281655,278202680,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDNc⟩⟩
 change 584791158161408+((-278202680)*z.cr+(4234505677*z.db+((-96424109865)*z.dt+(1952598953*z.du+((-583253004)*z.x10+((-1115400716)*z.x14+(204633812*z.x15+((-786092945)*z.x17+(557700308*z.x18+((-1753060877)*z.x19+(246281655*z.x27+((-3841928214)*z.x4+((-2115855192)*z.x5+(2345176817*z.x6+((-246281655)*z.x8)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLh (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F787 z:=by
 have h:=pay ⟨1271269658,1015172944,-1211290587,302142515,706380473,-605645304,-292000284,-119596666,100051681,267091658,0,5000000000,-268791915,35337996,25509784,0,5558427⟩ ⟨by decide,by decide,by decide,uDNf⟩
 change 588036506110976+((-200103362)*z.cr+(3205331574*z.db+((-15615534334)*z.dt+(1777852644*z.du+((-534183316)*z.joint+((-11116854)*z.sr+((-302142515)*z.x10+((-584000568)*z.x14+((-201470338)*z.x15+((-1412760946)*z.x17+(525454203*z.x18+((-1535274473)*z.x19+((-239193332)*z.x27+((-2542539316)*z.x4+((-2030345888)*z.x5+(2422581174*z.x6+(239193332*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx7 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F788 z:=by
 have h:=pay ⟨2353081449,1076425475,-1210371682,564016062,424499012,-988514474,-567149259,95233252,145784044,540642560,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDd2⟩⟩
 change 594699048976384+((-291568088)*z.cr+(4239360790*z.db+(3068757802*z.dt+(1977030148*z.du+((-1081285120)*z.joint+((-564016062)*z.x10+((-1134298518)*z.x14+(1128030924*z.x15+((-848998024)*z.x17+(567149209*z.x18+((-3672209081)*z.x19+(190466504*z.x27+((-4706162898)*z.x4+((-2152850950)*z.x5+(2420743364*z.x6+((-190466504)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx8 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F789 z:=by
 have h:=pay ⟨1635884991,1106800508,-1243534802,400281737,635087849,-403432423,-199862855,-117403056,235924632,0,0,5000000000,-381407727,113243844,24574548,0,18873971⟩ ⟨by decide,by decide,by decide,uDNU⟩
 change 609507954562304+((-471849264)*z.cr+(3271028356*z.db+((-15457683892)*z.dt+(1835933060*z.du+((-37747942)*z.sr+((-400281737)*z.x10+((-399725710)*z.x14+((-463310852)*z.x15+((-1270175698)*z.x17+(468026738*z.x18+((-811580732)*z.x19+((-234806112)*z.x27+((-3271769982)*z.x4+((-2213601016)*z.x5+(2487069604*z.x6+(234806112*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAx9 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F790 z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=128) (by decide))⟩⟩
 change 612841701769216+((-279588895)*z.cr+(4457199718*z.db+((-96149926082)*z.dt+(2076818409*z.du+((-595568220)*z.x10+((-1189244869)*z.x14+(832410462*z.x15+((-885681969)*z.x17+(584451391*z.x18+((-3134954284)*z.x19+(144473643*z.x27+((-3807284291)*z.x4+((-1098177978)*z.x5+(4153636319*z.x6+((-144473643)*z.x8)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyA (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F790 z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=2048) (by decide))⟩⟩
 change 612841701769216+((-279588895)*z.cr+(4457199718*z.db+((-96149926082)*z.dt+(2076818409*z.du+((-595568220)*z.x10+((-1189244869)*z.x14+(832410462*z.x15+((-885681969)*z.x17+(584451391*z.x18+((-3134954284)*z.x19+(144473643*z.x27+((-3807284291)*z.x4+((-1098177978)*z.x5+(4153636319*z.x6+((-144473643)*z.x8)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyB (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F790 z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=256) (by decide))⟩⟩
 change 612841701769216+((-279588895)*z.cr+(4457199718*z.db+((-96149926082)*z.dt+(2076818409*z.du+((-595568220)*z.x10+((-1189244869)*z.x14+(832410462*z.x15+((-885681969)*z.x17+(584451391*z.x18+((-3134954284)*z.x19+(144473643*z.x27+((-3807284291)*z.x4+((-1098177978)*z.x5+(4153636319*z.x6+((-144473643)*z.x8)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyC (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F790 z:=by
 have h:=pay ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uAXH (P:=512) (by decide))⟩⟩
 change 612841701769216+((-279588895)*z.cr+(4457199718*z.db+((-96149926082)*z.dt+(2076818409*z.du+((-595568220)*z.x10+((-1189244869)*z.x14+(832410462*z.x15+((-885681969)*z.x17+(584451391*z.x18+((-3134954284)*z.x19+(144473643*z.x27+((-3807284291)*z.x4+((-1098177978)*z.x5+(4153636319*z.x6+((-144473643)*z.x8)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyD (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F791 z:=by
 have h:=pay ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩ ⟨by decide,by decide,by decide,uDNk⟩
 change 628191577014016+((-124638544)*z.cr+(3792219470*z.db+((-15747259362)*z.dt+(1896109754*z.du+((-34642184)*z.sr+((-439809118)*z.x10+((-786230934)*z.x14+((-689177852)*z.x15+((-1246752064)*z.x17+(576682381*z.x18+((-445078741)*z.x19+((-230260546)*z.x27+((-3040539292)*z.x4+((-2172929734)*z.x5+(2553885590*z.x6+(230260546*z.x8+((-51963276)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLi (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F792 z:=by
 have h:=pay ⟨3275035500,2773539577,-2668628273,1064955168,1119008856,-546596060,-739983691,0,128019346,5000,0,6000,-503663631,100,11174093,51152140,50919473⟩ ⟨by decide,by decide,by decide,uCgU⟩
 change 652029724727712+((-128019346)*z.cr+(3988902883*z.db+(4746941213*z.dt+(2183964024*z.du+((-5000)*z.joint+((-50919473)*z.sr+((-532477584)*z.x10+((-739983691)*z.x14+((-572412796)*z.x15+((-1119008856)*z.x17+(621823611*z.x18+((-596006875)*z.x19+((-3275035500)*z.x4+((-2773539577)*z.x5+(2668628273*z.x6+((-51152140)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLj (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F793 z:=by
 have h:=pay ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,(uAH3 (P:=128) (by decide))⟩
 change 672594783607552+((-523272634)*z.cr+(3608359968*z.db+((-14908620184)*z.dt+(2066229854*z.du+((-41861812)*z.sr+((-455341077)*z.x10+((-414037776)*z.x14+((-494386262)*z.x15+((-1372957884)*z.x17+(515843567*z.x18+((-900028927)*z.x19+((-217410184)*z.x27+((-2787902144)*z.x4+((-2283640356)*z.x5+(2742775040*z.x6+(217410184*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLk (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F794 z:=by
 have h:=pay ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,(uAH3 (P:=256) (by decide))⟩
 change 672602492188160+((-523272634)*z.cr+(3608359968*z.db+((-14908620184)*z.dt+(2066229854*z.du+((-41861812)*z.sr+((-455341077)*z.x10+((-414037776)*z.x14+((-494386262)*z.x15+((-1372957884)*z.x17+(515843567*z.x18+((-900028927)*z.x19+((-217410184)*z.x27+((-2787902144)*z.x4+((-2283640356)*z.x5+(2742775040*z.x6+(217410184*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLl (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F795 z:=by
 have h:=pay ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,(uAH3 (P:=512) (by decide))⟩
 change 672617909349376+((-523272634)*z.cr+(3608359968*z.db+((-14908620184)*z.dt+(2066229854*z.du+((-41861812)*z.sr+((-455341077)*z.x10+((-414037776)*z.x14+((-494386262)*z.x15+((-1372957884)*z.x17+(515843567*z.x18+((-900028927)*z.x19+((-217410184)*z.x27+((-2787902144)*z.x4+((-2283640356)*z.x5+(2742775040*z.x6+(217410184*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLm (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F796 z:=by
 have h:=pay ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,(uAH3 (P:=1024) (by decide))⟩
 change 672648743671808+((-523272634)*z.cr+(3608359968*z.db+((-14908620184)*z.dt+(2066229854*z.du+((-41861812)*z.sr+((-455341077)*z.x10+((-414037776)*z.x14+((-494386262)*z.x15+((-1372957884)*z.x17+(515843567*z.x18+((-900028927)*z.x19+((-217410184)*z.x27+((-2787902144)*z.x4+((-2283640356)*z.x5+(2742775040*z.x6+(217410184*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLn (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F797 z:=by
 have h:=pay ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,(uAH3 (P:=2048) (by decide))⟩
 change 672710412316672+((-523272634)*z.cr+(3608359968*z.db+((-14908620184)*z.dt+(2066229854*z.du+((-41861812)*z.sr+((-455341077)*z.x10+((-414037776)*z.x14+((-494386262)*z.x15+((-1372957884)*z.x17+(515843567*z.x18+((-900028927)*z.x19+((-217410184)*z.x27+((-2787902144)*z.x4+((-2283640356)*z.x5+(2742775040*z.x6+(217410184*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAs (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F798 z:=by
 have h:=pay ⟨1731899392,300099584,-4801593344,1074685472,1326111200,-2400796672,-657213920,0,44119437,1548093440,0,276301824,-701898516,0,65159508,2704682,48127382⟩ ⟨by decide,by decide,by decide,uBR6⟩
 change 712583021679616+((-44119437)*z.cr+(4132696064*z.db+(4917886976*z.dt+(2400796672*z.du+((-1548093440)*z.joint+((-48127382)*z.sr+((-537342736)*z.x10+((-657213920)*z.x14+(1074685472*z.x15+((-1326111200)*z.x17+(679556218*z.x18+((-4155038362)*z.x19+((-1731899392)*z.x4+((-300099584)*z.x5+(4801593344*z.x6+((-2704682)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLo (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F799 z:=by
 have h:=pay ⟨3043779282,1552694167,-4572197481,1390858616,1034454662,-992803314,-1374491190,170018314,323669303,657364105,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDNa⟩⟩
 change 720629184593920+((-323669303)*z.cr+(5190663084*z.db+((-95489409972)*z.dt+(2425313278*z.du+((-657364105)*z.joint+((-695429308)*z.x10+((-1374491190)*z.x14+((-41651348)*z.x15+((-1034454662)*z.x17+(687245545*z.x18+((-1638397511)*z.x19+(170018314*z.x27+((-3043779282)*z.x4+((-1552694167)*z.x5+(4572197481*z.x6+((-170018314)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyE (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F800 z:=by
 have h:=pay ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩ ⟨by decide,by decide,by decide,uDNX⟩
 change 727159894004992+((-609413188)*z.cr+(3897231768*z.db+((-14456825188)*z.dt+(2258664522*z.du+((-48753056)*z.sr+((-513947569)*z.x10+((-407797862)*z.x14+((-466331848)*z.x15+((-1433643630)*z.x17+(547210748*z.x18+((-1048190682)*z.x19+((-202874246)*z.x27+((-2929920270)*z.x4+((-2522122406)*z.x5+(2956441028*z.x6+(202874246*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyF (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F801 z:=by
 have h:=pay ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBVJ⟩⟩
 change 804905810919424+((-57498643)*z.back+((-540250782)*z.cr+(5093022774*z.db+(4842262512*z.dt+(2530222014*z.du+((-3544084980)*z.joint+((-513782281)*z.x10+((-1535236198)*z.x14+(962406271*z.x15+((-1502657452)*z.x17+(767617999*z.x18+((-4195087993)*z.x19+((-3513088182)*z.x4+((-2733838471)*z.x5+(3104216793*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLp (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F802 z:=by
 have h:=pay ⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩ ⟨by decide,by decide,by decide,uCgR⟩
 change 809278880730624+((-57719568)*z.back+((-181520602)*z.cr+(3898135986*z.db+(6160809894*z.dt+(2575684116*z.du+((-10000)*z.joint+((-91934256)*z.sr+((-345170709)*z.x10+((-632110452)*z.x14+((-865298834)*z.x15+((-1885342698)*z.x17+(771778808*z.x18+((-926523838)*z.x19+((-3278084966)*z.x4+((-2819424702)*z.x5+(3157870652*z.x6+((-67657024)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyG (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F803 z:=by
 have h:=pay ⟨1615291687,1417633487,-1586429013,346573513,947435034,-1293992548,-314124744,0,87405177,5000,28971902,43328664,-459508171,3130431077,19063073,36191002,45781479⟩ ⟨by decide,by decide,by decide,uCgQ⟩
 change 811232428065792+((-57943804)*z.back+((-174810354)*z.cr+(3909413608*z.db+(6269340112*z.dt+(2588017094*z.du+((-10000)*z.joint+((-91562958)*z.sr+((-346573513)*z.x10+((-628249488)*z.x14+(693115028*z.x15+((-1894870068)*z.x17+((-2356798162)*z.x18+((-924301962)*z.x19+((-3230583374)*z.x4+((-2835266974)*z.x5+(3172858026*z.x6+((-72382004)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgB (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F804 z:=by
 have h:=pay ⟨1615002398,1131579059,-1586520287,344122791,949960865,-1294067657,-316103236,0,89797542,5000,28973267,43346964,-458369276,3122079569,18450097,37043138,45574246⟩ ⟨by decide,by decide,by decide,uBh4⟩
 change 812131074541568+((-57946534)*z.back+((-179595084)*z.cr+(3908619366*z.db+(6270662026*z.dt+(2588167312*z.du+((-10000)*z.joint+((-91148492)*z.sr+((-344122791)*z.x10+((-632206472)*z.x14+(688213584*z.x15+((-1899921730)*z.x17+((-2347607057)*z.x18+((-928741841)*z.x19+((-3230004796)*z.x4+((-2263158118)*z.x5+(3173040574*z.x6+((-74086276)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgC (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F805 z:=by
 have h:=pay ⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩ ⟨by decide,by decide,by decide,uBh6⟩
 change 833444627580928+((-59199500)*z.back+((-699069398)*z.cr+(3573950246*z.db+(6877096910*z.dt+(2657080368*z.du+((-4397252858)*z.joint+((-59461142)*z.sr+((-458434939)*z.x10+(916837878*z.x15+((-1740210490)*z.x17+(616345644*z.x18+((-4190231890)*z.x19+((-2964579904)*z.x4+((-2923981886)*z.x5+(3256785598*z.x6+((-88389776)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATy (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F806 z:=by
 have h:=pay ⟨1612758065,1132327567,-1587228403,374834672,919831687,1294650360,-285366441,0,89087572,5000,28983862,41669583,-512144064,100,60867585,0,17707771⟩ (18218297) ⟨by decide,by decide,by decide,uBh3⟩
 change 836254270816320+((-57967724)*z.back+((-178175144)*z.cr+(3909734944*z.db+(6280917596*z.dt+(2589332718*z.du+((-10000)*z.joint+((-36436594)*z.mix+((-35415542)*z.sr+((-374834672)*z.x10+((-570732882)*z.x14+((-4428964094)*z.x15+((-1839663374)*z.x17+(797510405*z.x18+(6220754409*z.x19+((-3225516130)*z.x4+((-2264655134)*z.x5+(3174456806*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgD (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F807 z:=by
 have h:=pay ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ (0) ⟨by decide,by decide,by decide,uBX1⟩
 change 842714984263680+((-55003890)*z.back+((-249863370)*z.cr+(4143518006*z.db+(6502664590*z.dt+(2702362280*z.du+((-10000)*z.joint+((-51279034)*z.sr+((-308905305)*z.x10+((-823345116)*z.x14+(617778612*z.x15+((-2084551670)*z.x17+(803675100*z.x18+((-4123783994)*z.x19+((-3452274694)*z.x4+((-2356642502)*z.x5+(3412080210*z.x6+((-105117888)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyH (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F808 z:=by
 have h:=pay ⟨2017870472,1236265091,-2322243505,640883560,697261361,-1163415306,-809773289,12581560,281417656,1972824275,27213467,23962430,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBh5⟩⟩
 change 849102544830464+((-54426934)*z.back+((-562835312)*z.cr+(5577603540*z.db+(5031706108*z.dt+(2676289842*z.du+((-3945648550)*z.joint+((-640883560)*z.x10+((-1619546578)*z.x14+(932307890*z.x15+((-1394522722)*z.x17+(809767289*z.x18+((-4068905791)*z.x19+(25163120*z.x27+((-4035740944)*z.x4+((-2472530182)*z.x5+(4644487010*z.x6+((-25163120)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLq (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F809 z:=by
 have h:=pay ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ (48656917) ⟨by decide,by decide,by decide,uBX4⟩
 change 850767617612800+((-55813552)*z.back+((-55662460)*z.cr+(3926847788*z.db+(6894541064*z.dt+(2746893698*z.du+((-10000)*z.joint+((-97313834)*z.mix+((-9580906)*z.sr+((-337863939)*z.x10+((-504226212)*z.x14+(675695878*z.x15+((-2071165820)*z.x17+(811300405*z.x18+((-4233857981)*z.x19+((-3280757892)*z.x4+((-2413845130)*z.x5+(3466196002*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F810 z:=by
 have h:=pay ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ (0) ⟨by decide,by decide,by decide,uBWq⟩
 change 856398077362176+((-50086300)*z.back+((-255566246)*z.cr+(4296874642*z.db+(6042277678*z.dt+(2753005222*z.du+((-20)*z.joint+((-49914638)*z.sr+((-342762827)*z.x10+((-858343766)*z.x14+(685511612*z.x15+((-2067479568)*z.x17+(816714851*z.x18+((-4255217643)*z.x19+((-3576452390)*z.x4+((-3547393030)*z.x5+(3331978424*z.x6+((-108630066)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyJ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F811 z:=by
 have h:=pay ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ (0) ⟨by decide,by decide,by decide,uBWv⟩
 change 857407587614720+((-50054502)*z.back+((-262059844)*z.cr+(4306052944*z.db+(6026887840*z.dt+(2751256376*z.du+((-3257645070)*z.joint+((-50752822)*z.sr+((-345922992)*z.x10+((-862950584)*z.x14+(691831944*z.x15+((-2059410392)*z.x17+(817677595*z.x18+((-4260751875)*z.x19+((-3583188224)*z.x4+((-3545146558)*z.x5+(3329853180*z.x6+((-105221734)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyK (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F812 z:=by
 have h:=pay ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ (0) ⟨by decide,by decide,by decide,uBWo⟩
 change 857889019126528+((-49950660)*z.back+((-272798768)*z.cr+(4347582068*z.db+(5976627572*z.dt+(2745544982*z.du+((-3487962892)*z.joint+((-57279334)*z.sr+((-363839649)*z.x10+((-874357788)*z.x14+(727665258*z.x15+((-2017865684)*z.x17+(818136668*z.x18+((-4291332868)*z.x19+((-3605186178)*z.x4+((-3537810014)*z.x5+(3487902872*z.x6+((-81535618)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyL (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F813 z:=by
 have h:=pay ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ (26014189) ⟨by decide,by decide,by decide,uBWt⟩
 change 858381501049344+((-50102308)*z.back+((-577584192)*z.cr+(3996198336*z.db+(6050025724*z.dt+(2753885682*z.du+((-4014929686)*z.joint+((-52028378)*z.mix+((-11970460)*z.sr+((-549333572)*z.x10+((-143645510)*z.x14+(1098653102*z.x15+((-1655218538)*z.x17+(662497803*z.x18+((-4515022545)*z.x19+((-3573061218)*z.x4+((-3548524020)*z.x5+(3333048382*z.x6+((-73718412)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgE (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F814 z:=by
 have h:=pay ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,uBXt⟩
 change 871683768189952+((-56460832)*z.back+((-839978136)*z.cr+(3753995974*z.db+(7207975174*z.dt+(2782519180*z.du+((-4855597112)*z.joint+((-69808288)*z.sr+((-485738397)*z.x10+(971444792*z.x15+((-1811042386)*z.x17+(621851840*z.x18+((-4375783810)*z.x19+((-3143599304)*z.x4+((-2459648068)*z.x5+(3390307912*z.x6+((-65250940)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgF (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F815 z:=by
 have h:=pay ⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩ (44174863) ⟨by decide,by decide,by decide,uBWp⟩
 change 872976096827904+((-51805694)*z.back+((-50272808)*z.cr+(4189713298*z.db+(6874118810*z.dt+(2847551358*z.du+((-10000)*z.joint+((-88349726)*z.mix+((-16210584)*z.sr+((-397118013)*z.x10+((-547925914)*z.x14+(794204026*z.x15+((-2053315332)*z.x17+(832521320*z.x18+((-4474244704)*z.x19+((-3668750662)*z.x4+((-3668750662)*z.x5+(3446882022*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgG (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F816 z:=by
 have h:=pay ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ (0) ⟨by decide,by decide,by decide,uBX2⟩
 change 876849527933056+((-54953054)*z.back+((-282502004)*z.cr+(4158268990*z.db+(6478059862*z.dt+(2699566288*z.du+((-10000)*z.joint+((-69821570)*z.sr+((-360745012)*z.x10+((-737212678)*z.x14+((-4677610554)*z.x15+((-1978076264)*z.x17+(836226433*z.x18+(6540918411*z.x19+((-3463043712)*z.x4+((-2353050922)*z.x5+(3408682444*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyM (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F817 z:=by
 have h:=pay ⟨1933399889,1800386943,-1691291443,448730729,948587164,-1397301894,-460499907,0,153713378,1699873056,25421791,37457009,-378947661,100,2360968,36022828,43573551⟩ ⟨by decide,by decide,by decide,uCgV⟩
 change 880224724165120+((-50843582)*z.back+((-307426756)*z.cr+(4613097058*z.db+(6415618050*z.dt+(2794635786*z.du+((-3399746112)*z.joint+((-87147102)*z.sr+((-448730729)*z.x10+((-920999814)*z.x14+(897429460*z.x15+((-1897174328)*z.x17+(839447468*z.x18+((-4531480716)*z.x19+((-3866799778)*z.x4+((-3600773886)*z.x5+(3382582886*z.x6+((-72045656)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyN (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F818 z:=by
 have h:=pay ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDB9⟩⟩
 change 881045961441280+((-52345680)*z.back+((-446479740)*z.cr+(6218291978*z.db+(5335306002*z.dt+(2967703394*z.du+((-760041308)*z.x10+((-1730505968)*z.x14+(954295274*z.x15+((-1447620778)*z.x17+(840230905*z.x18+((-4196442231)*z.x19+(7246824*z.x27+((-4738588434)*z.x4+((-3827895998)*z.x5+(3591176004*z.x6+((-7246824)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgH (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F819 z:=by
 have h:=pay ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,uBXw⟩
 change 881540205051904+((-57068678)*z.back+((-676885016)*z.cr+(3591180724*z.db+(7502171956*z.dt+(2815950632*z.du+((-601700848)*z.joint+((-37604724)*z.sr+((-342288099)*z.x10+((-90653894)*z.x14+((-693509098)*z.x15+((-2131374434)*z.x17+(836195211*z.x18+((-1580551449)*z.x19+((-3014835024)*z.x4+((-2502592290)*z.x5+(3430934724*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyO (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F820 z:=by
 have h:=pay ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ (19289154) ⟨by decide,by decide,by decide,uBh2⟩
 change 892919815533952+((-51758470)*z.back+((-397490180)*z.cr+(4374892772*z.db+(6858424400*z.dt+(2844954690*z.du+((-3314341448)*z.joint+((-38578308)*z.mix+((-13139344)*z.sr+((-610809257)*z.x10+((-308319568)*z.x14+(1221586514*z.x15+((-1623336176)*z.x17+(735816419*z.x18+((-4802325623)*z.x19+((-3672991948)*z.x4+((-3665410804)*z.x5+(3443731790*z.x6+((-90641296)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyP (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F821 z:=by
 have h:=pay ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ (15297580) ⟨by decide,by decide,by decide,uBWu⟩
 change 898918872339456+((-52564388)*z.back+((-75321052)*z.cr+(4158535916*z.db+(7241326208*z.dt+(2889279472*z.du+((-5778504944)*z.joint+((-30595160)*z.mix+((-57832526)*z.sr+((-359080969)*z.x10+((-551094506)*z.x14+(718129938*z.x15+((-2171117534)*z.x17+(857219675*z.x18+((-4464597085)*z.x19+((-3508031038)*z.x4+((-3722352322)*z.x5+(3497591164*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyQ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F822 z:=by
 have h:=pay ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ (25812724) ⟨by decide,by decide,by decide,uBWs⟩
 change 899293194301440+((-52628028)*z.back+((-568712038)*z.cr+(4141391906*z.db+(7272128234*z.dt+(2892779702*z.du+((-2323822352)*z.joint+((-51625448)*z.mix+((-10295934)*z.sr+((-562530500)*z.x10+((-123551204)*z.x14+(1125029000*z.x15+((-1767718702)*z.x17+((-2631020985)*z.x18+((-1386755717)*z.x19+((-3494549586)*z.x4+((-3726848526)*z.x5+(3501844738*z.x6+((-91436532)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F823 z:=by
 have h:=pay ⟨4158180365,3708783597,-3483441227,910822056,1967393006,-1552339566,-753687323,0,205291602,721773751,52364543,415283167,-993347641,10,119172177,0,57406570⟩ (0) ⟨by decide,by decide,by decide,uB7z⟩
 change 915951373960464+((-52364543)*z.back+((-205291602)*z.cr+(4542724441*z.db+(6139569473*z.dt+(2878215062*z.du+((-721773751)*z.joint+((-57406570)*z.sr+((-455411028)*z.x10+((-753687323)*z.x14+((-415053440)*z.x15+((-1967393006)*z.x17+(873517477*z.x18+((-2010803603)*z.x19+((-4158180365)*z.x4+((-3708783597)*z.x5+(3483441227*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uATz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F824 z:=by
 have h:=pay ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ (22450579) ⟨by decide,by decide,by decide,uDyk⟩
 change 1008298718719136+((-157869042)*z.cr+(5856740848*z.db+(7587294352*z.dt+(3361008800*z.du+((-2947171680)*z.joint+((-22450579)*z.mix+((-29457446)*z.sr+((-900454110)*z.x10+((-694823828)*z.x14+(1800908220*z.x15+((-1560100580)*z.x17+(894233649*z.x18+((-6056150669)*z.x19+((-2495732048)*z.x4+((-2495732048)*z.x5+(6722017600*z.x6+((-68781715)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyR (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F825 z:=by
 have h:=pay ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBXu⟩⟩
 change 1042223808380928+((-55184422)*z.back+((-636144726)*z.cr+(6768502210*z.db+(6590192142*z.dt+(3339679588*z.du+((-5062261458)*z.joint+((-720463233)*z.x10+((-1987896156)*z.x14+(1440894464*z.x15+((-1898753122)*z.x17+(993942078*z.x18+((-5774484128)*z.x19+(67101218*z.x27+((-3428825020)*z.x4+((-3167097218)*z.x5+(6679289172*z.x6+((-67101218)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyS (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F826 z:=by
 have h:=pay ⟨5364728585,4681786279,-4504698101,1631768072,2054794349,-1247173705,-681693506,81080829,638515140,5000,0,6000,-1418915692,100,88682448,0,35473063⟩ ⟨by decide,by decide,by decide,uCg2⟩
 change 1101327033039360+((-638515140)*z.cr+(6000023999*z.db+(8746213685*z.dt+(3686562421*z.du+((-5000)*z.joint+((-35473063)*z.sr+((-815884036)*z.x10+((-681693506)*z.x14+((-807620644)*z.x15+((-2054794349)*z.x17+(1050304549*z.x18+((-1489857610)*z.x19+(81080829*z.x27+((-5364728585)*z.x4+((-4681786279)*z.x5+(4504698101*z.x6+((-81080829)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem u4b (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F827 z:=by
 have h:=pay ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩ ⟨by decide,by decide,by decide,uCgS⟩
 change 1244996177779008+((-81033752)*z.cr+(7165537734*z.db+(9572407626*z.dt+(4184492340*z.du+((-2652741412)*z.joint+((-86626068)*z.sr+((-916938091)*z.x10+((-1147169212)*z.x14+(1833844182*z.x15+((-2350616158)*z.x17+(1187317362*z.x18+((-7205621884)*z.x19+((-6084099636)*z.x4+((-5314122306)*z.x5+(5113110978*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyT (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F828 z:=by
 have h:=pay ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ (0) ⟨by decide,by decide,by decide,uCgr⟩
 change 2010665600073856+((-134983922)*z.back+((-681465328)*z.cr+(10160834476*z.db+(15147090624*z.dt+(6398296630*z.du+((-6066596250)*z.joint+((-141356074)*z.sr+((-847840659)*z.x10+((-2066856528)*z.x14+(1695649318*z.x15+((-4702615312)*z.x17+(1917519997*z.x18+((-10011433945)*z.x19+(25574266*z.x27+((-8232689570)*z.x4+((-7185236874)*z.x5+(7832697130*z.x6+((-25574266)*z.x8+((-163378588)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyU (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F829 z:=by
 have h:=pay ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩ ⟨by decide,by decide,by decide,(uBAu (P:=64) (by decide))⟩
 change 2012359267167296+((-52339180)*z.back+((-2304739433)*z.cr+(10171790293*z.db+(16785605739*z.dt+(6739349108*z.du+((-120)*z.joint+((-184379155)*z.sr+((-1537290463)*z.x10+((-357860259)*z.x14+((-533301819)*z.x15+((-3664768182)*z.x17+(1365986974*z.x18+((-3964151518)*z.x19+(495001128*z.x27+((-7169639453)*z.x4+((-3000)*z.x5+(13478694416*z.x6+((-495001128)*z.x8))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgJ (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F830 z:=by
 have h:=pay ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩ ⟨by decide,by decide,by decide,(uBAu (P:=2048) (by decide))⟩
 change 2012713759115264+((-52339180)*z.back+((-2304739433)*z.cr+(10171790293*z.db+(16785605739*z.dt+(6739349108*z.du+((-120)*z.joint+((-184379155)*z.sr+((-1537290463)*z.x10+((-357860259)*z.x14+((-533301819)*z.x15+((-3664768182)*z.x17+(1365986974*z.x18+((-3964151518)*z.x19+(495001128*z.x27+((-7169639453)*z.x4+((-3000)*z.x5+(13478694416*z.x6+((-495001128)*z.x8))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyV (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F831 z:=by
 have h:=pay ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,(uAjn (P:=256) (by decide))⟩
 change 2141091458987008+((-131174520)*z.cr+(12296476910*z.db+(16458014410*z.dt+(7188623030*z.du+((-4593030528)*z.joint+((-146306444)*z.sr+((-1579597192)*z.x10+((-1948659496)*z.x14+(3159193584*z.x15+((-4029428646)*z.x17+(2041853979*z.x18+((-12389669793)*z.x19+((-10124562094)*z.x4+((-9061500858)*z.x5+(8896316606*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyW (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F832 z:=by
 have h:=pay ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,(uAjn (P:=512) (by decide))⟩
 change 2141143829604352+((-131174520)*z.cr+(12296476910*z.db+(16458014410*z.dt+(7188623030*z.du+((-4593030528)*z.joint+((-146306444)*z.sr+((-1579597192)*z.x10+((-1948659496)*z.x14+(3159193584*z.x15+((-4029428646)*z.x17+(2041853979*z.x18+((-12389669793)*z.x19+((-10124562094)*z.x4+((-9061500858)*z.x5+(8896316606*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAt (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F833 z:=by
 have h:=pay ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,(uAjn (P:=2048) (by decide))⟩
 change 2141458053308416+((-131174520)*z.cr+(12296476910*z.db+(16458014410*z.dt+(7188623030*z.du+((-4593030528)*z.joint+((-146306444)*z.sr+((-1579597192)*z.x10+((-1948659496)*z.x14+(3159193584*z.x15+((-4029428646)*z.x17+(2041853979*z.x18+((-12389669793)*z.x19+((-10124562094)*z.x4+((-9061500858)*z.x5+(8896316606*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT0 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F834 z:=by
 have h:=pay ⟨5000003000,4415238867,-4173774655,1772579655,1676839366,-3449403021,-502399959,0,657929541,2483575175,0,587221704,-1565568141,339949090,137976121,8603078,15331994⟩ (56658165) ⟨by decide,by decide,by decide,uCgq⟩
 change 2168426133661472+((-1315859082)*z.cr+(11448797270*z.db+(13797668082*z.dt+(6898838042*z.du+((-4967150350)*z.joint+((-113316330)*z.mix+((-30663988)*z.sr+((-1772579655)*z.x10+((-1004799918)*z.x14+(3545127310*z.x15+((-3353678732)*z.x17+(1728019010*z.x18+((-12171952362)*z.x19+((-10000006000)*z.x4+((-8830477734)*z.x5+(8347549310*z.x6+((-17206156)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyX (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F835 z:=by
 have h:=pay ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,(uAjm (P:=128) (by decide))⟩
 change 2201943067502080+((-1285995994)*z.cr+(12000001200*z.db+(17486041016*z.dt+(7371510754*z.du+((-240)*z.joint+((-71444222)*z.sr+((-1685645624)*z.x10+((-1257199198)*z.x14+((-1549737472)*z.x15+((-4000219506)*z.x17+(2099912147*z.x18+((-3000656709)*z.x19+((-10755048710)*z.x4+((-9376604196)*z.x5+(8989580710*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
