import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x0
import ProximityPrize.SubmissionBinaryLower.PriceRate74x10
import ProximityPrize.SubmissionBinaryLower.PriceRate74x28
import ProximityPrize.SubmissionBinaryLower.PriceRate74x3
import ProximityPrize.SubmissionBinaryLower.PriceRate74x24
import ProximityPrize.SubmissionBinaryLower.PriceRate74x19
import ProximityPrize.SubmissionBinaryLower.PriceRate74x44
import ProximityPrize.SubmissionBinaryLower.PriceRate74x41
import ProximityPrize.SubmissionBinaryLower.PriceRate74x48
import ProximityPrize.SubmissionBinaryLower.PriceRate74x5
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85BranchE32Cert2x66
import ProximityPrize.SubmissionBinaryLower.Rates85BranchF32lowi0b068
import ProximityPrize.SubmissionBinaryLower.Rates85EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.Rates85LLBill69
import ProximityPrize.SubmissionBinaryLower.Rates85LLPrice69
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s4_big_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Rates85LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG128At128x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At2048x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At256x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG25663x141hh0u0r1
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG25663x178
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG25663x478gen71s0r18
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x262tr2
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85Pay69PriceProofG25663N4
import ProximityPrize.SubmissionBinaryLower.Rates85PriceEarly65Part0N71
import ProximityPrize.SubmissionBinaryLower.Rates85PriceH70Other128
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive1x105q0N70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreEarly60Part0N71
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreGRange70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.Rates85TLongArc69
import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
theorem kq2 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):xFa z:=by
 have h:=pay ⟨93593694,84239497,-100000000,17759521,63398512,-81156030,-13517106,0,2821359,99997998,1920040,-9420984,-35298587,0,3401883,0,1825028⟩ (121897) (1135859) ⟨by decide,by decide,by decide,rate74_1279⟩
 change 51187834985216+((-2271718)*z.JB+((-3840080)*z.back+((-3840080)*z.boost+((-5642718)*z.cr+(224869320*z.db+(462078880*z.dt+(162316066*z.du+((-199995996)*z.joint+((-243794)*z.mix+((-3650056)*z.sr+((-17759521)*z.x10+((-27034212)*z.x14+(35515036*z.x15+((-126797024)*z.x17+(48815693*z.x18+((-246642789)*z.x19+((-187187388)*z.x4+((-168478994)*z.x5+(200000000*z.x6)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kq3 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):J0U z:=by
 have h:=pay ⟨65139127259904,60180629249280,-70167762608896,0xaf293a4a818,44974684268520,-57011659673600,-0xb33416c94e8,0,3794333761590,84220738755840,1326638673920,-0xc5f8dbf2680,-22397936172735,0,1153437931395,834090361810,610790645565⟩ (1246320281475) (0) ⟨by decide,by decide,by decide,kn2⟩
 change 0x1f923f3cf7c878300+((-2653277347840)*z.back+((-2653277347840)*z.boost+((-7588667523180)*z.cr+(0x93ffc9949a00*z.db+(347784627650560*z.dt+(0x67b41f722000*z.du+((-0x9932566eba00)*z.joint+((-2492640562950)*z.mix+((-1221581291130)*z.sr+((-0xaf293a4a818)*z.x10+((-24629537745360)*z.x14+(24073950810160*z.x15+((-89949368537040)*z.x17+(34712705045415*z.x18+((-0x9d2b752f83d7)*z.x19+((-0x767cc5152600)*z.x4+((-0x6d77ca0eba00)*z.x5+(0x7fa269214600*z.x6+((-1668180723620)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpF (z:Site74) (pay:_P2 .skip 128 z):xPw z:=by
 have h:=pay ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ (0) ⟨by decide,by decide,by decide,K9v⟩
 change 86136593580032+((-17771506)*z.cr+(527807232*z.db+(582045696*z.dt+(291022848*z.du+((-194779904)*z.joint+((-4123494)*z.sr+((-65975904)*z.x10+((-104832576)*z.x14+(131951808*z.x15+((-159071040)*z.x17+(82146257*z.x18+((-505120913)*z.x19+((-236784384)*z.x4+((-36377856)*z.x5+(582045696*z.x6+((-7464150)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpP (z:Site74) (pay:_P2 .skip 128 z):J0V z:=by
 have h:=pay ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ (0) ⟨by decide,by decide,by decide,Kbz⟩
 change 78043175040+((-8688)*z.cr+(452608*z.db+(588800*z.dt+(260352*z.du+((-520704)*z.joint+((-5342)*z.sr+((-58382)*z.x10+((-75492)*z.x14+(116764*z.x15+((-143588)*z.x17+(74427*z.x18+((-451543)*z.x19+((-192256)*z.x4+(520704*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kpQ (z:Site74) (pay:_P2 .skip 128 z):xPx z:=by
 have h:=pay ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ (0) ⟨by decide,by decide,by decide,Kai⟩
 change 5257664589416704+((-492551390)*z.back+((-1462099460)*z.cr+(23383045394*z.db+(40687172406*z.dt+(16617034604*z.du+((-6561211418)*z.joint+((-407019404)*z.sr+((-1196261098)*z.x10+((-4373488594)*z.x14+(2392490196*z.x15+((-14224512408)*z.x17+(5014082477*z.x18+((-24023575277)*z.x19+((-20000006000)*z.x4+((-6000)*z.x5+(19999994000*z.x6+((-477525912)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kq4 (z:Site74) (pay:_P2 .skip 128 z):xPy z:=by
 have h:=pay ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ (0) ⟨by decide,by decide,by decide,K9y⟩
 change 4201647388544+((-247563)*z.back+((-1096271)*z.cr+(21352511*z.db+(28822035*z.dt+(13607501*z.du+((-50)*z.joint+((-296353)*z.sr+((-1818050)*z.x10+((-4108910)*z.x14+(3635500*z.x15+((-9971401)*z.x17+(4006989*z.x18+((-21249390)*z.x19+((-18490982)*z.x4+((-17534051)*z.x5+(16468080*z.x6+((-366767)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kq5 (z:Site74) (pay:_P2 .skip 128 z):xPz z:=by
 have h:=pay ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ (0) ⟨by decide,by decide,by decide,K02⟩
 change 857889019126528+((-49950660)*z.back+((-272798768)*z.cr+(4347582068*z.db+(5976627572*z.dt+(2745544982*z.du+((-3487962892)*z.joint+((-57279334)*z.sr+((-363839649)*z.x10+((-874357788)*z.x14+(727665258*z.x15+((-2017865684)*z.x17+(818136668*z.x18+((-4291332868)*z.x19+((-3605186178)*z.x4+((-3537810014)*z.x5+(3487902872*z.x6+((-81535618)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kq6 (z:Site74) (pay:_P2 .skip 128 z):xPA z:=by
 have h:=pay ⟨100000000,56422283,-100000000,10427584,73103301,-83445479,-20316797,0,7561144,100000000,2638520,3918726,-30662778,55230,1178023,2135534,2214268⟩ (0) ⟨by decide,by decide,by decide,uDC5⟩
 change 53456260409088+((-5277040)*z.back+((-15122288)*z.cr+(228550532*z.db+(424021644*z.dt+(167061770*z.du+((-200000000)*z.joint+((-4428536)*z.sr+((-10427584)*z.x10+((-40633594)*z.x14+(20684356*z.x15+((-146206602)*z.x17+(50924345*z.x18+((-238499659)*z.x19+((-200000000)*z.x4+((-112844566)*z.x5+(200000000*z.x6+((-4271068)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpK (z:Site74) (pay:_P2 .aux 16 z):J0W z:=by
 have h:=pay ⟨3592193596,3592193596,-9999999700,2576237525,2886862715,-5025968972,-1015955791,0,1238394327,6896875887,0,0,-2279354613,633772968,112256041,0,27322006⟩ (105628828) ⟨by decide,by decide,by decide,kNr⟩
 change 0xc46a7fa5c8520+((-2476788654)*z.cr+(18110587112*z.db+(25594214808*z.dt+(10926200480*z.du+((-13793751774)*z.joint+((-211257656)*z.mix+((-54644012)*z.sr+((-2576237525)*z.x10+((-2031911582)*z.x14+(4278212514*z.x15+((-5773725430)*z.x17+(2661537436*z.x18+((-16991687894)*z.x19+((-7184387192)*z.x4+((-7184387192)*z.x5+(19999999400*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpG (z:Site74) (pay:_P2 .aux 16 z):J0X z:=by
 have h:=pay ⟨5000003000,4415238867,-4173774655,1772579655,1676839366,-3449403021,-502399959,0,657929541,2483575175,0,587221704,-1565568141,339949090,137976121,8603078,15331994⟩ (56658165) ⟨by decide,by decide,by decide,Kff⟩
 change 0x7b42c0d6b2720+((-1315859082)*z.cr+(11448797270*z.db+(13797668082*z.dt+(6898838042*z.du+((-4967150350)*z.joint+((-113316330)*z.mix+((-30663988)*z.sr+((-1772579655)*z.x10+((-1004799918)*z.x14+(3545127310*z.x15+((-3353678732)*z.x17+(1728019010*z.x18+((-12171952362)*z.x19+((-10000006000)*z.x4+((-8830477734)*z.x5+(8347549310*z.x6+((-17206156)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpH (z:Site74) (pay:_P2 .aux 16 z):J0Y z:=by
 have h:=pay ⟨50000003000,50000003000,-47214168786,20573774918,18453357118,-39027116036,-5818416474,0,4707940323,5000,0,50000006000,-16147732412,2652531269,1562500000,541274433,182509688⟩ (442088528) ⟨by decide,by decide,by decide,Kbs⟩
 change 0x51d498f59b7400+((-9415880646)*z.cr+(130838646856*z.db+((-18621614568)*z.dt+(78054264072*z.du+((-10000)*z.joint+((-884177056)*z.mix+((-365019376)*z.sr+((-20573774918)*z.x10+((-11636832948)*z.x14+(41147517836*z.x15+((-36906714236)*z.x17+(19313617617*z.x18+((-138515367525)*z.x19+((-100000006000)*z.x4+((-100000006000)*z.x5+(94428337572*z.x6+((-1082548866)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kq7 (z:Site74) (pay:_P2 .aux 16 z):J0Z z:=by
 have h:=pay ⟨0xe8d4a51bb8,0xe8d4a51bb8,-17563885107,64421192595,334925619210,-399346811782,46857304476,95249265285,85118135602,10,40531699149,9174875321,-308156309737,48806452047,32558869327,4145855893,4829681627⟩ (8134408674) ⟨by decide,by decide,by decide,kNQ⟩
 change 0x3cd6b1909ed69e0+((-81063398298)*z.back+((-170236271204)*z.cr+(833821399848*z.db+(2324253593308*z.dt+(798693623610*z.du+((-20)*z.joint+((-16268817348)*z.mix+((-9659363254)*z.sr+((-64421192595)*z.x10+(93714608952*z.x14+(128842385144*z.x15+((-669851238420)*z.x17+(212492553214*z.x18+((-1140028561922)*z.x19+(190498530570*z.x27+((-2000000006000)*z.x4+((-2000000006000)*z.x5+(35127770214*z.x6+((-190498530570)*z.x8+((-8291711786)*z.xr))))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpR (z:Site74) (pay:_P2 .psi 16 z):J10 z:=by
 have h:=pay ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ (259) ⟨by decide,by decide,by decide,KbA⟩
 change 45406586656+((-1988)*z.cr+(258936*z.db+(60*z.dt+(155174*z.du+((-8)*z.joint+((-518)*z.mix+((-1998)*z.sr+((-31649)*z.x10+((-40464)*z.x14+(63276*z.x15+((-91876)*z.x17+(43299*z.x18+((-261727)*z.x19+(8*z.x27+((-200008)*z.x4+((-200008)*z.x5+(187736*z.x6+((-8)*z.x8+((-8)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpL (z:Site74) (pay:_P2 .psi 16 z):J11 z:=by
 have h:=pay ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ (2999) ⟨by decide,by decide,by decide,KbB⟩
 change 81584555808+((-22714)*z.cr+(460466*z.db+(54*z.dt+(260466*z.du+((-320912)*z.joint+((-5998)*z.mix+((-1194)*z.sr+((-58072)*z.x10+((-83856)*z.x14+(116124*z.x15+((-144322)*z.x17+(77801*z.x18+((-454371)*z.x19+(8*z.x27+((-200008)*z.x4+((-200008)*z.x5+(411122*z.x6+((-8)*z.x8))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpS (z:Site74) (pay:_P2 .psi 16 z):J12 z:=by
 have h:=pay ⟨4158180365,3708783597,-3483441227,910822056,1967393006,-1552339566,-753687323,0,205291602,721773751,52364543,415283167,-993347641,10,119172177,0,57406570⟩ (0) ⟨by decide,by decide,by decide,Kfh⟩
 change 915951373960464+((-52364543)*z.back+((-205291602)*z.cr+(4542724441*z.db+(6139569473*z.dt+(2878215062*z.du+((-721773751)*z.joint+((-57406570)*z.sr+((-455411028)*z.x10+((-753687323)*z.x14+((-415053440)*z.x15+((-1967393006)*z.x17+(873517477*z.x18+((-2010803603)*z.x19+((-4158180365)*z.x4+((-3708783597)*z.x5+(3483441227*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kpM (z:Site74) (pay:_P2 .psi 16 z):J13 z:=by
 have h:=pay ⟨1261226765088,1261226765088,-1186755644160,415232635932,567549738372,-982782374304,-260005554148,69611097696,10368723011,0,0,0,-286442990784,0,39413336409,0,0⟩ (21464940858) ⟨by decide,by decide,by decide,kNZ⟩
 change 0x3f9d78b789c9590+((-10368723011)*z.cr+(1658020564384*z.db+(2273108932832*z.dt+(982782374304*z.du+((-21464940858)*z.mix+((-207616317966)*z.x10+((-260005554148)*z.x14+(415232635932*z.x15+((-567549738372)*z.x17+(273224272466*z.x18+((-1671239282702)*z.x19+(69611097696*z.x27+((-1261226765088)*z.x4+((-1261226765088)*z.x5+(1186755644160*z.x6+((-69611097696)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kpN (z:Site74) (pay:_P2 .psi 16 z):J14 z:=by
 have h:=pay ⟨56211552,56211552,-53220640,17961592,26022408,-43984000,-11477896,0,558562,0,0,6113776,-13059273,0,1756611,0,565255⟩ (157589) ⟨by decide,by decide,by decide,kNt⟩
 change 25729142732896+((-1117124)*z.cr+(146846976*z.db+(180569920*z.dt+(87968000*z.du+((-315178)*z.mix+((-1130510)*z.sr+((-17961592)*z.x10+((-22955792)*z.x14+(35923184*z.x15+((-52044816)*z.x17+(24537169*z.x18+((-148428353)*z.x19+((-112423104)*z.x4+((-112423104)*z.x5+(106441280*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpT (z:Site74) (pay:_P2 .psi 16 z):J15 z:=by
 have h:=pay ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ (2694) ⟨by decide,by decide,by decide,Kbt⟩
 change 80780298016+((-22204)*z.cr+(458054*z.db+(58*z.dt+(258054*z.du+((-316086)*z.joint+((-5388)*z.mix+((-1220)*z.sr+((-58625)*z.x10+((-82750)*z.x14+(117228*z.x15+((-140804)*z.x17+(77034*z.x18+((-452294)*z.x19+(8*z.x27+((-200008)*z.x4+((-329252)*z.x5+(516072*z.x6+((-8)*z.x8+((-998)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kqk (z:Site74) (pay:_P2 .psi 16 z):J16 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,56124998,61313687,-68420758,-43351907,18899899,10223525,85859443,0,-37264742,-24835617,300222,2399255,288100,1917255⟩ (19207) ⟨by decide,by decide,by decide,rate74_1001⟩
 change 35749938970992+((-10223525)*z.cr+(216915590*z.db+(327368634*z.dt+(117438685*z.du+((-85859443)*z.joint+((-19207)*z.mix+((-1917255)*z.sr+((-28062499)*z.x10+((-43351907)*z.x14+(7107071*z.x15+((-61313687)*z.x17+(33943651*z.x18+((-109471480)*z.x19+(18899899*z.x27+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6+((-18899899)*z.x8+((-288100)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kpO (z:Site74) (pay:_P2 .skip 16 z):xPB z:=by
 have h:=pay ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ (0) ⟨by decide,by decide,by decide,kNs⟩
 change 277872640+((-110)*z.cr+(1696*z.db+(1888*z.dt+(896*z.du+((-992)*z.joint+((-216)*z.x10+((-368)*z.x14+(432*z.x15+((-464)*z.x17+(265*z.x18+((-1593)*z.x19+((-800)*z.x4+((-800)*z.x5+(1792*z.x6+((-54)*z.xr)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpI (z:Site74) (pay:_P2 .skip 16 z):xPC z:=by
 have h:=pay ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ (0) ⟨by decide,by decide,by decide,KbC⟩
 change 45312157408+((-6438)*z.cr+(269508*z.db+(52*z.dt+(154706*z.du+((-8)*z.joint+((-1486)*z.sr+((-31592)*z.x10+((-51618)*z.x14+(63164*z.x15+((-91522)*z.x17+(43209*z.x18+((-261059)*z.x19+(2714*z.x27+((-200008)*z.x4+((-200008)*z.x5+(187478*z.x6+((-2714)*z.x8+((-3590)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kq8 (z:Site74) (pay:_P2 .skip 16 z):xPD z:=by
 have h:=pay ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ (0) ⟨by decide,by decide,by decide,kWk⟩
 change 77303120000+((-1728)*z.back+((-32492)*z.cr+(445288*z.db+(535864*z.dt+(245288*z.du+((-8)*z.joint+((-3832)*z.sr+((-52009)*z.x10+((-95982)*z.x14+((-186550)*z.x15+((-141270)*z.x17+(73718*z.x18+(158112*z.x19+(5168*z.x27+((-200008)*z.x4+((-200008)*z.x5+(490540*z.x6+((-5168)*z.x8+((-5652)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpU (z:Site74) (pay:_P2 .skip 16 z):J17 z:=by
 have h:=pay ⟨29009684881,9504843941,-18409402256,5148463509,6732603666,-9398949219,-4356385431,0,1386122637,11775164454,0,50000006000,-2772239274,100,99008760,198017520,198017520⟩ (0) ⟨by decide,by decide,by decide,KbD⟩
 change 7474907946950400+((-2772245274)*z.cr+(42771832230*z.db+((-147723318830)*z.dt+(23762134350*z.du+((-23550328908)*z.joint+((-396035040)*z.sr+((-5148463509)*z.x10+((-8712770862)*z.x14+(5332691106*z.x15+((-13465207332)*z.x17+(7128624605*z.x18+((-31259214149)*z.x19+((-58019369762)*z.x4+((-19009687882)*z.x5+(36818804512*z.x6+((-396035040)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kq9 (z:Site74) (pay:_P2 .skip 16 z):xPE z:=by
 have h:=pay ⟨100000000,100000000,-100000000,43116675,67798553,-89084773,-38357980,-789825,11974039,100000000,651848,2422749,-28185715,0,1809718,209277,2372981⟩ (0) ⟨by decide,by decide,by decide,rate74_1398⟩
 change 69776179439296+((-1303696)*z.back+((-23948078)*z.cr+(384779766*z.db+(489691762*z.dt+(220250806*z.du+((-200000000)*z.joint+((-4745962)*z.sr+((-43116675)*z.x10+((-76715960)*z.x14+(42572440*z.x15+((-135597106)*z.x17+(66543695*z.x18+((-287285681)*z.x19+((-1579650)*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+(1579650*z.x8+((-418554)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kqa (z:Site74) (pay:_P2 .skip 16 z):xPF z:=by
 have h:=pay ⟨100000000,100000000,-87284435,20540448,51583919,-34908307,-22473345,0,6852195,0,1312203,13937816,-21078494,0,1766442,0,1578877⟩ (0) ⟨by decide,by decide,by decide,uDDv⟩
 change 45667469657408+((-2624406)*z.back+((-13704390)*z.cr+(230276320*z.db+(290967352*z.dt+(144248734*z.du+((-3157754)*z.sr+((-20540448)*z.x10+((-44946690)*z.x14+((-33351224)*z.x15+((-103167838)*z.x17+(43551839*z.x18+((-80017229)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(174568870*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kql (z:Site74) (pay:_P2 .skip 16 z):xPG z:=by
 have h:=pay ⟨100004,100004,-93671,25299,52280,-77568,-25783,0,8360,55147,1811,20544,-21221,4,1532,3,1676⟩ (0) ⟨by decide,by decide,by decide,kWi⟩
 change 49287315328+((-3622)*z.back+((-16720)*z.cr+(257322*z.db+(281134*z.dt+(155158*z.du+((-110294)*z.joint+((-3352)*z.sr+((-25299)*z.x10+((-51566)*z.x14+(50576*z.x15+((-104560)*z.x17+(47000*z.x18+((-252712)*z.x19+((-200008)*z.x4+((-200008)*z.x5+(187342*z.x6+((-6)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpC (z:Site74) (pay:_P1 .g 2048 z):J18 z:=by
 have h:=pay ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,(KbM (P:=2048) (by decide))⟩
 change 0x79ba50e91a000+((-131174520)*z.cr+(12296476910*z.db+(16458014410*z.dt+(7188623030*z.du+((-4593030528)*z.joint+((-146306444)*z.sr+((-1579597192)*z.x10+((-1948659496)*z.x14+(3159193584*z.x15+((-4029428646)*z.x17+(2041853979*z.x18+((-12389669793)*z.x19+((-10124562094)*z.x4+((-9061500858)*z.x5+(8896316606*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpu (z:Site74) (pay:_P1 .g 2048 z):J19 z:=by
 have h:=pay ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,(k_D (P:=2048) (by decide))⟩
 change 7444438714720256+((-485465306)*z.cr+(42940687698*z.db+(57059314702*z.dt+(25000000800*z.du+((-32823725640)*z.joint+((-507813780)*z.sr+((-5541254825)*z.x10+((-6858177248)*z.x14+(11082508850*z.x15+((-13917491150)*z.x17+(7098218461*z.x18+((-43180727311)*z.x19+((-43750006000)*z.x4+((-11875006000)*z.x5+(49999994000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpV (z:Site74) (pay:_P1 .g 2048 z):J1a z:=by
 have h:=pay ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,(kYN (P:=2048) (by decide))⟩
 change 0x2bc9ba3aec9800+((-2155979515)*z.back+((-1767988613)*z.cr+(37274510100*z.db+(105742415778*z.dt+(37274509900*z.du+((-120)*z.joint+((-1068955042)*z.sr+(1362745150*z.x10+((-2725490500)*z.x14+((-2725490700)*z.x15+((-40000000200)*z.x17+(11750563058*z.x18+((-46299581858)*z.x19+((-29479599510)*z.x4+((-3000)*z.x5+(39999997000*z.x6+((-1201708367)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kqm (z:Site74) (pay:_P2 .aux 2048 z):J1b z:=by
 have h:=pay ⟨100000000,95826,-100000000,26620503,23475323,-48083478,-8237241,47913,100000000,100000000,0,100000000,-19821861,100000000,1261262,0,229521⟩ (924608) ⟨by decide,by decide,by decide,rate74_1373⟩
 change 29427267067904+((-200000000)*z.cr+(169907140*z.db+((-169140532)*z.dt+(100191652*z.du+((-200000000)*z.joint+((-1849216)*z.mix+((-459042)*z.sr+((-26620503)*z.x10+((-16474482)*z.x14+(49216310*z.x15+((-46950646)*z.x17+((-71940898)*z.x18+((-73442368)*z.x19+(95826*z.x27+((-200000000)*z.x4+((-191652)*z.x5+(200000000*z.x6+((-95826)*z.x8))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kqb (z:Site74) (pay:_P2 .aux 2048 z):J1c z:=by
 have h:=pay ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ (25812724) ⟨by decide,by decide,by decide,KbH⟩
 change 899293194301440+((-52628028)*z.back+((-568712038)*z.cr+(4141391906*z.db+(7272128234*z.dt+(2892779702*z.du+((-2323822352)*z.joint+((-51625448)*z.mix+((-10295934)*z.sr+((-562530500)*z.x10+((-123551204)*z.x14+(1125029000*z.x15+((-1767718702)*z.x17+((-2631020985)*z.x18+((-1386755717)*z.x19+((-3494549586)*z.x4+((-3726848526)*z.x5+(3501844738*z.x6+((-91436532)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpJ (z:Site74) (pay:_P1 .g 2048 z):J1d z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(K60 (P:=2048) (by decide))⟩
 change 7321165287424+((-450468)*z.cr+(42035760*z.db+((-19943751256)*z.dt+(24571126*z.du+((-32326446)*z.joint+((-500408)*z.sr+((-5404605)*z.x10+((-6655424)*z.x14+(10808008*z.x15+((-13761916)*z.x17+(6980619*z.x18+((-42358551)*z.x19+((-62408762)*z.x4+((-31204632)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpW (z:Site74) (pay:_P2 .psi 2048 z):J1e z:=by
 have h:=pay ⟨100000000,84014027,-100000000,-6006506,100000000,-93803881,-6101312,0,100000000,100000000,4566200,22985189,-52781511,100000000,5351264,0,1127178⟩ (3665869) ⟨by decide,by decide,by decide,rate74_1367⟩
 change 61765033787392+((-9132400)*z.back+((-200000000)*z.cr+(188176600*z.db+(471830596*z.dt+(187986988*z.du+((-200000000)*z.joint+((-7331738)*z.mix+((-2254356)*z.sr+(6006506*z.x10+((-12202624)*z.x14+((-12392238)*z.x15+((-200000000)*z.x17+((-41117177)*z.x18+((-134098347)*z.x19+((-200000000)*z.x4+((-168028054)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kqn (z:Site74) (pay:_P2 .psi 2048 z):J1f z:=by
 have h:=pay ⟨100000000,411908,-100000000,22848385,27254592,-50000000,-14664320,51488,100000000,100000000,0,100000000,-13391162,0,1445321,0,945101⟩ (0) ⟨by decide,by decide,by decide,rate74_1375⟩
 change 29424225128448+((-200000000)*z.cr+(175231364*z.db+((-174407548)*z.dt+(100205954*z.du+((-200000000)*z.joint+((-1890202)*z.sr+((-22848385)*z.x10+((-29328640)*z.x14+(45490816*z.x15+((-54509184)*z.x17+(28055482*z.x18+((-173546298)*z.x19+(102976*z.x27+((-200000000)*z.x4+((-823816)*z.x5+(200000000*z.x6+((-102976)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kqo (z:Site74) (pay:_P2 .psi 2048 z):J1g z:=by
 have h:=pay ⟨91461924,100000000,-100000000,-5962744,100000000,-93841518,-6060613,0,100000000,100000000,4575966,100000000,-52851343,100000000,5353573,0,1110023⟩ (3704994) ⟨by decide,by decide,by decide,rate74_1366⟩
 change 30897795704832+((-4575966)*z.back+((-100000000)*z.cr+(94135125*z.db+(82013899*z.dt+(94037256*z.du+((-100000000)*z.joint+((-3704994)*z.mix+((-1110023)*z.sr+(2981372*z.x10+((-6060613)*z.x14+((-6158482)*z.x15+((-100000000)*z.x17+((-20544022)*z.x18+((-67139014)*z.x19+((-91461924)*z.x4+((-100000000)*z.x5+(100000000*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kpX (z:Site74) (pay:_P2 .skip 2048 z):J1h z:=by
 have h:=pay ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ (0) ⟨by decide,by decide,by decide,(Kah (P:=2048) (by decide))⟩
 change 7509257862066176+((-817711642)*z.back+((-2138195444)*z.cr+(30374115800*z.db+(59217499048*z.dt+(23349452090*z.du+((-10000)*z.joint+((-637519982)*z.sr+((-834826163)*z.x10+((-5355011384)*z.x14+(1669620328*z.x15+((-21679799764)*z.x17+(7160835787*z.x18+((-32179876207)*z.x19+((-24000006000)*z.x4+((-6000)*z.x5+(23999994000*z.x6+((-705115766)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kqc (z:Site74) (pay:_P2 .skip 2048 z):J1i z:=by
 have h:=pay ⟨100000000,111873,-100000000,24351934,28780499,-53020560,-20288469,0,100000000,100000000,0,100000000,-9572579,11131324,0,1084440,771370⟩ (0) ⟨by decide,by decide,by decide,rate74_1377⟩
 change 0xe3d25c00000+((-100000000)*z.cr+(97772836*z.db+((-85243104)*z.dt+(53132433*z.du+((-100000000)*z.joint+((-771370)*z.sr+((-12175967)*z.x10+((-20288469)*z.x14+(24240061*z.x15+((-28780499)*z.x17+(9364862*z.x18+((-86625483)*z.x19+((-100000000)*z.x4+((-111873)*z.x5+(100000000*z.x6+((-1084440)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kqd (z:Site74) (pay:_P2 .skip 2048 z):J1j z:=by
 have h:=pay ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ (0) ⟨by decide,by decide,by decide,KbG⟩
 change 440900678111232+((-25779071)*z.back+((-132817855)*z.cr+(2213447976*z.db+(3377151686*z.dt+(1416967984*z.du+((-1073355697)*z.joint+((-25964111)*z.sr+((-177112797)*z.x10+((-442254398)*z.x14+(354209594*z.x15+((-1062742390)*z.x17+((-1010562838)*z.x18+((-760598740)*z.x19+((-1860595789)*z.x4+((-1825630537)*z.x5+(1715168114*z.x6+((-55022373)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kpA (z:Site74) (pay:_P1 .g 256 z):xPI z:=by
 have h:=pay ⟨1731899392,300099584,-4801593344,1074685472,1326111200,-2400796672,-657213920,0,44119437,1548093440,0,276301824,-701898516,0,65159508,2704682,48127382⟩ ⟨by decide,by decide,by decide,K3F⟩
 change 712583021679616+((-44119437)*z.cr+(4132696064*z.db+(4917886976*z.dt+(2400796672*z.du+((-1548093440)*z.joint+((-48127382)*z.sr+((-537342736)*z.x10+((-657213920)*z.x14+(1074685472*z.x15+((-1326111200)*z.x17+(679556218*z.x18+((-4155038362)*z.x19+((-1731899392)*z.x4+((-300099584)*z.x5+(4801593344*z.x6+((-2704682)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kqp (z:Site74) (pay:_P2 .aux 256 z):J1k z:=by
 have h:=pay ⟨100000000,38381,-100000000,26786289,24288376,-48963715,-7620322,52774,11196822,100000000,0,100000000,-21372650,6091262,1236190,4738,259661⟩ (976829) ⟨by decide,by decide,by decide,rate74_1456⟩
 change 30401967537152+((-22393644)*z.cr+(170962552*z.db+((-162365232)*z.dt+(102149330*z.du+((-200000000)*z.joint+((-1953658)*z.mix+((-519322)*z.sr+((-26786289)*z.x10+((-15240644)*z.x14+(49350678*z.x15+((-48576752)*z.x17+(22901710*z.x18+((-170179818)*z.x19+(105548*z.x27+((-200000000)*z.x4+((-76762)*z.x5+(200000000*z.x6+((-105548)*z.x8+((-9476)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpY (z:Site74) (pay:_P2 .aux 256 z):J1l z:=by
 have h:=pay ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ (3834217) ⟨by decide,by decide,by decide,Kf9⟩
 change 89174145019648+((-5835646)*z.back+((-37665050)*z.cr+(418340644*z.db+(700389854*z.dt+(286871864*z.du+((-5000)*z.joint+((-3834217)*z.mix+((-1446332)*z.sr+((-57056400)*z.x10+((-17355980)*z.x14+(114096800*z.x15+((-172759064)*z.x17+(73537542*z.x18+((-474490206)*z.x19+((-358362232)*z.x4+((-250819430)*z.x5+(349537901*z.x6+((-11847343)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kqe (z:Site74) (pay:_P1 .g 256 z):J1m z:=by
 have h:=pay ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,(KbM (P:=256) (by decide))⟩
 change 0x79b4fb3d83400+((-131174520)*z.cr+(12296476910*z.db+(16458014410*z.dt+(7188623030*z.du+((-4593030528)*z.joint+((-146306444)*z.sr+((-1579597192)*z.x10+((-1948659496)*z.x14+(3159193584*z.x15+((-4029428646)*z.x17+(2041853979*z.x18+((-12389669793)*z.x19+((-10124562094)*z.x4+((-9061500858)*z.x5+(8896316606*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kqf (z:Site74) (pay:_P2 .aux 256 z):J1n z:=by
 have h:=pay ⟨1786606743,1774196680,-2628563513,549253707,827654683,-1376908285,-71724455,0,15000000020,2007585497,25050605,242496128,-746860921,15000000000,48024493,36830806,5977038⟩ (26031813) ⟨by decide,by decide,by decide,kVE⟩
 change 858373567764992+((-50101210)*z.back+((-30000000040)*z.cr+(3995773104*z.db+(6049509504*z.dt+(2753816780*z.du+((-4015170994)*z.joint+((-52063626)*z.mix+((-11954076)*z.sr+((-549253707)*z.x10+((-143448910)*z.x14+(1098507204*z.x15+((-1655309366)*z.x17+((-14181414624)*z.x18+(10329090850*z.x19+((-3573213486)*z.x4+((-3548393360)*z.x5+(5257127026*z.x6+((-73661612)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kqg (z:Site74) (pay:_P2 .aux 256 z):J1o z:=by
 have h:=pay ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ (538973603) ⟨by decide,by decide,by decide,kYP⟩
 change 0x39e5f26da57400+((-2452778718)*z.back+((-11082071710)*z.cr+(49055602374*z.db+(139940458614*z.dt+(49055586374*z.du+((-60000010000)*z.joint+((-1077947206)*z.mix+((-428854876)*z.sr+((-3222808854)*z.x10+(6445601708*z.x14+(6445585708*z.x15+((-42609968666)*z.x17+(12307433015*z.x18+((-67808573097)*z.x19+((-60000006000)*z.x4+((-6000)*z.x5+(59999994000*z.x6+((-2211407466)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpv (z:Site74) (pay:_P1 .g 256 z):xPJ z:=by
 have h:=pay ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩ ⟨by decide,by decide,by decide,K3D⟩
 change 322143966720+((-24290)*z.cr+(1850368*z.db+(2458624*z.dt+(1077248*z.du+((-2154496)*z.joint+((-21707)*z.sr+((-239896)*z.x10+((-293328)*z.x14+(479792*z.x15+((-597456)*z.x17+(307213*z.x18+((-1864253)*z.x19+((-773120)*z.x4+((-773120)*z.x5+(2154496*z.x6+((-1349)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kpp (z:Site74) (pay:_P1 .g 256 z):xPK z:=by
 have h:=pay ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩ ⟨by decide,by decide,by decide,K3E⟩
 change 646996444160+((-49390)*z.cr+(3710464*z.db+(4946432*z.dt+(2164224*z.du+((-2782208)*z.joint+((-43741)*z.sr+((-476748)*z.x10+((-592744)*z.x14+(953496*z.x15+((-1210728)*z.x17+(617009*z.x18+((-3734729)*z.x19+((-1546240)*z.x4+((-1546240)*z.x5+(4328448*z.x6+((-1207)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kpD (z:Site74) (pay:_P1 .g 256 z):J1p z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(K7w (P:=256) (by decide))⟩
 change 93060366758912+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kqh (z:Site74) (pay:_P2 .aux 256 z):J1q z:=by
 have h:=pay ⟨100000000,100000000,6850737,34206194,41801720,-76001975,-6282206,0,100000000,100000000,609550,2438201,-38081340,9214523,2381408,676752,403511⟩ (1529815) ⟨by decide,by decide,by decide,uDDR⟩
 change 46519768891392+((-1219100)*z.back+((-200000000)*z.cr+(232992628*z.db+(365317880*z.dt+(152015828*z.du+((-200000000)*z.joint+((-3059630)*z.mix+((-807022)*z.sr+((-34206194)*z.x10+((-12564412)*z.x14+(68400510*z.x15+((-83603440)*z.x17+(35149023*z.x18+((-255553483)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+((-13701474)*z.x6+((-1353504)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpZ (z:Site74) (pay:_P2 .aux 256 z):J1r z:=by
 have h:=pay ⟨100000000,65586253,-100000000,25338800,24740625,-34792541,-6191317,0,11365501,0,0,100000000,-22371119,5871113,1335907,0,270534⟩ (975682) ⟨by decide,by decide,by decide,uDDV⟩
 change 29950568875520+((-22731002)*z.cr+(163219084*z.db+((-162583684)*z.dt+(100158850*z.du+((-1951364)*z.mix+((-541068)*z.sr+((-25338800)*z.x10+((-12382634)*z.x14+(20103832*z.x15+((-49481250)*z.x17+(22691323*z.x18+((-112380237)*z.x19+((-200000000)*z.x4+((-131172506)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kq0 (z:Site74) (pay:_P2 .aux 256 z):J1s z:=by
 have h:=pay ⟨100000000,64021685,-100000000,25813805,24739115,-50533173,-6529649,0,11593611,72559786,0,100000000,-22355542,6106611,1349440,0,253741⟩ (998021) ⟨by decide,by decide,by decide,rate74_1451⟩
 change 30289008951296+((-23187222)*z.cr+(165792748*z.db+((-161369388)*z.dt+(101105840*z.du+((-145119572)*z.joint+((-1996042)*z.mix+((-507482)*z.sr+((-25813805)*z.x10+((-13059298)*z.x14+(51588116*z.x15+((-49478230)*z.x17+(22778580*z.x18+((-175433042)*z.x19+((-200000000)*z.x4+((-128043370)*z.x5+(200000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kqi (z:Site74) (pay:_P2 .aux 256 z):J1t z:=by
 have h:=pay ⟨100000000,63898815,-100000000,25786847,24669049,-50439614,-6477383,407,100000000,99983718,0,100000000,-22380783,6038298,1348107,0,264563⟩ (990101) ⟨by decide,by decide,by decide,rate74_1452⟩
 change 30260670502400+((-200000000)*z.cr+(165440252*z.db+((-161793084)*z.dt+(100911792*z.du+((-199967436)*z.joint+((-1980202)*z.mix+((-529126)*z.sr+((-25786847)*z.x10+((-12954766)*z.x14+(51541130*z.x15+((-49338098)*z.x17+(22819868*z.x18+((-175240226)*z.x19+(814*z.x27+((-200000000)*z.x4+((-127797630)*z.x5+(200000000*z.x6+((-814)*z.x8))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kpB (z:Site74) (pay:_P1 .g 256 z):xPL z:=by
 have h:=pay ⟨149575262208,149575262208,-419873515520,92387985840,117548771920,-209936757760,-57187276368,0,4073727925,144985747456,0,0,-62133052084,0,5909514496,117893546,4237923718⟩ ⟨by decide,by decide,by decide,K3G⟩
 change 0xde41be04290000+((-4073727925)*z.cr+(359512019968*z.db+(480235011072*z.dt+(209936757760*z.du+((-144985747456)*z.joint+((-4237923718)*z.sr+((-46193992920)*z.x10+((-57187276368)*z.x14+(92387985840*z.x15+((-117548771920)*z.x17+(59660164226*z.x18+((-361984907826)*z.x19+((-149575262208)*z.x4+((-149575262208)*z.x5+(419873515520*z.x6+((-117893546)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kpE (z:Site74) (pay:_P2 .psi 256 z):xPM z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ (1003477568) ⟨by decide,by decide,by decide,KbQ⟩
 change 8673110887996928+((-1296757304)*z.back+((-919057829)*z.cr+(26196643579*z.db+(74769441691*z.dt+(26196635579*z.du+((-30000005000)*z.joint+((-1003477568)*z.mix+((-334531139)*z.sr+(787378342*z.x10+((-1574764684)*z.x14+((-1574772684)*z.x15+((-27771392263)*z.x17+(8270960772*z.x18+((-32892807667)*z.x19+((-30000003000)*z.x4+((-30000003000)*z.x5+(29999997000*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kqj (z:Site74) (pay:_P2 .psi 256 z):xPN z:=by
 have h:=pay ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ (638343778) ⟨by decide,by decide,by decide,kWW⟩
 change 9392640366337024+((-723783530)*z.back+((-60000000000)*z.cr+(42125225306*z.db+(75742399494*z.dt+(30000000800*z.du+((-60000000240)*z.joint+((-1276687556)*z.mix+((-3402571963)*z.x10+((-5320080580)*z.x14+(6805143126*z.x15+((-23194856874)*z.x17+((-21042781291)*z.x18+((-15762361835)*z.x19+((-32527498326)*z.x4+((-6000)*z.x5+(59999994000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kq1 (z:Site74) (pay:_P1 .g 256 z):xPO z:=by
 have h:=pay ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,K61⟩
 change 7317835578167296+((-461057854)*z.cr+(42010887112*z.db+((-343730684832)*z.dt+(24570056570*z.du+((-16168031164)*z.joint+((-497640106)*z.sr+((-5381490481)*z.x10+((-6677849580)*z.x14+(10762948962*z.x15+((-13807075608)*z.x17+(6978644888*z.x18+((-42311618420)*z.x19+((-62407868408)*z.x4+((-31203937204)*z.x5+(49140043140*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
