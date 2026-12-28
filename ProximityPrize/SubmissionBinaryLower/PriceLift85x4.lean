import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x14
import ProximityPrize.SubmissionBinaryLower.PriceRate74x12
import ProximityPrize.SubmissionBinaryLower.PriceRate74x13
import ProximityPrize.SubmissionBinaryLower.PriceRate74x0
import ProximityPrize.SubmissionBinaryLower.PriceRate74x24
import ProximityPrize.SubmissionBinaryLower.PriceRate74x25
import ProximityPrize.SubmissionBinaryLower.PriceRate74x28
import ProximityPrize.SubmissionBinaryLower.PriceRate74x5
import ProximityPrize.SubmissionBinaryLower.PriceRate74x3
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x41
import ProximityPrize.SubmissionBinaryLower.PriceRate74x48
import ProximityPrize.SubmissionBinaryLower.PriceRate74x44
import ProximityPrize.SubmissionBinaryLower.PriceRate74x19
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.Rates85AnyGAux70
import ProximityPrize.SubmissionBinaryLower.Rates85CaseGPay64x72p1
import ProximityPrize.SubmissionBinaryLower.Rates85LLBill69
import ProximityPrize.SubmissionBinaryLower.Rates85LLPrice69
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG128At128x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalG256At1024x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG12863x201
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG12863x363
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x217tr1
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x262tr2
import ProximityPrize.SubmissionBinaryLower.Rates85LocalwideB128z
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.Rates85PriceH70Other128
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteG128y60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreGRange70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.Rates85StableF6463
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
theorem ktk (z:Site74) (pay:_P1 .f 64 z):xEA z:=by
 have h:=pay ⟨313513874,156757107,-245700146,54133908,68716764,-122850073,-22681936,0,20827349,81661753,0,150000500,-47191225,0,3119778,0,1157072⟩ ⟨by decide,by decide,by decide,K2r⟩
 change 73267719000320+((-41654698)*z.cr+(399333032*z.db+((-16529656)*z.dt+(245701344*z.du+((-163323506)*z.joint+((-2314144)*z.sr+((-54133908)*z.x10+((-45363872)*z.x14+(108266618*z.x15+((-137433528)*z.x17+(69873161*z.x18+((-423839925)*z.x19+((-627027748)*z.x4+((-313514214)*z.x5+(491400292*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktl (z:Site74) (pay:_P1 .f 64 z):xPb z:=by
 have h:=pay ⟨921810308,360905324,-526093084,201980718,233167213,-435147331,-78871641,0,65472412,50,0,150000500,-165066338,0,11187493,2920647,3718483⟩ ⟨by decide,by decide,by decide,K2p⟩
 change 0xe8a3810a9280+((-130944824)*z.cr+(1432000580*z.db+(1449180868*z.dt+(870295862*z.du+((-100)*z.joint+((-7436966)*z.sr+((-201980718)*z.x10+((-157743282)*z.x14+(403960236*z.x15+((-466334426)*z.x17+(243937979*z.x18+((-1518192877)*z.x19+((-1843620616)*z.x4+((-721810648)*z.x5+(1052186168*z.x6+((-5841294)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktJ (z:Site74) (pay:_P1 .f 64 z):xPc z:=by
 have h:=pay ⟨60307196,86002,-100000000,21689832,29634724,-51238555,-12039651,83867,6743460,100000000,379276,1720893,-16726399,0,1325063,48796,461994⟩ ⟨by decide,by decide,by decide,rate74_1429⟩
 change 0xdb7801e01c0+((-379276)*z.back+((-6743460)*z.cr+(85054039*z.db+(116802399*z.dt+(51324556*z.du+((-100000000)*z.joint+((-461994)*z.sr+((-10844916)*z.x10+((-12039651)*z.x14+(21603831*z.x15+((-29634724)*z.x17+(14383025*z.x18+((-87225411)*z.x19+(83867*z.x27+((-60307196)*z.x4+((-86002)*z.x5+(100000000*z.x6+((-83867)*z.x8+((-48796)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktm (z:Site74) (pay:_P1 .f 64 z):xPd z:=by
 have h:=pay ⟨89546786,71513801,-86016185,16077147,53678243,-69742044,-3504363,0,17195326,100000000,1669972,3430193,-38784292,0,2530948,423,961981⟩ ⟨by decide,by decide,by decide,rate74_1431⟩
 change 44343192666624+((-3339944)*z.back+((-34390652)*z.cr+(178673800*z.db+(365648548*z.dt+(139510780*z.du+((-200000000)*z.joint+((-1923962)*z.sr+((-16077147)*z.x10+((-7008726)*z.x14+(32127602*z.x15+((-107356486)*z.x17+(42288655*z.x18+((-213900345)*z.x19+((-179093572)*z.x4+((-143027602)*z.x5+(172032370*z.x6+((-846)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktK (z:Site74) (pay:_P1 .f 64 z):J0r z:=by
 have h:=pay ⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩ ⟨by decide,by decide,by decide,uBDZ⟩
 change 30617756508416+((-16904262)*z.cr+(164627252*z.db+((-164596796)*z.dt+(100007614*z.du+((-197419968)*z.joint+((-946950)*z.sr+((-22356895)*z.x10+((-19905848)*z.x14+(44706176*z.x15+((-55293824)*z.x17+(29199211*z.x18+((-173905387)*z.x19+(31145420*z.x27+((-200000000)*z.x4+((-135980488)*z.x5+(200000000*z.x6+((-31145420)*z.x8+((-7598)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktL (z:Site74) (pay:_P1 .f 64 z):J0s z:=by
 have h:=pay ⟨100000000,100000000,-99640233,34569733,44186546,-78711085,-14247538,0,13456041,100000000,157698,100000000,-31170155,0,2085906,104295,773052⟩ ⟨by decide,by decide,by decide,rate74_1425⟩
 change 47624169851136+((-315396)*z.back+((-26912082)*z.cr+(255147100*z.db+((-25096868)*z.dt+(157512558*z.du+((-200000000)*z.joint+((-1546104)*z.sr+((-34569733)*z.x10+((-28495076)*z.x14+(69049078*z.x15+((-88373092)*z.x17+(45417693*z.x18+((-271888941)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(199280466*z.x6+((-208590)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kt6 (z:Site74) (pay:_P1 .g 1024 z):J0t z:=by
 have h:=pay ⟨0x19faaaf40790d800,0,-0x48e0fc32a9905800,0x101149e59988beb0,0x145f3433bb3f6d50,-0x24707e1954c82c00,-0x9e9610e6e081950,0,0xa92e262af7553d,0x10fc1e14972b7800,0,0x53ae992a69baa00,-0xac36b19b339bed0,0,73755347806292022,0,0xbdf2ed63c630d0⟩ ⟨by decide,by decide,by decide,K9t⟩
 change 0xa56a79616e77df20d800+((-0xa92e262af7553d)*z.cr+(0x3e6b290d5c590400*z.db+(0x48e0fc32a9905800*z.dt+(0x24707e1954c82c00*z.du+((-0x10fc1e14972b7800)*z.joint+((-0xbdf2ed63c630d0)*z.sr+((-0x808a4f2ccc45f58)*z.x10+((-0x9e9610e6e081950)*z.x14+(0x101149e59988beb0*z.x15+((-0x145f3433bb3f6d50)*z.x17+(0xa56661410a0ec10*z.x18+((-0x3ed82e12fef1d6c0)*z.x19+((-0x19faaaf40790d800)*z.x4+(0x48e0fc32a9905800*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktn (z:Site74) (pay:_P2 .aux 1024 z):J0u z:=by
 have h:=pay ⟨30000003000,3000,-29999997000,4629935420,30000008000,-30000000000,4629927420,0,7047605905,5000,1731496871,2597250556,-26601014847,4210821647,2001197222,1940062516,250324856⟩ (701803591) ⟨by decide,by decide,by decide,KbR⟩
 change 0x28ee7ea17a9800+((-1731496871)*z.back+((-7047605905)*z.cr+(34629951420*z.db+(98695321148*z.dt+(34629943420*z.du+((-5000)*z.joint+((-701803591)*z.mix+((-250324856)*z.sr+((-2314967710)*z.x10+(4629927420*z.x14+((-8000)*z.x15+((-30000008000)*z.x17+(8880132890*z.x18+((-38880124890)*z.x19+((-30000003000)*z.x4+((-3000)*z.x5+(29999997000*z.x6+((-1940062516)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kt4 (z:Site74) (pay:_P1 .g 1024 z):J0v z:=by
 have h:=pay ⟨0x1d12b16f66bcb800,0x1d12b16f66bcb800,-0x51db202b8b5d7800,0x11f65f4417a29734,0x16f730d1ae0c24cc,-0x28ed9015c5aebc00,-0xb1c522b4f1a20cc,0,0xc1572fc7e34c58,0x12c7851f1ffa7800,0,0,-0xc23377d9bc5d43c,0,83740001551829165,0,0xd505aea3faf748⟩ ⟨by decide,by decide,by decide,K9u⟩
 change 0x5d0079a5d86bcdb15a00+((-0x60ab97e3f1a62c)*z.cr+(0x230020c29635ba00*z.db+(0x2edaff68f527be00*z.dt+(0x1476c80ae2d75e00*z.du+((-0x963c28f8ffd3c00)*z.joint+((-0x6a82d751fd7ba4)*z.sr+((-0x47d97d105e8a5cd)*z.x10+((-0x58e2915a78d1066)*z.x14+(0x8fb2fa20bd14b9a*z.x15+((-0xb7b9868d7061266)*z.x17+(0x5cfe26a3ab7fd42*z.x18+((-0x2341da172960a6dc)*z.x19+((-0xe8958b7b35e5c00)*z.x4+((-0xe8958b7b35e5c00)*z.x5+(0x28ed9015c5aebc00*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem kto (z:Site74) (pay:_P2 .aux 1024 z):J0w z:=by
 have h:=pay ⟨100000000,64194040,-100000000,25950321,24738695,-50664840,-6621945,0,100000000,100000000,0,100000000,-22268634,5939716,1340475,0,280666⟩ (976380) ⟨by decide,by decide,by decide,rate74_1335⟩
 change 30296713058304+((-200000000)*z.cr+(166522564*z.db+((-161010436)*z.dt+(101378032*z.du+((-200000000)*z.joint+((-1952760)*z.mix+((-561332)*z.sr+((-25950321)*z.x10+((-13243890)*z.x14+(51852290*z.x15+((-49477390)*z.x17+(22950863*z.x18+((-176132833)*z.x19+((-200000000)*z.x4+((-128388080)*z.x5+(200000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kt8 (z:Site74) (pay:_P1 .g 1024 z):J0x z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(K60 (P:=1024) (by decide))⟩
 change 7320447903744+((-450468)*z.cr+(42035760*z.db+((-19943751256)*z.dt+(24571126*z.du+((-32326446)*z.joint+((-500408)*z.sr+((-5404605)*z.x10+((-6655424)*z.x14+(10808008*z.x15+((-13761916)*z.x17+(6980619*z.x18+((-42358551)*z.x19+((-62408762)*z.x4+((-31204632)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kt7 (z:Site74) (pay:_P1 .g 1024 z):J0y z:=by
 have h:=pay ⟨0x1fc664c5018dde42d3724c000,0x1fc664c5018dde42d3724c000,-0x3d08b1958a3c9c71a1da84000,-0x2a34f285b4daab6ddd038190,0x310ada55a132e8111876a0190,-0x2e678b2d45e53d5a3aa668000,-0x2a34f285b4daab6ddd038190,0,0x222dd0919ab0e358dc975447,-0x4a4e92401295e7f4b0000,0x25b3250fb24729056a864000,0x382b170837db390c2384b000,-0x1a7f7a649bb32b3359e81cb54,0,0x2a6c8e706667949825bfab78,0x1b8f16f01e75276461791eb6,0x1310e819000dfda922f7f402⟩ ⟨by decide,by decide,by decide,km5⟩
 change 0xe920e78b54204936e3cc165cde000+((-0x25b3250fb24729056a864000)*z.back+((-0x222dd0919ab0e358dc975447)*z.cr+(0x2e678b2d45e53d5a3aa668000*z.db+(0x84313ea6cab450ed2b82a2000*z.dt+(0x2e678b2d45e53d5a3aa668000*z.du+(0x4a4e92401295e7f4b0000*z.joint+((-0x1310e819000dfda922f7f402)*z.sr+(0x151a7942da6d55b6ee81c0c8*z.x10+((-0x2a34f285b4daab6ddd038190)*z.x14+((-0x2a34f285b4daab6ddd038190)*z.x15+((-0x310ada55a132e8111876a0190)*z.x17+(0xe9164c67b806af51bdc2a672*z.x18+((-0x3a55a0cb6617fd9878b25a4e2)*z.x19+((-0x1fc664c5018dde42d3724c000)*z.x4+((-0x1fc664c5018dde42d3724c000)*z.x5+(0x3d08b1958a3c9c71a1da84000*z.x6+((-0x1b8f16f01e75276461791eb6)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktb (z:Site74) (pay:_P2 .psi 1024 z):J0z z:=by
 have h:=pay ⟨100000000,100000000,-83207646,25319935,42865594,-68175819,-16657480,0,100000000,100000000,420936,100000000,-22660849,1322,2183190,0,1555751⟩ (2288) ⟨by decide,by decide,by decide,rate74_285⟩
 change 41232727322624+((-841872)*z.back+((-200000000)*z.cr+(220325888*z.db+((-74841656)*z.dt+(136371058*z.du+((-200000000)*z.joint+((-4576)*z.mix+((-3111502)*z.sr+((-25319935)*z.x10+((-33314960)*z.x14+(50620450*z.x15+((-85731188)*z.x17+(39317007*z.x18+((-226289095)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(166415292*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktc (z:Site74) (pay:_P2 .psi 1024 z):J0A z:=by
 have h:=pay ⟨100000000,100000000,-100000000,19457205,73615054,-93062446,-16288308,0,2247100,-8734178,2038320,100000000,-39109258,1260,3806658,2818,1749607⟩ (1370758) ⟨by decide,by decide,by decide,rate74_1320⟩
 change 58096354201600+((-4076640)*z.back+((-4494200)*z.cr+(257635544*z.db+(86942528*z.dt+(186144518*z.du+(17468356*z.joint+((-2741516)*z.mix+((-3499214)*z.sr+((-19457205)*z.x10+((-32576616)*z.x14+(38894784*z.x15+((-147230108)*z.x17+(55396306*z.x18+((-280415982)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-5636)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktd (z:Site74) (pay:_P2 .psi 1024 z):J0B z:=by
 have h:=pay ⟨100000000,98521529,-89738093,-1859913,100000000,-98116022,-7756416,0,2898054,-19660152,4333876,6461090,-53310746,3105,5270994,6909,1282376⟩ (3483402) ⟨by decide,by decide,by decide,rate74_1321⟩
 change 64044355457024+((-8667752)*z.back+((-5796108)*z.cr+(208073180*z.db+(551203156*z.dt+(196280174*z.du+(39320304*z.joint+((-6966804)*z.mix+((-2564752)*z.sr+(1859913*z.x10+((-15512832)*z.x14+((-3767956)*z.x15+((-200000000)*z.x17+(61064057*z.x18+((-253528145)*z.x19+((-200000000)*z.x4+((-197043058)*z.x5+(179476186*z.x6+((-13818)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kte (z:Site74) (pay:_P2 .psi 1024 z):J0C z:=by
 have h:=pay ⟨65474239,58851699,-73525504,10676346,48785015,-59457822,-9709377,0,100000000,100000000,1470080,2193607,-25984838,395,2532694,1016,1085154⟩ (1019414) ⟨by decide,by decide,by decide,rate74_1322⟩
 change 18716642072576+((-1470080)*z.back+((-100000000)*z.cr+(79847084*z.db+(153611146*z.dt+(59461361*z.du+((-100000000)*z.joint+((-1019414)*z.mix+((-1085154)*z.sr+((-5338173)*z.x10+((-9709377)*z.x14+(10672807*z.x15+((-48785015)*z.x17+(17846910*z.x18+((-87977539)*z.x19+((-65474239)*z.x4+((-58851699)*z.x5+(73525504*z.x6+((-1016)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktM (z:Site74) (pay:_P2 .psi 1024 z):J0D z:=by
 have h:=pay ⟨88934857,80049824,-100000000,14536047,66336103,-80872091,-13041863,0,29105635,0,1999272,2985270,-35424171,100000000,3447238,17,1456551⟩ (1421125) ⟨by decide,by decide,by decide,uDEW⟩
 change 50827380011008+((-3998544)*z.back+((-58211270)*z.cr+(216900120*z.db+(418136000*z.dt+(161744300*z.du+((-2842250)*z.mix+((-2913102)*z.sr+((-14536047)*z.x10+((-26083726)*z.x14+(29071976*z.x15+((-132672206)*z.x17+((-51533966)*z.x18+((-139282192)*z.x19+((-177869714)*z.x4+((-160099648)*z.x5+(200000000*z.x6+((-34)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktN (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 1024 d C E->0<=d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):J0F z:=by
 have h:=pay ⟨100000000,100000000,-100000000,22654552,77399838,-100000000,-14802300,0,100000000,100000000,2475019,100000000,-45364636,0,4289229,0,1273933⟩ (2821702) (8767) ⟨by decide,by decide,by decide,rate74_1323⟩
 change 31549194712064+((-8767)*z.JB+((-2475019)*z.back+((-2475019)*z.boost+((-100000000)*z.cr+(137511242*z.db+(62706318*z.dt+(100054390*z.du+((-100000000)*z.joint+((-2821702)*z.mix+((-1273933)*z.sr+((-11327276)*z.x10+((-14802300)*z.x14+(22600162*z.x15+((-77399838)*z.x17+(30083468*z.x18+((-152683630)*z.x19+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktO (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 1024 d C E->0<=d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):J0H z:=by
 have h:=pay ⟨100000000,97112030,-100000000,17457481,63084344,-80496597,-13672723,0,100000000,100000000,1768815,100000000,-34462490,0,3280837,36685,1856057⟩ (15286) (1119466) ⟨by decide,by decide,by decide,rate74_1324⟩
 change 50480148260864+((-2238932)*z.JB+((-3537630)*z.back+((-3537630)*z.boost+((-200000000)*z.cr+(223344058*z.db+(20990542*z.dt+(161083650*z.du+((-200000000)*z.joint+((-30572)*z.mix+((-3712114)*z.sr+((-17457481)*z.x10+((-27345446)*z.x14+(34824506*z.x15+((-126168688)*z.x17+(48135213*z.x18+((-243952913)*z.x19+((-200000000)*z.x4+((-194224060)*z.x5+(200000000*z.x6+((-73370)*z.xr))))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktP (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 1024 d C E->0<=d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):J0I z:=by
 have h:=pay ⟨0x8af077580000,0x7fa753986000,-0x841700d20000,29716005781816,88208161898184,-0x6b405c200000,-18393760243400,0,90599800631443,0,2153724116992,0x9756468d000,-52847256446202,0,4219240506964,375910196338,131839727744⟩ (4202920877618) (0) ⟨by decide,by decide,by decide,k_i⟩
 change 0x20668156b71a95000+((-2153724116992)*z.back+((-2153724116992)*z.boost+((-90599800631443)*z.cr+(0x9701c9a3a000*z.db+(284863136186368*z.dt+(0x6b405c200000*z.du+((-4202920877618)*z.mix+((-131839727744)*z.sr+((-0xd8365fc009c)*z.x10+((-18393760243400)*z.x14+(29716005781816*z.x15+((-88208161898184)*z.x17+(35620508344801*z.x18+((-0xa6acb3d72319)*z.x19+((-0x8af077580000)*z.x4+((-0x7fa753986000)*z.x5+(0x841700d20000*z.x6+((-375910196338)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktt (z:Site74) (pay:_P2 .skip 1024 z):J0J z:=by
 have h:=pay ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ (0) ⟨by decide,by decide,by decide,KeW⟩
 change 856398077362176+((-50086300)*z.back+((-255566246)*z.cr+(4296874642*z.db+(6042277678*z.dt+(2753005222*z.du+((-20)*z.joint+((-49914638)*z.sr+((-342762827)*z.x10+((-858343766)*z.x14+(685511612*z.x15+((-2067479568)*z.x17+(816714851*z.x18+((-4255217643)*z.x19+((-3576452390)*z.x4+((-3547393030)*z.x5+(3331978424*z.x6+((-108630066)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktu (z:Site74) (pay:_P2 .skip 1024 z):J0K z:=by
 have h:=pay ⟨100000000,63335528,-100000000,22440316,27570800,-50000000,-18163098,0,100000000,100000000,0,100000000,-10286164,37885,0,1458441,657025⟩ (0) ⟨by decide,by decide,by decide,rate74_1341⟩
 change 29831213350912+((-200000000)*z.cr+(181229060*z.db+((-181140132)*z.dt+(100022232*z.du+((-200000000)*z.joint+((-1314050)*z.sr+((-22440316)*z.x10+((-36326196)*z.x14+(44858400*z.x15+((-55141600)*z.x17+(28411377*z.x18+((-173269777)*z.x19+((-200000000)*z.x4+((-126671056)*z.x5+(200000000*z.x6+((-2916882)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktv (z:Site74) (pay:_P2 .skip 1024 z):J0L z:=by
 have h:=pay ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ (0) ⟨by decide,by decide,by decide,(Kah (P:=1024) (by decide))⟩
 change 7508969256556544+((-817711642)*z.back+((-2138195444)*z.cr+(30374115800*z.db+(59217499048*z.dt+(23349452090*z.du+((-10000)*z.joint+((-637519982)*z.sr+((-834826163)*z.x10+((-5355011384)*z.x14+(1669620328*z.x15+((-21679799764)*z.x17+(7160835787*z.x18+((-32179876207)*z.x19+((-24000006000)*z.x4+((-6000)*z.x5+(23999994000*z.x6+((-705115766)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktf (z:Site74) (pay:_P2 .aux 128 z):J0M z:=by
 have h:=pay ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ (16302) ⟨by decide,by decide,by decide,K9A⟩
 change 269642451328+((-187225)*z.cr+(1470720*z.db+(1786880*z.dt+(893440*z.du+((-1786880)*z.joint+((-16302)*z.mix+((-5166)*z.sr+((-230630)*z.x10+((-116020)*z.x14+(461260*z.x15+((-432180)*z.x17+(208242*z.x18+((-1562942)*z.x19+((-577280)*z.x4+((-577280)*z.x5+(1786880*z.x6+((-2104)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktg (z:Site74) (pay:_P2 .aux 128 z):J0N z:=by
 have h:=pay ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ (14654) ⟨by decide,by decide,by decide,K9B⟩
 change 273750630016+((-160995)*z.cr+(1544000*z.db+(1851520*z.dt+(925760*z.du+((-14654)*z.mix+((-6102)*z.sr+((-245290)*z.x10+((-127660)*z.x14+(490580*z.x15+((-435180)*z.x17+(217104*z.x18+((-1633444)*z.x19+((-618240)*z.x4+((-618240)*z.x5+(1851520*z.x6+((-7748)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kth (z:Site74) (pay:_P2 .aux 128 z):J0O z:=by
 have h:=pay ⟨21293781504,3481619456,-55705911296,14748901168,13104054480,-25078588928,-3770513616,0,5534756257,15037795328,0,3279587072,-12010397648,2915577000,724568288,136729678,156999218⟩ (485929500) ⟨by decide,by decide,by decide,K9z⟩
 change 8273835149520896+((-5534756257)*z.cr+(46372370432*z.db+(58480278016*z.dt+(27852955648*z.du+((-15037795328)*z.joint+((-485929500)*z.mix+((-156999218)*z.sr+((-7374450584)*z.x10+((-3770513616)*z.x14+(11974534448*z.x15+((-13104054480)*z.x17+(6432667132*z.x18+((-43485790508)*z.x19+((-21293781504)*z.x4+((-3481619456)*z.x5+(55705911296*z.x6+((-136729678)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktp (z:Site74) (pay:_P2 .aux 128 z):J0P z:=by
 have h:=pay ⟨100000000,86836316,-100000000,16607649,80931932,-97431989,11686810,0,30071599,99892408,4129480,5947348,-72388342,16387484,5109530,2249392,649691⟩ (2677451) ⟨by decide,by decide,by decide,uDCw⟩
 change 63651477658112+((-8258960)*z.back+((-60143198)*z.cr+(204920840*z.db+(551606416*z.dt+(195079162*z.du+((-199784816)*z.joint+((-5354902)*z.mix+((-1299382)*z.sr+((-16607649)*z.x10+(23373620*z.x14+(33000114*z.x15+((-161863864)*z.x17+(44314048*z.x18+((-272178140)*z.x19+((-200000000)*z.x4+((-173672632)*z.x5+(200000000*z.x6+((-4498784)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kt9 (z:Site74) (pay:_P1 .g 128 z):J0Q z:=by
 have h:=pay ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,K5V⟩
 change 4664481572658432+((-288017304)*z.cr+(26870674262*z.db+(35568492742*z.dt+(15661255606*z.du+((-2644510902)*z.joint+((-315212006)*z.sr+((-3485367945)*z.x10+((-4238682766)*z.x14+((-455248632)*z.x15+((-8690519716)*z.x17+(4448340525*z.x18+((-12228362977)*z.x19+((-20855151050)*z.x4+((-20174785122)*z.x5+(18810012906*z.x6+((-21248172)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktw (z:Site74) (pay:_P2 .aux 128 z):J0R z:=by
 have h:=pay ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ (4207041) ⟨by decide,by decide,by decide,KeX⟩
 change 0xa34aad1bf200+((-11675226)*z.back+((-86250140)*z.cr+(835276744*z.db+(1402683912*z.dt+(573960116*z.du+((-699354762)*z.joint+((-8414082)*z.mix+((-2818228)*z.sr+((-113748945)*z.x10+((-33818738)*z.x14+(227465888*z.x15+((-346462226)*z.x17+(145978537*z.x18+((-947372539)*z.x19+((-715891032)*z.x4+((-501916818)*z.x5+(699338762*z.x6+((-20942424)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktx (z:Site74) (pay:_P2 .aux 128 z):J0S z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,3190796784,19386661036,-22577441820,3190788784,0,5398527700,5000,1128872591,2031975764,-17341589694,3085961213,1258625361,1000345077,176795138⟩ (514326852) ⟨by decide,by decide,by decide,Kf4⟩
 change 0x34b78c65f95100+((-2257745182)*z.back+((-10797055400)*z.cr+(45154931640*z.db+(127336827864*z.dt+(45154915640*z.du+((-10000)*z.joint+((-1028653704)*z.mix+((-353590276)*z.sr+((-3190796784)*z.x10+(6381577568*z.x14+(6381561568*z.x15+((-38773322072)*z.x17+(11064839697*z.x18+((-62601284905)*z.x19+((-60000006000)*z.x4+((-60000006000)*z.x5+(59999994000*z.x6+((-2000690154)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kty (z:Site74) (pay:_P2 .aux 128 z):J0T z:=by
 have h:=pay ⟨100000000,100000000,-50661113,25358173,38378251,-63695879,-2971593,0,16219711,54048235,856917,100000000,-34709934,8672181,2198342,284965,443267⟩ (1425091) ⟨by decide,by decide,by decide,uDCv⟩
 change 39512507631104+((-1713834)*z.back+((-32439422)*z.cr+(184132380*z.db+((-74240988)*z.dt+(127472848*z.du+((-108096470)*z.joint+((-2850182)*z.mix+((-886534)*z.sr+((-25358173)*z.x10+((-5943186)*z.x14+(50635256*z.x15+((-76756502)*z.x17+(29009346*z.x18+((-207036360)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(101322226*z.x6+((-569930)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kt5 (z:Site74) (pay:_P1 .g 128 z):xiM z:=by
 have h:=pay ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩ ⟨by decide,by decide,by decide,K3C⟩
 change 40394802880+((-3295)*z.cr+(230784*z.db+(307840*z.dt+(134656*z.du+((-269312)*z.joint+((-2726)*z.sr+((-29771)*z.x10+((-36586)*z.x14+(59542*z.x15+((-75114)*z.x17+(38523*z.x18+((-232721)*z.x19+((-96128)*z.x4+((-96128)*z.x5+(269312*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem kta (z:Site74) (pay:_P2 .psi 128 z):xxH z:=by
 have h:=pay ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ (0) ⟨by decide,by decide,by decide,Kby⟩
 change 39186787712+((-3632)*z.cr+(227008*z.db+(296512*z.dt+(130880*z.du+((-261760)*z.joint+((-2626)*z.sr+((-29604)*z.x10+((-36920)*z.x14+(59208*z.x15+((-71672)*z.x17+(37371*z.x18+((-227459)*z.x19+((-96128)*z.x4+(261760*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kti (z:Site74) (pay:_P1 .g 128 z):xPj z:=by
 have h:=pay ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,(K1G (P:=128) (by decide))⟩
 change 0xfb59f46fda00+((-14539466)*z.cr+(1594539656*z.db+(1540496648*z.dt+(933759576*z.du+((-100)*z.joint+((-18768906)*z.sr+((-206027533)*z.x10+((-248725014)*z.x14+(412053866*z.x15+((-521704510)*z.x17+(263557732*z.x18+((-1609369974)*z.x19+((-2007230068)*z.x4+((-803615374)*z.x5+(1128913796*z.x6+((-456354)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktQ (z:Site74) (pay:_P1 .g 128 z):xPk z:=by
 have h:=pay ⟨27444720445,8722361722,-13484026484,2981182562,3760848180,-6742014742,-1831803643,0,164975483,13484034484,0,100000006000,-2025762747,100,199347461,0,136486545⟩ ⟨by decide,by decide,by decide,k_C⟩
 change 0x72f7446968280+((-164975483)*z.cr+(11555016947*z.db+((-184586905979)*z.dt+(6742030742*z.du+((-13484034484)*z.joint+((-136486545)*z.sr+((-1490591281)*z.x10+((-1831803643)*z.x14+(2981166562*z.x15+((-3760848180)*z.x17+(1928783145*z.x18+((-11651964449)*z.x19+((-27444720445)*z.x4+((-8722361722)*z.x5+(13484026484*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktq (z:Site74) (pay:_P1 .g 128 z):xpx z:=by
 have h:=pay ⟨11330132400,7226699137,-23114238005,4720146739,6836977623,-10560988862,-2934514811,160831897,185315252,6096469778,47919821,960,-3640871207,2120,333102028,34905702,244860902⟩ ⟨by decide,by decide,by decide,K5U⟩
 change 6894877243329536+((-95839642)*z.back+((-370630504)*z.cr+(38423571824*z.db+(54033419232*z.dt+(23114248724*z.du+((-12192939556)*z.joint+((-489721804)*z.sr+((-4720146739)*z.x10+((-5869029622)*z.x14+(7448022478*z.x15+((-13673955246)*z.x17+(6575383898*z.x18+((-35145384100)*z.x19+(321663794*z.x27+((-22660264800)*z.x4+((-14453398274)*z.x5+(46228476010*z.x6+((-321663794)*z.x8+((-69811404)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktR (z:Site74) (pay:_P5 .d .psi 128 z):xPl z:=by
 have h:=pay ⟨29184,29184,-78720,18816,20544,-39360,-10368,0,856,78720,0,80609280,-12162,0,1185,0,384⟩ (661) (0) ⟨by decide,by decide,by decide,kZI⟩
 change 11812360320+((-856)*z.cr+(68544*z.db+((-161129664)*z.dt+(39360*z.du+((-78720)*z.joint+((-661)*z.mix+((-384)*z.sr+((-9408)*z.x10+((-10368)*z.x14+(18816*z.x15+((-20544)*z.x17+(11265*z.x18+((-69441)*z.x19+((-29184)*z.x4+((-29184)*z.x5+(78720*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktz (z:Site74) (pay:_P5 .d .psi 128 z):xEH z:=by
 have h:=pay ⟨100000000,100000000,-99037170,24274862,56139153,-80406678,-14897107,0,2200479,100000000,1462073,100000000,-32932466,267536,3141553,51317,1056292⟩ (1794398) (2662) ⟨by decide,by decide,by decide,rate74_1255⟩
 change 50153746575616+((-5324)*z.JB+((-2924146)*z.back+((-2924146)*z.boost+((-4400958)*z.cr+(239171968*z.db+(4140152*z.dt+(160828030*z.du+((-200000000)*z.joint+((-3588796)*z.mix+((-2112584)*z.sr+((-24274862)*z.x10+((-29794214)*z.x14+(48535050*z.x15+((-112278306)*z.x17+(47562037*z.x18+((-256910443)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(198074340*z.x6+((-102634)*z.xr))))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktA (z:Site74) (pay:_P5 .d .psi 128 z):xxS z:=by
 have h:=pay ⟨66695824,66815940,-82029819,15995936,50422553,-66415861,-10635098,0,100000000,100000000,1618171,-18731902,-29392967,0,2761924,105,981380⟩ (1589058) (917) ⟨by decide,by decide,by decide,rate74_1275⟩
 change 41973175337984+((-1834)*z.JB+((-3236342)*z.back+((-3236342)*z.boost+((-200000000)*z.cr+(186099046*z.db+(420176474*z.dt+(132836978*z.du+((-200000000)*z.joint+((-3178116)*z.mix+((-1962760)*z.sr+((-15995936)*z.x10+((-21270196)*z.x14+(31986616*z.x15+((-100845106)*z.x17+(40028065*z.x18+((-204846403)*z.x19+((-133391648)*z.x4+((-133631880)*z.x5+(164059638*z.x6+((-210)*z.xr))))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktB (z:Site74) (pay:_P5 .d .psi 128 z):xxT z:=by
 have h:=pay ⟨67252736,68063146,-81629747,15863469,50843807,-66696693,-10669114,0,2025411,100000000,1650437,-20060889,-29525866,0,2783855,380,983048⟩ (1604125) (6186) ⟨by decide,by decide,by decide,rate74_1276⟩
 change 42148204015360+((-12372)*z.JB+((-3300874)*z.back+((-3300874)*z.boost+((-4050822)*z.cr+(186479718*z.db+(427422046*z.dt+(133414552*z.du+((-200000000)*z.joint+((-3208250)*z.mix+((-1966096)*z.sr+((-15863469)*z.x10+((-21338228)*z.x14+(31705772*z.x15+((-101687614)*z.x17+(40194980*z.x18+((-205294138)*z.x19+((-134505472)*z.x4+((-136126292)*z.x5+(163259494*z.x6+((-760)*z.xr))))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktC (z:Site74) (pay:_P5 .d .psi 128 z):xxU z:=by
 have h:=pay ⟨100000000,89726325,-99807805,19725387,63917522,-83632500,-12786191,0,2338039,100000000,2120568,-10304318,-37674222,1281529,3618563,67535,1187193⟩ (2066508) (3633) ⟨by decide,by decide,by decide,uDD4⟩
 change 52912504374016+((-7266)*z.JB+((-4241136)*z.back+((-4241136)*z.boost+((-4676078)*z.cr+(232308974*z.db+(478051570*z.dt+(167285818*z.du+((-200000000)*z.joint+((-4133016)*z.mix+((-2374386)*z.sr+((-19725387)*z.x10+((-25572382)*z.x14+(39429956*z.x15+((-127835044)*z.x17+(49178884*z.x18+((-255873840)*z.x19+((-200000000)*z.x4+((-179452650)*z.x5+(199615610*z.x6+((-135070)*z.xr))))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktD (z:Site74) (pay:_P5 .d .psi 128 z):xxY z:=by
 have h:=pay ⟨96237471,85213773,-100000000,21492168,59726171,-81216258,-12306544,0,1510279,0,1901389,-14938683,-35927066,8226371,3428152,13267,757757⟩ (2562020) (726) ⟨by decide,by decide,by decide,uDD5⟩
 change 50577483446272+((-1452)*z.JB+((-3802778)*z.back+((-3802778)*z.boost+((-3020558)*z.cr+(230034102*z.db+(479467342*z.dt+(162436678*z.du+((-5124040)*z.mix+((-1515514)*z.sr+((-21492168)*z.x10+((-24613088)*z.x14+(42980174*z.x15+((-119452342)*z.x17+(40007239*z.x18+((-245419929)*z.x19+((-192474942)*z.x4+((-170427546)*z.x5+(200000000*z.x6+((-26534)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktE (z:Site74) (pay:_P2 .psi 128 z):xPm z:=by
 have h:=pay ⟨9789476684,9789476684,-9507014544,2167802950,5551495696,-7719298246,-1479741330,0,134337364,120,140350882,50000000200,-3033658513,10,299044001,0,42458810⟩ (242558904) ⟨by decide,by decide,by decide,kGb⟩
 change 4732719309037824+((-280701764)*z.back+((-268674728)*z.cr+(22733685852*z.db+((-160979297484)*z.dt+(15438597292*z.du+((-240)*z.joint+((-485117808)*z.mix+((-84917620)*z.sr+((-2167802950)*z.x10+((-2959482660)*z.x14+(4335605100*z.x15+((-11102991392)*z.x17+(4513399833*z.x18+((-24287601425)*z.x19+((-19578953368)*z.x4+((-19578953368)*z.x5+(19014029088*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktF (z:Site74) (pay:_P2 .psi 128 z):xEI z:=by
 have h:=pay ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ (17490347) ⟨by decide,by decide,by decide,K00⟩
 change 423997303390336+((-27934555)*z.back+((-27748842)*z.cr+(1957746446*z.db+(3460715504*z.dt+(1374974687*z.du+((-5000)*z.joint+((-17490347)*z.mix+((-26109764)*z.sr+((-168008577)*z.x10+((-246754605)*z.x14+(336001154*z.x15+((-1038957533)*z.x17+(404348513*z.x18+((-2115308354)*z.x19+((-1634494341)*z.x4+((-1208885142)*z.x5+(1734954671*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktr (z:Site74) (pay:_P1 .g 128 z):xF0 z:=by
 have h:=pay ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,(k_D (P:=128) (by decide))⟩
 change 7443110105401856+((-485465306)*z.cr+(42940687698*z.db+(57059314702*z.dt+(25000000800*z.du+((-32823725640)*z.joint+((-507813780)*z.sr+((-5541254825)*z.x10+((-6858177248)*z.x14+(11082508850*z.x15+((-13917491150)*z.x17+(7098218461*z.x18+((-43180727311)*z.x19+((-43750006000)*z.x4+((-11875006000)*z.x5+(49999994000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kts (z:Site74) (pay:_P1 .g 128 z):xPn z:=by
 have h:=pay ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩ ⟨by decide,by decide,by decide,k_E⟩
 change 0xe1689c9a28c00+((-154930316)*z.cr+(23067230550*z.db+((-369131008614)*z.dt+(13484061484*z.du+((-10000)*z.joint+((-275169244)*z.sr+((-2997079796)*z.x10+((-3589009474)*z.x14+(5994127592*z.x15+((-7489901892)*z.x17+(3781685337*z.x18+((-23259842413)*z.x19+((-54889440890)*z.x4+((-17444723444)*z.x5+(26968052968*z.x6+((-18717096)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktG (z:Site74) (pay:_P2 .psi 128 z):xF1 z:=by
 have h:=pay ⟨1834375331,1834375331,-1723441011,374817038,1048958641,-1423759679,-269648316,0,28788253,5000,25902847,94901139,-565719207,100,54622078,0,27456196⟩ (16688521) ⟨by decide,by decide,by decide,K01⟩
 change 875960319049216+((-51805694)*z.back+((-57576506)*z.cr+(4136482066*z.db+(6874118810*z.dt+(2847551358*z.du+((-10000)*z.joint+((-33377042)*z.mix+((-54912392)*z.sr+((-374817038)*z.x10+((-539296632)*z.x14+(749602076*z.x15+((-2097917282)*z.x17+(835367423*z.x18+((-4432488857)*z.x19+((-3668750662)*z.x4+((-3668750662)*z.x5+(3446882022*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktj (z:Site74) (pay:_P1 .g 128 z):xPo z:=by
 have h:=pay ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,(K7w (P:=128) (by decide))⟩
 change 93059219274240+((-11945624)*z.cr+(543555220*z.db+((-19338198500)*z.dt+(283815356*z.du+((-3926302)*z.sr+((-64174731)*z.x10+((-96342754)*z.x14+(58254088*z.x15+((-190513542)*z.x17+(88747073*z.x18+((-395768791)*z.x19+((-35047648)*z.x27+((-392526698)*z.x4+((-317266936)*z.x5+(434844040*z.x6+(35047648*z.x8+((-3708716)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktS (z:Site74) (pay:_P2 .psi 128 z):xPp z:=by
 have h:=pay ⟨30432871,2124,-43129640,2478451,30708721,-33182925,-4376409,0,100000000,100000000,1293539,1918260,-16077524,2072,1462620,0,618286⟩ (780265) ⟨by decide,by decide,by decide,rate74_249⟩
 change 21447877680128+((-2587078)*z.back+((-200000000)*z.cr+(80084064*z.db+(177740272*z.dt+(66374344*z.du+((-200000000)*z.joint+((-1560530)*z.mix+((-1236572)*z.sr+((-2478451)*z.x10+((-8752818)*z.x14+(4948408*z.x15+((-61417442)*z.x17+(20451861*z.x18+((-91766119)*z.x19+((-60865742)*z.x4+((-4248)*z.x5+(86259280*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktT (z:Site74) (pay:_P5 .e .psi 128 z):xPq z:=by
 have h:=pay ⟨100000000,94024807,-39374188,15665702,40640655,-56276296,-11080741,0,1847168,39344126,989823,100000000,-22301410,0,2164838,95678,1214064⟩ (0) (640931) ⟨by decide,by decide,by decide,rate74_1256⟩
 change 35004276565504+((-1281862)*z.JB+((-1979646)*z.back+((-1979646)*z.boost+((-3694336)*z.cr+(166105600*z.db+((-115654744)*z.dt+(112612714*z.du+((-78688252)*z.joint+((-2428128)*z.sr+((-15665702)*z.x10+((-22161482)*z.x14+(31271282*z.x15+((-81281310)*z.x17+(33382151*z.x18+((-177206025)*z.x19+((-200000000)*z.x4+((-188049614)*z.x5+(78748376*z.x6+((-191356)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktU (z:Site74) (pay:_P5 .e .psi 128 z):xPr z:=by
 have h:=pay ⟨100000000,100000000,-100000000,17491795,62727326,-80205294,-13560057,0,2881912,100000000,1884552,100000000,-34676349,0,3313128,59610,1872055⟩ (0) (1114683) ⟨by decide,by decide,by decide,rate74_1257⟩
 change 50580385818624+((-2229366)*z.JB+((-3769104)*z.back+((-3769104)*z.boost+((-5763824)*z.cr+(222541946*z.db+(19211022*z.dt+(160438242*z.du+((-200000000)*z.joint+((-3744110)*z.sr+((-17491795)*z.x10+((-27120114)*z.x14+(34955936*z.x15+((-125454652)*z.x17+(48236406*z.x18+((-243602930)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-119220)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktV (z:Site74) (pay:_P5 .e .psi 128 z):xPs z:=by
 have h:=pay ⟨100000000,100000000,-100000000,22077248,59113871,-81186197,-15542975,0,2752594,100000000,1476202,100000000,-32755195,0,3136952,0,1717581⟩ (98303) (1045372) ⟨by decide,by decide,by decide,rate74_1258⟩
 change 25322552482816+((-1045372)*z.JB+((-1476202)*z.back+((-1476202)*z.boost+((-2752594)*z.cr+(118811342*z.db+(5953134*z.dt+(81191119*z.du+((-100000000)*z.joint+((-98303)*z.mix+((-1717581)*z.sr+((-11038624)*z.x10+((-15542975)*z.x14+(22072326*z.x15+((-59113871)*z.x17+(24149085*z.x18+((-127407608)*z.x19+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem ktH (z:Site74) (pay:_P5 .e .psi 128 z):xF6 z:=by
 have h:=pay ⟨90828756,88629838,-100000000,13237177,48311159,-61543241,-10277253,0,100000000,100000000,1465945,100000000,-26777513,0,2546552,0,1437989⟩ (0) (918082) ⟨by decide,by decide,by decide,rate74_1259⟩
 change 38855390230528+((-1836164)*z.JB+((-2931890)*z.back+((-2931890)*z.boost+((-200000000)*z.cr+(170125532*z.db+((-77738844)*z.dt+(123096672*z.du+((-200000000)*z.joint+((-2875978)*z.sr+((-13237177)*z.x10+((-20554506)*z.x14+(26464164*z.x15+((-96622318)*z.x17+(37054766*z.x18+((-186605412)*z.x19+((-181657512)*z.x4+((-177259676)*z.x5+(200000000*z.x6))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktW (z:Site74) (pay:_P5 .e .psi 128 z):xPt z:=by
 have h:=pay ⟨52583382,52583382,-77814448,12686414,47866462,-60531038,-10210081,0,2349396,100000000,1499975,-13696437,-26253650,0,2472556,0,1430910⟩ (0) (895876) ⟨by decide,by decide,by decide,rate74_1277⟩
 change 38235626171392+((-1791752)*z.JB+((-2999950)*z.back+((-2999950)*z.boost+((-4698792)*z.cr+(166898742*z.db+(372310014*z.dt+(121105752*z.du+((-200000000)*z.joint+((-2861820)*z.sr+((-12686414)*z.x10+((-20420162)*z.x14+(25329152*z.x15+((-95732924)*z.x17+(36463731*z.x18+((-182854959)*z.x19+((-105166764)*z.x4+((-105166764)*z.x5+(155628896*z.x6))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem ktI (z:Site74) (pay:_P5 .e .psi 128 z):xF8 z:=by
 have h:=pay ⟨66907257,66907257,-82081691,14036042,52428392,-66458708,-11081372,0,100000000,100000000,1618291,-16770646,-28960775,0,2739223,0,1550667⟩ (34020) (967381) ⟨by decide,by decide,by decide,rate74_1278⟩
 change 41987935573760+((-1934762)*z.JB+((-3236582)*z.back+((-3236582)*z.boost+((-200000000)*z.cr+(183163696*z.db+(415634360*z.dt+(132928868*z.du+((-200000000)*z.joint+((-68040)*z.mix+((-3101334)*z.sr+((-14036042)*z.x10+((-22162744)*z.x14+(28060632*z.x15+((-104856784)*z.x17+(40042147*z.x18+((-201020195)*z.x19+((-133814514)*z.x4+((-133814514)*z.x5+(164163382*z.x6)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
