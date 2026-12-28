import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x19
import ProximityPrize.SubmissionBinaryLower.PriceRate74x44
import ProximityPrize.SubmissionBinaryLower.PriceRate74x49
import ProximityPrize.SubmissionBinaryLower.PriceRate74x48
import ProximityPrize.SubmissionBinaryLower.PriceRate74x14
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85BranchE128Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85Join70E64
import ProximityPrize.SubmissionBinaryLower.Rates85JoinRow71x1045h64
import ProximityPrize.SubmissionBinaryLower.Rates85JoinRow71x781h32
import ProximityPrize.SubmissionBinaryLower.Rates85JoinRow71x887h128
import ProximityPrize.SubmissionBinaryLower.Rates85JoinRow71x887h256
import ProximityPrize.SubmissionBinaryLower.Rates85JoinRow71x887h512
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.Rates85StableE12863
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryG64Bound64
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
theorem uwy (z:Site74) (pay:_P4 .a 256 z):J3f z:=by
 have h:=pay ⟨100000000,100000000,-100000000,25942143,24272506,-50000000,-13350559,0,5105720,-100000000,0,100000000,-18566948,1287892,5446670,0,0⟩ (83162539) (by decide) (by decide) (by decide) rate74_1464
 change 33470720515072+((-10211440)*z.cr+(179014702*z.db+((-177297510)*z.dt+(100429298*z.du+(200000000*z.joint+((-25942143)*z.x10+((-26701118)*z.x14+(51454988*z.x15+((-48545012)*z.x17+(30629615*z.x18+((-182084603)*z.x19+((-166325078)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIt (z:Site74) (pay:_P4 .a 256 z):J3g z:=by
 have h:=pay ⟨100000000,100000000,-100000000,25903379,24294724,-5492043,-13734694,0,6312551,100000000,0,100000000,-19096707,1188614,5517060,0,0⟩ (84344132) (by decide) (by decide) (by decide) rate74_1467
 change 34429043869696+((-12625102)*z.cr+(179672352*z.db+((-178087528)*z.dt+(100396206*z.du+((-200000000)*z.joint+((-25903379)*z.x10+((-27469388)*z.x14+((-37605362)*z.x15+((-48589448)*z.x17+(31642787*z.x18+((-5021511)*z.x19+((-168688264)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIv (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):J3h z:=by
 have h:=pay ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ ⟨by decide,by decide,by decide,uBDQ⟩
 change 28623038085184+((-25222512)*z.cr+(165101428*z.db+((-163808292)*z.dt+(100323284*z.du+((-2150474)*z.sr+((-26621254)*z.x10+((-11535636)*z.x14+(53230962*z.x15+((-47080776)*z.x17+(20810901*z.x18+((-174353601)*z.x19+((-80820)*z.x20+((-200000000)*z.x4+((-16315594)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIE (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .a 32 d E->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):J3i z:=by
 have h:=pay ⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩ (48697136) (by decide) (by decide) (by decide) uDFV
 change 29520783076160+((-2031914)*z.cr+(173245150*z.db+((-172407270)*z.dt+(100209470*z.du+(200000000*z.joint+((-27117085)*z.x10+((-18801510)*z.x14+(54024700*z.x15+((-45975300)*z.x17+(27245696*z.x18+((-181270396)*z.x19+((-6807778)*z.x20+((-97394272)*z.x23+((-200000000)*z.x4+((-130760898)*z.x5+(200000000*z.x6+((-1821040)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIF (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):J3j z:=by
 have h:=pay ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,(K3M (P:=512) (by decide))⟩
 change 672617909349376+((-523272634)*z.cr+(3608359968*z.db+((-14908620184)*z.dt+(2066229854*z.du+((-41861812)*z.sr+((-455341077)*z.x10+((-414037776)*z.x14+((-494386262)*z.x15+((-1372957884)*z.x17+(515843567*z.x18+((-900028927)*z.x19+((-217410184)*z.x27+((-2787902144)*z.x4+((-2283640356)*z.x5+(2742775040*z.x6+(217410184*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIG (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .a 512 d E->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):J3k z:=by
 have h:=pay ⟨100000000,72105251,-100000000,25709827,26275059,-51758042,-11714186,0,100000000,100000000,0,100000000,-22758975,330108,6115077,0,0⟩ (89595121) (by decide) (by decide) (by decide) rate74_1469
 change 36153991107584+((-200000000)*z.cr+(178817798*z.db+((-162938710)*z.dt+(103969772*z.du+((-200000000)*z.joint+((-25709827)*z.x10+((-23428372)*z.x14+(50965966*z.x15+((-52550118)*z.x17+(34143053*z.x18+((-188625103)*z.x19+((-179190242)*z.x23+((-200000000)*z.x4+((-144210502)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIH (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):J3l z:=by
 have h:=pay ⟨603776,0,-1910496,496492,458756,-955248,-107284,0,287475,1251776,0,6022437082,-435758,137988,22697,0,22998⟩ ⟨by decide,by decide,by decide,k_j⟩
 change 284711856704+((-287475)*z.cr+(1559024*z.db+((-12042612196)*z.dt+(955248*z.du+((-1251776)*z.joint+((-22998)*z.sr+((-248246)*z.x10+((-107284)*z.x14+(496492*z.x15+((-458756)*z.x17+(202527*z.x18+((-1654267)*z.x19+((-603776)*z.x4+(1910496*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kII (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .a 64 d E->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):J3m z:=by
 have h:=pay ⟨100000000,54439054,-100000000,32500831,26612028,-58898438,-19438655,107210,9955115,100000000,0,100000000,-19779322,1286521,5609647,185679,0⟩ (94581493) (by decide) (by decide) (by decide) rate74_1094
 change 41123747485568+((-19910230)*z.cr+(222104690*z.db+((-149201818)*z.dt+(118225718*z.du+((-200000000)*z.joint+((-32500831)*z.x10+((-38877310)*z.x14+(64572820*z.x15+((-53224056)*z.x17+(37931456*z.x18+((-220301152)*z.x19+((-214420)*z.x20+((-189162986)*z.x23+((-200000000)*z.x4+((-108878108)*z.x5+(200000000*z.x6+((-371358)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIJ (z:Site74) (pay:_P1 .even 1024 z) (ha:z.x20=z.x8-z.x27):J3n z:=by
 have h:=pay ⟨67428004,33657206,-100000000,29218047,20916213,-49865740,-28527495,3872771,6979288,-7015,0,100000000,134260,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDH⟩⟩
 change 29772464783360+((-13958576)*z.cr+(215759604*z.db+((-214685524)*z.dt+(100268520*z.du+(14030*z.joint+((-29218047)*z.x10+((-57054990)*z.x14+(57899054*z.x15+((-41832426)*z.x17+(28393235*z.x18+((-186023769)*z.x19+((-7745542)*z.x20+((-134856008)*z.x4+((-67314412)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIK (z:Site74) (pay:_P1 .even 1024 z) (ha:z.x20=z.x8-z.x27):J3o z:=by
 have h:=pay ⟨57357666,64443308,-100000000,28749413,21279422,-49971165,-28579417,12115975,100000000,100000000,0,100000000,28835,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1528⟩⟩
 change 29937455071232+((-200000000)*z.cr+(214715330*z.db+((-214484650)*z.dt+(100057670*z.du+((-200000000)*z.joint+((-28749413)*z.x10+((-57158834)*z.x14+(57383486*z.x15+((-42558844)*z.x17+(28550582*z.x18+((-185876398)*z.x19+((-24231950)*z.x20+((-114715332)*z.x4+((-128886616)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIL (z:Site74) (pay:_P1 .even 1024 z) (ha:z.x20=z.x8-z.x27):J3p z:=by
 have h:=pay ⟨100000000,32122312,100000000,52781298,30756543,-52296748,-46874135,593090,10317192,-415,0,100000000,377691,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1359⟩⟩
 change 24377527631872+((-10317192)*z.cr+(183193274*z.db+((-49041910)*z.dt+(83537841*z.du+(415*z.joint+((-26390649)*z.x10+((-46874135)*z.x14+(21540205*z.x15+((-30756543)*z.x17+(23248222*z.x18+((-97085175)*z.x19+((-593090)*z.x20+((-100000000)*z.x4+((-32122312)*z.x5+((-100000000)*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kIM (z:Site74) (pay:_P1 .even 1024 z) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):J3q z:=by
 have h:=pay ⟨100000000,50357223,32093950,48384227,30470833,-29451840,-44502433,-3318169,100000000,100000000,0,100000000,238501,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1360⟩⟩
 change 46414096760832+((-200000000)*z.cr+(343483440*z.db+((-112642960)*z.dt+(157710120*z.du+((-200000000)*z.joint+((-48384227)*z.x10+((-89004866)*z.x14+((-2037986)*z.x15+((-60941666)*z.x17+(44263932*z.x18+((-101129626)*z.x19+(6636338*z.x20+((-200000000)*z.x4+((-100714446)*z.x5+((-64187900)*z.x6)))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h+(157710120:ℚ)*hz
theorem kIN (z:Site74) (pay:_P1 .even 1024 z) (ha:z.x20=z.x8-z.x27):J3r z:=by
 have h:=pay ⟨57719891,63433373,-100000000,29145698,20904492,-49949810,-28524002,3834850,100000000,100000000,0,100000000,50190,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1356⟩⟩
 change 0xd93cea00000+((-100000000)*z.cr+(107719890*z.db+((-107519130)*z.dt+(50050190*z.du+((-100000000)*z.joint+((-14572849)*z.x10+((-28524002)*z.x14+(29045318*z.x15+((-20904492)*z.x17+(14236906*z.x18+((-93232034)*z.x19+((-3834850)*z.x20+((-57719891)*z.x4+((-63433373)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kIO (z:Site74) (pay:_P1 .even 1024 z) (ha:z.x20=z.x8-z.x27):J3s z:=by
 have h:=pay ⟨100000000,64466673,-100000000,29277056,20770734,-49952210,-28500891,12113887,6945417,0,0,100000000,47790,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1529⟩⟩
 change 29835238834176+((-13890834)*z.cr+(215651474*z.db+((-215269154)*z.dt+(100095580*z.du+((-29277056)*z.x10+((-57001782)*z.x14+(58362952*z.x15+((-41541468)*z.x17+(28453101*z.x18+((-186720473)*z.x19+((-24227774)*z.x20+((-200000000)*z.x4+((-128933346)*z.x5+(200000000*z.x6))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIP (z:Site74) (pay:_P1 .even 1024 z) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):J3t z:=by
 have h:=pay ⟨63585180,49288073,-100000000,30665057,19488554,-18692671,-28322322,-2145290,100000000,100000000,0,100000000,153611,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1357⟩⟩
 change 29537034305536+((-200000000)*z.cr+(218281980*z.db+((-217053092)*z.dt+(100307222*z.du+((-200000000)*z.joint+((-30665057)*z.x10+((-56644644)*z.x14+((-1591766)*z.x15+((-38977108)*z.x17+(28168711*z.x18+((-63962287)*z.x19+(4290580*z.x20+((-127170360)*z.x4+((-98576146)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h+(100307222:ℚ)*hz
theorem kIQ (z:Site74) (pay:_P1 .even 128 z):J3u z:=by
 have h:=pay ⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K9I⟩⟩
 change 75167770345472+((-36098116)*z.cr+(536382414*z.db+((-79533782222)*z.dt+(250650548*z.du+((-214293762)*z.joint+((-71175335)*z.x10+((-143381196)*z.x14+(142349470*z.x15+((-108299878)*z.x17+(71685572*z.x18+((-464684390)*z.x19+(21570136*z.x27+((-649938314)*z.x4+((-324944316)*z.x5+(501298696*z.x6+((-21570136)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIR (z:Site74) (pay:_P1 .even 128 z) (ha:z.x20=z.x8-z.x27):J3v z:=by
 have h:=pay ⟨100000000,76839440,-100000000,39147651,29552301,-68695666,-39351641,4902885,10005474,70703749,0,100000000,4286,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_171⟩⟩
 change 41258692116480+((-20010948)*z.cr+(294398488*z.db+((-144798872)*z.dt+(137399904*z.du+((-141407498)*z.joint+((-39147651)*z.x10+((-78703282)*z.x14+(78286730*z.x15+((-59104602)*z.x17+(39347355*z.x18+((-255025417)*z.x19+((-9805770)*z.x20+((-200000000)*z.x4+((-153678880)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIS (z:Site74) (pay:_P1 .even 128 z) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):J3w z:=by
 have h:=pay ⟨100000000,82555727,-82833112,46683128,34042015,-34738999,-45880442,-3695090,11047305,0,0,100000000,23125,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1154⟩⟩
 change 48084882030592+((-22094610)*z.cr+(346577426*z.db+((-100776282)*z.dt+(161450286*z.du+((-46683128)*z.x10+((-91760884)*z.x14+(1393968*z.x15+((-68084030)*z.x17+(45857317*z.x18+((-116729283)*z.x19+(7390180*z.x20+((-200000000)*z.x4+((-165111454)*z.x5+(165666224*z.x6))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h+(161450286:ℚ)*hz
theorem kIT (z:Site74) (pay:_P1 .even 128 z):J3x z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KeP⟩⟩
 change 0x90db67f400000+((-1192652084)*z.cr+(18340710928*z.db+((-7184953556156)*z.dt+(8164993072*z.du+((-10000)*z.joint+((-2475753207)*z.x10+((-4860608200)*z.x14+((-2407378958)*z.x15+((-3577089900)*z.x17+(2430298100*z.x18+((-1192630084)*z.x19+((-363603242)*z.x27+((-18341890468)*z.x4+((-8260482606)*z.x5+(12310337786*z.x6+(363603242*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIU (z:Site74) (pay:_P1 .even 128 z) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):J3y z:=by
 have h:=pay ⟨100000000,44846897,-100000000,47891655,32712623,-35761605,-46057117,-3024558,11510484,71527435,0,100000000,1056,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1158⟩⟩
 change 48293280219136+((-23020968)*z.cr+(349106100*z.db+((-104271876)*z.dt+(161208556*z.du+((-143054870)*z.joint+((-47891655)*z.x10+((-92114234)*z.x14+(6097964*z.x15+((-65425246)*z.x17+(46056061*z.x18+((-123677235)*z.x19+(6049116*z.x20+((-200000000)*z.x4+((-89693794)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h+(161208556:ℚ)*hz
theorem kIV (z:Site74) (pay:_P1 .even 128 z) (ha:z.x20=z.x8-z.x27):J3z z:=by
 have h:=pay ⟨71976663,55206269,-87192830,26553103,17134439,-43596415,-25087470,4800726,6532962,100000000,0,-9419200,91126,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1150⟩⟩
 change 26210566406144+((-13065924)*z.cr+(190656230*z.db+(196520906*z.dt+(87375084*z.du+((-200000000)*z.joint+((-26553103)*z.x10+((-50174940)*z.x14+(52923952*z.x15+((-34268878)*z.x17+(24996344*z.x18+((-165113126)*z.x19+((-9601452)*z.x20+((-143953326)*z.x4+((-110412538)*z.x5+(174385660*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIW (z:Site74) (pay:_P1 .even 128 z) (ha:z.x20=z.x8-z.x27):J3A z:=by
 have h:=pay ⟨100000000,4375626,-100000000,30474248,19594831,-25707838,-28813512,12111541,100000000,100000000,0,100000000,69079,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1517⟩⟩
 change 30140722577408+((-200000000)*z.cr+(218713678*z.db+((-218161046)*z.dt+(100138158*z.du+((-200000000)*z.joint+((-30474248)*z.x10+((-57627024)*z.x14+(12226014*z.x15+((-39189662)*z.x17+(28744433*z.x18+((-92386123)*z.x19+((-24223082)*z.x20+((-200000000)*z.x4+((-8751252)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIX (z:Site74) (pay:_P1 .even 128 z) (ha:z.x20=z.x8-z.x27):J3B z:=by
 have h:=pay ⟨100000000,64501830,-100000000,30513747,19562564,-25702200,-28810496,12110745,7582836,100000000,0,100000000,76311,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1518⟩⟩
 change 30129976770560+((-15165672)*z.cr+(218801108*z.db+((-218190620)*z.dt+(100152622*z.du+((-200000000)*z.joint+((-30513747)*z.x10+((-57620992)*z.x14+(12279272*z.x15+((-39125128)*z.x17+(28734185*z.x18+((-92417857)*z.x19+((-24221490)*z.x20+((-200000000)*z.x4+((-129003660)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIY (z:Site74) (pay:_P1 .even 128 z) (ha:z.x20=z.x8-z.x27):J3C z:=by
 have h:=pay ⟨100000000,653547,-100000000,31343501,18787208,-50000000,-28539829,9556556,7014302,100000000,0,100000000,130709,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1160⟩⟩
 change 29789121413120+((-14028604)*z.cr+(220028078*z.db+((-218982406)*z.dt+(100261418*z.du+((-200000000)*z.joint+((-31343501)*z.x10+((-57079658)*z.x14+(62425584*z.x15+((-37574416)*z.x17+(28409120*z.x18+((-190834704)*z.x19+((-19113112)*z.x20+((-200000000)*z.x4+((-1307094)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kIZ (z:Site74) (pay:_P1 .even 128 z) (ha:z.x20=z.x8-z.x27):J3D z:=by
 have h:=pay ⟨100000000,25424335,-100000000,49751636,32497238,6664872,-47283288,9038145,12377895,100000000,0,-18076290,120387,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1148⟩⟩
 change 49453886078976+((-24755790)*z.cr+(358567596*z.db+(371728556*z.dt+(164497748*z.du+((-200000000)*z.joint+((-49751636)*z.x10+((-94566576)*z.x14+((-78324220)*z.x15+((-64994476)*z.x17+(47162901*z.x18+(44491063*z.x19+((-18076290)*z.x20+((-200000000)*z.x4+((-50848670)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJa (z:Site74) (pay:_P1 .even 2048 z) (ha:z.x20=z.x8-z.x27):J3E z:=by
 have h:=pay ⟨100000000,65275436,-100000000,29191104,20973882,-50000000,-28554940,5768749,6917188,0,0,100000000,164986,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDE5⟩⟩
 change 0xd8992100000+((-6917188)*z.cr+(107911030*z.db+((-107251086)*z.dt+(50164986*z.du+((-14595552)*z.x10+((-28554940)*z.x14+(29026118*z.x15+((-20973882)*z.x17+(14194977*z.x18+((-93221095)*z.x19+((-5768749)*z.x20+((-100000000)*z.x4+((-65275436)*z.x5+(100000000*z.x6))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kJb (z:Site74) (pay:_P1 .even 2048 z) (ha:z.x20=z.x8-z.x27):J3F z:=by
 have h:=pay ⟨100000000,64596126,-100000000,28979126,21147929,-50000000,-28612297,6018078,100000000,100000000,0,100000000,127055,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1530⟩⟩
 change 0xd9533d00000+((-100000000)*z.cr+(107718478*z.db+((-107210258)*z.dt+(50127055*z.du+((-100000000)*z.joint+((-14489563)*z.x10+((-28612297)*z.x14+(28852071*z.x15+((-21147929)*z.x17+(14242621*z.x18+((-93094692)*z.x19+((-6018078)*z.x20+((-100000000)*z.x4+((-64596126)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kJc (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):J3G z:=by
 have h:=pay ⟨100000000,50680915,-100000000,30266924,19982693,-24870025,-28462646,-1153665,100000000,100000000,0,100000000,249616,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1384⟩⟩
 change 0xd73f9300000+((-100000000)*z.cr+(108979187*z.db+((-107980719)*z.dt+(50249617*z.du+((-100000000)*z.joint+((-15133462)*z.x10+((-28462646)*z.x14+(4887332*z.x15+((-19982693)*z.x17+(14106515*z.x18+((-43863872)*z.x19+(1153665*z.x20+((-100000000)*z.x4+((-50680915)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h+(50249617:ℚ)*hz
theorem kJd (z:Site74) (pay:_P1 .even 256 z) (ha:z.x20=z.x8-z.x27):J3H z:=by
 have h:=pay ⟨57696068,63441284,-100000000,29060578,20984897,-49045013,-28590014,4935596,7157290,51265612,0,100000000,45476,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1217⟩⟩
 change 0xd9c70d00000+((-7157290)*z.cr+(107696067*z.db+((-107514167)*z.dt+(50045475*z.du+((-51265612)*z.joint+((-14530289)*z.x10+((-28590014)*z.x14+(28060116*z.x15+((-20984897)*z.x17+(14272269*z.x18+((-91377398)*z.x19+((-4935596)*z.x20+((-57696068)*z.x4+((-63441284)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kJe (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):J3I z:=by
 have h:=pay ⟨63377455,49400371,-100000000,30644425,19491420,-19241904,-28322309,-2069515,6576694,12306372,0,100000000,135845,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1219⟩⟩
 change 29555649675264+((-13153388)*z.cr+(218205158*z.db+((-217118398)*z.dt+(100271690*z.du+((-24612744)*z.joint+((-30644425)*z.x10+((-56644618)*z.x14+((-499032)*z.x15+((-38982840)*z.x17+(28186464*z.x18+((-66171240)*z.x19+(4139030*z.x20+((-126754910)*z.x4+((-98800742)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h+(100271690:ℚ)*hz
theorem kJf (z:Site74) (pay:_P1 .even 256 z) (ha:z.x20=z.x8-z.x27):J3J z:=by
 have h:=pay ⟨100000000,64462414,-100000000,28654870,21389466,-49068960,-28625747,12114267,6984733,0,0,100000000,207398,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1520⟩⟩
 change 29798798721024+((-13969466)*z.cr+(214649906*z.db+((-214295218)*z.dt+(100088672*z.du+((-28654870)*z.x10+((-57251494)*z.x14+(55358988*z.x15+((-42778932)*z.x17+(28418349*z.x18+((-181915257)*z.x19+((-24228534)*z.x20+((-200000000)*z.x4+((-128924828)*z.x5+(200000000*z.x6))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJg (z:Site74) (pay:_P1 .even 256 z):J3K z:=by
 have h:=pay ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(K9r (P:=256) (by decide))⟩⟩
 change 0xc7fda8700000+((-102943120)*z.cr+(1575738028*z.db+((-18629680836)*z.dt+(736514298*z.du+((-100)*z.joint+((-209798571)*z.x10+((-419626588)*z.x14+(269285828*z.x15+((-316917156)*z.x17+(209705607*z.x18+((-1065194419)*z.x19+(13777538*z.x27+((-1000000900)*z.x4+((-811668954)*z.x5+(999999800*z.x6+((-13777538)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJh (z:Site74) (pay:_P1 .even 256 z):J3L z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KeQ⟩⟩
 change 0x90db67f400000+((-1192652084)*z.cr+(18340710928*z.db+((-7184953556156)*z.dt+(8164993072*z.du+((-10000)*z.joint+((-2475753207)*z.x10+((-4860608200)*z.x14+((-2407378958)*z.x15+((-3577089900)*z.x17+(2430298100*z.x18+((-1192630084)*z.x19+((-363603242)*z.x27+((-18341890468)*z.x4+((-8260482606)*z.x5+(12310337786*z.x6+(363603242*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJi (z:Site74) (pay:_P1 .even 256 z):J3M z:=by
 have h:=pay ⟨0x127954e58b74e44344ca3427200,0x127954e58b74e44344ca3427200,-0x205cf5e457570d12ce76c7be000,0x93493354ca49c5e5db17c61a08,0x6f9e7bcdf06ea2b0989e77d5f8,-0x102e7af22bab8689673b63df000,-0x944c1b03ed047e4e718b7c57f8,0x1191937b08467fa0e1cff1c69b4,0x24632ec8d0a4a08089f87a2235,-0x1046b8ebfb2708012c79600,0,-0x13d9545d86ac93907057d1b7f20,0xde3b14584ce23f691adc0104,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,k_t⟩⟩
 change 0x49b6eff7ca5bce078438502b7a00000+((-0x24632ec8d0a4a08089f87a2235)*z.cr+(0x22a7cfd7b7206accac059806200*z.db+(0x45c4c4ac04e6d679d1979ae5c40*z.dt+(0x102e7af22bab8689673b63df000*z.du+(0x1046b8ebfb2708012c79600*z.joint+((-0x49a499aa6524e2f2ed8be30d04)*z.x10+((-0x944c1b03ed047e4e718b7c57f8)*z.x14+(0x93493354ca49c5e5db17c61a08*z.x15+((-0x6f9e7bcdf06ea2b0989e77d5f8)*z.x17+(0x49b6eff7ca5bce078438502b7a*z.x18+((-0x1dfe7d26f4f5dfc83d306543582)*z.x19+(0x1191937b08467fa0e1cff1c69b4*z.x27+((-0x127954e58b74e44344ca3427200)*z.x4+((-0x127954e58b74e44344ca3427200)*z.x5+(0x205cf5e457570d12ce76c7be000*z.x6+((-0x1191937b08467fa0e1cff1c69b4)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kJj (z:Site74) (pay:_P1 .even 256 z) (ha:z.x20=z.x8-z.x27):J3N z:=by
 have h:=pay ⟨57453344,63418644,-100000000,28800796,21226820,-49420063,-28624932,4933834,100000000,51862004,0,100000000,27616,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1218⟩⟩
 change 0xda2e2200000+((-100000000)*z.cr+(107453344*z.db+((-107342880)*z.dt+(50027616*z.du+((-51862004)*z.joint+((-14400398)*z.x10+((-28624932)*z.x14+(28193243*z.x15+((-21226820)*z.x17+(14298658*z.x18+((-91911964)*z.x19+((-4933834)*z.x20+((-57453344)*z.x4+((-63418644)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kJk (z:Site74) (pay:_P1 .even 256 z) (ha:z.x20=z.x8-z.x27):J3O z:=by
 have h:=pay ⟨100000000,64468670,-100000000,28842181,21207229,-48962389,-28675465,12113708,7326225,65672161,0,100000000,49410,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1521⟩⟩
 change 30016594247680+((-14652450)*z.cr+(215134112*z.db+((-214738832)*z.dt+(100098820*z.du+((-131344322)*z.joint+((-28842181)*z.x10+((-57350930)*z.x14+(55510320*z.x15+((-42414458)*z.x17+(28626055*z.x18+((-182061153)*z.x19+((-24227416)*z.x20+((-200000000)*z.x4+((-128937340)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJl (z:Site74) (pay:_P1 .even 256 z) (ha:z.x20=z.x8-z.x27):J3P z:=by
 have h:=pay ⟨57444714,56664778,-100000000,28707406,21333643,-49137966,-28696259,12455582,100000000,66645466,0,100000000,41049,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1522⟩⟩
 change 0xda9f3500000+((-100000000)*z.cr+(107444714*z.db+((-107280518)*z.dt+(50041049*z.du+((-66645466)*z.joint+((-14353703)*z.x10+((-28696259)*z.x14+(27804323*z.x15+((-21333643)*z.x17+(14327605*z.x18+((-91269894)*z.x19+((-12455582)*z.x20+((-57444714)*z.x4+((-56664778)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kJm (z:Site74) (pay:_P1 .even 256 z) (ha:z.x20=z.x8-z.x27):J3Q z:=by
 have h:=pay ⟨89085663,100000000,-100000000,44514287,33078550,-75637976,-44482519,24539739,11416629,100000000,0,-48901763,88857,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1204⟩⟩
 change 46550128525312+((-22833258)*z.cr+(333179286*z.db+(483170462*z.dt+(155185674*z.du+((-200000000)*z.joint+((-44514287)*z.x10+((-88965038)*z.x14+(85118852*z.x15+((-66157100)*z.x17+(44393662*z.x18+((-280788466)*z.x19+((-49079478)*z.x20+((-178171326)*z.x4+((-200000000)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJn (z:Site74) (pay:_P1 .even 256 z) (ha:z.x20=z.x8-z.x27):J3R z:=by
 have h:=pay ⟨94887606,100000000,-100000000,47403165,35299058,-74173202,-47423886,19006090,100000000,100000000,0,-37891070,60555,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1205⟩⟩
 change 49664052166656+((-200000000)*z.cr+(355058548*z.db+(458123516*z.dt+(165404446*z.du+((-200000000)*z.joint+((-47403165)*z.x10+((-94847772)*z.x14+(77748288*z.x15+((-70598116)*z.x17+(47363331*z.x18+((-273458023)*z.x19+((-38012180)*z.x20+((-189775212)*z.x4+((-200000000)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJo (z:Site74) (pay:_P1 .even 32 z):J3S z:=by
 have h:=pay ⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,kVd⟩⟩
 change 9337259950080+((-5166218)*z.cr+(67432930*z.db+((-19945616914)*z.dt+(30454004*z.du+((-60905908)*z.joint+((-9584708)*z.x10+((-17809510)*z.x14+(19168216*z.x15+((-11284588)*z.x17+(8904705*z.x18+((-58525725)*z.x19+(4105758*z.x27+((-69690484)*z.x4+((-4840426)*z.x5+(60905608*z.x6+((-4105758)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJp (z:Site74) (pay:_P1 .even 32 z):J3T z:=by
 have h:=pay ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KeO⟩⟩
 change 6448498116395008+((-2966606424)*z.cr+(46160419330*z.db+(36470304158*z.dt+(21036219866*z.du+((-12204618682)*z.joint+((-6114180757)*z.x10+((-12299550066)*z.x14+(2859804514*z.x15+((-9404146236)*z.x17+(6149767033*z.x18+((-21273522297)*z.x19+((-596287884)*z.x27+((-66659318528)*z.x4+((-21961030310)*z.x5+(43264927498*z.x6+(596287884*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJq (z:Site74) (pay:_P1 .even 32 z) (ha:z.x20=z.x8-z.x27):J3U z:=by
 have h:=pay ⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩
 change 51412896579584+((-27532258)*z.cr+(368658932*z.db+((-93845716)*z.dt+(168703304*z.du+(35962772*z.joint+((-50924470)*z.x10+((-98106688)*z.x14+((-266854364)*z.x15+((-66854364)*z.x17+(49031159*z.x18+(417823205*z.x19+((-3930380)*z.x20+((-200000000)*z.x4+((-54732632)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJr (z:Site74) (pay:_P1 .even 32 z) (ha:z.x20=z.x8-z.x27):J3V z:=by
 have h:=pay ⟨100000000,82768016,-100000000,26944233,23421376,-50000000,-28684681,5171771,1413134,-100000000,0,100000000,4865780,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_72⟩⟩
 change 24975927934976+((-2826268)*z.cr+(211989046*z.db+((-209064174)*z.dt+(100731218*z.du+(200000000*z.joint+((-26944233)*z.x10+((-57369362)*z.x14+(53157248*z.x15+((-46842752)*z.x17+(23818901*z.x18+((-176976149)*z.x19+((-10343542)*z.x20+((-200000000)*z.x4+((-165536032)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJs (z:Site74) (pay:_P1 .even 32 z):J3W z:=by
 have h:=pay ⟨194682818,92332689,-100466933,50738830,30443528,-48709034,-46679539,0,12177321,37558602,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K1F⟩⟩
 change 48946991857664+((-24354642)*z.cr+(357201454*z.db+((-19707742590)*z.dt+(162364716*z.du+((-75117204)*z.joint+((-50738830)*z.x10+((-93359078)*z.x14+(36531012*z.x15+((-60887056)*z.x17+(46679489*z.x18+((-180628569)*z.x19+((-389365636)*z.x4+((-184665378)*z.x5+(200933866*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJt (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):J3X z:=by
 have h:=pay ⟨57895058,63722333,-100000000,28493256,21519003,-33412290,-28567431,-404926,7051567,-17,0,100000000,63703,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDD⟩⟩
 change 0xd9775800000+((-7051567)*z.cr+(107072946*z.db+((-107023910)*z.dt+(50012259*z.du+(17*z.joint+((-14246628)*z.x10+((-28567431)*z.x14+(11893287*z.x15+((-21519003)*z.x17+(14251864*z.x18+((-59557441)*z.x19+(404926*z.x20+((-57895058)*z.x4+((-63722333)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h+(50012259:ℚ)*hz
theorem kJu (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):J3Y z:=by
 have h:=pay ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KeR⟩⟩
 change 0x90db67f400000+((-1192652084)*z.cr+(18340710928*z.db+((-7184953556156)*z.dt+(8164993072*z.du+((-10000)*z.joint+((-2475753207)*z.x10+((-4860608200)*z.x14+((-2407378958)*z.x15+((-3577089900)*z.x17+(2430298100*z.x18+((-1192630084)*z.x19+((-363603242)*z.x27+((-18341890468)*z.x4+((-8260482606)*z.x5+(12310337786*z.x6+(363603242*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJv (z:Site74) (pay:_P1 .even 512 z) (ha:z.x20=z.x8-z.x27):J3Z z:=by
 have h:=pay ⟨100000000,36310402,-100000000,36872760,26572950,-63417018,-36235819,4852954,100000000,100000000,0,-9648523,28693,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1326⟩⟩
 change 18982961676288+((-100000000)*z.cr+(136554289*z.db+(136525597*z.dt+(63445710*z.du+((-100000000)*z.joint+((-18436380)*z.x10+((-36235819)*z.x14+(36844068*z.x15+((-26572950)*z.x17+(18103563*z.x18+((-118364649)*z.x19+((-4852954)*z.x20+((-100000000)*z.x4+((-36310402)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kJw (z:Site74) (pay:_P1 .even 512 z) (ha:z.x20=z.x8-z.x27):J40 z:=by
 have h:=pay ⟨57493519,64462492,-100000000,28870738,21138193,-50000000,-28595986,3735595,100000000,99991068,0,100000000,8932,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1524⟩⟩
 change 0xda1a1700000+((-100000000)*z.cr+(107475655*z.db+((-107439931)*z.dt+(50008931*z.du+((-99991068)*z.joint+((-14435369)*z.x10+((-28595986)*z.x14+(28861807*z.x15+((-21138193)*z.x17+(14293527*z.x18+((-93155334)*z.x19+((-3735595)*z.x20+((-57493519)*z.x4+((-64462492)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kJx (z:Site74) (pay:_P1 .even 512 z) (ha:z.x20=z.x8-z.x27):J41 z:=by
 have h:=pay ⟨57278579,64488647,-100000000,28637902,21391694,-50000000,-28551889,3602294,6963646,0,0,100000000,113152,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1525⟩⟩
 change 29820177088512+((-13927292)*z.cr+(214438774*z.db+((-214202006)*z.dt+(100059192*z.du+((-28637902)*z.x10+((-57103778)*z.x14+(57216612*z.x15+((-42783388)*z.x17+(28438737*z.x18+((-185655349)*z.x19+((-7204588)*z.x20+((-114557158)*z.x4+((-128977294)*z.x5+(200000000*z.x6))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJy (z:Site74) (pay:_P1 .even 512 z) (ha:z.x20=z.x8-z.x27):J42 z:=by
 have h:=pay ⟨57799152,64485746,-100000000,29155717,20872632,-50000000,-28558385,3864139,7102596,99971650,0,100000000,28350,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1526⟩⟩
 change 29915909980160+((-14205192)*z.cr+(215484902*z.db+((-215258110)*z.dt+(100056698*z.du+((-199943300)*z.joint+((-29155717)*z.x10+((-57116770)*z.x14+(58254736*z.x15+((-41745264)*z.x17+(28530035*z.x18+((-186784771)*z.x19+((-7728278)*z.x20+((-115598304)*z.x4+((-128971492)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJz (z:Site74) (pay:_P1 .even 64 z):J43 z:=by
 have h:=pay ⟨22415780,6206914,-25238053,7206393,5413234,-12619027,-7198870,892993,1778479,10823149,0,5000000000,206,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K7s⟩⟩
 change 7548346302464+((-3556958)*z.cr+(54049780*z.db+((-19953092764)*z.dt+(25239254*z.du+((-21646298)*z.joint+((-7206393)*z.x10+((-14397740)*z.x14+(14411586*z.x15+((-10826468)*z.x17+(7198664*z.x18+((-46848304)*z.x19+(1785986*z.x27+((-44831560)*z.x4+((-12413828)*z.x5+(50476106*z.x6+((-1785986)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kJA (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):J44 z:=by
 have h:=pay ⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩
 change 50819245277184+((-25410558)*z.cr+(365300436*z.db+((-91126996)*z.dt+(168543360*z.du+((-187642608)*z.joint+((-49894753)*z.x10+((-96967570)*z.x14+(16651804*z.x15+((-68753854)*z.x17+(48465009*z.x18+((-150522471)*z.x19+(1583910*z.x20+((-200000000)*z.x4+((-66306410)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h+(168543360:ℚ)*hz
theorem kJB (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):J45 z:=by
 have h:=pay ⟨100000000,206362,-100000000,28590342,21616020,6057440,-29043814,14393139,7984447,69014319,0,100000000,206362,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCz⟩⟩
 change 0xdc032600000+((-7984447)*z.cr+(107840518*z.db+((-107015070)*z.dt+(50206362*z.du+((-69014319)*z.joint+((-14295171)*z.x10+((-29043814)*z.x14+((-27673460)*z.x15+((-21616020)*z.x17+(14418726*z.x18+(19312174*z.x19+((-14393139)*z.x20+((-100000000)*z.x4+((-206362)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kJC (z:Site74) (pay:_P1 .even 64 z):J46 z:=by
 have h:=pay ⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K7t⟩⟩
 change 0xcd489a00000+((-6563435)*z.cr+(102462799*z.db+((-9916703549)*z.dt+(45628496*z.du+((-15565055)*z.joint+((-14152344)*z.x10+((-26906982)*z.x14+(2646507*z.x15+((-18946441)*z.x17+(13453466*z.x18+((-37692921)*z.x19+((-1622633)*z.x27+((-146106668)*z.x4+((-48041644)*z.x5+(94501058*z.x6+(1622633*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kJD (z:Site74) (pay:_P1 .even 64 z):J47 z:=by
 have h:=pay ⟨61962718944,19614952401,-29606339524,8499291166,6303900596,-6118975281,-8562011526,2258112930,2230349347,10,0,-3387169375,60333975,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K3B⟩⟩
 change 8914655039717376+((-4460698694)*z.cr+(63728988908*z.db+(68245222688*z.dt+(29606383524*z.du+((-20)*z.joint+((-8499291166)*z.x10+((-17124023052)*z.x14+((-369850630)*z.x15+((-12607801192)*z.x17+(8501677551*z.x18+((-20369777483)*z.x19+(4516225860*z.x27+((-123925437888)*z.x4+((-39229904802)*z.x5+(59212679048*z.x6+((-4516225860)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
