import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85BranchE32Cert1x66
import ProximityPrize.SubmissionBinaryLower.Rates85BranchE32Cert2x66
import ProximityPrize.SubmissionBinaryLower.Rates85BranchF128Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85BranchF32lowi0b068
import ProximityPrize.SubmissionBinaryLower.Rates85CaseGPay32x72p3
import ProximityPrize.SubmissionBinaryLower.Rates85CaseGPay32x72p4
import ProximityPrize.SubmissionBinaryLower.Rates85DropPrice722
import ProximityPrize.SubmissionBinaryLower.Rates85EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.Rates85EdgeRefund12x72
import ProximityPrize.SubmissionBinaryLower.Rates85EvenSpan70
import ProximityPrize.SubmissionBinaryLower.Rates85Join70A64
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Rates85LocalE64At64x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalP64At128x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofA6463x183
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofE6463x98
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG25663x141hh0u0r1
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG25663x142
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG25663x178
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG25663x262
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG25663x97y0r12
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofF12863x330
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG12863x363
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x100
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x227tr4
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x262tr2
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x419
import ProximityPrize.SubmissionBinaryLower.Rates85LocalwideB128z
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.Rates85PriceH70Other128
import ProximityPrize.SubmissionBinaryLower.Rates85ReceiptF69N1
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreGRange70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.Rates85Special
import ProximityPrize.SubmissionBinaryLower.Rates85TLongArc69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
theorem uwy (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F889 z:=by
 have h:=pay ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,(uA2k (P:=2048) (by decide))⟩
 change 7444438714720256+((-485465306)*z.cr+(42940687698*z.db+(57059314702*z.dt+(25000000800*z.du+((-32823725640)*z.joint+((-507813780)*z.sr+((-5541254825)*z.x10+((-6858177248)*z.x14+(11082508850*z.x15+((-13917491150)*z.x17+(7098218461*z.x18+((-43180727311)*z.x19+((-43750006000)*z.x4+((-11875006000)*z.x5+(49999994000*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAga (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F890 z:=by
 have h:=pay ⟨29009684881,9504843941,-18409402256,5148463509,6732603666,-9398949219,-4356385431,0,1386122637,11775164454,0,50000006000,-2772239274,100,99008760,198017520,198017520⟩ (0) ⟨by decide,by decide,by decide,uB7y⟩
 change 7474907946950400+((-2772245274)*z.cr+(42771832230*z.db+((-147723318830)*z.dt+(23762134350*z.du+((-23550328908)*z.joint+((-396035040)*z.sr+((-5148463509)*z.x10+((-8712770862)*z.x14+(5332691106*z.x15+((-13465207332)*z.x17+(7128624605*z.x18+((-31259214149)*z.x19+((-58019369762)*z.x4+((-19009687882)*z.x5+(36818804512*z.x6+((-396035040)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgb (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F891 z:=by
 have h:=pay ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ (0) ⟨by decide,by decide,by decide,(uBTo (P:=2048) (by decide))⟩
 change 7509257862066176+((-817711642)*z.back+((-2138195444)*z.cr+(30374115800*z.db+(59217499048*z.dt+(23349452090*z.du+((-10000)*z.joint+((-637519982)*z.sr+((-834826163)*z.x10+((-5355011384)*z.x14+(1669620328*z.x15+((-21679799764)*z.x17+(7160835787*z.x18+((-32179876207)*z.x19+((-24000006000)*z.x4+((-6000)*z.x5+(23999994000*z.x6+((-705115766)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyr (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F892 z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,7508089148,16151988220,-23660061368,-172718703,0,3273111490,30000005000,798963576,4605745889,-14250298934,2185075521,1156579993,1531915571,14393263⟩ (326579925) ⟨by decide,by decide,by decide,uCg6⟩
 change 7561963113106560+((-798963576)*z.back+((-3273111490)*z.cr+(31340885219*z.db+(54087932475*z.dt+(23660077368*z.du+((-30000005000)*z.joint+((-326579925)*z.mix+((-14393263)*z.sr+((-3754044574)*z.x10+((-172718703)*z.x14+(7508073148*z.x15+((-16151988220)*z.x17+(6118971058*z.x18+((-37287105574)*z.x19+((-30000003000)*z.x4+((-30000003000)*z.x5+(29999997000*z.x6+((-1531915571)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgc (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F893 z:=by
 have h:=pay ⟨27843561767,30000003000,-29999997000,6312647538,17390205442,-23702836980,782101259,0,3558134681,5000,908615435,1352544232,-15324306193,30000000100,1241315727,1691468797,352309526⟩ ⟨by decide,by decide,by decide,uCgY⟩
 change 7624939094089216+((-908615435)*z.back+((-3558134681)*z.cr+(29233399259*z.db+(62872924197*z.dt+(23702852980*z.du+((-5000)*z.joint+((-352309526)*z.sr+((-3156323769)*z.x10+(782101259*z.x14+(6312631538*z.x15+((-17390205442)*z.x17+((-7728897583)*z.x18+((-22286570935)*z.x19+((-27843561767)*z.x4+((-30000003000)*z.x5+(29999997000*z.x6+((-1691468797)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCL4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F894 z:=by
 have h:=pay ⟨27946993183,26847897382,-29999997000,5015298822,19460820723,-24476103545,-4227591501,0,30000000000,30000005000,545261953,813912350,-10390019563,100,1008593595,0,458371876⟩ (371717383) ⟨by decide,by decide,by decide,uCg8⟩
 change 7664870869363712+((-545261953)*z.back+((-30000000000)*z.cr+(33719009868*z.db+(62557643612*z.dt+(24476119545*z.du+((-30000005000)*z.joint+((-371717383)*z.mix+((-458371876)*z.sr+((-2507649411)*z.x10+((-4227591501)*z.x14+(5015282822*z.x15+((-19460820723)*z.x17+(7308805482*z.x18+((-36800191849)*z.x19+((-27946993183)*z.x4+((-26847897382)*z.x5+(29999997000*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgd (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F895 z:=by
 have h:=pay ⟨28483374605,24370909273,-39999997000,8705776228,15698283608,-24404059436,-648720163,0,40000000000,40000000120,598568751,1385242775,-14010769711,40000000010,1061478717,1133473909,54060014⟩ (391859546) ⟨by decide,by decide,by decide,uChP⟩
 change 7686338104162816+((-598568751)*z.back+((-40000000000)*z.cr+(33758556227*z.db+(61087197567*z.dt+(24404059836*z.du+((-40000000120)*z.joint+((-391859546)*z.mix+((-54060014)*z.sr+((-4352888114)*z.x10+((-648720163)*z.x14+(8705775828*z.x15+((-15698283608)*z.x17+((-12670255068)*z.x18+((-20439580196)*z.x19+((-28483374605)*z.x4+((-24370909273)*z.x5+(39999997000*z.x6+((-1133473909)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAys (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F896 z:=by
 have h:=pay ⟨28091377886,26704594742,-30444914684,6402957724,18452356975,-24855314299,-2235014276,0,4885921767,40000000120,548192364,994008374,-12788673296,10,887551958,285720709,279376785⟩ ⟨by decide,by decide,by decide,uCg4⟩
 change 7876795913074048+((-548192364)*z.back+((-4885921767)*z.cr+(33493286699*z.db+(63939955349*z.dt+(24855314699*z.du+((-40000000120)*z.joint+((-279376785)*z.sr+((-3201478862)*z.x10+((-2235014276)*z.x14+(6402957324*z.x15+((-18452356975)*z.x17+(7511843781*z.x18+((-38770115404)*z.x19+((-28091377886)*z.x4+((-26704594742)*z.x5+(30444914684*z.x6+((-285720709)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAge (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F897 z:=by
 have h:=pay ⟨21293781504,3481619456,-55705911296,14748901168,13104054480,-25078588928,-3770513616,0,5534756257,15037795328,0,3279587072,-12010397648,2915577000,724568288,136729678,156999218⟩ (485929500) ⟨by decide,by decide,by decide,uBRy⟩
 change 8273835149520896+((-5534756257)*z.cr+(46372370432*z.db+(58480278016*z.dt+(27852955648*z.du+((-15037795328)*z.joint+((-485929500)*z.mix+((-156999218)*z.sr+((-7374450584)*z.x10+((-3770513616)*z.x14+(11974534448*z.x15+((-13104054480)*z.x17+(6432667132*z.x18+((-43485790508)*z.x19+((-21293781504)*z.x4+((-3481619456)*z.x5+(55705911296*z.x6+((-136729678)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyt (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F898 z:=by
 have h:=pay ⟨30000003000,30000003000,-29766848874,9071073438,18263654589,-27334712027,-385746893,0,3728324814,5000,818312003,1624133669,-16110779707,30000000100,1293133774,1683118477,32145581⟩ (373305664) ⟨by decide,by decide,by decide,uCgj⟩
 change 8649593022553088+((-818312003)*z.back+((-3728324814)*z.cr+(36791548358*z.db+(69299096412*z.dt+(27334728027*z.du+((-5000)*z.joint+((-373305664)*z.mix+((-32145581)*z.sr+((-4535536719)*z.x10+((-385746893)*z.x14+(9071057438*z.x15+((-18263654589)*z.x17+((-6751736750)*z.x18+((-29654032715)*z.x19+((-30000003000)*z.x4+((-30000003000)*z.x5+(29766848874*z.x6+((-1683118477)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgf (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F899 z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ (1003477568) ⟨by decide,by decide,by decide,uCgl⟩
 change 8673110887996928+((-1296757304)*z.back+((-919057829)*z.cr+(26196643579*z.db+(74769441691*z.dt+(26196635579*z.du+((-30000005000)*z.joint+((-1003477568)*z.mix+((-334531139)*z.sr+(787378342*z.x10+((-1574764684)*z.x14+((-1574772684)*z.x15+((-27771392263)*z.x17+(8270960772*z.x18+((-32892807667)*z.x19+((-30000003000)*z.x4+((-30000003000)*z.x5+(29999997000*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyu (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F900 z:=by
 have h:=pay ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBGK (P:=1024) (by decide))⟩⟩
 change 9628750007238656+((-4497211400)*z.cr+(69342599990*z.db+((-143215957374)*z.dt+(30818933462*z.du+((-237465822)*z.joint+((-9355582271)*z.x10+((-18387047602)*z.x14+((-8871885922)*z.x15+((-13533223304)*z.x17+(9182691581*z.x18+((-4972143041)*z.x19+((-1425454384)*z.x27+((-46594380416)*z.x4+((-36056177672)*z.x5+(38727251558*z.x6+(1425454384*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgg (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F900 z:=by
 have h:=pay ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBGK (P:=512) (by decide))⟩⟩
 change 9628750007238656+((-4497211400)*z.cr+(69342599990*z.db+((-143215957374)*z.dt+(30818933462*z.du+((-237465822)*z.joint+((-9355582271)*z.x10+((-18387047602)*z.x14+((-8871885922)*z.x15+((-13533223304)*z.x17+(9182691581*z.x18+((-4972143041)*z.x19+((-1425454384)*z.x27+((-46594380416)*z.x4+((-36056177672)*z.x5+(38727251558*z.x6+(1425454384*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgh (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F901 z:=by
 have h:=pay ⟨30000003000,3000,-29547674549,1745606342,30000008000,-30000000000,-6229440588,0,3097632815,30000005000,1467349263,1994124966,-13601422574,30000000100,431147447,835403219,1561771521⟩ ⟨by decide,by decide,by decide,(uChE (P:=2048) (by decide))⟩
 change 10397966575450112+((-1467349263)*z.back+((-3097632815)*z.cr+(39720661272*z.db+(83273546164*z.dt+(31745614342*z.du+((-30000005000)*z.joint+((-1561771521)*z.sr+((-872803171)*z.x10+((-6229440588)*z.x14+((-8000)*z.x15+((-30000008000)*z.x17+((-5084568469)*z.x18+((-24915423531)*z.x19+((-30000003000)*z.x4+((-3000)*z.x5+(29547674549*z.x6+((-835403219)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgi (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F902 z:=by
 have h:=pay ⟨30000003000,3000,-29999997000,4629935420,30000008000,-30000000000,4629927420,0,7047605905,5000,1731496871,2597250556,-26601014847,4210821647,2001197222,1940062516,250324856⟩ (701803591) ⟨by decide,by decide,by decide,uCgh⟩
 change 11521226710882304+((-1731496871)*z.back+((-7047605905)*z.cr+(34629951420*z.db+(98695321148*z.dt+(34629943420*z.du+((-5000)*z.joint+((-701803591)*z.mix+((-250324856)*z.sr+((-2314967710)*z.x10+(4629927420*z.x14+((-8000)*z.x15+((-30000008000)*z.x17+(8880132890*z.x18+((-38880124890)*z.x19+((-30000003000)*z.x4+((-3000)*z.x5+(29999997000*z.x6+((-1940062516)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyv (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F903 z:=by
 have h:=pay ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ (276694793) ⟨by decide,by decide,by decide,uCgi⟩
 change 11762937052777984+((-2789806370)*z.back+((-5303817516)*z.cr+(35065818702*z.db+(97044936858*z.dt+(35065802702*z.du+((-60000010000)*z.joint+((-553389586)*z.mix+(56999867*z.x10+((-114015734)*z.x14+((-114031734)*z.x15+((-35179802436)*z.x17+(9557577245*z.x18+((-44509316213)*z.x19+((-60000006000)*z.x4+((-10131547404)*z.x5+(59999994000*z.x6+((-3227104606)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgj (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F904 z:=by
 have h:=pay ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩ ⟨by decide,by decide,by decide,(uASI (P:=128) (by decide))⟩
 change 11949028007119616+((-6976744186)*z.cr+(65116280270*z.db+((-65116277870)*z.dt+(40000000800*z.du+((-53953488612)*z.joint+((-387596900)*z.sr+((-9147287022)*z.x10+((-6821705426)*z.x14+(18294573244*z.x15+((-21705426756)*z.x17+(11395348627*z.x18+((-69689921871)*z.x19+((-80000006000)*z.x4+((-25116285070)*z.x5+(79999994000*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyw (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F905 z:=by
 have h:=pay ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩ ⟨by decide,by decide,by decide,(uASI (P:=512) (by decide))⟩
 change 11949444751305728+((-6976744186)*z.cr+(65116280270*z.db+((-65116277870)*z.dt+(40000000800*z.du+((-53953488612)*z.joint+((-387596900)*z.sr+((-9147287022)*z.x10+((-6821705426)*z.x14+(18294573244*z.x15+((-21705426756)*z.x17+(11395348627*z.x18+((-69689921871)*z.x19+((-80000006000)*z.x4+((-25116285070)*z.x5+(79999994000*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyx (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F906 z:=by
 have h:=pay ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩ ⟨by decide,by decide,by decide,(uASI (P:=1024) (by decide))⟩
 change 11950000410220544+((-6976744186)*z.cr+(65116280270*z.db+((-65116277870)*z.dt+(40000000800*z.du+((-53953488612)*z.joint+((-387596900)*z.sr+((-9147287022)*z.x10+((-6821705426)*z.x14+(18294573244*z.x15+((-21705426756)*z.x17+(11395348627*z.x18+((-69689921871)*z.x19+((-80000006000)*z.x4+((-25116285070)*z.x5+(79999994000*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT5 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F907 z:=by
 have h:=pay ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩ ⟨by decide,by decide,by decide,(uASI (P:=2048) (by decide))⟩
 change 11951111728050176+((-6976744186)*z.cr+(65116280270*z.db+((-65116277870)*z.dt+(40000000800*z.du+((-53953488612)*z.joint+((-387596900)*z.sr+((-9147287022)*z.x10+((-6821705426)*z.x14+(18294573244*z.x15+((-21705426756)*z.x17+(11395348627*z.x18+((-69689921871)*z.x19+((-80000006000)*z.x4+((-25116285070)*z.x5+(79999994000*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgk (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F908 z:=by
 have h:=pay ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,(uChA (P:=2048) (by decide))⟩
 change 12325225688242176+((-2155979515)*z.back+((-1767988613)*z.cr+(37274510100*z.db+(105742415778*z.dt+(37274509900*z.du+((-120)*z.joint+((-1068955042)*z.sr+(1362745150*z.x10+((-2725490500)*z.x14+((-2725490700)*z.x15+((-40000000200)*z.x17+(11750563058*z.x18+((-46299581858)*z.x19+((-29479599510)*z.x4+((-3000)*z.x5+(39999997000*z.x6+((-1201708367)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyy (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F909 z:=by
 have h:=pay ⟨34952697272,13779730243,-39999997000,10306600117,12536744275,-22843343992,-1687653692,0,5599945365,120,155490301,2781210362,-11570208831,2905037592,715289234,60291698,140637788⟩ (484172930) ⟨by decide,by decide,by decide,uChQ⟩
 change 13902608909092864+((-310980602)*z.back+((-11199890730)*z.cr+(69675196402*z.db+(101946717286*z.dt+(45686688784*z.du+((-240)*z.joint+((-968345860)*z.mix+((-281275576)*z.sr+((-10306600117)*z.x10+((-3375307384)*z.x14+(20613199434*z.x15+((-25073488550)*z.x17+(10352824931*z.x18+((-76652712349)*z.x19+((-69905394544)*z.x4+((-27559460486)*z.x5+(79999994000*z.x6+((-120583396)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL5 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F910 z:=by
 have h:=pay ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩ ⟨by decide,by decide,by decide,uCge⟩
 change 14368334437665792+((-2647240914)*z.back+((-2908824016)*z.cr+(43911699724*z.db+(123853799772*z.dt+(43911683724*z.du+((-10000)*z.joint+((-223755694)*z.sr+(895016211*z.x10+((-1790048422)*z.x14+((-1790064422)*z.x15+((-45701716146)*z.x17+(13701646107*z.x18+((-55823233409)*z.x19+((-27563877160)*z.x4+((-60000006000)*z.x5+(59999994000*z.x6+((-3391172888)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyz (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F911 z:=by
 have h:=pay ⟨30000003000,3000,-29999997000,4154545576,18670232468,-22824762044,0,0,1608989591,30000005000,1054983481,1359852959,-13968809825,30000000100,1443237485,1838072189,178776621⟩ ⟨by decide,by decide,by decide,(uCgu (P:=2048) (by decide))⟩
 change 14653270231797760+((-2109966962)*z.back+((-3217979182)*z.cr+(53958647240*z.db+(123200165276*z.dt+(45649556088*z.du+((-60000010000)*z.joint+((-357553242)*z.sr+((-4154545576)*z.x10+(8309059152*z.x15+((-37340464936)*z.x17+((-16031190275)*z.x18+((-37927392965)*z.x19+((-60000006000)*z.x4+((-6000)*z.x5+(59999994000*z.x6+((-3676144378)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgl (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F912 z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,3190796784,19386661036,-22577441820,3190788784,0,5398527700,5000,1128872591,2031975764,-17341589694,3085961213,1258625361,1000345077,176795138⟩ (514326852) ⟨by decide,by decide,by decide,uCg5⟩
 change 14838512423096576+((-2257745182)*z.back+((-10797055400)*z.cr+(45154931640*z.db+(127336827864*z.dt+(45154915640*z.du+((-10000)*z.joint+((-1028653704)*z.mix+((-353590276)*z.sr+((-3190796784)*z.x10+(6381577568*z.x14+(6381561568*z.x15+((-38773322072)*z.x17+(11064839697*z.x18+((-62601284905)*z.x19+((-60000006000)*z.x4+((-60000006000)*z.x5+(59999994000*z.x6+((-2000690154)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy0 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F913 z:=by
 have h:=pay ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ (878825125) ⟨by decide,by decide,by decide,uCgm⟩
 change 14933553263896576+((-2196235262)*z.back+((-1387066302)*z.cr+(45364347956*z.db+(129554535376*z.dt+(45364347556*z.du+((-240)*z.joint+((-1757650250)*z.mix+((-553394270)*z.sr+(1313537963*z.x10+((-2627076326)*z.x14+((-2627076726)*z.x15+((-47991423482)*z.x17+(14240485516*z.x18+((-56977755546)*z.x19+((-31440174676)*z.x4+((-31440174676)*z.x5+(59999994000*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgm (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F914 z:=by
 have h:=pay ⟨30000003000,10600397611,-29999997000,7484816471,15992632671,-23477433142,769719451,0,8024429180,27255329671,854635224,2788799831,-15090665610,3911725813,1140340250,249998776,651954285⟩ ⟨by decide,by decide,by decide,uCgX⟩
 change 15016673421395584+((-1709270448)*z.back+((-16048858360)*z.cr+(60385092324*z.db+(116279301488*z.dt+(46954898284*z.du+((-54510659342)*z.joint+((-1303908570)*z.sr+((-7484816471)*z.x10+(1539438902*z.x14+(14969600942*z.x15+((-31985265342)*z.x17+(10409220346*z.x18+((-72333687572)*z.x19+((-60000006000)*z.x4+((-21200795222)*z.x5+(59999994000*z.x6+((-499997552)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy1 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F915 z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩ ⟨by decide,by decide,by decide,uCgt⟩
 change 15104488052456192+((-1636343034)*z.back+((-7054163018)*z.cr+(61818026922*z.db+(121106903514*z.dt+(47196335844*z.du+((-60000010000)*z.joint+((-687460904)*z.sr+((-7310845539)*z.x10+(14621659080*z.x15+((-32574644766)*z.x17+(12177920365*z.x18+((-73995883291)*z.x19+((-60000006000)*z.x4+((-60000006000)*z.x5+(59999994000*z.x6+((-3078196562)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F916 z:=by
 have h:=pay ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ (343692553) ⟨by decide,by decide,by decide,uCg7⟩
 change 15358062790684160+((-1090789054)*z.back+((-1420676464)*z.cr+(67904246724*z.db+(124692254804*z.dt+(48951658298*z.du+((-60000010000)*z.joint+((-687385106)*z.mix+((-945562040)*z.sr+((-5148042627)*z.x10+((-8656503172)*z.x14+(10296053254*z.x15+((-38655573044)*z.x17+(14646101570*z.x18+((-73893781122)*z.x19+((-56230419956)*z.x4+((-53682663652)*z.x5+(59999994000*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy3 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F917 z:=by
 have h:=pay ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩ ⟨by decide,by decide,by decide,uCgs⟩
 change 15378003473327744+((-1094065774)*z.back+((-15715816674)*z.cr+(64833437956*z.db+(122371002208*z.dt+(48277813052*z.du+((-80000000240)*z.joint+((-1296220674)*z.sr+((-8308083378)*z.x10+(60541852*z.x14+(16616165956*z.x15+((-31661646296)*z.x17+(10776837701*z.x18+((-75670815909)*z.x19+((-57313659828)*z.x4+((-50471669216)*z.x5+(79999994000*z.x6+((-973883504)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL6 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F918 z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ (1004830867) ⟨by decide,by decide,by decide,uCg9⟩
 change 15487116634002432+((-1163585894)*z.back+((-1132582132)*z.cr+(69141125710*z.db+(120528865530*z.dt+(49702773238*z.du+((-10000)*z.joint+((-2009661734)*z.mix+((-47424084)*z.sr+((-5415308308)*z.x10+((-8607735856)*z.x14+(10830584616*z.x15+((-38872156622)*z.x17+(14769149779*z.x18+((-75302475633)*z.x19+((-60000006000)*z.x4+((-60000006000)*z.x5+(59999994000*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy4 (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F919 z:=by
 have h:=pay ⟨31020188877,28671698368,-32674994521,9252307227,17420862983,-26673169809,0,0,7098620893,40000000120,589436765,1624199126,-15963209875,11146319472,1091229008,855541381,602111327⟩ ⟨by decide,by decide,by decide,uCgv⟩
 change 16739756176392192+((-1178873530)*z.back+((-14197241786)*z.cr+(71850954874*z.db+(135037610302*z.dt+(53346340420*z.du+((-80000000240)*z.joint+((-1204222654)*z.sr+((-9252307227)*z.x10+(18504613652*z.x15+((-34841725966)*z.x17+(4816890403*z.x18+((-76667843673)*z.x19+((-62040377754)*z.x4+((-57343396736)*z.x5+(65349989042*z.x6+((-1711082762)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT6 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F920 z:=by
 have h:=pay ⟨30438450427,30438450427,-32104143378,7166552869,19053318788,-26219871258,-5273189846,0,1453037005,40000000120,689006442,990446953,-10741994980,10,1165195095,0,0⟩ (1013535800) ⟨by decide,by decide,by decide,uChH⟩
 change 16793213016593856+((-1378012884)*z.back+((-2906074010)*z.cr+(77319228744*z.db+(128477956700*z.dt+(52439743314*z.du+((-80000000240)*z.joint+((-2027071600)*z.mix+((-7166552869)*z.x10+((-10546379692)*z.x14+(14333104940*z.x15+((-38106637576)*z.x17+(16015184816*z.x18+((-82788032272)*z.x19+((-60876900854)*z.x4+((-60876900854)*z.x5+(64208286756*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy5 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F921 z:=by
 have h:=pay ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,uCg0⟩
 change 17030592123330560+((-782614826)*z.back+((-11384641226)*z.cr+(77693211234*z.db+(136016682574*z.dt+(54960612876*z.du+((-80000000240)*z.joint+((-638155140)*z.sr+((-8813678525)*z.x10+((-5105241308)*z.x14+(17627356248*z.x15+((-37333255826)*z.x17+(16241405747*z.x18+((-88829374069)*z.x19+((-55632245706)*z.x4+((-50269215364)*z.x5+(79999994000*z.x6+((-204302574)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy6 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F922 z:=by
 have h:=pay ⟨60000003000,39260529316,-59999997000,13823468743,16176531657,-30000000000,-5116928808,0,5294391556,52317880915,0,60000000200,-12058671158,10,808671358,0,294132864⟩ ⟨by decide,by decide,by decide,uCDt⟩
 change 18010128929816064+((-10588783112)*z.cr+(97880795902*z.db+((-97880793502)*z.dt+(60000000800*z.du+((-104635761830)*z.joint+((-588265728)*z.sr+((-13823468743)*z.x10+((-10233857616)*z.x14+(27646936686*z.x15+((-32353063314)*z.x17+(17175599956*z.x18+((-104822536642)*z.x19+((-120000006000)*z.x4+((-78521058632)*z.x5+(119999994000*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F923 z:=by
 have h:=pay ⟨40000003000,28980354650,-39999997000,12708981370,19810349184,-32519330154,-7298116980,0,49389897,120,289459795,370338461,-10822990459,10,1160958962,0,29907432⟩ (984997987) ⟨by decide,by decide,by decide,uChI⟩
 change 19001432655330432+((-578919590)*z.back+((-98779794)*z.cr+(105052857808*z.db+(153620432780*z.dt+(65038661108*z.du+((-240)*z.joint+((-1969995974)*z.mix+((-59814864)*z.sr+((-12708981370)*z.x10+((-14596233960)*z.x14+(25417961940*z.x15+((-39620698368)*z.x17+(18121107429*z.x18+((-108577729677)*z.x19+((-80000006000)*z.x4+((-57960709300)*z.x5+(79999994000*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F924 z:=by
 have h:=pay ⟨40000003000,40000003000,-34095855828,11492019193,19004005358,-30496024150,-1724049067,0,3884337939,35590172436,863997810,4293873037,-16695680471,2615101080,1270249949,1833483167,28010790⟩ (390808951) ⟨by decide,by decide,by decide,uChM⟩
 change 19314648912031360+((-1727995620)*z.back+((-7768675878)*z.cr+(87424185622*z.db+(139368518638*z.dt+(60992049102*z.du+((-71180344872)*z.joint+((-781617902)*z.mix+((-56021580)*z.sr+((-11492019193)*z.x10+((-3448098134)*z.x14+(22984037584*z.x15+((-38008010716)*z.x17+(15804628458*z.x18+((-99780714342)*z.x19+((-80000006000)*z.x4+((-80000006000)*z.x5+(68191711656*z.x6+((-3666966334)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy8 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F925 z:=by
 have h:=pay ⟨40000003000,40000003000,-30861891746,5084580538,24392237421,31073967591,-10885502214,798575016,4881713837,120,775158632,200,-7552515981,10,0,1122967437,464845986⟩ (0) ⟨by decide,by decide,by decide,uChK⟩
 change 19333663366840320+((-1550317264)*z.back+((-9763427674)*z.cr+(90893801422*z.db+(144920741450*z.dt+(58953635918*z.du+((-240)*z.joint+((-929691972)*z.sr+((-5084580538)*z.x10+((-21771004428)*z.x14+((-110932410024)*z.x15+((-48784474842)*z.x17+(18438018185*z.x18+(154642327021*z.x19+(1597150032*z.x27+((-80000006000)*z.x4+((-80000006000)*z.x5+(61723783492*z.x6+((-1597150032)*z.x8+((-2245934874)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgn (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F926 z:=by
 have h:=pay ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgx⟩⟩
 change 19452390414483456+((-2019024548)*z.back+((-13980826816)*z.cr+(115368192442*z.db+(125528427990*z.dt+(60224155308*z.du+((-80000000240)*z.joint+((-9020773236)*z.x10+((-37102490662)*z.x14+(18041545672*z.x15+((-42182608836)*z.x17+(18551245131*z.x18+((-96816945311)*z.x19+(4747365606*z.x27+((-55144042734)*z.x4+((-6000)*z.x5+(79999994000*z.x6+((-4747365606)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F927 z:=by
 have h:=pay ⟨39714910632,36873116209,-39999997000,8284590393,24361047236,-32645637229,-6139042981,0,666541294,120,724176780,1538013656,-12866292612,10,1227671252,0,0⟩ (1325934634) ⟨by decide,by decide,by decide,uChN⟩
 change 19928695916685824+((-1448353560)*z.back+((-1333082588)*z.cr+(94138542006*z.db+(160874504402*z.dt+(65291275258*z.du+((-240)*z.joint+((-2651869268)*z.mix+((-8284590393)*z.x10+((-12278085962)*z.x14+(16569179986*z.x15+((-48722094472)*z.x17+(19005335583*z.x18+((-100865790027)*z.x19+((-79429821264)*z.x4+((-73746232418)*z.x5+(79999994000*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgo (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F928 z:=by
 have h:=pay ⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩ ⟨by decide,by decide,by decide,(uCg1 (P:=2048) (by decide))⟩
 change 20357605206388736+((-2263470596)*z.back+((-24000000000)*z.cr+(62646570124*z.db+(181161433240*z.dt+(62646569724*z.du+((-240)*z.joint+((-1043614418)*z.sr+((-2093377763)*z.x10+(4186755126*z.x14+(4186754726*z.x15+((-58459814198)*z.x17+((-20591185695)*z.x18+((-46242137955)*z.x19+((-76465193794)*z.x4+((-80000006000)*z.x5+(79999994000*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAzA (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F929 z:=by
 have h:=pay ⟨40000003000,40000003000,-39999997000,14665598443,18249581226,-32915179269,-19454822929,602620952,5960015932,120,516898034,200,22967305,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgy⟩⟩
 change 20375777442791424+((-1033796068)*z.back+((-11920031864)*z.cr+(134071202082*z.db+(129250234470*z.dt+(65830359338*z.du+((-240)*z.joint+((-14665598443)*z.x10+((-38909645858)*z.x14+(29331196086*z.x15+((-36499162452)*z.x17+(19431855624*z.x18+((-114593410248)*z.x19+(1205241904*z.x27+((-80000006000)*z.x4+((-80000006000)*z.x5+(79999994000*z.x6+((-1205241904)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL7 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F930 z:=by
 have h:=pay ⟨38717187836,36038145641,-39999997000,8026177800,24730493703,-32756671103,-1650618020,0,8087457806,30995242319,732259644,3265364244,-18007603139,10,1132126749,0,449303211⟩ ⟨by decide,by decide,by decide,uCg3⟩
 change 20613283822243456+((-1464519288)*z.back+((-16174915612)*z.cr+(84866934646*z.db+(164124980402*z.dt+(65513343006*z.du+((-61990484638)*z.joint+((-898606422)*z.sr+((-8026177800)*z.x10+((-3301236040)*z.x14+(16052354800*z.x15+((-49460987406)*z.x17+(19658221149*z.x18+((-101223918155)*z.x19+((-77434375672)*z.x4+((-72076291282)*z.x5+(79999994000*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgp (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F931 z:=by
 have h:=pay ⟨40000003000,16341214572,-39999997000,9689104149,21744602718,31433706467,206204487,0,9476556034,120,1097540355,2195080901,-20094063849,4845650084,1531073502,0,206182762⟩ (807608346) ⟨by decide,by decide,by decide,uChJ⟩
 change 20854030007072640+((-2195080710)*z.back+((-18953112068)*z.cr+(81833213058*z.db+(160856118274*z.dt+(62867413734*z.du+((-240)*z.joint+((-1615216692)*z.mix+((-412365524)*z.sr+((-9689104149)*z.x10+(412408974*z.x14+((-106356618370)*z.x15+((-43489205436)*z.x17+(15042209278*z.x18+(154181822026*z.x19+((-80000006000)*z.x4+((-32682429144)*z.x5+(79999994000*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgq (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F932 z:=by
 have h:=pay ⟨50000003000,50000003000,-47214168786,20573774918,18453357118,-39027116036,-5818416474,0,4707940323,5000,0,50000006000,-16147732412,2652531269,1562500000,541274433,182509688⟩ (442088528) ⟨by decide,by decide,by decide,uB7x⟩
 change 23033226534286336+((-9415880646)*z.cr+(130838646856*z.db+((-18621614568)*z.dt+(78054264072*z.du+((-10000)*z.joint+((-884177056)*z.mix+((-365019376)*z.sr+((-20573774918)*z.x10+((-11636832948)*z.x14+(41147517836*z.x15+((-36906714236)*z.x17+(19313617617*z.x18+((-138515367525)*z.x19+((-100000006000)*z.x4+((-100000006000)*z.x5+(94428337572*z.x6+((-1082548866)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgr (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F933 z:=by
 have h:=pay ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ (746032205) ⟨by decide,by decide,by decide,uCgg⟩
 change 23066287332463616+((-3392946534)*z.back+((-15284165260)*z.cr+(69462449198*z.db+(197744437806*z.dt+(69462433198*z.du+((-10000)*z.joint+((-1492064410)*z.mix+((-559774802)*z.sr+((-4731208599)*z.x10+(9462401198*z.x14+((-16000)*z.x15+((-60000016000)*z.x17+((-8004216575)*z.x18+((-51995767425)*z.x19+((-48365793736)*z.x4+((-60000006000)*z.x5+(51857224462*z.x6+((-3374630938)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAzB (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F934 z:=by
 have h:=pay ⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩ ⟨by decide,by decide,by decide,(uChB (P:=2048) (by decide))⟩
 change 25982905572466688+((-5394749368)*z.back+((-6053521350)*z.cr+(93371182516*z.db+(211187455188*z.dt+(80177869026*z.du+((-240)*z.joint+((-88934313)*z.x10+((-13015444864)*z.x14+((-400)*z.x15+((-80000000400)*z.x17+(24774120987*z.x18+((-104774120587)*z.x19+((-80000006000)*z.x4+((-6000)*z.x5+(79999994000*z.x6+((-8692169454)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAw (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F935 z:=by
 have h:=pay ⟨149575262208,149575262208,-419873515520,92387985840,117548771920,-209936757760,-57187276368,0,4073727925,144985747456,0,0,-62133052084,0,5909514496,117893546,4237923718⟩ ⟨by decide,by decide,by decide,uBR7⟩
 change 62559729199153152+((-4073727925)*z.cr+(359512019968*z.db+(480235011072*z.dt+(209936757760*z.du+((-144985747456)*z.joint+((-4237923718)*z.sr+((-46193992920)*z.x10+((-57187276368)*z.x14+(92387985840*z.x15+((-117548771920)*z.x17+(59660164226*z.x18+((-361984907826)*z.x19+((-149575262208)*z.x4+((-149575262208)*z.x5+(419873515520*z.x6+((-117893546)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzC (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F936 z:=by
 have h:=pay ⟨404487143022,315840841210,-377297391341,142348376383,106352149241,-109509867761,-142035131730,0,35369747836,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uChT⟩⟩
 change 148934623997460480+((-70739495672)*z.cr+(1066168067474*z.db+(923436113518*z.dt+(497401051248*z.du+((-4000)*z.joint+((-142348376383)*z.x10+((-284070263460)*z.x14+(6315437040*z.x15+((-212704298482)*z.x17+(142035125730*z.x18+((-367370298292)*z.x19+((-808974286044)*z.x4+((-631681682420)*z.x5+(754594782682*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAzD (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F937 z:=by
 have h:=pay ⟨404315577830,315755069231,-303812053970,142075992713,106556994035,-35518996678,-142075986713,0,35518996678,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uChS⟩⟩
 change 148977463552114688+((-71037993356)*z.cr+(1065569932348*z.db+(923493937636*z.dt+(497265973496*z.du+((-4000)*z.joint+((-142075992713)*z.x10+((-284151973426)*z.x14+((-142075994714)*z.x15+((-213113988070)*z.x17+(142075980713*z.x18+((-71037979355)*z.x19+((-808631155660)*z.x4+((-631510138462)*z.x5+(607624107940*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT8 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F938 z:=by
 have h:=pay ⟨1261226765088,1261226765088,-1186755644160,415232635932,567549738372,-982782374304,-260005554148,69611097696,10368723011,0,0,0,-286442990784,0,39413336409,0,0⟩ (21464940858) ⟨by decide,by decide,by decide,uB7v⟩
 change 286497045338690960+((-10368723011)*z.cr+(1658020564384*z.db+(2273108932832*z.dt+(982782374304*z.du+((-21464940858)*z.mix+((-207616317966)*z.x10+((-260005554148)*z.x14+(415232635932*z.x15+((-567549738372)*z.x17+(273224272466*z.x18+((-1671239282702)*z.x19+(69611097696*z.x27+((-1261226765088)*z.x4+((-1261226765088)*z.x5+(1186755644160*z.x6+((-69611097696)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzE (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F939 z:=by
 have h:=pay ⟨48595782181440,48595782181440,-81784100749184,13465480935724,27426569438868,-40892050374592,-12067777119508,0,4561084674908,81784100749184,743952391168,1096001290560,-13132816848238,0,855670904869,751417289778,1242646893238⟩ ⟨by decide,by decide,by decide,uBSg⟩
 change 13212396391630570656+((-743952391168)*z.back+((-4561084674908)*z.cr+(66425308429824*z.db+(94950890487424*z.dt+(40892050374592*z.du+((-81784100749184)*z.joint+((-1242646893238)*z.sr+((-6732740467862)*z.x10+((-12067777119508)*z.x14+(13465480935724*z.x15+((-27426569438868)*z.x17+(12600296983873*z.x18+((-66957828294189)*z.x19+((-48595782181440)*z.x4+((-48595782181440)*z.x5+(81784100749184*z.x6+((-751417289778)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzF (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F940 z:=by
 have h:=pay ⟨714409930403648,714409930403648,-1301995009454720,241962165294188,409035339433172,-650997504727360,-21449742927508,0,175427333388497,1301995009454720,14548323296192,35848894991328,-383120178704458,86946883270548,32870232494305,11424013516956,14491147211758⟩ ⟨by decide,by decide,by decide,uBQf⟩
 change 212112206920020007968+((-14548323296192)*z.back+((-175427333388497)*z.cr+(914409412949056*z.db+(1617882815977728*z.dt+(650997504727360*z.du+((-1301995009454720)*z.joint+((-14491147211758)*z.sr+((-120981082647094)*z.x10+((-21449742927508)*z.x14+(241962165294188*z.x15+((-409035339433172)*z.x17+(158811519180709*z.x18+((-1051771189202257)*z.x19+((-714409930403648)*z.x4+((-714409930403648)*z.x5+(1301995009454720*z.x6+((-11424013516956)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgs (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F941 z:=by
 have h:=pay ⟨1481648185170304,1481648185170304,-3745934364586432,1093734486230700,779232696062516,-1872967182293216,-387913698939604,0,140851345063102,2028185468637632,0,195659498561456,-686194123013740,107451698555506,58530224446663,78625447542046,14413125506730⟩ ⟨by decide,by decide,by decide,uBQn⟩
 change 563143714723457112288+((-140851345063102)*z.cr+(3354615367463520*z.db+(3745934364586432*z.dt+(1872967182293216*z.du+((-2028185468637632)*z.joint+((-14413125506730)*z.sr+((-546867243115350)*z.x10+((-387913698939604)*z.x14+(1093734486230700*z.x15+((-779232696062516)*z.x17+(483328061698919*z.x18+((-3450029730222835)*z.x19+((-1481648185170304)*z.x4+((-1481648185170304)*z.x5+(3745934364586432*z.x6+((-78625447542046)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAT9 (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F942 z:=by
 have h:=pay ⟨5204537013636096,0,-17373441965995008,4363690714208268,4323030268789236,-8686720982997504,-840846299427828,0,2635898621782492,-23161715200,0,1741091984680704,-4101180009926755,1270110613619988,234017158117317,0,211685102269998⟩ ⟨by decide,by decide,by decide,uBQl⟩
 change 5182329812927703356416+((-5271797243564984)*z.cr+(27782515993267200*z.db+(34746883931990016*z.dt+(17373441965995008*z.du+(46323430400*z.joint+((-423370204539996)*z.sr+((-4363690714208268)*z.x10+((-1681692598855656)*z.x14+(8727381428416536*z.x15+((-8646060537578472)*z.x17+(3671915695734595*z.x18+((-29772739090146139)*z.x19+((-10409074027272192)*z.x4+(34746883931990016*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xu58k21:EvenRules53 32 ⟨17178748,12111429,-10545416,5620871,6458650,-11572386,-7364018,325971,2648636,18951426,285021,-167538,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with Z0|Z0|Z0
  ·rcases ubS h.q.hp (by decide) (3) with Z10|Z10
   ·rcases ubS h.q.hp (by decide) (1) with Z20|Z20
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·rcases ubS h.modT (by decide) (0) with Z40|Z40
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,uk,ay,ez,ezr,az,Z0,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pos,uk,ez,erz,Z20,Z30,Z40,Z50]
      ·rcases ubS h.q.hp (by decide) (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ez,erz,Z0,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ay,az,Z0,Z40,Z50]
     ·rcases ubS h.q.hp (by decide) (0) with Z40|Z40
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
       ·rcases step53 i (0) with Z60|Z60
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.pay.pos,un,ut,yn,erz,Z0,Z40,Z60]
        ·rcases step53 k (-1) with Z70|Z70
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,Z0,Z31,Z60,Z70]
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ez,Z0,Z40,Z60,Z70]
       ·rcases step53 i (0) with Z60|Z60
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.limit,un,ut,ya,erz,Z0,Z40,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,Z0,Z50,Z60]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z50|Z50
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,ay,Z0,Z31,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,un,ut,erz,Z40,Z50]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·rcases ubS h.q.hp (by decide) (0) with Z50|Z50
       ·linarith only[h.q.he.2,Z0,Z31,Z32,Z50]
       ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,un,ut,ay,ez,erz,az,Z0,Z40,Z50]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,ya,Z0,Z31,Z40]
     ·rcases ubS h.q.hp (by decide) (0) with Z40|Z40
      ·linarith only[h.q.he.2,Z0,Z31,Z32,Z40]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z50|Z50
       ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pos,un,ut,ay,ez,az,Z0,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,un,ut,erz,Z40,Z50]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·rcases ubS h.q.hp (by decide) (0) with Z50|Z50
       ·linarith only[h.q.he.2,Z0,Z31,Z32,Z50]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,ay,ez,az,Z0,Z40,Z50]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,un,ut,ya,Z0,Z31,Z40]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·rcases ubS h.q.hp (by decide) (0) with Z50|Z50
       ·linarith only[h.q.he.2,Z0,Z31,Z32,Z50]
       ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,un,ut,ay,az,Z0,Z31,Z33,Z40,Z50]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,ya,erz,az,Z31,Z40]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·rcases ubS h.q.hp (by decide) (0) with Z50|Z50
       ·linarith only[h.q.he.2,Z0,Z31,Z32,Z50]
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,ay,Z0,Z31,Z33,Z40,Z50]
      ·rcases step53 p (4) with Z50|Z50
       ·linarith only[h.q.hv.1,h.b0,h.so,ya,ez,Z0,Z20,Z31,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ya,erz,az,Z31,Z40,Z50]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,Z0,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,Z0,Z10]
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (33) with Z10|Z10
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,hz.hw,Z0]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (35) with Z20|Z20
    ·rcases ubV hb0 (by decide) (1) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,h.limit,un,ya,ez,erz,Z10,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,h.pay.floor,un,ay,ez,erz,az,Z20,Z30]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,un,ya,ez,erz,Z20]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,kwz,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.cash67 with Z0|⟨Z0,Z1⟩
  ·rcases ubV hb0 (by decide) (0) with Z10|Z10
   ·rcases step53 i (0) with Z20|Z20
    ·rcases step53 k (0) with Z30|Z30
     ·rcases ubV hb0 (by decide) (-1) with Z40|Z40
      ·linarith only[h.q.hc,h.q.he.1,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,Z30,Z40]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,Z20,Z30]
       ·linarith only[h.q.hv.1,h.b0,h.so,h.limit,ya,Z20,Z30,Z40,Z50]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,un,ut,yn,hg,ie,Z10,Z30]
      ·rcases ubS h.q.hp (by decide) (0) with Z50|Z50
       ·linarith only[h.q.he.2,h.limit,ya,Z20,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,un,ut,hg,ie,Z10,Z30,Z40]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,re,un,ut,yn,hg,ie,Z10,Z20]
   ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,un,ut,yn,hg,ie,hw,Z10]
  ·rcases ubV hb0 (by decide) (0) with Z10|Z10
   ·rcases ubS h.modT (by decide) (0) with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,uv,av,uk,ay,hg,Z0,Z10,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.so,h.pay.pos,un,yn,hg,Z10,Z20]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,yn,hg,ie,hw,Z0,Z10]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with Z0|Z0
  ·rcases ubS h.q.hp (by decide) (12) with Z10|Z10
   ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,ie,high.eq,la,Z0,Z10]
   ·rcases step53 e (0) with Z20|Z20
    ·rcases step53 k (19) with Z30|Z30
     ·rcases ubV hb0 (by decide) (1) with Z40|Z40
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,hw,high.eq,Z20,Z40]
      ·linarith only[h.q.hv.1,h.b0,h.so,ie,Z10,Z20,Z30,Z40]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·rcases h.bucket hg with Z50|⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51⟩
       ·rcases ubS h.q.hp (by decide) (13) with Z60|Z60
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,Z0,Z20,Z30,Z60]
        ·rcases ubV hb0 (by decide) (1) with Z70|Z70
         ·linarith only[hw,Z30,Z70]
         ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,ie,high.eq,Z40,Z50,Z60,Z70]
       ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,ie,hw,high.eq,Z0,Z20,Z50]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,Z0,Z50]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,Z0,Z50]
      ·rcases ubS h.q.hp (by decide) (14) with Z50|Z50
       ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ya,cm,hg,ie,high.eq,Z0,Z40]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with Z60|Z60
        ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,ie,high.eq,Z0,Z50,Z60]
        ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ya,cm,hg,ie,high.eq,Z0,Z60]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z30|Z30
     ·rcases step53 k (19) with Z40|Z40
      ·rcases ubV hb0 (by decide) (1) with Z50|Z50
       ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,cm,hg,hw,high.eq,la,Z20,Z50]
       ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,ay,cm,hg,high.eq,Z0,Z10,Z20,Z40]
      ·rcases h.bucket hg with Z50|⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51⟩
       ·rcases ubS h.q.hp (by decide) (13) with Z60|Z60
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z70|Z70
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,Z10,Z20,Z40,Z50,Z70]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,Z0,Z10,Z20,Z40,Z70]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,Z20,Z30,Z40,Z50,Z60]
       ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hw,high.eq,la,Z0,Z20,Z50,Z51]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,Z0,Z50]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,Z0,Z50]
     ·rcases ubS h.q.hp (by decide) (13) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,Z0,Z30,Z40]
      ·rcases h.bucket hg with Z50|⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51⟩
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with Z60|Z60
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,Z20,Z40,Z50,Z60]
        ·rcases ubS h.q.hp (by decide) (14) with Z70|Z70
         ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,hg,high.eq,Z0,Z20,Z60,Z70]
         ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,Z0,Z20,Z50,Z70]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hw,high.eq,Z0,Z30,Z50]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hw,high.eq,Z0,Z30,Z50]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hw,high.eq,Z0,Z30,Z50]
  ·rcases h.bucket hg with Z10|⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11⟩
   ·rcases h.ubv high.toHigh53 with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (11) with Z40|Z40
      ·rcases ubS h.modT (by decide) (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,av,ay,ie,high.eq,lm,Z0,Z10,Z20,Z31,Z40,Z50]
       ·rcases ubS h.q.hp (by decide) (10) with Z60|Z60
        ·rcases ubS h.modT (by decide) (12) with Z70|Z70
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,un,yn,ie,high.eq,high.w2,Z0,Z10,Z31,Z60,Z70]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pos,un,yn,hg,ie,high.w2,Z0,Z60,Z70]
        ·rcases ubS h.modT (by decide) (10) with Z70|Z70
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z80|Z80
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,Z0,Z10,Z31,Z60,Z70,Z80]
          ·linarith only[h.q.hc,h.bi,un,ya,ie,high.eq,high.w2,lm,Z0,Z10,Z31,Z40,Z70,Z80]
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z80|Z80
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,Z0,Z10,Z31,Z60,Z80]
          ·rcases ubS h.modT (by decide) (11) with Z90|Z90
           ·rcases step53 i (0) with Z100|Z100
            ·rcases h.fix with Z110|⟨Z110,Z111,Z112⟩
             ·linarith only[un,Z70,Z110]
             ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ya,high.eq,lm,Z0,Z10,Z40,Z70,Z80,Z100,Z111]
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,lm,Z0,Z10,Z31,Z40,Z90,Z100]
           ·rcases step53 i (0) with Z100|Z100
            ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ya,high.eq,high.w2,lm,Z0,Z10,Z40,Z80,Z90,Z100]
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ay,ie,high.eq,lm,Z0,Z10,Z40,Z90,Z100]
      ·rcases ubS h.modT (by decide) (10) with Z50|Z50
       ·rcases ubS h.modT (by decide) (0) with Z60|Z60
        ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,high.eq,high.w5,Z0,Z10,Z20,Z31,Z40,Z60]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with Z70|Z70
         ·rcases step53 p (342) with Z80|Z80
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,Z0,Z10,Z31,Z40,Z50,Z70]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,Z0,Z10,Z40,Z60,Z70,Z80]
         ·rcases ubV hb0 (by decide) (3) with Z80|Z80
          ·rcases ubS h.q.hp (by decide) (12) with Z90|Z90
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ya,ie,high.eq,high.w5,Z0,Z10,Z31,Z50,Z70,Z90]
           ·rcases ubS h.modT (by decide) (1) with Z100|Z100
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,high.w5,Z0,Z10,Z31,Z90,Z100]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,high.w5,Z0,Z10,Z31,Z50,Z90]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ya,ie,high.eq,high.w5,Z10,Z31,Z50,Z70,Z80]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with Z60|Z60
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,Z0,Z10,Z40,Z50,Z60]
        ·rcases ubS h.q.hp (by decide) (12) with Z70|Z70
         ·rcases step53 e (0) with Z80|Z80
          ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,Z60,Z70,Z80]
          ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.pay.floor,un,high.eq,high.w5,Z0,Z10,Z31,Z40,Z60,Z80]
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (4) with Z80|Z80
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,Z0,Z10,Z50,Z70]
          ·rcases ubS h.q.hp (by decide) (13) with Z90|Z90
           ·rcases ubS h.modT (by decide) (11) with Z100|Z100
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ya,ie,high.eq,high.w5,Z0,Z10,Z31,Z80,Z90,Z100]
            ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,ya,ie,high.eq,high.w5,Z0,Z10,Z80,Z90,Z100]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,Z0,Z10,Z50,Z90]
    ·rcases ubS h.q.hp (by decide) (10) with Z30|Z30
     ·rcases step53 b (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,un,ut,yn,ie,high.eq,high.w2,Z0,Z10,Z23,Z30,Z40]
      ·rcases step53 p (53) with Z50|Z50
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,Z0,Z10,Z21,Z23,Z30,Z50]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,yn,hg,high.w2,Z0,Z21,Z30,Z50]
     ·rcases h.ueM high.toHigh53 with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[Z20,Z40]
      ·rcases step53 p (79) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ut,yn,ie,high.eq,Z0,Z10,Z23,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,yn,ie,high.eq,Z0,Z10,Z21,Z30,Z40,Z50]
      ·rcases ubS h.q.hp (by decide) (11) with Z50|Z50
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
        ·linarith only[ay,Z41,Z60]
        ·rcases step53 i (0) with Z70|Z70
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ut,hg,high.eq,Z0,Z22,Z41,Z43,Z50,Z60,Z70]
         ·linarith only[h.q.hc,h.q.hv.2,h.bi,un,ut,ie,high.eq,Z0,Z10,Z21,Z30,Z43,Z60,Z70]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z60|Z60
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,ay,ie,high.eq,Z0,Z10,Z43,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ie,high.eq,Z0,Z10,Z21,Z22,Z43,Z50,Z60]
      ·rcases ubS h.q.hp (by decide) (11) with Z50|Z50
       ·linarith only[h.q.hc,h.bi,un,ut,ay,ie,high.eq,Z0,Z10,Z21,Z22,Z41,Z43,Z50]
       ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ay,ie,high.eq,Z0,Z10,Z21,Z22,Z43,Z50]
    ·rcases h.ueM high.toHigh53 with ⟨Z30,Z31⟩|Z30|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (10) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,high.w2,lm,Z21,Z40]
      ·linarith only[h.q.hi,high.eq,high.w2,Z10,Z21,Z22,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ay,ie,high.eq,Z0,Z10,Z21,Z31,Z32,Z33]
     ·rcases step53 p (54) with Z40|Z40
      ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with Z50|Z50|Z50
       ·rcases ubS h.q.hp (by decide) (13) with Z60|Z60
        ·rcases ubS h.q.hp (by decide) (12) with Z70|Z70
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with Z80|Z80
          ·rcases ubS h.q.hp (by decide) (11) with Z90|Z90
           ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z100|Z100
            ·rcases ubS h.q.hp (by decide) (10) with Z110|Z110
             ·linarith only[h.q.he.2,h.q.hv.2,hg,lm,Z21,Z31,Z110]
             ·rcases step53 i (0) with Z120|Z120
              ·rcases h.vCases with Z130|⟨Z130,Z131,Z132,Z133,Z134,Z135⟩
               ·linarith only[h.q.he.2,ay,high.eq,high.w5,Z0,Z10,Z33,Z40,Z100,Z120,Z130]
               ·linarith only[Z31,Z131]
              ·linarith only[h.q.he.2,h.q.hv.2,Z21,Z120]
            ·linarith only[h.q.he.2,h.q.hv.2,ya,hg,lm,Z21,Z90,Z100]
           ·linarith only[h.q.hi,ay,ie,high.eq,Z0,Z10,Z21,Z33,Z40,Z80,Z90]
          ·rcases ubS h.q.hp (by decide) (11) with Z90|Z90
           ·linarith only[h.q.he.2,h.q.hv.2,ya,hg,lm,Z21,Z80,Z90]
           ·rcases step53 i (0) with Z100|Z100
            ·rcases step53 e (0) with Z110|Z110
             ·linarith only[h.q.hi,ie,Z21,Z110]
             ·rcases step53 k (27) with Z120|Z120
              ·linarith only[high.w5,Z0,Z10,Z90,Z100,Z110,Z120]
              ·rcases h.vCases with Z130|⟨Z130,Z131,Z132,Z133,Z134,Z135⟩
               ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.eq,Z10,Z20,Z33,Z50,Z70,Z80,Z100,Z120,Z130]
               ·linarith only[ya,Z80,Z131]
            ·linarith only[h.q.he.2,h.q.hv.2,Z21,Z100]
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (4) with Z80|Z80
          ·rcases h.vCases with Z90|⟨Z90,Z91,Z92,Z93,Z94,Z95⟩
           ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ay,high.eq,Z0,Z10,Z21,Z33,Z70,Z80,Z90]
           ·linarith only[high.eq,high.w2,Z0,Z10,Z20,Z21,Z33,Z40,Z50,Z70,Z91]
          ·rcases step53 i (0) with Z90|Z90
           ·rcases step53 e (0) with Z100|Z100
            ·linarith only[ya,hg,ie,high.eq,Z20,Z21,Z50,Z60,Z80,Z100]
            ·rcases step53 k (27) with Z110|Z110
             ·linarith only[high.w5,Z0,Z10,Z70,Z90,Z100,Z110]
             ·rcases ubV hb0 (by decide) (3) with Z120|Z120
              ·rcases h.vCases with Z130|⟨Z130,Z131,Z132,Z133,Z134,Z135⟩
               ·linarith only[h.q.hc,h.b0,h.bi,h.pay.floor,un,ut,ya,hg,Z60,Z80,Z100,Z110,Z120,Z130]
               ·linarith only[ya,Z80,Z131]
              ·linarith only[h.q.he.2,h.q.hv.2,high.w5,lm,Z10,Z33,Z40,Z60,Z90,Z120]
           ·linarith only[h.q.he.2,h.q.hv.2,Z21,Z90]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (6) with Z70|Z70
         ·rcases step53 e (0) with Z80|Z80
          ·linarith only[h.q.hi,ie,Z21,Z80]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.floor,un,ut,uv,ay,high.eq,Z0,Z10,Z60,Z70,Z80]
         ·rcases ubS h.q.hp (by decide) (14) with Z80|Z80
          ·rcases step53 i (0) with Z90|Z90
           ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,Z70,Z80,Z90]
           ·linarith only[h.q.he.2,h.q.hv.2,Z21,Z90]
          ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (8) with Z90|Z90
           ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (7) with Z100|Z100
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.floor,un,ut,ay,ie,high.eq,Z0,Z10,Z21,Z80,Z100]
            ·rcases step53 i (0) with Z110|Z110
             ·rcases step53 e (0) with Z120|Z120
              ·linarith only[h.q.hi,ie,Z21,Z120]
              ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.bi,h.pay.floor,un,ut,ay,high.eq,Z0,Z10,Z80,Z90,Z120]
             ·linarith only[h.q.he.2,h.q.hv.2,Z21,Z110]
           ·rcases h.vCases with Z100|⟨Z100,Z101,Z102,Z103,Z104,Z105⟩
            ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,ut,ya,high.eq,high.w5,Z0,Z10,Z21,Z90,Z100]
            ·linarith only[ya,Z90,Z101]
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with Z60|Z60|Z60
        ·rcases ubS h.q.hp (by decide) (12) with Z70|Z70
         ·rcases ubS h.q.hp (by decide) (11) with Z80|Z80
          ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z90|Z90
           ·linarith only[ay,Z31,Z90]
           ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z100|Z100
            ·rcases step53 i (0) with Z110|Z110
             ·rcases h.vCases with Z120|⟨Z120,Z121,Z122,Z123,Z124,Z125⟩
              ·linarith only[h.q.he.2,ay,high.eq,high.w5,Z0,Z10,Z33,Z40,Z100,Z110,Z120]
              ·linarith only[Z31,Z121]
             ·linarith only[h.q.he.2,h.q.hv.2,Z21,Z110]
            ·linarith only[h.q.he.2,h.q.hv.2,ya,hg,lm,Z21,Z80,Z100]
          ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with Z90|Z90
           ·linarith only[h.q.hi,ay,ie,high.eq,Z0,Z10,Z21,Z33,Z40,Z80,Z90]
           ·rcases step53 e (0) with Z100|Z100
            ·linarith only[h.q.hi,ie,Z21,Z100]
            ·rcases step53 i (0) with Z110|Z110
             ·rcases step53 k (27) with Z120|Z120
              ·linarith only[high.w5,Z0,Z10,Z80,Z100,Z110,Z120]
              ·rcases h.vCases with Z130|⟨Z130,Z131,Z132,Z133,Z134,Z135⟩
               ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.eq,Z10,Z20,Z33,Z60,Z70,Z90,Z110,Z120,Z130]
               ·linarith only[ya,Z90,Z131]
             ·linarith only[h.q.he.2,h.q.hv.2,Z21,Z110]
         ·linarith only[h.q.hi,ie,high.eq,Z0,Z10,Z21,Z33,Z40,Z50,Z70]
        ·linarith only[Z31,Z60]
        ·rcases ubS h.q.hp (by decide) (12) with Z70|Z70
         ·rcases ubS h.q.hp (by decide) (11) with Z80|Z80
          ·linarith only[h.q.he.2,h.q.hv.2,hg,lm,Z21,Z60,Z80]
          ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with Z90|Z90|Z90
           ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with Z100|Z100
            ·linarith only[h.q.hi,ay,ie,high.eq,Z0,Z10,Z21,Z33,Z40,Z80,Z100]
            ·rcases step53 i (0) with Z110|Z110
             ·rcases step53 e (0) with Z120|Z120
              ·linarith only[h.q.hi,ie,Z21,Z120]
              ·rcases step53 k (27) with Z130|Z130
               ·linarith only[high.w5,Z0,Z10,Z80,Z110,Z120,Z130]
               ·rcases h.vCases with Z140|⟨Z140,Z141,Z142,Z143,Z144,Z145⟩
                ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.eq,Z10,Z20,Z33,Z70,Z90,Z100,Z110,Z130,Z140]
                ·linarith only[ya,Z100,Z141]
             ·linarith only[h.q.he.2,h.q.hv.2,Z21,Z110]
           ·linarith only[h.q.hi,ie,high.eq,Z0,Z10,Z21,Z33,Z40,Z80,Z90]
           ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w5,Z21,Z70,Z90]
         ·linarith only[h.q.hi,ie,high.eq,Z0,Z10,Z21,Z33,Z40,Z50,Z70]
       ·rcases ubS h.q.hp (by decide) (13) with Z60|Z60
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w5,Z21,Z50,Z60]
        ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with Z70|Z70|Z70
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (6) with Z80|Z80
          ·rcases h.vCases with Z90|⟨Z90,Z91,Z92,Z93,Z94,Z95⟩
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.floor,un,ut,ay,high.eq,Z0,Z10,Z21,Z60,Z80,Z90]
           ·linarith only[Z50,Z91]
          ·rcases ubS h.q.hp (by decide) (14) with Z90|Z90
           ·rcases step53 i (0) with Z100|Z100
            ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,Z80,Z90,Z100]
            ·linarith only[h.q.he.2,h.q.hv.2,Z21,Z100]
           ·rcases h.vCases with Z100|⟨Z100,Z101,Z102,Z103,Z104,Z105⟩
            ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,ut,ay,high.eq,high.w5,Z0,Z10,Z21,Z90,Z100]
            ·linarith only[Z50,Z101]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.floor,un,ut,ay,ie,high.eq,Z0,Z10,Z21,Z60,Z70]
         ·rcases ubS h.q.hp (by decide) (14) with Z80|Z80
          ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w5,Z21,Z70,Z80]
          ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with Z90|Z90|Z90
           ·rcases h.vCases with Z100|⟨Z100,Z101,Z102,Z103,Z104,Z105⟩
            ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,ut,ay,high.eq,high.w5,Z0,Z10,Z21,Z80,Z100]
            ·linarith only[Z70,Z101]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.floor,un,ut,ay,ie,high.eq,Z0,Z10,Z21,Z80,Z90]
           ·rcases ubS h.q.hp (by decide) (15) with Z100|Z100
            ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w5,Z21,Z90,Z100]
            ·rcases h.vCases with Z110|⟨Z110,Z111,Z112,Z113,Z114,Z115⟩
             ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,ut,ay,high.eq,high.w5,Z0,Z10,Z21,Z100,Z110]
             ·linarith only[Z90,Z111]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with Z50|Z50|Z50
       ·rcases ubS h.q.hp (by decide) (11) with Z60|Z60
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z70|Z70
         ·linarith only[ay,Z31,Z70]
         ·rcases step53 i (0) with Z80|Z80
          ·rcases step53 e (0) with Z90|Z90
           ·linarith only[h.q.hi,hg,high.eq,high.w2,Z21,Z31,Z60,Z90]
           ·rcases ubS h.q.hp (by decide) (10) with Z100|Z100
            ·linarith only[h.q.he.2,hg,lm,Z31,Z80,Z100]
            ·rcases h.vCases with Z110|⟨Z110,Z111,Z112,Z113,Z114,Z115⟩
             ·linarith only[h.q.hc,h.bi,un,Z0,Z10,Z20,Z40,Z50,Z70,Z80,Z90,Z100,Z110]
             ·linarith only[Z31,Z111]
          ·linarith only[h.q.he.2,h.q.hv.2,Z21,Z80]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with Z70|Z70
         ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ay,ie,high.eq,Z0,Z10,Z21,Z33,Z60,Z70]
         ·rcases step53 e (0) with Z80|Z80
          ·linarith only[h.q.hi,ie,Z21,Z80]
          ·rcases h.vCases with Z90|⟨Z90,Z91,Z92,Z93,Z94,Z95⟩
           ·linarith only[h.q.hc,h.bi,un,ut,ay,high.eq,high.w5,Z0,Z10,Z21,Z40,Z60,Z80,Z90]
           ·linarith only[ya,Z70,Z91]
       ·linarith only[Z31,Z50]
       ·rcases ubS h.q.hp (by decide) (11) with Z60|Z60
        ·linarith only[h.q.he.2,h.q.hv.2,hg,lm,Z21,Z50,Z60]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with Z70|Z70|Z70
         ·rcases h.vCases with Z80|⟨Z80,Z81,Z82,Z83,Z84,Z85⟩
          ·linarith only[h.q.hc,h.q.hi,h.bi,un,ay,high.eq,Z0,Z10,Z20,Z21,Z40,Z60,Z70,Z80]
          ·linarith only[Z50,Z81]
         ·linarith only[h.q.hi,ie,high.eq,Z10,Z22,Z60,Z70]
         ·rcases ubS h.q.hp (by decide) (12) with Z80|Z80
          ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w5,Z21,Z70,Z80]
          ·rcases h.vCases with Z90|⟨Z90,Z91,Z92,Z93,Z94,Z95⟩
           ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ay,high.eq,high.w5,Z0,Z10,Z21,Z40,Z80,Z90]
           ·linarith only[Z70,Z91]
    ·rcases ubS h.q.hp (by decide) (11) with Z30|Z30
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hv.1,ay,ie,high.eq,lm,Z21,Z40]
      ·rcases step53 i (0) with Z50|Z50
       ·linarith only[ya,hg,high.eq,lm,Z21,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ut,ay,ie,high.eq,high.w5,lm,Z0,Z10,Z23,Z50]
     ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with Z40|Z40|Z40
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z50|Z50
       ·linarith only[h.q.he.1,ay,high.eq,Z10,Z21,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,high.w5,Z0,Z10,Z20,Z23,Z30,Z40]
      ·linarith only[h.q.he.1,high.eq,Z10,Z21,Z30,Z40]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,un,ut,ay,ie,high.eq,high.w5,Z0,Z10,Z23,Z40]
    ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with Z30|Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,high.w5,lm,Z0,Z10,Z20,Z23,Z30]
     ·linarith only[h.q.hv.1,ie,high.eq,lm,Z21,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,un,ut,ay,ie,high.eq,high.w5,Z0,Z10,Z23,Z30]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,high.eq,lm,la,Z10,Z11]
   ·rcases ubV hb0 (by decide) (7) with Z20|Z20
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,high.eq,la,Z10,Z20]
    ·rcases h.ueM high.toHigh53 with ⟨Z30,Z31⟩|Z30|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·rcases ubS h.modT (by decide) (0) with Z40|Z40
      ·rcases ubV hb0 (by decide) (8) with Z50|Z50
       ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,av,ay,cm,high.eq,Z10,Z30,Z40,Z50]
       ·linarith only[h.q.he.1,h.q.hv.1,h.bi,um,ay,cm,ie,high.eq,high.w5,lm,Z10,Z31,Z40,Z50]
      ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,cm,high.eq,high.w2,lm,Z10,Z40]
     ·rcases h.ubv high.toHigh53 with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·rcases ubS h.modT (by decide) (0) with Z50|Z50
       ·linarith only[h.q.hv.1,av,Z30,Z40,Z50]
       ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,cm,high.eq,lm,la,Z10,Z50]
      ·rcases ubV hb0 (by decide) (8) with Z50|Z50
       ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.pay.pos,un,ut,yn,cm,lm,Z10,Z50]
       ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.bi,un,ut,yn,cm,high.eq,high.w2,Z10,Z41,Z43,Z50]
      ·rcases ubS h.q.hp (by decide) (31) with Z50|Z50
       ·linarith only[h.q.he.2,h.q.ha,high.eq,high.w2,lm,Z10,Z41,Z50]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,un,ut,yn,cm,high.eq,high.w2,lm,Z10,Z41,Z50]
      ·linarith only[h.q.hv.1,ie,high.eq,lm,Z30,Z41]
      ·linarith only[h.q.hv.1,ie,high.eq,lm,Z30,Z41]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with Z40|Z40|Z40
      ·rcases h.ubv high.toHigh53 with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
       ·linarith only[Z30,Z50]
       ·rcases ubS h.q.hp (by decide) (32) with Z60|Z60
        ·linarith only[h.bi,h.pay.pos,un,ut,ay,cm,ie,high.eq,Z10,Z20,Z31,Z32,Z51,Z60]
        ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,un,ut,ay,cm,ie,high.eq,Z10,Z20,Z51,Z60]
       ·linarith only[h.b0,h.bi,h.so,h.pay.pos,un,ut,ay,cm,ie,high.eq,Z10,Z31,Z32,Z51]
       ·rcases ubV hb0 (by decide) (8) with Z60|Z60
        ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,ay,cm,ie,high.eq,Z10,Z51,Z60]
        ·linarith only[h.q.hv.1,h.bi,un,ay,cm,ie,high.eq,Z10,Z30,Z32,Z40,Z51,Z53,Z60]
       ·rcases ubS h.q.hp (by decide) (33) with Z60|Z60
        ·rcases ubV hb0 (by decide) (8) with Z70|Z70
         ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,Z10,Z32,Z51,Z60,Z70]
         ·linarith only[h.q.hv.1,h.bi,un,ay,cm,ie,high.eq,Z10,Z30,Z32,Z40,Z51,Z53,Z70]
        ·linarith only[h.q.he.1,h.q.hv.1,h.bi,un,ut,ay,cm,ie,high.eq,Z10,Z20,Z32,Z53,Z60]
      ·linarith only[Z31,Z40]
      ·rcases ubV hb0 (by decide) (8) with Z50|Z50
       ·rcases h.ubv high.toHigh53 with ⟨Z60,Z61⟩|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63,Z64⟩|⟨Z60,Z61,Z62,Z63,Z64⟩
        ·linarith only[Z30,Z60]
        ·rcases ubS h.q.hp (by decide) (33) with Z70|Z70
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z80|Z80
          ·linarith only[ay,Z40,Z80]
          ·linarith only[h.bi,h.pay.pos,un,ut,cm,ie,high.eq,Z10,Z20,Z32,Z40,Z61,Z70,Z80]
         ·linarith only[h.b0,h.bi,h.pay.pos,un,ut,ay,cm,ie,high.eq,Z10,Z20,Z32,Z61,Z70]
        ·linarith only[h.b0,h.bi,h.pay.pos,un,ut,ay,cm,ie,high.eq,Z10,Z20,Z32,Z40,Z61]
        ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,ay,cm,ie,high.eq,Z10,Z50,Z61]
        ·rcases ubS h.q.hp (by decide) (33) with Z70|Z70
         ·linarith only[h.q.hv.1,ie,high.eq,Z10,Z32,Z40,Z61,Z70]
         ·linarith only[h.q.he.1,h.q.hv.1,h.bi,un,ut,ay,cm,ie,high.eq,Z10,Z20,Z32,Z63,Z70]
       ·linarith only[h.q.he.1,h.q.hv.1,h.bi,un,ut,ay,cm,ie,high.eq,Z10,Z32,Z33,Z40,Z50]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with Z40|Z40|Z40
      ·rcases h.ubv high.toHigh53 with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
       ·linarith only[Z30,Z50]
       ·rcases ubS h.q.hp (by decide) (32) with Z60|Z60
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z70|Z70
         ·linarith only[ay,Z31,Z70]
         ·linarith only[h.bi,h.pay.pos,un,ut,cm,ie,high.eq,Z10,Z20,Z31,Z51,Z52,Z60,Z70]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z70|Z70
         ·linarith only[h.q.hi,ay,ie,high.eq,Z10,Z32,Z60,Z70]
         ·linarith only[h.b0,h.bi,h.so,h.pay.pos,un,ut,ya,cm,ie,high.eq,Z10,Z32,Z51,Z70]
       ·linarith only[h.b0,h.bi,h.so,h.pay.pos,un,ay,cm,high.eq,high.w2,Z10,Z30,Z31,Z40,Z51]
       ·rcases ubV hb0 (by decide) (8) with Z60|Z60
        ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,ay,cm,ie,high.eq,Z10,Z32,Z51,Z60]
        ·linarith only[h.q.hv.1,h.bi,un,ay,cm,ie,high.eq,high.w5,lm,Z10,Z30,Z40,Z53,Z60]
       ·rcases ubV hb0 (by decide) (8) with Z60|Z60
        ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,ay,cm,ie,high.eq,Z10,Z32,Z51,Z60]
        ·linarith only[h.q.hv.1,h.bi,un,ay,cm,ie,high.eq,high.w5,lm,Z10,Z30,Z40,Z53,Z60]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,un,ut,ay,cm,high.w5,lm,Z10,Z40]
   ·rcases h.ubv high.toHigh53 with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·rcases ubV hb0 (by decide) (13) with Z30|Z30
     ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,high.eq,lm,la,Z11,Z20,Z30]
     ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,yn,cm,ie,high.eq,lm,la,Z20,Z30]
    ·rcases ubV hb0 (by decide) (13) with Z30|Z30
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.pay.pos,un,ut,yn,high.eq,Z11,Z21,Z30]
     ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,yn,cm,high.eq,high.w2,Z21,Z30]
    ·rcases ubV hb0 (by decide) (13) with Z30|Z30
     ·linarith only[h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,un,ut,yn,high.eq,lm,la,Z11,Z21,Z30]
     ·linarith only[h.b0,h.bi,h.so,h.pay.pos,un,ut,yn,cm,high.eq,high.w2,lm,la,Z21,Z30]
    ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with Z30|Z30|Z30
     ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,un,ay,cm,ie,high.eq,lm,Z11,Z20,Z21,Z30]
     ·linarith only[h.q.hv.1,ie,high.eq,lm,Z21,Z30]
     ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,ay,cm,high.w5,lm,Z11,Z30]
    ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,ay,cm,ie,high.eq,lm,Z11,Z21]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5268 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5268 z:=by
 have h:=pay ⟨17178748,12111429,-10545416,5620871,6458650,-11572386,-7364018,325971,2648636,18951426,285021,-167538,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xu58k21⟩⟩
 change (7721606709248+((-570042)*z.back+((-5297272)*z.cr+(50128820*z.db+(47177500*z.dt+(24159042*z.du+((-37902852)*z.joint+((-5620871)*z.x10+((-14728036)*z.x14+(10227472*z.x15+((-12917300)*z.x17+(7363898*z.x18+((-40736142)*z.x19+(651942*z.x27+((-34357496)*z.x4+((-24222858)*z.x5+(21090832*z.x6+(-651942)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75d296k146:JRulesB72 .d .psi 256 ⟨2797466046,2727791061,-2226433684,410609680,1429818626,-1840428166,-277554577,0,4000000010,4000000010,46449991,576131994,-834384455,211338306,77777441,90590,24923133⟩ 49748594 101637:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,dSpec] at jet
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases ubS h.q.hp (by decide) (10) with Z20|Z20
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·rcases h.ucJ with ⟨Z40,Z41⟩|⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.cz,h.pay.pos,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,yj]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,yj,Z30,Z40,Z41,Z42]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,yj,Z30,Z40,Z41,Z42]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,yj,Z30,Z40,Z41,Z42]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,yj,Z30,Z40,Z41,Z42,Z43]
      ·rcases ubS h.q.hp (by decide) (0) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z41,Z42,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,un,ut,ay,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z13,yj,Z30,Z41,Z43,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.limit,un,ya,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,yj,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.floor,ut,uv,ez,az,z0x0,z0x1,z0x2,z0x3,Z13,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z14,yj]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,Z11,yj,Z30,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,yn,ya,erz,z0x0,z0x1,Z11,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,yn,ya,ezr,erz,z0x0,z0x1,Z11,yj,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z33,Z40]
      ·rcases step53 p (1238) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z40]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,um,ut,rb,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z12,yj]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,yn,ya,ezr,erz,z0x0,z0x1,Z11,yj,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z33]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,ut,rb,ezr,erz,z0x0,z0x1,Z11,yj]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases ubS h.q.hp (by decide) (31) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,ez,kwz,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ez,kz,kwz,z0x1,Z11,Z12,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,Z11,Z12,yj]
   ·rcases ubS h.q.hp (by decide) (63) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,ez,kwz,Z10,Z20]
    ·rcases ubV hb0 (by decide) (-3) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x1,Z11,yj,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,ez,kz,kwz,z0x1,Z11,yj,Z20,Z30]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have yj:-512≤yJ:=by norm_num[urn,dSpec] at jet;exact jet
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,ie,lf,z0x1,Z11,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z11,yj,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x1,Z10,Z12,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,yj,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,z0x1,Z12,yj,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (140) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,ie,z0x0,z0x1,Z12,yj,Z20,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,ie,z0x0,z0x1,Z12,yj,Z20,Z30,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,z0x0,z0x1,Z12,yj,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,z0x0,z0x2,Z11,Z12,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,hw,gr,z0x2,Z10,Z11,yj]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,hw,gr,z0x0,z0x2,Z11,yj]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,hw,gr,z0x0,z0x1,Z11,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[urn,dSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75d1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,yj⟩
   ·rcases nu with Z20|Z20
    ·rcases ubS h.q.hp (by decide) (134) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hs,hL,hX,wx0,wx1,wx3,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,hs,hL,hX,g0x0,wx0,wx1,wx3,yj,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,hX,wx0,wx1,wx3,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx2,wx3,wx7,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wx0,wx1,wx2,wx3,wx7,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx2,wx3,wx7,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wx0,wx1,wx2,wx3,wx7,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,ut,ur,yn,ya,ie,hk,lmu,xmu,g0x0,wx2,wx5,yj,Z20]
    ·rcases step53 k (2) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ie,hk,g0x0,wx0,wx1,wx2,wx5,yj]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.floor,ut,av,ur,rb,ie,hk,rv,g0x0,wx0,wx1,wx2,wx5,yj,Z30]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have yj:=rest3 (by omega)
   norm_num[urn,dSpec] at yj
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,cm,hs,hL,hX,lmu,g0x0,y71,w71,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,ut,ur,cm,ie,hs,lmu,xmu,g0x0,y71,w71,yj,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   specialize jm g0x0
   simp only[Main,urn,dSpec] at jm
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have yj:512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2,Z22,yj]
   ·have yj:1024≤yJ:=by clear * - jm wax0;omega
    have ineq:=ex rfl rfl g0x0 wax0
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (116) with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (115) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,yj,ineq,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,yj,ineq,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,g0x0,wax0,wax1,yj,ineq,Z30]
   ·have yj:512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (102) with Z30|Z30
    ·rcases step53 i (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,la,wax0,wax1,wax2,wax3,Z23,yj,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,high.eq,la,wax0,wax1,wax2,wax3,Z23,yj,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z23,yj,Z30]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (89) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,wax2,Z22,yj,Z30]
    ·rcases h.ueM high with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
      ·rcases step53 k (167) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z60]
      ·linarith only[le_max_right (T-2) 0,ya,Z40,Z50]
     ·rcases ubS h.q.hp (by decide) (90) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,hg,ie,high.eq,wax0,wax1,wax2,Z22,yj,Z40,Z41,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ie,g0x0,wax0,wax1,wax2,Z22,yj,Z40,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.floor,ut,hg,high.eq,wax0,wax1,wax2,Z22,yj,Z40,Z42]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z41]
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·rcases step53 i (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,yn,ya,hg,high.eq,wax0,wax1,wax2,Z22,yj,Z40,Z42,Z43,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z22,yj,Z40,Z41,Z43,Z60]
      ·rcases h.ueM high with ⟨Z60,Z61⟩|Z60|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63⟩
       ·linarith only[le_max_right (T-2) 0,Z40,Z60]
       ·rcases step53 p (839) with Z70|Z70
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z40,Z43,Z50,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z50,Z60,Z70]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z70|Z70
        ·linarith only[le_max_right (T-2) 0,ay,Z61,Z70]
        ·rcases step53 p (829) with Z80|Z80
         ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z50,Z63,Z80]
         ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ya,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z70,Z80]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z50,Z62,Z63]
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·rcases step53 i (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.bi,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z43,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,Z30,Z41,Z60]
      ·rcases h.ueM high with ⟨Z60,Z61⟩|Z60|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63⟩
       ·linarith only[le_max_right (T-2) 0,Z40,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hi,high.eq,g0x0,Z30,Z41,Z42,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z50,Z62,Z63]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z41,Z50,Z63]
     ·rcases ubS h.q.hp (by decide) (86) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z40,Z41,Z43]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z40,Z43,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,Z34,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z31,Z35,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z30,Z31,Z42]
     ·linarith only[le_max_right (T-2) 0,ie,high.w2,Z30,Z31,Z41]
     ·linarith only[le_max_right (T-2) 0,ie,high.w2,Z30,Z31,Z41]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,dSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,high.w2,g0x0,g0x1,y,y2,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,dSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,high.w2,g0x0,y,y2,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,dSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,high.w2,g0x0,g0x1,y,y2,yj]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5200j (z:Site74) (J:ℚ) (b:J+512≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5200 z:=by
 have h:=pay ⟨2797466046,2727791061,-2226433684,410609680,1429818626,-1840428166,-277554577,0,4000000010,4000000010,46449991,576131994,-834384455,211338306,77777441,90590,24923133⟩ (49748594) (101637) ⟨by decide,by decide,by decide,jet75d296k146⟩
 change (582996254272256+((-46449991)*z.back+((-46449991)*z.boost+((-4000000010)*z.cr+(2528592563*z.db+(3680856673*z.dt+(1840428306*z.du+((-4000000010)*z.joint+((-49748594)*z.mix+((-24923133)*z.sr+((-205304840)*z.x10+((-277554577)*z.x14+(410507903*z.x15+((-1429818626)*z.x17+(450097089*z.x18+((-2700931521)*z.x19+((-2797466046)*z.x4+((-2727791061)*z.x5+(2226433684*z.x6+(-90590)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (406548:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh477k2:Rules53 .p 32 ⟨4579036,2124487,-3933928,1063709,2138923,-3202492,-1043789,93653,288898,1966984,85366,742693,-826113,0,0,37087,119162⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,re,ue,yn,ezr,erz,z0x0,z0x2,z0x3,Z10]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·rcases h.neg hz with Z30|⟨Z30,Z31⟩
     ·rcases step53 i (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,yn,erz,z0x0,z0x2,z0x3,Z30,Z40]
      ·rcases step53 k (-1) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,uk,yn,ez,z0x0,z0x2,z0x3,Z50]
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,un,ut,yn,ez,z0x0,z0x2,z0x3,Z30,Z40,Z50]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,un,ut,ue,yn,ezr,kwz,z0x0,z0x2,z0x3,Z30]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases step53 e (0) with Z40|Z40
      ·rcases step53 k (-1) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,un,ut,z0x0,z0x2,z0x3,Z20,Z40,Z50]
       ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.limit,un,ut,ya,z0x0,z0x2,z0x3,Z20,Z30,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,re,un,ut,erz,z0x0,z0x2,z0x3,Z20,Z40]
     ·linarith only[ya,Z20,Z31]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,erz,z0x0,z0x2,z0x3,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,erz,z0x0,z0x2,z0x3,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,erz,z0x0,z0x2,z0x3,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,ez,erz,z0x0,z0x2,z0x3,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,un,ut,ay,ez,erz,z0x0,z0x2,z0x3,Z11,Z12,Z13]
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with Z10|Z10
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z20|Z20
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,re,ue,yn,ezr,erz,z0x0,z0x2,z0x4,Z30]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.pay.pos,re,un,ut,ue,yn,erz,z0x0,z0x2,z0x4]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,erz,z0x0,z0x2,z0x4,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,erz,z0x0,z0x2,z0x4,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,erz,z0x0,z0x2,z0x4,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,ez,erz,z0x0,z0x2,z0x4,Z31,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,un,ut,ay,ez,erz,z0x0,z0x2,z0x4,Z31,Z32,Z33]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,h.limit,ut,ya,ez,erz,z0x0,z0x2,z0x4,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,h.limit,ut,ya,ez,z0x0,z0x2,z0x4,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.pay.pos,av,yn,ez,erz,hz.hw,z0x0,z0x1,Z21]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.limit,un,ut,ay,ez,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pos,h.limit,un,ut,ay,ez,erz,z0x0,z0x1,Z23]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,un,ut,ay,ez,erz,z0x0,z0x1,Z23]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,un,ut,ay,ez,erz,az,z0x0,z0x1,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,un,ut,ay,ez,z0x0,z0x1,Z10,Z23]
    ·rcases h.zero67 with Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[Z20,Z30]
     ·linarith only[Z21,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.limit,un,ut,ay,ez,erz,z0x0,z0x1,Z23,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,un,ut,ay,erz,hz.hw,z0x0,z0x1,Z31]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,ay,erz,hz.hw,z0x0,z0x1,Z23,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,un,ut,ay,erz,hz.hw,z0x0,z0x1,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,un,ut,ay,erz,z0x0,z0x1,Z30]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.pay.pos,av,yn,ez,erz,az,hz.hw,z0x0,z0x1,Z11]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,yn,ay,ez,ezr,az,hz.hw,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.limit,un,ut,ay,ez,ezr,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pos,h.limit,un,ut,ay,ez,erz,z0x0,z0x1,Z23]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,un,ut,ay,ez,erz,z0x0,z0x1,Z23]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,un,ut,ay,ez,erz,az,z0x0,z0x1,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.limit,un,ut,ay,ez,ezr,erz,z0x0,z0x1,Z10,Z23]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.limit,un,ut,ay,ez,ezr,erz,z0x0,z0x1,Z23]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,re,ut,yn,erz,z0x0,z0x2,Z10]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.pay.pos,av,yn,ez,erz,az,hz.hw,z0x0,z0x2,Z11]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.pole.1,ut,yn,ez,erz,az,z0x0,z0x2,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,hz.hw,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,yn,ez,az,hz.hw,z0x0,z0x1,Z11]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,ez,ezr,az,hz.hw,z0x0,z0x1,Z10]
  ·rcases ubS h.q.hp (by decide) (3) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ay,ez,az,z0x0,z0x1,z0x2,Z10]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ez,kwz,z0x0,z0x2]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·rcases h.uCases with Z20|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,yn,ez,kwz,z0x0,z0x1,Z10,Z20]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.pay.pos,uv,uk,ay,ez,kwz,z0x0,z0x1,Z11,Z20,Z22]
   ·rcases ubS h.q.hp (by decide) (7) with Z20|Z20
    ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z20]
    ·rcases ubV hb0 (by decide) (-3) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,yn,ez,kwz,z0x1,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.b0,h.bi,h.so,h.pay.pos,un,ut,yn,ay,ez,z0x1,Z11,Z20,Z30]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,ay,ez,z0x0,z0x1,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ay,ez,z0x0,z0x1,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,ay,ez,z0x0,z0x1,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ay,ez,z0x0,z0x1,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ay,ez,z0x0,z0x1,Z11,Z12,Z13]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uk,yn,cm,hg,z0x1,Z10]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,cm,hg,z0x0,z0x1,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,hg,z0x1,z0x2,Z10]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,cm,hg,z0x1,z0x2,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,hg,z0x0,z0x2,Z10]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·linarith only[h.q.hX,h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,cm,hg,ef,her,z0x0,z0x2,Z10,Z20]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,cm,hg,z0x0,z0x2,Z10,Z20,Z21,Z25]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ut,av,yn,cm,ie,hw,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·rcases ubS h.q.hp (by decide) (17) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,hk,hX,Z10,Z11,Z20]
     ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ie,hk,hX,g0x0,Z11,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,hk,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,hk,Z10,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,hk,Z10,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,hk,Z10,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,hk,Z10,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,re,un,ut,av,ue,yn,hs,rv,xmu,g0x0,Z12,Z20]
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,re,av,ue,yn,ay,hk,rv,xmu,g0x0,Z12,Z20,Z30,Z31]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,ut,ur,ue,yn,hs,rv,g0x0,Z11,Z12]
     ·rcases uca nuq with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,hk,g0x0,Z11,Z12,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,h.limit,re,ut,ya,hk,rv,g0x0,Z11,Z12,Z30]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,cm,hk,hs,hX,xmu,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,hk,hs,xmu,g0x0,y,Z10,Z20]
    ·linarith only[h.bi,h.so,h.pay.pos,h.pay.pole.1,re,ut,ue,yn,cm,hk,rv,xmu,g0x0,y,Z10,Z21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,hw,high.eq,la,wax0,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.pay.pos,h.pay.pole.1,ut,av,yn,hg,high.eq,la,wax0,wax1]
   ·rcases ubS h.q.hp (by decide) (12) with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,av,yn,hg,high.eq,la,wax0,wax2,wax3,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,hg,high.eq,la,wax0,wax2,wax3,Z20]
   ·rcases ubS h.q.hp (by decide) (11) with Z20|Z20
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.pay.pos,un,ut,yn,hg,high.eq,la,wax0,wax1,wax2]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,av,yn,hg,high.eq,la,wax0,wax1,wax2,Z30]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,uv,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20]
     ·rcases step53 i (0) with Z40|Z40
      ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pos,uv,av,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,um,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z40]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[Z30,Z40]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,av,yn,ay,ie,high.eq,lm,g0x0,wax0,wax2,Z20,Z30,Z41]
     ·rcases step53 p (53) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,high.eq,g0x0,wax0,wax2,Z31,Z33,Z40]
      ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
       ·linarith only[Z30,Z50]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,yn,high.eq,high.w2,g0x0,wax0,wax2,Z32,Z40]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,un,ut,ay,high.eq,g0x0,wax0,wax2,Z20,Z31,Z32,Z51,Z53]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,un,ut,ay,high.eq,g0x0,wax0,wax2,Z20,Z31,Z32,Z51,Z53]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,un,ut,ay,high.eq,high.w5,lm,g0x0,wax0,wax2,Z20,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ay,ie,high.eq,lm,g0x0,wax0,wax2,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ay,ie,high.eq,lm,g0x0,wax0,wax2,Z31,Z33]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z24,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax2,Z20,Z21,Z25,Z33]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z20,Z21,Z32]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,av,yn,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,Z31]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,un,ut,yn,high.eq,high.w2,g0x0,wax0,wax1,Z31,Z33]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,un,ut,ay,high.eq,high.w5,lm,g0x0,wax0,wax1,Z31,Z33,Z40]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,Z32,Z40,Z41]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,un,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,Z31,Z33]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,av,yn,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,ut,av,yn,high.eq,high.w2,lm,la,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,av,yn,cm,high.eq,high.w2,lm,la,g0x0,y,Z10]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pos,un,ut,yn,cm,high.w2,lm,la,g0x0,y,Z11]
   ·rcases hb3 g0x0 with Z20|⟨Z20,Z21,Z22⟩|Z20
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.floor,un,ut,ay,cm,high.eq,g0x0,y,Z12,Z20]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.pay.pos,un,ut,yn,cm,high.eq,la,g0x0,y,Z20,Z22]
    ·linarith only[h.q.hX,h.q.he.2,h.bi,un,ut,ay,cm,ie,high.eq,high.w2,high.w5,lm,g0x0,y,Z13,Z20]
   ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ut,ay,cm,ie,high.eq,lm,g0x0,y,Z11]
   ·rcases hb3 g0x0 with Z20|⟨Z20,Z21,Z22⟩|Z20
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,ay,cm,ie,high.eq,g0x0,y,Z11,Z13,Z20]
    ·linarith only[h.q.he.2,h.q.hv.1,h.so,h.pay.pos,un,ut,ay,cm,ie,high.eq,lm,g0x0,y,Z11,Z20,Z22]
    ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ay,cm,ie,high.eq,lm,g0x0,y,Z11,Z13,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,high.eq,high.w2,lm,la,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5146 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5146 z:=by
 have h:=pay ⟨4579036,2124487,-3933928,1063709,2138923,-3202492,-1043789,93653,288898,1966984,85366,742693,-826113,0,0,37087,119162⟩ ⟨by decide,by decide,by decide,cast75xh477k2⟩
 change (1960734359552+((-170732)*z.back+((-577796)*z.cr+(10620260*z.db+(12030024*z.dt+(6405264*z.du+((-3933968)*z.joint+((-238324)*z.sr+((-1063709)*z.x10+((-2087578)*z.x14+(2127138*z.x15+((-4277846)*z.x17+(1869902*z.x18+((-10402024)*z.x19+(187306*z.x27+((-9158072)*z.x4+((-4248974)*z.x5+(7867856*z.x6+((-187306)*z.x8+(-74174)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj18k2:Rules53 .a 256 ⟨20779219,10848551,-13492296,2684998,9230708,-11915566,1334332,0,8072640,141,356855,4831837,-8564510,2699662,460459,0,449942⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·rcases h.uCases with Z20|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x3,Z10]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,uk,ezr,z0x0,z0x1,z0x3,Z10,Z20]
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,re,un,ut,ezr,erz,z0x0,z0x1,z0x3]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,un,ut,uv,ez,kz,z0x0,z0x1,z0x3,Z20]
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·linarith only[h.q.he.2,z0x0,Z11,Z12,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,un,ut,uv,av,ez,erz,z0x1,z0x3,Z11,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,Z10,Z11,Z12,Z13]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,z0x4]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x3,z0x4,Z10]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,z0x4]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,Z11]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ez,ezr,erz,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z10,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,z0x0,z0x1,Z20,Z22,Z23]
    ·rcases h.zero67 with Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[Z20,Z30]
     ·linarith only[Z21,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z20,Z23,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z30]
    ·rcases h.zero67 with Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[Z20,Z30]
     ·linarith only[Z21,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z20,Z23,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z30]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,um,ut,rb,ez,ezr,hz.hw,z0x0,z0x1,z0x2]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,av,yn,ya,ez,erz,z0x0,z0x1,Z10]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,av,uk,ez,kz,kwz,z0x0,z0x1,Z10,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,ez,kwz,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.floor,ut,ez,z0x0,z0x1,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,ez,z0x0,z0x1,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.floor,ut,ez,z0x0,z0x1,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.bi,h.so,h.cz,ut,ez,z0x0,z0x1,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,ez,z0x0,z0x1,Z10,Z11,Z12,Z13]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x0,z0x2,Z10]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x1,z0x2,Z10]
  ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hw,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,hg,hk,hL,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hk,hL,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,hg,hk,Z10,Z11,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hk,Z10,Z11,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,hg,hk,Z10,Z11,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hk,Z10,Z11,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ue,hk,rv,lmu,g0x0,Z12,Z20]
    ·rcases uca nuq with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,ie,hk,g0x0,Z10,Z12,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,rv,g0x0,Z10,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,yn,ya,cm,hs,lmu,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hk,lmu,g0x0,y,Z10,Z20]
    ·rcases step53 k (0) with Z30|Z30
     ·linarith only[h.q.hv.1,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,re,ut,ur,cm,hk,g0x0,y,Z10,Z20,Z30]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hk,rv,g0x0,y,Z20,Z21,Z30]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hw,high.eq,la,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,la,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,la,wax0,wax1,wax3]
   ·rcases ubS h.q.hp (by decide) (89) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,la,wax0,wax2,Z20]
    ·rcases step53 e (0) with Z30|Z30
     ·rcases h.ueM high with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax2,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax2,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,hg,ie,high.eq,wax0,wax2,Z30,Z40,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.floor,ut,hg,high.eq,wax0,wax2,Z30,Z40,Z42]
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,un,ut,uv,g0x0,wax0,wax2,Z20]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,uv,high.eq,g0x0,wax0,wax2,Z20,Z40,Z41]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z21]
    ·rcases step53 p (834) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,ya,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z23]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,un,ut,av,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z22,Z23,Z30]
    ·rcases ubS h.q.hp (by decide) (84) with Z30|Z30
     ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,hg,lm,Z21,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,high.w5,lm,g0x0,wax0,wax1,wax2,Z20,Z23]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
    ·rcases ubS h.q.hp (by decide) (85) with Z30|Z30
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z21,Z30]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w5,lm,g0x0,wax0,wax1,wax2,Z20,Z23,Z30]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·linarith only[Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,ya,high.eq,high.w2,g0x0,wax0,wax1,Z30,Z43]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,high.w5,lm,g0x0,wax0,wax1,Z30,Z43]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z41,Z43]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z41,Z43]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,uv,av,high.eq,high.w2,lm,g0x0,wax0,wax1,Z30,Z31]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z20,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,ya,high.eq,high.w2,g0x0,wax1,Z20,Z30,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,high.w5,lm,g0x0,wax1,Z20,Z30,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z20,Z30,Z31,Z33]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,la,g0x0,g0x1,y,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,la,g0x0,g0x1,y,Z10,Z11]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,g0x1,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,la,g0x0,y,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,high.eq,la,g0x0,y,Z10,Z11]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,cm,ie,high.eq,high.w2,lm,g0x0,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,lm,la,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5255 (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5255 z:=by
 have h:=pay ⟨20779219,10848551,-13492296,2684998,9230708,-11915566,1334332,0,8072640,141,356855,4831837,-8564510,2699662,460459,0,449942⟩ ⟨by decide,by decide,by decide,cast75xj18k2⟩
 change (3790813440768+((-356855)*z.back+((-8072640)*z.cr+(13266372*z.db+(24732778*z.dt+(11915706*z.du+((-141)*z.joint+((-449942)*z.sr+((-1342499)*z.x10+(1334332*z.x14+(2684858*z.x15+((-9230708)*z.x17+(2265258*z.x18+((-16865682)*z.x19+((-20779219)*z.x4+((-10848551)*z.x5+13492296*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp160k0:Rules53 .f 64 ⟨52694994,48852261,-47002319,18233823,20425186,-19472924,-8324720,3441145,6201091,38455643,0,-3676910,-13872373,0,1239811,586054,238502⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨tn71,z0x1⟩
  ·rcases h.uCases with Z10|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,ue,yn,erz,kz,z0x0,z0x1,z0x2,z0x3,Z10,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pole.1,ue,yn,erz,kz,z0x0,z0x1,z0x2,z0x3,Z10]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,uv,uk,ay,ezr,az,z0x0,z0x1,z0x2,z0x3,Z10,Z11]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,um,ut,ay,erz,az,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ur,yn,erz,z0x0,z0x1,Z10]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,ur,yn,erz,hz.hw,z0x0,z0x1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.limit,un,ut,uv,ay,ez,ezr,z0x0,z0x1,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ut,yn,erz,z0x0,z0x1,Z20]
    ·rcases h.zero67 with Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[Z20,Z30]
     ·linarith only[Z21,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,un,ut,yn,ezr,erz,hz.hw,z0x0,z0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ut,yn,erz,z0x0,z0x1,Z20]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ut,yn,erz,z0x0,z0x1,Z20]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ut,yn,erz,z0x0,z0x1,Z20]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ut,yn,erz,z0x0,z0x1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ut,yn,erz,z0x0,z0x1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ut,yn,erz,z0x0,z0x1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,ut,yn,ezr,erz,z0x0,z0x1]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases ubS h.q.hp (by decide) (7) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,tf,Z10]
   ·rcases ubV hb0 (by decide) (-2) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,ut,uk,yn,ez,kz,kwz,z0x1,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,ut,yn,ez,kz,z0x1,Z10,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,uv,av,uk,ay,ez,kz,z0x1,Z10,Z20,Z30]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·rcases more (by omega) with Z20|Z20
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,cm,hg,z0x1,Z10,Z20]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,um,ut,av,ay,cm,hg,ie,z0x0,z0x1,Z20]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,un,av,uk,yn,cm,hg,ie,z0x1,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,um,ut,av,ay,cm,hg,ie,gr,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,hg,hk,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,ut,uv,av,ay,hg,ie,hk,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,hg,hk,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,ut,uv,av,ay,hg,ie,hk,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,hg,hk,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,ut,uv,av,ay,hg,ie,hk,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,av,ur,yn,hg,ie,hk,lmu,xmu,Z12,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,uk,yn,hk,rv,g0x0,Z10,Z11,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,ur,yn,cm,hs,lmu,xmu,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.1,h.q.hi,h.bi,ut,uv,av,ay,cm,ie,hk,hs,lmu,xmu,g0x0,y,Z10,Z20]
    ·linarith only[h.q.he.1,h.q.hi,h.so,ut,uk,ur,yn,cm,hk,hs,rv,xmu,g0x0,y,Z10,Z20]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases ubS h.q.hp (by decide) (28) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,hg,high.eq,la,wax0,wax1,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,ut,yn,ie,g0x0,wax0,wax1,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,av,yn,high.eq,g0x0,wax0,wax1,Z20,Z30]
   ·rcases ubS h.q.hp (by decide) (25) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,hg,high.eq,la,wax0,wax1,wax2,wax3,Z20]
    ·rcases h.ueM high with ⟨Z30,Z31⟩|Z30|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,av,ay,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ut,av,yn,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,ut,ay,hg,high.eq,wax0,wax1,wax2,wax3,Z30,Z31]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ut,ay,hg,high.eq,wax0,wax1,wax2,wax3,Z30,Z32]
   ·rcases ubS h.q.hp (by decide) (22) with Z20|Z20
    ·rcases step53 i (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.pay.pole.1,av,yn,hg,high.eq,la,wax0,wax1,wax2,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,ut,av,yn,hg,ie,high.eq,la,wax0,wax1,wax2,Z30]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,av,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z40]
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,ut,ya,hg,high.eq,wax0,wax1,wax2,Z30,Z40]
      ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,ya,hg,high.eq,wax0,wax1,wax2,Z20,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,uv,ay,hg,high.eq,wax0,wax1,wax2,Z40,Z52]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·rcases h.uCases with Z30|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·rcases ubS h.q.hp (by decide) (21) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,un,av,yn,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,ay,ie,high.eq,high.w5,lm,g0x0,wax0,wax1,wax2,Z20,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z30,Z32]
    ·rcases ubS h.q.hp (by decide) (21) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hX,h.bi,un,ut,av,yn,hg,high.eq,high.w2,lm,wax0,wax1,wax2,Z22,Z30]
     ·rcases step53 p (199) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z21,Z22,Z30]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z21,Z22,Z30]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,ut,yn,ay,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z20,Z21]
    ·rcases ubS h.q.hp (by decide) (21) with Z30|Z30
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z21,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z22,Z30]
    ·rcases ubS h.q.hp (by decide) (21) with Z30|Z30
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z21,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z22,Z30]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,av,yn,ie,high.eq,high.w2,lm,g0x0,wax0,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,av,yn,ie,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,high.eq,g0x0,g0x1,y,Z10]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,high.eq,g0x0,g0x1,y,Z10,Z11]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,av,yn,ie,high.eq,high.w2,lm,g0x0,g0x1,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,cm,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5238 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5238 z:=by
 have h:=pay ⟨52694994,48852261,-47002319,18233823,20425186,-19472924,-8324720,3441145,6201091,38455643,0,-3676910,-13872373,0,1239811,586054,238502⟩ ⟨by decide,by decide,by decide,cast75xp160k0⟩
 change (23275497685376+((-12402182)*z.cr+(130435104*z.db+(193544608*z.dt+(77318018*z.du+((-76911286)*z.joint+((-477004)*z.sr+((-18233823)*z.x10+((-16649440)*z.x14+((-1904524)*z.x15+((-40850372)*z.x17+(22197093*z.x18+((-59238417)*z.x19+(6882290*z.x27+((-105389988)*z.x4+((-97704522)*z.x5+(94004638*z.x6+((-6882290)*z.x8+(-1172108)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xi38k0:EvenRules53 1024 ⟨24113632,15434690,-9665706,5801005,8656752,-14457618,-8666921,10238,2865160,-16243102,395989,319859,16002,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with Z0|Z0|Z0
  ·rcases h.cash67 with Z10|⟨Z10,Z11⟩
   ·rcases h.neg hz with Z20|⟨Z20,Z21⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z10,Z30]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·rcases ubS h.q.hp (by decide) (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,yn,erz,Z0,Z50]
       ·linarith only[h.q.he.1,ay,Z0,Z20,Z31,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,ay,erz,Z0,Z31,Z40]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,erz,az,Z0,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,erz,az,Z0,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,erz,az,Z0,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pos,un,ut,ay,ez,erz,az,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,un,ut,ay,ez,erz,Z0,Z31,Z32,Z33]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,un,ut,ue,yn,ezr,Z0,Z20]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.limit,un,ut,ya,ezr,Z0,Z20,Z30]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,yn,ay,ezr,erz,az,Z0,Z10]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ay,ez,az,hz.hw,Z0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,kwz,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with Z0|Z0
  ·rcases step53 k (0) with Z10|Z10
   ·rcases ubV hb0 (by decide) (-1) with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ay,hg,ie,Z20]
    ·rcases step53 i (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,hg,Z10,Z20,Z30]
     ·rcases step53 k (-1) with Z40|Z40
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,re,ie,Z20,Z40]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ut,yn,hg,Z0,Z30,Z40]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,Z0,Z10,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,hg,Z0,Z30,Z32,Z35]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,hg,Z0,Z10,Z20,Z30]
     ·linarith only[ya,Z20,Z31]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ay,hg,ie,hw,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with Z0|Z0
  ·rcases ubS h.q.hp (by decide) (409) with Z10|Z10
   ·rcases step53 i (0) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,high.eq,la,Z0,Z10,Z20]
    ·rcases ubS h.q.hp (by decide) (408) with Z30|Z30
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,Z0,Z30]
     ·rcases step53 b (0) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.hv.1,h.so,h.pay.pos,un,ut,yn,cm,hg,Z0,Z20,Z30,Z40]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.pay.pos,un,ut,yn,cm,hg,high.eq,la,Z0,Z10,Z40]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,ay,cm,high.eq,la,Z0,Z10,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z30|Z30
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,Z0,Z10,Z20]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,cm,hg,high.eq,Z0,Z30]
  ·rcases h.ubv high.toHigh53 with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·linarith only[Z10,Z20]
    ·rcases h.bucket hg with Z30|⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31⟩
     ·rcases ubS h.q.hp (by decide) (341) with Z40|Z40
      ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
       ·rcases ubS h.q.hp (by decide) (340) with Z60|Z60
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Z60]
        ·rcases ubS h.modT (by decide) (344) with Z70|Z70
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,un,ay,high.eq,high.w2,lm,Z0,Z21,Z30,Z40,Z70]
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z80|Z80
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.floor,un,ay,high.eq,high.w2,lm,Z0,Z30,Z60,Z70,Z80]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,Z40,Z80]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,Z40,Z52]
      ·rcases ubS h.modT (by decide) (344) with Z50|Z50
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,Z0,Z21,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,Z0,Z30,Z40,Z50]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,av,yn,high.eq,lm,la,Z10,Z30,Z31]
     ·rcases h.uCases with Z40|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,yn,cm,high.eq,lm,la,Z10,Z30,Z40]
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,uv,ay,cm,high.w5,lm,Z10,Z30,Z42]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,av,yn,cm,high.eq,lm,la,Z10,Z31]
   ·rcases h.bucket hg with Z20|⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,un,ut,yn,ie,high.eq,high.w2,Z0,Z12,Z13,Z20]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.pay.pos,un,ut,yn,high.eq,la,Z12,Z20,Z21]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.pay.pos,un,ut,yn,cm,high.eq,la,Z12,Z20]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.pay.pos,un,ut,yn,cm,high.eq,la,Z12,Z21]
   ·rcases h.bucket hg with Z20|⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21⟩
    ·rcases h.ueM high.toHigh53 with ⟨Z30,Z31⟩|Z30|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z10,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,un,ut,yn,high.eq,high.w2,lm,Z0,Z11,Z13,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,un,ut,ay,ie,high.eq,Z0,Z11,Z20,Z31,Z32,Z33]
     ·rcases ubS h.q.hp (by decide) (418) with Z40|Z40
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (138) with Z60|Z60
        ·linarith only[h.q.hc,h.q.he.2,h.bi,un,ut,ay,high.eq,high.w5,Z0,Z11,Z20,Z33,Z50,Z60]
        ·rcases step53 i (0) with Z70|Z70
         ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,Z40,Z60,Z70]
         ·linarith only[h.q.he.2,Z11,Z50,Z70]
       ·linarith only[Z31,Z51]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (140) with Z50|Z50
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.floor,un,ut,ay,ie,high.eq,Z0,Z20,Z40,Z50]
       ·rcases ubS h.q.hp (by decide) (419) with Z60|Z60
        ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
         ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,Z11,Z50,Z60,Z70]
         ·linarith only[ya,Z50,Z71]
        ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.floor,un,ut,ay,high.eq,high.w5,Z0,Z11,Z20,Z60,Z70]
         ·linarith only[ya,Z50,Z71]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,yn,high.eq,lm,la,Z20,Z21]
    ·rcases ubV hb0 (by decide) (7) with Z30|Z30
     ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.floor,un,ut,ay,cm,high.eq,Z11,Z12,Z20,Z30]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pos,un,ut,yn,ay,cm,high.eq,lm,Z20,Z30,Z40]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,Z12,Z40,Z41]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,yn,cm,high.eq,lm,la,Z21]
   ·rcases h.bucket hg with Z20|⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ay,high.eq,high.w5,lm,Z0,Z13,Z20]
    ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ut,ay,ie,high.eq,lm,Z11,Z20,Z21]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ut,ay,cm,high.eq,lm,Z11,Z20]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ut,ay,cm,high.eq,lm,Z11,Z21]
   ·rcases h.bucket hg with Z20|⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ay,high.eq,high.w5,lm,Z0,Z13,Z20]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ut,ay,high.eq,lm,Z11,Z20,Z21]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ut,ay,cm,high.eq,lm,Z11,Z20]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ut,ay,cm,high.eq,lm,Z11,Z21]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5262 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5262 z:=by
 have h:=pay ⟨24113632,15434690,-9665706,5801005,8656752,-14457618,-8666921,10238,2865160,-16243102,395989,319859,16002,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xi38k0⟩⟩
 change (9071146041344+((-791978)*z.back+((-5730320)*z.cr+(57851366*z.db+(56531254*z.dt+(28915514*z.du+(32486204*z.joint+((-5801005)*z.x10+((-17333842)*z.x14+(11601732*z.x15+((-17313504)*z.x17+(8650919*z.x18+((-49167887)*z.x19+(20476*z.x27+((-48227264)*z.x4+((-30869380)*z.x5+(19331412*z.x6+(-20476)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs735k7:RulesSp73 .f 256 ⟨4000000500,2445337798,-3999999980,984375045,1015625070,-1999999975,-384285600,163849157,283364811,10,0,151820549,-976562380,0,246093751,0,0⟩ 3735848108:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨tn71,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,ue,yn,ezr,erz,z0x0,z0x1,Z10,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hK,h.bi,re,ut,yn,erz,z0x0,z0x1,Z10,Z20]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,ut,ay,z0x0,z0x1,Z10,Z20,Z21,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,ay,erz,z0x0,z0x1,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,ay,erz,z0x0,z0x1,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,ay,erz,z0x0,z0x1,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,ay,erz,z0x0,z0x1,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,ay,erz,z0x0,z0x1,Z10,Z20,Z21,Z22]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ez,ezr,kz,z0x0,z0x1,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,yn,ezr,erz,z0x0,Z10]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,yn,ezr,erz,z0x0,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.limit,un,ut,uv,ay,ez,ezr,z0x0,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,yn,ezr,erz,z0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,yn,ezr,erz,z0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,yn,ezr,erz,z0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,un,ut,ue,yn,ezr,erz,z0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,un,ut,ue,yn,ezr,erz,z0x0]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,ut,uk,yn,ez,kz,kwz,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.pay.pole.1,un,uv,yn,cm,ie,gr,her,z0x0,sB]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.pay.pole.1,un,uv,yn,cm,ie,hw,ef,gr,her,sB]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.so,h.pay.pole.1,un,uv,av,yn,hg,hk,hs,hL,Z10,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.so,h.pay.pole.1,un,uv,yn,hg,hk,hs,hL,Z10,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.so,h.pay.pole.1,un,uv,av,yn,hg,hk,hs,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.so,h.pay.pole.1,un,uv,yn,hg,hk,hs,Z10,Z11,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.so,h.pay.pole.1,un,uv,av,yn,hg,hk,hs,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.so,h.pay.pole.1,un,uv,yn,hg,hk,hs,Z10,Z11,sB,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ue,yn,hk,rv,g0x0,Z10,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,av,yn,cm,hk,lmu,g0x0,sn,sB,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,ut,uv,yn,cm,hk,rv,lmu,g0x0,sn,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pole.1,un,av,yn,hg,hw,high.eq,la,wax0,wax1,sB]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,uv,av,yn,hg,high.eq,wax0,sB]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,uv,av,yn,hg,high.eq,wax0,wax1,sB]
   ·rcases ubS h.q.hp (by decide) (89) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.pay.pole.1,un,av,yn,hg,high.eq,la,wax0,sB,Z20]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,ut,av,ay,hg,high.eq,wax0,sB,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,sB,Z20,Z31,Z35]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,uv,av,ay,high.eq,high.w2,lm,g0x0,wax0,wax1,sn,Z20]
    ·rcases ubS h.q.hp (by decide) (85) with Z30|Z30
     ·linarith only[h.q.hc,h.bi,un,ut,av,yn,hg,high.eq,high.w2,lm,wax0,wax1,sB,Z22,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,uv,ay,ie,high.eq,g0x0,wax0,wax1,sB,Z22,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,ay,high.eq,high.w2,high.w5,lm,g0x0,wax0,wax1,sn,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.bi,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z21,Z22]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z21,Z30]
     ·linarith only[ie,high.w2,Z21,Z30,Z31]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,av,yn,high.eq,lm,g0x0,wax0,sn,sB,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,sn,Z30,Z31,Z35]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,ut,uv,ay,high.eq,high.w2,high.w5,lm,g0x0,Z20,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,uv,av,yn,high.eq,high.w2,g0x0,g0x1,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,uv,av,yn,cm,high.eq,g0x0,sB,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,ut,av,yn,cm,high.eq,high.w2,la,g0x0,sn,Z10,Z11]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,ut,uv,ay,cm,high.eq,high.w2,high.w5,lm,g0x0,sn,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases ubV hb0 (by decide) (26) with Z20|Z20
    ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,ut,av,yn,high.eq,lm,la,g0x1,sn,sB,Z10,Z20]
    ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,ut,av,yn,cm,high.eq,lm,la,sn,sB,Z10,Z20]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,g0x1,sn,Z11,Z15]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5189 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 256 d E → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F5189 z:=by
 have h:=pay ⟨4000000500,2445337798,-3999999980,984375045,1015625070,-1999999975,-384285600,163849157,283364811,10,0,151820549,-976562380,0,246093751,0,0⟩ (3735848108) (by decide) (by decide) (by decide) cast75xs735k7
 change (1427078531476992+((-566729622)*z.cr+(6737321520*z.db+(8655397204*z.dt+(4000000230*z.du+((-20)*z.joint+((-984375045)*z.x10+((-768571200)*z.x14+(1968749810*z.x15+((-2031250140)*z.x17+(1360847980*z.x18+((-7329597740)*z.x19+((-7471696216)*z.x23+(327698314*z.x27+((-8000001000)*z.x4+((-4890675596)*z.x5+(7999999960*z.x6+(-327698314)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj43k1:EvenRules53 128 ⟨500,500,1277715,-1302660,2906104,-1603304,-1302707,0,1023718,86763895,282432,1882665,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with Z0|Z0|Z0
  ·rcases h.neg hz with Z10|⟨Z10,Z11⟩
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.pay.pos,re,un,ut,erz,Z0,Z10]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,Z0,Z30]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.pay.pos,un,uk,ue,ezr,Z0,Z20]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.pay.pos,h.pay.pole.1,re,ut,ue,Z0,Z10]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,h.pay.floor,ut,rb,ez,az,hz.hw,Z0]
  ·rcases h.cash67 with Z10|⟨Z10,Z11⟩
   ·rcases ubS h.q.hp (by decide) (31) with Z20|Z20
    ·linarith only[h.q.hv.1,ez,kwz,Z0,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hK,h.pay.pos,un,ut,Z0,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.pay.pos,av,uk,ez,kwz,Z0,Z10,Z11]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with Z0|Z0
  ·rcases ubV hb0 (by decide) (-1) with Z10|Z10
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hK,h.pay.pole.1,h.pay.floor,uk,yn,ya,rb,hg,ie,Z10]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.pay.pos,h.pay.pole.1,ur,hg,ie,hw,Z0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,h.pay.floor,ut,yn,ya,rb,hg,ie,hw,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with Z0|Z0
  ·rcases ubS h.q.hp (by decide) (51) with Z10|Z10
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,un,ut,cm,hg,ie,high.eq,Z0,Z10]
    ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,av,yn,ya,cm,hg,ie,high.eq,Z0,Z10,Z20]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ay,cm,hg,high.eq,Z0,Z10,Z20]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,Z0,Z10]
  ·rcases h.bucket hg with Z10|⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11⟩
   ·rcases h.ubv high.toHigh53 with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,um,av,ie,high.eq,lm,Z0,Z10,Z21]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,un,ut,ie,high.eq,high.w2,Z0,Z10,Z21,Z23]
    ·linarith only[h.q.hc,h.q.hi,h.pay.floor,un,ut,ie,high.eq,high.w5,Z0,Z10,Z21,Z23]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,un,ut,ie,high.eq,high.w5,lm,Z0,Z10,Z23]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,un,ut,ie,high.eq,high.w5,lm,Z0,Z10,Z23]
   ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,ya,ie,high.eq,lm,Z10,Z11]
   ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,ya,cm,ie,high.eq,lm,Z10]
   ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,yn,ya,cm,ie,high.eq,lm,Z11]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5037 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5037 z:=by
 have h:=pay ⟨500,500,1277715,-1302660,2906104,-1603304,-1302707,0,1023718,86763895,282432,1882665,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xj43k1⟩⟩
 change (1365861466112+((-564864)*z.back+((-2047436)*z.cr+(3206982*z.db+(2089910*z.dt+(3206888*z.du+((-173527790)*z.joint+(1302660*z.x10+((-2605414)*z.x14+((-2605600)*z.x15+((-5812208)*z.x17+(1302587*z.x18+((-1903595)*z.x19+((-1000)*z.x4+((-1000)*z.x5+(-2555430)*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
