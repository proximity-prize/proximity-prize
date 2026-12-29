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
theorem uwy (z:wb9) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0<=T0 2048 z d):F889 z:=
 let d:Line53:=⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uA2k (P:=2048) (by decide))⟩)
theorem uAga (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=T0 16 z d+C*z.mix):VAJ z:=
 let d:Line53:=⟨29009684881,9504843941,-18409402256,5148463509,6732603666,-9398949219,-4356385431,0,1386122637,11775164454,0,50000006000,-2772239274,100,99008760,198017520,198017520⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uB7y⟩)
theorem uAgb (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C -> 0<=T0 2048 z d+C*z.mix):F891 z:=
 let d:Line53:=⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,(uBTo (P:=2048) (by decide))⟩)
theorem uAyr (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):F892 z:=
 let d:Line53:=⟨30000003000,30000003000,-29999997000,7508089148,16151988220,-23660061368,-172718703,0,3273111490,30000005000,798963576,4605745889,-14250298934,2185075521,1156579993,1531915571,14393263⟩
 _lC 2 d 326579925 (by decide +kernel) (pay d 326579925 ⟨by decide,by decide,by decide,uCg6⟩)
theorem uAgc (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):F893 z:=
 let d:Line53:=⟨27843561767,30000003000,-29999997000,6312647538,17390205442,-23702836980,782101259,0,3558134681,5000,908615435,1352544232,-15324306193,30000000100,1241315727,1691468797,352309526⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgY⟩)
theorem uCL4 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C -> 0<=T0 1024 z d+C*z.mix):F894 z:=
 let d:Line53:=⟨27946993183,26847897382,-29999997000,5015298822,19460820723,-24476103545,-4227591501,0,30000000000,30000005000,545261953,813912350,-10390019563,100,1008593595,0,458371876⟩
 _lC 2 d 371717383 (by decide +kernel) (pay d 371717383 ⟨by decide,by decide,by decide,uCg8⟩)
theorem uAgd (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=T0 512 z d+C*z.mix):F895 z:=
 let d:Line53:=⟨28483374605,24370909273,-39999997000,8705776228,15698283608,-24404059436,-648720163,0,40000000000,40000000120,598568751,1385242775,-14010769711,40000000010,1061478717,1133473909,54060014⟩
 _lC 2 d 391859546 (by decide +kernel) (pay d 391859546 ⟨by decide,by decide,by decide,uChP⟩)
theorem uAys (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):F896 z:=
 let d:Line53:=⟨28091377886,26704594742,-30444914684,6402957724,18452356975,-24855314299,-2235014276,0,4885921767,40000000120,548192364,994008374,-12788673296,10,887551958,285720709,279376785⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCg4⟩)
theorem uAge (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):VbT z:=
 let d:Line53:=⟨21293781504,3481619456,-55705911296,14748901168,13104054480,-25078588928,-3770513616,0,5534756257,15037795328,0,3279587072,-12010397648,2915577000,724568288,136729678,156999218⟩
 _lC 2 d 485929500 (by decide +kernel) (pay d 485929500 ⟨by decide,by decide,by decide,uBRy⟩)
theorem uAyt (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=T0 512 z d+C*z.mix):F898 z:=
 let d:Line53:=⟨30000003000,30000003000,-29766848874,9071073438,18263654589,-27334712027,-385746893,0,3728324814,5000,818312003,1624133669,-16110779707,30000000100,1293133774,1683118477,32145581⟩
 _lC 2 d 373305664 (by decide +kernel) (pay d 373305664 ⟨by decide,by decide,by decide,uCgj⟩)
theorem uAgf (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):F899 z:=
 let d:Line53:=⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩
 _lC 2 d 1003477568 (by decide +kernel) (pay d 1003477568 ⟨by decide,by decide,by decide,uCgl⟩)
theorem uAyu (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F900 z:=
 let d:Line53:=⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBGK (P:=1024) (by decide))⟩⟩)
theorem uAgg (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):F900 z:=
 let d:Line53:=⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBGK (P:=512) (by decide))⟩⟩)
theorem uAgh (z:wb9) (pay:∀ (d:Line53),ub6 .p 2048 d -> 0<=T0 2048 z d):F901 z:=
 let d:Line53:=⟨30000003000,3000,-29547674549,1745606342,30000008000,-30000000000,-6229440588,0,3097632815,30000005000,1467349263,1994124966,-13601422574,30000000100,431147447,835403219,1561771521⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uChE (P:=2048) (by decide))⟩)
theorem uAgi (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C -> 0<=T0 1024 z d+C*z.mix):F902 z:=
 let d:Line53:=⟨30000003000,3000,-29999997000,4629935420,30000008000,-30000000000,4629927420,0,7047605905,5000,1731496871,2597250556,-26601014847,4210821647,2001197222,1940062516,250324856⟩
 _lC 2 d 701803591 (by decide +kernel) (pay d 701803591 ⟨by decide,by decide,by decide,uCgh⟩)
theorem uAyv (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):F903 z:=
 let d:Line53:=⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩
 _lC 1 d 276694793 (by decide +kernel) (pay d 276694793 ⟨by decide,by decide,by decide,uCgi⟩)
theorem uAgj (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):jzc z:=
 let d:Line53:=⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uASI (P:=128) (by decide))⟩)
theorem VXt (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):FcR z:=
 let d:Line53:=⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uASI (P:=512) (by decide))⟩)
theorem uAyx (z:wb9) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0<=T0 1024 z d):F906 z:=
 let d:Line53:=⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uASI (P:=1024) (by decide))⟩)
theorem VOe (z:wb9) (pay:∀ (d:Line53),ub6 .f 2048 d -> 0<=T0 2048 z d):F907 z:=
 let d:Line53:=⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uASI (P:=2048) (by decide))⟩)
theorem jOB (z:wb9) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0<=T0 2048 z d):VKN z:=
 let d:Line53:=⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uChA (P:=2048) (by decide))⟩)
theorem uAyy (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=T0 512 z d+C*z.mix):F909 z:=
 let d:Line53:=⟨34952697272,13779730243,-39999997000,10306600117,12536744275,-22843343992,-1687653692,0,5599945365,120,155490301,2781210362,-11570208831,2905037592,715289234,60291698,140637788⟩
 _lC 1 d 484172930 (by decide +kernel) (pay d 484172930 ⟨by decide,by decide,by decide,uChQ⟩)
theorem uCL5 (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):F910 z:=
 let d:Line53:=⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCge⟩)
theorem uAyz (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):F911 z:=
 let d:Line53:=⟨30000003000,3000,-29999997000,4154545576,18670232468,-22824762044,0,0,1608989591,30000005000,1054983481,1359852959,-13968809825,30000000100,1443237485,1838072189,178776621⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uCgu (P:=2048) (by decide))⟩)
theorem uAgl (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):F912 z:=
 let d:Line53:=⟨30000003000,30000003000,-29999997000,3190796784,19386661036,-22577441820,3190788784,0,5398527700,5000,1128872591,2031975764,-17341589694,3085961213,1258625361,1000345077,176795138⟩
 _lC 1 d 514326852 (by decide +kernel) (pay d 514326852 ⟨by decide,by decide,by decide,uCg5⟩)
theorem uAy0 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=T0 512 z d+C*z.mix):F913 z:=
 let d:Line53:=⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩
 _lC 1 d 878825125 (by decide +kernel) (pay d 878825125 ⟨by decide,by decide,by decide,uCgm⟩)
theorem uAgm (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F914 z:=
 let d:Line53:=⟨30000003000,10600397611,-29999997000,7484816471,15992632671,-23477433142,769719451,0,8024429180,27255329671,854635224,2788799831,-15090665610,3911725813,1140340250,249998776,651954285⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgX⟩)
theorem uAy1 (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F915 z:=
 let d:Line53:=⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgt⟩)
theorem uAy2 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):F916 z:=
 let d:Line53:=⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩
 _lC 1 d 343692553 (by decide +kernel) (pay d 343692553 ⟨by decide,by decide,by decide,uCg7⟩)
theorem uAy3 (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):F917 z:=
 let d:Line53:=⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgs⟩)
theorem uCL6 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):F918 z:=
 let d:Line53:=⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩
 _lC 1 d 1004830867 (by decide +kernel) (pay d 1004830867 ⟨by decide,by decide,by decide,uCg9⟩)
theorem uAy4 (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):F919 z:=
 let d:Line53:=⟨31020188877,28671698368,-32674994521,9252307227,17420862983,-26673169809,0,0,7098620893,40000000120,589436765,1624199126,-15963209875,11146319472,1091229008,855541381,602111327⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgv⟩)
theorem jLx (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=T0 32 z d+C*z.mix):xrG z:=
 let d:Line53:=⟨30438450427,30438450427,-32104143378,7166552869,19053318788,-26219871258,-5273189846,0,1453037005,40000000120,689006442,990446953,-10741994980,10,1165195095,0,0⟩
 _lC 1 d 1013535800 (by decide +kernel) (pay d 1013535800 ⟨by decide,by decide,by decide,uChH⟩)
theorem uAy5 (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):VQF z:=
 let d:Line53:=⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCg0⟩)
theorem uAy6 (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):xcg z:=
 let d:Line53:=⟨60000003000,39260529316,-59999997000,13823468743,16176531657,-30000000000,-5116928808,0,5294391556,52317880915,0,60000000200,-12058671158,10,808671358,0,294132864⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCDt⟩)
theorem jMk (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=T0 32 z d+C*z.mix):xtl z:=
 let d:Line53:=⟨40000003000,28980354650,-39999997000,12708981370,19810349184,-32519330154,-7298116980,0,49389897,120,289459795,370338461,-10822990459,10,1160958962,0,29907432⟩
 _lC 1 d 984997987 (by decide +kernel) (pay d 984997987 ⟨by decide,by decide,by decide,uChI⟩)
theorem VHp (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0<=T0 64 z d+C*z.mix):F924 z:=
 let d:Line53:=⟨40000003000,40000003000,-34095855828,11492019193,19004005358,-30496024150,-1724049067,0,3884337939,35590172436,863997810,4293873037,-16695680471,2615101080,1270249949,1833483167,28010790⟩
 _lC 1 d 390808951 (by decide +kernel) (pay d 390808951 ⟨by decide,by decide,by decide,uChM⟩)
theorem uAy8 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=T0 32 z d+C*z.mix):VLM z:=
 let d:Line53:=⟨40000003000,40000003000,-30861891746,5084580538,24392237421,31073967591,-10885502214,798575016,4881713837,120,775158632,200,-7552515981,10,0,1122967437,464845986⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uChK⟩)
theorem uAgn (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):F926 z:=
 let d:Line53:=⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgx⟩⟩)
theorem jX0 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C -> 0<=T0 64 z d+C*z.mix):jyC z:=
 let d:Line53:=⟨39714910632,36873116209,-39999997000,8284590393,24361047236,-32645637229,-6139042981,0,666541294,120,724176780,1538013656,-12866292612,10,1227671252,0,0⟩
 _lC 1 d 1325934634 (by decide +kernel) (pay d 1325934634 ⟨by decide,by decide,by decide,uChN⟩)
theorem uAgo (z:wb9) (pay:∀ (d:Line53),ub6 .f 2048 d -> 0<=T0 2048 z d):F928 z:=
 let d:Line53:=⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uCg1 (P:=2048) (by decide))⟩)
theorem uAzA (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):F929 z:=
 let d:Line53:=⟨40000003000,40000003000,-39999997000,14665598443,18249581226,-32915179269,-19454822929,602620952,5960015932,120,516898034,200,22967305,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgy⟩⟩)
theorem Vtb (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):FvY z:=
 let d:Line53:=⟨38717187836,36038145641,-39999997000,8026177800,24730493703,-32756671103,-1650618020,0,8087457806,30995242319,732259644,3265364244,-18007603139,10,1132126749,0,449303211⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCg3⟩)
theorem uAgp (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):F931 z:=
 let d:Line53:=⟨40000003000,16341214572,-39999997000,9689104149,21744602718,31433706467,206204487,0,9476556034,120,1097540355,2195080901,-20094063849,4845650084,1531073502,0,206182762⟩
 _lC 1 d 807608346 (by decide +kernel) (pay d 807608346 ⟨by decide,by decide,by decide,uChJ⟩)
theorem FZY (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0<=T0 16 z d+C*z.mix):FmY z:=
 let d:Line53:=⟨50000003000,50000003000,-47214168786,20573774918,18453357118,-39027116036,-5818416474,0,4707940323,5000,0,50000006000,-16147732412,2652531269,1562500000,541274433,182509688⟩
 _lC 1 d 442088528 (by decide +kernel) (pay d 442088528 ⟨by decide,by decide,by decide,uB7x⟩)
theorem uAgr (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=T0 512 z d+C*z.mix):F933 z:=
 let d:Line53:=⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩
 _lC 1 d 746032205 (by decide +kernel) (pay d 746032205 ⟨by decide,by decide,by decide,uCgg⟩)
theorem uAzB (z:wb9) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0<=T0 2048 z d):F934 z:=
 let d:Line53:=⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uChB (P:=2048) (by decide))⟩)
theorem xza (z:wb9) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):xq0 z:=
 let d:Line53:=⟨149575262208,149575262208,-419873515520,92387985840,117548771920,-209936757760,-57187276368,0,4073727925,144985747456,0,0,-62133052084,0,5909514496,117893546,4237923718⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBR7⟩)
theorem uAzC (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):F936 z:=
 let d:Line53:=⟨404487143022,315840841210,-377297391341,142348376383,106352149241,-109509867761,-142035131730,0,35369747836,2000,0,6000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uChT⟩⟩)
theorem uAzD (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):F937 z:=
 let d:Line53:=⟨404315577830,315755069231,-303812053970,142075992713,106556994035,-35518996678,-142075986713,0,35518996678,2000,0,6000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uChS⟩⟩)
theorem XnD (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):FTv z:=
 let d:Line53:=⟨1261226765088,1261226765088,-1186755644160,415232635932,567549738372,-982782374304,-260005554148,69611097696,10368723011,0,0,0,-286442990784,0,39413336409,0,0⟩
 _lC 2 d 21464940858 (by decide +kernel) (pay d 21464940858 ⟨by decide,by decide,by decide,uB7v⟩)
theorem uAzE (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):F939 z:=
 let d:Line53:=⟨48595782181440,48595782181440,-81784100749184,0xc3f2d35392c,27426569438868,-40892050374592,-0xaf9bf918514,0,4561084674908,81784100749184,743952391168,0xff2ec48140,-0xbf1b8e2156e,0,855670904869,751417289778,1242646893238⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBSg⟩)
theorem uAzF (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F940 z:=
 let d:Line53:=⟨714409930403648,714409930403648,-0x4a0285609b280,0xdc1034e9546c,409035339433172,-650997504727360,-21449742927508,0,0x9f8cdbe3f8d1,0x4a0285609b280,0xd3b4ba463c0,35848894991328,-383120178704458,86946883270548,32870232494305,0xa63dc44809c,0xd2dfbae93ee⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQf⟩)
theorem uAgs (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):jUP z:=
 let d:Line53:=⟨0x5438d19c25980,0x5438d19c25980,-0xd4ee84f2731c0,0x3e2bee787c6ac,779232696062516,-0x6a774279398e0,-387913698939604,0,0x801a82637cbe,0x7349fba6591c0,0,0xb1f386e89fb0,-686194123013740,0x61ba0c52aa72,58530224446663,78625447542046,0xd1bd139d6aa⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQn⟩)
theorem VJt (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):F942 z:=
 let d:Line53:=⟨5204537013636096,0,-0x3db90dace8b400,0xf80c0eaee180c,0xf5bc5eb8641f4,-8686720982997504,-840846299427828,0,0x95d55f903e9dc,-23161715200,0,0x62f839144a700,-0xe920061a6d063,0x48328abf34514,0xd4d65d94b7c5,0,0xc086c753362e⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQl⟩)
end uga.Frame
section
namespace ube.ubf
theorem zWd:EvenRules53 32 ⟨17178748,12111429,-10545416,5620871,6458650,-11572386,-7364018,325971,2648636,18951426,285021,-167538,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  obtain Z0|Z0|Z0:=cost
  obtain Z10|Z10:=ubS h.q.hp (by decide) (3);obtain Z20|Z20:=ubS h.q.hp (by decide) (1);obtain ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩:=h.ucJ;obtain Z40|Z40:=ubS h.modT (by decide) (0);obtain Z50|Z50:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZgG 1 uk h.bi Z0 az ez ezr h.pay.pos h.q.hc Z50 ay h.q.hv.1 Z40 Z30;exact Zow 26 Z50 h.pay.pos h.bi uk erz ez Z20 h.q.hc Z40 Z30 h.q.he.2 h.q.hv.1
  obtain Z50|Z50:=ubS h.q.hp (by decide) (0);exact Zow 13 h.so yn Z0 erz Z50 ez h.bi h.pay.pos Z40 un h.q.hc h.q.hv.1;exact Zow 7 Z0 az h.so h.pay.pos ay Z40 h.bi un h.q.hc h.q.hi Z50 h.q.he.2 h.q.hv.1;obtain Z40|Z40:=ubS h.q.hp (by decide) (0);obtain Z50|Z50:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain Z60|Z60:=step53 i (0);exact Zow 21 yn Z0 erz Z40 h.q.hr h.pay.pos ut h.bi Z60 un h.q.hc h.q.hv.1;obtain Z70|Z70:=step53 k (-1)
  exact Zow 24 un h.pay.pos h.pay.pole.1 ay Z31 h.so Z0 h.q.hc Z70 h.q.hr ez Z60 h.q.hv.1;exact Zow 22 yn un h.pay.pos h.pay.pole.1 Z0 Z40 ez h.q.hv.1 h.q.hc h.bi Z70 Z60;obtain Z60|Z60:=step53 i (0);exact Zow 4 Z0 erz Z40 h.limit Z50 ya h.pay.pos ut un h.bi Z60 h.q.hc h.q.hv.1;exact Zow 15 h.so Z50 Z0 h.pay.pos un h.pay.pole.1 h.bi h.q.hc h.q.hr ez h.q.hv.1 Z60;obtain Z50|Z50:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zow 3 Z0 h.so Z31 Z40 h.q.he.1 h.pay.pos ut un h.q.hc h.bi h.q.hi Z50 ay
  exact Zow 25 Z50 h.pay.pos ut h.so erz h.bi h.b0 un Z40 h.q.hc h.q.he.2 h.q.hv.1;obtain Z40|Z40:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain Z50|Z50:=ubS h.q.hp (by decide) (0);exact Zab 21 h.q.he.2 Z32 Z50 Z0 Z31;exact Zow 12 h.so ez h.bi erz az Z0 Z50 h.pay.pos ut un h.q.hc Z40 ay;exact Zow 18 Z31 Z0 h.so h.bi h.pay.pos ut h.q.hi un Z40 ya h.q.hc h.q.he.2 h.q.hv.1;obtain Z40|Z40:=ubS h.q.hp (by decide) (0);exact Zab 21 h.q.he.2 Z32 Z40 Z0 Z31
  obtain Z50|Z50:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zow 10 h.so Z0 ez Z40 h.pay.pos ut un h.q.hc az h.bi h.b0 Z50 ay;exact Zow 25 Z50 h.pay.pos ut h.so erz h.bi h.b0 un Z40 h.q.hc h.q.he.2 h.q.hv.1;obtain Z40|Z40:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain Z50|Z50:=ubS h.q.hp (by decide) (0);exact Zab 21 h.q.he.2 Z32 Z50 Z0 Z31;exact Zow 11 h.so Z0 ez Z50 h.pay.pos ut un h.q.hc h.bi az h.q.hi Z40 ay
  exact Zow 17 Z31 Z0 h.so h.pay.pos ut h.bi h.b0 un Z40 ya h.q.hc h.q.he.2 h.q.hv.1;obtain Z40|Z40:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain Z50|Z50:=ubS h.q.hp (by decide) (0);exact Zab 21 h.q.he.2 Z32 Z50 Z0 Z31;exact Zow 8 Z0 Z33 h.so h.bi az Z31 Z50 h.pay.pos ut un h.q.hc Z40 ay;exact Zow 19 Z31 h.so erz az h.bi h.pay.pos ut Z40 ya un h.q.hc h.q.he.2 h.q.hv.1;obtain Z40|Z40:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain Z50|Z50:=ubS h.q.hp (by decide) (0)
  exact Zab 21 h.q.he.2 Z32 Z50 Z0 Z31;exact Zow 27 h.bi Z0 h.so Z33 Z31 Z50 h.pay.pos ut un h.q.hc h.q.hv.1 Z40 ay;obtain Z50|Z50:=step53 p (4);exact ZaH 10 h.q.hv.1 h.so Z33 Z50 ez Z20 Z0 Z31 h.b0 Z40 ya;exact Zow 20 Z31 h.so erz az h.bi ut Z50 Z40 ya un h.q.hc h.q.he.2 h.q.hv.1;exact Zow 5 Z0 az h.so h.pay.pos un ay h.pay.pole.1 h.bi h.q.hc h.q.hi Z20 h.q.he.2 h.q.hv.1;exact Zow 6 Z0 az h.so h.pay.pos un ay h.pay.pole.1 h.bi h.q.hc h.q.hi Z10 h.q.he.2 h.q.hv.1
  obtain Z10|Z10:=ubS (show (a-a%2)%2=0 by omega) (by decide) (33);exact Zow 16 h.so hz.hw az Z0 erz ez h.bi un h.pay.pos h.pay.pole.1 ay h.q.hc h.q.hv.1;obtain Z20|Z20:=ubS (show (a-a%2)%2=0 by omega) (by decide) (35);obtain Z30|Z30:=ubV hb0 (by decide) (1);exact ZgG 0 h.bi h.pay.floor h.so Z30 erz h.limit ez un h.pay.pole.1 Z10 ya h.q.hc h.q.hv.1;exact Zow 23 un h.pay.pole.1 h.pay.floor Z30 erz az Z20 ay h.q.hc h.bi ez h.q.he.1 h.q.hv.1
  exact Zow 9 h.pay.floor h.so h.bi erz h.limit ez h.pay.pos un h.pay.pole.1 Z20 ya h.q.hc h.q.hv.1;exact Zow 14 h.so yn Z0 kwz h.bi h.q.hi h.pay.pos un h.pay.pole.1 h.q.hc h.q.hv.1 h.q.he.2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain Z0|⟨Z0,Z1⟩:=h.cash67
  obtain Z10|Z10:=ubV hb0 (by decide) (0);obtain Z20|Z20:=step53 i (0);obtain Z30|Z30:=step53 k (0);obtain Z40|Z40:=ubV hb0 (by decide) (-1);exact ZoH 3 hg yn un Z40 h.so ie h.q.he.1 h.pay.pos h.pay.pole.1 h.q.hc h.bi h.q.hK Z30;obtain Z50|Z50:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZoH 1 hg yn un h.pay.pos h.pay.pole.1 h.q.hc h.so h.b0 h.q.he.1 h.q.hr Z20 Z30 h.q.hv.1;exact Zae 23 h.q.hv.1 h.so Z40 h.limit Z50 ya h.b0 Z20 Z30
  obtain Z40|Z40:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZoH 5 hg yn Z10 h.so ie h.q.he.1 h.pay.pos ut un h.q.hc Z30 h.bi h.b0;obtain Z50|Z50:=ubS h.q.hp (by decide) (0);exact Zab 23 h.q.he.2 h.limit Z40 ya Z20 Z50;exact ZoH 7 hg Z40 Z10 h.so ie h.q.he.1 h.pay.pos ut un h.q.hc Z30 h.bi h.b0;exact ZoH 11 Z10 hg yn h.so h.pay.pos ut h.bi un h.q.hc re ie h.q.hv.1 Z20;exact ZoI 20 h.so hg yn Z10 hw ie h.q.he.1 h.pay.pos ut un h.q.hc h.bi h.b0;obtain Z10|Z10:=ubV hb0 (by decide) (0)
  obtain Z20|Z20:=ubS h.modT (by decide) (0);exact ZoH 8 hg Z10 h.so uk h.bi h.b0 h.pay.pos av ay h.q.hc h.q.he.1 uv Z20 Z0;exact ZoH 12 Z10 hg yn h.so h.pay.pos Z20 h.bi un h.q.hc h.q.hi h.q.hr h.q.he.1 h.q.hv.1;exact ZoI 21 h.so hg yn Z10 hw un ie h.q.he.1 h.pay.pos Z0 h.q.hc h.bi h.q.hi
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain Z0|Z0:=ubV hb0 (by decide) (2)
  obtain Z10|Z10:=ubS h.q.hp (by decide) (12);exact ZoI 22 h.so Z0 yn la high.eq ie Z10 un h.pay.pos h.pay.pole.1 cm h.b0 hg h.q.hv.1;obtain Z20|Z20:=step53 e (0);obtain Z30|Z30:=step53 k (19);obtain Z40|Z40:=ubV hb0 (by decide) (1);exact Zan 13 h.q.hv.1 h.q.ha h.so high.eq ie Z40 hw h.b0 hg Z20;exact ZaC 17 h.q.hv.1 Z40 h.so ie h.b0 Z10 Z20 Z30;obtain Z40|Z40:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain Z50|⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51⟩:=h.bucket hg
  obtain Z60|Z60:=ubS h.q.hp (by decide) (13);exact ZoH 2 hg yn un h.pay.pos h.pay.pole.1 Z0 Z60 h.q.hc ie Z20 h.bi Z30 h.q.hi;obtain Z70|Z70:=ubV hb0 (by decide) (1);exact gk 1 hw Z70 Z30;exact ZoJ 16 un h.pay.pos h.pay.pole.1 h.q.hc Z70 h.bi high.eq Z40 ay Z60 ie h.q.hv.1 Z50 h.q.hi;exact Zan 14 h.q.hv.1 h.q.ha h.so high.eq ie Z0 hw h.b0 Z50 Z20;exact Zaa 19 h.q.hv.1 h.q.ha h.so high.eq h.q.hv.2 Z0 hw h.b0 Z50;exact Zaa 20 h.q.hv.1 h.q.ha h.so high.eq h.q.hv.2 Z0 hw h.b0 Z50
  obtain Z50|Z50:=ubS h.q.hp (by decide) (14);exact ZfO 17 high.eq Z0 h.so h.bi un h.pay.pos h.pay.pole.1 Z40 ya cm hg ie h.q.hi h.q.hv.1;obtain Z60|Z60:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);exact ZoH 14 Z0 h.so high.eq cm un h.pay.pos h.pay.pole.1 Z60 h.bi ay Z50 ie h.q.hi h.q.hv.1;exact ZfO 18 high.eq Z0 h.so h.bi un h.pay.pos h.pay.pole.1 Z60 ya cm hg ie h.q.hi h.q.hv.1;obtain Z30|Z30:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain Z40|Z40:=step53 k (19)
  obtain Z50|Z50:=ubV hb0 (by decide) (1);exact ZoJ 5 hw la h.so Z50 high.eq yn h.pay.pos ut h.b0 un cm hg h.q.hv.1 Z20;exact ZoJ 20 h.pay.pos ay high.eq h.so h.b0 ut Z0 un cm hg Z10 Z40 h.q.hv.1 Z20;obtain Z50|⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51⟩:=h.bucket hg;obtain Z60|Z60:=ubS h.q.hp (by decide) (13);obtain Z70|Z70:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZoJ 13 un h.pay.pos h.pay.pole.1 h.so Z40 h.q.hc h.bi h.q.hi high.eq Z70 ay Z10 Z50 Z20
  exact ZoH 6 hg Z70 un h.pay.pos h.pay.pole.1 h.so Z0 Z10 h.q.hc h.bi h.q.hi Z40 Z20;exact ZoJ 14 un h.pay.pos h.pay.pole.1 h.so Z40 h.q.hc h.bi h.q.hi high.eq Z30 ay Z50 Z60 Z20;exact ZoJ 6 hw la h.so Z0 high.eq yn un h.pay.pos h.pay.pole.1 h.b0 Z51 Z50 h.q.hv.1 Z20;exact Zaa 19 h.q.hv.1 h.q.ha h.so high.eq h.q.hv.2 Z0 hw h.b0 Z50;exact Zaa 20 h.q.hv.1 h.q.ha h.so high.eq h.q.hv.2 Z0 hw h.b0 Z50;obtain Z40|Z40:=ubS h.q.hp (by decide) (13);exact ZaH 26 h.q.he.2 h.b0 h.so Z0 high.eq Z40 h.q.hv.2 Z30 ya h.q.hv.1 hg
  obtain Z50|⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51⟩:=h.bucket hg;obtain Z60|Z60:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZoJ 15 un h.pay.pos h.pay.pole.1 h.so h.q.hv.1 h.q.hc h.bi h.q.hi high.eq Z60 ay Z40 Z50 Z20;obtain Z70|Z70:=ubS h.q.hp (by decide) (14);exact ZoJ 19 h.pay.pos un h.so h.b0 h.pay.pole.1 h.q.hc Z0 high.eq Z60 ya Z70 Z20 hg h.q.hv.1;exact ZoH 13 Z0 high.eq h.so h.pay.pos un ay h.pay.pole.1 Z50 h.bi h.q.hc h.q.hi Z70 h.q.hv.1 Z20
  exact Zam 22 h.q.hv.1 h.so ya Z30 high.eq h.q.hv.2 Z0 hw h.b0 Z50;exact Zam 23 h.q.hv.1 h.so ya Z30 high.eq h.q.hv.2 Z0 hw h.b0 Z50;exact Zam 24 h.q.hv.1 h.so ya Z30 high.eq h.q.hv.2 Z0 hw h.b0 Z50;obtain Z10|⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11⟩:=h.bucket hg;obtain ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩:=h.ubv high.toHigh53;obtain Z30|⟨Z30,Z31⟩:=h.cash67;exact yk 6 Z20 Z30;obtain Z40|Z40:=ubS h.q.hp (by decide) (11)
  obtain Z50|Z50:=ubS h.modT (by decide) (0);exact ZoJ 2 ie Z31 h.bi lm Z0 Z40 high.eq ay av h.q.hv.1 h.q.hc Z50 Z20 Z10;obtain Z60|Z60:=ubS h.q.hp (by decide) (10);obtain Z70|Z70:=ubS h.modT (by decide) (12);exact ZoJ 12 yn Z31 Z70 un high.eq h.q.hc h.bi Z0 high.w2 ie Z10 Z60 h.q.he.2 h.q.hv.1;exact ZoH 4 hg yn h.pay.pos Z70 Z0 h.bi high.w2 ie un h.q.hc Z60 h.q.he.2 h.q.hv.1;obtain Z70|Z70:=ubS h.modT (by decide) (10);obtain Z80|Z80:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Zje 0 Z31 Z70 un h.q.hc h.bi ie Z0 high.eq Z80 ay Z60 h.q.he.1 h.q.hi Z10;exact Zje 9 high.w2 Z31 h.bi ie Z0 lm Z40 high.eq Z70 un h.q.hc Z80 ya Z10;obtain Z80|Z80:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZoH 26 Z31 h.pay.floor un h.q.hc h.bi Z0 ie h.q.hi high.eq Z80 ay Z60 h.q.he.1 Z10;obtain Z90|Z90:=ubS h.modT (by decide) (11);obtain Z100|Z100:=step53 i (0);obtain Z110|⟨Z110,Z111,Z112⟩:=h.fix;exact Zac 0 un Z70 Z110
  exact ZoI 4 lm h.pay.floor Z0 high.eq Z40 Z70 un h.q.hc Z10 h.bi Z80 ya Z111 Z100;exact Zje 15 ay Z31 Z90 h.q.hc un Z0 high.eq lm Z40 ie h.q.hv.1 h.bi Z100 Z10;obtain Z100|Z100:=step53 i (0);exact ZoI 5 lm h.pay.floor high.w2 Z0 high.eq Z40 Z90 un h.q.hc Z10 h.bi Z80 ya Z100;exact ZoJ 23 h.pay.pos ay Z0 high.eq lm Z40 Z90 ie h.q.hv.1 un h.q.hc h.bi Z10 Z100;obtain Z50|Z50:=ubS h.modT (by decide) (10);obtain Z60|Z60:=ubS h.modT (by decide) (0)
  exact Zje 12 ay Z31 h.q.hc high.eq h.bi Z0 high.w5 ie Z40 uv Z60 Z20 h.q.he.1 Z10;obtain Z70|Z70:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);obtain Z80|Z80:=step53 p (342);exact Zje 1 Z31 Z50 un h.q.hc h.bi ie Z0 high.eq Z70 ay Z40 h.q.he.1 h.q.hi Z10;exact ZoH 18 Z60 Z80 un h.q.hc Z0 h.bi high.eq Z70 ay ie Z40 h.q.he.1 h.q.hi Z10;obtain Z80|Z80:=ubV hb0 (by decide) (3);obtain Z90|Z90:=ubS h.q.hp (by decide) (12);exact ZoJ 3 ie Z31 h.bi high.w5 Z0 high.eq Z90 h.q.hv.1 Z50 h.q.hc un Z70 ya Z10
  obtain Z100|Z100:=ubS h.modT (by decide) (1);exact Zje 13 ay Z31 Z100 h.q.hc un high.eq Z0 high.w5 Z90 h.bi ie h.q.he.1 h.q.hi Z10;exact Zje 14 ay Z31 Z50 h.q.hc un high.eq Z0 high.w5 Z90 h.bi ie h.q.he.1 h.q.hi Z10;exact ZfO 22 high.eq Z31 Z80 high.w5 Z50 un Z70 ya h.q.hc h.bi ie h.q.hi h.q.he.1 Z10;obtain Z60|Z60:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZoI 15 h.pay.floor Z50 un h.q.hc Z0 h.bi ie h.q.hi high.eq Z60 ay Z40 h.q.he.1 Z10;obtain Z70|Z70:=ubS h.q.hp (by decide) (12)
  obtain Z80|Z80:=step53 e (0);exact Zaq 18 h.q.hv.1 high.w5 ie high.eq Z60 ya hg Z70 Z80;exact ZoH 27 Z31 h.pay.floor Z60 high.eq un h.q.hc h.bi Z0 high.w5 h.q.hv.2 h.q.hi Z40 Z10 Z80;obtain Z80|Z80:=ubS (show (a-a%2)%2=0 by omega) (by decide) (4);exact ZoI 17 h.pay.floor ay high.eq Z50 un h.q.hc Z0 high.w5 h.bi ie h.q.hv.1 Z70 h.q.he.1 Z10;obtain Z90|Z90:=ubS h.q.hp (by decide) (13);obtain Z100|Z100:=ubS h.modT (by decide) (11)
  exact ZoJ 4 ie Z31 h.bi high.w5 Z0 high.eq Z90 h.q.hv.1 Z100 h.q.hc un Z80 ya Z10;exact ZoI 16 h.pay.floor h.bi ie high.w5 Z0 high.eq Z90 h.pay.pos Z100 un h.q.hc Z80 ya Z10;exact ZoI 18 h.pay.floor ay high.eq Z50 un h.q.hc Z0 high.w5 h.bi ie h.q.hv.1 Z90 h.q.he.1 Z10;obtain Z30|Z30:=ubS h.q.hp (by decide) (10);obtain Z40|Z40:=step53 b (0);exact Zje 5 Z23 ut yn un high.eq h.q.hc Z10 Z0 high.w2 ie Z40 Z30 h.q.he.2 h.q.hv.1;obtain Z50|Z50:=step53 p (53)
  exact ZbP 5 h.q.he.2 Z23 Z30 Z21 high.eq Z0 Z50 h.q.hv.2 h.q.hv.1 Z10;exact ZoH 9 hg ut yn Z50 Z0 h.bi high.w2 Z21 h.q.ha un h.q.hc Z30 h.q.he.2 h.q.hv.1;obtain ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩:=h.ueM high.toHigh53;exact yk 8 Z20 Z40;obtain Z50|Z50:=step53 p (79);exact Zje 6 Z23 h.bi Z0 ie high.eq Z30 ut yn un h.q.hc Z50 h.q.hv.1 Z40 Z10;exact ZfO 20 high.eq Z0 Z21 ie Z30 ut yn Z50 un Z40 h.q.hc h.bi Z10 h.q.hi;obtain Z50|Z50:=ubS h.q.hp (by decide) (11)
  obtain Z60|Z60:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay Z60 Z41;obtain Z70|Z70:=step53 i (0);exact ZoI 1 high.eq Z43 Z0 Z22 Z50 ut Z60 un h.q.hc h.bi h.q.hv.1 hg Z41 Z70;exact ZoI 0 high.eq Z43 Z60 Z0 Z21 ut un h.q.hc Z30 ie h.q.hv.2 h.bi Z70 Z10;obtain Z60|Z60:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zje 2 Z43 ut un h.q.hc h.bi Z0 ie h.q.hi high.eq Z50 h.q.he.1 Z60 ay Z10;exact ZoJ 10 Z21 Z22 Z43 Z60 Z0 high.eq Z50 ie ut un h.q.hc h.bi h.q.hi Z10
  obtain Z50|Z50:=ubS h.q.hp (by decide) (11);exact ZoI 25 ie high.eq Z43 h.bi Z22 Z0 Z21 Z50 ay ut un h.q.hc Z41 Z10;exact ZoJ 11 Z21 Z22 Z43 Z0 high.eq Z50 ie ut ay un h.q.hc h.bi h.q.hi Z10;obtain ⟨Z30,Z31⟩|Z30|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩:=h.ueM high.toHigh53;exact yk 8 Z20 Z30;obtain Z40|Z40:=ubS h.q.hp (by decide) (10);exact ZaB 15 h.q.he.2 high.eq high.w2 Z21 lm Z40 h.q.ha hg;exact ZaC 23 h.q.hi high.w2 Z21 Z22 high.eq Z40 Z10 Z30
  exact ZoI 24 ie high.eq Z33 Z0 Z32 Z21 ay ut un h.q.hc h.bi Z31 h.q.hi Z10;obtain Z40|Z40:=step53 p (54);obtain Z50|Z50|Z50:=high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1;obtain Z60|Z60:=ubS h.q.hp (by decide) (13);obtain Z70|Z70:=ubS h.q.hp (by decide) (12);obtain Z80|Z80:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);obtain Z90|Z90:=ubS h.q.hp (by decide) (11);obtain Z100|Z100:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain Z110|Z110:=ubS h.q.hp (by decide) (10)
  exact Zaj 16 h.q.he.2 h.q.hv.2 Z21 lm Z110 Z31 hg;obtain Z120|Z120:=step53 i (0);obtain Z130|⟨Z130,Z131,Z132,Z133,Z134,Z135⟩:=h.vCases;exact Zug 0 h.q.he.2 Z33 high.w5 Z0 high.eq Z40 Z100 ay Z130 Z10 Z120;exact yk 5 Z31 Z131;exact gk 9 h.q.he.2 Z21 h.q.hv.2 Z120;exact ZaB 24 h.q.he.2 h.q.hv.2 Z21 lm Z90 Z100 ya hg;exact ZaH 12 h.q.hi Z21 Z33 Z40 ie Z0 high.eq Z90 Z80 ay Z10;obtain Z90|Z90:=ubS h.q.hp (by decide) (11);exact ZaB 25 h.q.he.2 h.q.hv.2 Z21 lm Z90 Z80 ya hg;obtain Z100|Z100:=step53 i (0)
  obtain Z110|Z110:=step53 e (0);exact gk 2 h.q.hi ie Z21 Z110;obtain Z120|Z120:=step53 k (27);exact Zai 13 high.w5 Z0 Z90 Z110 Z10 Z100 Z120;obtain Z130|⟨Z130,Z131,Z132,Z133,Z134,Z135⟩:=h.vCases;exact Zje 3 Z33 un Z80 high.eq h.q.hc Z50 Z70 h.q.he.2 h.bi Z10 Z20 Z100 Z120 Z130;exact Zac 7 ya Z80 Z131;exact gk 9 h.q.he.2 Z21 h.q.hv.2 Z100;obtain Z80|Z80:=ubS (show (a-a%2)%2=0 by omega) (by decide) (4);obtain Z90|⟨Z90,Z91,Z92,Z93,Z94,Z95⟩:=h.vCases
  exact Zje 4 Z33 ut un h.q.hc h.bi Z0 high.eq Z70 Z21 h.q.hi Z80 ay Z10 Z90;exact ZaH 0 high.eq high.w2 Z33 Z21 Z50 Z0 Z20 Z40 Z70 Z91 Z10;obtain Z90|Z90:=step53 i (0);obtain Z100|Z100:=step53 e (0);exact Zay 3 ya ie Z21 Z50 high.eq Z80 Z20 hg Z60 Z100;obtain Z110|Z110:=step53 k (27);exact Zai 14 high.w5 Z0 Z70 Z100 Z10 Z90 Z110;obtain Z120|Z120:=ubV hb0 (by decide) (3);obtain Z130|⟨Z130,Z131,Z132,Z133,Z134,Z135⟩:=h.vCases
  exact ZoH 0 hg h.pay.floor ut Z80 ya un Z120 Z60 h.q.hc h.bi h.b0 Z100 Z110 Z130;exact Zac 8 ya Z80 Z131;exact ZbP 13 h.q.he.2 Z33 Z40 lm Z120 high.w5 Z60 h.q.hv.2 Z10 Z90;exact gk 9 h.q.he.2 Z21 h.q.hv.2 Z90;obtain Z70|Z70:=ubS (show (a-a%2)%2=0 by omega) (by decide) (6);obtain Z80|Z80:=step53 e (0);exact gk 2 h.q.hi ie Z21 Z80;exact ZoI 14 h.pay.floor ut h.q.hc h.bi h.q.hi Z0 uv un high.eq Z70 ay Z10 Z60 Z80;obtain Z80|Z80:=ubS h.q.hp (by decide) (14);obtain Z90|Z90:=step53 i (0)
  exact Zch 17 h.q.he.2 high.w5 high.eq Z80 Z70 ya hg Z90;exact gk 9 h.q.he.2 Z21 h.q.hv.2 Z90;obtain Z90|Z90:=ubS (show (a-a%2)%2=0 by omega) (by decide) (8);obtain Z100|Z100:=ubS (show (a-a%2)%2=0 by omega) (by decide) (7);exact ZoJ 25 Z21 h.pay.floor Z0 high.eq ie Z80 ut un h.q.hc h.bi Z100 ay Z10 h.q.hi;obtain Z110|Z110:=step53 i (0);obtain Z120|Z120:=step53 e (0);exact gk 2 h.q.hi ie Z21 Z120;exact ZoI 12 h.pay.floor ut un h.q.hc Z0 h.q.hv.2 h.bi h.b0 high.eq Z90 ay Z10 Z80 Z120
  exact gk 9 h.q.he.2 Z21 h.q.hv.2 Z110;obtain Z100|⟨Z100,Z101,Z102,Z103,Z104,Z105⟩:=h.vCases;exact ZoI 11 h.pay.floor high.eq Z0 high.w5 h.bi Z21 h.pay.pos ut Z90 ya un h.q.hc Z10 Z100;exact Zac 9 ya Z90 Z101;obtain Z60|Z60|Z60:=high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1;obtain Z70|Z70:=ubS h.q.hp (by decide) (12);obtain Z80|Z80:=ubS h.q.hp (by decide) (11);obtain Z90|Z90:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay Z90 Z31
  obtain Z100|Z100:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain Z110|Z110:=step53 i (0);obtain Z120|⟨Z120,Z121,Z122,Z123,Z124,Z125⟩:=h.vCases;exact Zug 0 h.q.he.2 Z33 high.w5 Z0 high.eq Z40 Z100 ay Z120 Z10 Z110;exact yk 5 Z31 Z121;exact gk 9 h.q.he.2 Z21 h.q.hv.2 Z110;exact ZaB 24 h.q.he.2 h.q.hv.2 Z21 lm Z80 Z100 ya hg;obtain Z90|Z90:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZaH 12 h.q.hi Z21 Z33 Z40 ie Z0 high.eq Z80 Z90 ay Z10;obtain Z100|Z100:=step53 e (0)
  exact gk 2 h.q.hi ie Z21 Z100;obtain Z110|Z110:=step53 i (0);obtain Z120|Z120:=step53 k (27);exact Zai 13 high.w5 Z0 Z80 Z100 Z10 Z110 Z120;obtain Z130|⟨Z130,Z131,Z132,Z133,Z134,Z135⟩:=h.vCases;exact Zje 3 Z33 un Z90 high.eq h.q.hc Z60 Z70 h.q.he.2 h.bi Z10 Z20 Z110 Z120 Z130;exact Zac 7 ya Z90 Z131;exact gk 9 h.q.he.2 Z21 h.q.hv.2 Z110;exact Zan 19 h.q.hi Z21 Z33 Z40 ie Z0 high.eq Z70 Z10 Z50;exact yk 7 Z31 Z60;obtain Z70|Z70:=ubS h.q.hp (by decide) (12);obtain Z80|Z80:=ubS h.q.hp (by decide) (11)
  exact Zaj 17 h.q.he.2 h.q.hv.2 Z21 lm Z80 Z60 hg;obtain Z90|Z90|Z90:=high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1;obtain Z100|Z100:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZaH 12 h.q.hi Z21 Z33 Z40 ie Z0 high.eq Z80 Z100 ay Z10;obtain Z110|Z110:=step53 i (0);obtain Z120|Z120:=step53 e (0);exact gk 2 h.q.hi ie Z21 Z120;obtain Z130|Z130:=step53 k (27);exact Zai 13 high.w5 Z0 Z80 Z120 Z10 Z110 Z130;obtain Z140|⟨Z140,Z141,Z142,Z143,Z144,Z145⟩:=h.vCases
  exact Zje 3 Z33 un Z100 high.eq h.q.hc Z90 Z70 h.q.he.2 h.bi Z10 Z20 Z110 Z130 Z140;exact Zac 7 ya Z100 Z141;exact gk 9 h.q.he.2 Z21 h.q.hv.2 Z110;exact Zan 18 h.q.hi Z21 Z33 Z40 ie Z0 high.eq Z80 Z10 Z90;exact ZaB 27 h.q.he.2 h.q.hv.2 Z21 high.w5 high.eq Z70 Z90 hg;exact Zan 19 h.q.hi Z21 Z33 Z40 ie Z0 high.eq Z70 Z10 Z50;obtain Z60|Z60:=ubS h.q.hp (by decide) (13);exact Zch 0 h.q.he.2 h.q.hv.2 Z21 high.w5 high.eq Z60 Z50 hg;obtain Z70|Z70|Z70:=high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1
  obtain Z80|Z80:=ubS (show (a-a%2)%2=0 by omega) (by decide) (6);obtain Z90|⟨Z90,Z91,Z92,Z93,Z94,Z95⟩:=h.vCases;exact ZoI 13 h.pay.floor ut un h.q.hc h.bi Z0 high.eq Z80 ay Z60 Z21 h.q.hi Z10 Z90;exact yk 2 Z50 Z91;obtain Z90|Z90:=ubS h.q.hp (by decide) (14);obtain Z100|Z100:=step53 i (0);exact Zch 17 h.q.he.2 high.w5 high.eq Z90 Z80 ya hg Z100;exact gk 9 h.q.he.2 Z21 h.q.hv.2 Z100;obtain Z100|⟨Z100,Z101,Z102,Z103,Z104,Z105⟩:=h.vCases
  exact ZoI 9 h.pay.floor high.eq Z0 high.w5 Z90 h.bi Z21 h.pay.pos ay ut un h.q.hc Z10 Z100;exact yk 2 Z50 Z101;exact ZoJ 24 Z21 h.pay.floor Z0 high.eq ie Z60 ut ay un h.q.hc h.bi Z70 Z10 h.q.hi;obtain Z80|Z80:=ubS h.q.hp (by decide) (14);exact Zch 1 h.q.he.2 h.q.hv.2 Z21 high.w5 high.eq Z80 Z70 hg;obtain Z90|Z90|Z90:=high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1;obtain Z100|⟨Z100,Z101,Z102,Z103,Z104,Z105⟩:=h.vCases;exact ZoI 9 h.pay.floor high.eq Z0 high.w5 Z80 h.bi Z21 h.pay.pos ay ut un h.q.hc Z10 Z100
  exact yk 3 Z70 Z101;exact ZoJ 26 Z21 h.pay.floor Z0 high.eq ie Z80 ut ay un h.q.hc h.bi Z90 Z10 h.q.hi;obtain Z100|Z100:=ubS h.q.hp (by decide) (15);exact Zch 2 h.q.he.2 h.q.hv.2 Z21 high.w5 high.eq Z100 Z90 hg;obtain Z110|⟨Z110,Z111,Z112,Z113,Z114,Z115⟩:=h.vCases;exact ZoI 10 h.pay.floor high.eq Z0 high.w5 Z100 h.bi Z21 h.pay.pos ay ut un h.q.hc Z10 Z110;exact yk 4 Z90 Z111;obtain Z50|Z50|Z50:=high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1;obtain Z60|Z60:=ubS h.q.hp (by decide) (11)
  obtain Z70|Z70:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay Z70 Z31;obtain Z80|Z80:=step53 i (0);obtain Z90|Z90:=step53 e (0);exact Zak 16 h.q.hi high.eq high.w2 Z31 Z21 hg Z60 Z90;obtain Z100|Z100:=ubS h.q.hp (by decide) (10);exact Zab 17 h.q.he.2 lm Z100 Z31 Z80 hg;obtain Z110|⟨Z110,Z111,Z112,Z113,Z114,Z115⟩:=h.vCases;exact ZoH 10 Z70 un Z40 h.q.hc Z0 Z50 Z100 h.bi Z20 Z80 Z10 Z90 Z110;exact yk 5 Z31 Z111;exact gk 9 h.q.he.2 Z21 h.q.hv.2 Z80
  obtain Z70|Z70:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZoJ 27 Z21 Z33 Z0 ie high.eq Z60 ut un h.q.hc h.bi Z70 ay h.q.hi Z10;obtain Z80|Z80:=step53 e (0);exact gk 2 h.q.hi ie Z21 Z80;obtain Z90|⟨Z90,Z91,Z92,Z93,Z94,Z95⟩:=h.vCases;exact Zje 11 ay high.eq Z0 high.w5 h.bi Z21 Z40 ut un h.q.hc Z60 Z10 Z90 Z80;exact Zac 7 ya Z70 Z91;exact yk 7 Z31 Z50;obtain Z60|Z60:=ubS h.q.hp (by decide) (11);exact Zaj 17 h.q.he.2 h.q.hv.2 Z21 lm Z60 Z50 hg
  obtain Z70|Z70|Z70:=high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1;obtain Z80|⟨Z80,Z81,Z82,Z83,Z84,Z85⟩:=h.vCases;exact ZoJ 17 un ay high.eq Z40 Z0 Z70 Z60 Z21 h.bi h.q.hi h.q.hc Z20 Z10 Z80;exact yk 0 Z50 Z81;exact Zap 21 h.q.hi ie Z22 high.eq Z60 Z10 Z70;obtain Z80|Z80:=ubS h.q.hp (by decide) (12);exact ZaB 27 h.q.he.2 h.q.hv.2 Z21 high.w5 high.eq Z80 Z70 hg;obtain Z90|⟨Z90,Z91,Z92,Z93,Z94,Z95⟩:=h.vCases;exact ZoH 17 ut ay high.eq Z40 un h.q.hc Z0 high.w5 Z80 h.bi Z21 h.q.hi Z10 Z90;exact yk 1 Z70 Z91
  obtain Z30|Z30:=ubS h.q.hp (by decide) (11);obtain Z40|Z40:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zaa 3 h.q.hv.1 ie lm high.eq Z21 Z40 ay;obtain Z50|Z50:=step53 i (0);exact ZaB 7 ya high.eq Z40 Z21 lm Z30 hg Z50;exact ZoH 23 high.w5 Z23 Z0 high.eq lm ay ut un h.q.hc h.bi ie Z50 h.q.hv.1 Z10;obtain Z40|Z40|Z40:=high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1;obtain Z50|Z50:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zad 12 h.q.he.1 high.eq Z21 Z30 Z50 ay Z10
  exact ZoH 22 high.w5 Z23 high.eq Z0 Z40 Z30 h.bi ie un ay h.q.hc Z20 h.q.hv.1 Z10;exact Zab 5 h.q.he.1 high.eq Z21 Z30 Z10 Z40;exact ZfO 26 high.eq Z23 Z0 high.w5 ay ut un Z40 h.q.hc h.bi ie h.q.he.1 h.q.hv.1 Z10;obtain Z30|Z30|Z30:=high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1;exact ZoH 20 high.w5 Z30 Z23 Z0 high.eq lm h.bi ie un ay h.q.hc Z20 h.q.hv.1 Z10;exact Zap 23 h.q.hv.1 ie lm high.eq Z21 Z30;exact ZfO 25 high.eq Z23 Z0 high.w5 ay ut un Z30 h.q.hc h.bi ie h.q.he.1 h.q.hv.1 Z10
  exact ZoJ 8 la yn h.so high.eq lm h.pay.pos un h.q.hv.1 h.pay.pole.1 h.bi h.q.hi Z11 Z10 h.q.he.1;obtain Z20|Z20:=ubV hb0 (by decide) (7);exact ZfO 15 high.eq yn la Z20 h.so h.q.hi un h.pay.pos h.pay.pole.1 h.b0 cm Z10 h.q.he.1 h.q.hv.1;obtain ⟨Z30,Z31⟩|Z30|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩:=h.ueM high.toHigh53;obtain Z40|Z40:=ubS h.modT (by decide) (0);obtain Z50|Z50:=ubV hb0 (by decide) (8);exact ZfO 19 high.eq Z50 h.so h.bi h.pay.pos ay h.q.hi av cm Z40 Z30 h.q.he.1 Z10 h.q.hv.1
  exact ZoH 19 high.w5 Z31 Z50 high.eq lm ay cm h.bi ie h.q.he.1 Z40 h.q.hv.1 um Z10;exact ZoI 8 lm yn high.eq high.w2 h.so h.pay.pos Z40 un cm Z10 h.bi h.q.hi h.q.he.1 h.q.hv.1;obtain ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩:=h.ubv high.toHigh53;obtain Z50|Z50:=ubS h.modT (by decide) (0);exact Zuj 0 h.q.hv.1 av Z30 Z50 Z40;exact ZoJ 7 la yn h.so high.eq lm h.pay.pos h.q.hv.1 Z50 h.bi h.q.hi un cm Z10 h.q.he.1;obtain Z50|Z50:=ubV hb0 (by decide) (8)
  exact ZoH 15 Z50 h.so h.pay.pos yn ut lm h.q.ha h.bi h.b0 un cm h.q.hv.1 Z10 h.q.he.1;exact Zje 10 high.w2 Z43 Z41 Z50 high.eq yn h.q.ha ut h.q.hv.1 un cm h.bi h.q.hi Z10;obtain Z50|Z50:=ubS h.q.hp (by decide) (31);exact ZaB 13 h.q.he.2 high.eq high.w2 Z41 lm Z50 h.q.ha Z10;exact Zje 8 high.w2 yn h.so high.eq lm Z50 Z41 cm Z10 h.pay.pos ut un h.bi h.q.hi;exact Zap 22 h.q.hv.1 ie lm high.eq Z41 Z30;exact Zap 22 h.q.hv.1 ie lm high.eq Z41 Z30;obtain Z40|Z40|Z40:=high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1
  obtain ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩:=h.ubv high.toHigh53;exact yk 8 Z30 Z50;obtain Z60|Z60:=ubS h.q.hp (by decide) (32);exact ZoI 27 ie high.eq h.bi Z32 Z20 Z51 Z60 h.pay.pos ay ut un cm Z10 Z31;exact ZoI 19 h.so high.eq Z20 Z51 Z60 ie h.pay.pos ay ut un cm h.bi Z10 h.q.hi;exact ZoI 23 ie high.eq h.so Z32 Z51 h.pay.pos ay ut un cm Z10 Z31 h.bi h.b0;obtain Z60|Z60:=ubV hb0 (by decide) (8)
  exact ZoJ 18 h.q.he.1 high.eq Z51 Z60 h.so ie h.pay.pos ut ay un cm h.b0 Z10 h.q.hv.1;exact ZfO 24 high.eq Z32 Z53 Z60 Z51 Z40 h.bi ie un ay cm Z10 Z30 h.q.hv.1;obtain Z60|Z60:=ubS h.q.hp (by decide) (33);obtain Z70|Z70:=ubV hb0 (by decide) (8);exact Zam 27 h.q.hv.1 h.so high.eq Z32 Z70 Z51 Z60 ie h.b0 Z10;exact ZfO 24 high.eq Z32 Z53 Z70 Z51 Z40 h.bi ie un ay cm Z10 Z30 h.q.hv.1;exact ZfO 27 high.eq Z53 Z20 Z32 ut ay un cm h.bi Z60 ie h.q.hv.1 Z10 h.q.he.1;exact yk 7 Z31 Z40
  obtain Z50|Z50:=ubV hb0 (by decide) (8);obtain ⟨Z60,Z61⟩|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63,Z64⟩|⟨Z60,Z61,Z62,Z63,Z64⟩:=h.ubv high.toHigh53;exact yk 8 Z30 Z60;obtain Z70|Z70:=ubS h.q.hp (by decide) (33);obtain Z80|Z80:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zac 14 ay Z80 Z40;exact ZoJ 0 ie high.eq h.bi Z32 Z20 Z61 Z70 h.pay.pos Z80 ut un cm Z10 Z40;exact ZfO 23 high.eq Z32 Z20 Z61 Z70 ie h.pay.pos ut ay un cm Z10 h.bi h.b0
  exact ZfO 16 high.eq Z61 Z20 Z32 ie h.pay.pos ay ut un cm Z40 Z10 h.bi h.b0;exact ZoJ 18 h.q.he.1 high.eq Z61 Z50 h.so ie h.pay.pos ut ay un cm h.b0 Z10 h.q.hv.1;obtain Z70|Z70:=ubS h.q.hp (by decide) (33);exact Zak 17 h.q.hv.1 high.eq Z61 Z32 Z70 ie Z10 Z40;exact ZfO 27 high.eq Z63 Z20 Z32 ut ay un cm h.bi Z70 ie h.q.hv.1 Z10 h.q.he.1;exact ZoI 2 high.eq Z33 Z50 Z32 ay ut un cm h.bi Z40 ie h.q.he.1 h.q.hv.1 Z10;obtain Z40|Z40|Z40:=high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1
  obtain ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩:=h.ubv high.toHigh53;exact yk 8 Z30 Z50;obtain Z60|Z60:=ubS h.q.hp (by decide) (32);obtain Z70|Z70:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay Z70 Z31;exact ZoI 26 ie high.eq h.bi Z52 Z20 Z51 Z60 h.pay.pos Z70 ut un cm Z10 Z31;obtain Z70|Z70:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zaa 1 h.q.hi ie Z32 high.eq Z60 Z70 ay Z10
  exact ZoJ 1 ie h.so Z32 Z51 high.eq h.pay.pos ut un cm Z10 Z70 ya h.bi h.b0;exact ZoI 3 high.eq high.w2 Z40 h.so Z51 h.pay.pos un ay cm Z10 Z30 Z31 h.bi h.b0;obtain Z60|Z60:=ubV hb0 (by decide) (8);exact ZfO 21 high.eq Z32 Z51 Z60 h.so ie h.pay.pos ut ay un cm h.b0 Z10 h.q.hv.1;exact ZoH 21 high.w5 Z40 Z53 Z60 high.eq lm h.bi ie un ay cm Z30 h.q.hv.1 Z10;obtain Z60|Z60:=ubV hb0 (by decide) (8);exact ZfO 21 high.eq Z32 Z51 Z60 h.so ie h.pay.pos ut ay un cm h.b0 Z10 h.q.hv.1
  exact ZoH 21 high.w5 Z40 Z53 Z60 high.eq lm h.bi ie un ay cm Z30 h.q.hv.1 Z10;exact yk 7 Z31 Z40;exact ZoJ 21 h.pay.pos ay h.so h.q.hv.1 high.w5 lm h.bi h.b0 ut un cm Z10 Z40 h.q.he.1;obtain ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩:=h.ubv high.toHigh53;obtain Z30|Z30:=ubV hb0 (by decide) (13);exact ZoI 6 lm yn high.eq Z30 la h.so un h.bi h.pay.pos Z20 h.q.hi h.q.hv.1 Z11 h.q.he.1;exact ZoJ 9 la Z30 yn h.so high.eq lm cm un h.pay.pos Z20 ie h.bi h.q.hi h.q.he.1
  obtain Z30|Z30:=ubV hb0 (by decide) (13);exact ZoH 16 Z30 high.eq h.so Z21 h.pay.pos ut yn un h.q.hv.1 h.q.ha Z11 h.q.he.1 h.bi h.b0;exact ZoH 24 Z30 yn cm high.eq Z21 h.so high.w2 h.pay.pos ut un h.bi h.q.he.1 h.q.hi h.q.hv.1;obtain Z30|Z30:=ubV hb0 (by decide) (13);exact ZoI 7 lm yn high.eq Z30 la h.so Z21 h.q.hv.1 h.pay.pos ut un Z11 h.bi h.b0;exact Zje 7 high.w2 la Z30 yn h.so high.eq lm cm Z21 h.pay.pos ut un h.bi h.b0;obtain Z30|Z30|Z30:=high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1
  exact ZfO 14 high.eq lm Z21 Z30 h.so h.bi ie h.pay.pos un ay cm Z11 Z20 h.q.hv.1;exact Zap 23 h.q.hv.1 ie lm high.eq Z21 Z30;exact ZoJ 22 h.pay.pos ay h.so high.w5 lm h.bi h.q.hi h.q.hv.1 ut un cm Z11 Z30 h.q.he.1;exact ZoH 25 Z21 h.so high.eq lm h.pay.pos ay ut un cm Z11 h.bi ie h.q.hv.1 h.q.he.1
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xPH (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):xCC z:=by
 have h:=pay ⟨17178748,12111429,-10545416,5620871,6458650,-11572386,-7364018,325971,2648636,18951426,285021,-167538,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zWd⟩⟩
 dsimp only [xCC,holds,coords,xDJ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qbv:JRulesB72 .d .psi 256 ⟨2797466046,2727791061,-2226433684,410609680,1429818626,-1840428166,-277554577,0,4000000010,4000000010,46449991,576131994,-834384455,211338306,77777441,90590,24923133⟩ 49748594 101637:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hi
  have F:=h.q.hL
  have G:=h.q.hX
  have J:=h.cz
  have K:=h.bi
  have N:=h.limit
  have O:=h.q.he.1
  have S:=h.pay.pos
  have o:=h.q.he.2
  have YA:=h.q.hr
  have YH:=h.pay.pole.1
  have YI:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,U,R,kz,YF,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,dSpec] at jet
  obtain ⟨C,I,x,s⟩|⟨C,I⟩|⟨C,I⟩|⟨C,I⟩|⟨C,I⟩:=cost
  ·have V:0<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YC,P,YE,l⟩|⟨YC,P,YE,l,YK⟩:=uqn (mix) C (by decide)
   ·obtain W|W:=ubS h.q.hp (by decide) (10)
    ·obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·obtain ⟨M,n⟩|⟨M,n⟩|⟨M,n,YB,YG⟩|⟨M,n,YB,YG⟩|⟨M,n,YB,YG⟩|⟨M,n,YB,YG⟩|⟨M,n,YB,YG⟩:=h.ucJ
      ·exact Zjh 23 O C R U ue x V s S l K I J d M A E B
      ·exact Zjh 26 h.q.hs C R U x V s S l K I J m A E D B d
      ·exact ZjT 3 R M YB m ez C n x V s S l K I J Q ay A B E
      ·exact ZjT 3 R M YB m ez C n x V s S l K I J Q ay A B E
      ·exact ZjT 3 R M YB m ez C n x V s S l K I J Q ay A B E
      ·exact ZjT 4 R M YB m YG ez C n x V s l K I J Q ay A B E
      ·obtain YD|YD:=ubS h.q.hp (by decide) (0)
       ·exact Zab 21 o YB YD C n
       ·exact ZjT 2 C YG n kz U YD x V s l K I J m d Q ay E A B
     ·exact ZjT 8 N Q ya C R U x V s S l K I J YH A E D d B
    ·exact Zjg 22 uv C h.pay.floor az h.so m x V s l I J W ez YI h.b0 E A B
   ·exact Zjh 25 h.q.hs C U R re x V s S YK K I l D YH A E B
  ·have V:-512<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YC,P⟩|⟨YC,P,YE⟩:=uhz (mix) C (by decide)
   ·obtain W|⟨W,YJ⟩|W:=h.noGPay
    ·exact Zae 9 O C W az h.so hz.hw h.b0 YI D
    ·exact Zjg 23 R YJ h.pay.floor K az C hz.hw ez U G V I P F J D d A B
    ·obtain ⟨Q,f⟩|⟨Q,f⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩:=h.ucJ
     ·exact Zjg 25 R f W K az C hz.hw ez U G V I F P J D d A B
     ·exact Zjg 17 C W f G V I F K P N U ez o J m A E d B
     ·exact Zjo 10 Q m G V I j P F K N C R YA J O E A D B
     ·obtain M|M|M|⟨M,n⟩|M|M|M:=h.zero67
      ·exact yk 8 Q M
      ·exact gk 0 f M
      ·exact Zjo 9 Q m G V I M P F K N C R YA J E A O D B
      ·exact Zjo 6 Q m G V n C R hz.hw I D P F K J N E YA A B
      ·exact ZjT 7 Q j m M C R G V yn ya I P F K D J E YA A B
      ·exact Zjo 2 G V M I F K P N J C R E m U A O d D B
      ·exact Zjo 7 Q m G V M I F K N P C R O J E D YA A B
     ·exact ZjT 5 yn ya j C g R U G V I P F K J E m d A D B
     ·obtain M|M|M|⟨M,n⟩|M|M|M:=h.zero67
      ·exact yk 8 Q M
      ·exact gk 0 f M
      ·exact Zjo 9 Q m G V I M P F K N C R YA J E A O D B
      ·exact Zjg 27 R n N C U hz.hw G V I D P F K J E m A d B
      ·exact Zjg 21 U j M C R hz.hw G V I F K P O J E m A d B
      ·exact Zjg 19 U M N C R hz.hw G V I F O K P J E m A d B
      ·exact Zjg 20 U M N C R hz.hw G V I F O K P J E m A d B
     ·obtain M|M|M|⟨M,n⟩|M|M|M:=h.zero67
      ·exact yk 8 Q M
      ·exact gk 0 f M
      ·exact Zjo 9 Q m G V I M P F K N C R YA J E A O D B
      ·exact Zjg 27 R n N C U hz.hw G V I D P F K J E m A d B
      ·exact Zjo 1 R j M C U hz.hw G V I P F K O J E m A d B
      ·obtain YD|YD:=step53 p (1238)
       ·exact Zjo 0 R M K N C hz.hw U G V YD I F P O J m A d B
       ·exact Zor 0 hz.hw C R U G V I P YD F K J m A E D B d
      ·exact Zjg 20 U M N C R hz.hw G V I F O K P J E m A d B
   ·exact Zjh 21 R rb K C hz.hw U ez G V I F YE D m P um A B
  ·have V:-512<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YC,P⟩:=ugc (mix) C (by decide)
   obtain W|⟨W,YJ⟩|W:=h.noGPay
   ·exact Zae 14 O C W az h.so hz.hw h.b0 YI D
   ·exact Zjg 24 R YJ h.pay.floor K az C hz.hw ez U G V I P F J D d A B
   ·obtain ⟨Q,f⟩|⟨Q,f⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩:=h.ucJ
    ·exact Zjg 26 R f W K az C hz.hw ez U G V I F P J D d A B
    ·exact Zjg 18 C W f G V I F K P N U ez o J m A E d B
    ·exact Zjo 8 Q m G V I j P F K N C R YA J O E A D B
    ·exact Zjo 3 G V I j P F K J C R N U o D E m A B d
    ·exact ZjT 6 yn ya j C g R U G V I P F K J E m d A D B
    ·exact Zjo 4 W j C G V I P F K N U ez o J m A E d B
    ·exact Zjo 5 W j C G V I P F K N U ez o J m A E d B
  ·have V:-512<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YC,P⟩:=ugT (mix) C (by decide)
   exact Zjh 24 O rb C R U G V I F K P J m um A YI D B
  ·have V:-512<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YC,P,YE⟩|⟨YC,P,YE⟩|⟨YC,P⟩:=uqo (mix) C (by decide)
   ·obtain W|W:=ubS h.q.hp (by decide) (31)
    ·exact Zai 0 D C YF ez W
    ·exact Zjh 22 P V I YF S YE F K W ez kz uv m YH J A B E
   ·exact Zjh 19 h.so uk m I C YF G V F S YE h.b0 P ez o A E B
   ·obtain W|W:=ubS h.q.hp (by decide) (63)
    ·exact Zai 9 D YC YF ez W
    ·obtain Q|Q:=ubV hb0 (by decide) (-3)
     ·exact Zjh 27 uk m G V I S P F K J Q YF kz ez o A E B
     ·exact Zjh 20 uv Q m I P YF kz ez W G V S F K J A B E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 S W hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,l,s,uv,f,uk,ur,ue,d,g,ay,V,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hL
  have K:=h.q.hX
  have O:=h.cz
  have m:=h.so
  have n:=h.b0
  have o:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside S hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have U:-512<=yJ:=by norm_num[urn,dSpec] at jet;exact jet
  obtain ⟨C,F⟩|⟨C,F⟩|⟨C,F,R⟩|⟨C,F,R⟩|⟨C,F⟩:=cost
  obtain ⟨Q,N⟩|⟨Q,N,P⟩:=ulh (ucN mix hp) C (by decide);obtain M|M:=hf;exact ZhR 1 D lf h.pay.floor F N f W K U J h.bi uk h.q.hK O B M A I V S;exact ZpQ 1 C F N m M K U E J f o O n d g B A D I V S;obtain M|M:=hf;exact Zte 4 l Q F m s K U J E P n O A W D M I V S;exact ZpQ 2 C F m M K U E P J f o O n d g B A D I V S
  obtain ⟨Q,N,P⟩:=uet (ucN mix hp) C (by decide);obtain M|M:=hf;exact Zte 2 l C m s K U F J E P n O A W D M I V S;obtain j|j:=h.far1 S more C;obtain x|x:=ubS h.q.hp (by decide) (140);exact ZlV 25 W m C M x U j F J E P O B f A n o d g V S;exact Zsm 25 f C M m s U j F E P J n O A W x D I V S;exact ZlV 17 C m M K U F E P J f o O n d g B A D I V j;obtain ⟨Q,N,P⟩|⟨Q,N⟩:=umh (ucN mix hp) C (by decide);exact Zte 5 l C R m s K U E N P n O A W D gr I V S
  exact ZhR 5 K U h.pay.floor f W D R N J h.bi s B O Q hw gr A I V S
  obtain ⟨Q,N⟩:=uqh (ucN mix hp) C (by decide);exact ZhR 4 K U h.pay.floor f W D R N J h.bi s B O C hw gr A I V S
  obtain ⟨Q,N⟩:=uqi (ucN mix hp) C (by decide);exact ZhR 3 K U h.pay.floor f W D F N J h.bi s B O C hw gr A I V S
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev W V hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,s,U,uv,j,l,o,ue,m,n,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.q.hi
  have I:=h.q.hc
  have K:=h.cz
  have N:=h.pay.pole.1
  have P:=h.so
  have Q:=h.b0
  have x:=h.q.hr
  have g:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=x;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain F|F:=h.step W
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;specialize eqn3 F;simp only[urn,dSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩:=wxF eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain J|J:=nu;obtain S|S:=ubS h.q.hp (by decide) (134);linarith only[A,I,g,Q,P,K,B,N,j,m,n,W,V,hs,hL,hX,wx0,wx1,wx3,O,J,S];exact ZpQ 3 wx0 J j U hX O P hs wx1 B wx3 hL Q K F A V S C E I
  exact ZhR 9 s U hX O P hs wx1 B hL wx3 Q K J wx0 A V C E W I;obtain J|J:=nu;linarith only[A,I,C,E,g,Q,P,K,B,N,j,m,n,W,hs,wx0,wx1,wx2,wx3,wx7,O,J];exact ZhR 10 s U wx2 O P hs wx3 B wx1 wx7 Q K J wx0 A V C E W I;obtain J|J:=nu;linarith only[A,I,C,E,g,Q,P,K,B,N,j,m,n,W,hs,wx0,wx1,wx2,wx3,wx7,O,J];exact ZhR 11 s U wx2 O P hs wx3 B wx1 wx7 Q K J wx0 A V C E W I;obtain J|J:=nu;linarith only[A,I,C,E,x,Q,P,K,B,U,o,m,n,V,hk,lmu,xmu,F,wx2,wx5,O,J];obtain S|S:=step53 k (2)
  exact Zte 1 l hk P U wx1 O wx2 B wx0 wx5 Q K A V C x F I E;exact Zsm 23 h.pay.floor j rb U o hk rv V wx1 O wx2 wx5 h.bi wx0 K F A S E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have O:=rest3 (by omega);norm_num[urn,dSpec] at O;obtain f|f:=nu;linarith only[A,C,E,Q,P,K,B,N,U,j,m,n,d,hs,hL,hX,lmu,F,y71,w71,O,f];exact ZhR 6 o U xmu O P hs y71 B lmu w71 Q K f A V C x E d F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.he.1
  have F:=h.q.hX
  have I:=h.q.hv.1
  have N:=h.cz
  have O:=h.q.hi
  have P:=h.pay.pos
  have Q:=h.q.hL
  have U:=h.pay.pole.1
  have W:=high.w2
  have j:=h.bi
  have g:=h.b0
  have YA:=h.so
  have YM:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YH⟩|⟨J,YH⟩|⟨J,YH⟩:=h.bucket hg
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,dSpec] at jm
   obtain ⟨C,K,R,YG⟩|⟨C,K,R⟩|⟨C,K,R⟩|⟨C,K⟩|⟨C,K,R,YG⟩|⟨C,K,R⟩|⟨C,K,R,_⟩|⟨C,K⟩:=one
   ·have n:512<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,d,m,YK⟩:=wcn (extra) C (by decide)
    exact Zaa 9 I h.q.ha C B YA h.q.hv.2 hw g hg
   ·have n:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,d,m⟩:=wco (extra) C (by decide)
    exact Zaa 16 I h.q.ha C B YA h.q.hv.2 hw g hg
   ·have n:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,d,m⟩:=uqj (extra) C (by decide)
    exact ZlV 21 B l YA C hw F n R P K m N U av A yn ya g hg D I
   ·have n:1024<=yJ:=by clear*-jm C;omega
    have ineq:=ex rfl rfl J C
    obtain ⟨YF,d⟩:=uqk (extra) C (by decide)
    obtain V|V:=ubS h.q.hp (by decide) (116)
    ·obtain M|M:=ubS h.q.hp (by decide) (115)
     ·exact ZlV 26 l YA C B M F n K Q P ineq N U av A g I yn ya D hg
     ·exact Zsm 26 av C B YA ut F n K P ineq Q g N J A l M E O D
    ·exact Zte 3 um C YA ut F n K Q P ineq g N A l J V E D O
   ·have n:512<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,d,m,YK⟩:=uql (extra) C (by decide)
    obtain V|V:=ubS h.q.hp (by decide) (102)
    ·obtain M|M:=step53 i (0)
     ·exact Zsm 18 C la B V R n YG P YK K N U A av M D I g un hg
     ·exact ZpQ 0 av C ut la B R n YG P YK K N yn ya g hg A D l I M
    ·exact Zsm 27 av C B YA ut R n YG P YK K g N J A l V E O D
   ·have n:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,d,m⟩:=uqm (extra) C (by decide)
    obtain V|V:=ubS h.q.hp (by decide) (89)
    ·exact ZlV 27 l YA C B V K n R Q P m N U av A g I yn ya D hg
    ·obtain ⟨M,S⟩|M|⟨M,S,x,f⟩|⟨M,S,x,f⟩:=h.ueM high
     ·exact Zsm 19 C YA av B K n R P m Q J N g l V M A E O D
     ·obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain o|o:=step53 k (167)
       ·exact ZhR 0 av ut K n R Q j P m C N B M A l V E J D O
       ·exact ZhR 2 K n R Q j P av B J m C N V l E U A o D O
      ·exact Zac 4 ya s M
     ·obtain s|s:=ubS h.q.hp (by decide) (90)
      ·exact Zsm 24 l M ut YA C B s K n R P m Q N g A I S D hg
      ·exact Zte 0 C M YA ut K n R Q P m g N A l J s E D O
     ·exact Zsm 21 B M ut h.pay.floor x C YA K n R m Q O N A D g h.q.he.2 I hg
   ·have n:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,d,m,_⟩:=uiO (extra) C (by decide)
    obtain V|⟨V,YB,YQ,YP,YO,YN⟩:=h.vCases
    ·obtain ⟨M,S⟩|⟨M,S,x,f⟩|⟨M,S,x,f⟩|⟨M,S,x,f,YE⟩|⟨M,S,x,f,YE⟩:=h.ubv high
     ·exact ZhR 12 W S h.pay.floor av C B lm F n R j K m N l V A E J D
     ·obtain s|s:=ubS h.q.hp (by decide) (85)
      ·obtain o|o:=step53 i (0)
       ·exact ZlV 23 B M ut f C x s F n R m j K N A D I hg yn ya o
       ·exact ZhR 15 M S ut f C B W F n R j K m N A l J o D I
      ·obtain ⟨o,YI⟩|o|⟨o,YI,YJ,YD⟩|⟨o,YI,YJ,YD⟩:=h.ueM high
       ·exact yk 8 M o
       ·obtain YC|YC:=step53 p (839)
        ·exact ZhR 26 M f ut F n j C l B s R m K N A D YC o I J
        ·exact ZhR 19 M ut F n R m YC j C K N B o A D O J V s E
       ·obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·exact Zac 13 ay YC YI
        ·obtain YL|YL:=step53 p (829)
         ·exact ZhR 18 M S YD ut C B j s l F n R m K N YL V A D J
         ·exact ZlV 22 B M ut C S F n R j K m YL N J A E YC ya O V D
       ·exact Zsm 22 B M YJ ut YD C S s F n R j K m N A J D O V
     ·obtain s|s:=ubS h.q.hp (by decide) (85)
      ·obtain o|o:=step53 i (0)
       ·exact ZlV 24 lm M ut f C B s F n R m j K N J A yn ya o V D
       ·exact gk 8 h.q.he.2 S V o
      ·obtain ⟨o,YI⟩|o|⟨o,YI,YJ,YD⟩|⟨o,YI,YJ,YD⟩:=h.ueM high
       ·exact yk 8 M o
       ·exact ZaC 15 O S x B s J V o
       ·exact ZhR 25 M YJ ut YD C B F n R j K m N A s J S D O V
       ·exact ZhR 21 M ut F n R YD j m K N B C YM s S A O J D V
     ·obtain s|s:=ubS h.q.hp (by decide) (86)
      ·exact ZhR 22 M S ut f C B lm F n R m j K N l I A D E J
      ·exact ZhR 20 M ut F n R m f j K N B C YM l V A s D E J
     ·exact ZhR 22 M S ut f C B lm F n R m j K N l I A D E J
    ·obtain ⟨M,S⟩|⟨M,S,x,f⟩|⟨M,S,x,f⟩|⟨M,S,x,f,YE⟩|⟨M,S,x,f,YE⟩:=h.ubv high
     ·exact yk 8 YO M
     ·exact Zsm 20 B f C W F n R j K m N YB U A YN l O J D V
     ·exact Zag 9 h.q.he.2 x W O YB V
     ·exact Zad 0 l W S YB V
     ·exact Zad 0 l W S YB V
   ·have n:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,d⟩:=ued (extra) C (by decide)
    obtain ⟨V,YB⟩|V:=se J C
    ·simp only at YB
     obtain ⟨M,S⟩|⟨M,S,x,f⟩|⟨M,S,x,f⟩|⟨M,S,x,f,YE⟩|⟨M,S,x,f,YE⟩:=h.ubv high
     ·exact ZhR 13 W S h.pay.floor av C B lm F n YB Q j d l O N A E J D
     ·exact ZhR 16 M S ut f C B W F n YB Q j d N A O E I J D
     ·exact ZhR 7 YM M S ut f lm C W l F n YB Q j d N A O J D
     ·exact ZhR 23 M S ut f C B lm F n YB d Q j N l I A D E J
     ·exact ZhR 23 M S ut f C B lm F n YB d Q j N l I A D E J
    ·obtain ⟨M,S⟩|⟨M,S,x,f⟩|⟨M,S,x,f⟩|⟨M,S,x,f,YE⟩|⟨M,S,x,f,YE⟩:=h.ubv high
     ·exact ZhR 14 W S h.pay.floor av V B lm F n K Q j d l O N A E J D
     ·exact ZhR 17 M S ut f V B W F n K Q j d N A O E I J D
     ·exact ZhR 8 YM M S ut f lm V W l F n K Q j d N A O J D
     ·exact ZhR 24 M S ut f V B lm F n K d Q j N l I A D E J
     ·exact ZhR 24 M S ut f V B lm F n K d Q j N l I A D E J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   exact ZlV 18 B YA W F n av yn ya y Q P y2 g N U A I E O YH J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   exact ZlV 19 B YA W F n av yn ya y Q P y2 g N U A I E O cm J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   exact ZlV 20 B YA W F n av yn ya J y Q P y2 g N U A I E O YH
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zYt (z:wb9) (J:ℚ) (b:J+512<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):xXV z:=by
 have h:=pay ⟨2797466046,2727791061,-2226433684,410609680,1429818626,-1840428166,-277554577,0,4000000010,4000000010,46449991,576131994,-834384455,211338306,77777441,90590,24923133⟩ (49748594) (101637) ⟨by decide,by decide,by decide,qbv⟩
 dsimp only [xXV,holds,coords,qHm,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (406548:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem qdv:Rules53 .p 32 ⟨4579036,2124487,-3933928,1063709,2138923,-3202492,-1043789,93653,288898,1966984,85366,742693,-826113,0,0,37087,119162⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,f,uv,av,uk,ur,ue,yn,ya,g,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.pay.pos
  have E:=h.q.hX
  have F:=h.bi
  have J:=h.q.hv.2
  have K:=h.q.he.2
  have N:=h.limit
  have O:=h.pay.pole.1
  have P:=h.q.hr
  have Q:=h.q.he.1
  have W:=h.q.hi
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,YE,R,kz,YG,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨D,G,I,m⟩|⟨D,G,I,m,YB⟩|⟨D,G⟩|⟨D,G,I⟩|⟨D,G⟩|⟨D,G,I⟩|⟨D,G,I⟩|⟨D,G⟩:=cost
  obtain ⟨M,V⟩|⟨M,V⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩:=h.ucJ;exact Zhc 17 j ue yn YE D R re F I C m B M A;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain S|⟨S,l⟩:=h.neg hz;obtain YF|YF:=step53 i (0);exact Zhc 19 j yn D R I C m B f s S F YF A;obtain YH|YH:=step53 k (-1);exact Zhw 4 yn I C m B uk j o J O D P YH A;exact Zhw 3 yn I C m B o J f s D S F YH YF;exact Zhw 0 YG yn YE ue D I C m B F W f S s;obtain S|⟨S,l,YD,YI,YK,YJ⟩:=h.vCases
  obtain YF|YF:=step53 e (0);obtain YH|YH:=step53 k (-1);exact Zhw 13 U I C m B f s j D J P YF YH A;exact Zhc 3 D j N F I C m YH B f s U ya S YF;exact Zhc 14 YF U D R re F W I C m B A f s;exact Zac 3 ya U l;exact Zhc 4 D V d R I F W A C g m B f s K;exact Zhc 4 D V d R I F W A C g m B f s K;exact Zhc 4 D V d R I F W A C g m B f s K;exact Zhc 6 D YA V d R o F I C g m B f s A;exact Zhc 15 j d YA V D R F o I g m B f s A;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3)
  obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain ⟨S,l⟩|⟨S,l⟩|⟨S,l,YD,YI⟩|⟨S,l,YD,YI⟩|⟨S,l,YD,YI⟩|⟨S,l,YD,YI⟩|⟨S,l,YD,YI⟩:=h.ucJ;exact Zhc 18 j ue yn YE D R re F I C YB B S A;exact Zhw 6 P ue yn D R re F I C YB B A f s;exact Zhc 5 D l YD R I F W A C g YB B f s K;exact Zhc 5 D l YD R I F W A C g YB B f s K;exact Zhc 5 D l YD R I F W A C g YB B f s K;exact Zhc 7 D YI l YD R o F I C g YB B f s A;exact Zhc 16 j YD YI l D R F o I g YB B f s A;exact Zhw 7 I C YB B f O D R N F o K A U ya
  exact Zhc 2 D j I C YB B f O N o F W M ya K;obtain M|⟨M,V⟩|M:=h.noGPay;obtain ⟨U,x⟩|⟨U,x⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩:=h.ucJ;exact Zhc 25 R x av D F o hz.hw yn h.q.ha E C P G B Q;exact Zhc 9 D M j x N E C g G B f s o J A;exact Zhw 23 n N D R C E g G B f s F o Q A;exact Zhw 12 E n g G B D N R o F J A f s P;exact Zhw 20 az n YC D R E g G B f s F o Q A;exact Zhc 12 M n D E g G B F N o J A P f s;obtain S|S|S|⟨S,l⟩|S|S|S:=h.zero67;exact yk 8 U S;exact gk 0 x S
  exact Zhw 22 n S D N R E g G B f s F o Q A;exact Zhw 9 E l g G B N D R hz.hw P f s F J A;exact Zhw 21 n S E g G B D R hz.hw P f s F J A;exact Zhw 1 S E g G B N D R hz.hw P f s F J A;exact Zhw 2 S E N g G B D R P f s Q F J A;exact Zhc 26 R V yn av az D F o hz.hw E C P G B Q;obtain ⟨U,x⟩|⟨U,x⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩:=h.ucJ;exact Zhc 24 x M E YE D hz.hw az yn g G B F o Q A;exact Zhc 10 D M x E F N o YE g G B P f s Q;exact Zhw 23 n N D R C E g G B f s F o Q A
  exact Zhw 12 E n g G B D N R o F J A f s P;exact Zhw 20 az n YC D R E g G B f s F o Q A;exact Zhw 18 M n D R N YE o J F E g G B f s;exact Zhc 13 YE n D R o J F N E g G B P f s;obtain M|⟨M,V⟩|M:=h.noGPay;exact Zhc 11 M D F R yn h.q.ha re P E C I B A f O;exact Zhc 27 R V yn av az D F o hz.hw E C P I B Q;exact Zhw 11 E M yn I B az D R P f O F o Q A;obtain M|⟨M,V⟩|M:=h.noGPay;exact Zhw 19 az M D hz.hw E C g G B f O F o J A;exact Zhc 23 V h.pay.floor yn av az D hz.hw P E G B F o J A
  exact Zhw 10 E M yn G B az D hz.hw YE f O F o J A;obtain M|M:=ubS h.q.hp (by decide) (3);exact Zad 9 A D YG o M;exact Zhc 8 D j o M az yn G C g I B f O F W;exact Zhc 20 j yn D YG E o F W C I B f O K;obtain ⟨M,V⟩|⟨M,V⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩:=h.ucJ;obtain U|⟨U,x,YC,n,YL⟩:=h.uCases;exact Zhc 21 j yn G D YG E o F W C B M U K;exact Zhw 8 E V C g G D YG F uk o Q B YC uv U;obtain U|U:=ubS h.q.hp (by decide) (7);exact Zai 6 A D YG o U;obtain S|S:=ubV hb0 (by decide) (-3)
  exact Zhc 22 j yn G S YG E o F W C B f s K;exact Zhw 5 yn S V G j o U E C g B f s F h.b0;exact Zhw 14 D G d V j E C g B f s o K F W;exact Zhw 17 D YA G d V j E g B F o A f s K;exact Zhw 14 D G d V j E C g B f s o K F W;exact Zhw 15 D YA G d V j E g B f s F o K A;exact Zhw 16 D YA G d V j E g B f s F o K A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 N m hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,R,d,S,j,g,ue,M,x,ay,O,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have I:=h.q.hX
  have K:=h.q.hi
  have P:=h.bi
  have W:=h.so
  have f:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨E,D⟩|⟨E,D,J⟩|⟨E,D,J⟩|⟨E,D⟩:=ucN cost hp
  obtain F|F:=hf;exact ZoK 13 M I B D W j R A O f P F K C N;exact ZoK 16 h.b0 P W D E F I B M S O h.q.hv.1 h.q.ha A C N;obtain F|F:=hf;exact ZoK 23 D M W I f P F K B J R A O C N;exact ZoK 17 h.b0 P W D F I B M J S O h.q.hv.1 h.q.ha A C N;obtain F|F:=hf;exact Zjk 18 E M W I f P F K B J R A O C N;obtain Q|⟨Q,V,s,o,n,U⟩:=h.vCases;exact Zjk 19 E ef her F I P K B M J R A O h.q.ha N Q;exact ZoK 14 K P W E F I B M J O Q A C N V U;exact ZoK 21 I h.pay.floor M S D O E gr hw her R A P m K C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,un,um,S,uv,s,uk,ur,n,R,l,ay,o,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have D:=h.q.hc
  have I:=h.so
  have J:=h.bi
  have O:=h.q.hv.2
  have V:=h.q.hv.1
  have f:=h.q.hi
  have g:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step W
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨K,Q⟩|⟨K,Q,N,U⟩|⟨K,Q,N,U⟩|⟨K,Q,N⟩:=eqn;obtain E|E:=nu;obtain P|P:=ubS h.q.hp (by decide) (17);exact ZsN 6 h.b0 E hk I J hX B R Q D V S A K C g W;exact Zjk 23 hk R I hX B Q D S A P ie O F J h.b0;exact ZsN 0 hk R I hX O E J f B Q D S A C K W;obtain E|E:=nu;exact ZsN 7 h.b0 E hk I J N B R U D V S A K C g W;exact ZsN 1 hk R I N O E J f B U D S A C K W;obtain E|E:=nu;exact ZsN 8 h.b0 E hk I J N B R U D V S A K C g W
  exact ZsN 2 hk R I N O E J f B U D S A C K W;obtain E|E:=nu;obtain P|⟨P,x⟩:=h.cash67;exact ZsN 10 xmu E R s I hs J n rv j C B N D F S un;exact ZsN 5 s hk x xmu E I rv n j J R B ay N D F P;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtG 2 j ur R I hs n rv J Q B N D S A F;obtain m|⟨m,YA⟩:=uca nuq;exact ZsN 4 hk P I Q O E J f B N D S A C m F;exact ZtG 6 h.limit l hk P I rv j Q B N D S A J f F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain K|K:=nu;exact ZsN 9 hs K hk I J y xmu hX B R s o V g A C F;obtain E|⟨E,d⟩:=uca nuq;exact ZsN 3 hk R I hs O K J xmu B y S A o E F C;exact ZsN 11 j hk K R I rv n J xmu B y S o d A F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,um,m,uv,av,uk,ur,ue,s,ya,x,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.2
  have C:=h.q.hv.1
  have D:=h.q.hv.2
  have E:=h.q.hX
  have I:=h.pay.pos
  have J:=h.q.hc
  have M:=h.bi
  have P:=high.w2
  have Q:=h.pay.pole.1
  have j:=h.so
  have l:=h.q.ha
  have YC:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YA⟩|⟨F,YA⟩|⟨F,YA⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨K,S,N,YF⟩|⟨K,S,N⟩|⟨K,S,N⟩|⟨K,S⟩|⟨K,S,N,YF⟩|⟨K,S,N⟩|⟨K,S,N,_⟩|⟨K,S⟩:=one;exact Zaa 6 C l K A j D hw YC hg;exact Zaa 13 C l K A j D hw YC hg;exact ZoK 8 j s la K A hw E B I N J m Q D C hg;exact ZoK 18 YC M la K A s av E I S B J C m Q hg;obtain O|O:=ubS h.q.hp (by decide) (12);exact ZoK 7 j s av la K A N I YF J D O B Q C hg;exact ZoK 9 la s av j K A N I YF O B hg J M h.q.hi Q;obtain O|O:=ubS h.q.hp (by decide) (11)
  obtain U|⟨U,R⟩:=h.cash67;exact ZoK 19 YC M la K A s l S I N B J C m n hg;exact ZoK 15 YC j K la A s av M S I N J B C U hg;obtain U|⟨U,R⟩:=h.cash67;exact Zjk 20 K A j S I x N J O ie uv m n F M h.q.hi;obtain f|f:=step53 i (0);exact Zjk 21 K j A av uv ie O S I x N J F M YC U;exact Zjk 22 K R A j S x N M J um U O ie F f C;obtain O|⟨O,g,YI,YU,YO,YN⟩:=h.vCases;obtain ⟨U,R⟩|⟨U,R,W,V⟩|⟨U,R,W,V⟩|⟨U,R,W,V,YD⟩|⟨U,R,W,V,YD⟩:=h.ubv high;obtain f|⟨f,YL⟩:=h.cash67;exact yk 6 U f
  exact ZoK 22 E YL av K A d s x N J U M ie h.q.he.1 O F;obtain f|f:=step53 p (53);exact ZoK 2 A V K R s E N J m n f M B D C F;obtain ⟨YH,YG⟩|YH|⟨YH,YG,YM,YK⟩|⟨YH,YG,YM,YK⟩:=h.ueM high;exact yk 8 U YH;exact ZoK 0 A W K P M s l E f N J B m n C F;exact ZoK 11 R YK K W A E x N J m n M D O YG F;exact ZoK 12 R YK K W A E x N J m n M D O YG F;exact ZoK 24 high.w5 V K A d E x N J m n M R F B O;exact ZoK 26 R V K A d E x N J m n M ie D C F;exact ZoK 26 R V K A d E x N J m n M ie D C F
  obtain ⟨U,R⟩|⟨U,R,W,V⟩|⟨U,R,W,V⟩|⟨U,R,W,V,YD⟩|⟨U,R,W,V,YD⟩:=h.ubv high;exact yk 8 YO U;exact ZoK 3 A V K P E s N J Q B M D g YN F O;exact Zag 9 B W P h.q.hi g O;exact Zad 0 ie P R g O;exact Zad 0 ie P R g O;obtain ⟨O,g⟩|O:=se F K;simp only at g;obtain ⟨U,R⟩|⟨U,R,W,V⟩|⟨U,R,W,V⟩|⟨U,R,W,V,YD⟩|⟨U,R,W,V,YD⟩:=h.ubv high;exact ZtG 5 P R h.pay.floor s av K A d E S J ie M D C F;exact ZoK 4 A P V K R D M E s S J l m n B F;obtain f|⟨f,YL,YT,YS,YR,YQ⟩:=h.vCases;exact ZoK 25 high.w5 V K A d E x S J m n M R F B f
  exact Zag 9 B W P h.q.hi YL f;exact ZoK 27 R V K A d E x S J m n M ie D C F;exact ZtG 0 R V K A d E x S J m n M ie B C F;exact ZtG 4 P h.pay.floor s av O A d B E S J M D C Q F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zjk 26 A s la P d av D M E I y YA F B m Q
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨YE,o⟩|⟨YE,o,YJ,YB⟩|⟨YE,o,YJ,YB⟩|⟨YE,o,YJ,YB,YP⟩|⟨YE,o,YJ,YB,YP⟩:=h.ubv high;exact ZoK 6 j A s la P d av D M E I y cm F B YE;exact ZoK 10 o la P d M E s l I y C cm F B m n;obtain O|⟨O,g,YI⟩|O:=hb3 F;exact ZoK 5 h.pay.floor O j YJ A I E x y cm m n YC C F B;exact ZoK 20 YC M la O A s l YI I y B C cm m n F;exact ZtG 3 P d YB A O high.w5 M ie E x y cm m n B F;exact Zjk 25 A j o d E I x y cm F m n M ie D C;obtain O|⟨O,g,YI⟩|O:=hb3 F
  exact ZoK 1 A YB o O j E x y cm m n YC ie B F C;exact Zjk 24 A j O o d YI I x y cm m n ie B F C;exact ZtG 1 o YB O A d E x y cm m n M ie D C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zjk 27 A s la P d av D M E I cm y YA B m Q
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qzz (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):qQc z:=by
 have h:=pay ⟨4579036,2124487,-3933928,1063709,2138923,-3202492,-1043789,93653,288898,1966984,85366,742693,-826113,0,0,37087,119162⟩ ⟨by decide,by decide,by decide,qdv⟩
 dsimp only [qQc,holds,coords,qMD,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FqW (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):VhG z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem zZT:Rules53 .f 64 ⟨52694994,48852261,-47002319,18233823,20425186,-19472924,-8324720,3441145,6201091,38455643,0,-3676910,-13872373,0,1239811,586054,238502⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,j,g,av,uk,ur,ue,W,ya,m,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hi
  have E:=h.q.he.1
  have F:=h.q.hX
  have G:=h.q.hL
  have J:=h.q.hv.1
  have K:=h.bi
  have M:=h.pay.pole.1
  have R:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,n,O,o,x,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨D,C,U,S⟩|⟨D,C⟩|⟨tn71,C⟩:=cost
  obtain P|⟨P,d,YD,YC,YB⟩:=h.uCases;obtain ⟨I,N⟩|⟨I,N⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩:=h.ucJ;exact Zbg 22 h.q.hs D W O ue o S U C K I A B P;exact Zbg 21 h.q.hs D W O ue o S U C K M A B P;exact Zbg 11 Q O h.so D N S W m U K C M A B P;exact Zbg 11 Q O h.so D N S W m U K C M A B P;exact Zbg 11 Q O h.so D N S W m U K C M A B P;exact Zbg 11 Q O h.so D N S W m U K C M A B P;exact Zbg 11 Q O h.so D N S W m U K C M A B P;exact Zbg 17 S az D n h.q.he.2 U C K m d A g uk B P
  obtain P|⟨P,d⟩|P:=h.noGPay;exact Zbg 20 az C P D O F G K j m A um E h.q.hv.2 J;exact Zbg 13 W C F G D ur O R K P A E J B;obtain ⟨I,N⟩|⟨I,N⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩:=h.ucJ;exact Zbg 12 W C F G O E D hz.hw ur R K I A B;exact Zbg 18 D C N h.limit n s F G K j m A g B l;exact Zbg 14 W C F G K D A O E J j I R B;obtain V|V|V|⟨V,YA⟩|V|V|V:=h.zero67;exact yk 8 I V;exact gk 0 N V;exact Zbg 9 n W C D O hz.hw F G E K j A l B;exact Zbg 14 W C F G K D A O E J j I R B
  exact Zbg 14 W C F G K D A O E J j I R B;exact Zbg 14 W C F G K D A O E J j I R B;exact Zbg 14 W C F G K D A O E J j I R B;exact Zbg 14 W C F G K D A O E J j I R B;exact Zbg 14 W C F G K D A O E J j I R B;exact Zbg 15 W C F G K j D A O n l E B J
  have tf:4*(k-r+w)<= -64:=(by omega);obtain P|P:=ubS h.q.hp (by decide) (7);exact Zai 2 J tf x s P;obtain I|I:=ubV hb0 (by decide) (-2);exact Zbg 16 W C j I uk x o s h.q.he.2 F G K A B;obtain V|⟨V,YA⟩:=h.cash67;exact Zbg 19 I W C h.so o s P F h.b0 G A j V B;exact Zbg 10 g C I av uk o s P F G K m V A B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F K hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,U,R,Q,f,J,V,j,m,P,W,S,I,o⟩:=h.basics
  have C:=h.q.he.1
  have M:=h.q.hi
  have N:=h.q.hX
  have O:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,A⟩|⟨B,A⟩:=cost
  obtain E|E:=hf;obtain D|D:=more (by omega);exact ZlW 14 D A h.so P J h.q.ha N O h.q.hv.1 h.pay.pole.1 h.b0 I E M C F;exact ZlW 21 B A D h.so N O Q J R h.b0 S K C I M F;exact ZlW 25 A N O E h.so h.b0 h.pay.pole.1 P I J K C V F M U;exact ZlW 15 B h.so A N O Q J R h.b0 S K C I gr F M
 ·intro k r e w a H G c b v i p T u z L xT yT h lev Q f hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,l,W,j,P,s,n,ue,U,d,m,o,rb⟩:=h.basics
  have A:=h.q.he.1
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have F:=h.q.hc
  have N:=h.so
  have R:=h.b0
  have S:=h.q.hv.1
  have V:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step Q
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,I⟩|⟨E,I,K,O⟩|⟨E,I,K,O⟩|⟨E,I,K⟩:=eqn;obtain C|C:=nu;exact ZsG 7 C hk N I hX hL B U E F P V D S R Q A;exact ZsG 0 hk N I hX hL W P j R m F f C D E A Q;obtain C|C:=nu;exact ZsG 8 C hk N O K I B U E F P V D S R Q A;exact ZsG 1 hk N O K I W P j R m F f C D E A Q;obtain C|C:=nu;exact ZsG 9 C hk N O K I B U E F P V D S R Q A;exact ZsG 2 hk N O K I W P j R m F f C D E A Q;obtain C|C:=nu;exact ZsG 4 hk xmu lmu C N K n P Q f B U F V R D A
  exact ZlW 11 N U hk rv h.bi K I s W B E F A J D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZsG 6 y xmu lmu E N hs n B U P V R o D S A J;obtain C|⟨C,x⟩:=uca nuq;exact ZsG 5 y xmu lmu W P j h.bi m o hk hs E C J f D A;exact ZsG 3 hk U y xmu N W s n hs E rv C o J A D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,s,uk,ur,ue,o,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have C:=h.q.hi
  have E:=h.q.hv.1
  have F:=h.q.he.1
  have M:=h.q.hX
  have O:=h.pay.pole.1
  have Q:=h.q.hL
  have R:=h.b0
  have S:=h.so
  have U:=h.q.ha
  have V:=h.bi
  have f:=high.w2
  have YD:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have x:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,n⟩|⟨K,n⟩|⟨K,n⟩:=h.bucket l
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,I,J,m⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩|⟨D,I,J,m⟩|⟨D,I,J⟩|⟨D,I,J,_⟩|⟨D,I⟩:=one;exact Zaa 7 E U D A S YD hw R l;exact Zaa 14 E U D A S YD hw R l;exact ZlW 7 A x S D hw J M I O o B s U R l E;obtain P|P:=ubS h.q.hp (by decide) (28);exact ZlW 12 la S D P A I M Q O o B s U R E l;obtain N|⟨N,YA⟩:=h.cash67;exact ZhO 24 D o S I M Q R B g N x K P F C;exact ZhO 25 D o s A S I M Q K E N B R P F C;obtain P|P:=ubS h.q.hp (by decide) (25)
  exact ZlW 13 la S D P A m J I O o B s U R E l;obtain ⟨N,YA⟩|N|⟨N,YA,YC,YG⟩|⟨N,YA,YC,YG⟩:=h.ueM high;exact ZhO 27 D s A S m J x I ay N B R K C P F;exact ZlW 20 m J I V g s o D B x A P F N K C;exact ZhO 26 D S A m J I B E ay g N R l F C YA;exact ZlW 8 A YC D S m J I ay B g N C R E h.q.he.2 l;obtain P|P:=ubS h.q.hp (by decide) (22);obtain N|N:=step53 i (0);exact ZlW 2 D la A P J I Q O o B s U E R N l;exact ZlW 3 D g s o A la S J I Q B R l x N E;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  obtain W|⟨W,YI⟩:=h.cash67;exact ZlW 19 J I Q V B D g W A N ay x P F K C;exact ZlW 18 J I Q V D W B s x A P F N ay K C;obtain W|⟨W,YI⟩:=h.cash67;exact ZlW 0 D S A J I Q B E g W R N ya l F C;obtain YF|⟨YF,YN,YH,YM,YL⟩:=h.uCases;exact ZlW 17 J I Q S D A l W B R P N ya F C YF;exact ZlW 1 D S A J I Q W B ay R l F C uv E YH;obtain ⟨P,j⟩|⟨P,j,d,YE⟩|⟨P,j,d,YE⟩|⟨P,j,d,YE,YJ⟩|⟨P,j,d,YE,YJ⟩:=h.ubv high;obtain N|⟨N,YA,YC,YG,YO⟩:=h.uCases;obtain W|W:=ubS h.q.hp (by decide) (21)
  exact ZlW 26 f o D s A lm W J M I V C K P B un;exact ZlW 23 high.w5 D A lm W x J M I V ay P B N K C;exact ZlW 16 J M I V ay P B D A lm C YC F K uv N;obtain N|N:=ubS h.q.hp (by decide) (21);exact ZsF 2 f d V o D lm s A N J M l I g B un;obtain W|W:=step53 p (199);exact ZlW 9 A d D j N x J M I V ay B g P K C;exact ZlW 9 A d D j N x J M I V ay B g P K C;exact ZlW 10 lm D j f A J M o ay I V B g P C K;obtain N|N:=ubS h.q.hp (by decide) (21);exact Zak 22 E A j lm N x YD l
  exact ZlW 24 d D A lm N x J M I V ay B g P K C;obtain N|N:=ubS h.q.hp (by decide) (21);exact Zak 22 E A j lm N x YD l;exact ZlW 24 d D A lm N x J M I V ay B g P K C;obtain ⟨P,j⟩|P:=se K D;simp only at j;exact ZlW 27 f g s o D A lm x F j M Q V B K C;exact ZsF 0 f g s o P A lm x F I M Q V B K C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YB|⟨YB,YK⟩|YB:=hb2 K;exact ZlW 22 YB S A y M Q O o s U n C E R K F;exact ZlW 4 YB S A y M YK O o s U n C E R K F;exact ZsF 1 f g s o YB A lm x F y M Q V n K C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlW 5 A S f y M Q o s U R O cm K F C E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlW 6 A S f y M Q o s U K R O n F C E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xNx (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):xL1 z:=by
 have h:=pay ⟨52694994,48852261,-47002319,18233823,20425186,-19472924,-8324720,3441145,6201091,38455643,0,-3676910,-13872373,0,1239811,586054,238502⟩ ⟨by decide,by decide,by decide,zZT⟩
 dsimp only [xL1,holds,coords,xEf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qgT:EvenRules53 1024 ⟨24113632,15434690,-9665706,5801005,8656752,-14457618,-8666921,10238,2865160,-16243102,395989,319859,16002,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,N,um,M,l,av,s,ur,x,W,o,O,cm,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.q.hi
  have G:=h.bi
  have m:=h.so
  have n:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,Q,I,kz,j,V,ar⟩:=h.noG hz
  obtain K|K|K:=cost
  obtain U|⟨U,g⟩:=h.cash67;obtain P|⟨P,d⟩:=h.neg hz;obtain ⟨F,D⟩|⟨F,D⟩|⟨F,D,J,L⟩|⟨F,D,J,L⟩|⟨F,D,J,L⟩|⟨F,D,J,L⟩|⟨F,D,J,L⟩:=h.ucJ;exact yk 8 U F;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain R|R:=ubS h.q.hp (by decide) (0);exact ZcQ 21 m R W K I A M G E N C B;exact Zad 22 n R K D S O P;exact ZcQ 22 m D K I S O A M N G E C B;exact ZcQ 24 V D J K I O A M G E N C B;exact ZcQ 24 V D J K I O A M G E N C B;exact ZcQ 24 V D J K I O A M G E N C B
  exact ZcQ 25 L D V I O A M N G f h.q.he.2 C B;exact ZcQ 19 m J L D K I G f O M N C B;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZcQ 23 n W Q K x A M C G E P N;exact ZcQ 26 h.limit F o K Q A M C G E P B N;exact ZcQ 18 m Q K I V W O A U G E C B;exact ZcQ 17 m h.pay.floor V K hz.hw M O h.pay.pole.1 G f n C B;exact ZcQ 20 m W s K j h.pay.pole.1 A G E C B h.q.he.2
 ·intro k r e w a H G c b v i p T u h lev hb0 K U hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,j,l,S,d,n,uk,g,s,N,o,m,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have F:=h.q.hc
  have J:=h.so
  have L:=h.q.hi
  have f:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain O|O:=ubV hb0 (by decide) (0)
  obtain I|I:=step53 k (0);obtain E|E:=ubV hb0 (by decide) (-1);exact Zju 0 n N m E J K A B F f U h.q.hK L C;obtain D|D:=step53 i (0);exact Zju 2 N K B A F s E J h.b0 j h.q.hv.1 I D;obtain M|M:=step53 k (-1);exact ZaC 20 h.q.hv.1 E J x U h.q.hv.2 h.b0 M;exact Zju 3 N O J K B S j F h.q.hv.2 f M C D;obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain D|⟨D,R,Q,W,V,P⟩:=h.vCases;exact Zju 4 N S O J K B A F f L I D C;exact Zju 7 O N J K P B A F f L Q D C
  obtain D|⟨D,R,Q,W,V,P⟩:=h.vCases;exact Zju 6 E S O J K B A F f L I D C;exact Zac 3 o E R;exact Zoc 25 J O hw n N m K A B F f U L C
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,U,um,W,uv,av,uk,ur,ue,l,ya,m,x,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have C:=h.q.hv.1
  have D:=h.pay.pos
  have F:=h.bi
  have I:=h.q.hv.2
  have K:=h.q.hi
  have N:=h.q.hc
  have P:=h.so
  have Q:=high.w5
  have YA:=h.q.ha
  have YB:=high.w2
  have YC:=high.toHigh53
  have YD:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak YC
  obtain n|n:=ubV hb0 (by decide) (2)
  obtain R|R:=ubS h.q.hp (by decide) (409);obtain E|E:=step53 i (0);exact Zar 12 A la n B R YA h.b0 C d E;obtain J|J:=ubS h.q.hp (by decide) (408);exact Zar 24 A h.b0 P n B J I YA C d;obtain M|M:=step53 b (0);exact Zju 8 n l P D W U x d M J C E A;exact Zoc 14 B l la n D W U x I R M A C d;obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zju 10 n x B la W h.b0 YD D K C E m R A;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zju 9 n E P W D YD F x d K R C A
  exact Zoc 15 B n P W D YD F J ya x K d C A;obtain ⟨R,O⟩|⟨R,O,s,g⟩|⟨R,O,s,g⟩|⟨R,O,s,g,YU⟩|⟨R,O,s,g,YU⟩:=h.ubv YC;obtain E|⟨E,L⟩:=h.cash67;exact yk 6 R E;obtain J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩:=h.bucket d;obtain M|M:=ubS h.q.hp (by decide) (341);obtain S|⟨S,YI,YH,YR,YQ⟩:=h.uCases;obtain f|f:=ubS h.q.hp (by decide) (340);exact Zaj 8 A j f I C YA d;obtain V|V:=ubS h.modT (by decide) (344);exact Zoc 26 I L YB F n j B m V U N M A J;obtain YE|YE:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Zoc 19 h.pay.floor YB F j V U n B f A N YE m J;exact ZaB 23 A j M I C YE ya d;exact Zal 19 A j M I C YH d;obtain S|S:=ubS h.modT (by decide) (344);exact Zoc 18 h.pay.floor L B n Q F ie m S U N M A J;exact Zju 18 m h.pay.floor B S U N n Q M F ie C J A;exact Zoc 20 P av l la B j R D o J F K C A;obtain M|⟨M,YK,YJ,YT,YS⟩:=h.uCases;exact Zoc 24 P l la B j M D R x J C F K A;exact Zju 1 uv m D R P Q j x J F K C YJ A;exact Zoc 21 P av l la B j R D x o F K C A;obtain E|⟨E,L⟩|⟨E,L⟩|⟨E,L⟩:=h.bucket d
  exact Zju 17 s l g n B YB W U N F ie A C E;exact Zoc 12 B la s l F h.b0 D W YA U L E C A;exact Zoc 13 B la s l F h.b0 D W YA U x E C A;exact Zoc 11 B la s l F K D W YA U x L C A;obtain E|⟨E,L⟩|⟨E,L⟩|⟨E,L⟩:=h.bucket d;obtain ⟨J,o⟩|J|⟨J,o,YL,YG⟩|⟨J,o,YL,YG⟩:=h.ueM YC;exact yk 8 R J;exact Zju 5 O g YB F j n B l W U N J E A;exact Zoc 27 ie B YG n YL F O m W U N o E A;obtain M|M:=ubS h.q.hp (by decide) (418);obtain S|⟨S,YI,YH,YR,YQ,YV⟩:=h.vCases
  obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (138);exact Zoc 16 B YG n Q W U f m N F O E S A;obtain V|V:=step53 i (0);exact Zch 19 A Q B M f ya d V;exact gk 8 A O S V;exact yk 5 o YI;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (140);exact Zoc 17 h.pay.floor W U N n ie B M A F K S m E;obtain f|f:=ubS h.q.hp (by decide) (419);obtain V|⟨V,YF,YP,YO,YN,YM⟩:=h.vCases;exact ZbE 22 A Q O B f V S ya d;exact Zac 12 ya S YF;obtain V|⟨V,YF,YP,YO,YN,YM⟩:=h.vCases
  exact Zju 19 m h.pay.floor W B U N n Q f F O E V A;exact Zac 12 ya S YF;exact Zoc 22 P l la B j D W U L E C F K A;obtain J|J:=ubV hb0 (by decide) (7);exact Zoc 10 B h.pay.floor s J P m W U x O h.b0 C E A;obtain M|⟨M,YK,YJ,YT,YS,YW⟩:=h.vCases;exact Zju 12 J B j l m W D U F K x E M A;exact Zag 9 A s YB K YK M;exact Zoc 23 P l la B j D W U x L C F K A;obtain E|⟨E,L⟩|⟨E,L⟩|⟨E,L⟩:=h.bucket d;exact Zju 11 Q g n B j m W U A N F I C E;exact Zju 14 O P B j m D W U L E F ie C A
  exact Zju 15 O P B j m D W U x E F I C A;exact Zju 16 O P B j m D W U x L F I C A;obtain E|⟨E,L⟩|⟨E,L⟩|⟨E,L⟩:=h.bucket d;exact Zju 11 Q g n B j m W U A N F I C E;exact Zju 13 O P B j m D W U L E F I C A;exact Zju 15 O P B j m D W U x E F I C A;exact Zju 16 O P B j m D W U x L F I C A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xWm (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):xDy z:=by
 have h:=pay ⟨24113632,15434690,-9665706,5801005,8656752,-14457618,-8666921,10238,2865160,-16243102,395989,319859,16002,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qgT⟩⟩
 dsimp only [xDy,holds,coords,xEP,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zZa:weh .f 256 ⟨4000000500,2445337798,-3999999980,984375045,1015625070,-1999999975,-384285600,163849157,283364811,10,0,151820549,-976562380,0,246093751,0,0⟩ 3735848108:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,U,um,R,g,av,l,ur,j,S,ya,V,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have F:=h.bi
  have G:=h.q.he.1
  have N:=h.q.hL
  have O:=h.q.he.2
  have W:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,P,K,s,n,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨C,I,d,x⟩|⟨C,I⟩|⟨tn71,I⟩:=cost
  obtain J|⟨J,o,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨D,E⟩|⟨D,E⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩:=h.ucJ;exact Zbe 22 h.q.hs j P C K S I B D F A J;obtain f|f:=ubS h.q.hp (by decide) (0);exact Zbe 21 h.q.hK D S R C K re I B F A J;exact Zbe 14 C D E h.so R V B I f O F A J;exact Zbe 13 C D R E M K V I B O F A J;exact Zbe 13 C D R E M K V I B O F A J;exact Zbe 13 C D R E M K V I B O F A J;exact Zbe 13 C D R E M K V I B O F A J;exact Zbe 13 C D R E M K V I B O F A J
  exact Zbe 16 S I B h.pay.pole.1 C P U F m s J A;obtain J|⟨J,o⟩|J:=h.noGPay;exact Zaq 5 G C J az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Zbe 18 G W C K P S N B U J F A;obtain ⟨D,E⟩|⟨D,E⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩:=h.ucJ;exact Zbe 18 G W C K P S N B U D F A;exact Zbe 20 C E N V B R h.limit P m g F A U;exact Zbe 19 G W C K P S N B R F A U;exact Zbe 19 G W C K P S N B R F A U;exact Zbe 19 G W C K P S N B R F A U;exact Zbe 17 G j C K P S N B R F A U;exact Zbe 17 G j C K P S N B R F A U
  have tf:4*(k-r+w)<= -256:=(by omega);exact Zbe 15 h.so l S R tf n s m N B F A
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 J F hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,E,O,M,D,V,P,N,Q,C,K,U,I,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨A,B⟩|⟨A,B⟩:=cost
  exact ZtH 10 A C h.so sB h.b0 h.q.hL I h.pay.pole.1 gr her F D E h.q.hi;exact ZtH 8 C h.q.hL h.pay.pole.1 I ef h.bi gr sB hw her F h.q.hi D E
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev Q d hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,P,n,V,O,S,o,m,f,N,j,g,W,x⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hc
  have K:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step Q
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,J⟩|⟨C,J,R,U⟩|⟨C,J,R,U⟩|⟨C,J,R⟩:=eqn;obtain E|E:=nu;exact ZnD 13 hs K hk sB E N F hL A C B D S O Q P;exact ZnD 10 N K hk sB hs F E D hL A B C O P Q;obtain E|E:=nu;exact ZnD 14 hs K hk sB E N F J A C B D S O Q P;exact ZnD 11 N K hk sB hs F E D J A B C O P Q;obtain E|E:=nu;exact ZnD 15 hs K hk sB E N F J A C B D S O Q P;exact ZnD 12 N K hk sB hs F E D J A B C O P Q;exact ZtH 9 A f hk N K V rv C F I B h.bi D sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact ZnD 16 sB lmu C hk K N A W S h.q.hv.2 h.bi B P I D sn;exact ZnD 9 O hk N K V lmu C W I rv h.q.hv.2 B h.bi D sn
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,m,d,f,uk,ur,ue,W,ya,l,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.he.2
  have I:=h.q.hc
  have K:=h.q.hL
  have N:=high.w2
  have O:=h.bi
  have S:=h.so
  have YA:=h.b0
  have YB:=h.q.hv.2
  have YC:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨o,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,V⟩|⟨F,V⟩|⟨F,V⟩:=h.bucket s
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,J,U,YI⟩|⟨C,J,U⟩|⟨C,J,U⟩|⟨C,J⟩|⟨C,J,U,YI⟩|⟨C,J,U⟩|⟨C,J,U,_⟩|⟨C,J⟩:=one;exact Zaa 9 h.q.hv.1 YC C A S YB hw YA s;exact Zaa 16 h.q.hv.1 YC C A S YB hw YA s;exact ZtH 5 hw la sB S C A W f I J B E YA g s;exact ZoG 20 C S sB A W I K B YA E D f d s g;exact ZoG 21 C S sB A W I J B YA E D f d s g;obtain M|M:=ubS h.q.hp (by decide) (89);exact ZtH 6 la W sB S C f A I K B YA M E g s;obtain P|⟨P,n,YH,YG,YF,x⟩:=h.vCases
  exact ZoG 22 C m sB f A S l I K YA s M h.q.he.1 D P;exact ZtH 7 K W C I B O sB A M ie YB n x F D;obtain ⟨M,Q⟩|⟨M,Q,j,YD⟩|⟨M,Q,j,YD⟩|⟨M,Q,j,YD,YJ⟩|⟨M,Q,j,YD,YJ⟩:=h.ubv high;exact ZoG 24 A C N o f d l J I M E O D F sn;obtain P|P:=ubS h.q.hp (by decide) (85);exact ZtH 16 N o W C O sB j A f P J I m s g;exact ZoG 23 A C sB j l J I m O P ie d g F D;exact ZtH 1 o M A C N high.w5 m l J I E O D F sn;exact ZtH 15 Q j C sB A o ie l J I O F m M D;obtain P|⟨P,n,YH,YG,YF,x⟩:=h.vCases
  exact ZtH 14 Q C sB A o l J I O F m M ie h.q.he.1 P;exact Zad 0 ie N Q n P;obtain ⟨M,Q⟩|M:=se F C;simp only at Q;obtain P|⟨P,n,YH,YG,YF,x⟩:=h.vCases;exact ZoG 27 A C o sB W I K f YC B sn O D F P;exact ZtH 0 A C N K W n I B P x E O D F sn;exact ZtH 3 d o A M N high.w5 m K l I E O D F sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZoG 25 A S N V F K W B f d O g E D sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain R|⟨R,YE,YL⟩|R:=hb3 F;exact ZtH 11 R S sB A W K cm B YA E D f d F g;exact ZtH 2 f A la R S N W m cm YE F O D E sn;exact ZtH 4 d o A R N high.w5 m K l cm E O D F sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain R|⟨R,YE,YL,YN,YM,YK⟩:=h.vCases;obtain M|M:=ubV hb0 (by decide) (26);exact ZtH 12 M la o A sB W K V m f YC O sn D R;exact ZtH 13 M cm la o A sB W K m f YC O sn D R;exact ZoG 26 A S N cm V K W B YE YB O YK E D sn
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xOq (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .f 256 d E -> 0<=T0 256 z d+E*z.x23):xBg z:=by
 have h:=pay ⟨4000000500,2445337798,-3999999980,984375045,1015625070,-1999999975,-384285600,163849157,283364811,10,0,151820549,-976562380,0,246093751,0,0⟩ (3735848108) (by decide) (by decide) (by decide) zZa
 dsimp only [xBg,holds,coords,xCK,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FR1 (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):FW4 z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem qkE:Rules53 .a 32 ⟨19372572,19372572,20,45,70,25,-2,0,10,-44388195,0,0,1387251,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,f,P,W,V,l,N,Q,j,S,U,g,x,n⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,K,M,o,J,d,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨A,D,G,O⟩|⟨A,D,G,O,R⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D,G⟩|⟨A,D⟩:=cost
  exact ZaL 24 A F N Q C B I E;exact ZaL 24 A F N Q C B I E;exact ZaL 25 F A K M I C B E;exact ZaL 25 F A K M I C B E;exact Zuc 0 F A K M I C B E;exact ZaL 26 F C B A J N P E;exact ZaL 26 F C B A J N P E;exact ZaL 27 F C B A J N P E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 E f hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,S,I,Q,P,n,M,R,U,N,O,m,j,W⟩:=h.basics
  have C:=h.q.hv.1
  have D:=h.q.he.2
  have J:=h.q.hi
  have K:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside E hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨A,B⟩|⟨A,B,F⟩|⟨A,B,F⟩|⟨A,B⟩:=ucN cost hp
  exact ZbO 1 h.so h.b0 K C M I her E J D;linarith only[K,D,J,C,h.b0,h.so,I,E,her,A];exact ZbO 0 A ef K h.b0 C I her E J D;exact ZbO 3 K A C hw I her E J D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev K o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,I,f,V,U,x,j,W,J,R,S,s,Q,n⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have P:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain C|C:=h.step K
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,E⟩|⟨F,E,N,O⟩|⟨F,E,N,O⟩|⟨F,E,N⟩:=eqn;exact ZbO 2 P hk hs J I A K D B;exact ZbO 2 P hk hs J I A K D B;exact ZbO 2 P hk hs J I A K D B;exact ZbO 2 P hk hs J I A K D B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZbO 4 Q hk hs J I A C D B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,n,m,P,d,o,g,Q,R,ay,j,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have D:=h.q.he.2
  have E:=h.q.hi
  have J:=h.q.hc
  have N:=h.b0
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have O:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩:=h.bucket O
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩:=one;exact Zaa 6 A h.q.ha C B f h.q.hv.2 hw N O;exact Zaa 13 A h.q.ha C B f h.q.hv.2 hw N O;exact ZsP 24 f J P la B C hw N O A D;exact ZsP 21 f C la B P J N A O E D;exact ZsP 22 f C la B P J N A O E D;exact ZsP 23 f C la B P J N A O E D;exact ZcI 5 J C P B S Q R A O E D;obtain ⟨U,W⟩|U:=se F C;simp only at W;exact ZcI 6 J C P B S Q R A O E D;exact ZcI 7 J U P B S Q R A O E D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZcI 2 Q R la B S P M N A F E D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZcI 4 Q R la B S P j N A F E D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZcI 3 Q R la B S P M N A F E D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zeW (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):zqM z:=by
 have h:=pay ⟨19372572,19372572,20,45,70,25,-2,0,10,-44388195,0,0,1387251,0,0,0,0⟩ ⟨by decide,by decide,by decide,qkE⟩
 dsimp only [zqM,holds,coords,zpV,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zZM:Rules53 .a 64 ⟨26774252,20620276,-9813561,5864741,8899524,-14764125,-1194340,0,2806648,4706032,376568,2434369,-7504788,1204160,583663,944670,155749⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.hi
  have E:=h.q.hL
  have G:=h.pay.pos
  have I:=h.q.hX
  have J:=h.bi
  have M:=h.q.he.1
  have O:=h.q.he.2
  have P:=h.cz
  have R:=h.pay.pole.1
  have S:=h.limit
  have n:=h.q.hr
  have d:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,s,W,kz,YF,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨F,D,Q,j⟩|⟨F,D,Q,j,YG⟩|⟨F,D⟩|⟨F,D,Q⟩|⟨F,D⟩|⟨F,D,Q⟩|⟨F,D,Q⟩|⟨F,D⟩:=cost
  obtain V|⟨V,YE⟩:=h.cash67;obtain N|⟨N,U,g,x,YJ,YI⟩:=h.vCases;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨YC,YA⟩|⟨YC,YA⟩|⟨YC,YA,YB,YD⟩|⟨YC,YA,YB,YD⟩|⟨YC,YA,YB,YD⟩|⟨YC,YA,YB,YD⟩|⟨YC,YA,YB,YD⟩:=h.ucJ;exact yk 8 V YC;exact ZlL 2 d F W ue j G D Q P A m J C B un;exact ZgU 22 F YB YA j G D Q P m V A J K ay O N C;exact ZgU 22 F YB YA j G D Q P m V A J K ay O N C;exact ZgU 22 F YB YA j G D Q P m V A J K ay O N C;exact ZgU 23 YB YD F YA j D Q P m V A J O C K ay N
  exact ZgU 24 YB YD F YA j D Q P m V A J O C K ay N;exact ZgU 26 S K ya F W ue j G D Q P A m J C B un;obtain ⟨K,f⟩|⟨K,f⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩:=h.ucJ;exact yk 8 V K;exact Zhx 22 f F j G D Q P A R s M J U C un N;exact Zhx 9 j G D Q o P U A R J s ez kz un C N;exact Zhx 9 j G D Q o P U A R J s ez kz un C N;exact Zhx 9 j G D Q o P U A R J s ez kz un C N;exact Zhx 10 j l D Q P A s M R J f kz C U un N;exact Zhx 3 f l F j D Q P A R J s M C U un N;exact ZlL 3 d un ue W F j G D Q P A V J C B
  exact ZlL 4 d un ue W F YG G D Q j A R J C B;obtain V|⟨V,YE⟩|V:=h.noGPay;exact Zhx 16 az V F W D G E I P A m um J ez M B;exact Zhx 13 D YE h.pay.floor E av I P s A F W n J ez M B;obtain ⟨N,U⟩|⟨N,U⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩:=h.ucJ;exact Zhx 17 az U V av s F W D E I P A M J h.q.hv.2 B;exact ZgT 25 F V U D E I P J S ez s B m A un O;exact Zhx 20 x S F J W C n D E I P m N A M B;obtain K|K|K|⟨K,f⟩|K|K|K:=h.zero67;exact yk 8 N K;exact gk 0 U K
  exact ZgT 27 s K S F W hz.hw ue J D E I M P m N A;exact Zhx 4 f S F W hz.hw J C D E I P m N A n B;exact Zhx 21 x K D E I F W M J C P m N A n B;exact Zhx 7 K S F J W C D E I P M m N A n B;exact Zhx 8 K S F J W C D E I P m N A M n B;exact ZgU 25 ue yn ya x F g W re J D E I P m N A B;obtain K|K|K|⟨K,f⟩|K|K|K:=h.zero67;exact yk 8 N K;exact gk 0 U K;exact Zhx 6 K S F J W C n D E I P m N A M B;exact ZgT 26 s f S F W hz.hw J C D E I P A m un B;exact Zhx 2 s x K W F hz.hw D E J C I P A m B un
  exact Zhx 0 s K S W F hz.hw J C D E I P m A un B;exact Zhx 1 s K S W F hz.hw J C D E I P m A un B;obtain K|K|K|⟨K,f⟩|K|K|K:=h.zero67;exact yk 8 N K;exact gk 0 U K;exact ZgT 27 s K S F W hz.hw ue J D E I M P m N A;exact Zhx 5 f S F J W C D E I M P m N A n B;exact Zhx 19 x K F J W C D E I P m N A M n B;exact Zhx 7 K S F J W C D E I P M m N A n B;exact Zhx 8 K S F J W C D E I P m N A M n B;obtain V|⟨V,YE⟩|V:=h.noGPay;exact Zhx 15 az V F W Q G E I D A m um J ez M B
  exact Zhx 11 Q YE h.pay.floor E av I s D A F W n J ez M B;exact Zhx 14 V F W s Q E I av m D R A J ez M B;exact Zhx 18 rb h.pay.floor az D E I P F W s A J um ez M B;obtain V|V:=ubS h.q.hp (by decide) (7);exact Zad 8 B F YF ez V;obtain N|⟨N,U⟩:=h.cash67;obtain ⟨K,f⟩|⟨K,f⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩:=h.ucJ;exact yk 8 N K;exact ZlL 0 F d Q G ez E D P m N A J V O C;exact ZgT 17 F o f d Q G ez E D P m N A J O C;exact ZgT 24 F l o f d Q E P D B m N A J C O
  exact ZgT 17 F o f d Q G ez E D P m N A J O C;exact ZgT 20 F l o f d Q E P D J m N A C B O;exact ZgT 22 F l o f d Q E D J P m N A C B O;exact ZgT 18 F U av d uk ez V Q G E P D A N J C;obtain V|V:=ubS h.q.hp (by decide) (7);exact Zad 8 B F YF ez V;obtain ⟨N,U⟩|⟨N,U⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩:=h.ucJ;obtain K|⟨K,f,o,l,YH⟩:=h.uCases;exact Zlm 27 F d Q G ez E I D A J N V O K C;exact Zhx 12 Q U G E o I F D A J uk C V O uv K;obtain K|K:=step53 k (0)
  exact ZlL 6 Q G E I V F d h.b0 D m N A C K B;exact ZlL 5 Q G F E I V ez kz D m N A J K C;exact ZgT 16 F g U d Q G ez E I D m N A J O C;exact ZgT 23 F x g U d Q E I D B m N A J C O;exact ZgT 16 F g U d Q G ez E I D m N A J O C;exact ZgT 19 F x g U d Q E I D J m N A C B O;exact ZgT 21 F x g U d Q E I J D m N A C B O;exact ZlL 1 D G F YF uk m E I P A R ez O J C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 O d hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,f,j,W,P,Q,m,n,o,U,V,g,N,x⟩:=h.basics
  have C:=h.q.he.2
  have D:=h.pay.pole.1
  have E:=h.pay.pos
  have J:=h.q.hi
  have K:=h.q.hX
  have M:=h.q.hL
  have R:=h.cz
  have S:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩:=ucN cost hp
  obtain F|F:=hf;exact Zsu 14 A E M K h.so m P f R D N S F J C O;exact Zmz 8 B h.so F A E M K S R D Q U V N O C J h.q.hv.1;obtain F|F:=hf;exact Zsu 15 B h.so I E P M K R S W j N F J C O;exact Zmz 9 A h.so F I E M K S R D Q U V N O C J h.q.hv.1;exact Zsu 9 B ef W P j I E K A R N gr her C S J;exact ZjX 7 A h.pay.floor Q M K R N B gr hw her D P f C S J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev V ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,s,f,o,x,uk,ur,ue,n,W,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hc
  have N:=h.cz
  have O:=h.bi
  have P:=h.so
  have R:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step V
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨I,K⟩|⟨I,K,Q,U⟩|⟨I,K,Q,U⟩|⟨I,K,Q⟩:=eqn;obtain F|F:=nu;exact Zpt 26 F hk P K A hL hX O N I E C x n W V B D R;exact ZnO 22 hk P K A o hL hX N E O f s F D I B V;obtain F|F:=nu;exact Zpt 27 F hk P U A K Q O N I E C x n W V B D R;exact ZnO 23 hk P U A o K Q N E O f s F D I B V;obtain F|F:=nu;exact ZjW 0 F hk P U A K Q O N I E C x n W V B D R;exact ZnO 25 hk P U A o K Q N E O f s F D I B V;obtain F|F:=nu
  exact ZjW 1 F hk P lmu xmu K Q A O N E C x n W V B D R;obtain l|⟨l,YE⟩:=uca nuq;exact ZnO 26 hk P Q A o I K N E O f s F D l J B;obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain S|⟨S,g,YC,YB,YA,d⟩:=h.vCases;obtain j|j:=step53 e (0);exact Zsu 17 Q A hs I N K C E ur h.q.hr h.q.hK O ie J D j;exact Zsu 12 hk j P f ue re Q A S I K N E O J D;exact Zsu 13 hk P Q A I K N E O C J d B D rv S;obtain S|⟨S,g,YC,YB,YA,d⟩:=h.vCases;exact Zmz 11 h.limit hk m W P ue re Q A S I K N E O C D J
  exact Zac 3 W m g
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain I|I:=nu;exact Zpt 25 I hk P y A lmu xmu hX O N C x n W cm J B D R;obtain F|⟨F,YD⟩:=uca nuq;exact ZnO 21 hk P y A o lmu xmu N O f s cm I F J D B;exact ZnO 24 hk P rv f ue re B y A xmu F N YD O cm J D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.2
  have D:=h.pay.pos
  have E:=h.q.hc
  have J:=h.q.hX
  have M:=h.q.hi
  have N:=h.cz
  have P:=h.q.hL
  have S:=h.q.hv.2
  have U:=h.bi
  have n:=h.pay.pole.1
  have s:=h.so
  have g:=high.w2
  have YC:=h.q.ha
  have YD:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,l⟩|⟨K,l⟩|⟨K,l⟩:=h.bucket hg
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,I,R,d⟩|⟨F,I,R⟩|⟨F,I,R⟩|⟨F,I⟩|⟨F,I,R,d⟩|⟨F,I,R⟩|⟨F,I,R,_⟩|⟨F,I⟩:=one;exact Zaa 7 B YC F A s S hw YD hg;exact Zaa 14 B YC F A s S hw YD hg;exact ZjX 2 s m av la F A hw R D I J N E C YD hg B;obtain Q|⟨Q,W⟩:=h.cash67;obtain O|O:=ubS h.q.hp (by decide) (28);exact Zmz 5 I D P J N la F m Q E YD A yn ya O C B hg;obtain V|V:=step53 e (0);exact Zsu 11 F s I D ie O V P J N m Q E U K M;exact Zsu 10 F V s O I D uv P J N m Q E U K M
  obtain O|⟨O,j,YA,x,YG⟩:=h.uCases;obtain V|V:=ubS h.q.hp (by decide) (28);exact Zmz 4 I D P J N la F E Q YD A yn ya O V C B hg;exact ZnO 19 F W A s ie V I P D J N Q E U K O M;exact ZnO 18 F s A I D P J N E U Q hg YA C M uv B;obtain Q|Q:=ubS h.q.hp (by decide) (25);exact Zmz 7 d D I N R n av la F E A yn ya YD Q C B hg;obtain O|⟨O,j⟩:=h.cash67;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zmz 6 d D I R F A Q ie B N m O E U V ay M K;exact Zmz 3 s F d A Q C D V ya I R N m O E U K M
  exact ZjX 5 av A s F Q C d D I R N E U O um K M;obtain Q|Q:=ubS h.q.hp (by decide) (22);obtain O|⟨O,j⟩:=h.cash67;exact Zmz 1 F A la R D P N yn ya I m O E YD C hg M B;exact ZnO 20 F av la A R P D N I Q O E YD C M hg B;exact ZjX 4 av F A s Q R D uv P N I E m um U K M;obtain ⟨Q,W⟩|⟨Q,W,YB,o⟩|⟨Q,W,YB,o⟩|⟨Q,W,YB,o,YK⟩|⟨Q,W,YB,o,YK⟩:=h.ubv high;obtain O|⟨O,j,YA⟩:=h.fix;exact yk 6 Q O;obtain V|V:=ubS h.q.hp (by decide) (20);exact Zaj 6 C lm V S B YC hg;obtain f|⟨f,YI⟩:=h.cash67;exact yk 6 O f
  exact ZjX 15 g W YI av F A lm R I J h.q.he.1 N E U j M K;obtain O|O:=ubS h.q.hp (by decide) (21);obtain V|V:=step53 i (0);obtain f|f:=step53 p (194);exact Zaq 22 B o f F YB O YC V;exact Zmz 2 A F YB O R f J I B N hg m Q E U V yn ya;obtain f|f:=ubS h.q.hp (by decide) (20);exact Zaj 6 C lm f S B YC hg;exact ZnO 27 A o F W R J I N m Q E f C U S K V;exact ZjX 6 W YB o F A ie O R J I N m Q E U M K;obtain O|O:=ubS h.q.hp (by decide) (20);exact Zaj 25 C S W lm O YC hg
  obtain V|⟨V,YJ,YO,YN,YM,YL⟩:=h.vCases;obtain f|f:=step53 e (0);exact gk 3 M W V f;obtain YE|YE:=step53 k (53);exact ZbE 13 C F A lm W V K YE;obtain YF|YF:=step53 p (194);exact ZjX 13 o A F YF R I J N m Q E U K C M V YE;exact Zsu 16 R F YF J I N m Q E O C U K YE V M;exact Zag 9 C YB g M YJ V;exact ZjX 11 W o F A lm R I J N U ie S m Q E B K;exact ZjX 11 W o F A lm R I J N U ie S m Q E B K;obtain ⟨Q,W⟩|Q:=se K F;simp only at W
  obtain ⟨O,j⟩|⟨O,j,YA,x⟩|⟨O,j,YA,x⟩|⟨O,j,YA,x,YG⟩|⟨O,j,YA,x,YG⟩:=h.ubv high;exact ZjX 14 g j h.pay.floor av F A lm I P J N E C U S B K;exact Zmz 10 YA x F U g A yn ya I P J N m O E C B K;exact ZjX 1 lm x A g F high.w5 U M I P J N m O E C K;exact ZjX 12 j x F A lm I P J N U ie S m O E B K;exact ZjX 12 j x F A lm I P J N U ie S m O E B K;exact ZjX 0 lm h.pay.floor m av Q A g I P J N E U S C B K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YH|YH:=ubV hb0 (by decide) (4);exact ZjX 3 s m av la YH A hw y P D J N C l YD B K;exact ZjX 8 y la U D A lm av m P J N n l K C B M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZjX 9 y la U D A lm av m P J N n cm K C B M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZjX 10 y la U D A lm av m P J K N n l C B M
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem VmM (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):jaF z:=by
 have h:=pay ⟨26774252,20620276,-9813561,5864741,8899524,-14764125,-1194340,0,2806648,4706032,376568,2434369,-7504788,1204160,583663,944670,155749⟩ ⟨by decide,by decide,by decide,zZM⟩
 dsimp only [jaF,holds,coords,jsN,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zXd:Rules53 .p 256 ⟨30514421,25004712,-31630763,6234493,19328653,-25563006,-6344924,0,2014231,30940506,638587,2163947,-9067071,0,336867,686033,943604⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.pay.pos
  have F:=h.q.hL
  have G:=h.bi
  have I:=h.q.hX
  have M:=h.limit
  have N:=h.q.hr
  have O:=h.q.hi
  have P:=h.q.he.2
  have R:=h.q.hv.2
  have x:=h.q.he.1
  have YB:=h.pay.pole.1
  have YF:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,W,S,kz,YH,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,C,K,g⟩|⟨B,C,K,g,d⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩:=cost
  obtain J|⟨J,j,YA,YE,YQ,YP⟩:=h.vCases;obtain Q|Q:=ubS h.q.hp (by decide) (0);obtain ⟨f,V⟩|⟨f,V⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩:=h.ucJ;exact ZkQ 11 h.q.hs W B S re C E K g A f D G O;obtain l|l:=step53 i (0);obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZkQ 7 N B S re C E K g A o J f G h.b0;exact Zfg 10 M U ya B S re C E K g A o J f G h.b0;obtain U|U:=step53 b (0);exact ZkQ 2 W s D C E K g A YB B hz.hw N U l;obtain YI|YI:=step53 k (-1)
  exact Zad 17 D YF R B N U YI;exact ZkQ 1 W s D C E K g A YB B N G YI l;exact Zab 21 P n Q B V;exact Zab 21 P n Q B V;exact Zab 21 P n Q B V;exact Zab 21 P n Q B V;exact Zab 21 P n Q B V;exact ZkQ 3 YF B C E K g A G o W Q P J O;exact ZkQ 9 C E K g A YB G B W un s kz O J;obtain ⟨J,j⟩|⟨J,j⟩|⟨J,j,YA,YE⟩|⟨J,j,YA,YE⟩|⟨J,j,YA,YE⟩|⟨J,j,YA,YE⟩|⟨J,j,YA,YE⟩:=h.ucJ;exact ZkQ 8 x B S W ue C E K d A G O un J;obtain Q|Q:=step53 i (0);exact ZkQ 10 kz B S W C E K d A o G h.b0 D un;exact ZkQ 4 YF B C E K d A G o J s D N Q
  exact Zhm 19 YA j B S C E K d A s P G o J O;exact Zhm 19 YA j B S C E K d A s P G o J O;exact Zhm 19 YA j B S C E K d A s P G o J O;exact Zhm 20 YA YE j B S G s E C K d A o J D;exact Zhm 17 YF YA YE j B S G s C K d A o J D;obtain J|⟨J,j⟩:=h.cash67;obtain Q|⟨Q,YD⟩|Q:=h.noGPay;exact Zae 9 x B Q az YF hz.hw h.b0 R D;exact yk 8 J Q;obtain ⟨f,V⟩|⟨f,V⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩:=h.ucJ;exact yk 8 J f;exact Zhm 15 B Q V F I M W s uv G O C A o un;exact ZbL 8 m M B S N F I C A x G o J R D
  exact Zhm 27 F m I G B S M s W P C A o D un;exact Zhm 26 F m I C A B n S N s G o J R D;obtain l|⟨l,YK,YO,YN,YM,YL⟩:=h.vCases;obtain U|U|U|⟨U,YJ⟩|U|U|U:=h.zero67;exact yk 8 J U;exact gk 0 V U;exact ZbL 1 U M B S N F I C A G o J R x D;exact Zhm 16 s YJ U G M S B F I C A o J l N;exact Zhm 24 S m U G B s hz.hw F I C A o J N l;exact Zhm 22 S U M G B s hz.hw F I C A o J N l;exact Zhm 23 S U M G B s hz.hw F I C A o J N l;exact ZbL 3 Q m B F I C A YB G O YK W x un l;exact ZbL 5 Q m B F I M W s uv C A o G O un
  exact Zfg 9 j h.pay.floor G B S hz.hw ur N F I av C A yn ya D;exact ZbL 7 rb F I h.pay.floor az B hz.hw W um K A G s R D;obtain J|⟨J,j⟩|J:=h.noGPay;exact Zaq 10 x B J az YF hz.hw h.b0 R D;exact Zhm 21 S j h.pay.floor av G W B s hz.hw F I D C A N;obtain ⟨Q,YD⟩|⟨Q,YD⟩|⟨Q,YD,YG,YC⟩|⟨Q,YD,YG,YC⟩|⟨Q,YD,YG,YC⟩|⟨Q,YD,YG,YC⟩|⟨Q,YD,YG,YC⟩:=h.ucJ;exact Zhm 18 YD J F I az B W hz.hw re C A G s R D;exact ZbL 2 B J YD F I M W s uv G O C A o un;exact ZbL 9 YC M B S N F I C A x G o Q R D
  exact ZbL 0 F YC I G B S M s W P C A o D un;exact Zhm 25 F YC I C A B YG S N s G o Q R D;exact ZbL 4 J YC B F I M W s uv C A o G O un;exact ZbL 6 J YC B F I M W s uv C A o G O un;exact ZkQ 5 YF o B uk YH kz s F E C K A G O;exact ZkQ 6 YF o B uk YH kz s F I E K A G O;obtain J|J:=ubS h.q.hp (by decide) (63);exact Zai 9 D B YH s J;exact ZkQ 12 uk C YF o kz uv s J F I E A G O
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K N hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,V,f,R,O,P,j,W,m,S,U,s,M,o⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hX
  have Q:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨C,B⟩|⟨C,B,F⟩|⟨C,B,F⟩|⟨C,B⟩:=ucN cost hp
  obtain E|E:=hf;exact Zrr 0 Q J D B M h.so N O h.q.hv.2 h.bi A h.q.hK E I K;exact Znm 17 C B h.so E Q J D h.b0 A M P h.q.hv.1 h.q.he.1 I S U K;exact Zrr 1 B h.so Q J D R O N her F h.bi M gr K I;obtain E|E:=hf;exact ZqV 25 C h.so N O R A B J D F h.bi M E I K;exact ZqG 20 C ef E h.bi B J D P N F A M I h.q.he.1 V K;exact Zgw 14 Q J h.pay.floor P B M A C gr hw her h.bi O N h.q.hv.2 I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S W hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,d,V,o,f,g,n,l,m,U,ay,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.hi
  have F:=h.q.he.1
  have I:=h.q.hc
  have O:=h.so
  have P:=h.bi
  have R:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step S
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,J⟩|⟨D,J,N,Q⟩|⟨D,J,N,Q⟩|⟨D,J,N⟩:=eqn;obtain E|E:=nu;exact Zgv 17 E O hs hL B hX J I A f R P D F C m U S;exact Zgw 5 O hs W o V A hL B hX J I P E C D S;obtain E|E:=nu;exact Zgv 18 E O hs J B N Q I A f R P D F C m U S;exact Zgw 6 O hs W o V A J B N Q I P E C D S;obtain E|E:=nu;exact Zgv 19 E O hs J B N Q I A f R P D F C m U S;exact Zgw 7 O hs W o V A J B N Q I P E C D S;obtain E|E:=nu
  exact Znm 20 lmu B xmu E f n K N I O P A hs rv F C h.q.hr;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zrr 2 D B J N I O hs P V F rv n C x K;exact Znm 18 D B J N I O hs P V n W rv h.limit j U C K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zgv 20 D O hs lmu y xmu hX B A s f R P F C m U K;exact Zgw 22 lmu xmu y O hs D n rv W F B s P A C K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.he.1
  have F:=h.pay.pos
  have J:=h.q.hL
  have M:=h.pay.pole.1
  have N:=h.q.hX
  have P:=h.q.hv.2
  have S:=h.bi
  have U:=high.w2
  have W:=h.q.hi
  have j:=h.so
  have n:=h.b0
  have o:=h.q.he.2
  have YH:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have d:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,YA⟩|⟨K,YA⟩|⟨K,YA⟩:=h.bucket hg
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,I,Q,YE⟩|⟨E,I,Q⟩|⟨E,I,Q⟩|⟨E,I⟩|⟨E,I,Q,YE⟩|⟨E,I,Q⟩|⟨E,I,Q,_⟩|⟨E,I⟩:=one;exact Zaa 9 B YH E A j P hw n hg;exact Zaa 16 B YH E A j P hw n hg;exact Zgw 2 j E av la A hw d I N F Q C M n hg B;obtain m|m:=ubS h.q.hp (by decide) (115);exact Znm 16 la j E m A J N F I C M av B n yn ya hg;exact ZqG 21 E l av A j J S N F I C K d m D W;obtain m|m:=ubS h.q.hp (by decide) (102);obtain O|O:=step53 i (0)
  exact ZqG 22 E la m A I F Q YE C M n av un O B hg;exact Znm 12 E j A I F Q YE C n l av d B yn ya hg O;exact ZqG 23 E l av A j S I F Q YE C K d m D W;obtain m|m:=ubS h.q.hp (by decide) (89);obtain O|O:=step53 i (0);exact Zar 7 o E la A m YH n B hg O;obtain V|V:=ubS h.q.hp (by decide) (88);exact Zah 24 o E j n A V P YH B hg;obtain YC|YC:=step53 k (165);exact Zak 13 B E j V d P n YC;exact Zgw 11 J F av A K I Q C M E S V d P YC O;obtain ⟨O,R⟩|O|⟨O,R,s,f⟩|⟨O,R,s,f⟩:=h.ueM high
  obtain V|⟨V,x,YD,YB,YG⟩:=h.uCases;exact ZqV 27 E j J F I Q C S O d m D K V W;exact ZqG 24 E j A J F I Q C n O D W uv B hg YD;obtain V|⟨V,x⟩:=h.cash67;exact Zgw 13 J F I Q C E S l V A d m D O W K;exact Zgw 12 J F I Q C E V S av A d m D O K W;obtain V|V:=ubS h.q.hp (by decide) (90);exact ZqG 25 E V j A J F I Q C B n W l O hg R;exact ZqV 26 E j J F I Q C S d V D l O K W;obtain ⟨V,x⟩|⟨V,x,YD,YB⟩|⟨V,x,YD,YB⟩|⟨V,x,YD,YB,YG⟩|⟨V,x,YD,YB,YG⟩:=h.ubv high;exact yk 8 O V
  exact ZqG 27 A h.pay.floor s E j J I Q C l O P n o B hg;exact Zgw 0 A h.pay.floor s E j J I Q C l O x n o B hg;exact Zgw 1 A YB x E j J I Q C l O n d P hg B;exact Zgw 1 A YB x E j J I Q C l O n d P hg B;obtain m|⟨m,YI,YP,YO,YN,YL⟩:=h.vCases;obtain ⟨O,R⟩|⟨O,R,s,f⟩|⟨O,R,s,f⟩|⟨O,R,s,f,YF⟩|⟨O,R,s,f,YF⟩:=h.ubv high;exact Zgw 23 U R h.pay.floor av E A lm I N Q C S d P B K;exact Zgw 16 D R f E A U d S I N Q C l O B K;exact Znm 19 f E A lm yn ya I N Q C S l O R o K m;exact Zgw 19 R f E A lm I N Q C S l O d D B K
  exact Zgw 19 R f E A lm I N Q C S l O d D B K;exact ZqG 26 A h.pay.floor E U I N Q C M YI S d P K YL m;obtain ⟨m,YI⟩|m:=se K E;simp only at YI;obtain ⟨O,R⟩|⟨O,R,s,f⟩|⟨O,R,s,f⟩|⟨O,R,s,f,YF⟩|⟨O,R,s,f,YF⟩:=h.ubv high;obtain V|⟨V,x⟩:=h.cash67;exact yk 6 O V;exact Zgw 24 U x h.pay.floor av E A lm J N I C d D S W K;exact Zgw 17 D R f E A U d S J N I C l O B K;obtain V|⟨V,x,YD,YB,YG,YK⟩:=h.vCases;obtain YC|YC:=ubS h.q.hp (by decide) (84);exact Zaj 26 o P R lm YC YH hg
  exact Zgw 15 J f E A lm YC N I C S l O R o K V;exact Zag 9 o s U W x V;obtain V|⟨V,x,YD,YB,YG,YK⟩:=h.vCases;exact Zgw 20 R f E A lm J N I C S l O d D B K;exact Zad 0 d U R x V;exact Zgw 20 R f E A lm J N I C S l O d D B K;obtain ⟨O,R⟩|⟨O,R,s,f⟩|⟨O,R,s,f⟩|⟨O,R,s,f,YF⟩|⟨O,R,s,f,YF⟩:=h.ubv high;exact Znm 15 P U R h.pay.floor S av d lm m A J N yn ya I C K;exact Zgw 18 D R f m A U d S J N I C l O B K;exact Zgw 25 U f A m high.w5 J N I C S d P uv l O K;exact Zgw 21 R f m A lm J N I C S l O d D B K
  exact Zgw 21 R f m A lm J N I C S l O d D B K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain g|⟨g,YJ⟩|g:=hb2 K;exact Zgw 8 j g la A av J N F y W M YA B n D K;exact Zgw 3 j g la A av YJ N F y W M YA B n D K;exact Znm 13 P U h.pay.floor S av d lm g A J N yn ya y M YA K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain g|⟨g,YJ,YM⟩|g:=hb3 K;exact Zgw 9 j g la A av J N F y W M cm B n D K;exact Zgw 4 j g la av U lm YJ F cm K YM S y M D W;exact Znm 14 P U h.pay.floor S av d lm g A J N yn ya y M cm K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zgw 10 la j U lm av J N F cm y S M YA D W un
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qym (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):qQi z:=by
 have h:=pay ⟨30514421,25004712,-31630763,6234493,19328653,-25563006,-6344924,0,2014231,30940506,638587,2163947,-9067071,0,336867,686033,943604⟩ ⟨by decide,by decide,by decide,zXd⟩
 dsimp only [qQi,holds,coords,qRO,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qcu:JRulesB72 .z .psi 2048 ⟨23892072,15928215,-109759397,22541013,34836031,-41449189,-1350607,0,25571068,119353211,0,16742681,-32099744,44766,5181153,0,112549⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨re,n,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.pay.pole.1
  have F:=h.q.he.1
  have G:=h.bi
  have I:=h.q.hL
  have J:=h.q.hv.2
  have K:=h.cz
  have U:=h.q.hi
  have m:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,Q,O,d,x,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,D,YB,P⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain ⟨f,V,s,l⟩|⟨f,V,s,l,YG⟩:=uqn (mix) C (by omega);obtain S|⟨S,YA,YF,YE,YD,YC⟩:=h.vCases;obtain ⟨M,N⟩|⟨M,N⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩:=h.ucJ;exact ZkT 17 U G uk h.so C Q K P m D M B n;obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by omega) (0);exact ZkT 18 h.q.hs G O M h.so C j re K P D B S;exact ZdX 24 G h.limit O M g ya h.so C j re K P D B S;exact ZbM 13 M R j N C O K P G D o U B S;exact ZbM 12 M R j N C O K P G o D h.q.he.2 B S
  exact ZbM 12 M R j N C O K P G o D h.q.he.2 B S;exact ZbM 13 M R j N C O K P G D o U B S;exact ZbM 12 M R j N C O K P G o D h.q.he.2 B S;exact ZkT 16 U C G Q o d K P D E S B n;exact ZbM 8 G O h.so d C Q re l lev P D E B n;obtain ⟨f,V⟩|⟨f,V,s⟩:=uhz (mix) C (by omega);exact ZbM 10 hz.hw G C O J Q D I lev K F E B n;exact ZbM 11 hz.hw G C O J Q V D I lev F E B n
  obtain ⟨f,V⟩:=ugc (mix) C (by omega);obtain S|⟨S,YA⟩|S:=h.noGPay;exact Zan 26 lev F S az C h.so hz.hw h.b0 J m;exact ZbM 9 hz.hw G C O J Q K D I lev F S B n;obtain ⟨M,N⟩|⟨M,N⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩:=h.ucJ;exact ZbM 9 hz.hw G C O J Q K D I lev F M B n;exact ZdX 23 U C N G h.limit o Q K D I j lev B uv n;exact ZbM 5 K D I C lev G O o Q m j B F n;exact ZbM 6 K D I C lev G O J Q h.q.hr F j B n;exact ZbM 6 K D I C lev G O J Q h.q.hr F j B n;exact ZbM 7 K D I C lev G O J Q F m j B n
  exact ZbM 7 K D I C lev G O J Q F m j B n
  obtain ⟨f,V⟩:=ugT (mix) C (by omega);exact ZbM 4 K D I G C O J Q h.q.hr lev F E B n;obtain ⟨f,V,s⟩|⟨f,V,s⟩|⟨f,V⟩:=uqo (mix) C (by omega);exact ZbM 2 U D G C x d o K I lev uv j E B;exact ZbM 3 U D G C x d o V I lev uv j E B;exact ZbM 1 U D G f x d o K I uv j lev E B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 U M hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨d,n,o,K,P,j,s,m,x,W,f,l,V,g⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have F:=h.q.hL
  have N:=h.cz
  have O:=h.q.he.1
  have Q:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩:=cost
  obtain ⟨E,I⟩|⟨E,I,S⟩:=ulh (ucN mix hp) B (by omega);obtain R|R:=hf;exact Zns 7 h.so P C K N F h.bi R U lev Q M h.q.he.2 h.q.hK D;exact Zhz 22 j B K C h.so R N F h.b0 U lev Q M O D W f;exact Zns 11 h.b0 P C h.so E K N F gr her lev M O Q D
  obtain ⟨E,I,S⟩:=uet (ucN mix hp) B (by omega);exact Zns 12 h.b0 P h.so B K N C F gr her lev M O Q D;obtain ⟨E,I,S⟩|⟨E,I⟩:=umh (ucN mix hp) B (by omega);exact Zns 10 P B J ef K N h.bi gr her M O I lev Q D;exact Zns 13 N J V gr E hw her M P K h.pay.pole.1 F h.bi lev D
  obtain ⟨E,I⟩:=uqh (ucN mix hp) B (by omega);exact Zns 9 P K N J F V gr B hw her M h.q.hv.2 h.bi lev D
  obtain ⟨E,I⟩:=uqi (ucN mix hp) B (by omega);exact Zns 8 P K N C F V gr B hw her M h.q.hv.2 h.bi lev D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev P N hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨d,j,o,S,f,U,s,m,x,V,W,l,n,g⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have F:=h.q.hc
  have I:=h.q.hi
  have J:=h.so
  have K:=h.cz
  have O:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain D|D:=h.step P
  specialize eqn D;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 D;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by omega)
  have lh:=(logs rfl D).1 hL;obtain E|E:=nu;exact ZoP 2 hs E J K wx1 O N U V W wx0 lh F C j P lev B;exact ZiD 1 B O f J hk S N K wx1 lh E wx0 P lev F I;obtain E|E:=nu;exact ZoP 4 E hk J K wx3 wx0 wx1 U N I O F C V W P lev B;exact ZiD 2 B O f J hk S N K wx3 wx1 E wx0 P lev F I;obtain E|E:=nu;exact ZoP 3 hs E J K wx3 lmu wx0 O N U V W P lev F C j B;exact ZiD 6 lev B O f J hk S wx3 lmu E wx0 P N K F I
  have lz:=(logs rfl D).2 wx0;exact Zns 14 lev h.q.hs J m hk S h.bi N rv wx2 lz D K F B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:(-3*H)+3*U67<=yT:=ZtV 1 y um67
  have w71:(-2*H)+2*U67<=yW:=ZtV 2 y2 ur67;obtain Q|Q:=nu;exact Zhz 20 hk y71 lmu Q J K U N I h.q.hr O C n D lev j B;exact ZiD 0 O J hk y71 lmu Q n D lev K C m rv N B I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,m,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=high.eq
  have E:=h.q.he.1
  have F:=h.pay.pole.1
  have I:=h.q.hc
  have K:=h.q.hL
  have M:=h.q.hv.1
  have N:=h.cz
  have Q:=h.q.hi
  have R:=high.w2
  have f:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have S:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY D;simp only[Main,ubq,psiSpec] at extra;obtain ⟨B,J,O,d⟩|⟨B,J,O⟩|⟨B,J,O⟩|⟨B,J⟩|⟨B,J,O,d⟩|⟨B,J,O⟩|⟨B,J,O,_⟩|⟨B,J⟩:=one
  have lz:=(logs rfl D).1 J
  obtain ⟨W,V,x,YC⟩:=wcn (extra) B (by omega);exact Zan 15 M h.q.ha B C h.so h.q.hv.2 hw f hg lev
  obtain ⟨W,V,x⟩:=wco (extra) B (by omega);exact Zan 16 M h.q.ha B C hg lev h.so h.q.hv.2 hw f
  have lz:=(logs rfl D).1 J
  obtain ⟨W,V,x⟩:=uqj (extra) B (by omega);exact Zbd 26 h.so s B m la C hw S N O lz hg lev I f M
  obtain ⟨W,V⟩:=uqk (extra) B (by omega);exact Zbd 22 B C la N J K hg lev s S M m F I f E
  have lz:=(logs rfl D).1 J
  obtain ⟨W,V,x,YC⟩:=uql (extra) B (by omega);obtain o|o:=ubS h.q.hp (by omega) (819);exact Zhz 19 B la C o S N d lz F s yn ya I hg lev M f;exact Zbd 25 h.so s B la C d lz D m N f o I S Q E
  obtain ⟨W,V,x⟩:=uqm (extra) B (by omega);exact ZiD 5 lev B K hg C la N O s S M m F I f E
  have lz:=(logs rfl D).1 J
  obtain ⟨W,V,x,_⟩:=uiO (extra) B (by omega);exact Zbd 23 C B R l s h.bi S N O lz m F D lev I E
  obtain ⟨W,V⟩:=ued (extra) B (by omega);obtain ⟨o,n⟩|o:=se D B;simp only at n;obtain ⟨P,U⟩|⟨P,U,g,YA⟩|⟨P,U,g,YA⟩|⟨P,U,g,YA,YB⟩|⟨P,U,g,YA,YB⟩:=h.ubv high;exact ZiD 8 R s B C l N n K D lev h.bi P I S E Q;exact Zhz 21 C P m B R N n K yn ya D lev h.bi S M I E;exact Zbd 27 S C P m g B R U N n K D lev h.bi I Q;exact ZiD 9 P U m B C l N n K D lev h.bi I S E Q;exact ZiD 9 P U m B C l N n K D lev h.bi I S E Q;exact Zbd 24 C o R l s h.bi S N J K m F D lev I E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZiD 3 N la C l s m y K S Q f F E j D lev
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZiD 4 N la C l s m y K S Q f F E cm D lev
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZiD 7 R C la N y K s S M D m F f j E lev
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qmb (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 2048 d C E -> 0<=d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jib z:=by
 have h:=pay ⟨23892072,15928215,-109759397,22541013,34836031,-41449189,-1350607,0,25571068,119353211,0,16742681,-32099744,44766,5181153,0,112549⟩ (0) (0) ⟨by decide,by decide,by decide,qcu⟩
 dsimp only [jib,holds,coords,qtg,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zZ7:EvenRules53 2048 ⟨73185929,73185929,-113936793,32521601,24446921,-56968382,-32555364,8108513,48762479,10,0,-12162764,27937,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  obtain ⟨re,s,l,M,n,av,f,o,ue,R,g,N,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have G:=h.q.hv.1
  have I:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,U,E,j,x,O,ar⟩:=h.noG hz
  obtain J|J|J:=cost
  obtain C|⟨C,L,Q,P,d,W⟩:=h.vCases;obtain ⟨D,F⟩|⟨D,F⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩:=h.ucJ;exact ZaY 2 f C U E J O R D A N B;obtain V|V:=ubS h.q.hp (by decide) (0);exact ZaY 1 h.q.hs D M R J E V A G B;exact Zbz 26 J D M F h.so N A V h.q.he.2 h.b0 B C;exact ZaY 0 O C D F E K J M N A B;exact ZaY 0 O C D F E K J M N A B;exact ZaY 0 O C D F E K J M N A B;exact ZaY 0 O C D F E K J M N A B;exact ZaY 0 O C D F E K J M N A B;exact Zbz 27 R h.pay.pole.1 J h.so h.b0 W B m j A C
  obtain ⟨C,L⟩|⟨C,L⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩:=h.ucJ;exact Zau 25 I o U E J O R C A N lev B;exact Zau 27 J L M N h.limit U lev B m A n s;exact Zau 24 I G C M E J O R N A lev B;exact Zau 24 I G C M E J O R N A lev B;exact Zau 24 I G C M E J O R N A lev B;exact Zau 24 I G C M E J O R N A lev B;exact Zau 24 I G C M E J O R N A lev B;exact Zau 26 h.pay.pole.1 f M R J h.so j A h.b0 lev B h.q.he.2
 ·intro k r e w a H G c b v i p T u h lev hb0 F R hw
  norm_num[ubJ] at lev
  obtain ⟨Q,O,n,j,N,U,o,m,P,E,f,S,x,s⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have M:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain I|I:=ubV hb0 (by omega) (0)
  obtain C|C:=step53 k (1);obtain D|⟨D,W,L,K,V,J⟩:=h.vCases;exact ZbC 4 O I h.so P E F lev A Q h.b0 B D M;exact ZbC 3 E F lev A J K C L M B h.q.hv.2 h.q.hi;exact ZbC 2 E F lev A I h.so h.b0 N M B C h.q.hv.2 h.q.hi;linarith only[lev,M,B,h.q.hi,h.b0,h.so,A,U,E,S,F,R,hw,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  obtain ⟨j,U,V,N,R,K,W,S,f,E,Q,P,I,m⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=high.eq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have F:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨O,la,lb⟩:=h.peak high.toHigh53
  obtain J|⟨J,M,x,s,o,L⟩:=h.vCases
  obtain A|A:=ubV hb0 (by omega) (2);exact ZbC 0 D A h.so I F lev h.q.hv.2 K E h.q.ha B h.b0 J C;linarith only[lev,C,h.q.hi,N,K,E,P,I,F,D,O,J,A];obtain A|A:=ubV hb0 (by omega) (2);exact ZbC 1 D A h.so I F lev B E M L h.q.hv.2 h.q.hi h.b0 C;linarith only[lev,C,h.q.hi,B,E,I,F,D,high.w2,J,M,L,A]
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem LF6067 (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):FAb z:=by
 have h:=pay ⟨73185929,73185929,-113936793,32521601,24446921,-56968382,-32555364,8108513,48762479,10,0,-12162764,27937,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zZ7⟩⟩
 dsimp only [FAb,holds,coords,FFv,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zQD:Rules53 .g 256 ⟨32527387,500,-90196080,20024531,25073634,-12571138,-12502403,0,1777596,71969254,0,10842299,-13174447,4000000002,1255243,0,905954⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,V,um,W,uv,av,l,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.2
  have B:=h.q.hc
  have E:=h.q.he.1
  have F:=h.cz
  have G:=h.q.hr
  have I:=h.bi
  have J:=h.q.hv.1
  have K:=h.q.hL
  have R:=h.pay.pole.1
  have m:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,f,S,kz,g,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,D,YA,O⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain N|⟨N,x,YE,YD,YC,YB⟩:=h.vCases;obtain ⟨Q,M⟩|⟨Q,M⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩:=h.ucJ;exact ZgX 27 C m D O B f E Q I A J V F;obtain n|n:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain j|j:=step53 i (0);exact ZcP 0 S d O B D G W V h.q.hK I j N F;obtain s|s:=step53 k (-1);exact ZcP 3 O B D R l o m C A G J s F;exact ZcP 2 O B D C G W V o I s A j F;obtain j|j:=step53 k (-1);exact ZcP 4 O B D W V o m C A G j J F;exact ZeT 15 h.limit S n ya d C I D O B W V j N F
  exact Zbl 7 P C M m D O B I o A W V N F;exact Zbl 7 P C M m D O B I o A W V N F;exact Zbl 7 P C M m D O B I o A W V N F;exact Zbl 7 P C M m D O B I o A W V N F;exact Zbl 7 P C M m D O B I o A W V N F;exact ZcP 1 E f C O B D R V I kz A N F;obtain N|⟨N,x⟩|N:=h.noGPay;exact Zae 9 E C N az m hz.hw h.b0 A J;exact ZcP 7 hz.hw f C S A I D B K G E N F;obtain ⟨Q,M⟩|⟨Q,M⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩:=h.ucJ;exact ZcP 7 hz.hw f C S A I D B K G E Q F;exact Zbl 9 E C M f h.limit D B K W I A uv V F
  exact ZcP 5 D B K C I S A J G W V E F;exact ZcP 5 D B K C I S A J G W V E F;exact ZcP 5 D B K C I S A J G W V E F;exact ZcP 5 D B K C I S A J G W V E F;obtain n|n:=step53 a (0);exact Zbl 8 h.q.hi I D B K C d W P G av n V F;exact ZcP 5 D B K C I S A J G W V E F;obtain N|⟨N,x⟩|N:=h.noGPay;exact Zae 14 E C N az m hz.hw h.b0 A J;exact ZcP 9 hz.hw f C S A I D B K G E N F;exact ZcP 8 hz.hw f C S A I D B K G E R F;exact ZcP 10 hz.hw f C I S o D B K G R E F;exact ZcP 6 l D C o g kz A I B K W R F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,W,m,S,R,U,f,j,n,P,Q,x,K,s⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hL
  have I:=h.q.he.1
  have N:=h.cz
  have O:=h.bi
  have V:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩:=cost
  obtain E|E:=hf;exact Zja 23 C D h.so K A f W E J V M O h.b0 N;exact ZnT 8 B C h.so E D K U O J h.q.hv.1 A P Q M I N;obtain E|E:=hf;exact Zja 20 B h.so D C O E J h.q.hi K S A I M N;exact ZdE 26 B h.so E C D K U O J h.q.hv.1 A P Q M I N;exact Zki 0 B F h.so D K S A J I O gr M h.q.hi N;exact Zja 26 F D K B gr hw her A R J V O h.b0 N;exact Zja 25 C D K B gr hw her A R J V O h.b0 N
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S P hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,d,f,x,U,g,n,l,V,W,ay,o,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have E:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.bi
  have R:=h.q.hv.1
  have j:=h.q.hr
  have m:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=j;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step S
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,I⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q⟩:=eqn;obtain C|C:=nu;exact Zrw 21 C hs J I E hL U D N P R A V W S B K;exact ZlP 3 J hs C N P m hL I E f A B D S K;obtain C|C:=nu;exact Zrw 22 C hs J O E I U D N P R A V W S B K;exact ZlP 4 J hs C N P m I O E f A B D S K;obtain C|C:=nu;exact Zrw 23 C hs J O E I U D N P R A V W S B K;exact ZlP 5 J hs C N P m I O E f A B D S K;obtain C|C:=nu;exact ZnT 0 hk lmu C J Q E U s N P rv F j A B K
  exact Zja 24 J hs D Q E A n P B N m j F K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zrw 20 D hs J y lmu hL o U N P R A V W F B K;exact ZlP 6 J hs lmu y o D n N P rv j F A B K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,j,uv,l,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.he.1
  have I:=h.q.hv.1
  have M:=h.cz
  have N:=h.q.hL
  have O:=h.bi
  have R:=h.q.hi
  have U:=h.so
  have V:=high.w2
  have YB:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩:=h.bucket s
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,J,K,m⟩|⟨C,J,K⟩|⟨C,J,K⟩|⟨C,J⟩|⟨C,J,K,m⟩|⟨C,J,K⟩|⟨C,J,K,_⟩|⟨C,J⟩:=one;exact Zaa 9 I h.q.ha C A U YB hw h.b0 s;exact Zaa 16 I h.q.ha C A U YB hw h.b0 s;exact ZlP 2 U C l la A hw f J K D B h.b0 s I M;obtain P|P:=ubS h.q.hp (by decide) (115);exact ZnT 3 U la C f A P N J D l B yn ya I s M;exact Zja 21 C U N J D j B O F P f E R M;obtain P|P:=ubS h.q.hp (by decide) (102);exact ZnT 4 U la C f A P J m D l B yn ya I s M
  obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZnT 6 m D J j B C O A S ay f P E R F M;exact ZdE 27 C U A J m D O f I j B S ya s E M;obtain P|P:=ubS h.q.hp (by decide) (89);exact ZnT 5 U la C f A P N K D l B yn ya I s M;obtain ⟨S,W⟩|S|⟨S,W,o,x⟩|⟨S,W,o,x⟩:=h.ueM high;exact Zoa 23 C l A U K D N F f O h.b0 S P E M;exact ZlP 10 K D N j B C O A S f P E R F M;obtain Q|Q:=ubS h.q.hp (by decide) (90);exact Zoa 22 C U O A Q f K D N j d I W s M
  obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZnT 7 K D N C j d O A YC ay f Q E R F M;exact Zja 22 C U N K D j d O F Q f E R M;exact Zoa 27 A o C U O K D N j d h.b0 h.q.he.2 I s M;obtain P|⟨P,YA,YH,YG,YF,YE⟩:=h.vCases;obtain ⟨S,W⟩|⟨S,W,o,x⟩|⟨S,W,o,x⟩|⟨S,W,o,x,YD⟩|⟨S,W,o,x,YD⟩:=h.ubv high;exact ZlP 11 V l C A g J K D S O f E F P M;obtain Q|Q:=ubS h.q.hp (by decide) (85);exact ZnT 1 A C O V Q f K D yn ya J j d F I M;exact ZlP 8 R A C W O K D J j d Q F E P M
  obtain Q|Q:=ubS h.q.hp (by decide) (85);exact ZnT 2 g C O W Q A J K D j d yn ya F P M;exact Zja 27 K D J C high.w5 j d O Q W R F P M;obtain Q|Q:=ubS h.q.hp (by decide) (85);exact Zak 24 I A W g Q f YB s;exact ZlP 9 J K D C j d A g Q O f F E P M;obtain Q|Q:=ubS h.q.hp (by decide) (85);exact Zak 24 I A W g Q f YB s;exact ZlP 9 J K D C j d A g Q O f F E P M;exact Zoa 24 A C V K D J YA B YE O f R F P M;obtain ⟨P,YA⟩|P:=se F C;simp only at YA;exact ZlP 0 g C A V YA D N O f R j B E F M
  exact ZlP 1 g P A V J D N O f R j B E F M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zoa 25 A g l la U V O f N y n F B E M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zoa 26 A g l la U V O f N y cm F B E M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlP 7 la l U A V F N y n B O f I E M
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zJM (z:wb9) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):qcF z:=by
 have h:=pay ⟨32527387,500,-90196080,20024531,25073634,-12571138,-12502403,0,1777596,71969254,0,10842299,-13174447,4000000002,1255243,0,905954⟩ ⟨by decide,by decide,by decide,zQD⟩
 dsimp only [qcF,holds,coords,qcL,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qb2:JRulesB72 .z .skip 2048 ⟨32083660,21389273,-114929883,28749076,32901097,-61650032,-3334131,0,22621015,133802424,0,14783452,-32696440,4000000002,4686662,692000,277843⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨d,n,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hc
  have F:=h.cz
  have K:=h.q.hv.2
  have M:=h.bi
  have P:=h.q.hv.1
  have Q:=h.q.he.2
  have R:=h.pay.pole.1
  have V:=h.q.hX
  have W:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,U,N,g,x,l,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,C,J,I⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩:=cost
  obtain E|⟨E,s,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨G,O⟩|⟨G,O⟩|⟨G,O,S,j⟩|⟨G,O,S,j⟩|⟨G,O,S,j⟩|⟨G,O,S,j⟩|⟨G,O,S,j⟩:=h.ucJ;exact Znk 25 h.so M B N f U I J C P G D n F;obtain o|o:=step53 i (0);exact ZmT 0 h.q.hK G m B N d I J C M o D E F;exact Znk 27 h.q.hK G h.so B m I J C f K D h.q.hr o F;exact Zgp 13 B G m O S N I J C M f D Q E F;exact Zgp 13 B G m O S N I J C M f D Q E F;exact Zgp 13 B G m O S N I J C M f D Q E F;exact Zgp 13 B G m O S N I J C M f D Q E F;exact Zgp 13 B G m O S N I J C M f D Q E F
  exact Znk 26 I J B C M R D U f g h.q.hi n E F;obtain E|⟨E,s⟩|E:=h.noGPay;exact Zan 27 lev h.q.he.1 E l B h.so hz.hw h.b0 K P;exact Zgp 14 h.q.hr B M N K U d C V W lev n E D F;exact Zgp 18 hz.hw B M N f U C V W lev h.q.he.1 R D n F;obtain E|⟨E,s⟩|E:=h.noGPay;exact Zan 26 lev h.q.he.1 E l B h.so hz.hw h.b0 K P;exact Zgp 17 hz.hw B N U C V W lev M K E D P n F;exact Zgp 16 hz.hw B N U C V W lev M K R D P n F;exact Zgp 19 hz.hw B N U C V W lev M K R D P n F;exact Zgp 15 uk m C V W B lev x g f Q M h.q.hi D F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 N K hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨o,W,R,M,Q,j,f,m,n,U,V,x,S,s⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hX
  have F:=h.q.hL
  have O:=h.cz
  have P:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,I⟩|⟨B,C,I⟩|⟨B,C⟩:=cost
  obtain J|J:=hf;exact Zsk 4 h.so C E f W F h.bi h.pay.pole.1 P J N lev K h.q.he.2 D O;exact ZhZ 9 j B M C h.so J E F h.b0 N lev K D P h.q.he.1 U V O;exact Zsk 8 lev h.b0 R h.so B M C E F her gr K h.q.he.1 P D O;exact Zsk 10 R B I ef M E K her gr N F lev h.bi P D O;exact Zsk 7 Q M I E F B h.bi S gr hw her K h.q.hv.2 lev D O;exact Zsk 6 Q M C E F B h.bi S gr hw her K h.q.hv.2 lev D O
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev R Q hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨l,f,n,m,d,j,g,o,x,V,W,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.he.1
  have J:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have S:=h.q.hi
  have U:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step R
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,I⟩|⟨C,I,P,O⟩|⟨C,I,P,O⟩|⟨C,I,P⟩:=eqn
  have lh:=(logs rfl F).1 hL;obtain E|E:=nu;exact Zqq 23 E hk K I xmu U Q j V W C lh B R lev J f D N;exact Zic 2 D U n K hk m Q I xmu lh E C R lev J S N;obtain E|E:=nu;exact Zqq 21 E hk K O P U Q j V W C I B R lev J f D N;exact Zic 3 D U n K hk m Q O P I E C R lev J S N;obtain E|E:=nu;exact Zqq 22 E hk K O xmu lmu C U Q j V W B R lev J f D N;exact Zic 4 lev D U n K hk m O xmu lmu E C R Q J S N
  have lz:=(logs rfl F).2 C;exact Zsk 9 lev h.q.hs K hk P I lz F o rv Q h.bi B J S N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact Zqq 20 hs C K y xmu lmu hL U Q j V W B f s D F lev N;exact Zic 5 h.q.hs K o hk y xmu lmu C x Q s F lev h.bi B S N
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,g,um,s,uv,j,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.pay.pole.1
  have E:=h.q.he.1
  have K:=h.q.hc
  have M:=h.q.hX
  have O:=h.cz
  have P:=high.w2
  have R:=h.q.hL
  have U:=h.q.hv.1
  have V:=h.so
  have W:=h.b0
  have l:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have S:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,f⟩|⟨F,f⟩|⟨F,f⟩:=h.bucket n
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,I,J,o⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩|⟨D,I,J,o⟩|⟨D,I,J⟩|⟨D,I,J,_⟩|⟨D,I⟩:=one
  have lz:=(logs rfl F).1 I;exact Zan 15 U h.q.ha D B V h.q.hv.2 hw W n lev;exact Zay 2 lev h.q.ha B n D V hw W h.q.hv.2 U
  have lz:=(logs rfl F).1 I;exact ZhZ 10 hw D V B S J M lz j n lev C yn ya K W U O;exact ZhZ 6 D V B I M R n lev W S j yn ya C K g E O
  have lz:=(logs rfl F).1 I;exact ZhZ 7 D V B o J W S j yn ya lz n lev C K g E O;obtain N|N:=ubS h.q.hp (by omega) (716);exact ZhZ 8 j D s V S B N J I R n lev W K U yn ya O;exact ZhZ 11 lev D R n B V J I W S j yn ya C K g E O
  have lz:=(logs rfl F).1 I;obtain ⟨N,Q⟩|⟨N,Q,d,x⟩|⟨N,Q,d,x⟩|⟨N,Q,d,x,YA⟩|⟨N,Q,d,x,YA⟩:=h.ubv high;exact Zic 9 P j D B m J M lz l F lev S E N K h.q.hi O;exact Zic 1 B N s Q D P J M lz F lev l S U K E O;exact Zsk 5 S high.w5 N s D P Q J M lz F lev l K h.q.hi O;exact Zic 10 N Q s D B m J M lz F lev l K S E h.q.hi O;exact Zic 10 N Q s D B m J M lz F lev l K S E h.q.hi O;obtain ⟨N,Q⟩|N:=se F D;simp only at Q;exact Zks 27 B D P m j l S Q M s C R F lev K E O;exact Zic 0 B N P m j l S I M s C R F lev K E O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zic 6 P V B m j S y M R W C g f F lev E O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zic 7 P V B m j S y M R W C g cm F lev E O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zic 8 P V B m j S y M R W F C g f E lev O
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qCR (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 2048 d C E -> 0<=d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jlT z:=by
 have h:=pay ⟨32083660,21389273,-114929883,28749076,32901097,-61650032,-3334131,0,22621015,133802424,0,14783452,-32696440,4000000002,4686662,692000,277843⟩ (0) (0) ⟨by decide,by decide,by decide,qb2⟩
 dsimp only [jlT,holds,coords,qJb,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qnL:JRulesB72 .z .psi 256 ⟨172902845,159375500,-249999980,54369441,70630674,-124999975,-5732136,0,64471170,212979704,0,32449238,-67518421,4000000002,10154886,763377,477677⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hi
  have C:=h.q.hc
  have F:=h.q.hL
  have G:=h.q.hX
  have I:=h.cz
  have J:=h.q.he.1
  have K:=h.bi
  have U:=h.pay.pole.1
  have m:=h.q.he.2
  have YB:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,W,P,kz,g,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨E,D,R,Q⟩|⟨E,D⟩|⟨E,D⟩|⟨E,D⟩|⟨E,D⟩:=cost
  obtain ⟨S,j,YA,YD⟩|⟨S,j,YA,YD,YG⟩:=uqn (mix) E (by decide);obtain M|⟨M,f,o,l,YF,YE⟩:=h.vCases;obtain ⟨N,O⟩|⟨N,O⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩:=h.ucJ;exact Zcx 10 h.q.hs g ue P E Q R D K B N C M I;obtain YC|YC:=ubS h.q.hp (by decide) (0);exact Zcx 11 h.q.hs N n E P re Q R K D C B M I;exact Zjr 24 E N YB n Q R h.b0 D C YC m B M I;exact ZbY 15 N V n O E P Q R K D C m B M I;exact ZbY 15 N V n O E P Q R K D C m B M I;exact ZbY 15 N V n O E P Q R K D C m B M I
  exact ZbY 15 N V n O E P Q R K D C m B M I;exact ZbY 15 N V n O E P Q R K D C m B M I;exact Zcx 8 Q R E K D U C W s d kz M B I;exact Zjr 25 YB ue W P E Q R K D U C s B YD;obtain ⟨S,j⟩|⟨S,j,YA⟩:=uhz (mix) E (by decide);obtain M|⟨M,f⟩|M:=h.noGPay;exact Zae 9 J E M az YB hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Zcx 5 J hz.hw E P W D G F K M C s B I;obtain ⟨N,O⟩|⟨N,O⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩:=h.ucJ;exact Zcx 2 J h.q.hr E P W D G F K N C s B I
  exact ZbY 13 E O D G F K n C h.limit W d uv B s I;exact Zcx 1 J E P W h.q.hv.1 D G F K n C B s I;exact Zcx 3 J h.q.hr E P W D G F K n C B s I;exact Zcx 3 J h.q.hr E P W D G F K n C B s I;exact Zcx 0 ue E P W J D G F K n C B s I;exact Zcx 0 ue E P W J D G F K n C B s I;exact Zcx 4 J hz.hw E P W D G F K U C s B j
  obtain ⟨S,j⟩:=ugc (mix) E (by decide);exact Zcx 6 J hz.hw E P W D G F K U C s B I
  obtain ⟨S,j⟩:=ugT (mix) E (by decide);exact Zcx 7 J hz.hw E P W D G F K U C s B I;obtain ⟨S,j,YA⟩|⟨S,j,YA⟩|⟨S,j⟩:=uqo (mix) E (by decide);exact Zjr 26 uv n D j E g kz d h.q.hv.2 F K C B I;exact Zjr 27 uv n D G E g kz d h.q.hv.2 F K C B j;obtain ⟨M,f⟩|⟨M,f⟩|⟨M,f,o,l⟩|⟨M,f,o,l⟩|⟨M,f,o,l⟩|⟨M,f,o,l⟩|⟨M,f,o,l⟩:=h.ucJ;exact Zcx 12 uk D S g kz uv d G F K M C B I;exact Zcx 9 D G S g kz d uv n s F K C B I;exact ZbY 14 S D o f YB G h.b0 F n C d uv s B I;exact ZbY 14 S D o f YB G h.b0 F n C d uv s B I
  exact ZbY 14 S D o f YB G h.b0 F n C d uv s B I;exact ZbY 14 S D o f YB G h.b0 F n C d uv s B I;exact ZbY 14 S D o f YB G h.b0 F n C d uv s B I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 S M hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,V,W,R,Q,f,o,n,s,j,m,g,N,d⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hX
  have I:=h.q.hL
  have O:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside S hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩:=cost
  obtain ⟨F,J⟩|⟨F,J,U⟩:=ulh (ucN mix hp) B (by decide);obtain P|P:=hf;exact ZlK 25 h.so Q C R E I h.bi h.q.hK N P S M h.q.he.2 D O;exact ZlX 9 B C h.so P E I h.b0 f M h.q.he.1 h.pay.pole.1 V N S D O;exact ZlK 26 Q S F C h.so R N gr her M E h.b0 I D O
  obtain ⟨F,J,U⟩:=uet (ucN mix hp) B (by decide);exact Ztj 4 W S B h.so R N gr her M C E h.b0 I D O;obtain ⟨F,J,U⟩|⟨F,J⟩:=umh (ucN mix hp) B (by decide);exact Ztj 1 Q ef B K h.so R N gr her M E h.b0 J D O;exact Ztj 2 K E N gr I h.bi F h.pay.pole.1 hw her M Q V D O
  obtain ⟨F,J⟩:=uqh (ucN mix hp) B (by decide);exact Ztj 0 Q R K E N gr I h.bi B hw her M h.q.hv.2 D O
  obtain ⟨F,J⟩:=uqi (ucN mix hp) B (by decide);exact ZlK 27 Q R C E N gr I h.bi B hw her M h.q.hv.2 D O
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev P O hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,U,s,S,W,V,x,f,d,n,o,ay,j,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hi
  have E:=h.q.he.1
  have F:=h.pay.pole.1
  have I:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.b0
  have m:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain C|C:=h.step P
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 C;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide)
  have lh:=(logs rfl C).1 hL;obtain D|D:=nu;exact Ztk 13 D hk J hX wx1 wx0 lh N V O E F P I U B K;exact ZlX 1 W hk J S wx1 hX N lh I D wx0 O m P B K;obtain D|D:=nu;exact Ztk 14 D hk J wx2 wx3 wx0 wx1 N V O E F P I U B K;exact ZlX 2 W hk J S wx3 wx2 N wx1 I D wx0 O m P B K;obtain D|D:=nu;exact Ztk 15 D hk J wx2 wx3 wx0 wx1 N V O E F P I U B K;exact ZlX 3 W hk J S wx3 wx2 N wx1 I D wx0 O m P B K
  have lz:=(logs rfl C).2 wx0;exact Ztj 3 h.q.hs J f hk S rv wx1 wx2 N lz I E C B K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain Q|Q:=nu;exact Ztk 9 y71 xmu lmu Q J hs rv N F V O E j B U C K;exact ZlX 8 f hk J S y71 xmu N lmu Q rv O E j C B K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have E:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hc
  have J:=h.q.hL
  have M:=h.q.he.1
  have O:=h.cz
  have Q:=h.q.hX
  have R:=high.w2
  have V:=h.so
  have W:=h.b0
  have f:=h.q.hv.1
  have x:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,g⟩|⟨D,g⟩|⟨D,g⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY D;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,K,P,d⟩|⟨C,K,P⟩|⟨C,K,P⟩|⟨C,K⟩|⟨C,K,P,d⟩|⟨C,K,P⟩|⟨C,K,P,_⟩|⟨C,K⟩:=one
  have lz:=(logs rfl D).1 K
  obtain ⟨o,n,YB,YE⟩:=wcn (extra) C (by decide);exact Zaa 9 f h.q.ha C B V h.q.hv.2 hw W hg
  obtain ⟨o,n,YB⟩:=wco (extra) C (by decide);exact Zaa 16 f h.q.ha C B V h.q.hv.2 hw W hg
  have lz:=(logs rfl D).1 K
  obtain ⟨o,n,YB⟩:=uqj (extra) C (by decide);exact ZlX 4 hw m V C B P Q lz E I W s hg f un O
  obtain ⟨o,n⟩:=uqk (extra) C (by decide);exact Zox 21 C V B Q K J W s m M E hg I un F O
  have lz:=(logs rfl D).1 K
  obtain ⟨o,n,YB,YE⟩:=uql (extra) C (by decide);obtain U|U:=ubS h.q.hp (by decide) (102);exact ZlX 5 la V C B U d P lz E I W s f un hg O;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztk 12 s ut d P lz x C B m U M I N ay D F O;exact Ztk 10 s C ut V B U m d P W N ya lz I D F O
  obtain ⟨o,n,YB⟩:=uqm (extra) C (by decide);obtain U|U:=ubS h.q.hp (by decide) (89);exact ZlX 6 la V C B U P K J E I W s f un hg O;obtain ⟨N,S⟩|N|⟨N,S,j,l⟩|⟨N,S,j,l⟩:=h.ueM high;exact Zox 23 C s B V P K J U m M W D N I F O;exact ZlX 0 s ut P K J x C B m U M I N D F O;exact Zox 22 C V B K P J W m uv ut un hg S I F O;exact Zox 26 B N ut j C V P K J I F f W h.q.he.2 hg O
  have lz:=(logs rfl D).1 K
  obtain ⟨o,n,YB,_⟩:=uiO (extra) C (by decide);exact ZlX 7 P Q C R lm s ut E m x lz I D M F O
  obtain ⟨o,n⟩:=ued (extra) C (by decide);obtain ⟨U,YA⟩|U:=se D C;simp only at YA;obtain ⟨N,S⟩|⟨N,S,j,l⟩|⟨N,S,j,l⟩|⟨N,S,j,l,YC⟩|⟨N,S,j,l,YC⟩:=h.ubv high;exact Zox 24 B C R lm s uv m YA Q J x N I D F O;exact Ztk 8 B N ut C R YA Q yn ya m J x I D M F O;exact Zox 27 m B N ut j C R S YA Q J x I D F O;exact ZlX 13 N S j ut C B lm m YA Q J x I D F O;exact ZlX 13 N S j ut C B lm m YA Q J x I D F O;obtain N|⟨N,S,j,l,YC,YD⟩:=h.vCases;exact Ztk 11 s ut K Q U R lm yn ya J N x I M D F O
  exact Zox 25 B U R K Q S J x E I D YD m N F O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZlX 10 R V B y Q J W E s m M un g F D O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZlX 11 R V B y Q J W E s m M un cm F D O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZlX 12 R V B y Q D J W E s m M un g F O
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qzZ (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jnP z:=by
 have h:=pay ⟨172902845,159375500,-249999980,54369441,70630674,-124999975,-5732136,0,64471170,212979704,0,32449238,-67518421,4000000002,10154886,763377,477677⟩ (0) (0) ⟨by decide,by decide,by decide,qnL⟩
 dsimp only [jnP,holds,coords,qJF,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem quK:uAos .skip 128 ⟨780141555,554246600,-645357827,250108235,289752644,-177537431,-155832517,-19822190,173254732,72570744,0,86782225,-156802602,37012467,25359722,0,0⟩ 0 18506232:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,W,um,f,uv,av,s,j,ue,yn,R,ay,cm,rb⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.q.hc
  have D:=h.cz
  have E:=h.q.hi
  have I:=h.limit
  have K:=h.q.he.1
  have M:=h.bi
  have N:=h.q.hL
  have o:=h.q.hr
  have l:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,Q,P,x,n,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  obtain ⟨A,J,g,d⟩|⟨A,J⟩|⟨A,J⟩|⟨A,J⟩|⟨A,J⟩:=cost
  ·have O:0<=yJ+2*z:=by clear*-jet A h;have:=h.cz;omega
   obtain G|⟨G,V,YH,YG,YF,YE⟩:=h.vCases
   ·obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
    ·exact ZdC 7 D A O F h.q.hs Q o J B C M E W G
    ·obtain S|S:=ubS h.q.hp (by decide) (0)
     ·exact ZdC 0 h.so D O Q M A P I S J B C l F R
     ·exact ZdC 9 D s A O f h.so I R J S K M G C E
   ·obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
    ·exact ZdC 8 D O F J B A Q m C M x E W G
    ·exact Zac 3 R F V
  ·have O:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain G|⟨G,V⟩|G:=h.noGPay
   ·exact Zae 8 K A G az h.so hz.hw h.b0 h.q.hv.2 l
   ·exact ZdC 3 N I R O j A P hz.hw o D G M E C K
   ·obtain F|⟨F,U,YD,YC,YB,YA⟩:=h.vCases
    ·exact ZbV 27 Q I A P hz.hw N R O D B M E W C F
    ·exact ZdC 2 N R O U D B A P Q C M E W K F
  ·have O:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact ZdC 4 N I R O j A P hz.hw o D B M E C K
  ·have O:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact ZdC 5 N I R O j A P hz.hw o D B M E C K
  ·have O:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain G|G:=ubS h.q.hp (by decide) (15)
   ·exact Zai 1 l A n m G
   ·obtain F|⟨F,U⟩:=h.neg hz
    ·exact ZdC 6 B s A f h.so x I G N R O D C M E
    ·exact ZdC 1 uv G f I A m U N R O D C M F E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 F P hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,S,U,M,K,n,V,R,W,Q,J,m,N,j⟩:=h.basics
  have C:=h.limit
  have D:=h.q.hi
  have E:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  have I:-256<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,O⟩|⟨A,B,O⟩|⟨A,B⟩:=cost
  exact Znf 0 K A M h.so E C J P her gr I h.cz N F h.bi D;exact Ztm 25 K A M h.so E C J P her gr I h.cz N F h.bi D;exact Znf 3 K ef A M h.so C P her N F E J I h.cz h.bi D;exact Ztm 26 K M C A hw her h.q.he.2 N F E J I h.cz h.bi h.q.hv.2 D;exact Ztm 27 K M C A hw her h.q.he.2 N F E J I h.cz h.bi h.q.hv.2 D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,l,um,m,j,f,uk,ur,s,yn,S,ay,d,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.he.2
  have E:=h.q.hi
  have J:=h.q.hc
  have O:=h.so
  have P:=h.cz
  have Q:=h.bi
  have R:=h.limit
  have U:=h.q.hv.1
  have o:=h.q.ha
  have g:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step V
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 I;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨B,K⟩,N⟩|⟨⟨B,K,W,n⟩,N⟩|⟨⟨B,K,W,n⟩,N⟩|⟨⟨B,K,W⟩,N⟩:=wms eqn lo eqn3 ud (by decide);obtain F|F:=nu;exact Zry 0 F hs O S hL N P A f B C Q J E U o V;exact Zsh 25 j m O hs R S hL N P C g Q F E B J V;obtain F|F:=nu;exact Zry 1 F hs O S K N P A f B C Q J E U o V;exact Zsh 26 j m O hs R S K N P C g Q F E B J V;obtain F|F:=nu;exact Zry 2 F hs O S K N P A f B C Q J E U o V;exact Zsh 27 j m O hs R S K N P C g Q F E B J V
  exact Znf 4 hs R O s rv S B N P A uk Q E l J I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have N:=rest3 (by omega);norm_num[urn,urj] at N;obtain B|B:=nu;exact Zsh 24 hk lmu B O x C S N P f U o Q A d E I;exact Zry 3 h.q.hs hk O s x R lmu B rv S N P A Q E d I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,m,uk,ur,ue,yn,U,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have F:=h.q.hi
  have I:=h.cz
  have J:=h.q.he.1
  have N:=h.q.hv.1
  have P:=h.bi
  have Q:=high.w2
  have R:=h.q.hL
  have S:=h.so
  have o:=h.pay.pole.1
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have d:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩:=h.bucket n
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm D
   simp only[Main,urn,urj] at jm
   obtain ⟨B,E,f,YC⟩|⟨B,E,f⟩|⟨B,E,f⟩|⟨B,E⟩|⟨B,E,f,YC⟩|⟨B,E,f⟩|⟨B,E,f,_⟩|⟨B,E⟩:=one
   ·have O:-256<=yJ:=by clear*-jm B;omega
    exact Zaa 8 N h.q.ha B A S x hw h.b0 n
   ·have O:-256<=yJ:=by clear*-jm B;omega
    exact Zaa 15 N h.q.ha B A S x hw h.b0 n
   ·have O:-256<=yJ:=by clear*-jm B;omega
    exact Ztm 23 m d V la S B A hw U O I E C h.b0 N n
   ·have O:-256<=yJ:=by clear*-jm B;omega
    exact Ztm 19 m B A la S V R U O J I F h.b0 C N n
   ·have O:-128<=yJ:=by clear*-jm B;omega
    obtain K|K:=ubS h.q.hp (by decide) (51)
    ·obtain M|M:=step53 i (0)
     ·exact Ztm 14 S m B V la A K U E O I M C N h.b0 n
     ·exact Ztm 24 m la V S B A U E O I h.q.he.2 h.q.ha C N n M
    ·exact Ztm 20 m B V A S U E O d K J I P D C F
   ·have O:128<=yJ:=by clear*-jm B;omega
    obtain K|K:=ubS h.q.hp (by decide) (44)
    ·exact Ztm 15 S m la B A U O R K h.q.he.2 I o C h.b0 N n
    ·obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Ztm 22 m A B M V S O R I d K J C P D F
     ·exact Ztm 21 m B V K A S R O N I n P M U C F
   ·have O:-256<=yJ:=by clear*-jm B;omega
    obtain K|⟨K,YB,YH,YG,YF,YE⟩:=h.vCases
    ·obtain ⟨M,W⟩|⟨M,W,YA,l⟩|⟨M,W,YA,l⟩|⟨M,W,YA,l,YD⟩|⟨M,W,YA,l,YD⟩:=h.ubv high
     ·exact Znf 5 Q m B A s U O J I E M C P F D K
     ·exact Znf 6 M W V B s A Q U O I E C P F D K
     ·exact Znf 8 M V U E O B A s W h.q.ha I P F C D K
     ·obtain g|g:=ubS h.q.hp (by decide) (43)
      ·exact Znf 9 M W V B A s g P d U E O I C D K
      ·exact Znf 7 M V U A E O I B high.w5 C P F g J D K
     ·exact Znf 10 M W V B A s U O I E P d C J D K
    ·exact Ztm 13 A B Q U O I E o C h.q.he.2 YB YE P F D K
   ·have O:-256<=yJ:=by clear*-jm B;omega
    obtain ⟨K,YB⟩|K:=se D B
    ·simp only at YB
     exact Znf 1 uv high.w5 V A B Q d U O R x I C P F D
    ·exact Znf 2 uv high.w5 V A K Q d U O R x I C P F D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   exact Ztm 16 S m la Q A s V P J U O R I F j D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   exact Ztm 17 S m la Q A s V P J U O R I F cm D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   exact Ztm 18 S la Q m s J cm V U O R P I o F j
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem wzJ (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 128 d C E -> 0<=T0 128 z d+C*z.mix+E*J):jgx z:=by
 have h:=pay ⟨780141555,554246600,-645357827,250108235,289752644,-177537431,-155832517,-19822190,173254732,72570744,0,86782225,-156802602,37012467,25359722,0,0⟩ (0) (18506232) ⟨by decide,by decide,by decide,quK⟩
 dsimp only [jgx,holds,coords,zQf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (18506232:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qwI:JRulesB72 .e .psi 512 ⟨100000500,97895237,-110504531,19951326,57241771,-77192957,-14337762,0,4000000010,174482899,1409826,21451974,-31558324,4000000002,3054433,0,1708873⟩ 0 990211:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.q.hi
  have F:=h.q.hL
  have G:=h.q.hv.1
  have I:=h.cz
  have J:=h.bi
  have K:=h.q.he.1
  have M:=h.limit
  have N:=h.pay.pos
  have P:=h.pay.pole.1
  have R:=h.q.he.2
  have s:=h.q.hv.2
  have d:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,U,Q,kz,YG,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨C,E,YK,n⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩:=cost
  ·have S:0<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,l,YF,YI⟩|⟨YB,l,YF,YI,YV⟩:=uqn (mix) C (by decide)
   ·obtain j|⟨j,YE,YU,YT,YS,YR⟩:=h.vCases
    ·obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·obtain ⟨O,W⟩|⟨O,W⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩:=h.ucJ
      ·exact Zqb 19 h.q.hs U C Q re G S N n J E O A D B I
      ·exact Zqb 20 h.q.hs O x C Q re S N n J E A D j B I
      ·exact Zgj 6 O o x C W S N n J E A f ay R D j B I
      ·exact Zgj 6 O o x C W S N n J E A f ay R D j B I
      ·exact Zgj 6 O o x C W S N n J E A f ay R D j B I
      ·exact Zgj 7 O o x m C W S n J E A f ay ez j D B I
      ·exact Zgj 3 C O x m o W S n J E A f ay R D j B I
     ·obtain O|O:=step53 e (0)
      ·exact Zgj 5 uk C h.so x S N n E h.b0 A M D f ya j O B I
      ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
       ·exact Zqb 9 O C Q U S N n J E P A D G un B I
       ·exact Zgj 4 U x C Q ez G S N n J E M V ya A D B I
    ·obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zqb 17 S N n J E C P A U un ez kz D j B I
     ·exact Zac 3 ya f YE
   ·exact Zqb 10 h.so C Q U S N n J E P A D G un B YI
  ·have S:-1024<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,l⟩|⟨YB,l,YF⟩:=uhz (mix) C (by decide)
   ·obtain j|⟨j,YE⟩|j:=h.noGPay
    ·exact Zae 10 K C j az h.so hz.hw h.b0 s G
    ·exact Zqc 3 s ez YE h.pay.floor J az U C Q hz.hw re S E F A B I
    ·obtain f|f:=step53 p (3769)
     ·obtain ⟨O,W⟩|⟨O,W⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩:=h.ucJ
      ·exact Zqc 5 s ez W j J az U C Q hz.hw re E S F A B I
      ·exact Zqc 1 C j O x W M S J E F f A ez G K B I
      ·exact Zqc 23 O x S m E F C Q K J M D d G A B I
      ·exact Zqc 12 S m E F J C M Q U R G D x A un B I
      ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact Zqc 17 h.q.ha m J C o Q ue re G S E F x un A B I
       ·exact Zgj 8 O o x m C Q J D S E F R V ya A G B I
      ·obtain V|V|V|⟨V,YH⟩|V|V|V:=h.zero67
       ·exact yk 8 O V
       ·exact gk 0 W V
       ·exact Zqc 21 O x S V E F J M C Q D d G A K B I
       ·exact Zqc 9 S YH C Q U G E F J M D x un d A B I
       ·exact Zqc 19 m V S C Q U E F J x un K D d A B I
       ·exact Zqc 13 V S C Q U K E F J M D x un d A B I
       ·exact Zqc 15 V S E F J M C Q D U K x A G un B I
      ·obtain V|⟨V,YH,YO,YN,YM,YL⟩:=h.vCases
       ·obtain g|g|g|⟨g,YJ⟩|g|g|g:=h.zero67
        ·exact yk 8 O g
        ·exact gk 0 W g
        ·exact Zqc 22 O x S g E F J M C Q D re G A K B I
        ·exact Zqc 10 S YJ E F J M C Q ue D x un V d A B I
        ·exact Zqc 25 O m g x C Q G S F J E K D A d B I
        ·exact Zqc 14 g S E F J M C Q ue D x un V d A B I
        ·exact Zqc 24 O x g C Q re S E F J M V D d A B I
       ·exact Zqc 11 S m E F J C o P A U K YH D un V B I
     ·obtain O|⟨O,W,o,m,YQ,YP⟩:=h.vCases
      ·exact Zqb 18 ur C U Q re G S E f F J P A D B I
      ·exact Zqb 14 K C Q U S E f F J P A D un O B I
   ·exact Zqb 15 K rb C Q U x P S E F J A s G B l
  ·have S:-2048<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,l⟩:=ugc (mix) C (by decide)
   obtain j|⟨j,YE⟩|j:=h.noGPay
   ·exact Zae 15 K C j az h.so hz.hw h.b0 s G
   ·exact Zqc 4 s ez YE h.pay.floor J az U C Q hz.hw re S E F A B I
   ·obtain ⟨f,YC⟩|⟨f,YC⟩|⟨f,YC,YD,YA⟩|⟨f,YC,YD,YA⟩|⟨f,YC,YD,YA⟩|⟨f,YC,YD,YA⟩|⟨f,YC,YD,YA⟩:=h.ucJ
    ·exact Zqc 6 s ez YC j J az U C Q hz.hw re E S F A B I
    ·exact Zqc 2 C j YC S E F J M U ez uv x A D un B I
    ·exact Zqc 20 f x S YA E F C Q K J M D d G A B I
    ·exact Zqc 8 S YA E F J C M Q U R G D x A un B I
    ·exact Zqc 16 K YA C YD Q U S E F J D x A G un B I
    ·exact Zqc 18 j YA C S J E F M U ez uv x A D un B I
    ·exact Zqc 7 S YA C Q M U ez uv E F J x A D un B I
  ·have S:-2048<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,l⟩:=ugT (mix) C (by decide)
   exact Zqb 16 K rb C Q U x P S E F J A s G B I
  ·have S:-2048<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,l,YF⟩|⟨YB,l,YF⟩|⟨YB,l⟩:=uqo (mix) C (by decide)
   ·exact Zqb 11 h.so uk x E C YG S N F h.b0 ez R A D B I
   ·exact Zqb 12 h.so uk x E C YG S N F h.b0 ez R A D B l
   ·exact Zqb 13 h.so uk x E YB YG S N F h.b0 ez R A D B I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 Q S hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,f,d,V,l,ur,ue,s,x,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.he.1
  have M:=h.cz
  have W:=h.b0
  have m:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-2048<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,E⟩|⟨C,E⟩|⟨C,E,P⟩|⟨C,E,P⟩|⟨C,E⟩:=cost
  obtain ⟨N,O⟩|⟨N,O,o⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZhU 5 lf h.pay.floor E R V I h.bi S h.q.he.2 l g B A K F M U Q;exact Zov 21 C E m K R D I V S W B s x A F J M U Q;obtain K|K:=hf;exact ZoL 25 d N E m f R D I W S J A K F M U Q;exact Zov 21 C E m K R D I V S W B s x A F J M U Q
  obtain ⟨N,O,o⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZoL 24 d C m f R D E I W S J A K F M U Q;obtain n|n:=h.far1 Q more C;obtain j|j:=ubS h.q.hp (by decide) (281);exact Zov 13 S m C K j R D E I B V A W h.q.hv.1 s x M U Q;exact ZhU 6 V C K m f D E R I W A j S J F M U Q;exact Zov 8 C m K R D E I V S W B s x A F J M U n;obtain ⟨N,O,o⟩|⟨N,O⟩:=umh (ucN mix hp) C (by decide);exact ZoL 26 d C P ef f R D O W S J A gr F M U Q;exact ZhU 10 R h.pay.floor V P I h.bi f B S her N hw gr A F M U Q
  obtain ⟨N,O⟩:=uqh (ucN mix hp) C (by decide);exact ZhU 9 R h.pay.floor V P I h.bi f B C S her hw gr A F M U Q
  obtain ⟨N,O⟩:=uqi (ucN mix hp) C (by decide);exact ZhU 8 R h.pay.floor V E I h.bi f B C S her hw gr A F M U Q
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U m hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,x,f,uv,n,uk,g,ue,s,V,ay,l,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hc
  have N:=h.cz
  have P:=h.so
  have Q:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain K|K:=h.step U
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 K;simp only[ubq,psiSpec] at eqn2;specialize eqn3 K;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain J|J:=nu;exact Zqe 5 J P hs O B wx1 hL Q wx0 n s V F E j A U C I N;exact ZhU 14 x f O B P hs wx1 hL Q m C J wx0 A F U I N;obtain J|J:=nu;exact Zqe 6 J P hs O B wx3 wx1 Q wx0 n s V F E j A U C I N
  exact ZhU 15 x f O B P hs wx3 wx1 Q m C J wx0 A F U I N;obtain J|J:=nu;exact Zqe 7 J P hs O B wx3 wx1 Q wx0 n s V F E j A U C I N;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (87);exact ZhU 16 x f O B P hs wx3 wx1 Q m C J wx0 A F U I N;exact Zqe 8 x f O h.pay.floor S V P hs wx3 wx1 J m h.q.hv.1 Q wx0 A C U I N;obtain J|J:=nu;exact Zov 22 h.q.hs P lmu J hs n rv O Q B wx2 f K A E F C I N;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact ZoL 27 O B P hs wx2 wx0 Q m C E K A g j F I N;obtain o|⟨o,d,YD,YC,YB,YA⟩:=h.vCases;exact Zov 23 uk f O h.bi B wx2 wx0 hk hs A h.limit F S V K o C I N;exact Zac 3 V S d
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67
  have O:=rest3 (by omega);norm_num[urn,eSpec] at O;obtain W|W:=nu;exact Zqe 4 W P hs y71 lmu hL O B Q n s V F E j A C N l K;exact ZhU 11 O B P hs y71 lmu Q W m C E g j A F N l K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.he.1
  have F:=h.q.hi
  have J:=h.pay.pos
  have K:=h.q.hL
  have N:=h.cz
  have P:=h.q.hv.1
  have R:=h.pay.pole.1
  have U:=h.bi
  have W:=high.w2
  have o:=h.b0
  have x:=h.so
  have YI:=h.q.he.2
  have YJ:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YE⟩|⟨I,YE⟩|⟨I,YE⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨C,O,S,YD⟩|⟨C,O,S⟩|⟨C,O,S⟩|⟨C,O⟩|⟨C,O,S,YD⟩|⟨C,O,S⟩|⟨C,O,S,_⟩|⟨C,O⟩:=one
   ·have f:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB,YG,YN⟩:=wcn (extra) C (by decide)
    exact Zaa 10 P YJ C B x h.q.hv.2 hw o hg
   ·have f:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB,YG⟩:=wco (extra) C (by decide)
    exact Zaa 17 P YJ C B x h.q.hv.2 hw o hg
   ·have f:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB,YG⟩:=uqj (extra) C (by decide)
    exact Zov 9 B s x C hw f J S O R av A yn ya o hg P D N
   ·have f:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB⟩:=uqk (extra) C (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (230)
    ·exact Zov 14 s x C B Q f J O K R av A o P yn ya hg D N
    ·obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zov 19 av g f U J O K C A B M ay s Q E I F D N
     ·exact Zov 16 av C g x B f J O K o s A M ya hg E F D N
   ·have f:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB,YG,YN⟩:=uql (extra) C (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (204)
    ·exact Zov 15 s x C B Q f J YD O R av A o P yn ya hg D N
    ·obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·obtain V|V:=step53 k (307)
      ·exact ZaH 5 P x C s B Q o M ay I V
      ·exact ZhU 0 C B f J YD U O av s E hg R un A V F D N
     ·exact Zov 17 av C g x B f J YD O o s A M ya hg E F D N
   ·have f:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB,YG⟩:=uqm (extra) C (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (179)
    ·obtain M|M:=step53 e (0)
     ·exact Zam 18 P C x s o B YJ hg Q M
     ·obtain V|V:=ubS h.q.hp (by decide) (178)
      ·exact Zah 25 YI C x o B V h.q.hv.2 YJ P hg
      ·obtain d|⟨d,YL,YQ,YK,YP,YO⟩:=h.vCases
       ·exact ZhU 7 av C g la B f J hg S K A F o V d M D N
       ·exact Zal 3 YI C YK B Q YL hg
    ·obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·obtain V|V:=step53 k (335)
      ·exact Zov 20 av g f U J S K C A B M ay s Q E I F D N
      ·exact ZhU 1 C B f J S K U av s E hg R un A V F D N
     ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
      ·obtain d|d:=step53 k (333)
       ·exact ZaH 8 P x C s B Q o V ay I d
       ·exact Zov 18 av C g B Q s f U J I S K M ya A d F D N
      ·obtain d|d:=ubS h.q.hp (by decide) (180)
       ·exact Zov 24 um s g x C B d f J S K A P o V ya hg D N
       ·exact Zqd 0 um C x g f J S K o I A s d E F D N
   ·have f:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB,YG,_⟩:=uiO (extra) C (by decide)
    obtain ⟨Q,m⟩|⟨Q,m,YF,l⟩|⟨Q,m,YF,l⟩|⟨Q,m,YF,l,YM⟩|⟨Q,m,YF,l,YM⟩:=h.ubv high
    ·exact ZhU 17 W m h.pay.floor av C B lm S f U O A s F E I D N
    ·obtain M|M:=ubS h.q.hp (by decide) (170)
     ·exact Zov 25 Q m g l U C W B M f S I O yn ya A P D N
     ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain d|d:=step53 p (1679)
       ·exact Zov 27 Q l g U C s B M f S O A d D N P V ay I
       ·exact Zov 26 Q g f S d U O C A B V ay s M E I F D N
      ·exact Zov 11 B Q YF g l C m s f U S O A V ya I F D N
    ·obtain M|⟨M,j,YA,n,YH,YR⟩:=h.vCases
     ·obtain V|V:=ubS h.q.hp (by decide) (170)
      ·exact Zal 14 YI lm m M V YJ hg
      ·exact ZhU 21 Q g f l U S O C B lm V A m F I M D N
     ·exact Zag 9 YI YF W F j M
    ·exact ZhU 22 Q m g l C B lm f U S O s F A E I D N
    ·exact ZhU 22 Q m g l C B lm f U S O s F A E I D N
   ·have f:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB⟩:=ued (extra) C (by decide)
    obtain ⟨Q,m⟩|Q:=se I C
    ·simp only at m
     obtain ⟨M,j⟩|⟨M,j,YA,n⟩|⟨M,j,YA,n⟩|⟨M,j,YA,n,YH⟩|⟨M,j,YA,n,YH⟩:=h.ubv high
     ·exact ZhU 18 W j h.pay.floor av C B lm m f K U A s F E I D N
     ·obtain V|V:=ubS h.q.hp (by decide) (170)
      ·exact Zov 12 lm M g n U C W s V f m K I yn ya A P D N
      ·exact ZhU 20 M j g n C B f m K U V s E A I F D N
     ·exact ZhU 12 high.w5 M j g n lm C W s f U m K A F I D N
     ·exact ZhU 23 M j g n C B lm f U m K s F A E I D N
     ·exact ZhU 23 M j g n C B lm f U m K s F A E I D N
    ·obtain ⟨M,j⟩|⟨M,j,YA,n⟩|⟨M,j,YA,n⟩|⟨M,j,YA,n,YH⟩|⟨M,j,YA,n,YH⟩:=h.ubv high
     ·exact ZhU 19 W j h.pay.floor av Q B lm O f K U A s F E I D N
     ·exact Zov 10 B M g n Q W j f U O K yn ya A F E I D N
     ·exact ZhU 13 high.w5 M j g n lm Q W s f U O K A F I D N
     ·exact ZhU 24 M j g n Q B lm f U O K s F A E I D N
     ·exact ZhU 24 M j g n Q B lm f U O K s F A E I D N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact ZhU 2 B x W lm av J f K y o R un A F E N YE I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact ZhU 3 B x W lm av J f K y o R un A F E N cm I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact ZhU 4 x W lm I f J y K o R A av un s E F N YE
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qDW (z:wb9) (J:ℚ) (b:J+2048<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jmz z:=by
 have h:=pay ⟨100000500,97895237,-110504531,19951326,57241771,-77192957,-14337762,0,4000000010,174482899,1409826,21451974,-31558324,4000000002,3054433,0,1708873⟩ (0) (990211) ⟨by decide,by decide,by decide,qwI⟩
 dsimp only [jmz,holds,coords,qPI,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (3960844:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem qrr:JRulesB72 .z .skip 512 ⟨4000000500,4000000500,-3999999980,1993717177,4000000070,-3999999975,232927345,0,4000000010,4000000010,88039490,2116463676,-3866634354,4000000002,530812401,140819356,28811333⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,d,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.q.hv.2
  have E:=h.pay.pole.1
  have I:=h.q.he.1
  have J:=h.q.hX
  have K:=h.q.hL
  have M:=h.cz
  have O:=h.pay.pos
  have R:=h.limit
  have m:=h.q.hr
  have n:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,U,j,kz,YA,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨F,G,f,W⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩:=cost
  obtain P|⟨P,s,YF,YE,YC,YD⟩:=h.vCases;obtain N|N:=ubS h.q.hp (by decide) (0);obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZgW 6 m U g W O C YA f G h.q.hK n E A B M;exact Zuh 3 W O U F j g f G R V ya n E A B C M;exact ZgW 5 h.so uk F x W O f G N I h.b0 P A B n M;obtain ⟨N,Q⟩|⟨N,Q⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩:=h.ucJ;exact yk 8 YC N;exact ZdM 0 Q F W O f G E s A B U I n M d P;exact ZgW 7 W O F U I f G E kz A B n M d P;exact ZgW 7 W O F U I f G E kz A B n M d P
  exact ZgW 7 W O F U I f G E kz A B n M d P;exact Zji 25 Q S F W f G E A B n M s U I d P;exact Zji 27 kz S F W f G E A B n M s U I d P;obtain P|⟨P,s⟩|P:=h.noGPay;exact Zae 10 I F P az h.so hz.hw h.b0 D C;exact ZdM 1 g s av U j F hz.hw G J K P A B D C M;obtain ⟨N,Q⟩|⟨N,Q⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩:=h.ucJ;exact ZdM 1 g Q av U j F hz.hw G J K N A B D C M;exact Zji 23 F P Q G J K R U l D A x B C M d;exact ZdM 9 N x G S J K R F j I D A B m M C;exact Zji 26 G S F j R D J K U m x A B C M d
  exact ZdM 8 N x G S J K F o j D g m A B C M;obtain V|V|V|⟨V,YB⟩|V|V|V:=h.zero67;exact yk 8 N V;exact gk 0 Q V;exact ZdM 7 N x G V J K R F j D A B I m M C;exact ZdM 6 N x G YB F j l J K R D A B C m M;exact ZdM 10 N S V x G J K F j I D A B C m M;exact ZdM 4 N x V G J F j I R K D A C B m M;exact ZdM 5 N x V G J R K F j I D A C B m M;exact ZdM 3 hz.hw S F G J K R U l D x A B C M d;obtain P|⟨P,s⟩|P:=h.noGPay;exact Zae 15 I F P az h.so hz.hw h.b0 D C;exact ZdM 2 g s av U j F hz.hw G J K P A B D C M
  exact Zji 24 l j P av F D hz.hw g G J K x E A B M;exact ZgW 8 rb G J K F hz.hw U d E A l D B C M;exact ZgW 9 uk G F YA kz l O J K x E h.q.he.2 A B M
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 J N hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,n,W,M,j,P,f,m,o,U,V,d,O,x⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hX
  have E:=h.q.hL
  have I:=h.pay.pole.1
  have Q:=h.pay.pos
  have R:=h.cz
  have S:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩:=cost
  obtain K|K:=hf;exact ZsK 4 h.pay.floor lf C U V D E f M I A K N h.q.hv.1 R O h.q.he.2 J;exact ZsK 12 P B M C h.so K Q D E N h.q.he.2 h.b0 A h.q.hv.1 U V R O J;exact ZsL 5 W B h.so M C Q D E h.b0 N her A S R O gr J;exact ZsL 7 W ef F B M Q D E h.b0 N her A R O gr J S;exact Zlu 3 F h.pay.floor P B N hw her gr M I D O J E A R S;exact Zlu 2 C h.pay.floor P B N hw her gr M I D O J E A R S
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S R hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,d,f,Q,x,W,n,s,g,U,V,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have D:=h.q.hv.1
  have E:=h.q.he.2
  have K:=h.q.hc
  have O:=h.cz
  have j:=h.so
  have m:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step S
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,J⟩|⟨C,J,N,P⟩|⟨C,J,N,P⟩|⟨C,J,N⟩:=eqn
  have lh:=(logs rfl I).1 hL;obtain F|F:=nu;exact ZtU 7 W F hk j Q J B hX R E C lh m A D U V S K O;exact ZhP 27 j f hk Q J B hX lh F R D m A K E O C S;obtain F|F:=nu;exact ZtU 8 W F hk j Q P B N R E C J m A D U V S K O;exact Zlu 0 j f hk Q P B N J F R D m A K E O C S;obtain F|F:=nu;exact ZtU 10 F hk j P B N R E C J m W U V A h.pay.pole.1 S K D O;exact Zlu 1 j f hk Q P B N J F R D m A K E O C S
  have lz:=(logs rfl I).2 C;exact ZsL 4 h.q.he.1 N B hk J lz n s h.q.hi rv h.q.hr h.pay.pole.1 A K O I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact ZtU 9 W C hk hs Q y lmu xmu hX B R E A D U V O o I;exact Zlu 4 n h.q.he.1 Q y B hk xmu lmu C h.q.hK h.q.hi rv h.q.hr A O o I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,uv,o,uk,ur,ue,d,s,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have F:=h.pay.pos
  have J:=h.q.hc
  have M:=h.q.hX
  have O:=h.q.he.2
  have P:=h.cz
  have Q:=h.q.hL
  have S:=h.q.he.1
  have U:=h.pay.pole.1
  have V:=h.b0
  have YA:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩:=h.bucket l
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,I,K,YB⟩|⟨D,I,K⟩|⟨D,I,K⟩|⟨D,I⟩|⟨D,I,K,YB⟩|⟨D,I,K⟩|⟨D,I,K,_⟩|⟨D,I⟩:=one
  have lz:=(logs rfl E).1 I;exact Zaa 10 C h.q.ha D B h.so YA hw V l;exact Zaa 17 C h.q.ha D B h.so YA hw V l
  have lz:=(logs rfl E).1 I;exact ZsK 5 o D W la B K F M f O lz d s A V l J C P;exact ZsK 6 o D W la B I F M Q f O d s A V l J C P
  have lz:=(logs rfl E).1 I;exact ZhP 26 D la B YB F o W K f O lz A V U l J C P;obtain N|N:=ubS h.q.hp (by decide) (179);obtain j|j:=step53 e (0);exact Zam 18 C D h.so f V B h.q.ha l N j;obtain x|⟨x,YE,YI,YD,YH,YG⟩:=h.vCases;exact ZsK 7 o D j W h.so B K F I Q YA V A C d s l J P;exact Zal 3 O D YD B N YE l;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsK 11 o W K F I Q D B j ay A J f N S P h.q.hi E;obtain x|x:=step53 k (333);exact ZsL 6 um D W h.so f N K F I Q A J V P E x C
  exact ZsK 8 o D W B f N K F j s I Q x A J P E h.q.hi
  have lz:=(logs rfl E).1 I;obtain ⟨N,R⟩|⟨N,R,YC,m⟩|⟨N,R,YC,m⟩|⟨N,R,YC,m,YF⟩|⟨N,R,YC,m,YF⟩:=h.ubv high;exact ZsK 15 K R M o D B g d s lz N f O C A J P E;exact ZsK 3 B N R W m D high.w2 K M d s lz YA A J P E C;exact Zlu 5 high.w2 m D B g o R K M lz A W un J O P E;exact Zlu 6 N R W m D B g K M f S lz A J P C E;exact Zlu 6 N R W m D B g K M f S lz A J P C E;obtain ⟨N,R⟩|N:=se E D;simp only at R;exact ZsK 14 R h.pay.floor M Q D B g f o W U A O d s J P E;exact ZsK 13 I h.pay.floor M Q N B g f o W U A O d s J P E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsK 9 o W y h.so B g f S F M Q C V A d s P n E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsK 10 o W y h.so B g f S F M Q C V A d s P cm E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsK 16 y la B g f S F M o d s Q E A C V U P n
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zTk (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jxX z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1993717177,4000000070,-3999999975,232927345,0,4000000010,4000000010,88039490,2116463676,-3866634354,4000000002,530812401,140819356,28811333⟩ (0) (0) ⟨by decide,by decide,by decide,qrr⟩
 dsimp only [jxX,holds,coords,qiQ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zWT:EvenRules53 2048 ⟨435633809,318496589,-424391092,201264874,150576394,-50876559,-201023417,-16672530,301815426,307683396,0,41681334,8261,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  obtain ⟨f,M,s,P,V,av,W,o,x,n,O,l,g,d⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.limit
  have E:=h.so
  have F:=h.bi
  have K:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨S,m,J,U,j,R,ar⟩:=h.noG hz
  obtain N|N|N:=cost
  obtain ⟨G,D⟩|⟨G,D⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩:=h.ucJ;exact Zdd 14 J U E F C hz.hw f G O A M B;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by omega) (0);exact Zdd 16 h.q.hs Q E F J P h.q.he.1 h.q.hr A M B;exact Zdd 15 h.b0 F E N J C P Q O M A B;exact Zdd 17 F I E N D R S P O A M B;exact Zdd 18 F I J E R N D P O M A B;exact Zdd 18 F I J E R N D P O M A B;exact Zdd 18 F I J E R N D P O M A B;exact Zdd 18 F I J E R N D P O M A B
  obtain ⟨G,D⟩|⟨G,D⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩:=h.ucJ;exact Zub 5 J N C E hz.hw S K F G O lev M B;exact Zub 4 E N D C P O F S h.q.hi V lev M B;exact Zub 6 N C J E hz.hw P F K O lev A M B;exact Zub 6 N C J E hz.hw P F K O lev A M B;exact Zub 6 N C J E hz.hw P F K O lev A M B;exact Zub 6 N C J E hz.hw P F K O lev A M B;exact Zub 6 N C J E hz.hw P F K O lev A M B;exact Zub 3 S C N E F U W h.pay.pole.1 O lev h.q.he.2 M B
 ·intro k r e w a H G c b v i p T u h lev hb0 F E hw
  norm_num[ubJ] at lev
  obtain ⟨R,D,O,M,L,W,P,N,Q,K,C,V,U,S⟩:=h.basics
  have A:=h.pay.pole.1
  have J:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain I|I:=ubV hb0 (by omega) (-1)
  exact ZbR 5 F A h.limit C I h.so h.bi lev E h.q.hK h.q.hi D J h.q.hc;obtain B|B:=ubV hb0 (by omega) (0);exact ZbR 6 F lev A h.so h.bi h.limit C E hw h.q.hi h.q.hr D J h.q.hc;linarith only[lev,h.q.hc,J,h.q.hi,h.bi,h.so,A,h.limit,D,C,F,E,lev,hw,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  obtain ⟨S,E,P,N,M,W,Q,O,R,L,D,V,I,U⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have K:=high.hi
  have F:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨J,la,lb⟩:=h.peak high.toHigh53
  obtain C|C:=ubV hb0 (by omega) (2)
  exact ZbR 4 lev high.eq C K h.so A D F h.q.ha h.b0 E h.q.hv.1 h.q.hc h.q.he.1;obtain B|B:=ubS h.q.hp (by omega) (683);linarith only[lev,h.q.hc,h.q.hi,h.bi,A,E,D,I,F,lev,high.eq,high.w2,J,C,B];linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.bi,A,E,D,I,F,lev,high.eq,high.w5,C,B]
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xQA (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):xK4 z:=by
 have h:=pay ⟨435633809,318496589,-424391092,201264874,150576394,-50876559,-201023417,-16672530,301815426,307683396,0,41681334,8261,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zWT⟩⟩
 dsimp only [xK4,holds,coords,xuU,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zRf:EvenRules53 32 ⟨23945338,12294182,-40779024,12256247,8133390,-13278865,-11688638,0,2987760,21246234,0,4503811,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,O,um,S,uv,av,uk,ur,ue,yn,W,m,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.he.2
  have D:=h.pay.pole.1
  have E:=h.bi
  have F:=h.so
  have I:=h.q.hv.1
  have n:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨P,d,U,j,x,s,ar⟩:=h.noG hz
  obtain K|K|K:=cost
  obtain L|⟨L,f,YB,YA,l,g⟩:=h.vCases;obtain ⟨N,J⟩|⟨N,J⟩|⟨N,J,M,V⟩|⟨N,J,M,V⟩|⟨N,J,M,V⟩|⟨N,J,M,V⟩|⟨N,J,M,V⟩:=h.ucJ;exact Zhv 1 K L F U o P E A O N;obtain C|C:=ubS h.q.hp (by decide) (0);obtain G|G:=step53 i (0);obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zhv 4 A K U I C h.q.hr S E O G;exact ZtZ 8 A K U C h.limit R W I S E O G;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain Q|Q:=step53 k (-1);exact Zhv 2 F K A O P G h.q.hr D Q I
  exact Zhv 5 A O K C D E P n Q G;obtain Q|Q:=step53 k (-1);exact Zhv 2 F K A O P G h.q.hr D Q I;exact Zhv 5 A O K C D E P n Q G;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZtZ 10 J F U C E P R m L A S O;exact Zhv 0 K F A E P C B S L O;exact ZtZ 6 K F h.limit G W A E S P L B O;obtain C|C:=ubS h.q.hp (by decide) (0);exact Zab 21 B M C K J;exact Zhv 0 K F A E P C B S L O;obtain C|C:=ubS h.q.hp (by decide) (0)
  exact Zab 21 B M C K J;exact Zhv 0 K F A E P C B S L O;obtain C|C:=ubS h.q.hp (by decide) (0);exact Zab 21 B M C K J;exact Zhv 0 K F A E P C B S L O;obtain C|C:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain G|G:=ubS h.q.hp (by decide) (0);exact Zab 21 B M G K J;exact ZtZ 9 E F s K M G A S O C m L;exact ZtZ 7 J K F E P I A C W S B O;obtain C|C:=ubS h.q.hp (by decide) (0);exact Zab 21 B M C K J;exact Zhv 0 K F A E P C B S L O;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Zhv 3 A K F O E P j h.q.hi D L;exact Zac 3 W N f;exact Zhv 7 hz.hw U K F A O E n I D;exact Zhv 6 A K F O E j P B I D
 ·intro k r e w a H G c b v i p T u h lev hb0 I M hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,F,l,d,x,av,j,g,ue,s,V,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have J:=h.q.hv.2
  have K:=h.q.hi
  have O:=h.so
  have U:=h.bi
  have W:=h.q.hv.1
  have f:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain N|N:=ubV hb0 (by decide) (0)
  obtain L|⟨L,S,R,Q,o,n⟩:=h.vCases;obtain E|E:=step53 k (-1);exact Ztx 27 I O h.b0 B A m M j F E W;obtain C|C:=step53 k (0);obtain D|D:=step53 i (0);obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztx 26 I O h.b0 B F f W h.q.hr A C D;exact ZcQ 1 I O h.b0 B h.limit F P V f W A C D;exact Zrj 3 I B N O F U A M E J D;exact Zrj 2 I B N O F f U K A C L;obtain E|E:=step53 k (1);exact Zrj 0 I B F A M R U Q E J K;obtain C|C:=ubS h.q.hp (by decide) (0)
  obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zrj 1 I B F N C A M U E J K;exact Zac 3 V D S;exact Zrj 4 N I O B U A F C M L K;exact Ztx 25 O I N hw B F U A M J K
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,N,um,ut,uv,av,uk,ur,ue,yn,s,g,o,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.bi
  have E:=h.q.hc
  have J:=h.q.hi
  have R:=high.w5
  have U:=h.q.hv.1
  have V:=h.so
  have W:=h.q.hv.2
  have n:=high.w2
  have d:=high.step66
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have Q:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high.toHigh53
  obtain S|S:=ubV hb0 (by decide) (2)
  obtain I|I:=ubS h.q.hp (by decide) (12);exact ZgG 26 la V S Q I B U N yn s o A x;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain K|⟨K,YI,YH,YG,YF,YE⟩:=h.vCases;obtain M|M:=step53 k (19);exact Ztx 24 V h.b0 N o x I Q C A M U;exact ZcQ 4 o B S V F g N C A D J M K;exact Zrj 5 S V D A N o x I Q K J;exact ZgG 20 B S V D Q U C F s o A N x;obtain I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩:=h.bucket x;obtain F|⟨F,f,YD,YC,YB,YA⟩:=h.vCases;obtain K|K|K:=d (1) J C A
  obtain M|M:=ubS h.q.hp (by decide) (11);obtain L|L:=step53 i (0);exact ZdS 3 K S B m M E N C D L I F;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZcQ 2 S B m O g E N A D Q W I L;exact ZcQ 3 S R m O s E N A D Q W I L;obtain L|L:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZcQ 0 E N K D Q S B L g M C I F;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain P|P:=step53 i (0);exact ZgG 22 B K S R L s E N C D I P F;exact ZgG 27 E N A S B M Q U D O g I P
  exact ZgG 23 B K S R D Q O s A E N I F;obtain M|M:=ubS h.q.hp (by decide) (11);obtain L|L:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain O|O|O:=d (0) J C A;obtain P|P:=step53 i (0);obtain l|l:=ubS h.q.hp (by decide) (10);exact Zab 18 h.q.he.2 m l h.q.ha P x;exact ZdS 3 O S B m M E N C D P I F;exact ZcQ 2 S B m L g E N A D Q W I P;obtain P|P:=ubS h.q.hp (by decide) (10);exact ZrI 27 m D Q P S B E A I av O N;exact ZdS 2 E A S D J B P C av I O N;exact Zac 14 g L O
  exact ZgG 25 m D Q M S B L s E N A I F;exact ZdS 0 E N A S D J B K M C I F;obtain M|M:=ubS h.q.hp (by decide) (12);exact Zch 20 h.q.he.2 R B M W U x K;obtain L|L|L:=d (2) J C A;exact Zrj 6 L S R M D Q A E N I F;exact ZdS 1 E N A S D J B L M C I F;exact ZrI 21 B S R L E N D Q C A I F;exact ZrI 22 B S n E N Q D J A f I F;obtain F|F:=ubV hb0 (by decide) (5);exact ZgG 21 B F V D Q U C yn s j A N I;exact Zrj 7 n F R N j A D I Q W J;obtain F|⟨F,f,YD,YC,YB,YA⟩:=h.vCases;exact ZrI 26 m B n V D Q F o I C A N
  obtain K|K:=ubV hb0 (by decide) (7);exact ZrI 20 B K V D Q J o F f A N I;exact ZrI 23 B K n N o Q D J A I f F;obtain F|⟨F,f,YD,YC,YB,YA⟩:=h.vCases;obtain K|K:=ubV hb0 (by decide) (13);exact ZrI 25 m B K la V D N j Q C A F;exact ZgG 24 m o B K V yn s D Q C N A F;exact ZrI 24 B n V o j f D Q J A N F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem VjQ (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):xXX z:=by
 have h:=pay ⟨23945338,12294182,-40779024,12256247,8133390,-13278865,-11688638,0,2987760,21246234,0,4503811,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zRf⟩⟩
 dsimp only [xXX,holds,coords,jKr,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zZm:Rules53 .f 1024 ⟨80976601,80976601,-129726083,29627771,35235395,-64863026,-11113593,0,18075837,140805835,0,12060870,-25869909,4000000002,1770387,0,626282⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,V,um,S,o,av,l,ur,n,yn,g,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hi
  have F:=h.cz
  have J:=h.q.hL
  have K:=h.q.he.1
  have P:=h.q.he.2
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,Q,N,kz,j,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨D,C,x,M⟩|⟨D,C⟩|⟨tn71,C⟩:=cost
  obtain G|⟨G,W,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨E,I⟩|⟨E,I⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩:=h.ucJ;exact ZgL 13 h.q.hs V n D N M C B E A G F;obtain U|U:=ubS h.q.hp (by decide) (0);obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZgL 14 h.q.hs E S D N s M C A B G F;exact Zcz 10 h.limit E m g S D N s M C A B G F;exact ZgL 5 D E h.so S M C A h.b0 U P B G F;exact ZbC 8 D E S I O N M C A P B G F;exact ZbC 8 D E S I O N M C A P B G F;exact ZbC 8 D E S I O N M C A P B G F
  exact ZbC 8 D E S I O N M C A P B G F;exact ZbC 8 D E S I O N M C A P B G F;exact ZgL 12 M C h.pay.pole.1 D A Q V f kz G B F;obtain G|⟨G,W⟩|G:=h.noGPay;exact Zaq 7 K D G az h.so hz.hw h.b0 h.q.hv.2 d;exact ZgL 11 K hz.hw C D N Q J G A V B F;obtain ⟨E,I⟩|⟨E,I⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩:=h.ucJ;exact ZgL 11 K hz.hw C D N Q J E A V B F;exact ZbC 9 D C I J S A h.limit Q f o B V F;exact ZgL 10 K C D N Q d J S A B V F;exact ZgL 9 K h.q.hr C D N Q J S A B V F
  exact ZgL 8 n C D N Q K J S A B V F;exact ZgL 8 n C D N Q K J S A B V F;exact ZgL 8 n C D N Q K J S A B V F
  have tf:4*(k-r+w)<= -1024:=(by omega);obtain G|⟨G,W⟩:=h.neg hz;obtain E|E:=ubS h.q.hp (by decide) (127);exact Zad 26 d tf j f E;obtain U|U:=ubV hb0 (by decide) (-2);exact ZgL 15 l C U h.so f J S h.pay.pole.1 A P h.b0 G F;exact ZgL 7 o U S C h.so E f J A h.b0 G B F;exact ZgL 6 o j S C tf f W J A G B F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 I J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,V,O,N,S,R,W,U,f,P,Q,n,K,m⟩:=h.basics
  have D:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,A⟩|⟨B,A⟩:=cost
  obtain M|M:=hf;obtain C|C:=more (by omega);exact Zpa 11 h.so A C F R M h.pay.pole.1 P Q J D h.b0 K E I h.cz;exact ZfI 11 O B A C h.so N J D F h.b0 K E I h.cz;obtain C|C:=more (by omega);exact Zpa 12 h.so A B C F R h.b0 h.pay.pole.1 P Q K J D I E h.cz;exact ZfI 11 O B A C h.so N J D F h.b0 K E I h.cz;exact ZfI 10 O B h.so N J D A F h.b0 K gr I E h.cz
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,j,f,W,d,m,g,U,V,ay,o,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hi
  have F:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  have n:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=n;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step S
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,J⟩|⟨E,J,R,P⟩|⟨E,J,R,P⟩|⟨E,J,R⟩:=eqn;obtain D|D:=nu;exact ZjF 3 D hk K J hL W E F O A U V S Q B C N;exact Zsy 20 f hk K j Q B J hL F O D E C S N;obtain D|D:=nu;exact ZjF 4 D hk K P J W E F O A U V S Q B C N;exact Zsy 21 f hk K j Q B P J F O D E C S N;obtain D|D:=nu;exact ZjF 5 D hk K P J W E F O A U V S Q B C N;exact Zsy 22 f hk K j Q B P J F O D E C S N;obtain D|D:=nu;exact ZjF 1 hk lmu D K R Q B U V F m n O A I C N
  exact ZfI 8 hk K Q B R E F O A m n I C N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZjF 2 y lmu E K hs rv W O A U V o Q I B C N;exact Zsy 15 hk K Q B y lmu E m n O A o I C N
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,n,uv,j,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hc
  have I:=h.pay.pole.1
  have K:=h.q.hi
  have N:=h.cz
  have O:=high.w2
  have P:=h.q.hL
  have S:=h.q.hv.1
  have V:=h.so
  have W:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:=high.hi
  have U:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,f⟩|⟨F,f⟩|⟨F,f⟩:=h.bucket o
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,E,J,m⟩|⟨B,E,J⟩|⟨B,E,J⟩|⟨B,E⟩|⟨B,E,J,m⟩|⟨B,E,J⟩|⟨B,E,J,_⟩|⟨B,E⟩:=one;exact Zaa 11 S h.q.ha B A V h.q.hv.2 hw W o;exact Zaa 18 S h.q.ha B A V h.q.hv.2 hw W o;exact Zsy 16 A U V B hw J E I D W j o x S N;exact Zsy 12 B V A E P I D W j o U C K x N;obtain M|M:=ubS h.q.hp (by decide) (409);exact Zsy 13 B V U A M m E I D W j S o x N;exact Zsy 17 j B A V n m E W D F M U C K N;obtain M|M:=ubS h.q.hp (by decide) (358)
  exact Zsy 14 B V U A M J P I D W j S o x N;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpa 14 j n J P B D A R ay U M C F K N;exact Zpa 13 j B n V A J P D W o U C R ya K N;obtain ⟨M,Q⟩|⟨M,Q,s,d⟩|⟨M,Q,s,d⟩|⟨M,Q,s,d,YA⟩|⟨M,Q,s,d,YA⟩:=h.ubv high;exact Zsy 23 C O j B A g U J E D M F K N;obtain R|R:=ubS h.q.hp (by decide) (341);exact Zpa 10 A M n B O g R J E S D o yn ya N;exact ZjG 0 M Q s n B A R U J E D F K N;exact ZfI 9 high.w5 M Q n B O U J E D F K N
  obtain R|⟨R,l,YE,YD,YC,YB⟩:=h.vCases;exact ZjG 1 M Q n B A g J E U D F C R N;exact Zad 0 U O Q l R;exact Zsy 24 C M Q n B A g U J E D F K N;obtain ⟨M,Q⟩|M:=se F B;simp only at Q;exact Zsy 18 j g n B A O Q P D U F C K N;exact Zsy 19 j g n M A O E P D U F C K N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsy 25 O V A y P W I j x U f F K C N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsy 26 O V A y P W I j x cm U F K C N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsy 27 O V A y P F W I j x U f K C N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fzi (z:wb9) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0<=T0 1024 z d):jgg z:=by
 have h:=pay ⟨80976601,80976601,-129726083,29627771,35235395,-64863026,-11113593,0,18075837,140805835,0,12060870,-25869909,4000000002,1770387,0,626282⟩ ⟨by decide,by decide,by decide,zZm⟩
 dsimp only [jgg,holds,coords,jmg,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qas:Rules53 .p 1024 ⟨94201181,93831845,-89373113,22464742,50081425,-72546027,-19004234,0,5766353,-8,1305785,9332969,-23956276,0,948528,1930899,2402205⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hi
  have F:=h.pay.pos
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have U:=h.limit
  have V:=h.q.he.2
  have o:=h.q.he.1
  have d:=h.pay.pole.1
  have g:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,Q,N,kz,YA,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨A,C,G,P⟩|⟨A,C,G,P,YB⟩|⟨A,C⟩|⟨A,C,G⟩|⟨A,C⟩|⟨A,C,G⟩|⟨A,C,G⟩|⟨A,C⟩:=cost
  obtain O|O:=ubS h.q.hp (by decide) (1);obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨R,S⟩|⟨R,S⟩|⟨R,S,f,s⟩|⟨R,S,f,s⟩|⟨R,S,f,s⟩|⟨R,S,f,s⟩|⟨R,S,f,s⟩:=h.ucJ;exact Zgt 16 g Q A N re K C F G P B R D E;exact Zgt 19 h.q.hs A N Q K C F G P B m E D l;exact Zfn 1 N A n f S K C F G P B m R M ay E;exact Zfn 1 N A n f S K C F G P B m R M ay E;exact Zfn 1 N A n f S K C F G P B m R M ay E;exact Zfn 2 N f s n A S K C G P B m R M ay E;exact Zfn 3 N f s n A S K C G P B m R M ay E
  exact Zfn 5 U M ya A N Q ue K C F G l P B d E;exact Zgt 13 A g C F G P B m uv n O V h.b0 E;exact Zgt 15 g A N Q ue K C F G l YB B d E;obtain O|⟨O,YC⟩|O:=h.noGPay;exact Zae 11 o A O az g hz.hw h.b0 h.q.hv.2 D;exact ZcG 8 N K YC h.pay.floor az Q A hz.hw re n I J C B D;obtain ⟨M,W⟩|⟨M,W⟩|⟨M,W,x,j⟩|⟨M,W,x,j⟩|⟨M,W,x,j⟩|⟨M,W,x,j⟩|⟨M,W,x,j⟩:=h.ucJ;exact ZcG 6 N W O K az Q A hz.hw re n I J C B D;exact ZcG 5 A O W K I U Q n uv J C B m E l;exact ZcG 12 K I j J C B U A N E h.q.hr m M o D
  exact ZcG 13 K I j J C B A U N Q V m E D l;exact Zfn 4 yn ya K j A x N ue re I J C m M B D;exact ZcG 10 j A N U Q n V K I J C B m l E;exact ZcG 11 K I j J C B A N U Q n V m E l;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (511);obtain M|⟨M,W⟩|M:=h.noGPay;exact ZbE 2 o ay O M az A hz.hw h.q.hv.2 D;exact ZcG 9 N K W h.pay.floor az Q A hz.hw re n I J G B D;exact ZcG 14 K M I A N Q av m J o G B d h.q.hv.2 D;exact Zfn 0 g I J h.pay.floor A N U n o G B m um O ya D
  exact ZcG 7 N rb h.pay.floor az K A hz.hw Q n I J C B D um;obtain O|O:=ubS h.q.hp (by decide) (127);exact Zad 4 D A YA n O;exact Zgt 14 A g uk m uv n O I F C G B h.b0 E;exact Zgt 18 g m uk A YA I F J G B h.b0 n V E;exact Zgt 17 g C m A uk YA I F J B h.b0 n V E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 P o hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,O,W,N,M,R,f,V,j,S,U,s,K,n⟩:=h.basics
  have C:=h.q.he.2
  have E:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hX
  have Q:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,D⟩|⟨B,A,D⟩|⟨B,A⟩:=ucN cost hp
  obtain J|J:=hf;exact Znd 27 Q I E A K h.so h.q.hK J F h.b0 h.pay.pole.1 M O P C;exact ZgD 14 B A h.so J Q I E K R h.q.hv.1 h.pay.pole.1 S U F h.b0 P C;exact Zse 0 A h.so Q I E D K h.b0 N M O gr her C F;exact Znd 22 B h.so A I E D K h.b0 N M O gr her C F;exact Zgz 22 h.bi Q I h.pay.floor R A K B gr hw her N M C h.q.hv.2 F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,V,g,n,m,W,l,d,o,f,j,ay,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have D:=h.q.hi
  have I:=h.q.hc
  have O:=h.so
  have P:=h.b0
  have R:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step S
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,J⟩|⟨F,J,N,Q⟩|⟨F,J,N,Q⟩|⟨F,J,N⟩:=eqn;obtain E|E:=nu;obtain U|U:=ubS h.q.hp (by decide) (537);exact ZgB 4 B hL hX J I A W O hk E F P f j U R S C;exact Znd 25 hk O hL B hX J I P n U C m V K D;exact Zgz 7 hk O hL B hX m V J I E D P A F S C;obtain E|E:=nu;exact ZgB 5 E hk O J B N Q I F W R A f j D P S C;exact Zgz 8 hk O J B N m V Q I E D P A F S C;obtain E|E:=nu;exact ZgB 6 E hk O J B N Q I F W R A f j D P S C
  exact Zgz 9 hk O J B N m V Q I E D P A F S C;obtain E|E:=nu;exact ZgD 16 h.bi lmu xmu E K B W hk hs rv N I A o D V C;exact Znd 26 hk O F B J N I P n o rv x K C D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZgB 3 hX xmu y F hk hs h.bi hL B s W R A f j D K C;exact Zgz 10 hk O lmu xmu y F rv o n A B s P K D C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,x,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have E:=h.q.hc
  have I:=h.q.hv.2
  have J:=h.q.hX
  have K:=h.pay.pos
  have M:=h.q.hv.1
  have N:=h.q.hL
  have P:=high.w2
  have R:=h.q.hi
  have U:=h.pay.pole.1
  have V:=h.bi
  have W:=h.b0
  have YC:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,D,O,YB⟩|⟨C,D,O⟩|⟨C,D,O⟩|⟨C,D⟩|⟨C,D,O,YB⟩|⟨C,D,O⟩|⟨C,D,O,_⟩|⟨C,D⟩:=one;exact Zaa 11 M h.q.ha C B YC I hw W hg;exact Zaa 18 M h.q.ha C B YC I hw W hg;exact Zgz 16 YC hw la C B x f K D J O E M A W hg;exact Zgz 14 YC C B la x f N J K R D E M hg A W;obtain Q|Q:=ubS h.q.hp (by decide) (409);exact Zgz 18 D K O la C B x f U YB Q E M A W hg;exact Znd 23 C YC D K O YB E W f uv Q A I F R;obtain Q|Q:=ubS h.q.hp (by decide) (358)
  obtain S|S:=step53 i (0);exact Zgz 6 C Q B la x f N K D O V E M hg A W;exact Zgz 15 YC C B la x f N K D O S E M hg A W;exact Znd 24 C YC N K D O E W f uv Q A I F R;obtain ⟨Q,j⟩|⟨Q,j,l,s⟩|⟨Q,j,l,s⟩|⟨Q,j,l,s,YG⟩|⟨Q,j,l,s,YG⟩:=h.ubv high;exact Zgz 25 P V j h.pay.floor C B g x uv I D J O E A F;obtain S|S:=ubS h.q.hp (by decide) (340);exact Zaj 8 A g S I M h.q.ha hg;exact Zgz 27 P V s l x C B D J S A f un O E F;exact Zgz 19 high.w5 s B C P V D J O E R f uv un F A;exact Zgz 20 j l s C B g V ie I D J O E f Q F
  exact Zgz 20 j l s C B g V ie I D J O E f Q F;obtain ⟨Q,j⟩|Q:=se F C;simp only at j;obtain ⟨S,o⟩|⟨S,o,n,m⟩|⟨S,o,n,m⟩|⟨S,o,n,m,YF⟩|⟨S,o,n,m,YF⟩:=h.ubv high;exact Zgz 26 P V o h.pay.floor C B g x uv I N J D E A F;exact ZgD 17 P V m C n B N J D E yn ya f S A M F;obtain YD|⟨YD,YE,YM,YL,YK,YJ⟩:=h.vCases;exact ZgD 15 V N m J C B g R yn ya D E f S F A YD;exact Zag 9 A n P R YE YD;exact Zgz 21 o n m C B g V ie I N J D E f S F;exact Zgz 21 o n m C B g V ie I N J D E f S F
  exact Zgz 23 P V h.pay.floor Q B g I x N f U J D E A F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zgz 11 B la P x g N K f U J y d F R W A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YA|⟨YA,YI,YH⟩|YA:=hb3 F;exact Zgz 17 YC YA B la x f N J K R y M cm F A W;exact Zgz 13 g YA B la x f K YI R y YH M cm A W F;exact Zgz 24 P V h.pay.floor YA B g I x N f U J y cm A F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zgz 12 B la P x g N K f U cm J y d R W A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xNI (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):xAu z:=by
 have h:=pay ⟨94201181,93831845,-89373113,22464742,50081425,-72546027,-19004234,0,5766353,-8,1305785,9332969,-23956276,0,948528,1930899,2402205⟩ ⟨by decide,by decide,by decide,qas⟩
 dsimp only [xAu,holds,coords,xy5,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qiX:JRulesB72 .d .psi 32 ⟨3428715,2913207,-618553,922902,1617753,-2540515,-498243,0,55524,1532151,42881,252986,-985279,111713,97483,0,18700⟩ 71192 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hL
  have I:=h.q.hr
  have J:=h.q.he.1
  have K:=h.bi
  have M:=h.cz
  have N:=h.pay.pos
  have O:=h.limit
  have R:=h.q.he.2
  have U:=h.q.hi
  have j:=h.q.hv.2
  have g:=h.so
  have YC:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,YD,S,kz,YL,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨F,E,YN,n⟩|⟨F,E⟩|⟨F,E⟩|⟨F,E⟩|⟨F,E⟩:=cost
  obtain ⟨YA,Q,YJ,x⟩|⟨YA,Q,YJ,x,YG⟩:=uqn (mix) F (by decide);obtain V|⟨V,d⟩:=h.cash67;obtain ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩:=h.ucJ;exact yk 8 V P;obtain G|G:=step53 i (0);exact ZiK 16 h.q.hK F S YD n C N M E x f A K h.b0 un B;exact ZiK 7 F g n C K N M E x f V A I s B G;exact ZaU 0 F W o S n C N M E x K f V A R U B;exact ZaU 0 F W o S n C N M E x K f V A R U B;exact ZaU 0 F W o S n C N M E x K f V A R U B;exact ZaU 7 o m W F S n C M E x K U f V R A B
  exact ZaU 9 o m W F S n C K s M E x R f V A B;exact ZiK 9 g un F ue S n C N M E x V K U A B;obtain ⟨V,d⟩|⟨V,d⟩|⟨V,d,YF,YK⟩|⟨V,d,YF,YK⟩|⟨V,d,YF,YK⟩|⟨V,d,YF,YK⟩|⟨V,d,YF,YK⟩:=h.ucJ;exact ZiK 10 g un F ue S n C N E x YG V K U A B;obtain P|P:=step53 i (0);exact ZiK 17 h.q.hK F S YD n C N E x YG f A K h.b0 un B;exact ZiK 8 F g n C K N E x YG f V A I s B P;exact ZaU 1 F d YF S n C N E x YG K f V A R U B;exact ZaU 1 F d YF S n C N E x YG K f V A R U B;exact ZaU 1 F d YF S n C N E x YG K f V A R U B
  exact ZaU 8 YF YK d F S n C E x YG K U f V R A B;exact ZaU 10 YF YK d F S n C K s E x YG R f V A B;obtain ⟨YA,Q⟩|⟨YA,Q,YJ⟩:=uhz (mix) F (by decide);obtain V|⟨V,d⟩|V:=h.noGPay;obtain ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩:=h.ucJ;exact ZjC 9 V W K F S E N C yn ya Q D M YD I J A B;exact ZaU 2 F V g W O E C N D M Q f P A s J B;exact ZaU 24 E m C O K F S j D M Q I J f P A B;obtain G|G|G|⟨G,l⟩|G|G|G:=h.zero67;exact yk 8 P G;exact gk 0 W G
  exact ZaU 21 E G C O K F S j D M Q I f P A J B;exact ZaU 4 s G l O K S F E C D M Q f P A I B;exact Zmo 5 m G V K F S E C D re Q M f P I A B;exact ZaU 15 G E C O K F S s J Q D M f P I A B;exact ZaU 17 G E C O K F S s Q D M J f P I A B;exact ZaU 22 E m C K F o S s re I D M Q f P A B;obtain G|G|G|⟨G,l⟩|G|G|G:=h.zero67;exact yk 8 P G;exact gk 0 W G;exact ZaU 21 E G C O K F S j D M Q I f P A J B;exact ZaU 4 s G l O K S F E C D M Q f P A I B;exact Zmo 2 m G V F K S E C D M Q J f P I A B
  exact ZaU 14 G E F S hz.hw C O K j Q D M f P I A B;exact ZaU 17 G E C O K F S s Q D M J f P I A B;obtain G|G|G|⟨G,l⟩|G|G|G:=h.zero67;exact yk 8 P G;exact gk 0 W G;exact ZaU 21 E G C O K F S j D M Q I f P A J B;exact ZaU 4 s G l O K S F E C D M Q f P A I B;exact Zmo 4 m G E K F S s C D Q M J f P I A B;exact ZaU 15 G E C O K F S s J Q D M f P I A B;exact ZaU 17 G E C O K F S s Q D M J f P I A B;obtain P|⟨P,W⟩:=h.cash67;exact yk 6 V P;exact ZjC 12 d W E C ur F S az Q D M yn ya K U A J B
  obtain ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩:=h.ucJ;exact ZaU 6 W V E C Q D av YD F S I M J K A j B;exact ZaU 3 F V W E C Q D M f K O s YD A R B un;obtain G|G|G|G|⟨G,l⟩|G|G|G:=h.ucM;exact yk 8 P G;exact gk 0 W G;exact ZaU 23 E m C D M Q K F S U G J f P I A B;exact ZaU 20 E G C O K F S s D M Q I f P A J B;exact ZaU 12 G l O K F S E C D Q M re f P I A B;exact ZaU 19 E G C K F o S j D M Q I f P J A B;exact ZaU 13 G E C O K F S s J Q D M f P I A B
  exact ZaU 16 G E C O K F S j Q D J M f P I A B;obtain G|G|G|⟨G,l⟩|G|G|G:=h.zero67;exact yk 8 P G;exact gk 0 W G;exact Zmo 6 m G O K F S E C D Q M I f P A J B;exact ZaU 4 s G l O K S F E C D M Q f P A I B;exact ZjC 13 m G F S E C yn ya Q D K U M f P A I B;exact ZaU 15 G E C O K F S s J Q D M f P I A B;exact ZaU 17 G E C O K F S s Q D M J f P I A B;exact ZaU 22 E m C K F o S s re I D M Q f P A B;obtain G|G|G|⟨G,l⟩|G|G|G:=h.zero67;exact yk 8 P G;exact gk 0 W G;exact ZaU 21 E G C O K F S j D M Q I f P A J B
  exact ZaU 4 s G l O K S F E C D M Q f P A I B;exact Zmo 3 m G K F S U E C Q D M J f P I A B;exact ZaU 14 G E F S hz.hw C O K j Q D M f P I A B;exact ZaU 17 G E C O K F S s Q D M J f P I A B;obtain G|G|G|⟨G,l⟩|G|G|G:=h.zero67;exact yk 8 P G;exact gk 0 W G;exact ZaU 21 E G C O K F S j D M Q I f P A J B;exact ZaU 4 s G l O K S F E C D M Q f P A I B;exact Zmo 4 m G E K F S s C D Q M J f P I A B;exact ZaU 15 G E C O K F S s J Q D M f P I A B;exact ZaU 17 G E C O K F S s Q D M J f P I A B
  exact ZjC 10 h.pay.floor F K S N E yn ya C D YJ Q YD I YC un A B
  obtain ⟨YA,Q⟩:=ugc (mix) F (by decide);obtain V|⟨V,d⟩|V:=h.noGPay;exact Zmo 1 az V F S E C N D M Q f K um A s J B;exact ZaU 5 d h.pay.floor E C D M av Q YD F S I K s A J B;exact ZaU 18 E V av YD F S I C Q D M YC K s A J B
  obtain ⟨YA,Q⟩:=ugT (mix) F (by decide);exact ZaU 11 S rb h.pay.floor az K F hz.hw YD s E C Q D M um A B;obtain ⟨YA,Q,YJ⟩|⟨YA,Q,YJ⟩|⟨YA,Q⟩:=uqo (mix) F (by decide);exact ZiK 11 g E F uk YL C N D M YJ YC s K U A R;exact ZiK 12 g E F uk YL C N D Q YJ YC s K U A R;obtain V|V:=ubS h.q.hp (by decide) (7);exact Zai 6 B YA YL s V;obtain P|P:=ubV hb0 (by decide) (-3);exact ZiK 13 E C N D M Q f K P uk YL h.q.hK s U A R;obtain G|⟨G,l⟩:=h.cash67
  obtain ⟨YI,YB⟩|⟨YI,YB⟩|⟨YI,YB,YE,YH⟩|⟨YI,YB,YE,YH⟩|⟨YI,YB,YE,YH⟩|⟨YI,YB,YE,YH⟩|⟨YI,YB,YE,YH⟩:=h.ucJ;exact yk 8 G YI;obtain YM|YM:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZjC 11 g P E Q YB V C N D M K B f G YM ay A U;exact ZiK 14 P E Q g C K N D M f G V R A U B;exact ZaU 25 YA E Q YE YB g C K N D M f G A U B R;exact Zmo 0 YA E YH Q YE YB g h.b0 C D M f G A U R B;exact ZaU 25 YA E Q YE YB g C K N D M f G A U B R;exact ZaU 26 YA E YH Q YE YB g C D h.b0 M f G U A R B
  exact ZaU 27 YA E YH Q YE YB g C D M h.b0 U f G A R B;exact ZiK 15 P E Q g uk C N D M s G K A V R U
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 f ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,j,uk,ur,ue,g,l,ay,W,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.2
  have D:=h.pay.pos
  have E:=h.q.hv.1
  have F:=h.pay.pole.1
  have I:=h.q.hi
  have M:=h.q.hL
  have O:=h.cz
  have Q:=h.so
  have m:=h.b0
  have n:=h.q.hv.2
  have d:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside f hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨C,J⟩|⟨C,J⟩|⟨C,J,S⟩|⟨C,J,S⟩|⟨C,J⟩:=cost
  obtain ⟨R,N⟩|⟨R,N,P⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZtI 5 J N h.pay.floor j D W M O F d uk un B n K I A f;exact Zsb 22 C J N Q K D W M O F m j B g l f A I E;obtain K|K:=hf;exact ZlN 5 R J Q d D W M O P o K I B um A E f;exact Zsb 23 C J Q K D W M O P F m j B g l f A I E
  obtain ⟨R,N,P⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZiL 26 C Q J d D W M O P o K I B um A E f;obtain YB|YB:=h.far1 f more C;obtain V|V:=ubS h.q.hp (by decide) (17);obtain x|x:=step53 i (0);exact Zah 0 B C Q m K V h.q.ha x E f;obtain s|s:=ubS h.q.hp (by decide) (16);exact Zay 27 B C Q m K s n h.q.ha E f;obtain U|⟨U,YA⟩|⟨U,YA⟩|⟨U,YA⟩:=h.bucket f;exact Zsa 21 C o j K Q m J h.q.hc D M O P s ie U A E x;exact gk 16 B V gr U;exact gk 17 B V gr U;exact gk 18 B V gr U
  exact Zsb 13 C W Q K J D P M m O j g l V B F A I E;exact Zsb 12 C Q K J D W M O P F m j B g l YB A I E;obtain ⟨R,N,P⟩|⟨R,N⟩:=umh (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZlN 6 C S Q d D W O N P o K I B um A E f;exact Zsb 18 Q C S W ef K her m D O j g l N P F A I E;exact ZsR 6 S h.pay.floor W R gr hw her j uv o F M O N d B A I
  obtain ⟨R,N⟩:=uqh (ucN mix hp) C (by decide);exact ZtI 2 h.pay.floor W C gr hw her S j M o uv n O N d B A I
  obtain ⟨R,N⟩:=uqi (ucN mix hp) C (by decide);exact ZtI 3 h.pay.floor W C gr hw her J j M o uv n O N d B A I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,l,j,U,g,m,uk,x,s,W,f,ay,n,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.hv.1
  have D:=h.q.he.2
  have E:=h.pay.pole.1
  have I:=h.q.hi
  have J:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain K|K:=h.step V
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 K;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain F|F:=nu;obtain Q|Q:=ubS h.q.hp (by decide) (16);exact ZpA 17 wx1 J B O N hk hL wx3 E m hs F wx0 A W f Q D V C;exact Zsb 20 wx1 J N P B U m F wx0 O hs hL wx3 Q h.q.he.1 K A I C
  exact ZtI 10 N hs wx1 J P B O hL wx3 U F I D j wx0 A C V;obtain F|F:=nu;exact ZpA 19 F N hs wx3 J P B O wx1 wx7 E wx0 m D I W f V A C;exact ZtI 11 N hs wx3 J P B O wx1 wx7 U F I D j wx0 A C V;obtain F|F:=nu;exact ZpA 20 F N hs wx3 J P B O wx1 wx7 E wx0 m D I W f V A C;obtain Q|Q:=step53 k (4);exact Zsa 26 hk N F wx3 J h.b0 B O wx1 wx7 U Q D j wx0 A C V;exact ZtI 12 N hs wx3 J P B O wx1 wx7 U F I D j wx0 A C V;obtain F|F:=nu;exact ZpA 21 wx2 B J lmu F N hs s D P wx5 O U E K I W f A C
  exact ZlN 4 N hs wx2 J P B s h.q.he.1 O wx0 wx5 E h.q.hr I K A C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-96+3*U67<=yT:=Zaf 16 y um67
  have w71:-64+2*U67<=yW:=Zaf 18 y2 ur67;obtain S|S:=nu;exact ZpA 18 hs S N y71 B w71 lmu P n hL O U m A D I W f K C;obtain F|⟨F,o⟩:=uca nuq;exact ZtI 9 N hs y71 P B n O lmu w71 U S F K I D j A C;exact ZtI 13 N hs d x S y71 P B n O w71 F E o K A I C
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have D:=h.q.he.2
  have F:=h.pay.pos
  have I:=h.q.hc
  have K:=h.q.hL
  have M:=h.cz
  have P:=h.q.hi
  have R:=h.q.hv.2
  have S:=h.bi
  have f:=high.w2
  have n:=h.b0
  have s:=h.so
  have x:=h.q.he.1
  have YF:=h.pay.pole.1
  have YI:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,g⟩|⟨J,g⟩|⟨J,g⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY J;simp only[Main,ubq,psiSpec] at extra;obtain ⟨E,Q,U,YK⟩|⟨E,Q,U⟩|⟨E,Q,U⟩|⟨E,Q⟩|⟨E,Q,U,YK⟩|⟨E,Q,U⟩|⟨E,Q,U,_⟩|⟨E,Q⟩:=one
  obtain ⟨l,j,W,YD⟩:=wcn (extra) E (by decide);exact Zaa 6 C YI E B s R hw n hg
  obtain ⟨l,j,W⟩:=wco (extra) E (by decide);exact Zaa 13 C YI E B s R hw n hg
  obtain ⟨l,j,W⟩:=uqj (extra) E (by decide);exact ZtI 8 s d av la E B hw U F I Q W M D A n hg C
  have ineq:=ex rfl rfl J E
  obtain ⟨l,j⟩:=uqk (extra) E (by decide);obtain O|⟨O,m⟩:=h.cash67;obtain N|N:=ubS h.q.hp (by decide) (14);obtain V|V:=step53 i (0);exact Zsb 15 E B la Q I F K M ineq D S yn ya d O hg A n C;exact Zsb 16 E s B Q I F K M ineq n d O D yn ya hg A V C;exact ZlN 0 E s Q I S F K M ineq d O N x J A P C;obtain N|⟨N,o,YC,YB,YO⟩:=h.uCases;obtain V|V:=ubS h.q.hp (by decide) (14);exact Zsb 14 E B la Q I F K M ineq D P yn ya O hg A n N C;exact ZiL 27 E s Q I S F K M ineq O V x J A P C N
  exact Zsa 22 E s B Q I F K M ineq O n D hg YC A P uv C
  obtain ⟨l,j,W,YD⟩:=uql (extra) E (by decide);obtain O|O:=ubS h.q.hp (by decide) (12);exact ZtI 7 s la E av B YK I F M Q YD YF O D A n hg C;exact Zsa 23 E d av B s n YK I F M Q YD O x J A P C
  obtain ⟨l,j,W⟩:=uqm (extra) E (by decide);obtain O|O:=ubS h.q.hp (by decide) (11);obtain N|N:=ubS h.q.hp (by decide) (10);exact Zah 22 D E s n B N R YI C hg;obtain V|⟨V,YH⟩:=h.cash67;obtain YE|YE:=step53 i (0);obtain YL|YL:=step53 e (0);exact Zan 11 C la E B YI n hg O YE YL;exact ZlN 1 E s U I F K M W d V J N YL A C S n;exact ZlN 2 E s U I S F K M W d V N ie J A C YE;obtain YE|⟨YE,YV,YP,YU,YT⟩:=h.uCases;exact Zsb 17 E la N B U I F yn ya K M W V P n hg A YE C;exact Zay 16 D E s n B O R YP C hg
  obtain ⟨N,o⟩|N|⟨N,o,YC,YB⟩|⟨N,o,YC,YB⟩:=h.ueM high;exact Zsa 24 E s B O U F I K n av um W M J N A P C;obtain V|⟨V,YH⟩:=h.cash67;exact ZtI 25 U I F K M W E S d V ie A B N O x P J;exact ZtI 26 U YH I W V K M av S ie E A P B N O x J;exact ZlN 3 E s U I S F K M W d N O x J A P C;exact ZtI 0 B YC E s U I F K M W d N A P n D C hg
  obtain ⟨l,j,W,_⟩:=uiO (extra) E (by decide);obtain ⟨O,m⟩|⟨O,m,YJ,YG⟩|⟨O,m,YJ,YG⟩|⟨O,m,YJ,YG,YR⟩|⟨O,m,YJ,YG,YR⟩:=h.ubv high;obtain N|⟨N,o⟩:=h.cash67;exact yk 6 O N;exact ZsR 10 f o av E B lm U I W O M Q un x S A P J;obtain N|N:=ubS h.q.hp (by decide) (10);obtain V|V:=step53 p (53);exact ZbP 4 D YG N E m B V R C J;exact Zsb 21 U V I W M f E S B lm hg Q d O A N D yn ya;obtain ⟨V,YH⟩|V|⟨V,YH,YQ,YM⟩|⟨V,YH,YQ,YM⟩:=h.ueM high;exact yk 8 O V;exact ZtI 21 m YG E ie B N U I M Q W S d O V A P J
  exact ZtI 19 m YM E YJ B U I M Q W S P C d O A YH J;exact ZtI 20 m YM E YJ B U I M Q W S P C d O A YH J;obtain ⟨N,o⟩|N|⟨N,o,YC,YB⟩|⟨N,o,YC,YB⟩:=h.ueM high;exact yk 8 O N;exact ZtI 22 m YG f S E lm B N U I W M Q d O A D J;exact ZtI 1 B YB E YC U I M Q W S m P C d O A o J;exact ZtI 16 R f YB E B lm m S U I W M Q d O A D J;obtain N|N:=ubS h.q.hp (by decide) (11);obtain V|V:=ubS h.q.hp (by decide) (10);exact Zak 21 C B m lm V ie R hg;exact ZsR 1 m YG E B lm V S ie U I M Q W d O A C J
  exact ZtI 23 U I YG M Q W B S d O E high.w5 A ie N x C J;exact ZsR 0 m YG E B lm U S ie D I W M Q d O A C J
  obtain ⟨l,j⟩:=ued (extra) E (by decide);obtain ⟨O,m⟩|O:=se J E;simp only at m;obtain ⟨N,o⟩|⟨N,o,YC,YB⟩|⟨N,o,YC,YB⟩|⟨N,o,YC,YB,YO⟩|⟨N,o,YC,YB,YO⟩:=h.ubv high;exact ZsR 8 f o h.pay.floor av E B lm m I j K M S A ie D C J;obtain V|V:=ubS h.q.hp (by decide) (10);obtain YE|YE:=step53 p (213);exact ZbP 6 D YB V E o B YE R C J;exact Zsb 19 m YE I j K M f E S B lm hg d N A V D yn ya;exact ZtI 18 o YC YB E B ie V m I K M j S d N A P J;exact ZtI 17 ie f YB E B lm o S m I j K M d N A D J
  exact ZsR 2 o YB E B lm m S ie R I j K M d N A C J;exact ZsR 3 o YB E B lm m S ie D I j K M d N A C J;exact ZsR 7 f h.pay.floor O av B lm Q I j K M D YF S R A C J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain YA|⟨YA,YN⟩|YA:=hb2 J;exact ZtI 14 s YA B la d av y F g y2 K M D P A n J C;exact ZtI 6 s YA B la d av y F g y2 M YN D P A n J C;obtain ⟨l,j⟩|⟨l,j,W,YD⟩|⟨l,j,W,YD⟩|⟨l,j,W,YD,YS⟩|⟨l,j,W,YD,YS⟩:=h.ubv high;exact ZsR 9 f j av YA B lm y F D g y2 K M S P un A J;obtain O|O:=ubS h.q.hp (by decide) (20);exact Zal 21 D lm O R C YI J;obtain N|N:=step53 i (0);exact ZsR 11 f W YD YA lm B av y g K M y2 d S N un A J
  exact Zsa 27 B YA j y F g K M O ie y2 R S d l A J N;obtain O|O:=ubS h.q.hp (by decide) (20);exact Zaj 23 D R j lm O YI J;obtain N|N:=step53 i (0);exact ZtI 27 O YD f YA B lm y g y2 S N K M d l A D J;exact gk 9 D j R N;exact ZsR 5 j YD YA B lm y S ie D g y2 K M d l A C J;exact ZsR 4 j YD YA B lm y S ie R g y2 K M d l A C J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain YA|⟨YA,YN,YW⟩|YA:=hb3 J;exact ZtI 15 s YA B la d av y F cm y2 K M D P A n J C;exact Zsa 25 YA la B lm av d y F cm M y2 YN D P n J A C;exact ZtI 4 h.pay.floor f YA S lm B av y F cm y2 K M D YF un A J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZtI 24 y F la B lm J g K M av d y2 YF D n P A C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem juz (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):jAr z:=by
 have h:=pay ⟨3428715,2913207,-618553,922902,1617753,-2540515,-498243,0,55524,1532151,42881,252986,-985279,111713,97483,0,18700⟩ (71192) (0) ⟨by decide,by decide,by decide,qiX⟩
 dsimp only [jAr,holds,coords,jmN,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qmd:EvenRules53 32 ⟨74195461,56656815,-54878766,29166712,15705198,25805064,-25961540,5128207,10256420,10,0,-10256407,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,s,x,L,W,j,R,V,d,Q,o,O,cm,l⟩:=h.basics
  have A:=h.q.he.1
  have B:=h.q.hi
  have C:=h.q.hc
  have G:=h.so
  have J:=h.bi
  have M:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,m,U,f,S,N,ar⟩:=h.noG hz
  obtain I|I|I:=cost
  obtain P|⟨P,n⟩|P:=h.noGPay;obtain ⟨D,E⟩|⟨D,E⟩|⟨D,E,F,K⟩|⟨D,E,F,K⟩|⟨D,E,F,K⟩|⟨D,E,F,K⟩|⟨D,E,F,K⟩:=h.ucJ;exact ZaY 9 I D R Q G h.b0 h.q.hr C A B M;exact ZaY 16 h.q.hs L D Q I G f C J B A;exact ZaY 12 F L D G I E N J O C B A;exact ZaY 12 F L D G I E N J O C B A;exact ZaY 12 F L D G I E N J O C B A;exact ZaY 12 F L D G I E N J O C B A;exact ZaY 12 F L D G I E N J O C B A;obtain D|D:=ubS h.modT (by decide) (0);exact ZaY 11 j N I J R B O C A W D P;exact ZaY 10 I D R Q G h.b0 C h.q.hr B M A
  exact ZaY 14 h.pay.pole.1 V Q G M J hz.hw h.q.hr C B A;exact ZaY 13 Q L V N I U hz.hw J B O C A;exact ZaY 15 L R Q I G S h.q.hK C B M A
 ·intro k r e w a H G c b v i p T u h lev hb0 D F hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,M,V,E,S,Q,K,U,N,C,R,P,f,W⟩:=h.basics
  have I:=h.q.hi
  have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain L|L:=ubV hb0 (by decide) (-1)
  exact Ztt 12 h.pay.pole.1 D C L h.so h.bi J F h.q.he.1 K I M;obtain A|A:=ubV hb0 (by decide) (0);obtain B|B:=step53 e (0);exact Ztt 17 E K D C hw h.so h.bi J F h.q.hv.1 h.q.hK I;exact Ztt 15 A E N D C h.so h.b0 O J I h.q.hv.1 B;exact Ztt 22 P A E Q D C h.so hw J h.bi F h.q.he.1 I
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,R,uv,x,uk,ur,ue,Q,ya,m,j,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have L:=h.so
  have M:=h.bi
  have N:=h.q.hc
  have U:=h.b0
  have s:=h.pay.pole.1
  have d:=h.q.hv.2
  have l:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨W,la,lb⟩:=h.peak high.toHigh53
  obtain P|P:=ubV hb0 (by decide) (2)
  obtain K|K:=ubS h.q.hp (by decide) (12);exact Ztt 7 f R L P A K U Q j x B un g;obtain J|J:=step53 k (19);obtain E|E:=ubV hb0 (by decide) (1);exact Ztt 0 A R f L E hw Q j U x un g B;exact Ztt 14 g E R x A j L f K m U J B;obtain E|⟨E,YE⟩:=h.cash67;obtain I|I:=ubS h.q.hp (by decide) (13);obtain F|⟨F,S,YD,YH,YG,YC⟩:=h.vCases;exact Ztt 19 R E Q P I C j g M D J F;exact Ztt 16 P s YC j A L M Q S K f D F;obtain F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩:=h.bucket g;exact Ztt 18 R E L M A P m N J I F D C
  exact Ztt 8 la R E Q f L A P hw S U F B;exact Zaa 19 B l L A d P hw U F;exact Zaa 20 B l L A d P hw U F;obtain I|⟨I,O⟩|⟨I,O⟩|⟨I,O⟩:=h.bucket g;obtain F|⟨F,S,YD⟩:=h.fix;exact yk 6 E F;exact Ztt 9 Q E x A P m N I C M D J S;exact ZkY 27 A E f L P hw Q O U x un I B;exact Zaa 19 B l L A d P hw U I;exact Zaa 20 B l L A d P hw U I;obtain K|⟨K,o⟩|⟨K,o⟩|⟨K,o⟩:=h.bucket g;obtain J|⟨J,YB,YK,YJ,YI,YF⟩:=h.vCases;obtain E|⟨E,YE⟩:=h.cash67
  obtain ⟨I,O⟩|⟨I,O,V,n⟩|⟨I,O,V,n⟩|⟨I,O,V,n,YA⟩|⟨I,O,V,n,YA⟩:=h.ubv high.toHigh53;exact yk 8 E I;exact Ztt 21 high.w2 R E P O A Q l N M K J D;exact Ztt 11 Q R E P A W m N O M D K J;obtain F|F|F:=high.step66 (0) D C s;exact ZkY 25 A W R P O F M f m N J K E;exact Zap 23 B f W A O F;exact Ztt 2 A R E P high.w5 M D m F N C K J;exact Ztt 20 O R E P A W m N M D C K J;obtain I|⟨I,O,V,n,YA⟩:=h.uCases;exact Ztt 10 Q E I P A W m N M D C K J;exact Ztt 13 V E um P A W m N M D C K J
  exact ZkY 26 A s YF P high.w2 Q N M YB f K D J;exact Ztt 4 W R x Q A la L M B o K D C;obtain J|⟨J,YB⟩:=h.cash67;obtain E|E:=ubV hb0 (by decide) (7);exact Ztt 1 A R J E L U Q ya j C D B K;exact Ztt 6 W R J Q A high.w2 L M j K D C B;exact Ztt 3 W J x Q A la L M B j K D C;exact Ztt 5 W R x Q A la L M B j o D C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fk9 (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):jEn z:=by
 have h:=pay ⟨74195461,56656815,-54878766,29166712,15705198,25805064,-25961540,5128207,10256420,10,0,-10256407,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qmd⟩⟩
 dsimp only [jEn,holds,coords,jsR,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qdd:Rules53 .f 128 ⟨83097793,60977082,-217902358,36650963,72300341,-31239422,-29711218,-8367578,31226592,120274888,0,29662110,-31226462,4000000002,2758578,0,675254⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,S,um,j,U,av,g,ur,ue,yn,R,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.1
  have C:=h.q.hc
  have D:=h.limit
  have F:=h.q.hv.2
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.bi
  have f:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,M,O,x,s,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨E,B,d,Q⟩|⟨E,B⟩|⟨tn71,B⟩:=cost
  obtain N|⟨N,n,YD,YC,YB,YA⟩:=h.vCases;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZcH 2 h.q.hs G h.so K O Q B f M S C h.q.hr N J;obtain m|m:=ubS h.q.hp (by decide) (0);exact ZcH 4 K O h.so E D M l Q B G f R C N J;exact ZcH 5 K g h.so E j Q B D h.q.hi R m A C N J;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZcH 3 G Q B K E x F M N A f C S J;exact Zac 3 R G n;obtain N|⟨N,n⟩|N:=h.noGPay;exact Zaq 4 A E N az h.so hz.hw h.b0 F h.q.hv.1
  exact ZcH 0 B I E D R K O o N C M U S A J;obtain ⟨G,P⟩|⟨G,P⟩|⟨G,P,W,V⟩|⟨G,P,W,V⟩|⟨G,P,W,V⟩|⟨G,P,W,V⟩|⟨G,P,W,V⟩:=h.ucJ;exact ZcH 0 B I E D R K O o G C M U S A J;exact ZbT 27 E B P I K D o M A R j C U S J;exact ZcH 1 B I E D R K O F j C M U A S J;exact ZcH 1 B I E D R K O F j C M U A S J;exact ZcH 1 B I E D R K O F j C M U A S J;exact ZcH 1 B I E D R K O F j C M U A S J;exact ZcH 1 B I E D R K O F j C M U A S J
  have tf:4*(k-r+w)<= -128:=(by omega);exact ZbT 26 U j B I D R tf C K o s x F h.q.hi J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 D F hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨U,M,R,J,K,O,N,Q,S,P,E,W,I,V⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside D hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,A⟩|⟨B,A⟩:=cost
  obtain C|C:=hf;exact ZkO 12 h.so A h.q.hL h.limit E h.pay.pole.1 h.bi I C N M D F h.q.he.2 h.q.hi h.cz;exact ZkO 16 O B J A h.so C h.q.hL E F h.q.he.1 h.b0 h.q.ha I h.q.hi D h.cz;exact ZkO 11 h.so K D gr J ef I h.limit her F A h.q.hL h.bi E h.q.hi h.cz
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S R hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,V,d,x,W,j,g,f,l,s,Q,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have F:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.bi
  have P:=h.limit
  have n:=h.q.hv.2
  have o:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step S
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,E⟩|⟨B,E,U,O⟩|⟨B,E,U,O⟩|⟨B,E,U⟩:=eqn;obtain D|D:=nu;exact Zne 19 hs D J E N hL Q A B F j R C o V S K;exact Zne 17 E J N hs hL P Q W R n A F D B C S K;obtain D|D:=nu;exact Zne 20 hs D J O N E Q A B F j R C o V S K;exact Zne 18 O J N hs E P Q W R n A F D B C S K;obtain D|D:=nu;exact Zne 21 hs D J O N E Q A B F j R C o V S K;exact Zne 22 O J N hs E P Q W R n A F D B C S K;exact ZkO 22 U J N hs B P Q A F R rv f V I C K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact Zne 16 y lmu J N B hs R rv f h.q.hr Q h.q.ha A m C I K;exact Zne 15 y J hs lmu P B f R rv h.q.hr N Q A m I C K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,s,uk,ur,ue,yn,V,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have D:=h.q.hc
  have I:=h.q.he.1
  have K:=h.cz
  have M:=h.q.hi
  have P:=high.w2
  have Q:=h.q.hv.1
  have R:=h.q.hL
  have S:=h.bi
  have W:=h.so
  have n:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩:=h.bucket x
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,E,J,j⟩|⟨B,E,J⟩|⟨B,E,J⟩|⟨B,E⟩|⟨B,E,J,j⟩|⟨B,E,J⟩|⟨B,E,J,_⟩|⟨B,E⟩:=one;exact Zaa 8 Q h.q.ha B A W h.q.hv.2 hw n x;exact Zaa 15 Q h.q.ha B A W h.q.hv.2 hw n x;exact ZkO 19 hw B W A f J E V C D n s un x Q K;exact ZkO 2 B W A E R V n C D s f M I un x K;obtain O|O:=ubS h.q.hp (by decide) (51);obtain N|N:=step53 i (0);exact ZkO 3 B la A O j E V C D s Q n un x N K;exact ZkO 13 s B A la W m j E V D f Q n x N K
  obtain N|⟨N,U,g,d,YB,YC⟩:=h.vCases;exact ZkO 14 s B m A W j n E M V F D O N I K;exact ZkO 21 j E V C B D S YC A O f N U F M K;obtain O|O:=ubS h.q.hp (by decide) (44);exact ZkO 4 B W f A O J R V C D n s Q x un K;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZkO 20 n s A W B m N J R O f I D F M K;exact ZkO 15 s B m W A J R f I n D N V M x K;obtain O|⟨O,l,YG,YF,YE,YD⟩:=h.vCases;obtain ⟨N,U⟩|⟨N,U,g,d⟩|⟨N,U,g,d⟩|⟨N,U,g,d,YB⟩|⟨N,U,g,d,YB⟩:=h.ubv high
  exact ZkO 23 P s B A lm J E V S N D f F I O K;obtain YA|YA:=ubS h.q.hp (by decide) (42);exact ZkO 10 A N m B S P f YA J F E h.q.ha V D Q K;exact ZkO 9 A N m B U J E V D S M YA I F O K;exact ZkO 24 N m J E B A lm h.q.ha V S D U M F O K;exact ZkO 25 N U m B A lm J E V S D f F I O K;exact ZkO 25 N U m B A lm J E V S D f F I O K;exact ZkO 5 A B P J E V S C l D YD f F M O K;obtain ⟨O,l⟩|O:=se F B;simp only at l;exact ZkO 17 uv high.w5 lm m B A P f l R V S D F M K
  exact ZkO 18 uv high.w5 lm m O A P f E R V S D F M K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZkO 7 A W P y s m R S V f M C o F I K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZkO 8 A W P y s m R S V f M C cm F I K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZkO 6 A W P y s m R F S V f M C o I K
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xSd (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):xJw z:=by
 have h:=pay ⟨83097793,60977082,-217902358,36650963,72300341,-31239422,-29711218,-8367578,31226592,120274888,0,29662110,-31226462,4000000002,2758578,0,675254⟩ ⟨by decide,by decide,by decide,qdd⟩
 dsimp only [xJw,holds,coords,xxu,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zPP:EvenRules53 128 ⟨53328075,52436730,-82683141,26356070,17759288,-41341555,-25380608,4847728,6645980,195489717,0,-9695448,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,g,av,x,ur,ue,j,ya,P,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have F:=h.q.hv.2
  have G:=h.q.he.2
  have I:=h.so
  have J:=h.b0
  have O:=h.bi
  have S:=h.q.hi
  have W:=h.q.hv.1
  have o:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,s,Q,kz,l,f,ar⟩:=h.noG hz
  obtain L|L|L:=cost
  obtain N|⟨N,YL⟩:=h.cash67;obtain ⟨D,K⟩|⟨D,K⟩|⟨D,K,M,n⟩|⟨D,K,M,n⟩|⟨D,K,M,n⟩|⟨D,K,M,n⟩|⟨D,K,M,n⟩:=h.ucJ;exact yk 8 N D;obtain B|B:=step53 i (0);obtain C|C:=ubS h.q.hp (by decide) (0);exact Zrv 1 j L Q O J m N C o A W;exact Zda 22 L K I m N U C G A P O J;obtain C|C:=step53 k (-1);exact Zrv 4 h.pay.pole.1 x K I C A P J U W o B;exact Zrv 16 O m L K j N P A U F C B;obtain B|B:=ubS h.q.hp (by decide) (0);exact Zab 21 G M B L K;exact Zda 21 L M f I U B m N A P J S;obtain B|B:=ubS h.q.hp (by decide) (0)
  exact Zab 21 G M B L K;exact Zda 24 I M f Q L B J m N S P A;exact Zrv 2 S I M Q L K f O m N A P;obtain B|B:=ubS h.q.hp (by decide) (0);exact Zab 21 G M B L K;exact Zda 24 I M f Q L B J m N S P A;obtain B|B:=ubS h.q.hp (by decide) (0);exact Zab 21 G M B L K;exact Zda 24 I M f Q L B J m N S P A;obtain D|D:=ubS h.modT (by decide) (0);obtain B|B:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain C|C:=step53 i (0);exact Zda 26 g s L x f O J A B P D N;exact Zda 23 I L f av A P x D N U F C
  exact Zrv 5 B L I x S A J G g D N;obtain B|B:=step53 i (0);obtain C|⟨C,YK,YJ,YI,d⟩:=h.uCases;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zrv 7 D j L Q O J C E o A W;exact Zrv 0 Q D I E U f j C A P O J;obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zda 27 g D s L d f O J A E P C;exact Zrv 10 D E L I d O A J G g C;obtain C|C:=ubS h.modT (by decide) (8);obtain E|⟨E,YH,YC,YG,YB⟩:=h.uCases;obtain R|R:=step53 k (-1);exact Zrv 9 D j E A o I J U B R W
  obtain V|V:=ubS h.q.hp (by decide) (0);exact Zrv 8 D j O E A L V U F R B;exact Zrv 11 D O E f L V A P U F R B;exact Zrv 6 D I um L f YC A P U F YB B;obtain E|E:=step53 k (-1);exact Zrv 14 C j x A I U B o J E W;obtain R|⟨R,YF,YA,YE,YD⟩:=h.uCases;obtain V|V:=ubS h.q.hp (by decide) (0);exact Zrv 13 C j O R A L V U F E B;exact Zrv 15 C O R f L V A P U F E B;exact Zrv 12 C I um L f YA A P U F E B;exact Zrv 3 h.q.he.1 s m Q O ur L hz.hw f j A P;exact Zda 25 I m j x L l A U S J G
 ·intro k r e w a H G c b v i p T u h lev hb0 E D hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨U,P,Q,F,O,L,R,J,S,C,N,K,W,V⟩:=h.basics
  have I:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain B|B:=ubV hb0 (by decide) (0)
  obtain A|⟨A,M⟩:=h.cash67;exact ZtJ 17 B E C h.q.hs h.q.hr h.bi F A h.q.hc D I h.q.hi;exact ZtJ 16 B A E C h.so J h.q.hc h.q.hr D h.q.hi h.b0 I;exact ZtJ 26 B F E h.so hw L C K h.q.hc h.b0 D h.q.hi I
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,n,ya,j,l,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have D:=h.q.he.1
  have E:=h.q.hc
  have J:=h.q.hi
  have K:=h.so
  have L:=h.b0
  have M:=h.q.hv.2
  have O:=h.q.ha
  have S:=h.bi
  have W:=h.q.he.2
  have YC:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have f:=high.hi
  have V:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high.toHigh53
  obtain Q|Q:=ubV hb0 (by decide) (2)
  obtain N|⟨N,d⟩:=h.cash67;obtain I|I:=ubS h.q.hp (by decide) (51);obtain F|F:=step53 i (0);obtain C|C:=step53 e (0);exact Zan 6 B K L Q A O F f I C;exact ZtJ 7 K n la Q A m N l I L f F C;obtain C|C:=ubS h.q.hp (by decide) (50);exact Zar 22 W L K Q A C M O B f;exact ZtJ 20 Q l A K m N n j L C V B F;obtain F|⟨F,s⟩|⟨F,s⟩|⟨F,s⟩:=h.bucket f;obtain C|C:=ubV hb0 (by decide) (1);exact Zie 22 A V K C hw m N n E O L f B;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Znn 1 S m N E C A P j V I F D J;obtain U|U:=step53 k (77);exact ZtJ 27 C A K I V m N E j F L U B;exact Zie 26 A Q S m N P j E F U V D J;exact Zie 23 A V K Q hw m N n s O L F B;exact Zaa 24 B O K A M Q hw L F;exact Zaa 25 B O K A M Q hw L F;obtain I|⟨I,YE,x,YI,YH⟩:=h.uCases;obtain F|F:=ubS h.q.hp (by decide) (51);obtain C|C:=ubS h.q.hp (by decide) (50);exact Zar 22 W L K Q A C M O B f;obtain P|P:=ubS h.modT (by decide) (0);exact Zac 2 N P I;obtain U|U:=step53 i (0)
  obtain R|R:=step53 e (0);exact Zan 6 B K L Q A O U f F R;exact ZtJ 9 K P n la Q A I l F L f U R;obtain R|⟨R,YD⟩|⟨R,YD⟩|⟨R,YD⟩:=h.bucket f;exact ZtJ 19 Q P A K I E j L R C V B U;exact ZbE 25 W h.q.hs Q A F M B O R;exact ZbE 26 W h.q.hs Q A F M B O R;exact ZbE 27 W h.q.hs Q A F M B O R;obtain C|⟨C,o⟩|⟨C,o⟩|⟨C,o⟩:=h.bucket f;obtain P|P:=ubV hb0 (by decide) (1);exact ZtJ 5 K A N n la P hw V I E f L B;obtain U|U:=ubS h.modT (by decide) (0);exact Zac 2 N U I
  obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtJ 22 U S I E P A R j V F C D J;obtain YB|YB:=step53 k (77);exact Znn 0 P U A K F V I E j C L YB B;exact Zie 27 A U Q S R I j E C YB V D J;exact ZtJ 6 K A N n la Q hw V I o C L B;exact Zaa 24 B O K A M Q hw L C;exact Zaa 25 B O K A M Q hw L C;obtain F|F:=ubS h.q.hp (by decide) (52);obtain C|C:=step53 i (0);exact ZtJ 8 K N Q A F uv j l L x C B f;exact Zie 24 A N Q K um j l x L f V B C;obtain C|⟨C,o⟩|⟨C,o⟩|⟨C,o⟩:=h.bucket f
  exact ZtJ 18 Q N A K E J j L C uv I F D;exact Zae 20 B K A x M Q hw L C;exact Zae 21 B K A x M Q hw L C;exact Zae 22 B K A x M Q hw L C;obtain N|⟨N,d⟩|⟨N,d⟩|⟨N,d⟩:=h.bucket f;obtain I|⟨I,YE⟩:=h.cash67;obtain F|F|F:=high.step66 (0) J D h.pay.pole.1;obtain C|C:=ubS h.q.hp (by decide) (42);exact ZtJ 11 V S Q high.w2 A C m I E n O f B;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Znn 2 S m I E Q A P j V N C D J;exact ZtJ 0 A Q F S m P ya E I N V D J
  obtain C|C:=ubS h.q.hp (by decide) (42);exact ZtJ 4 g m Q A C S E n M av f B un;exact ZtJ 21 m S E n Q J A av N C D un F;obtain C|C:=ubS h.q.hp (by decide) (43);exact Znn 4 S m I E j Q V YC A C W f F;exact Znn 3 S m I E j A Q YC C N V D J;obtain F|⟨F,s,YA,YG,YF⟩:=h.uCases;obtain C|C:=ubS h.q.hp (by decide) (42);exact ZtJ 15 I S F E n Q A V g C W O f;obtain P|P:=ubS h.modT (by decide) (0);exact Zac 2 I P F;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact ZtJ 23 P S F E Q A U j V N C D J;obtain R|R:=ubS h.q.hp (by decide) (43);exact Znn 5 high.w2 P S Q V g A R F E U ya f;exact ZtJ 24 P S F E j A Q YC R N V D J;obtain C|C:=ubS h.q.hp (by decide) (43);exact ZtJ 10 V I S Q A g C E j uv F f YA;exact ZtJ 13 I S E A Q YC J j C N uv F D;exact ZtJ 3 g m av n A la K d N L V J D;obtain I|⟨I,YE⟩:=h.cash67;exact ZtJ 1 g n A high.w2 K m I l N V J L D;obtain F|⟨F,s,YA,YG,YF⟩:=h.uCases;obtain C|C:=ubS h.modT (by decide) (0);exact Zac 2 I C F
  exact ZtJ 25 C F n K A g O l N L V J D;obtain C|C:=ubV hb0 (by decide) (8);exact Zie 25 A I C K uv V B j l YA L N D;exact ZtJ 14 I S C A g YA J j l N uv F D;obtain I|I:=ubV hb0 (by decide) (13);exact ZtJ 2 g m av A I n la K d V J L D;exact ZtJ 12 la I m av n K A g l L V J D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FGp (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):xX6 z:=by
 have h:=pay ⟨53328075,52436730,-82683141,26356070,17759288,-41341555,-25380608,4847728,6645980,195489717,0,-9695448,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zPP⟩⟩
 dsimp only [xX6,holds,coords,jmk,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
