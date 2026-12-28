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

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uwy (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤T0 2048 z d):F889 z:=by
 have h:=pay ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,(uA2k (P:=2048) (by decide))⟩
 dsimp only [F889,holds,coords,R889,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAga (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤T0 16 z d+C*z.mix):F890 z:=by
 have h:=pay ⟨29009684881,9504843941,-18409402256,5148463509,6732603666,-9398949219,-4356385431,0,1386122637,11775164454,0,50000006000,-2772239274,100,99008760,198017520,198017520⟩ (0) ⟨by decide,by decide,by decide,uB7y⟩
 dsimp only [F890,holds,coords,R890,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgb (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C → 0≤T0 2048 z d+C*z.mix):F891 z:=by
 have h:=pay ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ (0) ⟨by decide,by decide,by decide,(uBTo (P:=2048) (by decide))⟩
 dsimp only [F891,holds,coords,R891,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyr (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F892 z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,7508089148,16151988220,-23660061368,-172718703,0,3273111490,30000005000,798963576,4605745889,-14250298934,2185075521,1156579993,1531915571,14393263⟩ (326579925) ⟨by decide,by decide,by decide,uCg6⟩
 dsimp only [F892,holds,coords,R892,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgc (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F893 z:=by
 have h:=pay ⟨27843561767,30000003000,-29999997000,6312647538,17390205442,-23702836980,782101259,0,3558134681,5000,908615435,1352544232,-15324306193,30000000100,1241315727,1691468797,352309526⟩ ⟨by decide,by decide,by decide,uCgY⟩
 dsimp only [F893,holds,coords,R893,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCL4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤T0 1024 z d+C*z.mix):F894 z:=by
 have h:=pay ⟨27946993183,26847897382,-29999997000,5015298822,19460820723,-24476103545,-4227591501,0,30000000000,30000005000,545261953,813912350,-10390019563,100,1008593595,0,458371876⟩ (371717383) ⟨by decide,by decide,by decide,uCg8⟩
 dsimp only [F894,holds,coords,R894,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgd (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤T0 512 z d+C*z.mix):F895 z:=by
 have h:=pay ⟨28483374605,24370909273,-39999997000,8705776228,15698283608,-24404059436,-648720163,0,40000000000,40000000120,598568751,1385242775,-14010769711,40000000010,1061478717,1133473909,54060014⟩ (391859546) ⟨by decide,by decide,by decide,uChP⟩
 dsimp only [F895,holds,coords,R895,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAys (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F896 z:=by
 have h:=pay ⟨28091377886,26704594742,-30444914684,6402957724,18452356975,-24855314299,-2235014276,0,4885921767,40000000120,548192364,994008374,-12788673296,10,887551958,285720709,279376785⟩ ⟨by decide,by decide,by decide,uCg4⟩
 dsimp only [F896,holds,coords,R896,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAge (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F897 z:=by
 have h:=pay ⟨21293781504,3481619456,-55705911296,14748901168,13104054480,-25078588928,-3770513616,0,5534756257,15037795328,0,3279587072,-12010397648,2915577000,724568288,136729678,156999218⟩ (485929500) ⟨by decide,by decide,by decide,uBRy⟩
 dsimp only [F897,holds,coords,R897,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyt (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤T0 512 z d+C*z.mix):F898 z:=by
 have h:=pay ⟨30000003000,30000003000,-29766848874,9071073438,18263654589,-27334712027,-385746893,0,3728324814,5000,818312003,1624133669,-16110779707,30000000100,1293133774,1683118477,32145581⟩ (373305664) ⟨by decide,by decide,by decide,uCgj⟩
 dsimp only [F898,holds,coords,R898,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgf (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F899 z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ (1003477568) ⟨by decide,by decide,by decide,uCgl⟩
 dsimp only [F899,holds,coords,R899,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyu (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F900 z:=by
 have h:=pay ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBGK (P:=1024) (by decide))⟩⟩
 dsimp only [F900,holds,coords,R900,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgg (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F900 z:=by
 have h:=pay ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBGK (P:=512) (by decide))⟩⟩
 dsimp only [F900,holds,coords,R900,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgh (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d → 0≤T0 2048 z d):F901 z:=by
 have h:=pay ⟨30000003000,3000,-29547674549,1745606342,30000008000,-30000000000,-6229440588,0,3097632815,30000005000,1467349263,1994124966,-13601422574,30000000100,431147447,835403219,1561771521⟩ ⟨by decide,by decide,by decide,(uChE (P:=2048) (by decide))⟩
 dsimp only [F901,holds,coords,R901,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgi (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C → 0≤T0 1024 z d+C*z.mix):F902 z:=by
 have h:=pay ⟨30000003000,3000,-29999997000,4629935420,30000008000,-30000000000,4629927420,0,7047605905,5000,1731496871,2597250556,-26601014847,4210821647,2001197222,1940062516,250324856⟩ (701803591) ⟨by decide,by decide,by decide,uCgh⟩
 dsimp only [F902,holds,coords,R902,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyv (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F903 z:=by
 have h:=pay ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ (276694793) ⟨by decide,by decide,by decide,uCgi⟩
 dsimp only [F903,holds,coords,R903,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgj (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F904 z:=by
 have h:=pay ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩ ⟨by decide,by decide,by decide,(uASI (P:=128) (by decide))⟩
 dsimp only [F904,holds,coords,R904,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyw (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F905 z:=by
 have h:=pay ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩ ⟨by decide,by decide,by decide,(uASI (P:=512) (by decide))⟩
 dsimp only [F905,holds,coords,R905,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyx (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤T0 1024 z d):F906 z:=by
 have h:=pay ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩ ⟨by decide,by decide,by decide,(uASI (P:=1024) (by decide))⟩
 dsimp only [F906,holds,coords,R906,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT5 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤T0 2048 z d):F907 z:=by
 have h:=pay ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩ ⟨by decide,by decide,by decide,(uASI (P:=2048) (by decide))⟩
 dsimp only [F907,holds,coords,R907,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgk (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤T0 2048 z d):F908 z:=by
 have h:=pay ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,(uChA (P:=2048) (by decide))⟩
 dsimp only [F908,holds,coords,R908,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAyy (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤T0 512 z d+C*z.mix):F909 z:=by
 have h:=pay ⟨34952697272,13779730243,-39999997000,10306600117,12536744275,-22843343992,-1687653692,0,5599945365,120,155490301,2781210362,-11570208831,2905037592,715289234,60291698,140637788⟩ (484172930) ⟨by decide,by decide,by decide,uChQ⟩
 dsimp only [F909,holds,coords,R909,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL5 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F910 z:=by
 have h:=pay ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩ ⟨by decide,by decide,by decide,uCge⟩
 dsimp only [F910,holds,coords,R910,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAyz (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F911 z:=by
 have h:=pay ⟨30000003000,3000,-29999997000,4154545576,18670232468,-22824762044,0,0,1608989591,30000005000,1054983481,1359852959,-13968809825,30000000100,1443237485,1838072189,178776621⟩ ⟨by decide,by decide,by decide,(uCgu (P:=2048) (by decide))⟩
 dsimp only [F911,holds,coords,R911,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgl (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F912 z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,3190796784,19386661036,-22577441820,3190788784,0,5398527700,5000,1128872591,2031975764,-17341589694,3085961213,1258625361,1000345077,176795138⟩ (514326852) ⟨by decide,by decide,by decide,uCg5⟩
 dsimp only [F912,holds,coords,R912,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy0 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤T0 512 z d+C*z.mix):F913 z:=by
 have h:=pay ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ (878825125) ⟨by decide,by decide,by decide,uCgm⟩
 dsimp only [F913,holds,coords,R913,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgm (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F914 z:=by
 have h:=pay ⟨30000003000,10600397611,-29999997000,7484816471,15992632671,-23477433142,769719451,0,8024429180,27255329671,854635224,2788799831,-15090665610,3911725813,1140340250,249998776,651954285⟩ ⟨by decide,by decide,by decide,uCgX⟩
 dsimp only [F914,holds,coords,R914,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy1 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F915 z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩ ⟨by decide,by decide,by decide,uCgt⟩
 dsimp only [F915,holds,coords,R915,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F916 z:=by
 have h:=pay ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ (343692553) ⟨by decide,by decide,by decide,uCg7⟩
 dsimp only [F916,holds,coords,R916,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy3 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F917 z:=by
 have h:=pay ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩ ⟨by decide,by decide,by decide,uCgs⟩
 dsimp only [F917,holds,coords,R917,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL6 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F918 z:=by
 have h:=pay ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ (1004830867) ⟨by decide,by decide,by decide,uCg9⟩
 dsimp only [F918,holds,coords,R918,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy4 (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F919 z:=by
 have h:=pay ⟨31020188877,28671698368,-32674994521,9252307227,17420862983,-26673169809,0,0,7098620893,40000000120,589436765,1624199126,-15963209875,11146319472,1091229008,855541381,602111327⟩ ⟨by decide,by decide,by decide,uCgv⟩
 dsimp only [F919,holds,coords,R919,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT6 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤T0 32 z d+C*z.mix):F920 z:=by
 have h:=pay ⟨30438450427,30438450427,-32104143378,7166552869,19053318788,-26219871258,-5273189846,0,1453037005,40000000120,689006442,990446953,-10741994980,10,1165195095,0,0⟩ (1013535800) ⟨by decide,by decide,by decide,uChH⟩
 dsimp only [F920,holds,coords,R920,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy5 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F921 z:=by
 have h:=pay ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,uCg0⟩
 dsimp only [F921,holds,coords,R921,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy6 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F922 z:=by
 have h:=pay ⟨60000003000,39260529316,-59999997000,13823468743,16176531657,-30000000000,-5116928808,0,5294391556,52317880915,0,60000000200,-12058671158,10,808671358,0,294132864⟩ ⟨by decide,by decide,by decide,uCDt⟩
 dsimp only [F922,holds,coords,R922,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤T0 32 z d+C*z.mix):F923 z:=by
 have h:=pay ⟨40000003000,28980354650,-39999997000,12708981370,19810349184,-32519330154,-7298116980,0,49389897,120,289459795,370338461,-10822990459,10,1160958962,0,29907432⟩ (984997987) ⟨by decide,by decide,by decide,uChI⟩
 dsimp only [F923,holds,coords,R923,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤T0 64 z d+C*z.mix):F924 z:=by
 have h:=pay ⟨40000003000,40000003000,-34095855828,11492019193,19004005358,-30496024150,-1724049067,0,3884337939,35590172436,863997810,4293873037,-16695680471,2615101080,1270249949,1833483167,28010790⟩ (390808951) ⟨by decide,by decide,by decide,uChM⟩
 dsimp only [F924,holds,coords,R924,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy8 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤T0 32 z d+C*z.mix):F925 z:=by
 have h:=pay ⟨40000003000,40000003000,-30861891746,5084580538,24392237421,31073967591,-10885502214,798575016,4881713837,120,775158632,200,-7552515981,10,0,1122967437,464845986⟩ (0) ⟨by decide,by decide,by decide,uChK⟩
 dsimp only [F925,holds,coords,R925,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgn (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F926 z:=by
 have h:=pay ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgx⟩⟩
 dsimp only [F926,holds,coords,R926,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAy9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤T0 64 z d+C*z.mix):F927 z:=by
 have h:=pay ⟨39714910632,36873116209,-39999997000,8284590393,24361047236,-32645637229,-6139042981,0,666541294,120,724176780,1538013656,-12866292612,10,1227671252,0,0⟩ (1325934634) ⟨by decide,by decide,by decide,uChN⟩
 dsimp only [F927,holds,coords,R927,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgo (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤T0 2048 z d):F928 z:=by
 have h:=pay ⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩ ⟨by decide,by decide,by decide,(uCg1 (P:=2048) (by decide))⟩
 dsimp only [F928,holds,coords,R928,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAzA (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F929 z:=by
 have h:=pay ⟨40000003000,40000003000,-39999997000,14665598443,18249581226,-32915179269,-19454822929,602620952,5960015932,120,516898034,200,22967305,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgy⟩⟩
 dsimp only [F929,holds,coords,R929,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCL7 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F930 z:=by
 have h:=pay ⟨38717187836,36038145641,-39999997000,8026177800,24730493703,-32756671103,-1650618020,0,8087457806,30995242319,732259644,3265364244,-18007603139,10,1132126749,0,449303211⟩ ⟨by decide,by decide,by decide,uCg3⟩
 dsimp only [F930,holds,coords,R930,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgp (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F931 z:=by
 have h:=pay ⟨40000003000,16341214572,-39999997000,9689104149,21744602718,31433706467,206204487,0,9476556034,120,1097540355,2195080901,-20094063849,4845650084,1531073502,0,206182762⟩ (807608346) ⟨by decide,by decide,by decide,uChJ⟩
 dsimp only [F931,holds,coords,R931,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgq (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤T0 16 z d+C*z.mix):F932 z:=by
 have h:=pay ⟨50000003000,50000003000,-47214168786,20573774918,18453357118,-39027116036,-5818416474,0,4707940323,5000,0,50000006000,-16147732412,2652531269,1562500000,541274433,182509688⟩ (442088528) ⟨by decide,by decide,by decide,uB7x⟩
 dsimp only [F932,holds,coords,R932,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgr (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤T0 512 z d+C*z.mix):F933 z:=by
 have h:=pay ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ (746032205) ⟨by decide,by decide,by decide,uCgg⟩
 dsimp only [F933,holds,coords,R933,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAzB (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤T0 2048 z d):F934 z:=by
 have h:=pay ⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩ ⟨by decide,by decide,by decide,(uChB (P:=2048) (by decide))⟩
 dsimp only [F934,holds,coords,R934,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAAw (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤T0 256 z d):F935 z:=by
 have h:=pay ⟨149575262208,149575262208,-419873515520,92387985840,117548771920,-209936757760,-57187276368,0,4073727925,144985747456,0,0,-62133052084,0,5909514496,117893546,4237923718⟩ ⟨by decide,by decide,by decide,uBR7⟩
 dsimp only [F935,holds,coords,R935,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzC (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F936 z:=by
 have h:=pay ⟨404487143022,315840841210,-377297391341,142348376383,106352149241,-109509867761,-142035131730,0,35369747836,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uChT⟩⟩
 dsimp only [F936,holds,coords,R936,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAzD (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F937 z:=by
 have h:=pay ⟨404315577830,315755069231,-303812053970,142075992713,106556994035,-35518996678,-142075986713,0,35518996678,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uChS⟩⟩
 dsimp only [F937,holds,coords,R937,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAT8 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤T0 16 z d+C*z.mix):F938 z:=by
 have h:=pay ⟨1261226765088,1261226765088,-1186755644160,415232635932,567549738372,-982782374304,-260005554148,69611097696,10368723011,0,0,0,-286442990784,0,39413336409,0,0⟩ (21464940858) ⟨by decide,by decide,by decide,uB7v⟩
 dsimp only [F938,holds,coords,R938,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzE (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F939 z:=by
 have h:=pay ⟨48595782181440,48595782181440,-81784100749184,13465480935724,27426569438868,-40892050374592,-12067777119508,0,4561084674908,81784100749184,743952391168,1096001290560,-13132816848238,0,855670904869,751417289778,1242646893238⟩ ⟨by decide,by decide,by decide,uBSg⟩
 dsimp only [F939,holds,coords,R939,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzF (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F940 z:=by
 have h:=pay ⟨714409930403648,714409930403648,-1301995009454720,241962165294188,409035339433172,-650997504727360,-21449742927508,0,175427333388497,1301995009454720,14548323296192,35848894991328,-383120178704458,86946883270548,32870232494305,11424013516956,14491147211758⟩ ⟨by decide,by decide,by decide,uBQf⟩
 dsimp only [F940,holds,coords,R940,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgs (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F941 z:=by
 have h:=pay ⟨1481648185170304,1481648185170304,-3745934364586432,1093734486230700,779232696062516,-1872967182293216,-387913698939604,0,140851345063102,2028185468637632,0,195659498561456,-686194123013740,107451698555506,58530224446663,78625447542046,14413125506730⟩ ⟨by decide,by decide,by decide,uBQn⟩
 dsimp only [F941,holds,coords,R941,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAT9 (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F942 z:=by
 have h:=pay ⟨5204537013636096,0,-17373441965995008,4363690714208268,4323030268789236,-8686720982997504,-840846299427828,0,2635898621782492,-23161715200,0,1741091984680704,-4101180009926755,1270110613619988,234017158117317,0,211685102269998⟩ ⟨by decide,by decide,by decide,uBQl⟩
 dsimp only [F942,holds,coords,R942,qval,coord]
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
theorem LF5268 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F5268 z:=by
 have h:=pay ⟨17178748,12111429,-10545416,5620871,6458650,-11572386,-7364018,325971,2648636,18951426,285021,-167538,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xu58k21⟩⟩
 dsimp only [F5268,holds,coords,R5268,qval,coord]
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
  rcases cost with ⟨C,I,x,s⟩|⟨C,I⟩|⟨C,I⟩|⟨C,I⟩|⟨C,I⟩
  ·have V:0≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqn (mix) C (by decide) with ⟨YC,P,YE,l⟩|⟨YC,P,YE,l,YK⟩
   ·rcases ubS h.q.hp (by decide) (10) with W|W
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·rcases h.ucJ with ⟨M,n⟩|⟨M,n⟩|⟨M,n,YB,YG⟩|⟨M,n,YB,YG⟩|⟨M,n,YB,YG⟩|⟨M,n,YB,YG⟩|⟨M,n,YB,YG⟩
      ·linarith only[A,B,O,E,K,J,S,d,ue,U,R,C,I,x,s,l,V,M]
      ·linarith only[A,B,E,D,h.q.hs,K,J,S,d,m,U,R,C,I,x,s,l,V]
      ·linarith only[A,B,E,K,J,S,m,ay,ez,R,C,I,x,s,l,V,Q,M,n,YB]
      ·linarith only[A,B,E,K,J,S,m,ay,ez,R,C,I,x,s,l,V,Q,M,n,YB]
      ·linarith only[A,B,E,K,J,S,m,ay,ez,R,C,I,x,s,l,V,Q,M,n,YB]
      ·linarith only[A,B,E,K,J,m,ay,ez,R,C,I,x,s,l,V,Q,M,n,YB,YG]
      ·rcases ubS h.q.hp (by decide) (0) with YD|YD
       ·linarith only[A,o,C,n,YB,YD]
       ·linarith only[A,B,E,K,J,d,m,ay,U,kz,C,I,x,s,l,V,Q,n,YG,YD]
     ·linarith only[A,B,E,D,K,J,S,YH,N,d,ya,U,R,C,I,x,s,l,V,Q]
    ·linarith only[A,B,E,YI,h.b0,h.so,J,h.pay.floor,m,uv,ez,az,C,I,x,s,l,V,W]
   ·linarith only[A,B,E,D,h.q.hs,K,S,YH,re,U,R,C,I,x,s,l,YK,V]
  ·have V:-512≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uhz (mix) C (by decide) with ⟨YC,P⟩|⟨YC,P,YE⟩
   ·rcases h.noGPay with W|⟨W,YJ⟩|W
    ·linarith only[A,O,D,YI,h.b0,h.so,az,hz.hw,C,W]
    ·linarith only[A,B,F,G,D,K,J,h.pay.floor,d,ez,U,R,az,hz.hw,C,I,P,V,YJ]
    ·rcases h.ucJ with ⟨Q,f⟩|⟨Q,f⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩
     ·linarith only[A,B,F,G,D,K,J,d,ez,U,R,az,hz.hw,C,I,P,V,W,f]
     ·linarith only[A,B,F,G,o,E,K,J,N,d,m,ez,U,C,I,P,V,W,f]
     ·linarith only[A,B,F,G,O,E,D,YA,K,J,N,m,R,C,I,P,V,Q,j]
     ·rcases h.zero67 with M|M|M|⟨M,n⟩|M|M|M
      ·linarith only[A,Q,M]
      ·linarith only[A,f,M]
      ·linarith only[A,B,F,G,O,E,D,YA,K,J,N,m,R,C,I,P,V,Q,M]
      ·linarith only[A,B,F,G,E,D,YA,K,J,N,m,R,hz.hw,C,I,P,V,Q,n]
      ·linarith only[A,B,F,G,E,D,YA,K,J,m,yn,ya,R,C,I,P,V,Q,j,M]
      ·linarith only[A,B,F,G,O,E,D,K,J,N,d,m,U,R,C,I,P,V,M]
      ·linarith only[A,B,F,G,O,E,D,YA,K,J,N,m,R,C,I,P,V,Q,M]
     ·linarith only[A,B,F,G,E,D,K,J,d,m,yn,ya,U,R,C,I,P,V,g,j]
     ·rcases h.zero67 with M|M|M|⟨M,n⟩|M|M|M
      ·linarith only[A,Q,M]
      ·linarith only[A,f,M]
      ·linarith only[A,B,F,G,O,E,D,YA,K,J,N,m,R,C,I,P,V,Q,M]
      ·linarith only[A,B,F,G,E,D,K,J,N,d,m,U,R,hz.hw,C,I,P,V,n]
      ·linarith only[A,B,F,G,O,E,K,J,d,m,U,R,hz.hw,C,I,P,V,j,M]
      ·linarith only[A,B,F,G,O,E,K,J,N,d,m,U,R,hz.hw,C,I,P,V,M]
      ·linarith only[A,B,F,G,O,E,K,J,N,d,m,U,R,hz.hw,C,I,P,V,M]
     ·rcases h.zero67 with M|M|M|⟨M,n⟩|M|M|M
      ·linarith only[A,Q,M]
      ·linarith only[A,f,M]
      ·linarith only[A,B,F,G,O,E,D,YA,K,J,N,m,R,C,I,P,V,Q,M]
      ·linarith only[A,B,F,G,E,D,K,J,N,d,m,U,R,hz.hw,C,I,P,V,n]
      ·linarith only[A,B,F,G,O,E,K,J,d,m,U,R,hz.hw,C,I,P,V,j,M]
      ·rcases step53 p (1238) with YD|YD
       ·linarith only[A,B,F,G,O,K,J,N,d,m,U,R,hz.hw,C,I,P,V,M,YD]
       ·linarith only[A,B,F,G,E,D,K,J,d,m,U,R,hz.hw,C,I,P,V,YD]
      ·linarith only[A,B,F,G,O,E,K,J,N,d,m,U,R,hz.hw,C,I,P,V,M]
   ·linarith only[A,B,F,G,D,K,um,m,rb,ez,U,R,hz.hw,C,I,P,YE,V]
  ·have V:-512≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨YC,P⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with W|⟨W,YJ⟩|W
   ·linarith only[A,O,D,YI,h.b0,h.so,az,hz.hw,C,W]
   ·linarith only[A,B,F,G,D,K,J,h.pay.floor,d,ez,U,R,az,hz.hw,C,I,P,V,YJ]
   ·rcases h.ucJ with ⟨Q,f⟩|⟨Q,f⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩|⟨Q,f,g,j⟩
    ·linarith only[A,B,F,G,D,K,J,d,ez,U,R,az,hz.hw,C,I,P,V,W,f]
    ·linarith only[A,B,F,G,o,E,K,J,N,d,m,ez,U,C,I,P,V,W,f]
    ·linarith only[A,B,F,G,O,E,D,YA,K,J,N,m,R,C,I,P,V,Q,j]
    ·linarith only[A,B,F,G,o,E,D,K,J,N,d,m,U,R,C,I,P,V,j]
    ·linarith only[A,B,F,G,E,D,K,J,d,m,yn,ya,U,R,C,I,P,V,g,j]
    ·linarith only[A,B,F,G,o,E,K,J,N,d,m,ez,U,C,I,P,V,W,j]
    ·linarith only[A,B,F,G,o,E,K,J,N,d,m,ez,U,C,I,P,V,W,j]
  ·have V:-512≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨YC,P⟩:=ugT (mix) C (by decide)
   linarith only[A,B,F,G,O,D,YI,K,J,um,m,rb,U,R,C,I,P,V]
  ·have V:-512≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqo (mix) C (by decide) with ⟨YC,P,YE⟩|⟨YC,P,YE⟩|⟨YC,P⟩
   ·rcases ubS h.q.hp (by decide) (31) with W|W
    ·linarith only[A,D,ez,YF,C,W]
    ·linarith only[A,B,F,E,K,J,S,YH,m,uv,ez,kz,YF,I,P,YE,V,W]
   ·linarith only[A,B,F,G,o,E,h.b0,h.so,S,m,uk,ez,YF,C,I,P,YE,V]
   ·rcases ubS h.q.hp (by decide) (63) with W|W
    ·linarith only[A,D,ez,YF,YC,W]
    ·rcases ubV hb0 (by decide) (-3) with Q|Q
     ·linarith only[A,B,F,G,o,E,K,J,S,m,uk,ez,kz,YF,I,P,V,Q]
     ·linarith only[A,B,F,G,E,K,J,S,m,uv,ez,kz,YF,I,P,V,W,Q]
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
  have U:-512≤yJ:=by norm_num[urn,dSpec] at jet;exact jet
  rcases cost with ⟨C,F⟩|⟨C,F⟩|⟨C,F,R⟩|⟨C,F,R⟩|⟨C,F⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨Q,N⟩|⟨Q,N,P⟩
   ·rcases hf with M|M
    ·linarith only[A,J,K,D,I,h.q.hK,h.bi,O,B,h.pay.floor,f,uk,V,S,W,lf,F,N,U,M]
    ·linarith only[A,J,K,D,I,o,n,m,O,E,B,f,d,g,V,S,C,F,N,U,M]
   ·rcases hf with M|M
    ·linarith only[A,J,K,D,I,n,m,O,E,l,s,V,S,W,F,Q,P,U,M]
    ·linarith only[A,J,K,D,I,o,n,m,O,E,B,f,d,g,V,S,C,F,P,U,M]
  ·obtain ⟨Q,N,P⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with M|M
   ·linarith only[A,J,K,D,I,n,m,O,E,l,s,V,S,W,C,F,P,U,M]
   ·rcases h.far1 S more C with j|j
    ·rcases ubS h.q.hp (by decide) (140) with x|x
     ·linarith only[A,J,o,n,m,O,E,B,f,d,g,V,S,W,C,F,P,U,M,j,x]
     ·linarith only[A,J,D,I,n,m,O,E,s,f,V,S,W,C,F,P,U,M,j,x]
    ·linarith only[A,J,K,D,I,o,n,m,O,E,B,f,d,g,V,C,F,P,U,M,j]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨Q,N,P⟩|⟨Q,N⟩
   ·linarith only[A,K,D,I,n,m,O,E,l,s,V,S,W,gr,C,R,N,P,U]
   ·linarith only[A,J,K,D,I,h.bi,O,B,h.pay.floor,s,f,V,S,W,hw,gr,R,Q,N,U]
  ·obtain ⟨Q,N⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,J,K,D,I,h.bi,O,B,h.pay.floor,s,f,V,S,W,hw,gr,C,R,N,U]
  ·obtain ⟨Q,N⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,J,K,D,I,h.bi,O,B,h.pay.floor,s,f,V,S,W,hw,gr,C,F,N,U]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=x;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step W with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 F
   simp only[urn,dSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75d1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩
   ·rcases nu with J|J
    ·rcases ubS h.q.hp (by decide) (134) with S|S
     ·linarith only[A,I,g,Q,P,K,B,N,j,m,n,W,V,hs,hL,hX,wx0,wx1,wx3,O,J,S]
     ·linarith only[A,I,C,E,Q,P,K,B,U,j,V,hs,hL,hX,F,wx0,wx1,wx3,O,J,S]
    ·linarith only[A,I,C,E,Q,P,K,B,s,U,W,V,hs,hL,hX,wx0,wx1,wx3,O,J]
   ·rcases nu with J|J
    ·linarith only[A,I,C,E,g,Q,P,K,B,N,j,m,n,W,hs,wx0,wx1,wx2,wx3,wx7,O,J]
    ·linarith only[A,I,C,E,Q,P,K,B,s,U,W,V,hs,wx0,wx1,wx2,wx3,wx7,O,J]
   ·rcases nu with J|J
    ·linarith only[A,I,C,E,g,Q,P,K,B,N,j,m,n,W,hs,wx0,wx1,wx2,wx3,wx7,O,J]
    ·linarith only[A,I,C,E,Q,P,K,B,s,U,W,V,hs,wx0,wx1,wx2,wx3,wx7,O,J]
   ·rcases nu with J|J
    ·linarith only[A,I,C,E,x,Q,P,K,B,U,o,m,n,V,hk,lmu,xmu,F,wx2,wx5,O,J]
    ·rcases step53 k (2) with S|S
     ·linarith only[A,I,C,E,x,Q,P,K,B,U,l,V,hk,F,wx0,wx1,wx2,wx5,O]
     ·linarith only[A,I,E,h.bi,K,h.pay.floor,U,j,o,rb,V,hk,rv,F,wx0,wx1,wx2,wx5,O,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have O:=rest3 (by omega)
   norm_num[urn,dSpec] at O
   rcases nu with f|f
   ·linarith only[A,C,E,Q,P,K,B,N,U,j,m,n,d,hs,hL,hX,lmu,F,y71,w71,O,f]
   ·linarith only[A,C,E,x,Q,P,K,B,U,o,d,V,hs,lmu,xmu,F,y71,w71,O,f]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YH⟩|⟨J,YH⟩|⟨J,YH⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,dSpec] at jm
   rcases one with ⟨C,K,R,YG⟩|⟨C,K,R⟩|⟨C,K,R⟩|⟨C,K⟩|⟨C,K,R,YG⟩|⟨C,K,R⟩|⟨C,K,R,_⟩|⟨C,K⟩
   ·have n:512≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,d,m,YK⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,g,YA,hg,hw,B,C]
   ·have n:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,d,m⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,g,YA,hg,hw,B,C]
   ·have n:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,d,m⟩:=uqj (extra) C (by decide)
    linarith only[A,D,F,I,g,YA,N,P,U,av,yn,ya,hg,l,hw,B,C,K,R,m,n]
   ·have n:1024≤yJ:=by clear * - jm C;omega
    have ineq:=ex rfl rfl J C
    obtain ⟨YF,d⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (116) with V|V
    ·rcases ubS h.q.hp (by decide) (115) with M|M
     ·linarith only[A,D,Q,F,I,g,YA,N,P,U,av,yn,ya,hg,l,B,C,K,n,ineq,M]
     ·linarith only[A,D,Q,F,E,O,g,YA,N,P,ut,av,l,B,J,C,K,n,ineq,M]
    ·linarith only[A,D,Q,F,E,O,g,YA,N,P,um,ut,l,J,C,K,n,ineq,V]
   ·have n:512≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,d,m,YK⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (102) with V|V
    ·rcases step53 i (0) with M|M
     ·linarith only[A,D,I,g,N,P,U,un,av,hg,B,la,C,K,R,YG,YK,n,V,M]
     ·linarith only[A,D,I,g,N,P,ut,av,yn,ya,hg,l,B,la,C,K,R,YG,YK,n,M]
    ·linarith only[A,D,E,O,g,YA,N,P,ut,av,l,B,J,C,K,R,YG,YK,n,V]
   ·have n:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,d,m⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (89) with V|V
    ·linarith only[A,D,Q,I,g,YA,N,P,U,av,yn,ya,hg,l,B,C,K,R,m,n,V]
    ·rcases h.ueM high with ⟨M,S⟩|M|⟨M,S,x,f⟩|⟨M,S,x,f⟩
     ·linarith only[A,D,Q,E,O,g,YA,N,P,av,l,B,J,C,K,R,m,n,V,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with s|s
      ·rcases step53 k (167) with o|o
       ·linarith only[A,D,Q,E,O,j,N,P,ut,av,l,B,J,C,K,R,m,n,V,M]
       ·linarith only[A,D,Q,E,O,j,N,P,U,av,l,B,J,C,K,R,m,n,V,o]
      ·linarith only[A,ya,M,s]
     ·rcases ubS h.q.hp (by decide) (90) with s|s
      ·linarith only[A,D,Q,I,g,YA,N,P,ut,hg,l,B,C,K,R,m,n,M,S,s]
      ·linarith only[A,D,Q,E,O,g,YA,N,P,ut,l,J,C,K,R,m,n,M,s]
     ·linarith only[A,D,Q,h.q.he.2,O,I,g,YA,N,h.pay.floor,ut,hg,B,C,K,R,m,n,M,x]
   ·have n:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,d,m,_⟩:=uiO (extra) C (by decide)
    rcases h.vCases with V|⟨V,YB,YQ,YP,YO,YN⟩
    ·rcases h.ubv high with ⟨M,S⟩|⟨M,S,x,f⟩|⟨M,S,x,f⟩|⟨M,S,x,f,YE⟩|⟨M,S,x,f,YE⟩
     ·linarith only[A,D,F,E,j,N,h.pay.floor,av,l,B,W,lm,J,C,K,R,m,n,V,S]
     ·rcases ubS h.q.hp (by decide) (85) with s|s
      ·rcases step53 i (0) with o|o
       ·linarith only[A,D,F,I,j,N,ut,yn,ya,hg,B,C,K,R,m,n,M,x,f,s,o]
       ·linarith only[A,D,F,I,j,N,ut,l,B,W,J,C,K,R,m,n,M,S,f,o]
      ·rcases h.ueM high with ⟨o,YI⟩|o|⟨o,YI,YJ,YD⟩|⟨o,YI,YJ,YD⟩
       ·linarith only[A,M,o]
       ·rcases step53 p (839) with YC|YC
        ·linarith only[A,D,F,I,j,N,ut,l,B,J,C,K,R,m,n,M,f,s,o,YC]
        ·linarith only[A,D,F,E,O,j,N,ut,B,J,C,K,R,m,n,V,M,s,o,YC]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YC|YC
        ·linarith only[A,ay,YI,YC]
        ·rcases step53 p (829) with YL|YL
         ·linarith only[A,D,F,j,N,ut,l,B,J,C,K,R,m,n,V,M,S,s,YD,YL]
         ·linarith only[A,D,F,E,O,j,N,ut,ya,B,J,C,K,R,m,n,V,M,S,YC,YL]
       ·linarith only[A,D,F,O,j,N,ut,B,J,C,K,R,m,n,V,M,S,s,YJ,YD]
     ·rcases ubS h.q.hp (by decide) (85) with s|s
      ·rcases step53 i (0) with o|o
       ·linarith only[A,D,F,j,N,ut,yn,ya,B,lm,J,C,K,R,m,n,V,M,f,s,o]
       ·linarith only[A,h.q.he.2,V,S,o]
      ·rcases h.ueM high with ⟨o,YI⟩|o|⟨o,YI,YJ,YD⟩|⟨o,YI,YJ,YD⟩
       ·linarith only[A,M,o]
       ·linarith only[A,O,B,J,V,S,x,s,o]
       ·linarith only[A,D,F,O,j,N,ut,B,J,C,K,R,m,n,V,M,S,s,YJ,YD]
       ·linarith only[A,D,F,O,j,N,ut,B,YM,J,C,K,R,m,n,V,M,S,s,YD]
     ·rcases ubS h.q.hp (by decide) (86) with s|s
      ·linarith only[A,D,F,E,I,j,N,ut,l,B,lm,J,C,K,R,m,n,M,S,f]
      ·linarith only[A,D,F,E,j,N,ut,l,B,YM,J,C,K,R,m,n,V,M,f,s]
     ·linarith only[A,D,F,E,I,j,N,ut,l,B,lm,J,C,K,R,m,n,M,S,f]
    ·rcases h.ubv high with ⟨M,S⟩|⟨M,S,x,f⟩|⟨M,S,x,f⟩|⟨M,S,x,f,YE⟩|⟨M,S,x,f,YE⟩
     ·linarith only[A,YO,M]
     ·linarith only[A,D,F,O,j,N,U,l,B,W,J,C,K,R,m,n,V,YB,YN,f]
     ·linarith only[A,h.q.he.2,O,W,V,YB,x]
     ·linarith only[A,l,W,V,YB,S]
     ·linarith only[A,l,W,V,YB,S]
   ·have n:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YF,d⟩:=ued (extra) C (by decide)
    rcases se J C with ⟨V,YB⟩|V
    ·simp only at YB
     rcases h.ubv high with ⟨M,S⟩|⟨M,S,x,f⟩|⟨M,S,x,f⟩|⟨M,S,x,f,YE⟩|⟨M,S,x,f,YE⟩
     ·linarith only[A,D,Q,F,E,O,j,N,h.pay.floor,av,l,B,W,lm,J,C,d,YB,n,S]
     ·linarith only[A,D,Q,F,E,O,I,j,N,ut,B,W,J,C,d,YB,n,M,S,f]
     ·linarith only[A,D,Q,F,O,j,N,ut,l,W,YM,lm,J,C,d,YB,n,M,S,f]
     ·linarith only[A,D,Q,F,E,I,j,N,ut,l,B,lm,J,C,d,YB,n,M,S,f]
     ·linarith only[A,D,Q,F,E,I,j,N,ut,l,B,lm,J,C,d,YB,n,M,S,f]
    ·rcases h.ubv high with ⟨M,S⟩|⟨M,S,x,f⟩|⟨M,S,x,f⟩|⟨M,S,x,f,YE⟩|⟨M,S,x,f,YE⟩
     ·linarith only[A,D,Q,F,E,O,j,N,h.pay.floor,av,l,B,W,lm,J,K,d,V,n,S]
     ·linarith only[A,D,Q,F,E,O,I,j,N,ut,B,W,J,K,d,V,n,M,S,f]
     ·linarith only[A,D,Q,F,O,j,N,ut,l,W,YM,lm,J,K,d,V,n,M,S,f]
     ·linarith only[A,D,Q,F,E,I,j,N,ut,l,B,lm,J,K,d,V,n,M,S,f]
     ·linarith only[A,D,Q,F,E,I,j,N,ut,l,B,lm,J,K,d,V,n,M,S,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   linarith only[A,Q,F,E,O,I,g,YA,N,P,U,av,yn,ya,B,W,J,YH,y,y2,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   linarith only[A,Q,F,E,O,I,g,YA,N,P,U,av,yn,ya,cm,B,W,J,y,y2,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   linarith only[A,Q,F,E,O,I,g,YA,N,P,U,av,yn,ya,B,W,J,YH,y,y2,n]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5200j (z:Site74) (J:ℚ) (b:J+512≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5200 z:=by
 have h:=pay ⟨2797466046,2727791061,-2226433684,410609680,1429818626,-1840428166,-277554577,0,4000000010,4000000010,46449991,576131994,-834384455,211338306,77777441,90590,24923133⟩ (49748594) (101637) ⟨by decide,by decide,by decide,jet75d296k146⟩
 dsimp only [F5200,holds,coords,R5200,qval,coord]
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
  rcases cost with ⟨D,G,I,m⟩|⟨D,G,I,m,YB⟩|⟨D,G⟩|⟨D,G,I⟩|⟨D,G⟩|⟨D,G,I⟩|⟨D,G,I⟩|⟨D,G⟩
  ·rcases h.ucJ with ⟨M,V⟩|⟨M,V⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩
   ·linarith only[B,A,F,j,C,re,ue,yn,YE,R,D,I,m,M]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
    ·rcases h.neg hz with S|⟨S,l⟩
     ·rcases step53 i (0) with YF|YF
      ·linarith only[B,A,F,j,C,s,f,yn,R,D,I,m,S,YF]
      ·rcases step53 k (-1) with YH|YH
       ·linarith only[B,A,J,P,j,C,O,uk,yn,o,D,I,m,YH]
       ·linarith only[B,J,F,C,s,f,yn,o,D,I,m,S,YF,YH]
     ·linarith only[B,W,F,C,s,f,ue,yn,YE,YG,D,I,m,S]
    ·rcases h.vCases with S|⟨S,l,YD,YI,YK,YJ⟩
     ·rcases step53 e (0) with YF|YF
      ·rcases step53 k (-1) with YH|YH
       ·linarith only[B,A,J,P,j,C,s,f,D,I,m,U,YF,YH]
       ·linarith only[B,F,j,C,N,s,f,ya,D,I,m,U,S,YF,YH]
      ·linarith only[B,W,A,F,C,re,s,f,R,D,I,m,U,YF]
     ·linarith only[ya,U,l]
   ·linarith only[B,K,W,A,F,C,s,f,g,R,D,I,m,V,d]
   ·linarith only[B,K,W,A,F,C,s,f,g,R,D,I,m,V,d]
   ·linarith only[B,K,W,A,F,C,s,f,g,R,D,I,m,V,d]
   ·linarith only[B,A,F,C,s,f,g,o,R,D,I,m,V,d,YA]
   ·linarith only[B,A,F,j,s,f,g,o,R,D,I,m,V,d,YA]
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with M|M
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with U|U
    ·rcases h.ucJ with ⟨S,l⟩|⟨S,l⟩|⟨S,l,YD,YI⟩|⟨S,l,YD,YI⟩|⟨S,l,YD,YI⟩|⟨S,l,YD,YI⟩|⟨S,l,YD,YI⟩
     ·linarith only[B,A,F,j,C,re,ue,yn,YE,R,D,I,YB,S]
     ·linarith only[B,A,P,F,C,re,s,f,ue,yn,R,D,I,YB]
     ·linarith only[B,K,W,A,F,C,s,f,g,R,D,I,YB,l,YD]
     ·linarith only[B,K,W,A,F,C,s,f,g,R,D,I,YB,l,YD]
     ·linarith only[B,K,W,A,F,C,s,f,g,R,D,I,YB,l,YD]
     ·linarith only[B,A,F,C,s,f,g,o,R,D,I,YB,l,YD,YI]
     ·linarith only[B,A,F,j,s,f,g,o,R,D,I,YB,l,YD,YI]
    ·linarith only[B,K,A,F,C,O,N,f,ya,o,R,D,I,YB,U]
   ·linarith only[B,K,W,F,j,C,O,N,f,ya,o,D,I,YB,M]
  ·rcases h.noGPay with M|⟨M,V⟩|M
   ·rcases h.ucJ with ⟨U,x⟩|⟨U,x⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩
    ·linarith only[B,E,Q,P,h.q.ha,F,C,av,yn,o,R,hz.hw,D,G,x]
    ·linarith only[B,E,A,J,j,C,N,s,f,g,o,D,G,M,x]
    ·linarith only[B,E,Q,A,F,C,N,s,f,g,o,R,D,G,n]
    ·linarith only[B,E,A,J,P,F,N,s,f,g,o,R,D,G,n]
    ·linarith only[B,E,Q,A,F,s,f,g,o,R,az,D,G,YC,n]
    ·linarith only[B,E,A,J,P,F,N,s,f,g,o,D,G,M,n]
    ·rcases h.zero67 with S|S|S|⟨S,l⟩|S|S|S
     ·linarith only[U,S]
     ·linarith only[x,S]
     ·linarith only[B,E,Q,A,F,N,s,f,g,o,R,D,G,n,S]
     ·linarith only[B,E,A,J,P,F,N,s,f,g,R,hz.hw,D,G,l]
     ·linarith only[B,E,A,J,P,F,s,f,g,R,hz.hw,D,G,n,S]
     ·linarith only[B,E,A,J,P,F,N,s,f,g,R,hz.hw,D,G,S]
     ·linarith only[B,E,Q,A,J,P,F,N,s,f,g,R,D,G,S]
   ·linarith only[B,E,Q,P,F,C,av,yn,o,R,az,hz.hw,D,G,V]
   ·rcases h.ucJ with ⟨U,x⟩|⟨U,x⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩|⟨U,x,YC,n⟩
    ·linarith only[B,E,Q,A,F,yn,g,o,YE,az,hz.hw,D,G,M,x]
    ·linarith only[B,E,Q,P,F,N,s,f,g,o,YE,D,G,M,x]
    ·linarith only[B,E,Q,A,F,C,N,s,f,g,o,R,D,G,n]
    ·linarith only[B,E,A,J,P,F,N,s,f,g,o,R,D,G,n]
    ·linarith only[B,E,Q,A,F,s,f,g,o,R,az,D,G,YC,n]
    ·linarith only[B,E,J,F,N,s,f,g,o,YE,R,D,G,M,n]
    ·linarith only[B,E,J,P,F,N,s,f,g,o,YE,R,D,G,n]
  ·rcases h.noGPay with M|⟨M,V⟩|M
   ·linarith only[B,E,A,P,h.q.ha,F,C,O,re,f,yn,R,D,I,M]
   ·linarith only[B,E,Q,P,F,C,av,yn,o,R,az,hz.hw,D,I,V]
   ·linarith only[B,E,Q,A,P,F,O,f,yn,o,R,az,D,I,M]
  ·rcases h.noGPay with M|⟨M,V⟩|M
   ·linarith only[B,E,A,J,F,C,O,f,g,o,az,hz.hw,D,G,M]
   ·linarith only[B,E,A,J,P,F,h.pay.floor,av,yn,o,az,hz.hw,D,G,V]
   ·linarith only[B,E,A,J,F,O,f,yn,o,YE,az,hz.hw,D,G,M]
  ·rcases ubS h.q.hp (by decide) (3) with M|M
   ·linarith only[A,o,YG,D,M]
   ·linarith only[B,W,F,j,C,O,f,yn,g,o,az,D,G,I,M]
  ·linarith only[B,E,K,W,F,j,C,O,f,yn,o,YG,D,I]
  ·rcases h.ucJ with ⟨M,V⟩|⟨M,V⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩|⟨M,V,d,YA⟩
   ·rcases h.uCases with U|⟨U,x,YC,n,YL⟩
    ·linarith only[B,E,K,W,F,j,C,yn,o,YG,D,G,M,U]
    ·linarith only[B,E,Q,F,C,uv,uk,g,o,YG,D,G,V,U,YC]
   ·rcases ubS h.q.hp (by decide) (7) with U|U
    ·linarith only[A,o,YG,D,U]
    ·rcases ubV hb0 (by decide) (-3) with S|S
     ·linarith only[B,E,K,W,F,j,C,s,f,yn,o,YG,G,S]
     ·linarith only[B,E,h.b0,F,j,C,s,f,yn,g,o,G,V,U,S]
   ·linarith only[B,E,K,W,F,j,C,s,f,g,o,D,G,V,d]
   ·linarith only[B,E,K,A,F,j,s,f,g,o,D,G,V,d,YA]
   ·linarith only[B,E,K,W,F,j,C,s,f,g,o,D,G,V,d]
   ·linarith only[B,E,K,A,F,j,s,f,g,o,D,G,V,d,YA]
   ·linarith only[B,E,K,A,F,j,s,f,g,o,D,G,V,d,YA]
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
  rcases ucN cost hp with ⟨E,D⟩|⟨E,D,J⟩|⟨E,D,J⟩|⟨E,D⟩
  ·rcases hf with F|F
   ·linarith only[I,C,K,f,P,W,B,A,R,j,M,O,N,D,F]
   ·linarith only[I,C,h.q.hv.1,h.q.ha,h.b0,P,W,B,A,S,M,O,N,E,D,F]
  ·rcases hf with F|F
   ·linarith only[I,C,K,f,P,W,B,A,R,M,O,N,D,J,F]
   ·linarith only[I,C,h.q.hv.1,h.q.ha,h.b0,P,W,B,A,S,M,O,N,D,J,F]
  ·rcases hf with F|F
   ·linarith only[I,C,K,f,P,W,B,A,R,M,O,N,E,J,F]
   ·rcases h.vCases with Q|⟨Q,V,s,o,n,U⟩
    ·linarith only[I,K,h.q.ha,P,B,A,R,M,O,N,ef,her,E,J,F,Q]
    ·linarith only[I,C,K,P,W,B,A,M,O,N,E,J,F,Q,V,U]
  ·linarith only[I,C,K,P,A,h.pay.floor,R,S,M,O,m,hw,gr,her,E,D]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step W with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨K,Q⟩|⟨K,Q,N,U⟩|⟨K,Q,N,U⟩|⟨K,Q,N⟩
   ·rcases nu with E|E
    ·rcases ubS h.q.hp (by decide) (17) with P|P
     ·linarith only[D,C,V,g,h.b0,J,I,B,A,S,R,W,hk,hX,K,Q,E]
     ·linarith only[D,O,h.b0,J,I,B,A,S,R,ie,hk,hX,F,Q,P]
    ·linarith only[D,C,f,O,J,I,B,A,S,R,W,hk,hX,K,Q,E]
   ·rcases nu with E|E
    ·linarith only[D,C,V,g,h.b0,J,I,B,A,S,R,W,hk,K,N,U,E]
    ·linarith only[D,C,f,O,J,I,B,A,S,R,W,hk,K,N,U,E]
   ·rcases nu with E|E
    ·linarith only[D,C,V,g,h.b0,J,I,B,A,S,R,W,hk,K,N,U,E]
    ·linarith only[D,C,f,O,J,I,B,A,S,R,W,hk,K,N,U,E]
   ·rcases nu with E|E
    ·rcases h.cash67 with P|⟨P,x⟩
     ·linarith only[D,C,J,I,B,j,un,S,s,n,R,hs,rv,xmu,F,N,E]
     ·linarith only[D,J,I,B,j,s,n,R,ay,hk,rv,xmu,F,N,E,P,x]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[D,J,I,B,A,j,S,ur,n,R,hs,rv,F,Q,N]
     ·rcases uca nuq with m|⟨m,YA⟩
      ·linarith only[D,C,f,O,J,I,B,A,S,hk,F,Q,N,E,P,m]
      ·linarith only[D,f,J,I,B,A,h.limit,j,S,l,hk,rv,F,Q,N,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with K|K
   ·linarith only[C,V,g,J,I,B,A,s,R,o,hk,hs,hX,xmu,F,y,K]
   ·rcases uca nuq with E|⟨E,d⟩
    ·linarith only[C,O,J,I,B,A,S,R,o,hk,hs,xmu,F,y,K,E]
    ·linarith only[J,I,B,A,j,S,n,R,o,hk,rv,xmu,F,y,K,d]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YA⟩|⟨F,YA⟩|⟨F,YA⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨K,S,N,YF⟩|⟨K,S,N⟩|⟨K,S,N⟩|⟨K,S⟩|⟨K,S,N,YF⟩|⟨K,S,N⟩|⟨K,S,N,_⟩|⟨K,S⟩
   ·linarith only[C,D,l,YC,j,hg,hw,A,K]
   ·linarith only[C,D,l,YC,j,hg,hw,A,K]
   ·linarith only[J,E,B,C,D,j,I,Q,m,s,hg,hw,A,la,K,N]
   ·linarith only[J,E,B,C,YC,M,I,Q,m,av,s,hg,A,la,K,S]
   ·rcases ubS h.q.hp (by decide) (12) with O|O
    ·linarith only[J,B,C,D,j,I,Q,av,s,hg,A,la,K,N,YF,O]
    ·linarith only[J,B,h.q.hi,M,j,I,Q,av,s,hg,A,la,K,N,YF,O]
   ·rcases ubS h.q.hp (by decide) (11) with O|O
    ·rcases h.cash67 with U|⟨U,R⟩
     ·linarith only[J,B,C,l,YC,M,I,n,m,s,hg,A,la,K,S,N]
     ·linarith only[J,B,C,YC,M,j,I,av,s,hg,A,la,K,S,N,U]
    ·rcases h.cash67 with U|⟨U,R⟩
     ·linarith only[J,h.q.hi,M,j,I,n,m,uv,x,ie,A,F,K,S,N,O]
     ·rcases step53 i (0) with f|f
      ·linarith only[J,YC,M,j,I,uv,av,x,ie,A,F,K,S,N,O,U]
      ·linarith only[J,C,M,j,um,x,ie,A,F,K,S,N,O,U,R,f]
   ·rcases h.vCases with O|⟨O,g,YI,YU,YO,YN⟩
    ·rcases h.ubv high with ⟨U,R⟩|⟨U,R,W,V⟩|⟨U,R,W,V⟩|⟨U,R,W,V,YD⟩|⟨U,R,W,V,YD⟩
     ·rcases h.cash67 with f|⟨f,YL⟩
      ·linarith only[U,f]
      ·linarith only[J,E,h.q.he.1,M,av,s,x,ie,A,d,F,K,N,O,U,YL]
     ·rcases step53 p (53) with f|f
      ·linarith only[J,E,B,C,D,M,n,m,s,A,F,K,N,R,V,f]
      ·rcases h.ueM high with ⟨YH,YG⟩|YH|⟨YH,YG,YM,YK⟩|⟨YH,YG,YM,YK⟩
       ·linarith only[U,YH]
       ·linarith only[J,E,B,C,l,M,n,m,s,A,P,F,K,N,W,f]
       ·linarith only[J,E,D,M,n,m,x,A,F,K,N,O,R,W,YG,YK]
       ·linarith only[J,E,D,M,n,m,x,A,F,K,N,O,R,W,YG,YK]
     ·linarith only[J,E,B,M,n,m,x,A,high.w5,d,F,K,N,O,R,V]
     ·linarith only[J,E,C,D,M,n,m,x,ie,A,d,F,K,N,R,V]
     ·linarith only[J,E,C,D,M,n,m,x,ie,A,d,F,K,N,R,V]
    ·rcases h.ubv high with ⟨U,R⟩|⟨U,R,W,V⟩|⟨U,R,W,V⟩|⟨U,R,W,V,YD⟩|⟨U,R,W,V,YD⟩
     ·linarith only[YO,U]
     ·linarith only[J,E,B,D,M,Q,s,A,P,F,K,N,O,g,YN,V]
     ·linarith only[B,h.q.hi,P,O,g,W]
     ·linarith only[ie,P,O,g,R]
     ·linarith only[ie,P,O,g,R]
   ·rcases se F K with ⟨O,g⟩|O
    ·simp only at g
     rcases h.ubv high with ⟨U,R⟩|⟨U,R,W,V⟩|⟨U,R,W,V⟩|⟨U,R,W,V,YD⟩|⟨U,R,W,V,YD⟩
     ·linarith only[J,E,C,D,M,h.pay.floor,av,s,ie,A,P,d,F,K,S,R]
     ·linarith only[J,E,B,D,l,M,n,m,s,A,P,F,K,S,R,V]
     ·rcases h.vCases with f|⟨f,YL,YT,YS,YR,YQ⟩
      ·linarith only[J,E,B,M,n,m,x,A,high.w5,d,F,K,S,R,V,f]
      ·linarith only[B,h.q.hi,P,W,f,YL]
     ·linarith only[J,E,C,D,M,n,m,x,ie,A,d,F,K,S,R,V]
     ·linarith only[J,E,B,C,M,n,m,x,ie,A,d,F,K,S,R,V]
    ·linarith only[J,E,B,C,D,M,Q,h.pay.floor,av,s,A,P,d,F,S,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[E,B,D,M,I,Q,m,av,s,A,P,d,la,F,YA,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨YE,o⟩|⟨YE,o,YJ,YB⟩|⟨YE,o,YJ,YB⟩|⟨YE,o,YJ,YB,YP⟩|⟨YE,o,YJ,YB,YP⟩
   ·linarith only[E,B,D,M,j,I,av,s,cm,A,P,d,la,F,y,YE]
   ·linarith only[E,B,C,l,M,I,n,m,s,cm,P,d,la,F,y,o]
   ·rcases hb3 F with O|⟨O,g,YI⟩|O
    ·linarith only[E,B,C,YC,j,I,h.pay.floor,n,m,x,cm,A,F,y,YJ,O]
    ·linarith only[B,C,l,YC,M,I,n,m,s,cm,A,la,F,y,O,YI]
    ·linarith only[E,B,M,n,m,x,cm,ie,A,P,high.w5,d,F,y,YB,O]
   ·linarith only[E,C,D,M,j,I,n,m,x,cm,ie,A,d,F,y,o]
   ·rcases hb3 F with O|⟨O,g,YI⟩|O
    ·linarith only[E,B,C,YC,j,n,m,x,cm,ie,A,F,y,o,YB,O]
    ·linarith only[B,C,j,I,n,m,x,cm,ie,A,d,F,y,o,O,YI]
    ·linarith only[E,C,D,M,n,m,x,cm,ie,A,d,F,y,o,YB,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[E,B,D,M,I,Q,m,av,s,cm,A,P,d,la,YA,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5146 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F5146 z:=by
 have h:=pay ⟨4579036,2124487,-3933928,1063709,2138923,-3202492,-1043789,93653,288898,1966984,85366,742693,-826113,0,0,37087,119162⟩ ⟨by decide,by decide,by decide,cast75xh477k2⟩
 dsimp only [F5146,holds,coords,R5146,qval,coord]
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
theorem LF5255 (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F5255 z:=by change (0:ℚ)≤0;exact le_rfl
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
  rcases cost with ⟨D,C,U,S⟩|⟨D,C⟩|⟨tn71,C⟩
  ·rcases h.uCases with P|⟨P,d,YD,YC,YB⟩
   ·rcases h.ucJ with ⟨I,N⟩|⟨I,N⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩
    ·linarith only[A,B,h.q.hs,K,ue,W,O,o,D,C,U,S,P,I]
    ·linarith only[A,B,h.q.hs,K,M,ue,W,O,o,D,C,U,S,P]
    ·linarith only[A,B,K,h.so,M,W,m,O,D,C,U,S,P,N,Q]
    ·linarith only[A,B,K,h.so,M,W,m,O,D,C,U,S,P,N,Q]
    ·linarith only[A,B,K,h.so,M,W,m,O,D,C,U,S,P,N,Q]
    ·linarith only[A,B,K,h.so,M,W,m,O,D,C,U,S,P,N,Q]
    ·linarith only[A,B,K,h.so,M,W,m,O,D,C,U,S,P,N,Q]
   ·linarith only[A,h.q.he.2,B,K,g,uk,m,n,az,D,C,U,S,P,d]
  ·rcases h.noGPay with P|⟨P,d⟩|P
   ·linarith only[A,G,F,E,J,h.q.hv.2,K,um,j,m,O,az,D,C,P]
   ·linarith only[A,G,F,E,B,J,R,K,ur,W,O,D,C,P]
   ·rcases h.ucJ with ⟨I,N⟩|⟨I,N⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩|⟨I,N,Q,f⟩
    ·linarith only[A,G,F,E,B,R,K,ur,W,O,hz.hw,D,C,I]
    ·linarith only[A,G,F,B,K,h.limit,l,j,g,m,s,n,D,C,N]
    ·linarith only[A,G,F,E,B,J,R,K,j,W,O,D,C,I]
    ·rcases h.zero67 with V|V|V|⟨V,YA⟩|V|V|V
     ·linarith only[I,V]
     ·linarith only[N,V]
     ·linarith only[A,G,F,E,B,K,l,j,W,n,O,hz.hw,D,C]
     ·linarith only[A,G,F,E,B,J,R,K,j,W,O,D,C,I]
     ·linarith only[A,G,F,E,B,J,R,K,j,W,O,D,C,I]
     ·linarith only[A,G,F,E,B,J,R,K,j,W,O,D,C,I]
     ·linarith only[A,G,F,E,B,J,R,K,j,W,O,D,C,I]
    ·linarith only[A,G,F,E,B,J,R,K,j,W,O,D,C,I]
    ·linarith only[A,G,F,E,B,J,R,K,j,W,O,D,C,I]
    ·linarith only[A,G,F,E,B,J,K,l,j,W,n,O,D,C]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases ubS h.q.hp (by decide) (7) with P|P
   ·linarith only[J,s,x,tf,P]
   ·rcases ubV hb0 (by decide) (-2) with I|I
    ·linarith only[A,G,F,h.q.he.2,B,K,j,uk,W,s,o,x,C,I]
    ·rcases h.cash67 with V|⟨V,YA⟩
     ·linarith only[A,G,F,B,h.b0,h.so,j,W,s,o,C,P,I,V]
     ·linarith only[A,G,F,B,K,g,av,uk,m,s,o,C,P,I,V]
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
  rcases cost with ⟨B,A⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·rcases more (by omega) with D|D
    ·linarith only[O,N,C,M,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pole.1,J,P,I,F,A,E,D]
    ·linarith only[O,N,C,M,h.b0,h.so,R,Q,J,S,I,F,K,B,A,D]
   ·linarith only[O,N,C,M,h.b0,h.so,h.pay.pole.1,U,J,V,P,I,F,K,A,E]
  ·linarith only[O,N,C,M,h.b0,h.so,R,Q,J,S,I,F,K,gr,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,I⟩|⟨E,I,K,O⟩|⟨E,I,K,O⟩|⟨E,I,K⟩
   ·rcases nu with C|C
    ·linarith only[F,A,D,S,V,R,N,B,P,U,Q,hk,hL,hX,E,I,C]
    ·linarith only[F,A,D,R,N,W,j,P,m,Q,f,hk,hL,hX,E,I,C]
   ·rcases nu with C|C
    ·linarith only[F,A,D,S,V,R,N,B,P,U,Q,hk,E,I,K,O,C]
    ·linarith only[F,A,D,R,N,W,j,P,m,Q,f,hk,E,I,K,O,C]
   ·rcases nu with C|C
    ·linarith only[F,A,D,S,V,R,N,B,P,U,Q,hk,E,I,K,O,C]
    ·linarith only[F,A,D,R,N,W,j,P,m,Q,f,hk,E,I,K,O,C]
   ·rcases nu with C|C
    ·linarith only[F,A,D,V,R,N,B,P,n,U,Q,f,hk,lmu,xmu,K,C]
    ·linarith only[F,A,D,h.bi,N,B,W,s,U,hk,rv,J,E,I,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[A,D,S,V,R,N,B,P,n,U,o,hs,lmu,xmu,J,y,E]
   ·rcases uca nuq with C|⟨C,x⟩
    ·linarith only[A,D,h.bi,W,j,P,m,o,f,hk,hs,lmu,xmu,J,y,E,C]
    ·linarith only[A,D,N,W,s,n,U,o,hk,hs,rv,xmu,J,y,E,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with K|⟨K,n⟩|⟨K,n⟩|⟨K,n⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,I,J,m⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩|⟨D,I,J,m⟩|⟨D,I,J⟩|⟨D,I,J,_⟩|⟨D,I⟩
   ·linarith only[E,YD,U,R,S,l,hw,A,D]
   ·linarith only[E,YD,U,R,S,l,hw,A,D]
   ·linarith only[B,M,E,U,R,S,O,s,o,l,x,hw,A,D,I,J]
   ·rcases ubS h.q.hp (by decide) (28) with P|P
    ·linarith only[B,Q,M,E,U,R,S,O,s,o,l,A,la,D,I,P]
    ·rcases h.cash67 with N|⟨N,YA⟩
     ·linarith only[B,Q,M,F,C,R,S,g,o,x,K,D,I,P,N]
     ·linarith only[B,Q,M,F,C,E,R,S,s,o,A,K,D,I,P,N]
   ·rcases ubS h.q.hp (by decide) (25) with P|P
    ·linarith only[B,E,U,R,S,O,s,o,l,A,la,D,I,J,m,P]
    ·rcases h.ueM high with ⟨N,YA⟩|N|⟨N,YA,YC,YG⟩|⟨N,YA,YC,YG⟩
     ·linarith only[B,F,C,R,S,s,ay,x,A,K,D,I,J,m,P,N]
     ·linarith only[B,F,C,V,g,s,o,x,A,K,D,I,J,m,P,N]
     ·linarith only[B,F,C,E,R,S,g,ay,l,A,D,I,J,m,N,YA]
     ·linarith only[B,h.q.he.2,C,E,R,S,g,ay,l,A,D,I,J,m,N,YC]
   ·rcases ubS h.q.hp (by decide) (22) with P|P
    ·rcases step53 i (0) with N|N
     ·linarith only[B,Q,E,U,R,O,s,o,l,A,la,D,I,J,P,N]
     ·linarith only[B,Q,E,R,S,g,s,o,l,x,A,la,D,I,J,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·rcases h.cash67 with W|⟨W,YI⟩
      ·linarith only[B,Q,F,C,V,g,ay,x,A,K,D,I,J,P,N,W]
      ·linarith only[B,Q,F,C,V,s,ay,x,A,K,D,I,J,P,N,W]
     ·rcases h.cash67 with W|⟨W,YI⟩
      ·linarith only[B,Q,F,C,E,R,S,g,ya,l,A,D,I,J,N,W]
      ·rcases h.uCases with YF|⟨YF,YN,YH,YM,YL⟩
       ·linarith only[B,Q,F,C,R,S,ya,l,A,D,I,J,P,N,W,YF]
       ·linarith only[B,Q,F,C,E,R,S,uv,ay,l,A,D,I,J,W,YH]
   ·rcases h.ubv high with ⟨P,j⟩|⟨P,j,d,YE⟩|⟨P,j,d,YE⟩|⟨P,j,d,YE,YJ⟩|⟨P,j,d,YE,YJ⟩
    ·rcases h.uCases with N|⟨N,YA,YC,YG,YO⟩
     ·rcases ubS h.q.hp (by decide) (21) with W|W
      ·linarith only[B,M,C,V,un,s,o,A,f,lm,K,D,I,J,P,W]
      ·linarith only[B,M,C,V,ay,x,A,high.w5,lm,K,D,I,J,P,N,W]
     ·linarith only[B,M,F,C,V,uv,ay,A,lm,K,D,I,J,P,N,YC]
    ·rcases ubS h.q.hp (by decide) (21) with N|N
     ·linarith only[B,M,V,un,g,s,o,l,A,f,lm,D,I,J,d,N]
     ·rcases step53 p (199) with W|W
      ·linarith only[B,M,C,V,g,ay,x,A,K,D,I,J,P,j,d,N]
      ·linarith only[B,M,C,V,g,ay,x,A,K,D,I,J,P,j,d,N]
    ·linarith only[B,M,C,V,g,o,ay,A,f,lm,K,D,I,J,P,j]
    ·rcases ubS h.q.hp (by decide) (21) with N|N
     ·linarith only[E,YD,l,x,A,lm,j,N]
     ·linarith only[B,M,C,V,g,ay,x,A,lm,K,D,I,J,P,d,N]
    ·rcases ubS h.q.hp (by decide) (21) with N|N
     ·linarith only[E,YD,l,x,A,lm,j,N]
     ·linarith only[B,M,C,V,g,ay,x,A,lm,K,D,I,J,P,d,N]
   ·rcases se K D with ⟨P,j⟩|P
    ·simp only at j
     linarith only[B,Q,M,F,C,V,g,s,o,x,A,f,lm,K,D,j]
    ·linarith only[B,Q,M,F,C,V,g,s,o,x,A,f,lm,K,I,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with YB|⟨YB,YK⟩|YB
   ·linarith only[Q,M,F,C,E,U,R,S,O,s,o,A,K,n,y,YB]
   ·linarith only[M,F,C,E,U,R,S,O,s,o,A,K,n,y,YB,YK]
   ·linarith only[Q,M,F,C,V,g,s,o,x,A,f,lm,K,n,y,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,M,F,C,E,U,R,S,O,s,o,cm,A,f,K,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,M,F,C,E,U,R,S,O,s,o,A,f,K,n,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5238 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F5238 z:=by
 have h:=pay ⟨52694994,48852261,-47002319,18233823,20425186,-19472924,-8324720,3441145,6201091,38455643,0,-3676910,-13872373,0,1239811,586054,238502⟩ ⟨by decide,by decide,by decide,cast75xp160k0⟩
 dsimp only [F5238,holds,coords,R5238,qval,coord]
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
  rcases cost with K|K|K
  ·rcases h.cash67 with U|⟨U,g⟩
   ·rcases h.neg hz with P|⟨P,d⟩
    ·rcases h.ucJ with ⟨F,D⟩|⟨F,D⟩|⟨F,D,J,L⟩|⟨F,D,J,L⟩|⟨F,D,J,L⟩|⟨F,D,J,L⟩|⟨F,D,J,L⟩
     ·linarith only[U,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
      ·rcases ubS h.q.hp (by decide) (0) with R|R
       ·linarith only[C,E,B,G,m,A,N,M,W,I,K,R]
       ·linarith only[n,O,K,P,D,S,R]
      ·linarith only[C,E,B,G,m,A,N,M,O,I,K,D,S]
     ·linarith only[C,E,B,G,A,N,M,O,I,V,K,D,J]
     ·linarith only[C,E,B,G,A,N,M,O,I,V,K,D,J]
     ·linarith only[C,E,B,G,A,N,M,O,I,V,K,D,J]
     ·linarith only[C,h.q.he.2,B,G,A,N,M,O,f,I,V,D,L]
     ·linarith only[C,B,G,m,N,M,O,f,I,K,D,J,L]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
     ·linarith only[C,n,E,G,A,N,M,x,W,Q,K,P]
     ·linarith only[C,E,B,G,A,h.limit,N,M,o,Q,K,P,F]
   ·linarith only[C,E,B,G,m,A,W,O,Q,I,V,K,U]
  ·linarith only[C,n,B,G,m,h.pay.pole.1,h.pay.floor,M,O,f,V,hz.hw,K]
  ·linarith only[C,h.q.he.2,E,B,G,m,A,h.pay.pole.1,s,W,j,K]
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
  rcases ubV hb0 (by decide) (0) with O|O
  ·rcases step53 k (0) with I|I
   ·rcases ubV hb0 (by decide) (-1) with E|E
    ·linarith only[F,C,L,h.q.hK,f,J,B,A,n,N,m,K,U,E]
    ·rcases step53 i (0) with D|D
     ·linarith only[F,h.q.hv.1,h.b0,J,B,A,j,s,N,K,I,E,D]
     ·rcases step53 k (-1) with M|M
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,J,x,U,E,M]
      ·linarith only[F,C,h.q.hv.2,f,J,B,j,S,N,K,O,D,M]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with E|E
    ·rcases h.vCases with D|⟨D,R,Q,W,V,P⟩
     ·linarith only[F,C,L,f,J,B,A,S,N,K,O,I,D]
     ·linarith only[F,C,L,f,J,B,A,N,K,O,D,Q,P]
    ·rcases h.vCases with D|⟨D,R,Q,W,V,P⟩
     ·linarith only[F,C,L,f,J,B,A,S,K,O,I,E,D]
     ·linarith only[o,E,R]
  ·linarith only[F,C,L,f,J,B,A,n,N,m,K,U,hw,O]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak YC
  rcases ubV hb0 (by decide) (2) with n|n
  ·rcases ubS h.q.hp (by decide) (409) with R|R
   ·rcases step53 i (0) with E|E
    ·linarith only[A,C,YA,h.b0,d,B,la,n,R,E]
    ·rcases ubS h.q.hp (by decide) (408) with J|J
     ·linarith only[A,C,I,YA,h.b0,P,d,B,n,J]
     ·rcases step53 b (0) with M|M
      ·linarith only[A,C,P,D,U,W,l,x,d,n,E,J,M]
      ·linarith only[A,C,I,D,U,W,l,x,d,B,la,n,R,M]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with E|E
    ·linarith only[A,K,C,h.b0,D,YD,W,m,x,B,la,n,R,E]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with J|J
     ·linarith only[A,K,C,F,P,D,YD,W,x,d,n,R,E]
     ·linarith only[A,K,C,F,P,D,YD,W,ya,x,d,B,n,J]
  ·rcases h.ubv YC with ⟨R,O⟩|⟨R,O,s,g⟩|⟨R,O,s,g⟩|⟨R,O,s,g,YU⟩|⟨R,O,s,g,YU⟩
   ·rcases h.cash67 with E|⟨E,L⟩
    ·linarith only[R,E]
    ·rcases h.bucket d with J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩
     ·rcases ubS h.q.hp (by decide) (341) with M|M
      ·rcases h.uCases with S|⟨S,YI,YH,YR,YQ⟩
       ·rcases ubS h.q.hp (by decide) (340) with f|f
        ·linarith only[A,C,I,YA,d,j,f]
        ·rcases ubS h.modT (by decide) (344) with V|V
         ·linarith only[N,A,I,F,U,m,B,YB,j,n,L,J,M,V]
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YE|YE
          ·linarith only[N,A,F,h.pay.floor,U,m,B,YB,j,n,J,f,V,YE]
          ·linarith only[A,C,I,ya,d,j,M,YE]
       ·linarith only[A,C,I,d,j,M,YH]
      ·rcases ubS h.modT (by decide) (344) with S|S
       ·linarith only[N,A,F,h.pay.floor,U,m,ie,B,Q,n,L,J,M,S]
       ·linarith only[N,A,C,F,h.pay.floor,U,m,ie,B,Q,n,J,M,S]
     ·linarith only[A,K,C,F,P,D,av,l,B,j,la,R,J,o]
     ·rcases h.uCases with M|⟨M,YK,YJ,YT,YS⟩
      ·linarith only[A,K,C,F,P,D,l,x,B,j,la,R,J,M]
      ·linarith only[A,K,C,F,P,D,uv,m,x,Q,j,R,J,YJ]
     ·linarith only[A,K,C,F,P,D,av,l,x,B,j,la,R,o]
   ·rcases h.bucket d with E|⟨E,L⟩|⟨E,L⟩|⟨E,L⟩
    ·linarith only[N,A,C,F,U,W,l,ie,B,YB,n,s,g,E]
    ·linarith only[A,C,YA,h.b0,F,D,U,W,l,B,la,s,E,L]
    ·linarith only[A,C,YA,h.b0,F,D,U,W,l,x,B,la,s,E]
    ·linarith only[A,K,C,YA,F,D,U,W,l,x,B,la,s,L]
   ·rcases h.bucket d with E|⟨E,L⟩|⟨E,L⟩|⟨E,L⟩
    ·rcases h.ueM YC with ⟨J,o⟩|J|⟨J,o,YL,YG⟩|⟨J,o,YL,YG⟩
     ·linarith only[R,J]
     ·linarith only[N,A,F,U,W,l,B,YB,j,n,O,g,E,J]
     ·linarith only[N,A,F,U,W,m,ie,B,n,O,E,o,YL,YG]
     ·rcases ubS h.q.hp (by decide) (418) with M|M
      ·rcases h.vCases with S|⟨S,YI,YH,YR,YQ,YV⟩
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (138) with f|f
        ·linarith only[N,A,F,U,W,m,B,Q,n,O,E,YG,S,f]
        ·rcases step53 i (0) with V|V
         ·linarith only[A,ya,d,B,Q,M,f,V]
         ·linarith only[A,O,S,V]
       ·linarith only[o,YI]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (140) with S|S
       ·linarith only[N,A,K,F,h.pay.floor,U,W,m,ie,B,n,E,M,S]
       ·rcases ubS h.q.hp (by decide) (419) with f|f
        ·rcases h.vCases with V|⟨V,YF,YP,YO,YN,YM⟩
         ·linarith only[A,ya,d,B,Q,O,S,f,V]
         ·linarith only[ya,S,YF]
        ·rcases h.vCases with V|⟨V,YF,YP,YO,YN,YM⟩
         ·linarith only[N,A,F,h.pay.floor,U,W,m,B,Q,n,O,E,f,V]
         ·linarith only[ya,S,YF]
    ·linarith only[A,K,C,F,P,D,U,W,l,B,j,la,E,L]
    ·rcases ubV hb0 (by decide) (7) with J|J
     ·linarith only[A,C,h.b0,P,h.pay.floor,U,W,m,x,B,O,s,E,J]
     ·rcases h.vCases with M|⟨M,YK,YJ,YT,YS,YW⟩
      ·linarith only[A,K,F,D,U,W,l,m,x,B,j,E,J,M]
      ·linarith only[A,K,YB,s,M,YK]
    ·linarith only[A,K,C,F,P,D,U,W,l,x,B,j,la,L]
   ·rcases h.bucket d with E|⟨E,L⟩|⟨E,L⟩|⟨E,L⟩
    ·linarith only[N,A,C,I,F,U,W,m,B,Q,j,n,g,E]
    ·linarith only[A,C,F,P,D,U,W,m,ie,B,j,O,E,L]
    ·linarith only[A,C,I,F,P,D,U,W,m,x,B,j,O,E]
    ·linarith only[A,C,I,F,P,D,U,W,m,x,B,j,O,L]
   ·rcases h.bucket d with E|⟨E,L⟩|⟨E,L⟩|⟨E,L⟩
    ·linarith only[N,A,C,I,F,U,W,m,B,Q,j,n,g,E]
    ·linarith only[A,C,I,F,P,D,U,W,m,B,j,O,E,L]
    ·linarith only[A,C,I,F,P,D,U,W,m,x,B,j,O,E]
    ·linarith only[A,C,I,F,P,D,U,W,m,x,B,j,O,L]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5262 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F5262 z:=by
 have h:=pay ⟨24113632,15434690,-9665706,5801005,8656752,-14457618,-8666921,10238,2865160,-16243102,395989,319859,16002,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xi38k0⟩⟩
 dsimp only [F5262,holds,coords,R5262,qval,coord]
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
  rcases cost with ⟨C,I,d,x⟩|⟨C,I⟩|⟨tn71,I⟩
  ·rcases h.vCases with J|⟨J,o,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨D,E⟩|⟨D,E⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩
    ·linarith only[B,A,h.q.hs,F,j,S,P,K,C,I,J,D]
    ·rcases ubS h.q.hp (by decide) (0) with f|f
     ·linarith only[B,A,h.q.hK,F,re,R,S,K,C,I,J,D]
     ·linarith only[B,O,A,F,h.so,R,V,C,I,J,D,E,f]
    ·linarith only[B,O,A,F,R,V,K,C,I,J,D,E,M]
    ·linarith only[B,O,A,F,R,V,K,C,I,J,D,E,M]
    ·linarith only[B,O,A,F,R,V,K,C,I,J,D,E,M]
    ·linarith only[B,O,A,F,R,V,K,C,I,J,D,E,M]
    ·linarith only[B,O,A,F,R,V,K,C,I,J,D,E,M]
   ·linarith only[B,A,F,h.pay.pole.1,U,S,m,P,s,C,I,J]
  ·rcases h.noGPay with J|⟨J,o⟩|J
   ·linarith only[G,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,C,J]
   ·linarith only[B,N,G,A,W,F,U,S,P,K,C,J]
   ·rcases h.ucJ with ⟨D,E⟩|⟨D,E⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩|⟨D,E,M,Q⟩
    ·linarith only[B,N,G,A,W,F,U,S,P,K,C,D]
    ·linarith only[B,N,A,F,h.limit,U,R,g,V,m,P,C,E]
    ·linarith only[B,N,G,A,W,F,U,R,S,P,K,C]
    ·linarith only[B,N,G,A,W,F,U,R,S,P,K,C]
    ·linarith only[B,N,G,A,W,F,U,R,S,P,K,C]
    ·linarith only[B,N,G,A,F,U,R,j,S,P,K,C]
    ·linarith only[B,N,G,A,F,U,R,j,S,P,K,C]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   linarith only[B,N,A,F,h.so,R,l,S,m,s,n,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 J F hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,E,O,M,D,V,P,N,Q,C,K,U,I,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.pay.pole.1,E,D,C,I,F,gr,her,A,sB]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.pay.pole.1,E,D,C,I,F,hw,ef,gr,her,sB]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,J⟩|⟨C,J,R,U⟩|⟨C,J,R,U⟩|⟨C,J,R⟩
   ·rcases nu with E|E
    ·linarith only[F,B,D,K,A,P,O,S,N,Q,hk,hs,hL,C,sB,E]
    ·linarith only[F,B,D,K,A,P,O,N,Q,hk,hs,hL,C,sB,E]
   ·rcases nu with E|E
    ·linarith only[F,B,D,K,A,P,O,S,N,Q,hk,hs,C,J,sB,E]
    ·linarith only[F,B,D,K,A,P,O,N,Q,hk,hs,C,J,sB,E]
   ·rcases nu with E|E
    ·linarith only[F,B,D,K,A,P,O,S,N,Q,hk,hs,C,J,sB,E]
    ·linarith only[F,B,D,K,A,P,O,N,Q,hk,hs,C,J,sB,E]
   ·linarith only[F,B,D,h.bi,K,A,V,f,N,hk,rv,I,C,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[B,D,h.q.hv.2,h.bi,K,A,P,S,N,W,hk,lmu,I,sn,sB,C]
   ·linarith only[B,D,h.q.hv.2,h.bi,K,V,O,N,W,hk,rv,lmu,I,sn,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨o,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket s with F|⟨F,V⟩|⟨F,V⟩|⟨F,V⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,J,U,YI⟩|⟨C,J,U⟩|⟨C,J,U⟩|⟨C,J⟩|⟨C,J,U,YI⟩|⟨C,J,U⟩|⟨C,J,U,_⟩|⟨C,J⟩
   ·linarith only[h.q.hv.1,YB,YC,YA,S,s,hw,A,C]
   ·linarith only[h.q.hv.1,YB,YC,YA,S,s,hw,A,C]
   ·linarith only[I,E,YA,S,B,g,f,W,s,hw,A,la,C,J,sB]
   ·linarith only[I,K,E,D,YA,S,B,g,d,f,W,s,A,C,sB]
   ·linarith only[I,E,D,YA,S,B,g,d,f,W,s,A,C,J,sB]
   ·rcases ubS h.q.hp (by decide) (89) with M|M
    ·linarith only[I,K,E,YA,S,B,g,f,W,s,A,la,C,sB,M]
    ·rcases h.vCases with P|⟨P,n,YH,YG,YF,x⟩
     ·linarith only[I,K,h.q.he.1,D,YA,S,m,f,l,s,A,C,sB,M,P]
     ·linarith only[I,K,D,YB,O,B,W,ie,A,F,C,sB,M,n,x]
   ·rcases h.ubv high with ⟨M,Q⟩|⟨M,Q,j,YD⟩|⟨M,Q,j,YD⟩|⟨M,Q,j,YD,YJ⟩|⟨M,Q,j,YD,YJ⟩
    ·linarith only[I,E,D,O,d,f,l,A,N,o,F,C,J,sn,M]
    ·rcases ubS h.q.hp (by decide) (85) with P|P
     ·linarith only[I,O,g,m,f,W,s,A,N,o,C,J,sB,j,P]
     ·linarith only[I,D,O,g,m,d,l,ie,A,F,C,J,sB,j,P]
    ·linarith only[I,E,D,O,m,l,A,N,high.w5,o,F,C,J,sn,M]
    ·linarith only[I,D,O,m,l,ie,A,o,F,C,J,sB,M,Q,j]
    ·rcases h.vCases with P|⟨P,n,YH,YG,YF,x⟩
     ·linarith only[I,h.q.he.1,O,m,l,ie,A,o,F,C,J,sB,M,Q,P]
     ·linarith only[ie,N,Q,P,n]
   ·rcases se F C with ⟨M,Q⟩|M
    ·simp only at Q
     rcases h.vCases with P|⟨P,n,YH,YG,YF,x⟩
     ·linarith only[I,K,D,YC,O,B,f,W,A,o,F,C,sn,sB,P]
     ·linarith only[I,K,E,D,O,B,W,A,N,F,C,sn,P,n,x]
    ·linarith only[I,K,E,D,O,m,d,l,A,N,high.w5,o,F,M,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,E,D,O,S,B,g,d,f,W,A,N,F,V,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 F with R|⟨R,YE,YL⟩|R
   ·linarith only[K,E,D,YA,S,B,g,d,f,W,cm,A,F,sB,R]
   ·linarith only[E,D,O,S,m,f,W,cm,A,N,la,F,sn,R,YE]
   ·linarith only[K,E,D,O,m,d,l,cm,A,N,high.w5,o,F,sn,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with R|⟨R,YE,YL,YN,YM,YK⟩
   ·rcases ubV hb0 (by decide) (26) with M|M
    ·linarith only[K,D,YC,O,m,f,W,A,o,la,V,sn,sB,R,M]
    ·linarith only[K,D,YC,O,m,f,W,cm,A,o,la,sn,sB,R,M]
   ·linarith only[K,E,D,YB,O,S,B,W,cm,A,N,V,sn,YE,YK]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5189 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 256 d E → 0≤T0 256 z d+E*z.x23):F5189 z:=by
 have h:=pay ⟨4000000500,2445337798,-3999999980,984375045,1015625070,-1999999975,-384285600,163849157,283364811,10,0,151820549,-976562380,0,246093751,0,0⟩ (3735848108) (by decide) (by decide) (by decide) cast75xs735k7
 dsimp only [F5189,holds,coords,R5189,qval,coord]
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
theorem LF5037 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F5037 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa20k0:Rules53 .a 32 ⟨19372572,19372572,20,45,70,25,-2,0,10,-44388195,0,0,1387251,0,0,0,0⟩:=by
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
  rcases cost with ⟨A,D,G,O⟩|⟨A,D,G,O,R⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D,G⟩|⟨A,D⟩
  ·linarith only[F,C,E,B,I,N,Q,A]
  ·linarith only[F,C,E,B,I,N,Q,A]
  ·linarith only[F,C,E,B,I,K,M,A]
  ·linarith only[F,C,E,B,I,K,M,A]
  ·linarith only[F,C,E,B,I,K,M,A]
  ·linarith only[F,C,E,B,P,N,J,A]
  ·linarith only[F,C,E,B,P,N,J,A]
  ·linarith only[F,C,E,B,P,N,J,A]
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
  rcases ucN cost hp with ⟨A,B⟩|⟨A,B,F⟩|⟨A,B,F⟩|⟨A,B⟩
  ·linarith only[K,D,J,C,h.b0,h.so,I,M,E,her]
  ·linarith only[K,D,J,C,h.b0,h.so,I,E,her,A]
  ·linarith only[K,D,J,C,h.b0,I,E,ef,her,A]
  ·linarith only[K,D,J,C,I,E,hw,her,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev K o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,I,f,V,U,x,j,W,J,R,S,s,Q,n⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have P:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step K with C|C
  ·specialize eqn C
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,E⟩|⟨F,E,N,O⟩|⟨F,E,N,O⟩|⟨F,E,N⟩
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[B,D,A,I,J,Q,hk,hs,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket O with F|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩
   ·linarith only[A,h.q.hv.2,h.q.ha,N,f,O,hw,B,C]
   ·linarith only[A,h.q.hv.2,h.q.ha,N,f,O,hw,B,C]
   ·linarith only[J,D,A,N,f,P,O,hw,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,P,Q,R,O,B,S,C]
   ·rcases se F C with ⟨U,W⟩|U
    ·simp only at W
     linarith only[J,D,E,A,P,Q,R,O,B,S,C]
    ·linarith only[J,D,E,A,P,Q,R,O,B,S,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,B,S,la,F,M]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,j,B,S,la,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,B,S,la,F,M]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6028 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F6028 z:=by
 have h:=pay ⟨19372572,19372572,20,45,70,25,-2,0,10,-44388195,0,0,1387251,0,0,0,0⟩ ⟨by decide,by decide,by decide,cast76xa20k0⟩
 dsimp only [F6028,holds,coords,R6028,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb33k11:Rules53 .a 64 ⟨26774252,20620276,-9813561,5864741,8899524,-14764125,-1194340,0,2806648,4706032,376568,2434369,-7504788,1204160,583663,944670,155749⟩:=by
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
  rcases cost with ⟨F,D,Q,j⟩|⟨F,D,Q,j,YG⟩|⟨F,D⟩|⟨F,D,Q⟩|⟨F,D⟩|⟨F,D,Q⟩|⟨F,D,Q⟩|⟨F,D⟩
  ·rcases h.cash67 with V|⟨V,YE⟩
   ·rcases h.vCases with N|⟨N,U,g,x,YJ,YI⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
     ·rcases h.ucJ with ⟨YC,YA⟩|⟨YC,YA⟩|⟨YC,YA,YB,YD⟩|⟨YC,YA,YB,YD⟩|⟨YC,YA,YB,YD⟩|⟨YC,YA,YB,YD⟩|⟨YC,YA,YB,YD⟩
      ·linarith only[V,YC]
      ·linarith only[A,C,B,J,d,P,G,un,m,ue,W,F,D,Q,j]
      ·linarith only[A,O,C,J,P,G,m,ay,F,D,Q,j,V,N,K,YA,YB]
      ·linarith only[A,O,C,J,P,G,m,ay,F,D,Q,j,V,N,K,YA,YB]
      ·linarith only[A,O,C,J,P,G,m,ay,F,D,Q,j,V,N,K,YA,YB]
      ·linarith only[A,O,C,J,P,m,ay,F,D,Q,j,V,N,K,YA,YB,YD]
      ·linarith only[A,O,C,J,P,m,ay,F,D,Q,j,V,N,K,YA,YB,YD]
     ·linarith only[A,C,B,J,P,G,S,un,m,ue,ya,W,F,D,Q,j,K]
    ·rcases h.ucJ with ⟨K,f⟩|⟨K,f⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩
     ·linarith only[V,K]
     ·linarith only[A,M,C,J,P,G,R,un,s,F,D,Q,j,N,U,f]
     ·linarith only[A,C,J,P,G,R,un,ez,s,kz,D,Q,j,N,U,o]
     ·linarith only[A,C,J,P,G,R,un,ez,s,kz,D,Q,j,N,U,o]
     ·linarith only[A,C,J,P,G,R,un,ez,s,kz,D,Q,j,N,U,o]
     ·linarith only[A,M,C,J,P,R,un,s,kz,D,Q,j,N,U,f,l]
     ·linarith only[A,M,C,J,P,R,un,s,F,D,Q,j,N,U,f,l]
   ·linarith only[A,C,B,J,d,P,G,un,ue,W,F,D,Q,j,V]
  ·linarith only[A,C,B,J,d,G,R,un,ue,W,F,D,Q,j,YG]
  ·rcases h.noGPay with V|⟨V,YE⟩|V
   ·linarith only[A,E,I,M,B,J,P,G,um,m,ez,W,az,F,D,V]
   ·linarith only[A,E,I,M,B,n,J,P,h.pay.floor,av,ez,s,W,F,D,YE]
   ·rcases h.ucJ with ⟨N,U⟩|⟨N,U⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩
    ·linarith only[A,E,I,M,B,h.q.hv.2,J,P,av,s,W,az,F,D,V,U]
    ·linarith only[A,E,I,O,B,J,P,S,un,m,ez,s,F,D,V,U]
    ·linarith only[A,E,I,M,C,B,n,J,P,S,m,W,F,D,N,x]
    ·rcases h.zero67 with K|K|K|⟨K,f⟩|K|K|K
     ·linarith only[N,K]
     ·linarith only[U,K]
     ·linarith only[A,E,I,M,J,P,S,m,ue,s,W,hz.hw,F,D,N,K]
     ·linarith only[A,E,I,C,B,n,J,P,S,m,W,hz.hw,F,D,N,f]
     ·linarith only[A,E,I,M,C,B,n,J,P,m,W,F,D,N,x,K]
     ·linarith only[A,E,I,M,C,B,n,J,P,S,m,W,F,D,N,K]
     ·linarith only[A,E,I,M,C,B,n,J,P,S,m,W,F,D,N,K]
    ·linarith only[A,E,I,B,J,P,re,m,ue,yn,ya,W,F,D,N,g,x]
    ·rcases h.zero67 with K|K|K|⟨K,f⟩|K|K|K
     ·linarith only[N,K]
     ·linarith only[U,K]
     ·linarith only[A,E,I,M,C,B,n,J,P,S,m,W,F,D,N,K]
     ·linarith only[A,E,I,C,B,J,P,S,un,m,s,W,hz.hw,F,D,f]
     ·linarith only[A,E,I,C,B,J,P,un,m,s,W,hz.hw,F,D,x,K]
     ·linarith only[A,E,I,C,B,J,P,S,un,m,s,W,hz.hw,F,D,K]
     ·linarith only[A,E,I,C,B,J,P,S,un,m,s,W,hz.hw,F,D,K]
    ·rcases h.zero67 with K|K|K|⟨K,f⟩|K|K|K
     ·linarith only[N,K]
     ·linarith only[U,K]
     ·linarith only[A,E,I,M,J,P,S,m,ue,s,W,hz.hw,F,D,N,K]
     ·linarith only[A,E,I,M,C,B,n,J,P,S,m,W,F,D,N,f]
     ·linarith only[A,E,I,M,C,B,n,J,P,m,W,F,D,N,x,K]
     ·linarith only[A,E,I,M,C,B,n,J,P,S,m,W,F,D,N,K]
     ·linarith only[A,E,I,M,C,B,n,J,P,S,m,W,F,D,N,K]
  ·rcases h.noGPay with V|⟨V,YE⟩|V
   ·linarith only[A,E,I,M,B,J,G,um,m,ez,W,az,F,D,Q,V]
   ·linarith only[A,E,I,M,B,n,J,h.pay.floor,av,ez,s,W,F,D,Q,YE]
   ·linarith only[A,E,I,M,B,J,R,m,av,ez,s,W,F,D,Q,V]
  ·linarith only[A,E,I,M,B,J,P,h.pay.floor,um,rb,ez,s,W,az,F,D]
  ·rcases ubS h.q.hp (by decide) (7) with V|V
   ·linarith only[B,ez,YF,F,V]
   ·rcases h.cash67 with N|⟨N,U⟩
    ·rcases h.ucJ with ⟨K,f⟩|⟨K,f⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩|⟨K,f,o,l⟩
     ·linarith only[N,K]
     ·linarith only[A,E,O,C,J,d,P,G,m,ez,F,D,Q,V,N]
     ·linarith only[A,E,O,C,J,d,P,G,m,ez,F,D,Q,N,f,o]
     ·linarith only[A,E,O,C,B,J,d,P,m,F,D,Q,N,f,o,l]
     ·linarith only[A,E,O,C,J,d,P,G,m,ez,F,D,Q,N,f,o]
     ·linarith only[A,E,O,C,B,J,d,P,m,F,D,Q,N,f,o,l]
     ·linarith only[A,E,O,C,B,J,d,P,m,F,D,Q,N,f,o,l]
    ·linarith only[A,E,C,J,d,P,G,av,uk,ez,F,D,Q,V,N,U]
  ·rcases ubS h.q.hp (by decide) (7) with V|V
   ·linarith only[B,ez,YF,F,V]
   ·rcases h.ucJ with ⟨N,U⟩|⟨N,U⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩|⟨N,U,g,x⟩
    ·rcases h.uCases with K|⟨K,f,o,l,YH⟩
     ·linarith only[A,E,I,O,C,J,d,G,ez,F,D,Q,V,N,K]
     ·linarith only[A,E,I,O,C,J,G,uv,uk,F,D,Q,V,U,K,o]
    ·rcases step53 k (0) with K|K
     ·linarith only[A,E,I,C,B,h.b0,d,G,m,F,D,Q,V,N,K]
     ·linarith only[A,E,I,C,J,G,m,ez,kz,F,D,Q,V,N,K]
    ·linarith only[A,E,I,O,C,J,d,G,m,ez,F,D,Q,N,U,g]
    ·linarith only[A,E,I,O,C,B,J,d,m,F,D,Q,N,U,g,x]
    ·linarith only[A,E,I,O,C,J,d,G,m,ez,F,D,Q,N,U,g]
    ·linarith only[A,E,I,O,C,B,J,d,m,F,D,Q,N,U,g,x]
    ·linarith only[A,E,I,O,C,B,J,d,m,F,D,Q,N,U,g,x]
  ·linarith only[A,E,I,O,C,J,P,G,R,m,uk,ez,YF,F,D]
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
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩
  ·rcases hf with F|F
   ·linarith only[M,K,C,J,S,h.so,R,E,D,f,P,m,N,O,A,F]
   ·linarith only[M,K,C,J,h.q.hv.1,S,h.so,R,E,D,Q,U,V,N,O,B,A,F]
  ·rcases hf with F|F
   ·linarith only[M,K,C,J,S,h.so,R,E,j,W,P,N,O,B,I,F]
   ·linarith only[M,K,C,J,h.q.hv.1,S,h.so,R,E,D,Q,U,V,N,O,A,I,F]
  ·linarith only[K,C,J,S,R,E,j,W,P,N,ef,gr,her,B,A,I]
  ·linarith only[M,K,C,J,S,R,D,h.pay.floor,f,P,Q,N,hw,gr,her,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,K⟩|⟨I,K,Q,U⟩|⟨I,K,Q,U⟩|⟨I,K,Q⟩
   ·rcases nu with F|F
    ·linarith only[E,B,D,R,O,P,N,A,C,x,n,W,V,hk,hL,hX,I,K,F]
    ·linarith only[E,B,D,O,P,N,A,s,f,o,V,hk,hL,hX,I,K,F]
   ·rcases nu with F|F
    ·linarith only[E,B,D,R,O,P,N,A,C,x,n,W,V,hk,I,K,Q,U,F]
    ·linarith only[E,B,D,O,P,N,A,s,f,o,V,hk,I,K,Q,U,F]
   ·rcases nu with F|F
    ·linarith only[E,B,D,R,O,P,N,A,C,x,n,W,V,hk,I,K,Q,U,F]
    ·linarith only[E,B,D,O,P,N,A,s,f,o,V,hk,I,K,Q,U,F]
   ·rcases nu with F|F
    ·linarith only[E,B,D,R,O,P,N,A,C,x,n,W,V,hk,lmu,xmu,K,Q,F]
    ·rcases uca nuq with l|⟨l,YE⟩
     ·linarith only[E,B,D,O,P,N,A,s,f,o,hk,J,I,K,Q,F,l]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with m|m
      ·rcases h.vCases with S|⟨S,g,YC,YB,YA,d⟩
       ·rcases step53 e (0) with j|j
        ·linarith only[E,D,h.q.hr,h.q.hK,O,N,A,C,ur,ie,hs,J,I,K,Q,j]
        ·linarith only[E,D,O,P,N,A,re,f,ue,hk,J,I,K,Q,S,j]
       ·linarith only[E,B,D,O,P,N,A,C,hk,rv,J,I,K,Q,S,d]
      ·rcases h.vCases with S|⟨S,g,YC,YB,YA,d⟩
       ·linarith only[E,D,O,P,N,A,C,h.limit,re,ue,W,hk,J,I,K,Q,m,S]
       ·linarith only[W,m,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with I|I
   ·linarith only[B,D,R,O,P,N,A,C,x,n,W,cm,hk,hX,lmu,xmu,J,y,I]
   ·rcases uca nuq with F|⟨F,YD⟩
    ·linarith only[B,D,O,P,N,A,s,f,o,cm,hk,lmu,xmu,J,y,I,F]
    ·linarith only[B,D,O,P,N,A,re,f,ue,cm,hk,rv,xmu,J,y,F,YD]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,l⟩|⟨K,l⟩|⟨K,l⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,I,R,d⟩|⟨F,I,R⟩|⟨F,I,R⟩|⟨F,I⟩|⟨F,I,R,d⟩|⟨F,I,R⟩|⟨F,I,R,_⟩|⟨F,I⟩
   ·linarith only[B,S,YC,YD,s,hg,hw,A,F]
   ·linarith only[B,S,YC,YD,s,hg,hw,A,F]
   ·linarith only[E,J,C,B,YD,s,N,D,m,av,hg,hw,A,la,F,I,R]
   ·rcases h.cash67 with Q|⟨Q,W⟩
    ·rcases ubS h.q.hp (by decide) (28) with O|O
     ·linarith only[E,P,J,C,B,YD,N,D,m,yn,ya,hg,A,la,F,I,Q,O]
     ·rcases step53 e (0) with V|V
      ·linarith only[E,P,J,M,U,s,N,D,m,ie,K,F,I,Q,O,V]
      ·linarith only[E,P,J,M,U,s,N,D,m,uv,K,F,I,Q,O,V]
    ·rcases h.uCases with O|⟨O,j,YA,x,YG⟩
     ·rcases ubS h.q.hp (by decide) (28) with V|V
      ·linarith only[E,P,J,C,B,YD,N,D,yn,ya,hg,A,la,F,I,Q,O,V]
      ·linarith only[E,P,J,M,U,s,N,D,ie,A,K,F,I,Q,W,O,V]
     ·linarith only[E,P,J,C,M,B,U,s,N,D,uv,hg,A,F,I,Q,YA]
   ·rcases ubS h.q.hp (by decide) (25) with Q|Q
    ·linarith only[E,C,B,YD,N,D,n,av,yn,ya,hg,A,la,F,I,R,d,Q]
    ·rcases h.cash67 with O|⟨O,j⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·linarith only[E,M,B,U,N,D,m,ay,ie,A,K,F,I,R,d,Q,O,V]
      ·linarith only[E,C,M,U,s,N,D,m,ya,A,K,F,I,R,d,Q,O,V]
     ·linarith only[E,C,M,U,s,N,D,um,av,A,K,F,I,R,d,Q,O]
   ·rcases ubS h.q.hp (by decide) (22) with Q|Q
    ·rcases h.cash67 with O|⟨O,j⟩
     ·linarith only[E,P,C,M,B,YD,N,D,m,yn,ya,hg,A,la,F,I,R,O]
     ·linarith only[E,P,C,M,B,YD,N,D,av,hg,A,la,F,I,R,Q,O]
    ·linarith only[E,P,M,U,s,N,D,um,m,uv,av,A,K,F,I,R,Q]
   ·rcases h.ubv high with ⟨Q,W⟩|⟨Q,W,YB,o⟩|⟨Q,W,YB,o⟩|⟨Q,W,YB,o,YK⟩|⟨Q,W,YB,o,YK⟩
    ·rcases h.fix with O|⟨O,j,YA⟩
     ·linarith only[Q,O]
     ·rcases ubS h.q.hp (by decide) (20) with V|V
      ·linarith only[C,B,S,YC,hg,lm,V]
      ·rcases h.cash67 with f|⟨f,YI⟩
       ·linarith only[O,f]
       ·linarith only[E,J,h.q.he.1,M,U,N,av,A,g,lm,K,F,I,R,W,j,YI]
    ·rcases ubS h.q.hp (by decide) (21) with O|O
     ·rcases step53 i (0) with V|V
      ·rcases step53 p (194) with f|f
       ·linarith only[B,YC,F,YB,o,O,V,f]
       ·linarith only[E,J,B,U,N,m,yn,ya,hg,A,F,I,R,Q,YB,O,V,f]
      ·rcases ubS h.q.hp (by decide) (20) with f|f
       ·linarith only[C,B,S,YC,hg,lm,f]
       ·linarith only[E,J,C,S,U,N,m,A,K,F,I,R,Q,W,o,V,f]
     ·linarith only[E,J,M,U,N,m,ie,A,K,F,I,R,Q,W,YB,o,O]
    ·rcases ubS h.q.hp (by decide) (20) with O|O
     ·linarith only[C,S,YC,hg,lm,W,O]
     ·rcases h.vCases with V|⟨V,YJ,YO,YN,YM,YL⟩
      ·rcases step53 e (0) with f|f
       ·linarith only[M,W,V,f]
       ·rcases step53 k (53) with YE|YE
        ·linarith only[C,A,lm,K,F,W,V,YE]
        ·rcases step53 p (194) with YF|YF
         ·linarith only[E,J,C,M,U,N,m,A,K,F,I,R,Q,o,V,YE,YF]
         ·linarith only[E,J,C,M,U,N,m,K,F,I,R,Q,O,V,YE,YF]
      ·linarith only[C,M,g,YB,V,YJ]
    ·linarith only[E,J,B,S,U,N,m,ie,A,lm,K,F,I,R,Q,W,o]
    ·linarith only[E,J,B,S,U,N,m,ie,A,lm,K,F,I,R,Q,W,o]
   ·rcases se K F with ⟨Q,W⟩|Q
    ·simp only at W
     rcases h.ubv high with ⟨O,j⟩|⟨O,j,YA,x⟩|⟨O,j,YA,x⟩|⟨O,j,YA,x,YG⟩|⟨O,j,YA,x,YG⟩
     ·linarith only[E,P,J,C,B,S,U,N,h.pay.floor,av,A,g,lm,K,F,I,j]
     ·linarith only[E,P,J,C,B,U,N,m,yn,ya,A,g,K,F,I,O,YA,x]
     ·linarith only[E,P,J,C,M,U,N,m,A,g,high.w5,lm,K,F,I,O,x]
     ·linarith only[E,P,J,B,S,U,N,m,ie,A,lm,K,F,I,O,j,x]
     ·linarith only[E,P,J,B,S,U,N,m,ie,A,lm,K,F,I,O,j,x]
    ·linarith only[E,P,J,C,B,S,U,N,h.pay.floor,m,av,A,g,lm,K,I,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (4) with YH|YH
   ·linarith only[P,J,C,B,YD,s,N,D,m,av,hw,A,la,K,l,y,YH]
   ·linarith only[P,J,C,M,B,U,N,D,n,m,av,A,lm,la,K,l,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,J,C,M,B,U,N,D,n,m,av,cm,A,lm,la,K,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,J,C,M,B,U,N,D,n,m,av,A,lm,la,K,l,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6034 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F6034 z:=by
 have h:=pay ⟨26774252,20620276,-9813561,5864741,8899524,-14764125,-1194340,0,2806648,4706032,376568,2434369,-7504788,1204160,583663,944670,155749⟩ ⟨by decide,by decide,by decide,cast76xb33k11⟩
 dsimp only [F6034,holds,coords,R6034,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa467k4:Rules53 .p 256 ⟨30514421,25004712,-31630763,6234493,19328653,-25563006,-6344924,0,2014231,30940506,638587,2163947,-9067071,0,336867,686033,943604⟩:=by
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
  rcases cost with ⟨B,C,K,g⟩|⟨B,C,K,g,d⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩
  ·rcases h.vCases with J|⟨J,j,YA,YE,YQ,YP⟩
   ·rcases ubS h.q.hp (by decide) (0) with Q|Q
    ·rcases h.ucJ with ⟨f,V⟩|⟨f,V⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩
     ·linarith only[A,O,D,h.q.hs,G,E,re,W,S,B,C,K,g,f]
     ·rcases step53 i (0) with l|l
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
       ·linarith only[A,N,h.b0,G,E,re,o,S,B,C,K,g,J,f]
       ·linarith only[A,h.b0,G,E,M,re,o,ya,S,B,C,K,g,J,f,U]
      ·rcases step53 b (0) with U|U
       ·linarith only[A,D,N,E,YB,s,W,hz.hw,B,C,K,g,l,U]
       ·rcases step53 k (-1) with YI|YI
        ·linarith only[D,R,N,YF,B,U,YI]
        ·linarith only[A,D,N,G,E,YB,s,W,B,C,K,g,l,YI]
     ·linarith only[P,B,Q,V,n]
     ·linarith only[P,B,Q,V,n]
     ·linarith only[P,B,Q,V,n]
     ·linarith only[P,B,Q,V,n]
     ·linarith only[P,B,Q,V,n]
    ·linarith only[A,P,O,G,YF,E,o,W,B,C,K,g,J,Q]
   ·linarith only[A,O,G,E,YB,un,s,W,kz,B,C,K,g,J]
  ·rcases h.ucJ with ⟨J,j⟩|⟨J,j⟩|⟨J,j,YA,YE⟩|⟨J,j,YA,YE⟩|⟨J,j,YA,YE⟩|⟨J,j,YA,YE⟩|⟨J,j,YA,YE⟩
   ·linarith only[A,x,O,G,E,un,ue,W,S,B,C,K,d,J]
   ·rcases step53 i (0) with Q|Q
    ·linarith only[A,D,h.b0,G,E,un,o,W,S,kz,B,C,K,d]
    ·linarith only[A,D,N,G,YF,E,o,s,B,C,K,d,J,Q]
   ·linarith only[A,P,O,G,E,o,s,S,B,C,K,d,J,j,YA]
   ·linarith only[A,P,O,G,E,o,s,S,B,C,K,d,J,j,YA]
   ·linarith only[A,P,O,G,E,o,s,S,B,C,K,d,J,j,YA]
   ·linarith only[A,D,G,E,o,s,S,B,C,K,d,J,j,YA,YE]
   ·linarith only[A,D,G,YF,o,s,S,B,C,K,d,J,j,YA,YE]
  ·rcases h.cash67 with J|⟨J,j⟩
   ·rcases h.noGPay with Q|⟨Q,YD⟩|Q
    ·linarith only[x,D,R,h.b0,YF,az,hz.hw,B,Q]
    ·linarith only[J,Q]
    ·rcases h.ucJ with ⟨f,V⟩|⟨f,V⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩|⟨f,V,n,m⟩
     ·linarith only[J,f]
     ·linarith only[A,F,I,O,G,M,un,o,uv,s,W,B,C,Q,V]
     ·linarith only[A,F,I,x,D,R,N,G,M,o,S,B,C,J,m]
     ·linarith only[A,F,I,P,D,G,M,un,o,s,W,S,B,C,m]
     ·linarith only[A,F,I,D,R,N,G,o,s,S,B,C,J,n,m]
     ·rcases h.vCases with l|⟨l,YK,YO,YN,YM,YL⟩
      ·rcases h.zero67 with U|U|U|⟨U,YJ⟩|U|U|U
       ·linarith only[J,U]
       ·linarith only[V,U]
       ·linarith only[A,F,I,x,D,R,N,G,M,o,S,B,C,J,U]
       ·linarith only[A,F,I,N,G,M,o,s,S,B,C,J,l,U,YJ]
       ·linarith only[A,F,I,N,G,o,s,S,hz.hw,B,C,J,m,l,U]
       ·linarith only[A,F,I,N,G,M,o,s,S,hz.hw,B,C,J,l,U]
       ·linarith only[A,F,I,N,G,M,o,s,S,hz.hw,B,C,J,l,U]
      ·linarith only[A,F,I,x,O,G,YB,un,W,B,C,Q,m,l,YK]
     ·linarith only[A,F,I,O,G,M,un,o,uv,s,W,B,C,Q,m]
   ·linarith only[A,F,I,D,N,G,h.pay.floor,av,ur,yn,ya,S,hz.hw,B,C,j]
  ·linarith only[A,F,I,D,R,G,h.pay.floor,um,rb,s,W,az,hz.hw,B,K]
  ·rcases h.noGPay with J|⟨J,j⟩|J
   ·linarith only[x,D,R,h.b0,YF,az,hz.hw,B,J]
   ·linarith only[A,F,I,D,N,G,h.pay.floor,av,s,W,S,hz.hw,B,C,j]
   ·rcases h.ucJ with ⟨Q,YD⟩|⟨Q,YD⟩|⟨Q,YD,YG,YC⟩|⟨Q,YD,YG,YC⟩|⟨Q,YD,YG,YC⟩|⟨Q,YD,YG,YC⟩|⟨Q,YD,YG,YC⟩
    ·linarith only[A,F,I,D,R,G,re,s,W,az,hz.hw,B,C,J,YD]
    ·linarith only[A,F,I,O,G,M,un,o,uv,s,W,B,C,J,YD]
    ·linarith only[A,F,I,x,D,R,N,G,M,o,S,B,C,Q,YC]
    ·linarith only[A,F,I,P,D,G,M,un,o,s,W,S,B,C,YC]
    ·linarith only[A,F,I,D,R,N,G,o,s,S,B,C,Q,YG,YC]
    ·linarith only[A,F,I,O,G,M,un,o,uv,s,W,B,C,J,YC]
    ·linarith only[A,F,I,O,G,M,un,o,uv,s,W,B,C,J,YC]
  ·linarith only[A,F,O,G,YF,E,o,uk,s,kz,YH,B,C,K]
  ·linarith only[A,F,I,O,G,YF,E,o,uk,s,kz,YH,B,K]
  ·rcases ubS h.q.hp (by decide) (63) with J|J
   ·linarith only[D,s,YH,B,J]
   ·linarith only[A,F,I,O,G,YF,E,o,uv,uk,s,kz,C,J]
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
  rcases ucN cost hp with ⟨C,B⟩|⟨C,B,F⟩|⟨C,B,F⟩|⟨C,B⟩
  ·rcases hf with E|E
   ·linarith only[Q,J,I,h.q.hv.2,h.q.hK,h.bi,h.so,D,A,O,M,K,N,B,E]
   ·linarith only[Q,J,h.q.he.1,I,h.q.hv.1,h.b0,h.so,D,A,P,S,U,M,K,C,B,E]
  ·linarith only[Q,J,I,h.bi,h.so,D,R,O,M,K,N,gr,her,B,F]
  ·rcases hf with E|E
   ·linarith only[J,I,h.bi,h.so,D,A,R,O,M,K,N,C,B,F,E]
   ·linarith only[J,h.q.he.1,I,h.bi,D,A,V,P,M,K,N,ef,C,B,F,E]
  ·linarith only[Q,J,I,h.q.hv.2,h.bi,A,h.pay.floor,O,P,M,N,hw,gr,her,C,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,J⟩|⟨D,J,N,Q⟩|⟨D,J,N,Q⟩|⟨D,J,N⟩
   ·rcases nu with E|E
    ·linarith only[I,F,C,R,P,O,B,A,f,m,U,S,hs,hL,hX,D,J,E]
    ·linarith only[I,C,P,O,B,A,V,o,S,W,hs,hL,hX,D,J,E]
   ·rcases nu with E|E
    ·linarith only[I,F,C,R,P,O,B,A,f,m,U,S,hs,D,J,N,Q,E]
    ·linarith only[I,C,P,O,B,A,V,o,S,W,hs,D,J,N,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,F,C,R,P,O,B,A,f,m,U,S,hs,D,J,N,Q,E]
    ·linarith only[I,C,P,O,B,A,V,o,S,W,hs,D,J,N,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,F,C,h.q.hr,P,O,B,A,f,n,hs,rv,lmu,xmu,K,N,E]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
     ·linarith only[I,F,C,P,O,B,x,V,n,hs,rv,K,D,J,N]
     ·linarith only[I,C,P,O,B,h.limit,V,n,U,W,hs,rv,K,D,J,N,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[F,C,R,P,O,B,A,f,m,U,s,hs,hX,lmu,xmu,K,y,D]
   ·linarith only[F,C,P,O,B,A,n,s,W,hs,rv,lmu,xmu,K,y,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,YA⟩|⟨K,YA⟩|⟨K,YA⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,I,Q,YE⟩|⟨E,I,Q⟩|⟨E,I,Q⟩|⟨E,I⟩|⟨E,I,Q,YE⟩|⟨E,I,Q⟩|⟨E,I,Q,_⟩|⟨E,I⟩
   ·linarith only[B,P,YH,n,j,hg,hw,A,E]
   ·linarith only[B,P,YH,n,j,hg,hw,A,E]
   ·linarith only[C,N,B,n,j,F,M,av,hg,d,hw,A,la,E,I,Q]
   ·rcases ubS h.q.hp (by decide) (115) with m|m
    ·linarith only[C,J,N,B,n,j,F,M,av,yn,ya,hg,A,la,E,I,m]
    ·linarith only[C,J,N,D,W,S,j,F,l,av,d,A,K,E,I,m]
   ·rcases ubS h.q.hp (by decide) (102) with m|m
    ·rcases step53 i (0) with O|O
     ·linarith only[C,B,n,F,M,un,av,hg,A,la,E,I,Q,YE,m,O]
     ·linarith only[C,B,n,j,F,l,av,yn,ya,hg,d,A,E,I,Q,YE,O]
    ·linarith only[C,D,W,S,j,F,l,av,d,A,K,E,I,Q,YE,m]
   ·rcases ubS h.q.hp (by decide) (89) with m|m
    ·rcases step53 i (0) with O|O
     ·linarith only[o,B,YH,n,hg,A,la,E,m,O]
     ·rcases ubS h.q.hp (by decide) (88) with V|V
      ·linarith only[o,B,P,YH,n,j,hg,A,E,V]
      ·rcases step53 k (165) with YC|YC
       ·linarith only[B,P,n,j,d,E,V,YC]
       ·linarith only[C,J,P,S,F,M,av,d,A,K,E,I,Q,O,V,YC]
    ·rcases h.ueM high with ⟨O,R⟩|O|⟨O,R,s,f⟩|⟨O,R,s,f⟩
     ·rcases h.uCases with V|⟨V,x,YD,YB,YG⟩
      ·linarith only[C,J,D,W,S,j,F,d,K,E,I,Q,m,O,V]
      ·linarith only[C,J,D,W,B,n,j,F,uv,hg,A,E,I,Q,O,YD]
     ·rcases h.cash67 with V|⟨V,x⟩
      ·linarith only[C,J,D,W,S,F,l,d,A,K,E,I,Q,m,O,V]
      ·linarith only[C,J,D,W,S,F,av,d,A,K,E,I,Q,m,O,V]
     ·rcases ubS h.q.hp (by decide) (90) with V|V
      ·linarith only[C,J,W,B,n,j,F,l,hg,A,E,I,Q,O,R,V]
      ·linarith only[C,J,D,W,S,j,F,l,d,K,E,I,Q,O,V]
     ·rcases h.ubv high with ⟨V,x⟩|⟨V,x,YD,YB⟩|⟨V,x,YD,YB⟩|⟨V,x,YD,YB,YG⟩|⟨V,x,YD,YB,YG⟩
      ·linarith only[O,V]
      ·linarith only[C,J,o,B,P,n,j,h.pay.floor,l,hg,A,E,I,Q,O,s]
      ·linarith only[C,J,o,B,n,j,h.pay.floor,l,hg,A,E,I,Q,O,s,x]
      ·linarith only[C,J,B,P,n,j,l,hg,d,A,E,I,Q,O,x,YB]
      ·linarith only[C,J,B,P,n,j,l,hg,d,A,E,I,Q,O,x,YB]
   ·rcases h.vCases with m|⟨m,YI,YP,YO,YN,YL⟩
    ·rcases h.ubv high with ⟨O,R⟩|⟨O,R,s,f⟩|⟨O,R,s,f⟩|⟨O,R,s,f,YF⟩|⟨O,R,s,f,YF⟩
     ·linarith only[C,N,B,P,S,h.pay.floor,av,d,A,U,lm,K,E,I,Q,R]
     ·linarith only[C,N,D,B,S,l,d,A,U,K,E,I,Q,O,R,f]
     ·linarith only[C,N,o,S,l,yn,ya,A,lm,K,E,I,Q,m,O,R,f]
     ·linarith only[C,N,D,B,S,l,d,A,lm,K,E,I,Q,O,R,f]
     ·linarith only[C,N,D,B,S,l,d,A,lm,K,E,I,Q,O,R,f]
    ·linarith only[C,N,P,S,M,h.pay.floor,d,A,U,K,E,I,Q,m,YI,YL]
   ·rcases se K E with ⟨m,YI⟩|m
    ·simp only at YI
     rcases h.ubv high with ⟨O,R⟩|⟨O,R,s,f⟩|⟨O,R,s,f⟩|⟨O,R,s,f,YF⟩|⟨O,R,s,f,YF⟩
     ·rcases h.cash67 with V|⟨V,x⟩
      ·linarith only[O,V]
      ·linarith only[C,J,N,D,W,S,h.pay.floor,av,d,A,U,lm,K,E,I,x]
     ·linarith only[C,J,N,D,B,S,l,d,A,U,K,E,I,O,R,f]
     ·rcases h.vCases with V|⟨V,x,YD,YB,YG,YK⟩
      ·rcases ubS h.q.hp (by decide) (84) with YC|YC
       ·linarith only[o,P,YH,hg,lm,R,YC]
       ·linarith only[C,J,N,o,S,l,A,lm,K,E,I,O,R,f,V,YC]
      ·linarith only[o,W,U,s,V,x]
     ·rcases h.vCases with V|⟨V,x,YD,YB,YG,YK⟩
      ·linarith only[C,J,N,D,B,S,l,d,A,lm,K,E,I,O,R,f]
      ·linarith only[d,U,R,V,x]
     ·linarith only[C,J,N,D,B,S,l,d,A,lm,K,E,I,O,R,f]
    ·rcases h.ubv high with ⟨O,R⟩|⟨O,R,s,f⟩|⟨O,R,s,f⟩|⟨O,R,s,f,YF⟩|⟨O,R,s,f,YF⟩
     ·linarith only[C,J,N,P,S,h.pay.floor,av,yn,ya,d,A,U,lm,K,I,m,R]
     ·linarith only[C,J,N,D,B,S,l,d,A,U,K,I,m,O,R,f]
     ·linarith only[C,J,N,P,S,l,uv,d,A,U,high.w5,K,I,m,O,f]
     ·linarith only[C,J,N,D,B,S,l,d,A,lm,K,I,m,O,R,f]
     ·linarith only[C,J,N,D,B,S,l,d,A,lm,K,I,m,O,R,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with g|⟨g,YJ⟩|g
   ·linarith only[J,N,D,W,B,n,j,F,M,av,A,la,K,YA,y,g]
   ·linarith only[N,D,W,B,n,j,F,M,av,A,la,K,YA,y,g,YJ]
   ·linarith only[J,N,P,S,M,h.pay.floor,av,yn,ya,d,A,U,lm,K,YA,y,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with g|⟨g,YJ,YM⟩|g
   ·linarith only[J,N,D,W,B,n,j,F,M,av,cm,A,la,K,y,g]
   ·linarith only[D,W,S,j,F,M,av,cm,U,lm,la,K,y,g,YJ,YM]
   ·linarith only[J,N,P,S,M,h.pay.floor,av,yn,ya,cm,d,A,U,lm,K,y,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,N,D,W,S,j,F,M,un,av,cm,U,lm,la,YA,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6046 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F6046 z:=by
 have h:=pay ⟨30514421,25004712,-31630763,6234493,19328653,-25563006,-6344924,0,2014231,30940506,638587,2163947,-9067071,0,336867,686033,943604⟩ ⟨by decide,by decide,by decide,cast76xa467k4⟩
 dsimp only [F6046,holds,coords,R6046,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb1009k0:JRulesB72 .z .psi 2048 ⟨23892072,15928215,-109759397,22541013,34836031,-41449189,-1350607,0,25571068,119353211,0,16742681,-32099744,44766,5181153,0,112549⟩ 0 0:=by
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
  rcases cost with ⟨C,D,YB,P⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases uqn (mix) C (by omega) with ⟨f,V,s,l⟩|⟨f,V,s,l,YG⟩
   ·rcases h.vCases with S|⟨S,YA,YF,YE,YD,YC⟩
    ·rcases h.ucJ with ⟨M,N⟩|⟨M,N⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩
     ·linarith only[lev,A,B,U,m,G,h.so,K,n,uk,Q,C,D,P,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by omega) (0) with g|g
      ·linarith only[lev,A,B,h.q.hs,G,h.so,K,re,j,O,C,D,P,S,M]
      ·linarith only[lev,A,B,G,h.so,K,h.limit,re,j,ya,O,C,D,P,S,M,g]
     ·linarith only[lev,A,B,U,G,K,j,o,O,C,D,P,S,M,N,R]
     ·linarith only[lev,A,B,h.q.he.2,G,K,j,o,O,C,D,P,S,M,N,R]
     ·linarith only[lev,A,B,h.q.he.2,G,K,j,o,O,C,D,P,S,M,N,R]
     ·linarith only[lev,A,B,U,G,K,j,o,O,C,D,P,S,M,N,R]
     ·linarith only[lev,A,B,h.q.he.2,G,K,j,o,O,C,D,P,S,M,N,R]
    ·linarith only[lev,A,B,U,G,K,E,n,o,Q,d,C,D,P,S]
   ·linarith only[lev,A,B,G,h.so,E,re,n,Q,O,d,C,D,P,l,lev]
  ·rcases uhz (mix) C (by omega) with ⟨f,V⟩|⟨f,V,s⟩
   ·linarith only[lev,A,B,I,F,J,G,K,E,n,Q,O,hz.hw,C,D,lev]
   ·linarith only[lev,A,B,I,F,J,G,E,n,Q,O,hz.hw,C,D,V,lev]
  ·obtain ⟨f,V⟩:=ugc (mix) C (by omega)
   rcases h.noGPay with S|⟨S,YA⟩|S
   ·linarith only[lev,A,F,m,J,h.b0,h.so,az,hz.hw,C,lev,S]
   ·linarith only[lev,A,B,I,F,J,G,K,n,Q,O,hz.hw,C,D,lev,S]
   ·rcases h.ucJ with ⟨M,N⟩|⟨M,N⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩|⟨M,N,R,W⟩
    ·linarith only[lev,A,B,I,F,J,G,K,n,Q,O,hz.hw,C,D,lev,M]
    ·linarith only[lev,A,B,I,U,G,K,h.limit,n,j,uv,o,Q,C,D,lev,N]
    ·linarith only[lev,A,B,I,F,m,G,K,n,j,o,Q,O,C,D,lev]
    ·linarith only[lev,A,B,I,F,J,h.q.hr,G,K,n,j,Q,O,C,D,lev]
    ·linarith only[lev,A,B,I,F,J,h.q.hr,G,K,n,j,Q,O,C,D,lev]
    ·linarith only[lev,A,B,I,F,m,J,G,K,n,j,Q,O,C,D,lev]
    ·linarith only[lev,A,B,I,F,m,J,G,K,n,j,Q,O,C,D,lev]
  ·obtain ⟨f,V⟩:=ugT (mix) C (by omega)
   linarith only[lev,A,B,I,F,J,h.q.hr,G,K,E,n,Q,O,C,D,lev]
  ·rcases uqo (mix) C (by omega) with ⟨f,V,s⟩|⟨f,V,s⟩|⟨f,V⟩
   ·linarith only[lev,A,B,I,U,G,K,E,j,uv,o,d,x,C,D,lev]
   ·linarith only[lev,A,B,I,U,G,E,j,uv,o,d,x,C,D,V,lev]
   ·linarith only[lev,A,B,I,U,G,K,E,j,uv,o,d,x,D,f,lev]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by omega) with ⟨E,I⟩|⟨E,I,S⟩
   ·rcases hf with R|R
    ·linarith only[lev,A,Q,F,h.q.he.2,D,h.q.hK,h.bi,h.so,N,K,P,U,M,C,lev,R]
    ·linarith only[lev,A,Q,F,O,D,h.b0,h.so,N,K,j,W,f,U,M,B,C,lev,R]
   ·linarith only[lev,A,Q,F,O,D,h.b0,h.so,N,K,P,M,gr,her,C,E,lev]
  ·obtain ⟨E,I,S⟩:=uet (ucN mix hp) B (by omega)
   linarith only[lev,A,Q,F,O,D,h.b0,h.so,N,K,P,M,gr,her,B,C,lev]
  ·rcases umh (ucN mix hp) B (by omega) with ⟨E,I,S⟩|⟨E,I⟩
   ·linarith only[lev,A,Q,O,D,h.bi,N,K,P,M,ef,gr,her,B,J,I,lev]
   ·linarith only[lev,A,F,D,h.bi,N,h.pay.pole.1,K,P,V,M,hw,gr,her,J,E,lev]
  ·obtain ⟨E,I⟩:=uqh (ucN mix hp) B (by omega)
   linarith only[lev,A,F,D,h.q.hv.2,h.bi,N,K,P,V,M,hw,gr,her,B,J,lev]
  ·obtain ⟨E,I⟩:=uqi (ucN mix hp) B (by omega)
   linarith only[lev,A,F,D,h.q.hv.2,h.bi,N,K,P,V,M,hw,gr,her,B,C,lev]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with D|D
  ·specialize eqn D
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 D
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl D).1 hL
    rcases nu with E|E
    ·linarith only[lev,A,F,B,O,J,K,C,j,U,V,W,P,N,hs,wx0,wx1,lev,lh,E]
    ·linarith only[lev,A,F,B,I,O,J,K,S,f,P,N,hk,wx0,wx1,lev,lh,E]
   ·rcases nu with E|E
    ·linarith only[lev,A,F,B,I,O,J,K,C,U,V,W,P,N,hk,wx0,wx1,wx3,lev,E]
    ·linarith only[lev,A,F,B,I,O,J,K,S,f,P,N,hk,wx0,wx1,wx3,lev,E]
   ·rcases nu with E|E
    ·linarith only[lev,A,F,B,O,J,K,C,j,U,V,W,P,N,hs,lmu,wx0,wx3,lev,E]
    ·linarith only[lev,A,F,B,I,O,J,K,S,f,P,N,hk,lmu,wx0,wx3,lev,E]
   ·have lz:=(logs rfl D).2 wx0
    linarith only[lev,A,F,B,h.q.hs,h.bi,J,K,S,m,N,hk,rv,D,wx2,lev,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-2*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   rcases nu with Q|Q
   ·linarith only[lev,A,B,I,h.q.hr,O,J,K,C,j,U,n,N,hk,lmu,D,y71,lev,Q]
   ·linarith only[lev,A,B,I,O,J,K,C,m,n,N,hk,rv,lmu,D,y71,lev,Q]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY D
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨B,J,O,d⟩|⟨B,J,O⟩|⟨B,J,O⟩|⟨B,J⟩|⟨B,J,O,d⟩|⟨B,J,O⟩|⟨B,J,O,_⟩|⟨B,J⟩
   ·have lz:=(logs rfl D).1 J
    obtain ⟨W,V,x,YC⟩:=compatibleMain67x0 (extra) B (by omega)
    linarith only[lev,A,M,h.q.hv.2,h.q.ha,f,h.so,hg,hw,C,B,lev]
   ·obtain ⟨W,V,x⟩:=compatibleMain67x1 (extra) B (by omega)
    linarith only[lev,A,M,h.q.hv.2,h.q.ha,f,h.so,hg,hw,C,B,lev]
   ·have lz:=(logs rfl D).1 J
    obtain ⟨W,V,x⟩:=uqj (extra) B (by omega)
    linarith only[lev,A,I,M,f,h.so,N,m,s,hg,S,hw,C,la,B,O,lev,lz]
   ·obtain ⟨W,V⟩:=uqk (extra) B (by omega)
    linarith only[lev,A,I,K,E,M,f,N,F,m,s,hg,S,C,la,B,J,lev]
   ·have lz:=(logs rfl D).1 J
    obtain ⟨W,V,x,YC⟩:=uql (extra) B (by omega)
    rcases ubS h.q.hp (by omega) (819) with o|o
    ·linarith only[lev,A,I,M,f,N,F,s,yn,ya,hg,S,C,la,B,d,lev,lz,o]
    ·linarith only[lev,A,I,E,Q,f,h.so,N,m,s,S,C,la,D,B,d,lz,o]
   ·obtain ⟨W,V,x⟩:=uqm (extra) B (by omega)
    linarith only[lev,A,I,K,E,M,f,N,F,m,s,hg,S,C,la,B,O,lev]
   ·have lz:=(logs rfl D).1 J
    obtain ⟨W,V,x,_⟩:=uiO (extra) B (by omega)
    linarith only[lev,A,I,E,h.bi,N,F,m,s,S,C,R,l,D,B,O,lev,lz]
   ·obtain ⟨W,V⟩:=ued (extra) B (by omega)
    rcases se D B with ⟨o,n⟩|o
    ·simp only at n
     rcases h.ubv high with ⟨P,U⟩|⟨P,U,g,YA⟩|⟨P,U,g,YA⟩|⟨P,U,g,YA,YB⟩|⟨P,U,g,YA,YB⟩
     ·linarith only[lev,A,I,K,E,Q,h.bi,N,s,S,C,R,l,D,B,n,lev,P]
     ·linarith only[lev,A,I,K,E,M,h.bi,N,m,yn,ya,S,C,R,D,B,n,lev,P]
     ·linarith only[lev,A,I,K,Q,h.bi,N,m,S,C,R,D,B,n,lev,P,U,g]
     ·linarith only[lev,A,I,K,E,Q,h.bi,N,m,S,C,l,D,B,n,lev,P,U]
     ·linarith only[lev,A,I,K,E,Q,h.bi,N,m,S,C,l,D,B,n,lev,P,U]
    ·linarith only[lev,A,I,K,E,h.bi,N,F,m,s,S,C,R,l,D,J,o,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,K,E,Q,f,N,F,m,s,S,C,l,la,D,j,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,K,E,Q,f,N,F,m,s,cm,S,C,l,la,D,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[lev,A,K,E,M,f,N,F,m,s,S,C,R,la,D,j,y,lev]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6058 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 2048 d C E → 0≤d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6058 z:=by
 have h:=pay ⟨23892072,15928215,-109759397,22541013,34836031,-41449189,-1350607,0,25571068,119353211,0,16742681,-32099744,44766,5181153,0,112549⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb1009k0⟩
 dsimp only [F6058,holds,coords,R6058,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt609k1:EvenRules53 2048 ⟨73185929,73185929,-113936793,32521601,24446921,-56968382,-32555364,8108513,48762479,10,0,-12162764,27937,0,0,0,0⟩:=by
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
  rcases cost with J|J|J
  ·rcases h.vCases with C|⟨C,L,Q,P,d,W⟩
   ·rcases h.ucJ with ⟨D,F⟩|⟨D,F⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩|⟨D,F,K,S⟩
    ·linarith only[lev,B,A,f,R,N,U,E,O,J,C,D]
    ·rcases ubS h.q.hp (by decide) (0) with V|V
     ·linarith only[lev,B,A,G,h.q.hs,M,R,E,J,D,V]
     ·linarith only[lev,B,h.q.he.2,A,h.b0,h.so,M,N,J,C,D,F,V]
    ·linarith only[lev,B,A,M,N,E,O,J,C,D,F,K]
    ·linarith only[lev,B,A,M,N,E,O,J,C,D,F,K]
    ·linarith only[lev,B,A,M,N,E,O,J,C,D,F,K]
    ·linarith only[lev,B,A,M,N,E,O,J,C,D,F,K]
    ·linarith only[lev,B,A,M,N,E,O,J,C,D,F,K]
   ·linarith only[lev,B,A,h.b0,h.so,h.pay.pole.1,R,m,j,J,C,W]
  ·rcases h.ucJ with ⟨C,L⟩|⟨C,L⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩|⟨C,L,Q,P⟩
   ·linarith only[lev,B,I,A,o,R,N,U,E,O,J,C]
   ·linarith only[lev,B,A,h.limit,s,M,n,N,m,U,J,L]
   ·linarith only[lev,B,I,A,G,M,R,N,E,O,J,C]
   ·linarith only[lev,B,I,A,G,M,R,N,E,O,J,C]
   ·linarith only[lev,B,I,A,G,M,R,N,E,O,J,C]
   ·linarith only[lev,B,I,A,G,M,R,N,E,O,J,C]
   ·linarith only[lev,B,I,A,G,M,R,N,E,O,J,C]
  ·linarith only[lev,B,h.q.he.2,A,h.b0,h.so,h.pay.pole.1,M,f,R,j,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 F R hw
  norm_num[ubJ] at lev
  obtain ⟨Q,O,n,j,N,U,o,m,P,E,f,S,x,s⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have M:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by omega) (0) with I|I
  ·rcases step53 k (1) with C|C
   ·rcases h.vCases with D|⟨D,W,L,K,V,J⟩
    ·linarith only[lev,M,B,h.b0,h.so,A,Q,O,P,E,F,I,D]
    ·linarith only[lev,M,B,h.q.hi,h.q.hv.2,A,E,F,C,L,K,J]
   ·linarith only[lev,M,B,h.q.hi,h.q.hv.2,h.b0,h.so,A,N,E,F,I,C]
  ·linarith only[lev,M,B,h.q.hi,h.b0,h.so,A,U,E,S,F,R,hw,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  obtain ⟨j,U,V,N,R,K,W,S,f,E,Q,P,I,m⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=high.eq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have F:=high.hi
  have n:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨O,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with J|⟨J,M,x,s,o,L⟩
  ·rcases ubV hb0 (by omega) (2) with A|A
   ·linarith only[lev,C,h.q.hv.2,h.q.ha,h.b0,h.so,B,K,E,I,F,D,J,A]
   ·linarith only[lev,C,h.q.hi,N,K,E,P,I,F,D,O,J,A]
  ·rcases ubV hb0 (by omega) (2) with A|A
   ·linarith only[lev,C,h.q.hi,h.q.hv.2,h.b0,h.so,B,E,I,F,D,M,L,A]
   ·linarith only[lev,C,h.q.hi,B,E,I,F,D,high.w2,J,M,L,A]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6067 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F6067 z:=by
 have h:=pay ⟨73185929,73185929,-113936793,32521601,24446921,-56968382,-32555364,8108513,48762479,10,0,-12162764,27937,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xt609k1⟩⟩
 dsimp only [F6067,holds,coords,R6067,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt1075k0:Rules53 .g 256 ⟨32527387,500,-90196080,20024531,25073634,-12571138,-12502403,0,1777596,71969254,0,10842299,-13174447,4000000002,1255243,0,905954⟩:=by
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
  rcases cost with ⟨C,D,YA,O⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases h.vCases with N|⟨N,x,YE,YD,YC,YB⟩
   ·rcases h.ucJ with ⟨Q,M⟩|⟨Q,M⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩
    ·linarith only[B,E,J,A,I,m,F,V,f,C,D,O,Q]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with n|n
     ·rcases step53 i (0) with j|j
      ·linarith only[B,G,h.q.hK,I,F,d,V,W,S,D,O,N,j]
      ·rcases step53 k (-1) with s|s
       ·linarith only[B,J,A,G,m,F,R,l,o,C,D,O,s]
       ·linarith only[B,A,G,I,F,V,W,o,C,D,O,j,s]
     ·rcases step53 k (-1) with j|j
      ·linarith only[B,J,A,G,m,F,V,W,o,C,D,O,j]
      ·linarith only[B,I,F,h.limit,d,V,W,ya,S,C,D,O,N,n,j]
    ·linarith only[B,A,I,m,F,V,W,o,C,D,O,N,M,P]
    ·linarith only[B,A,I,m,F,V,W,o,C,D,O,N,M,P]
    ·linarith only[B,A,I,m,F,V,W,o,C,D,O,N,M,P]
    ·linarith only[B,A,I,m,F,V,W,o,C,D,O,N,M,P]
    ·linarith only[B,A,I,m,F,V,W,o,C,D,O,N,M,P]
   ·linarith only[B,E,A,I,F,R,V,f,kz,C,D,O,N]
  ·rcases h.noGPay with N|⟨N,x⟩|N
   ·linarith only[E,J,A,h.b0,m,az,hz.hw,C,N]
   ·linarith only[B,K,E,A,G,I,F,f,S,hz.hw,C,D,N]
   ·rcases h.ucJ with ⟨Q,M⟩|⟨Q,M⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩|⟨Q,M,P,U⟩
    ·linarith only[B,K,E,A,G,I,F,f,S,hz.hw,C,D,Q]
    ·linarith only[B,K,E,A,I,F,h.limit,V,W,uv,f,C,D,M]
    ·linarith only[B,K,E,J,A,G,I,F,V,W,S,C,D]
    ·linarith only[B,K,E,J,A,G,I,F,V,W,S,C,D]
    ·linarith only[B,K,E,J,A,G,I,F,V,W,S,C,D]
    ·linarith only[B,K,E,J,A,G,I,F,V,W,S,C,D]
    ·rcases step53 a (0) with n|n
     ·linarith only[B,K,h.q.hi,G,I,F,d,V,W,av,C,D,P,n]
     ·linarith only[B,K,E,J,A,G,I,F,V,W,S,C,D]
  ·rcases h.noGPay with N|⟨N,x⟩|N
   ·linarith only[E,J,A,h.b0,m,az,hz.hw,C,N]
   ·linarith only[B,K,E,A,G,I,F,f,S,hz.hw,C,D,N]
   ·linarith only[B,K,E,A,G,I,F,R,f,S,hz.hw,C,D]
  ·linarith only[B,K,E,G,I,F,R,o,f,S,hz.hw,C,D]
  ·linarith only[B,K,A,I,F,R,W,l,o,kz,g,C,D]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩
  ·rcases hf with E|E
   ·linarith only[D,V,h.b0,O,h.so,N,A,W,f,K,M,J,C,E]
   ·linarith only[D,I,h.q.hv.1,O,h.so,N,A,U,P,Q,K,M,J,B,C,E]
  ·rcases hf with E|E
   ·linarith only[D,I,h.q.hi,O,h.so,N,A,S,K,M,J,B,C,E]
   ·linarith only[D,I,h.q.hv.1,O,h.so,N,A,U,P,Q,K,M,J,B,C,E]
  ·linarith only[D,I,h.q.hi,O,h.so,N,A,S,K,M,J,gr,B,F]
  ·linarith only[D,V,h.b0,O,N,A,R,K,J,hw,gr,her,B,F]
  ·linarith only[D,V,h.b0,O,N,A,R,K,J,hw,gr,her,B,C]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=j;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,I⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q⟩
   ·rcases nu with C|C
    ·linarith only[E,B,R,N,J,K,A,U,V,W,S,P,hs,hL,D,I,C]
    ·linarith only[E,B,m,N,J,K,A,f,S,P,hs,hL,D,I,C]
   ·rcases nu with C|C
    ·linarith only[E,B,R,N,J,K,A,U,V,W,S,P,hs,D,I,O,C]
    ·linarith only[E,B,m,N,J,K,A,f,S,P,hs,D,I,O,C]
   ·rcases nu with C|C
    ·linarith only[E,B,R,N,J,K,A,U,V,W,S,P,hs,D,I,O,C]
    ·linarith only[E,B,m,N,J,K,A,f,S,P,hs,D,I,O,C]
   ·rcases nu with C|C
    ·linarith only[E,B,j,N,J,K,A,s,U,P,hk,rv,lmu,F,Q,C]
    ·linarith only[E,B,m,j,N,J,K,A,n,P,hs,F,D,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[B,R,N,J,K,A,U,V,W,o,P,hs,hL,lmu,F,y,D]
   ·linarith only[B,j,N,J,K,A,n,o,P,hs,rv,lmu,F,y,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket s with F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,J,K,m⟩|⟨C,J,K⟩|⟨C,J,K⟩|⟨C,J⟩|⟨C,J,K,m⟩|⟨C,J,K⟩|⟨C,J,K,_⟩|⟨C,J⟩
   ·linarith only[I,YB,h.q.ha,h.b0,U,s,hw,A,C]
   ·linarith only[I,YB,h.q.ha,h.b0,U,s,hw,A,C]
   ·linarith only[D,I,h.b0,U,M,B,l,s,f,hw,A,la,C,J,K]
   ·rcases ubS h.q.hp (by decide) (115) with P|P
    ·linarith only[D,N,I,U,M,B,l,yn,ya,s,f,A,la,C,J,P]
    ·linarith only[D,N,E,R,O,U,M,B,j,f,F,C,J,P]
   ·rcases ubS h.q.hp (by decide) (102) with P|P
    ·linarith only[D,I,U,M,B,l,yn,ya,s,f,A,la,C,J,m,P]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[D,E,R,O,M,B,j,ay,f,A,F,C,J,m,P,S]
     ·linarith only[D,E,I,O,U,M,B,j,ya,s,f,A,C,J,m,S]
   ·rcases ubS h.q.hp (by decide) (89) with P|P
    ·linarith only[D,N,I,U,M,B,l,yn,ya,s,f,A,la,C,K,P]
    ·rcases h.ueM high with ⟨S,W⟩|S|⟨S,W,o,x⟩|⟨S,W,o,x⟩
     ·linarith only[D,N,E,h.b0,O,U,M,l,f,A,F,C,K,P,S]
     ·linarith only[D,N,E,R,O,M,B,j,f,A,F,C,K,P,S]
     ·rcases ubS h.q.hp (by decide) (90) with Q|Q
      ·linarith only[D,N,I,O,U,M,d,j,s,f,A,C,K,W,Q]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with YC|YC
       ·linarith only[D,N,E,R,O,M,d,j,ay,f,A,F,C,K,Q,YC]
       ·linarith only[D,N,E,R,O,U,M,d,j,f,F,C,K,Q]
     ·linarith only[D,N,h.q.he.2,I,h.b0,O,U,M,d,j,s,A,C,K,o]
   ·rcases h.vCases with P|⟨P,YA,YH,YG,YF,YE⟩
    ·rcases h.ubv high with ⟨S,W⟩|⟨S,W,o,x⟩|⟨S,W,o,x⟩|⟨S,W,o,x,YD⟩|⟨S,W,o,x,YD⟩
     ·linarith only[D,E,O,M,l,f,A,V,g,F,C,J,K,P,S]
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·linarith only[D,I,O,M,d,j,yn,ya,f,A,V,F,C,J,K,Q]
      ·linarith only[D,E,R,O,M,d,j,A,F,C,J,K,P,W,Q]
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·linarith only[D,O,M,d,j,yn,ya,A,g,F,C,J,K,P,W,Q]
      ·linarith only[D,R,O,M,d,j,high.w5,F,C,J,K,P,W,Q]
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·linarith only[I,YB,s,f,A,g,W,Q]
      ·linarith only[D,E,O,M,d,j,f,A,g,F,C,J,K,P,Q]
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·linarith only[I,YB,s,f,A,g,W,Q]
      ·linarith only[D,E,O,M,d,j,f,A,g,F,C,J,K,P,Q]
    ·linarith only[D,R,O,M,B,f,A,V,F,C,J,K,P,YA,YE]
   ·rcases se F C with ⟨P,YA⟩|P
    ·simp only at YA
     linarith only[D,N,E,R,O,M,B,j,f,A,V,g,F,C,YA]
    ·linarith only[D,N,E,R,O,M,B,j,f,A,V,g,F,J,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,E,O,U,M,B,l,f,A,V,g,la,F,n,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,E,O,U,M,B,l,cm,f,A,V,g,la,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,E,I,O,U,M,B,l,f,A,V,la,F,n,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6075 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤T0 256 z d):F6075 z:=by
 have h:=pay ⟨32527387,500,-90196080,20024531,25073634,-12571138,-12502403,0,1777596,71969254,0,10842299,-13174447,4000000002,1255243,0,905954⟩ ⟨by decide,by decide,by decide,cast76xt1075k0⟩
 dsimp only [F6075,holds,coords,R6075,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb1013k0:JRulesB72 .z .skip 2048 ⟨32083660,21389273,-114929883,28749076,32901097,-61650032,-3334131,0,22621015,133802424,0,14783452,-32696440,4000000002,4686662,692000,277843⟩ 0 0:=by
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
  rcases cost with ⟨B,C,J,I⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·rcases h.vCases with E|⟨E,s,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨G,O⟩|⟨G,O⟩|⟨G,O,S,j⟩|⟨G,O,S,j⟩|⟨G,O,S,j⟩|⟨G,O,S,j⟩|⟨G,O,S,j⟩
    ·linarith only[lev,A,D,P,M,h.so,F,n,f,U,N,B,C,J,I,G]
    ·rcases step53 i (0) with o|o
     ·linarith only[lev,A,D,h.q.hK,M,F,d,m,N,B,C,J,I,E,G,o]
     ·linarith only[lev,A,D,K,h.q.hr,h.q.hK,h.so,F,m,f,B,C,J,I,G,o]
    ·linarith only[lev,A,D,Q,M,F,m,f,N,B,C,J,I,E,G,O,S]
    ·linarith only[lev,A,D,Q,M,F,m,f,N,B,C,J,I,E,G,O,S]
    ·linarith only[lev,A,D,Q,M,F,m,f,N,B,C,J,I,E,G,O,S]
    ·linarith only[lev,A,D,Q,M,F,m,f,N,B,C,J,I,E,G,O,S]
    ·linarith only[lev,A,D,Q,M,F,m,f,N,B,C,J,I,E,G,O,S]
   ·linarith only[lev,A,D,h.q.hi,M,F,R,n,f,U,g,B,C,J,I,E]
  ·rcases h.noGPay with E|⟨E,s⟩|E
   ·linarith only[lev,A,h.q.he.1,P,K,h.b0,h.so,l,hz.hw,B,lev,E]
   ·linarith only[lev,A,D,W,V,K,h.q.hr,M,F,d,n,U,N,B,C,lev,E]
   ·linarith only[lev,A,D,W,V,h.q.he.1,M,F,R,n,f,U,N,hz.hw,B,C,lev]
  ·rcases h.noGPay with E|⟨E,s⟩|E
   ·linarith only[lev,A,h.q.he.1,P,K,h.b0,h.so,l,hz.hw,B,lev,E]
   ·linarith only[lev,A,D,W,V,P,K,M,F,n,U,N,hz.hw,B,C,lev,E]
   ·linarith only[lev,A,D,W,V,P,K,M,F,R,n,U,N,hz.hw,B,C,lev]
  ·linarith only[lev,A,D,W,V,P,K,M,F,R,n,U,N,hz.hw,B,C,lev]
  ·linarith only[lev,A,D,W,V,Q,h.q.hi,M,F,m,uk,f,g,x,B,C,lev]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,I⟩|⟨B,C,I⟩|⟨B,C⟩
  ·rcases hf with J|J
   ·linarith only[lev,A,P,F,E,h.q.he.2,D,h.bi,h.so,O,h.pay.pole.1,W,f,N,K,C,lev,J]
   ·linarith only[lev,A,P,F,E,h.q.he.1,D,h.b0,h.so,O,M,j,U,V,N,K,B,C,lev,J]
  ·linarith only[lev,A,P,F,E,h.q.he.1,D,h.b0,h.so,O,R,M,K,gr,her,B,C,lev]
  ·linarith only[lev,A,P,F,E,D,h.bi,O,R,M,N,K,ef,gr,her,B,I,lev]
  ·linarith only[lev,A,F,E,D,h.q.hv.2,h.bi,O,M,Q,S,K,hw,gr,her,B,I,lev]
  ·linarith only[lev,A,F,E,D,h.q.hv.2,h.bi,O,M,Q,S,K,hw,gr,her,B,C,lev]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,I⟩|⟨C,I,P,O⟩|⟨C,I,P,O⟩|⟨C,I,P⟩
   ·have lh:=(logs rfl F).1 hL
    rcases nu with E|E
    ·linarith only[lev,A,J,D,U,K,N,B,f,j,V,W,R,Q,hk,xmu,C,I,lev,lh,E]
    ·linarith only[lev,A,J,D,S,U,K,N,n,m,R,Q,hk,xmu,C,I,lev,lh,E]
   ·rcases nu with E|E
    ·linarith only[lev,A,J,D,U,K,N,B,f,j,V,W,R,Q,hk,C,I,P,O,lev,E]
    ·linarith only[lev,A,J,D,S,U,K,N,n,m,R,Q,hk,C,I,P,O,lev,E]
   ·rcases nu with E|E
    ·linarith only[lev,A,J,D,U,K,N,B,f,j,V,W,R,Q,hk,lmu,xmu,C,O,lev,E]
    ·linarith only[lev,A,J,D,S,U,K,N,n,m,R,Q,hk,lmu,xmu,C,O,lev,E]
   ·have lz:=(logs rfl F).2 C
    linarith only[lev,A,J,S,h.q.hs,h.bi,K,N,B,o,Q,hk,rv,F,I,P,lev,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[lev,A,D,U,K,N,B,f,j,V,W,s,Q,hs,hL,lmu,xmu,F,y,lev,C]
   ·linarith only[lev,A,S,h.q.hs,h.bi,K,N,B,o,x,s,Q,hk,lmu,xmu,F,y,lev,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket n with F|⟨F,f⟩|⟨F,f⟩|⟨F,f⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,I,J,o⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩|⟨D,I,J,o⟩|⟨D,I,J⟩|⟨D,I,J,_⟩|⟨D,I⟩
   ·have lz:=(logs rfl F).1 I
    linarith only[lev,A,U,h.q.hv.2,h.q.ha,W,V,n,hw,B,D,lev]
   ·linarith only[lev,A,U,h.q.hv.2,h.q.ha,W,V,n,hw,B,D,lev]
   ·have lz:=(logs rfl F).1 I
    linarith only[lev,A,K,M,U,W,V,O,C,j,yn,ya,n,S,hw,B,D,J,lev,lz]
   ·linarith only[lev,A,K,R,M,E,W,V,O,C,g,j,yn,ya,n,S,B,D,I,lev]
   ·have lz:=(logs rfl F).1 I
    linarith only[lev,A,K,E,W,V,O,C,g,j,yn,ya,n,S,B,D,J,o,lev,lz]
   ·rcases ubS h.q.hp (by omega) (716) with N|N
    ·linarith only[lev,A,K,R,U,W,V,O,s,j,yn,ya,n,S,B,D,I,J,lev,N]
    ·linarith only[lev,A,K,R,E,W,V,O,C,g,j,yn,ya,n,S,B,D,I,J,N]
   ·have lz:=(logs rfl F).1 I
    rcases h.ubv high with ⟨N,Q⟩|⟨N,Q,d,x⟩|⟨N,Q,d,x⟩|⟨N,Q,d,x,YA⟩|⟨N,Q,d,x,YA⟩
    ·linarith only[lev,A,K,M,E,h.q.hi,l,O,j,S,B,P,m,F,D,J,lev,lz,N]
    ·linarith only[lev,A,K,M,E,U,l,O,s,S,B,P,F,D,J,lev,lz,N,Q]
    ·linarith only[lev,A,K,M,h.q.hi,l,O,s,S,P,high.w5,F,D,J,lev,lz,N,Q]
    ·linarith only[lev,A,K,M,E,h.q.hi,l,O,s,S,B,m,F,D,J,lev,lz,N,Q]
    ·linarith only[lev,A,K,M,E,h.q.hi,l,O,s,S,B,m,F,D,J,lev,lz,N,Q]
   ·rcases se F D with ⟨N,Q⟩|N
    ·simp only at Q
     linarith only[lev,A,K,R,M,E,l,O,C,s,j,S,B,P,m,F,D,Q,lev]
    ·linarith only[lev,A,K,R,M,E,l,O,C,s,j,S,B,P,m,F,I,N,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,A,R,M,E,W,V,O,C,g,j,S,B,P,m,F,f,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,A,R,M,E,W,V,O,C,g,j,cm,S,B,P,m,F,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,A,R,M,E,W,V,O,C,g,j,S,B,P,m,F,f,y,lev]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6084 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 2048 d C E → 0≤d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6084 z:=by
 have h:=pay ⟨32083660,21389273,-114929883,28749076,32901097,-61650032,-3334131,0,22621015,133802424,0,14783452,-32696440,4000000002,4686662,692000,277843⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb1013k0⟩
 dsimp only [F6084,holds,coords,R6084,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76z1041k2:JRulesB72 .z .psi 256 ⟨172902845,159375500,-249999980,54369441,70630674,-124999975,-5732136,0,64471170,212979704,0,32449238,-67518421,4000000002,10154886,763377,477677⟩ 0 0:=by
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
  rcases cost with ⟨E,D,R,Q⟩|⟨E,D⟩|⟨E,D⟩|⟨E,D⟩|⟨E,D⟩
  ·rcases uqn (mix) E (by decide) with ⟨S,j,YA,YD⟩|⟨S,j,YA,YD,YG⟩
   ·rcases h.vCases with M|⟨M,f,o,l,YF,YE⟩
    ·rcases h.ucJ with ⟨N,O⟩|⟨N,O⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩
     ·linarith only[A,C,B,h.q.hs,K,I,ue,P,g,E,D,R,Q,M,N]
     ·rcases ubS h.q.hp (by decide) (0) with YC|YC
      ·linarith only[A,C,B,h.q.hs,K,I,re,n,P,E,D,R,Q,M,N]
      ·linarith only[A,C,m,B,h.b0,YB,I,n,E,D,R,Q,M,N,YC]
     ·linarith only[A,C,m,B,K,I,n,P,E,D,R,Q,M,N,O,V]
     ·linarith only[A,C,m,B,K,I,n,P,E,D,R,Q,M,N,O,V]
     ·linarith only[A,C,m,B,K,I,n,P,E,D,R,Q,M,N,O,V]
     ·linarith only[A,C,m,B,K,I,n,P,E,D,R,Q,M,N,O,V]
     ·linarith only[A,C,m,B,K,I,n,P,E,D,R,Q,M,N,O,V]
    ·linarith only[A,C,B,K,I,U,s,d,W,kz,E,D,R,Q,M]
   ·linarith only[A,C,B,K,YB,U,s,ue,W,P,E,D,R,Q,YD]
  ·rcases uhz (mix) E (by decide) with ⟨S,j⟩|⟨S,j,YA⟩
   ·rcases h.noGPay with M|⟨M,f⟩|M
    ·linarith only[A,J,h.q.hv.1,h.q.hv.2,h.b0,YB,az,hz.hw,E,M]
    ·linarith only[A,C,F,G,J,B,K,I,s,W,P,hz.hw,E,D,M]
    ·rcases h.ucJ with ⟨N,O⟩|⟨N,O⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩|⟨N,O,V,x⟩
     ·linarith only[A,C,F,G,J,B,h.q.hr,K,I,s,W,P,E,D,N]
     ·linarith only[A,C,F,G,B,K,I,h.limit,s,n,uv,d,W,E,D,O]
     ·linarith only[A,C,F,G,J,B,h.q.hv.1,K,I,s,n,W,P,E,D]
     ·linarith only[A,C,F,G,J,B,h.q.hr,K,I,s,n,W,P,E,D]
     ·linarith only[A,C,F,G,J,B,h.q.hr,K,I,s,n,W,P,E,D]
     ·linarith only[A,C,F,G,J,B,K,I,s,n,ue,W,P,E,D]
     ·linarith only[A,C,F,G,J,B,K,I,s,n,ue,W,P,E,D]
   ·linarith only[A,C,F,G,J,B,K,U,s,W,P,hz.hw,E,D,j]
  ·obtain ⟨S,j⟩:=ugc (mix) E (by decide)
   linarith only[A,C,F,G,J,B,K,I,U,s,W,P,hz.hw,E,D]
  ·obtain ⟨S,j⟩:=ugT (mix) E (by decide)
   linarith only[A,C,F,G,J,B,K,I,U,s,W,P,hz.hw,E,D]
  ·rcases uqo (mix) E (by decide) with ⟨S,j,YA⟩|⟨S,j,YA⟩|⟨S,j⟩
   ·linarith only[A,C,F,B,h.q.hv.2,K,I,n,uv,d,kz,g,E,D,j]
   ·linarith only[A,C,F,G,B,h.q.hv.2,K,n,uv,d,kz,g,E,D,j]
   ·rcases h.ucJ with ⟨M,f⟩|⟨M,f⟩|⟨M,f,o,l⟩|⟨M,f,o,l⟩|⟨M,f,o,l⟩|⟨M,f,o,l⟩|⟨M,f,o,l⟩
    ·linarith only[A,C,F,G,B,K,I,uv,uk,d,kz,g,D,S,M]
    ·linarith only[A,C,F,G,B,K,I,s,n,uv,d,kz,g,D,S]
    ·linarith only[A,C,F,G,B,h.b0,YB,I,s,n,uv,d,D,S,f,o]
    ·linarith only[A,C,F,G,B,h.b0,YB,I,s,n,uv,d,D,S,f,o]
    ·linarith only[A,C,F,G,B,h.b0,YB,I,s,n,uv,d,D,S,f,o]
    ·linarith only[A,C,F,G,B,h.b0,YB,I,s,n,uv,d,D,S,f,o]
    ·linarith only[A,C,F,G,B,h.b0,YB,I,s,n,uv,d,D,S,f,o]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨F,J⟩|⟨F,J,U⟩
   ·rcases hf with P|P
    ·linarith only[A,I,E,h.q.he.2,D,h.q.hK,h.bi,h.so,O,R,Q,N,S,M,C,P]
    ·linarith only[A,I,E,h.q.he.1,D,h.b0,h.so,O,h.pay.pole.1,V,f,N,S,M,B,C,P]
   ·linarith only[A,I,E,D,h.b0,h.so,O,R,Q,N,S,M,gr,her,C,F]
  ·obtain ⟨F,J,U⟩:=uet (ucN mix hp) B (by decide)
   linarith only[A,I,E,D,h.b0,h.so,O,W,R,N,S,M,gr,her,B,C]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨F,J,U⟩|⟨F,J⟩
   ·linarith only[A,E,D,h.b0,h.so,O,R,Q,N,M,ef,gr,her,B,K,J]
   ·linarith only[A,I,E,D,h.bi,O,h.pay.pole.1,V,Q,N,M,hw,gr,her,K,F]
  ·obtain ⟨F,J⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,I,E,D,h.q.hv.2,h.bi,O,R,Q,N,M,hw,gr,her,B,K]
  ·obtain ⟨F,J⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,I,E,D,h.q.hv.2,h.bi,O,R,Q,N,M,hw,gr,her,B,C]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with C|C
  ·specialize eqn C
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 C
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl C).1 hL
    rcases nu with D|D
    ·linarith only[A,I,E,B,N,J,K,F,U,V,P,O,hk,hX,wx0,wx1,lh,D]
    ·linarith only[A,I,B,m,N,J,K,S,W,P,O,hk,hX,wx0,wx1,lh,D]
   ·rcases nu with D|D
    ·linarith only[A,I,E,B,N,J,K,F,U,V,P,O,hk,wx0,wx1,wx2,wx3,D]
    ·linarith only[A,I,B,m,N,J,K,S,W,P,O,hk,wx0,wx1,wx2,wx3,D]
   ·rcases nu with D|D
    ·linarith only[A,I,E,B,N,J,K,F,U,V,P,O,hk,wx0,wx1,wx2,wx3,D]
    ·linarith only[A,I,B,m,N,J,K,S,W,P,O,hk,wx0,wx1,wx2,wx3,D]
   ·have lz:=(logs rfl C).2 wx0
    linarith only[A,I,E,B,h.q.hs,N,J,K,S,f,hk,rv,C,wx1,wx2,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[A,E,B,N,J,K,F,U,V,j,O,hs,rv,lmu,xmu,C,y71,Q]
   ·linarith only[A,E,B,N,J,K,S,f,j,O,hk,rv,lmu,xmu,C,y71,Q]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,g⟩|⟨D,g⟩|⟨D,g⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY D
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,K,P,d⟩|⟨C,K,P⟩|⟨C,K,P⟩|⟨C,K⟩|⟨C,K,P,d⟩|⟨C,K,P⟩|⟨C,K,P,_⟩|⟨C,K⟩
   ·have lz:=(logs rfl D).1 K
    obtain ⟨o,n,YB,YE⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,f,h.q.hv.2,h.q.ha,W,V,hg,hw,B,C]
   ·obtain ⟨o,n,YB⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,f,h.q.hv.2,h.q.ha,W,V,hg,hw,B,C]
   ·have lz:=(logs rfl D).1 K
    obtain ⟨o,n,YB⟩:=uqj (extra) C (by decide)
    linarith only[A,I,Q,f,W,V,O,E,un,s,hg,m,hw,B,C,P,lz]
   ·obtain ⟨o,n⟩:=uqk (extra) C (by decide)
    linarith only[A,I,J,Q,M,F,W,V,O,E,un,s,hg,m,B,C,K]
   ·have lz:=(logs rfl D).1 K
    obtain ⟨o,n,YB,YE⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (102) with U|U
    ·linarith only[A,I,f,W,V,O,E,un,s,hg,B,la,C,P,d,lz,U]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[A,I,M,F,x,O,ut,s,ay,m,B,D,C,P,d,lz,U,N]
     ·linarith only[A,I,F,W,V,O,ut,s,ya,m,B,D,C,P,d,lz,U,N]
   ·obtain ⟨o,n,YB⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (89) with U|U
    ·linarith only[A,I,J,f,W,V,O,E,un,s,hg,B,la,C,K,P,U]
    ·rcases h.ueM high with ⟨N,S⟩|N|⟨N,S,j,l⟩|⟨N,S,j,l⟩
     ·linarith only[A,I,J,M,F,W,V,O,s,m,B,D,C,K,P,U,N]
     ·linarith only[A,I,J,M,F,x,O,ut,s,m,B,D,C,K,P,U,N]
     ·linarith only[A,I,J,F,W,V,O,un,ut,uv,hg,m,B,C,K,P,S]
     ·linarith only[A,I,J,h.q.he.2,F,f,W,V,O,ut,hg,B,C,K,P,N,j]
   ·have lz:=(logs rfl D).1 K
    obtain ⟨o,n,YB,_⟩:=uiO (extra) C (by decide)
    linarith only[A,I,Q,M,F,x,O,E,ut,s,m,R,lm,D,C,P,lz]
   ·obtain ⟨o,n⟩:=ued (extra) C (by decide)
    rcases se D C with ⟨U,YA⟩|U
    ·simp only at YA
     rcases h.ubv high with ⟨N,S⟩|⟨N,S,j,l⟩|⟨N,S,j,l⟩|⟨N,S,j,l,YC⟩|⟨N,S,j,l,YC⟩
     ·linarith only[A,I,J,Q,F,x,O,uv,s,m,B,R,lm,D,C,YA,N]
     ·linarith only[A,I,J,Q,M,F,x,O,ut,yn,ya,m,B,R,D,C,YA,N]
     ·linarith only[A,I,J,Q,F,x,O,ut,m,B,R,D,C,YA,N,S,j]
     ·linarith only[A,I,J,Q,F,x,O,ut,m,B,lm,D,C,YA,N,S,j]
     ·linarith only[A,I,J,Q,F,x,O,ut,m,B,lm,D,C,YA,N,S,j]
    ·rcases h.vCases with N|⟨N,S,j,l,YC,YD⟩
     ·linarith only[A,I,J,Q,M,F,x,O,ut,s,yn,ya,R,lm,D,K,U,N]
     ·linarith only[A,I,J,Q,F,x,O,E,m,B,R,D,K,U,N,S,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,J,Q,M,F,W,V,O,E,un,s,m,B,R,D,g,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,J,Q,M,F,W,V,O,E,un,s,cm,m,B,R,D,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,J,Q,M,F,W,V,O,E,un,s,m,B,R,D,g,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6095 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6095 z:=by
 have h:=pay ⟨172902845,159375500,-249999980,54369441,70630674,-124999975,-5732136,0,64471170,212979704,0,32449238,-67518421,4000000002,10154886,763377,477677⟩ (0) (0) ⟨by decide,by decide,by decide,jet76z1041k2⟩
 dsimp only [F6095,holds,coords,R6095,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76t907k0:uAos .skip 128 ⟨780141555,554246600,-645357827,250108235,289752644,-177537431,-155832517,-19822190,173254732,72570744,0,86782225,-156802602,37012467,25359722,0,0⟩ 0 18506232:=by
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
  rcases cost with ⟨A,J,g,d⟩|⟨A,J⟩|⟨A,J⟩|⟨A,J⟩|⟨A,J⟩
  ·have O:0≤yJ+2*z:=by clear * - jet A h;have:=h.cz;omega
   rcases h.vCases with G|⟨G,V,YH,YG,YF,YE⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
    ·linarith only[C,E,o,h.q.hs,M,D,B,W,Q,A,J,O,G,F]
    ·rcases ubS h.q.hp (by decide) (0) with S|S
     ·linarith only[C,l,M,h.so,D,B,I,R,Q,P,A,J,O,F,S]
     ·linarith only[C,K,E,M,h.so,D,I,f,s,R,A,J,O,G,S]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
    ·linarith only[C,E,M,D,B,W,m,Q,x,A,J,O,G,F]
    ·linarith only[R,V,F]
  ·have O:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.noGPay with G|⟨G,V⟩|G
   ·linarith only[K,l,h.q.hv.2,h.b0,h.so,az,hz.hw,A,G]
   ·linarith only[C,N,K,E,o,M,D,I,j,R,P,hz.hw,A,O,G]
   ·rcases h.vCases with F|⟨F,U,YD,YC,YB,YA⟩
    ·linarith only[C,N,E,M,D,B,I,W,R,Q,P,hz.hw,A,O,F]
    ·linarith only[C,N,K,E,M,D,B,W,R,Q,P,A,O,F,U]
  ·have O:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,N,K,E,o,M,D,B,I,j,R,P,hz.hw,A,O]
  ·have O:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,N,K,E,o,M,D,B,I,j,R,P,hz.hw,A,O]
  ·have O:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases ubS h.q.hp (by decide) (15) with G|G
   ·linarith only[l,m,n,A,G]
   ·rcases h.neg hz with F|⟨F,U⟩
    ·linarith only[C,N,E,M,h.so,D,B,I,f,s,R,x,A,O,G]
    ·linarith only[C,N,E,M,D,I,f,uv,R,m,A,O,G,F,U]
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
  have I:-256≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,O⟩|⟨A,B,O⟩|⟨A,B⟩
  ·linarith only[E,D,h.bi,h.so,h.cz,C,M,K,J,N,F,P,gr,her,A,I]
  ·linarith only[E,D,h.bi,h.so,h.cz,C,M,K,J,N,F,P,gr,her,A,I]
  ·linarith only[E,D,h.bi,h.so,h.cz,C,M,K,J,N,F,P,ef,her,A,I]
  ·linarith only[E,h.q.he.2,D,h.q.hv.2,h.bi,h.cz,C,M,K,J,N,F,hw,her,A,I]
  ·linarith only[E,h.q.he.2,D,h.q.hv.2,h.bi,h.cz,C,M,K,J,N,F,hw,her,A,I]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step V with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 I
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨B,K⟩,N⟩|⟨⟨B,K,W,n⟩,N⟩|⟨⟨B,K,W,n⟩,N⟩|⟨⟨B,K,W⟩,N⟩
   ·rcases nu with F|F
    ·linarith only[J,C,E,U,o,Q,O,P,A,f,S,V,hs,hL,B,N,F]
    ·linarith only[J,C,E,g,Q,O,P,R,m,j,S,V,hs,hL,B,N,F]
   ·rcases nu with F|F
    ·linarith only[J,C,E,U,o,Q,O,P,A,f,S,V,hs,B,K,N,F]
    ·linarith only[J,C,E,g,Q,O,P,R,m,j,S,V,hs,B,K,N,F]
   ·rcases nu with F|F
    ·linarith only[J,C,E,U,o,Q,O,P,A,f,S,V,hs,B,K,N,F]
    ·linarith only[J,C,E,g,Q,O,P,R,m,j,S,V,hs,B,K,N,F]
   ·linarith only[J,E,Q,O,P,A,R,l,uk,s,S,hs,rv,I,B,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=rest3 (by omega)
   norm_num[urn,urj] at N
   rcases nu with B|B
   ·linarith only[C,E,U,o,Q,O,P,A,x,f,S,d,hk,lmu,I,N,B]
   ·linarith only[E,h.q.hs,Q,O,P,A,R,x,s,S,d,hk,rv,lmu,I,N,B]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket n with D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm D
   simp only[Main,urn,urj] at jm
   rcases one with ⟨B,E,f,YC⟩|⟨B,E,f⟩|⟨B,E,f⟩|⟨B,E⟩|⟨B,E,f,YC⟩|⟨B,E,f⟩|⟨B,E,f,_⟩|⟨B,E⟩
   ·have O:-256≤yJ:=by clear * - jm B;omega
    linarith only[N,x,h.q.ha,h.b0,S,n,hw,A,B]
   ·have O:-256≤yJ:=by clear * - jm B;omega
    linarith only[N,x,h.q.ha,h.b0,S,n,hw,A,B]
   ·have O:-256≤yJ:=by clear * - jm B;omega
    linarith only[C,N,h.b0,S,I,V,m,U,n,d,hw,A,la,B,E,O]
   ·have O:-256≤yJ:=by clear * - jm B;omega
    linarith only[C,R,J,F,N,h.b0,S,I,V,m,U,n,A,la,B,O]
   ·have O:-128≤yJ:=by clear * - jm B;omega
    rcases ubS h.q.hp (by decide) (51) with K|K
    ·rcases step53 i (0) with M|M
     ·linarith only[C,N,h.b0,S,I,V,m,U,n,A,la,B,E,O,K,M]
     ·linarith only[C,h.q.he.2,N,h.q.ha,S,I,V,m,U,n,A,la,B,E,O,M]
    ·linarith only[C,J,F,P,S,I,V,m,U,d,A,D,B,E,O,K]
   ·have O:128≤yJ:=by clear * - jm B;omega
    rcases ubS h.q.hp (by decide) (44) with K|K
    ·linarith only[C,R,h.q.he.2,N,h.b0,S,I,o,m,U,n,A,la,B,O,K]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
     ·linarith only[C,R,J,F,P,S,I,V,m,d,A,D,B,O,K,M]
     ·linarith only[C,R,F,N,P,S,I,V,m,U,n,A,B,O,K,M]
   ·have O:-256≤yJ:=by clear * - jm B;omega
    rcases h.vCases with K|⟨K,YB,YH,YG,YF,YE⟩
    ·rcases h.ubv high with ⟨M,W⟩|⟨M,W,YA,l⟩|⟨M,W,YA,l⟩|⟨M,W,YA,l,YD⟩|⟨M,W,YA,l,YD⟩
     ·linarith only[C,J,F,P,I,m,U,A,Q,s,D,B,E,O,K,M]
     ·linarith only[C,F,P,I,V,U,A,Q,s,D,B,E,O,K,M,W]
     ·linarith only[C,F,h.q.ha,P,I,V,U,A,s,D,B,E,O,K,M,W]
     ·rcases ubS h.q.hp (by decide) (43) with g|g
      ·linarith only[C,P,I,V,U,d,A,s,D,B,E,O,K,M,W,g]
      ·linarith only[C,J,F,P,I,V,U,A,high.w5,D,B,E,O,K,M,g]
     ·linarith only[C,J,P,I,V,U,d,A,s,D,B,E,O,K,M,W]
    ·linarith only[C,h.q.he.2,F,P,I,o,U,A,Q,D,B,E,O,K,YB,YE]
   ·have O:-256≤yJ:=by clear * - jm B;omega
    rcases se D B with ⟨K,YB⟩|K
    ·simp only at YB
     linarith only[C,R,F,x,P,I,V,uv,U,d,A,Q,high.w5,D,B,O]
    ·linarith only[C,R,F,x,P,I,V,uv,U,d,A,Q,high.w5,D,K,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   linarith only[R,J,F,P,S,I,V,m,U,A,Q,s,la,D,j,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   linarith only[R,J,F,P,S,I,V,m,U,cm,A,Q,s,la,D,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   linarith only[R,J,F,P,S,I,o,V,m,U,cm,Q,s,la,j,O]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6103 (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 128 d C E → 0≤T0 128 z d+C*z.mix+E*J):F6103 z:=by
 have h:=pay ⟨780141555,554246600,-645357827,250108235,289752644,-177537431,-155832517,-19822190,173254732,72570744,0,86782225,-156802602,37012467,25359722,0,0⟩ (0) (18506232) ⟨by decide,by decide,by decide,jet76t907k0⟩
 dsimp only [F6103,holds,coords,R6103,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (18506232:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76e355k1:JRulesB72 .e .psi 512 ⟨100000500,97895237,-110504531,19951326,57241771,-77192957,-14337762,0,4000000010,174482899,1409826,21451974,-31558324,4000000002,3054433,0,1708873⟩ 0 990211:=by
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
  rcases cost with ⟨C,E,YK,n⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩
  ·have S:0≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqn (mix) C (by decide) with ⟨YB,l,YF,YI⟩|⟨YB,l,YF,YI,YV⟩
   ·rcases h.vCases with j|⟨j,YE,YU,YT,YS,YR⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
     ·rcases h.ucJ with ⟨O,W⟩|⟨O,W⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩
      ·linarith only[A,B,D,G,h.q.hs,J,I,N,re,U,Q,C,E,n,S,O]
      ·linarith only[A,B,D,h.q.hs,J,I,N,re,x,Q,C,E,n,S,j,O]
      ·linarith only[A,B,R,D,J,I,N,x,ay,C,E,n,S,j,f,O,W,o]
      ·linarith only[A,B,R,D,J,I,N,x,ay,C,E,n,S,j,f,O,W,o]
      ·linarith only[A,B,R,D,J,I,N,x,ay,C,E,n,S,j,f,O,W,o]
      ·linarith only[A,B,D,J,I,x,ay,ez,C,E,n,S,j,f,O,W,o,m]
      ·linarith only[A,B,R,D,J,I,x,ay,C,E,n,S,j,f,O,W,o,m]
     ·rcases step53 e (0) with O|O
      ·linarith only[A,B,D,h.b0,h.so,I,N,M,x,uk,ya,C,E,n,S,j,f,O]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with V|V
       ·linarith only[A,B,D,G,J,I,N,P,un,U,Q,C,E,n,S,O]
       ·linarith only[A,B,D,G,J,I,N,M,x,ya,ez,U,Q,C,E,n,S,V]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
     ·linarith only[A,B,D,J,I,N,P,un,ez,U,kz,C,E,n,S,j]
     ·linarith only[A,ya,YE,f]
   ·linarith only[A,B,D,G,J,h.so,N,P,un,U,Q,C,E,n,YI,S]
  ·have S:-1024≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uhz (mix) C (by decide) with ⟨YB,l⟩|⟨YB,l,YF⟩
   ·rcases h.noGPay with j|⟨j,YE⟩|j
    ·linarith only[A,K,G,s,h.b0,h.so,az,hz.hw,C,j]
    ·linarith only[A,B,F,s,J,I,h.pay.floor,re,ez,U,Q,az,hz.hw,C,E,S,YE]
    ·rcases step53 p (3769) with f|f
     ·rcases h.ucJ with ⟨O,W⟩|⟨O,W⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩|⟨O,W,o,m⟩
      ·linarith only[A,B,F,s,J,I,re,ez,U,Q,az,hz.hw,C,E,S,j,W]
      ·linarith only[A,B,F,K,G,J,I,M,x,ez,C,E,S,j,f,O,W]
      ·linarith only[A,B,F,K,D,G,d,J,I,M,x,Q,C,E,S,O,m]
      ·linarith only[A,B,F,R,D,G,J,I,M,un,x,U,Q,C,E,S,m]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
       ·linarith only[A,B,F,G,h.q.ha,J,I,re,un,x,ue,Q,C,E,S,o,m]
       ·linarith only[A,B,F,R,D,G,J,I,x,ya,Q,C,E,S,O,o,m,V]
      ·rcases h.zero67 with V|V|V|⟨V,YH⟩|V|V|V
       ·linarith only[A,O,V]
       ·linarith only[A,W,V]
       ·linarith only[A,B,F,K,D,G,d,J,I,M,x,Q,C,E,S,O,V]
       ·linarith only[A,B,F,D,G,d,J,I,M,un,x,U,Q,C,E,S,YH]
       ·linarith only[A,B,F,K,D,d,J,I,un,x,U,Q,C,E,S,m,V]
       ·linarith only[A,B,F,K,D,d,J,I,M,un,x,U,Q,C,E,S,V]
       ·linarith only[A,B,F,K,D,G,J,I,M,un,x,U,Q,C,E,S,V]
      ·rcases h.vCases with V|⟨V,YH,YO,YN,YM,YL⟩
       ·rcases h.zero67 with g|g|g|⟨g,YJ⟩|g|g|g
        ·linarith only[A,O,g]
        ·linarith only[A,W,g]
        ·linarith only[A,B,F,K,D,G,J,I,M,re,x,Q,C,E,S,O,g]
        ·linarith only[A,B,F,D,d,J,I,M,un,x,ue,Q,C,E,S,V,YJ]
        ·linarith only[A,B,F,K,D,G,d,J,I,x,Q,C,E,S,O,m,g]
        ·linarith only[A,B,F,D,d,J,I,M,un,x,ue,Q,C,E,S,V,g]
        ·linarith only[A,B,F,D,d,J,I,M,re,x,Q,C,E,S,O,V,g]
       ·linarith only[A,B,F,K,D,J,I,P,un,U,C,E,S,o,m,V,YH]
     ·rcases h.vCases with O|⟨O,W,o,m,YQ,YP⟩
      ·linarith only[A,B,F,D,G,J,I,P,re,ur,U,Q,C,E,S,f]
      ·linarith only[A,B,F,K,D,J,I,P,un,U,Q,C,E,S,f,O]
   ·linarith only[A,B,F,K,G,s,J,P,x,rb,U,Q,C,E,l,S]
  ·have S:-2048≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨YB,l⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with j|⟨j,YE⟩|j
   ·linarith only[A,K,G,s,h.b0,h.so,az,hz.hw,C,j]
   ·linarith only[A,B,F,s,J,I,h.pay.floor,re,ez,U,Q,az,hz.hw,C,E,S,YE]
   ·rcases h.ucJ with ⟨f,YC⟩|⟨f,YC⟩|⟨f,YC,YD,YA⟩|⟨f,YC,YD,YA⟩|⟨f,YC,YD,YA⟩|⟨f,YC,YD,YA⟩|⟨f,YC,YD,YA⟩
    ·linarith only[A,B,F,s,J,I,re,ez,U,Q,az,hz.hw,C,E,S,j,YC]
    ·linarith only[A,B,F,D,J,I,M,un,x,uv,ez,U,C,E,S,j,YC]
    ·linarith only[A,B,F,K,D,G,d,J,I,M,x,Q,C,E,S,f,YA]
    ·linarith only[A,B,F,R,D,G,J,I,M,un,x,U,Q,C,E,S,YA]
    ·linarith only[A,B,F,K,D,G,J,I,un,x,U,Q,C,E,S,YD,YA]
    ·linarith only[A,B,F,D,J,I,M,un,x,uv,ez,U,C,E,S,j,YA]
    ·linarith only[A,B,F,D,J,I,M,un,x,uv,ez,U,Q,C,E,S,YA]
  ·have S:-2048≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨YB,l⟩:=ugT (mix) C (by decide)
   linarith only[A,B,F,K,G,s,J,I,P,x,rb,U,Q,C,E,S]
  ·have S:-2048≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqo (mix) C (by decide) with ⟨YB,l,YF⟩|⟨YB,l,YF⟩|⟨YB,l⟩
   ·linarith only[A,B,F,R,D,h.b0,h.so,I,N,x,uk,ez,YG,C,E,S]
   ·linarith only[A,B,F,R,D,h.b0,h.so,N,x,uk,ez,YG,C,E,l,S]
   ·linarith only[A,B,F,R,D,h.b0,h.so,I,N,x,uk,ez,YG,E,YB,S]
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
  have R:-2048≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,E⟩|⟨C,E⟩|⟨C,E,P⟩|⟨C,E,P⟩|⟨C,E⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨N,O⟩|⟨N,O,o⟩
   ·rcases hf with K|K
    ·linarith only[A,I,h.q.he.2,F,h.bi,M,B,h.pay.floor,g,V,l,U,Q,S,lf,E,R,K]
    ·linarith only[A,I,J,F,W,m,M,D,B,V,s,x,U,Q,S,C,E,R,K]
   ·rcases hf with K|K
    ·linarith only[A,I,J,F,W,m,M,D,f,d,U,Q,S,E,N,R,K]
    ·linarith only[A,I,J,F,W,m,M,D,B,V,s,x,U,Q,S,C,E,R,K]
  ·obtain ⟨N,O,o⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,I,J,F,W,m,M,D,f,d,U,Q,S,C,E,R,K]
   ·rcases h.far1 Q more C with n|n
    ·rcases ubS h.q.hp (by decide) (281) with j|j
     ·linarith only[A,I,h.q.hv.1,W,m,M,D,B,V,s,x,U,Q,S,C,E,R,K,j]
     ·linarith only[A,I,J,F,W,m,M,D,f,V,U,Q,S,C,E,R,K,j]
    ·linarith only[A,I,J,F,W,m,M,D,B,V,s,x,U,S,C,E,R,K,n]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨N,O,o⟩|⟨N,O⟩
   ·linarith only[A,J,F,W,M,D,f,d,U,Q,S,ef,gr,C,P,O,R]
   ·linarith only[A,I,F,h.bi,M,B,h.pay.floor,f,V,U,Q,S,hw,gr,her,P,N,R]
  ·obtain ⟨N,O⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,I,F,h.bi,M,B,h.pay.floor,f,V,U,Q,S,hw,gr,her,C,P,R]
  ·obtain ⟨N,O⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,I,F,h.bi,M,B,h.pay.floor,f,V,U,Q,S,hw,gr,her,C,E,R]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step U with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 K
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 K
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩
   ·rcases nu with J|J
    ·linarith only[A,I,C,F,Q,P,N,B,E,j,n,s,V,U,hs,hL,wx0,wx1,O,J]
    ·linarith only[A,I,C,F,Q,P,N,B,x,f,U,m,hs,hL,wx0,wx1,O,J]
   ·rcases nu with J|J
    ·linarith only[A,I,C,F,Q,P,N,B,E,j,n,s,V,U,hs,wx0,wx1,wx3,O,J]
    ·linarith only[A,I,C,F,Q,P,N,B,x,f,U,m,hs,wx0,wx1,wx3,O,J]
   ·rcases nu with J|J
    ·linarith only[A,I,C,F,Q,P,N,B,E,j,n,s,V,U,hs,wx0,wx1,wx3,O,J]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (87) with S|S
     ·linarith only[A,I,C,F,Q,P,N,B,x,f,U,m,hs,wx0,wx1,wx3,O,J]
     ·linarith only[A,I,C,h.q.hv.1,Q,P,N,h.pay.floor,x,f,V,U,m,hs,wx0,wx1,wx3,O,J,S]
   ·rcases nu with J|J
    ·linarith only[A,I,C,F,h.q.hs,Q,P,N,B,E,f,n,hs,rv,lmu,K,wx2,O,J]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[A,I,C,F,Q,P,N,B,E,j,g,m,hs,K,wx0,wx2,O]
     ·rcases h.vCases with o|⟨o,d,YD,YC,YB,YA⟩
      ·linarith only[A,I,C,F,h.bi,N,B,h.limit,f,uk,V,hk,hs,K,wx0,wx2,O,S,o]
      ·linarith only[A,V,S,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   have O:=rest3 (by omega)
   norm_num[urn,eSpec] at O
   rcases nu with W|W
   ·linarith only[A,C,F,Q,P,N,B,E,j,n,s,V,l,hs,hL,lmu,K,y71,O,W]
   ·linarith only[A,C,F,Q,P,N,B,E,j,g,l,m,hs,lmu,K,y71,O,W]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YE⟩|⟨I,YE⟩|⟨I,YE⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨C,O,S,YD⟩|⟨C,O,S⟩|⟨C,O,S⟩|⟨C,O⟩|⟨C,O,S,YD⟩|⟨C,O,S⟩|⟨C,O,S,_⟩|⟨C,O⟩
   ·have f:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB,YG,YN⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,P,h.q.hv.2,YJ,o,x,hg,hw,B,C]
   ·have f:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB,YG⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,P,h.q.hv.2,YJ,o,x,hg,hw,B,C]
   ·have f:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB,YG⟩:=uqj (extra) C (by decide)
    linarith only[A,D,P,o,x,N,J,R,av,yn,ya,hg,s,hw,B,C,O,S,f]
   ·have f:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (230) with Q|Q
    ·linarith only[A,D,K,P,o,x,N,J,R,av,yn,ya,hg,s,B,C,O,f,Q]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
     ·linarith only[A,D,K,E,F,U,N,J,g,av,ay,s,B,I,C,O,f,Q,M]
     ·linarith only[A,D,K,E,F,o,x,N,J,g,av,ya,hg,s,B,C,O,f,M]
   ·have f:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB,YG,YN⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (204) with Q|Q
    ·linarith only[A,D,P,o,x,N,J,R,av,yn,ya,hg,s,B,C,O,YD,f,Q]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
     ·rcases step53 k (307) with V|V
      ·linarith only[A,P,o,x,ay,s,B,I,C,Q,M,V]
      ·linarith only[A,D,E,F,U,N,J,R,un,av,hg,s,B,C,O,YD,f,V]
     ·linarith only[A,D,E,F,o,x,N,J,g,av,ya,hg,s,B,C,O,YD,f,M]
   ·have f:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB,YG⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (179) with Q|Q
    ·rcases step53 e (0) with M|M
     ·linarith only[A,P,YJ,o,x,hg,s,B,C,Q,M]
     ·rcases ubS h.q.hp (by decide) (178) with V|V
      ·linarith only[A,YI,P,h.q.hv.2,YJ,o,x,hg,B,C,V]
      ·rcases h.vCases with d|⟨d,YL,YQ,YK,YP,YO⟩
       ·linarith only[A,D,K,F,o,N,J,g,av,hg,B,la,C,S,f,M,V,d]
       ·linarith only[A,YI,hg,B,C,Q,YL,YK]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
     ·rcases step53 k (335) with V|V
      ·linarith only[A,D,K,E,F,U,N,J,g,av,ay,s,B,I,C,S,f,Q,M]
      ·linarith only[A,D,K,E,F,U,N,J,R,un,av,hg,s,B,C,S,f,V]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with V|V
      ·rcases step53 k (333) with d|d
       ·linarith only[A,P,o,x,ay,s,B,I,C,Q,V,d]
       ·linarith only[A,D,K,F,U,N,J,g,av,ya,s,B,I,C,S,f,Q,M,d]
      ·rcases ubS h.q.hp (by decide) (180) with d|d
       ·linarith only[A,D,K,P,o,x,N,J,um,g,ya,hg,s,B,C,S,f,V,d]
       ·linarith only[A,D,K,E,F,o,x,N,J,um,g,s,I,C,S,f,d]
   ·have f:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB,YG,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨Q,m⟩|⟨Q,m,YF,l⟩|⟨Q,m,YF,l⟩|⟨Q,m,YF,l,YM⟩|⟨Q,m,YF,l,YM⟩
    ·linarith only[A,D,E,F,U,N,h.pay.floor,av,s,B,W,lm,I,C,O,S,f,m]
    ·rcases ubS h.q.hp (by decide) (170) with M|M
     ·linarith only[A,D,P,U,N,g,yn,ya,B,W,I,C,O,S,f,Q,m,l,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·rcases step53 p (1679) with d|d
       ·linarith only[A,D,P,U,N,g,ay,s,B,I,C,O,S,f,Q,l,M,V,d]
       ·linarith only[A,D,E,F,U,N,g,ay,s,B,I,C,O,S,f,Q,M,V,d]
      ·linarith only[A,D,F,U,N,g,ya,s,B,I,C,O,S,f,Q,m,YF,l,V]
    ·rcases h.vCases with M|⟨M,j,YA,n,YH,YR⟩
     ·rcases ubS h.q.hp (by decide) (170) with V|V
      ·linarith only[A,YI,YJ,hg,lm,m,M,V]
      ·linarith only[A,D,F,U,N,g,B,lm,I,C,O,S,f,Q,m,l,M,V]
     ·linarith only[A,YI,F,W,YF,M,j]
    ·linarith only[A,D,E,F,U,N,g,s,B,lm,I,C,O,S,f,Q,m,l]
    ·linarith only[A,D,E,F,U,N,g,s,B,lm,I,C,O,S,f,Q,m,l]
   ·have f:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB⟩:=ued (extra) C (by decide)
    rcases se I C with ⟨Q,m⟩|Q
    ·simp only at m
     rcases h.ubv high with ⟨M,j⟩|⟨M,j,YA,n⟩|⟨M,j,YA,n⟩|⟨M,j,YA,n,YH⟩|⟨M,j,YA,n,YH⟩
     ·linarith only[A,D,K,E,F,U,N,h.pay.floor,av,s,B,W,lm,I,C,m,f,j]
     ·rcases ubS h.q.hp (by decide) (170) with V|V
      ·linarith only[A,D,K,P,U,N,g,yn,ya,s,W,lm,I,C,m,f,M,n,V]
      ·linarith only[A,D,K,E,F,U,N,g,s,B,I,C,m,f,M,j,n,V]
     ·linarith only[A,D,K,F,U,N,g,s,W,high.w5,lm,I,C,m,f,M,j,n]
     ·linarith only[A,D,K,E,F,U,N,g,s,B,lm,I,C,m,f,M,j,n]
     ·linarith only[A,D,K,E,F,U,N,g,s,B,lm,I,C,m,f,M,j,n]
    ·rcases h.ubv high with ⟨M,j⟩|⟨M,j,YA,n⟩|⟨M,j,YA,n⟩|⟨M,j,YA,n,YH⟩|⟨M,j,YA,n,YH⟩
     ·linarith only[A,D,K,E,F,U,N,h.pay.floor,av,s,B,W,lm,I,O,Q,f,j]
     ·linarith only[A,D,K,E,F,U,N,g,yn,ya,B,W,I,O,Q,f,M,j,n]
     ·linarith only[A,D,K,F,U,N,g,s,W,high.w5,lm,I,O,Q,f,M,j,n]
     ·linarith only[A,D,K,E,F,U,N,g,s,B,lm,I,O,Q,f,M,j,n]
     ·linarith only[A,D,K,E,F,U,N,g,s,B,lm,I,O,Q,f,M,j,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,K,E,F,o,x,N,J,R,un,av,B,W,lm,I,YE,y,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,K,E,F,o,x,N,J,R,un,av,cm,B,W,lm,I,y,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,K,E,F,o,x,N,J,R,un,av,s,W,lm,I,YE,y,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6110 (z:Site74) (J:ℚ) (b:J+2048≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6110 z:=by
 have h:=pay ⟨100000500,97895237,-110504531,19951326,57241771,-77192957,-14337762,0,4000000010,174482899,1409826,21451974,-31558324,4000000002,3054433,0,1708873⟩ (0) (990211) ⟨by decide,by decide,by decide,jet76e355k1⟩
 dsimp only [F6110,holds,coords,R6110,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (3960844:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76z361k1:JRulesB72 .z .skip 512 ⟨4000000500,4000000500,-3999999980,1993717177,4000000070,-3999999975,232927345,0,4000000010,4000000010,88039490,2116463676,-3866634354,4000000002,530812401,140819356,28811333⟩ 0 0:=by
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
  rcases cost with ⟨F,G,f,W⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩
  ·rcases h.vCases with P|⟨P,s,YF,YE,YC,YD⟩
   ·rcases ubS h.q.hp (by decide) (0) with N|N
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
     ·linarith only[A,B,n,C,m,h.q.hK,M,O,E,g,U,YA,G,f,W]
     ·linarith only[A,B,n,C,M,O,E,R,g,ya,U,j,F,G,f,W,V]
    ·linarith only[A,B,I,n,h.b0,h.so,M,O,x,uk,F,G,f,W,P,N]
   ·rcases h.ucJ with ⟨N,Q⟩|⟨N,Q⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩
    ·linarith only[A,YC,N]
    ·linarith only[A,B,I,n,M,O,E,d,U,F,G,f,W,P,s,Q]
    ·linarith only[A,B,I,n,M,O,E,d,U,kz,F,G,f,W,P]
    ·linarith only[A,B,I,n,M,O,E,d,U,kz,F,G,f,W,P]
    ·linarith only[A,B,I,n,M,O,E,d,U,kz,F,G,f,W,P]
    ·linarith only[A,B,I,n,M,E,d,U,F,G,f,W,P,s,Q,S]
    ·linarith only[A,B,I,n,M,E,d,U,kz,F,G,f,W,P,s,S]
  ·rcases h.noGPay with P|⟨P,s⟩|P
   ·linarith only[A,I,C,D,h.b0,h.so,az,hz.hw,F,P]
   ·linarith only[A,B,K,J,C,D,M,g,av,U,j,hz.hw,F,G,P,s]
   ·rcases h.ucJ with ⟨N,Q⟩|⟨N,Q⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩|⟨N,Q,o,S⟩
    ·linarith only[A,B,K,J,C,D,M,g,av,U,j,hz.hw,F,G,N,Q]
    ·linarith only[A,B,K,J,C,D,M,R,d,x,l,U,F,G,P,Q]
    ·linarith only[A,B,K,J,I,C,D,m,M,R,x,j,F,G,N,S]
    ·linarith only[A,B,K,J,C,D,m,M,R,d,x,U,j,F,G,S]
    ·linarith only[A,B,K,J,C,D,m,M,g,x,j,F,G,N,o,S]
    ·rcases h.zero67 with V|V|V|⟨V,YB⟩|V|V|V
     ·linarith only[A,N,V]
     ·linarith only[A,Q,V]
     ·linarith only[A,B,K,J,I,C,D,m,M,R,x,j,F,G,N,V]
     ·linarith only[A,B,K,J,C,D,m,M,R,x,l,j,F,G,N,YB]
     ·linarith only[A,B,K,J,I,C,D,m,M,x,j,F,G,N,S,V]
     ·linarith only[A,B,K,J,I,C,D,m,M,R,x,j,F,G,N,V]
     ·linarith only[A,B,K,J,I,C,D,m,M,R,x,j,F,G,N,V]
    ·linarith only[A,B,K,J,C,D,M,R,d,x,l,U,hz.hw,F,G,S]
  ·rcases h.noGPay with P|⟨P,s⟩|P
   ·linarith only[A,I,C,D,h.b0,h.so,az,hz.hw,F,P]
   ·linarith only[A,B,K,J,C,D,M,g,av,U,j,hz.hw,F,G,P,s]
   ·linarith only[A,B,K,J,D,M,E,g,x,av,l,j,hz.hw,F,G,P]
  ·linarith only[A,B,K,J,C,D,M,E,d,rb,l,U,hz.hw,F,G]
  ·linarith only[A,B,K,J,h.q.he.2,M,O,E,x,uk,l,kz,YA,F,G]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩
  ·rcases hf with K|K
   ·linarith only[A,E,D,h.q.he.2,h.q.hv.1,R,I,h.pay.floor,M,f,U,V,O,J,N,lf,C,K]
   ·linarith only[A,E,D,h.q.he.2,h.q.hv.1,h.b0,h.so,R,Q,M,P,U,V,O,J,N,B,C,K]
  ·linarith only[A,E,D,S,h.b0,h.so,R,Q,W,M,O,J,N,gr,her,B,C]
  ·linarith only[A,E,D,S,h.b0,R,Q,W,M,O,J,N,ef,gr,her,B,F]
  ·linarith only[A,E,D,S,R,I,h.pay.floor,M,P,O,J,N,hw,gr,her,B,F]
  ·linarith only[A,E,D,S,R,I,h.pay.floor,M,P,O,J,N,hw,gr,her,B,C]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,J⟩|⟨C,J,N,P⟩|⟨C,J,N,P⟩|⟨C,J,N⟩
   ·have lh:=(logs rfl I).1 hL
    rcases nu with F|F
    ·linarith only[A,K,E,D,m,j,O,B,Q,W,U,V,S,R,hk,hX,C,J,lh,F]
    ·linarith only[A,K,E,D,m,j,O,B,f,Q,S,R,hk,hX,C,J,lh,F]
   ·rcases nu with F|F
    ·linarith only[A,K,E,D,m,j,O,B,Q,W,U,V,S,R,hk,C,J,N,P,F]
    ·linarith only[A,K,E,D,m,j,O,B,f,Q,S,R,hk,C,J,N,P,F]
   ·rcases nu with F|F
    ·linarith only[A,K,E,D,m,j,O,B,h.pay.pole.1,W,U,V,S,R,hk,C,J,N,P,F]
    ·linarith only[A,K,E,D,m,j,O,B,f,Q,S,R,hk,C,J,N,P,F]
   ·have lz:=(logs rfl I).2 C
    linarith only[A,K,h.q.he.1,h.q.hi,h.q.hr,O,B,h.pay.pole.1,n,s,hk,rv,I,J,N,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[A,E,D,O,B,Q,W,U,V,o,R,hk,hs,hX,lmu,xmu,I,y,C]
   ·linarith only[A,h.q.he.1,h.q.hi,h.q.hr,h.q.hK,O,B,Q,n,o,hk,rv,lmu,xmu,I,y,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,I,K,YB⟩|⟨D,I,K⟩|⟨D,I,K⟩|⟨D,I⟩|⟨D,I,K,YB⟩|⟨D,I,K⟩|⟨D,I,K,_⟩|⟨D,I⟩
   ·have lz:=(logs rfl E).1 I
    linarith only[A,C,YA,h.q.ha,V,h.so,l,hw,B,D]
   ·linarith only[A,C,YA,h.q.ha,V,h.so,l,hw,B,D]
   ·have lz:=(logs rfl E).1 I
    linarith only[A,J,M,O,C,V,P,F,W,o,d,s,l,f,B,la,D,K,lz]
   ·linarith only[A,J,Q,M,O,C,V,P,F,W,o,d,s,l,f,B,la,D,I]
   ·have lz:=(logs rfl E).1 I
    linarith only[A,J,O,C,V,P,F,U,W,o,l,f,B,la,D,K,YB,lz]
   ·rcases ubS h.q.hp (by decide) (179) with N|N
    ·rcases step53 e (0) with j|j
     ·linarith only[A,C,h.q.ha,V,h.so,l,f,B,D,N,j]
     ·rcases h.vCases with x|⟨x,YE,YI,YD,YH,YG⟩
      ·linarith only[A,J,Q,C,YA,V,h.so,P,F,W,o,d,s,l,B,D,I,K,j]
      ·linarith only[A,O,l,B,D,N,YE,YD]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
     ·linarith only[A,J,Q,S,h.q.hi,P,F,W,o,ay,f,B,E,D,I,K,N,j]
     ·rcases step53 k (333) with x|x
      ·linarith only[A,J,Q,C,V,h.so,P,F,um,W,f,E,D,I,K,N,x]
      ·linarith only[A,J,Q,h.q.hi,P,F,W,o,s,f,B,E,D,I,K,N,j,x]
   ·have lz:=(logs rfl E).1 I
    rcases h.ubv high with ⟨N,R⟩|⟨N,R,YC,m⟩|⟨N,R,YC,m⟩|⟨N,R,YC,m,YF⟩|⟨N,R,YC,m,YF⟩
    ·linarith only[A,J,M,O,C,P,o,d,s,f,B,g,E,D,K,lz,N,R]
    ·linarith only[A,J,M,C,YA,P,W,d,s,B,high.w2,E,D,K,lz,N,R,m]
    ·linarith only[A,J,M,O,P,un,W,o,B,high.w2,g,E,D,K,lz,R,m]
    ·linarith only[A,J,M,S,C,P,W,f,B,g,E,D,K,lz,N,R,m]
    ·linarith only[A,J,M,S,C,P,W,f,B,g,E,D,K,lz,N,R,m]
   ·rcases se E D with ⟨N,R⟩|N
    ·simp only at R
     linarith only[A,J,Q,M,O,P,U,h.pay.floor,W,o,d,s,f,B,g,E,D,R]
    ·linarith only[A,J,Q,M,O,P,U,h.pay.floor,W,o,d,s,f,B,g,E,I,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,Q,M,S,C,V,h.so,P,F,W,o,d,s,f,B,g,E,n,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,Q,M,S,C,V,h.so,P,F,W,o,d,s,cm,f,B,g,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,Q,M,S,C,V,P,F,U,o,d,s,f,B,g,la,E,n,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6124 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6124 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1993717177,4000000070,-3999999975,232927345,0,4000000010,4000000010,88039490,2116463676,-3866634354,4000000002,530812401,140819356,28811333⟩ (0) (0) ⟨by decide,by decide,by decide,jet76z361k1⟩
 dsimp only [F6124,holds,coords,R6124,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xc606k0:EvenRules53 2048 ⟨435633809,318496589,-424391092,201264874,150576394,-50876559,-201023417,-16672530,301815426,307683396,0,41681334,8261,0,0,0,0⟩:=by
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
  rcases cost with N|N|N
  ·rcases h.ucJ with ⟨G,D⟩|⟨G,D⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩
   ·linarith only[lev,B,A,F,E,C,f,M,O,J,U,hz.hw,G]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by omega) (0) with Q|Q
    ·linarith only[lev,B,h.q.he.1,A,h.q.hr,h.q.hs,F,E,M,P,J,Q]
    ·linarith only[lev,B,A,h.b0,F,E,C,M,P,O,J,N,Q]
   ·linarith only[lev,B,A,F,E,M,P,O,S,R,N,D,I]
   ·linarith only[lev,B,A,F,E,M,P,O,J,R,N,D,I]
   ·linarith only[lev,B,A,F,E,M,P,O,J,R,N,D,I]
   ·linarith only[lev,B,A,F,E,M,P,O,J,R,N,D,I]
   ·linarith only[lev,B,A,F,E,M,P,O,J,R,N,D,I]
  ·rcases h.ucJ with ⟨G,D⟩|⟨G,D⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩|⟨G,D,I,L⟩
   ·linarith only[lev,B,K,F,E,C,M,O,S,J,hz.hw,lev,N,G]
   ·linarith only[lev,B,h.q.hi,F,E,C,M,P,V,O,S,lev,N,D]
   ·linarith only[lev,B,A,K,F,E,C,M,P,O,J,hz.hw,lev,N]
   ·linarith only[lev,B,A,K,F,E,C,M,P,O,J,hz.hw,lev,N]
   ·linarith only[lev,B,A,K,F,E,C,M,P,O,J,hz.hw,lev,N]
   ·linarith only[lev,B,A,K,F,E,C,M,P,O,J,hz.hw,lev,N]
   ·linarith only[lev,B,A,K,F,E,C,M,P,O,J,hz.hw,lev,N]
  ·linarith only[lev,B,h.q.he.2,F,E,h.pay.pole.1,C,M,W,O,S,U,lev,N]
 ·intro k r e w a H G c b v i p T u h lev hb0 F E hw
  norm_num[ubJ] at lev
  obtain ⟨R,D,O,M,L,W,P,N,Q,K,C,V,U,S⟩:=h.basics
  have A:=h.pay.pole.1
  have J:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by omega) (-1) with I|I
  ·linarith only[lev,h.q.hc,J,h.q.hi,h.q.hK,h.bi,h.so,A,h.limit,D,C,F,E,lev,I]
  ·rcases ubV hb0 (by omega) (0) with B|B
   ·linarith only[lev,h.q.hc,J,h.q.hi,h.q.hr,h.bi,h.so,A,h.limit,D,C,F,E,lev,hw]
   ·linarith only[lev,h.q.hc,J,h.q.hi,h.bi,h.so,A,h.limit,D,C,F,E,lev,hw,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  obtain ⟨S,E,P,N,M,W,Q,O,R,L,D,V,I,U⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have K:=high.hi
  have F:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨J,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by omega) (2) with C|C
  ·linarith only[lev,h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,A,E,D,K,F,lev,high.eq,C]
  ·rcases ubS h.q.hp (by omega) (683) with B|B
   ·linarith only[lev,h.q.hc,h.q.hi,h.bi,A,E,D,I,F,lev,high.eq,high.w2,J,C,B]
   ·linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.bi,A,E,D,I,F,lev,high.eq,high.w5,C,B]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6143 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F6143 z:=by
 have h:=pay ⟨435633809,318496589,-424391092,201264874,150576394,-50876559,-201023417,-16672530,301815426,307683396,0,41681334,8261,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xc606k0⟩⟩
 dsimp only [F6143,holds,coords,R6143,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xu629k67:EvenRules53 32 ⟨23945338,12294182,-40779024,12256247,8133390,-13278865,-11688638,0,2987760,21246234,0,4503811,120,0,0,0,0⟩:=by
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
  rcases cost with K|K|K
  ·rcases h.vCases with L|⟨L,f,YB,YA,l,g⟩
   ·rcases h.ucJ with ⟨N,J⟩|⟨N,J⟩|⟨N,J,M,V⟩|⟨N,J,M,V⟩|⟨N,J,M,V⟩|⟨N,J,M,V⟩|⟨N,J,M,V⟩
    ·linarith only[A,E,F,o,O,P,U,K,L,N]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·rcases step53 i (0) with G|G
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
       ·linarith only[A,I,h.q.hr,E,O,S,U,K,C,G]
       ·linarith only[A,I,E,h.limit,O,S,W,U,K,C,G,R]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
       ·rcases step53 k (-1) with Q|Q
        ·linarith only[A,I,h.q.hr,F,D,O,P,K,G,Q]
        ·linarith only[A,n,E,D,O,P,K,C,G,Q]
       ·rcases step53 k (-1) with Q|Q
        ·linarith only[A,I,h.q.hr,F,D,O,P,K,G,Q]
        ·linarith only[A,n,E,D,O,P,K,C,G,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with G|G
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with R|R
       ·linarith only[A,E,F,O,S,m,P,U,L,J,C,R]
       ·linarith only[A,B,E,F,O,S,P,K,L,C]
      ·linarith only[A,B,E,F,h.limit,O,S,W,P,K,L,G]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·linarith only[B,K,J,M,C]
     ·linarith only[A,B,E,F,O,S,P,K,L,C]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·linarith only[B,K,J,M,C]
     ·linarith only[A,B,E,F,O,S,P,K,L,C]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·linarith only[B,K,J,M,C]
     ·linarith only[A,B,E,F,O,S,P,K,L,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with C|C
     ·rcases ubS h.q.hp (by decide) (0) with G|G
      ·linarith only[B,K,J,M,G]
      ·linarith only[A,E,F,O,S,m,s,K,L,M,C,G]
     ·linarith only[A,B,I,E,F,O,S,W,P,K,J,C]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·linarith only[B,K,J,M,C]
     ·linarith only[A,B,E,F,O,S,P,K,L,C]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
    ·linarith only[A,h.q.hi,E,F,D,O,P,j,K,L]
    ·linarith only[W,f,N]
  ·linarith only[A,I,n,E,F,D,O,U,hz.hw,K]
  ·linarith only[A,B,I,E,F,D,O,P,j,K]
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
  rcases ubV hb0 (by decide) (0) with N|N
  ·rcases h.vCases with L|⟨L,S,R,Q,o,n⟩
   ·rcases step53 k (-1) with E|E
    ·linarith only[B,W,h.b0,O,A,m,F,j,I,M,E]
    ·rcases step53 k (0) with C|C
     ·rcases step53 i (0) with D|D
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
       ·linarith only[B,f,W,h.q.hr,h.b0,O,A,F,I,C,D]
       ·linarith only[B,f,W,h.b0,O,A,h.limit,F,V,I,C,D,P]
      ·linarith only[B,J,U,O,A,F,I,M,N,E,D]
     ·linarith only[B,f,K,U,O,A,F,I,N,L,C]
   ·rcases step53 k (1) with E|E
    ·linarith only[B,K,J,U,A,F,I,M,R,Q,E]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with D|D
      ·linarith only[B,K,J,U,A,F,I,M,N,E,C]
      ·linarith only[V,S,D]
     ·linarith only[B,K,U,O,A,F,I,M,N,L,C]
  ·linarith only[B,K,J,U,O,A,F,I,M,hw,N]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with S|S
  ·rcases ubS h.q.hp (by decide) (12) with I|I
   ·linarith only[U,V,A,N,yn,s,o,x,Q,B,la,S,I]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
    ·rcases h.vCases with K|⟨K,YI,YH,YG,YF,YE⟩
     ·rcases step53 k (19) with M|M
      ·linarith only[C,U,h.b0,V,A,N,o,x,Q,I,M]
      ·linarith only[C,J,D,V,A,N,g,o,B,S,F,K,M]
     ·linarith only[J,D,V,A,N,o,x,Q,S,I,K]
    ·linarith only[C,U,D,V,A,N,s,o,x,Q,B,S,F]
  ·rcases h.bucket x with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩
   ·rcases h.vCases with F|⟨F,f,YD,YC,YB,YA⟩
    ·rcases d (1) J C A with K|K|K
     ·rcases ubS h.q.hp (by decide) (11) with M|M
      ·rcases step53 i (0) with L|L
       ·linarith only[E,C,D,N,B,m,S,I,F,K,M,L]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with O|O
        ·linarith only[E,W,D,A,N,g,Q,B,m,S,I,L,O]
        ·linarith only[E,W,D,A,N,s,Q,R,m,S,I,L,O]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with L|L
       ·linarith only[E,C,D,N,g,Q,B,S,I,F,K,M,L]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with O|O
        ·rcases step53 i (0) with P|P
         ·linarith only[E,C,D,N,s,B,R,S,I,F,K,L,P]
         ·linarith only[E,U,D,A,N,g,Q,B,S,I,M,O,P]
        ·linarith only[E,D,A,N,s,Q,B,R,S,I,F,K,O]
     ·rcases ubS h.q.hp (by decide) (11) with M|M
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with L|L
       ·rcases d (0) J C A with O|O|O
        ·rcases step53 i (0) with P|P
         ·rcases ubS h.q.hp (by decide) (10) with l|l
          ·linarith only[h.q.he.2,h.q.ha,x,m,P,l]
          ·linarith only[E,C,D,N,B,m,S,I,F,M,O,P]
         ·linarith only[E,W,D,A,N,g,Q,B,m,S,I,L,P]
        ·rcases ubS h.q.hp (by decide) (10) with P|P
         ·linarith only[E,D,A,N,av,Q,B,m,S,I,O,P]
         ·linarith only[E,C,J,D,A,N,av,B,S,I,O,P]
        ·linarith only[g,L,O]
       ·linarith only[E,D,A,N,s,Q,B,m,S,I,F,M,L]
      ·linarith only[E,C,J,D,A,N,B,S,I,F,K,M]
     ·rcases ubS h.q.hp (by decide) (12) with M|M
      ·linarith only[h.q.he.2,U,W,x,B,R,K,M]
      ·rcases d (2) J C A with L|L|L
       ·linarith only[E,D,A,N,Q,R,S,I,F,M,L]
       ·linarith only[E,C,J,D,A,N,B,S,I,F,M,L]
       ·linarith only[E,C,D,A,N,Q,B,R,S,I,F,L]
    ·linarith only[E,J,D,A,N,Q,B,n,S,I,F,f]
   ·rcases ubV hb0 (by decide) (5) with F|F
    ·linarith only[C,U,D,V,A,N,yn,s,Q,B,I,j,F]
    ·linarith only[J,W,D,A,N,Q,n,R,I,j,F]
   ·rcases h.vCases with F|⟨F,f,YD,YC,YB,YA⟩
    ·linarith only[C,D,V,A,N,o,Q,B,n,m,I,F]
    ·rcases ubV hb0 (by decide) (7) with K|K
     ·linarith only[J,D,V,A,N,o,Q,B,I,F,f,K]
     ·linarith only[J,D,A,N,o,Q,B,n,I,F,f,K]
   ·rcases h.vCases with F|⟨F,f,YD,YC,YB,YA⟩
    ·rcases ubV hb0 (by decide) (13) with K|K
     ·linarith only[C,D,V,A,N,Q,B,m,la,j,F,K]
     ·linarith only[C,D,V,A,N,yn,s,o,Q,B,m,F,K]
    ·linarith only[J,D,V,A,N,o,Q,B,n,j,F,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6150 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F6150 z:=by
 have h:=pay ⟨23945338,12294182,-40779024,12256247,8133390,-13278865,-11688638,0,2987760,21246234,0,4503811,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xu629k67⟩⟩
 dsimp only [F6150,holds,coords,R6150,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt671k0:Rules53 .f 1024 ⟨80976601,80976601,-129726083,29627771,35235395,-64863026,-11113593,0,18075837,140805835,0,12060870,-25869909,4000000002,1770387,0,626282⟩:=by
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
  rcases cost with ⟨D,C,x,M⟩|⟨D,C⟩|⟨tn71,C⟩
  ·rcases h.vCases with G|⟨G,W,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨E,I⟩|⟨E,I⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩
    ·linarith only[A,B,h.q.hs,F,V,n,N,D,C,M,G,E]
    ·rcases ubS h.q.hp (by decide) (0) with U|U
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with m|m
      ·linarith only[A,B,h.q.hs,F,s,S,N,D,C,M,G,E]
      ·linarith only[A,B,F,h.limit,s,S,g,N,D,C,M,G,E,m]
     ·linarith only[A,P,B,h.b0,h.so,F,S,D,C,M,G,E,U]
    ·linarith only[A,P,B,F,S,N,D,C,M,G,E,I,O]
    ·linarith only[A,P,B,F,S,N,D,C,M,G,E,I,O]
    ·linarith only[A,P,B,F,S,N,D,C,M,G,E,I,O]
    ·linarith only[A,P,B,F,S,N,D,C,M,G,E,I,O]
    ·linarith only[A,P,B,F,S,N,D,C,M,G,E,I,O]
   ·linarith only[A,B,F,h.pay.pole.1,V,f,Q,kz,D,C,M,G]
  ·rcases h.noGPay with G|⟨G,W⟩|G
   ·linarith only[K,d,h.q.hv.2,h.b0,h.so,az,hz.hw,D,G]
   ·linarith only[A,J,K,B,F,V,Q,N,hz.hw,D,C,G]
   ·rcases h.ucJ with ⟨E,I⟩|⟨E,I⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩|⟨E,I,O,R⟩
    ·linarith only[A,J,K,B,F,V,Q,N,hz.hw,D,C,E]
    ·linarith only[A,J,B,F,h.limit,V,S,o,f,Q,D,C,I]
    ·linarith only[A,J,K,B,d,F,V,S,Q,N,D,C]
    ·linarith only[A,J,K,B,h.q.hr,F,V,S,Q,N,D,C]
    ·linarith only[A,J,K,B,F,V,S,n,Q,N,D,C]
    ·linarith only[A,J,K,B,F,V,S,n,Q,N,D,C]
    ·linarith only[A,J,K,B,F,V,S,n,Q,N,D,C]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.neg hz with G|⟨G,W⟩
   ·rcases ubS h.q.hp (by decide) (127) with E|E
    ·linarith only[d,f,j,tf,E]
    ·rcases ubV hb0 (by decide) (-2) with U|U
     ·linarith only[A,J,P,h.b0,h.so,F,h.pay.pole.1,S,l,f,C,G,U]
     ·linarith only[A,J,B,h.b0,h.so,F,S,o,f,C,G,E,U]
   ·linarith only[A,J,B,F,S,o,f,j,C,tf,G,W]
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
  rcases cost with ⟨B,A⟩|⟨B,A⟩
  ·rcases hf with M|M
   ·rcases more (by omega) with C|C
    ·linarith only[F,D,E,h.b0,h.so,h.cz,h.pay.pole.1,R,P,Q,K,I,J,A,M,C]
    ·linarith only[F,D,E,h.b0,h.so,h.cz,O,N,K,I,J,B,A,C]
   ·rcases more (by omega) with C|C
    ·linarith only[F,D,E,h.b0,h.so,h.cz,h.pay.pole.1,R,P,Q,K,I,J,B,A,C]
    ·linarith only[F,D,E,h.b0,h.so,h.cz,O,N,K,I,J,B,A,C]
  ·linarith only[F,D,E,h.b0,h.so,h.cz,O,N,K,I,J,gr,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=n;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,J⟩|⟨E,J,R,P⟩|⟨E,J,R,P⟩|⟨E,J,R⟩
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,K,N,A,W,U,V,S,Q,hk,hL,E,J,D]
    ·linarith only[F,B,C,O,K,N,j,f,S,Q,hk,hL,E,J,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,K,N,A,W,U,V,S,Q,hk,E,J,P,D]
    ·linarith only[F,B,C,O,K,N,j,f,S,Q,hk,E,J,P,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,O,K,N,A,W,U,V,S,Q,hk,E,J,P,D]
    ·linarith only[F,B,C,O,K,N,j,f,S,Q,hk,E,J,P,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,n,O,K,N,A,m,U,V,Q,hk,lmu,I,R,D]
    ·linarith only[F,B,C,n,O,K,N,A,m,Q,hk,I,E,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[B,C,O,K,N,A,W,U,V,o,Q,hs,rv,lmu,I,y,E]
   ·linarith only[B,C,n,O,K,N,A,m,o,Q,hk,lmu,I,y,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket o with F|⟨F,f⟩|⟨F,f⟩|⟨F,f⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,E,J,m⟩|⟨B,E,J⟩|⟨B,E,J⟩|⟨B,E⟩|⟨B,E,J,m⟩|⟨B,E,J⟩|⟨B,E,J,_⟩|⟨B,E⟩
   ·linarith only[S,h.q.hv.2,h.q.ha,W,V,o,hw,A,B]
   ·linarith only[S,h.q.hv.2,h.q.ha,W,V,o,hw,A,B]
   ·linarith only[D,S,W,V,N,I,x,j,o,U,hw,A,B,E,J]
   ·linarith only[D,P,C,K,W,V,N,I,x,j,o,U,A,B,E]
   ·rcases ubS h.q.hp (by decide) (409) with M|M
    ·linarith only[D,S,W,V,N,I,x,j,o,U,A,B,E,m,M]
    ·linarith only[D,C,K,W,V,N,n,j,U,A,F,B,E,m,M]
   ·rcases ubS h.q.hp (by decide) (358) with M|M
    ·linarith only[D,P,S,W,V,N,I,x,j,o,U,A,B,J,M]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
     ·linarith only[D,P,C,K,N,n,j,ay,U,A,F,B,J,M,R]
     ·linarith only[D,P,C,K,W,V,N,n,j,ya,o,U,A,B,J,R]
   ·rcases h.ubv high with ⟨M,Q⟩|⟨M,Q,s,d⟩|⟨M,Q,s,d⟩|⟨M,Q,s,d,YA⟩|⟨M,Q,s,d,YA⟩
    ·linarith only[D,C,K,N,j,U,A,O,g,F,B,E,J,M]
    ·rcases ubS h.q.hp (by decide) (341) with R|R
     ·linarith only[D,S,N,n,yn,ya,o,A,O,g,B,E,J,M,R]
     ·linarith only[D,K,N,n,U,A,F,B,E,J,M,Q,s,R]
    ·linarith only[D,K,N,n,U,O,high.w5,F,B,E,J,M,Q]
    ·rcases h.vCases with R|⟨R,l,YE,YD,YC,YB⟩
     ·linarith only[D,C,N,n,U,A,g,F,B,E,J,M,Q,R]
     ·linarith only[U,O,Q,R,l]
    ·linarith only[D,C,K,N,n,U,A,g,F,B,E,J,M,Q]
   ·rcases se F B with ⟨M,Q⟩|M
    ·simp only at Q
     linarith only[D,P,C,K,N,n,j,U,A,O,g,F,B,Q]
    ·linarith only[D,P,C,K,N,n,j,U,A,O,g,F,E,M]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,C,K,W,V,N,I,x,j,U,A,O,F,f,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,C,K,W,V,N,I,x,j,cm,U,A,O,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,C,K,W,V,N,I,x,j,U,A,O,F,f,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6168 (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤T0 1024 z d):F6168 z:=by
 have h:=pay ⟨80976601,80976601,-129726083,29627771,35235395,-64863026,-11113593,0,18075837,140805835,0,12060870,-25869909,4000000002,1770387,0,626282⟩ ⟨by decide,by decide,by decide,cast76xt671k0⟩
 dsimp only [F6168,holds,coords,R6168,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb402k2:Rules53 .p 1024 ⟨94201181,93831845,-89373113,22464742,50081425,-72546027,-19004234,0,5766353,-8,1305785,9332969,-23956276,0,948528,1930899,2402205⟩:=by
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
  rcases cost with ⟨A,C,G,P⟩|⟨A,C,G,P,YB⟩|⟨A,C⟩|⟨A,C,G⟩|⟨A,C⟩|⟨A,C,G⟩|⟨A,C,G⟩|⟨A,C⟩
  ·rcases ubS h.q.hp (by decide) (1) with O|O
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
    ·rcases h.ucJ with ⟨R,S⟩|⟨R,S⟩|⟨R,S,f,s⟩|⟨R,S,f,s⟩|⟨R,S,f,s⟩|⟨R,S,f,s⟩|⟨R,S,f,s⟩
     ·linarith only[B,E,D,K,g,F,re,Q,N,A,C,G,P,R]
     ·linarith only[B,E,D,h.q.hs,K,F,l,m,Q,N,A,C,G,P]
     ·linarith only[B,E,K,F,m,ay,n,N,A,C,G,P,M,R,S,f]
     ·linarith only[B,E,K,F,m,ay,n,N,A,C,G,P,M,R,S,f]
     ·linarith only[B,E,K,F,m,ay,n,N,A,C,G,P,M,R,S,f]
     ·linarith only[B,E,K,m,ay,n,N,A,C,G,P,M,R,S,f,s]
     ·linarith only[B,E,K,m,ay,n,N,A,C,G,P,M,R,S,f,s]
    ·linarith only[B,E,K,F,d,U,l,ue,ya,Q,N,A,C,G,P,M]
   ·linarith only[B,V,E,h.b0,g,F,m,uv,n,A,C,G,P,O]
  ·linarith only[B,E,K,g,F,d,l,ue,Q,N,A,C,G,YB]
  ·rcases h.noGPay with O|⟨O,YC⟩|O
   ·linarith only[o,D,h.q.hv.2,h.b0,g,az,hz.hw,A,O]
   ·linarith only[B,I,J,D,K,h.pay.floor,re,n,Q,N,az,hz.hw,A,C,YC]
   ·rcases h.ucJ with ⟨M,W⟩|⟨M,W⟩|⟨M,W,x,j⟩|⟨M,W,x,j⟩|⟨M,W,x,j⟩|⟨M,W,x,j⟩|⟨M,W,x,j⟩
    ·linarith only[B,I,J,D,K,re,n,Q,N,az,hz.hw,A,C,O,W]
    ·linarith only[B,I,J,E,K,U,l,m,uv,n,Q,A,C,O,W]
    ·linarith only[B,I,J,o,E,D,h.q.hr,K,U,m,N,A,C,M,j]
    ·linarith only[B,I,J,V,E,D,K,U,l,m,Q,N,A,C,j]
    ·linarith only[B,I,J,D,K,re,m,ue,yn,ya,N,A,C,M,x,j]
    ·linarith only[B,I,J,V,E,K,U,l,m,n,Q,N,A,C,j]
    ·linarith only[B,I,J,V,E,K,U,l,m,n,Q,N,A,C,j]
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (511) with O|O
   ·rcases h.noGPay with M|⟨M,W⟩|M
    ·linarith only[o,D,h.q.hv.2,ay,az,hz.hw,A,O,M]
    ·linarith only[B,I,J,D,K,h.pay.floor,re,n,Q,N,az,hz.hw,A,G,W]
    ·linarith only[B,I,J,o,D,h.q.hv.2,K,d,m,av,Q,N,A,G,M]
   ·linarith only[B,I,J,o,D,g,h.pay.floor,U,um,m,ya,n,N,A,G,O]
  ·linarith only[B,I,J,D,K,h.pay.floor,um,rb,n,Q,N,az,hz.hw,A,C]
  ·rcases ubS h.q.hp (by decide) (127) with O|O
   ·linarith only[D,n,YA,A,O]
   ·linarith only[B,I,E,h.b0,g,F,m,uv,uk,n,A,C,G,O]
  ·linarith only[B,I,J,V,E,h.b0,g,F,m,uk,n,YA,A,G]
  ·linarith only[B,I,J,V,E,h.b0,g,F,m,uk,n,YA,A,C]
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
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,D⟩|⟨B,A,D⟩|⟨B,A⟩
  ·rcases hf with J|J
   ·linarith only[Q,I,C,F,h.q.hK,h.b0,h.so,E,h.pay.pole.1,O,M,K,P,A,J]
   ·linarith only[Q,I,C,F,h.q.hv.1,h.b0,h.so,E,h.pay.pole.1,R,S,U,K,P,B,A,J]
  ·linarith only[Q,I,C,F,h.b0,h.so,E,O,N,M,K,gr,her,A,D]
  ·linarith only[I,C,F,h.b0,h.so,E,O,N,M,K,gr,her,B,A,D]
  ·linarith only[Q,I,C,F,h.q.hv.2,h.bi,h.pay.floor,N,M,R,K,hw,gr,her,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,J⟩|⟨F,J,N,Q⟩|⟨F,J,N,Q⟩|⟨F,J,N⟩
   ·rcases nu with E|E
    ·rcases ubS h.q.hp (by decide) (537) with U|U
     ·linarith only[I,C,R,P,O,B,A,W,f,j,S,hk,hL,hX,F,J,E,U]
     ·linarith only[I,C,D,P,O,B,V,n,m,hk,hL,hX,K,J,U]
    ·linarith only[I,C,D,P,O,B,A,V,m,S,hk,hL,hX,F,J,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,R,P,O,B,A,W,f,j,S,hk,F,J,N,Q,E]
    ·linarith only[I,C,D,P,O,B,A,V,m,S,hk,F,J,N,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,R,P,O,B,A,W,f,j,S,hk,F,J,N,Q,E]
    ·linarith only[I,C,D,P,O,B,A,V,m,S,hk,F,J,N,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,h.bi,B,A,V,W,o,hk,hs,rv,lmu,xmu,K,N,E]
    ·linarith only[I,C,D,P,O,B,x,n,o,hk,rv,K,F,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,D,R,h.bi,B,A,W,f,j,s,hk,hs,hL,hX,xmu,K,y,F]
   ·linarith only[C,D,P,O,B,A,n,o,s,hk,rv,lmu,xmu,K,y,F]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,D,O,YB⟩|⟨C,D,O⟩|⟨C,D,O⟩|⟨C,D⟩|⟨C,D,O,YB⟩|⟨C,D,O⟩|⟨C,D,O,_⟩|⟨C,D⟩
   ·linarith only[M,I,h.q.ha,W,YC,hg,hw,B,C]
   ·linarith only[M,I,h.q.ha,W,YC,hg,hw,B,C]
   ·linarith only[E,J,A,M,W,YC,K,f,x,hg,hw,B,la,C,D,O]
   ·linarith only[E,N,J,A,R,M,W,YC,K,f,x,hg,B,la,C,D]
   ·rcases ubS h.q.hp (by decide) (409) with Q|Q
    ·linarith only[E,A,M,W,K,U,f,x,hg,B,la,C,D,O,YB,Q]
    ·linarith only[E,A,R,I,W,YC,K,f,uv,F,C,D,O,YB,Q]
   ·rcases ubS h.q.hp (by decide) (358) with Q|Q
    ·rcases step53 i (0) with S|S
     ·linarith only[E,N,A,M,W,V,K,f,x,hg,B,la,C,D,O,Q]
     ·linarith only[E,N,A,M,W,YC,K,f,x,hg,B,la,C,D,O,S]
    ·linarith only[E,N,A,R,I,W,YC,K,f,uv,F,C,D,O,Q]
   ·rcases h.ubv high with ⟨Q,j⟩|⟨Q,j,l,s⟩|⟨Q,j,l,s⟩|⟨Q,j,l,s,YG⟩|⟨Q,j,l,s,YG⟩
    ·linarith only[E,J,A,I,V,h.pay.floor,uv,x,B,P,g,F,C,D,O,j]
    ·rcases ubS h.q.hp (by decide) (340) with S|S
     ·linarith only[A,M,I,h.q.ha,hg,g,S]
     ·linarith only[E,J,A,V,un,f,x,B,P,F,C,D,O,l,s,S]
    ·linarith only[E,J,A,R,V,un,f,uv,B,P,high.w5,F,C,D,O,s]
    ·linarith only[E,J,I,V,f,ie,B,g,F,C,D,O,Q,j,l,s]
    ·linarith only[E,J,I,V,f,ie,B,g,F,C,D,O,Q,j,l,s]
   ·rcases se F C with ⟨Q,j⟩|Q
    ·simp only at j
     rcases h.ubv high with ⟨S,o⟩|⟨S,o,n,m⟩|⟨S,o,n,m⟩|⟨S,o,n,m,YF⟩|⟨S,o,n,m,YF⟩
     ·linarith only[E,N,J,A,I,V,h.pay.floor,uv,x,B,P,g,F,C,D,o]
     ·linarith only[E,N,J,A,M,V,f,yn,ya,B,P,F,C,D,S,n,m]
     ·rcases h.vCases with YD|⟨YD,YE,YM,YL,YK,YJ⟩
      ·linarith only[E,N,J,A,R,V,f,yn,ya,B,g,F,C,D,S,m,YD]
      ·linarith only[A,R,P,n,YD,YE]
     ·linarith only[E,N,J,I,V,f,ie,B,g,F,C,D,S,o,n,m]
     ·linarith only[E,N,J,I,V,f,ie,B,g,F,C,D,S,o,n,m]
    ·linarith only[E,N,J,A,I,V,U,h.pay.floor,f,x,B,P,g,F,D,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,J,A,R,W,K,U,f,x,B,P,g,la,F,d,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 F with YA|⟨YA,YI,YH⟩|YA
   ·linarith only[N,J,A,R,M,W,YC,K,f,x,cm,B,la,F,y,YA]
   ·linarith only[A,R,M,W,K,f,x,cm,B,g,la,F,y,YA,YI,YH]
   ·linarith only[N,J,A,I,V,U,h.pay.floor,f,x,cm,B,P,g,F,y,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,J,A,R,W,K,U,f,x,cm,B,P,g,la,d,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6176 (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F6176 z:=by
 have h:=pay ⟨94201181,93831845,-89373113,22464742,50081425,-72546027,-19004234,0,5766353,-8,1305785,9332969,-23956276,0,948528,1930899,2402205⟩ ⟨by decide,by decide,by decide,cast76xb402k2⟩
 dsimp only [F6176,holds,coords,R6176,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76db324k9:JRulesB72 .d .psi 32 ⟨3428715,2913207,-618553,922902,1617753,-2540515,-498243,0,55524,1532151,42881,252986,-985279,111713,97483,0,18700⟩ 71192 0:=by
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
  rcases cost with ⟨F,E,YN,n⟩|⟨F,E⟩|⟨F,E⟩|⟨F,E⟩|⟨F,E⟩
  ·rcases uqn (mix) F (by decide) with ⟨YA,Q,YJ,x⟩|⟨YA,Q,YJ,x,YG⟩
   ·rcases h.cash67 with V|⟨V,d⟩
    ·rcases h.ucJ with ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩
     ·linarith only[A,V,P]
     ·rcases step53 i (0) with G|G
      ·linarith only[A,C,B,h.q.hK,h.b0,K,M,N,un,f,YD,S,F,E,n,x]
      ·linarith only[A,C,B,I,K,g,M,N,f,s,F,E,n,x,V,G]
     ·linarith only[A,C,R,U,B,K,M,N,f,S,F,E,n,x,V,W,o]
     ·linarith only[A,C,R,U,B,K,M,N,f,S,F,E,n,x,V,W,o]
     ·linarith only[A,C,R,U,B,K,M,N,f,S,F,E,n,x,V,W,o]
     ·linarith only[A,C,R,U,B,K,M,f,S,F,E,n,x,V,W,o,m]
     ·linarith only[A,C,R,B,K,M,f,s,S,F,E,n,x,V,W,o,m]
    ·linarith only[A,C,U,B,K,g,M,N,un,ue,S,F,E,n,x,V]
   ·rcases h.ucJ with ⟨V,d⟩|⟨V,d⟩|⟨V,d,YF,YK⟩|⟨V,d,YF,YK⟩|⟨V,d,YF,YK⟩|⟨V,d,YF,YK⟩|⟨V,d,YF,YK⟩
    ·linarith only[A,C,U,B,K,g,N,un,ue,S,F,E,n,x,YG,V]
    ·rcases step53 i (0) with P|P
     ·linarith only[A,C,B,h.q.hK,h.b0,K,N,un,f,YD,S,F,E,n,x,YG]
     ·linarith only[A,C,B,I,K,g,N,f,s,F,E,n,x,YG,V,P]
    ·linarith only[A,C,R,U,B,K,N,f,S,F,E,n,x,YG,V,d,YF]
    ·linarith only[A,C,R,U,B,K,N,f,S,F,E,n,x,YG,V,d,YF]
    ·linarith only[A,C,R,U,B,K,N,f,S,F,E,n,x,YG,V,d,YF]
    ·linarith only[A,C,R,U,B,K,f,S,F,E,n,x,YG,V,d,YF,YK]
    ·linarith only[A,C,R,B,K,f,s,S,F,E,n,x,YG,V,d,YF,YK]
  ·rcases uhz (mix) F (by decide) with ⟨YA,Q⟩|⟨YA,Q,YJ⟩
   ·rcases h.noGPay with V|⟨V,d⟩|V
    ·rcases h.ucJ with ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩
     ·linarith only[A,C,D,J,B,I,K,M,N,yn,ya,YD,S,F,E,Q,V,W]
     ·linarith only[A,C,D,J,B,g,M,N,O,f,s,F,E,Q,V,P,W]
     ·linarith only[A,C,D,J,B,j,I,K,M,O,f,S,F,E,Q,P,m]
     ·rcases h.zero67 with G|G|G|⟨G,l⟩|G|G|G
      ·linarith only[A,P,G]
      ·linarith only[A,W,G]
      ·linarith only[A,C,D,J,B,j,I,K,M,O,f,S,F,E,Q,P,G]
      ·linarith only[A,C,D,B,I,K,M,O,f,s,S,F,E,Q,P,G,l]
      ·linarith only[A,C,D,B,I,K,M,re,f,S,F,E,Q,V,P,m,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
     ·linarith only[A,C,D,B,I,K,M,re,f,s,S,F,E,Q,P,o,m]
     ·rcases h.zero67 with G|G|G|⟨G,l⟩|G|G|G
      ·linarith only[A,P,G]
      ·linarith only[A,W,G]
      ·linarith only[A,C,D,J,B,j,I,K,M,O,f,S,F,E,Q,P,G]
      ·linarith only[A,C,D,B,I,K,M,O,f,s,S,F,E,Q,P,G,l]
      ·linarith only[A,C,D,J,B,I,K,M,f,S,F,E,Q,V,P,m,G]
      ·linarith only[A,C,D,B,j,I,K,M,O,f,S,hz.hw,F,E,Q,P,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
     ·rcases h.zero67 with G|G|G|⟨G,l⟩|G|G|G
      ·linarith only[A,P,G]
      ·linarith only[A,W,G]
      ·linarith only[A,C,D,J,B,j,I,K,M,O,f,S,F,E,Q,P,G]
      ·linarith only[A,C,D,B,I,K,M,O,f,s,S,F,E,Q,P,G,l]
      ·linarith only[A,C,D,J,B,I,K,M,f,s,S,F,E,Q,P,m,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
    ·rcases h.cash67 with P|⟨P,W⟩
     ·linarith only[A,V,P]
     ·linarith only[A,C,D,J,U,B,K,M,ur,yn,ya,S,az,F,E,Q,d,W]
    ·rcases h.ucJ with ⟨P,W⟩|⟨P,W⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩|⟨P,W,o,m⟩
     ·linarith only[A,C,D,J,B,j,I,K,M,av,YD,S,F,E,Q,V,W]
     ·linarith only[A,C,D,R,B,K,M,O,un,f,s,YD,F,E,Q,V,W]
     ·rcases h.ucM with G|G|G|G|⟨G,l⟩|G|G|G
      ·linarith only[A,P,G]
      ·linarith only[A,W,G]
      ·linarith only[A,C,D,J,U,B,I,K,M,f,S,F,E,Q,P,m,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
      ·linarith only[A,C,D,B,I,K,M,O,re,f,S,F,E,Q,P,G,l]
      ·linarith only[A,C,D,J,B,j,I,K,M,f,S,F,E,Q,P,o,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
      ·linarith only[A,C,D,J,B,j,I,K,M,O,f,S,F,E,Q,P,G]
     ·rcases h.zero67 with G|G|G|⟨G,l⟩|G|G|G
      ·linarith only[A,P,G]
      ·linarith only[A,W,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,S,F,E,Q,P,m,G]
      ·linarith only[A,C,D,B,I,K,M,O,f,s,S,F,E,Q,P,G,l]
      ·linarith only[A,C,D,U,B,I,K,M,f,yn,ya,S,F,E,Q,P,m,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
     ·linarith only[A,C,D,B,I,K,M,re,f,s,S,F,E,Q,P,o,m]
     ·rcases h.zero67 with G|G|G|⟨G,l⟩|G|G|G
      ·linarith only[A,P,G]
      ·linarith only[A,W,G]
      ·linarith only[A,C,D,J,B,j,I,K,M,O,f,S,F,E,Q,P,G]
      ·linarith only[A,C,D,B,I,K,M,O,f,s,S,F,E,Q,P,G,l]
      ·linarith only[A,C,D,J,U,B,I,K,M,f,S,F,E,Q,P,m,G]
      ·linarith only[A,C,D,B,j,I,K,M,O,f,S,hz.hw,F,E,Q,P,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
     ·rcases h.zero67 with G|G|G|⟨G,l⟩|G|G|G
      ·linarith only[A,P,G]
      ·linarith only[A,W,G]
      ·linarith only[A,C,D,J,B,j,I,K,M,O,f,S,F,E,Q,P,G]
      ·linarith only[A,C,D,B,I,K,M,O,f,s,S,F,E,Q,P,G,l]
      ·linarith only[A,C,D,J,B,I,K,M,f,s,S,F,E,Q,P,m,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
      ·linarith only[A,C,D,J,B,I,K,M,O,f,s,S,F,E,Q,P,G]
   ·linarith only[A,C,D,B,I,K,N,YC,h.pay.floor,un,yn,ya,YD,S,F,E,Q,YJ]
  ·obtain ⟨YA,Q⟩:=ugc (mix) F (by decide)
   rcases h.noGPay with V|⟨V,d⟩|V
   ·linarith only[A,C,D,J,B,K,M,N,um,f,s,S,az,F,E,Q,V]
   ·linarith only[A,C,D,J,B,I,K,M,h.pay.floor,av,s,YD,S,F,E,Q,d]
   ·linarith only[A,C,D,J,B,I,K,M,YC,av,s,YD,S,F,E,Q,V]
  ·obtain ⟨YA,Q⟩:=ugT (mix) F (by decide)
   linarith only[A,C,D,B,K,M,h.pay.floor,um,rb,s,YD,S,az,hz.hw,F,E,Q]
  ·rcases uqo (mix) F (by decide) with ⟨YA,Q,YJ⟩|⟨YA,Q,YJ⟩|⟨YA,Q⟩
   ·linarith only[A,C,D,R,U,K,g,M,N,YC,uk,s,YL,F,E,YJ]
   ·linarith only[A,C,D,R,U,K,g,N,YC,uk,s,YL,F,E,Q,YJ]
   ·rcases ubS h.q.hp (by decide) (7) with V|V
    ·linarith only[A,B,s,YL,YA,V]
    ·rcases ubV hb0 (by decide) (-3) with P|P
     ·linarith only[A,C,D,R,U,h.q.hK,K,M,N,f,uk,s,YL,E,Q,P]
     ·rcases h.cash67 with G|⟨G,l⟩
      ·rcases h.ucJ with ⟨YI,YB⟩|⟨YI,YB⟩|⟨YI,YB,YE,YH⟩|⟨YI,YB,YE,YH⟩|⟨YI,YB,YE,YH⟩|⟨YI,YB,YE,YH⟩|⟨YI,YB,YE,YH⟩
       ·linarith only[A,G,YI]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YM|YM
        ·linarith only[A,C,D,U,B,K,g,M,N,f,ay,E,Q,V,P,G,YB,YM]
        ·linarith only[A,C,D,R,U,B,K,g,M,N,f,E,Q,V,P,G]
       ·linarith only[A,C,D,R,U,B,K,g,M,N,f,E,YA,Q,G,YB,YE]
       ·linarith only[A,C,D,R,U,B,h.b0,g,M,f,E,YA,Q,G,YB,YE,YH]
       ·linarith only[A,C,D,R,U,B,K,g,M,N,f,E,YA,Q,G,YB,YE]
       ·linarith only[A,C,D,R,U,B,h.b0,g,M,f,E,YA,Q,G,YB,YE,YH]
       ·linarith only[A,C,D,R,U,B,h.b0,g,M,f,E,YA,Q,G,YB,YE,YH]
      ·linarith only[A,C,D,R,U,K,g,M,N,uk,s,E,Q,V,P,G]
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
  rcases cost with ⟨C,J⟩|⟨C,J⟩|⟨C,J,S⟩|⟨C,J,S⟩|⟨C,J⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨R,N⟩|⟨R,N,P⟩
   ·rcases hf with K|K
    ·linarith only[A,M,B,I,n,d,O,D,F,h.pay.floor,un,j,uk,W,f,J,N,K]
    ·linarith only[A,M,B,I,E,m,Q,O,D,F,j,g,l,W,f,C,J,N,K]
   ·rcases hf with K|K
    ·linarith only[A,M,B,I,E,d,Q,O,D,um,o,W,f,J,R,P,K]
    ·linarith only[A,M,B,I,E,m,Q,O,D,F,j,g,l,W,f,C,J,P,K]
  ·obtain ⟨R,N,P⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,M,B,I,E,d,Q,O,D,um,o,W,f,C,J,P,K]
   ·rcases h.far1 f more C with YB|YB
    ·rcases ubS h.q.hp (by decide) (17) with V|V
     ·rcases step53 i (0) with x|x
      ·linarith only[A,B,E,h.q.ha,m,Q,f,C,K,V,x]
      ·rcases ubS h.q.hp (by decide) (16) with s|s
       ·linarith only[A,B,E,n,h.q.ha,m,Q,f,C,K,s]
       ·rcases h.bucket f with U|⟨U,YA⟩|⟨U,YA⟩|⟨U,YA⟩
        ·linarith only[A,h.q.hc,M,E,m,Q,O,D,o,j,ie,C,J,P,K,x,s,U]
        ·linarith only[A,B,gr,V,U]
        ·linarith only[A,B,gr,V,U]
        ·linarith only[A,B,gr,V,U]
     ·linarith only[A,M,B,I,E,m,Q,O,D,F,j,g,l,W,C,J,P,K,V]
    ·linarith only[A,M,B,I,E,m,Q,O,D,F,j,g,l,W,C,J,P,K,YB]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨R,N,P⟩|⟨R,N⟩
   ·rcases hf with K|K
    ·linarith only[A,B,I,E,d,Q,O,D,um,o,W,f,C,S,N,P,K]
    ·linarith only[A,I,E,m,Q,O,D,F,j,g,l,W,ef,her,C,S,N,P,K]
   ·linarith only[A,M,B,I,d,O,F,h.pay.floor,o,uv,j,W,hw,gr,her,S,R,N]
  ·obtain ⟨R,N⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,M,B,I,n,d,O,h.pay.floor,o,uv,j,W,hw,gr,her,C,S,N]
  ·obtain ⟨R,N⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,M,B,I,n,d,O,h.pay.floor,o,uv,j,W,hw,gr,her,C,J,N]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step V with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 K
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with F|F
    ·rcases ubS h.q.hp (by decide) (16) with Q|Q
     ·linarith only[A,J,D,C,N,O,B,E,m,W,f,V,hk,hs,hL,wx0,wx1,wx3,F,Q]
     ·linarith only[A,J,h.q.he.1,I,C,P,N,O,B,U,m,hs,hL,K,wx0,wx1,wx3,F,Q]
    ·linarith only[A,J,D,I,C,P,N,O,B,j,U,V,hs,hL,wx0,wx1,wx3,F]
   ·rcases nu with F|F
    ·linarith only[A,J,D,I,C,P,N,O,B,E,m,W,f,V,hs,wx0,wx1,wx3,wx7,F]
    ·linarith only[A,J,D,I,C,P,N,O,B,j,U,V,hs,wx0,wx1,wx3,wx7,F]
   ·rcases nu with F|F
    ·linarith only[A,J,D,I,C,P,N,O,B,E,m,W,f,V,hs,wx0,wx1,wx3,wx7,F]
    ·rcases step53 k (4) with Q|Q
     ·linarith only[A,J,D,C,h.b0,N,O,B,j,U,V,hk,wx0,wx1,wx3,wx7,F,Q]
     ·linarith only[A,J,D,I,C,P,N,O,B,j,U,V,hs,wx0,wx1,wx3,wx7,F]
   ·rcases nu with F|F
    ·linarith only[A,J,D,I,C,P,N,O,B,E,U,s,W,f,hs,lmu,K,wx2,wx5,F]
    ·linarith only[A,J,h.q.he.1,I,C,h.q.hr,P,N,O,B,E,s,hs,K,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-96+3*U67≤yT:=by linarith only[y,um67]
   have w71:-64+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with S|S
   ·linarith only[A,D,I,C,P,N,O,B,U,m,W,f,n,hs,hL,lmu,K,y71,w71,S]
   ·rcases uca nuq with F|⟨F,o⟩
    ·linarith only[A,D,I,C,P,N,O,B,j,U,n,hs,lmu,K,y71,w71,S,F]
    ·linarith only[A,I,C,P,N,O,B,E,d,x,n,hs,K,y71,w71,S,F,o]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,g⟩|⟨J,g⟩|⟨J,g⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨E,Q,U,YK⟩|⟨E,Q,U⟩|⟨E,Q,U⟩|⟨E,Q⟩|⟨E,Q,U,YK⟩|⟨E,Q,U⟩|⟨E,Q,U,_⟩|⟨E,Q⟩
   ·obtain ⟨l,j,W,YD⟩:=compatibleMain67x0 (extra) E (by decide)
    linarith only[A,C,R,YI,n,s,hg,hw,B,E]
   ·obtain ⟨l,j,W⟩:=compatibleMain67x1 (extra) E (by decide)
    linarith only[A,C,R,YI,n,s,hg,hw,B,E]
   ·obtain ⟨l,j,W⟩:=uqj (extra) E (by decide)
    linarith only[A,I,D,C,n,s,M,F,d,av,hg,hw,B,la,E,Q,U,W]
   ·have ineq:=ex rfl rfl J E
    obtain ⟨l,j⟩:=uqk (extra) E (by decide)
    rcases h.cash67 with O|⟨O,m⟩
    ·rcases ubS h.q.hp (by decide) (14) with N|N
     ·rcases step53 i (0) with V|V
      ·linarith only[A,I,K,D,C,n,S,M,F,d,yn,ya,hg,B,la,E,Q,ineq,O]
      ·linarith only[A,I,K,D,C,n,s,M,F,d,yn,ya,hg,B,E,Q,ineq,O,V]
     ·linarith only[A,I,K,x,P,C,S,s,M,F,d,J,E,Q,ineq,O,N]
    ·rcases h.uCases with N|⟨N,o,YC,YB,YO⟩
     ·rcases ubS h.q.hp (by decide) (14) with V|V
      ·linarith only[A,I,K,D,P,C,n,M,F,yn,ya,hg,B,la,E,Q,ineq,O,N]
      ·linarith only[A,I,K,x,P,C,S,s,M,F,J,E,Q,ineq,O,N,V]
     ·linarith only[A,I,K,D,P,C,n,s,M,F,uv,hg,B,E,Q,ineq,O,YC]
   ·obtain ⟨l,j,W,YD⟩:=uql (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (12) with O|O
    ·linarith only[A,I,D,C,n,s,M,F,YF,av,hg,B,la,E,Q,YK,YD,O]
    ·linarith only[A,I,x,P,C,n,s,M,F,d,av,B,J,E,Q,YK,YD,O]
   ·obtain ⟨l,j,W⟩:=uqm (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (11) with O|O
    ·rcases ubS h.q.hp (by decide) (10) with N|N
     ·linarith only[A,D,C,R,YI,n,s,hg,B,E,N]
     ·rcases h.cash67 with V|⟨V,YH⟩
      ·rcases step53 i (0) with YE|YE
       ·rcases step53 e (0) with YL|YL
        ·linarith only[A,C,YI,n,hg,B,la,E,O,YE,YL]
        ·linarith only[A,I,K,C,n,S,s,M,F,d,J,E,U,W,N,V,YL]
       ·linarith only[A,I,K,C,S,s,M,F,d,ie,J,E,U,W,N,V,YE]
      ·rcases h.uCases with YE|⟨YE,YV,YP,YU,YT⟩
       ·linarith only[A,I,K,P,C,n,M,F,yn,ya,hg,B,la,E,U,W,N,V,YE]
       ·linarith only[A,D,C,R,n,s,hg,B,E,O,YP]
    ·rcases h.ueM high with ⟨N,o⟩|N|⟨N,o,YC,YB⟩|⟨N,o,YC,YB⟩
     ·linarith only[A,I,K,P,C,n,s,M,F,um,av,B,J,E,U,W,O,N]
     ·rcases h.cash67 with V|⟨V,YH⟩
      ·linarith only[A,I,K,x,P,S,M,F,d,ie,B,J,E,U,W,O,N,V]
      ·linarith only[A,I,K,x,P,S,M,av,ie,B,J,E,U,W,O,N,V,YH]
     ·linarith only[A,I,K,x,P,C,S,s,M,F,d,J,E,U,W,O,N]
     ·linarith only[A,I,K,D,P,C,n,s,M,F,d,hg,B,E,U,W,N,YC]
   ·obtain ⟨l,j,W,_⟩:=uiO (extra) E (by decide)
    rcases h.ubv high with ⟨O,m⟩|⟨O,m,YJ,YG⟩|⟨O,m,YJ,YG⟩|⟨O,m,YJ,YG,YR⟩|⟨O,m,YJ,YG,YR⟩
    ·rcases h.cash67 with N|⟨N,o⟩
     ·linarith only[A,O,N]
     ·linarith only[A,I,x,P,S,M,un,av,B,f,lm,J,E,Q,U,W,O,o]
    ·rcases ubS h.q.hp (by decide) (10) with N|N
     ·rcases step53 p (53) with V|V
      ·linarith only[A,D,C,R,B,J,E,m,YG,N,V]
      ·linarith only[A,I,D,S,M,d,yn,ya,hg,B,f,lm,E,Q,U,W,O,N,V]
     ·rcases h.ueM high with ⟨V,YH⟩|V|⟨V,YH,YQ,YM⟩|⟨V,YH,YQ,YM⟩
      ·linarith only[A,O,V]
      ·linarith only[A,I,P,S,M,d,ie,B,J,E,Q,U,W,O,m,YG,N,V]
      ·linarith only[A,I,P,C,S,M,d,B,J,E,Q,U,W,O,m,YJ,YH,YM]
      ·linarith only[A,I,P,C,S,M,d,B,J,E,Q,U,W,O,m,YJ,YH,YM]
    ·rcases h.ueM high with ⟨N,o⟩|N|⟨N,o,YC,YB⟩|⟨N,o,YC,YB⟩
     ·linarith only[A,O,N]
     ·linarith only[A,I,D,S,M,d,B,f,lm,J,E,Q,U,W,O,m,YG,N]
     ·linarith only[A,I,P,C,S,M,d,B,J,E,Q,U,W,O,m,o,YC,YB]
     ·linarith only[A,I,D,R,S,M,d,B,f,lm,J,E,Q,U,W,O,m,YB]
    ·rcases ubS h.q.hp (by decide) (11) with N|N
     ·rcases ubS h.q.hp (by decide) (10) with V|V
      ·linarith only[A,C,R,hg,ie,B,lm,m,V]
      ·linarith only[A,I,C,S,M,d,ie,B,lm,J,E,Q,U,W,O,m,YG,V]
     ·linarith only[A,I,x,C,S,M,d,ie,B,high.w5,J,E,Q,U,W,O,YG,N]
    ·linarith only[A,I,D,C,S,M,d,ie,B,lm,J,E,Q,U,W,O,m,YG]
   ·obtain ⟨l,j⟩:=ued (extra) E (by decide)
    rcases se J E with ⟨O,m⟩|O
    ·simp only at m
     rcases h.ubv high with ⟨N,o⟩|⟨N,o,YC,YB⟩|⟨N,o,YC,YB⟩|⟨N,o,YC,YB,YO⟩|⟨N,o,YC,YB,YO⟩
     ·linarith only[A,I,K,D,C,S,M,h.pay.floor,av,ie,B,f,lm,J,E,j,m,o]
     ·rcases ubS h.q.hp (by decide) (10) with V|V
      ·rcases step53 p (213) with YE|YE
       ·linarith only[A,D,C,R,B,J,E,o,YB,V,YE]
       ·linarith only[A,I,K,D,S,M,d,yn,ya,hg,B,f,lm,E,j,m,N,V,YE]
      ·linarith only[A,I,K,P,S,M,d,ie,B,J,E,j,m,N,o,YC,YB,V]
     ·linarith only[A,I,K,D,S,M,d,ie,B,f,lm,J,E,j,m,N,o,YB]
     ·linarith only[A,I,K,C,R,S,M,d,ie,B,lm,J,E,j,m,N,o,YB]
     ·linarith only[A,I,K,D,C,S,M,d,ie,B,lm,J,E,j,m,N,o,YB]
    ·linarith only[A,I,K,D,C,R,S,M,YF,h.pay.floor,av,B,f,lm,J,Q,j,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 J with YA|⟨YA,YN⟩|YA
   ·linarith only[A,K,D,P,C,n,s,M,F,d,av,B,la,J,g,y,y2,YA]
   ·linarith only[A,D,P,C,n,s,M,F,d,av,B,la,J,g,y,y2,YA,YN]
   ·rcases h.ubv high with ⟨l,j⟩|⟨l,j,W,YD⟩|⟨l,j,W,YD⟩|⟨l,j,W,YD,YS⟩|⟨l,j,W,YD,YS⟩
    ·linarith only[A,K,D,P,S,M,F,un,av,B,f,lm,J,g,y,y2,YA,j]
    ·rcases ubS h.q.hp (by decide) (20) with O|O
     ·linarith only[A,D,C,R,YI,lm,J,O]
     ·rcases step53 i (0) with N|N
      ·linarith only[A,K,S,M,un,d,av,B,f,lm,J,g,y,y2,YA,W,YD,N]
      ·linarith only[A,K,R,S,M,F,d,ie,B,J,g,y,y2,YA,l,j,O,N]
    ·rcases ubS h.q.hp (by decide) (20) with O|O
     ·linarith only[A,D,R,YI,lm,J,j,O]
     ·rcases step53 i (0) with N|N
      ·linarith only[A,K,D,S,M,d,B,f,lm,J,g,y,y2,YA,l,YD,O,N]
      ·linarith only[A,D,R,j,N]
    ·linarith only[A,K,D,C,S,M,d,ie,B,lm,J,g,y,y2,YA,l,j,YD]
    ·linarith only[A,K,C,R,S,M,d,ie,B,lm,J,g,y,y2,YA,l,j,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 J with YA|⟨YA,YN,YW⟩|YA
   ·linarith only[A,K,D,P,C,n,s,M,F,d,av,cm,B,la,J,y,y2,YA]
   ·linarith only[A,D,P,C,n,M,F,d,av,cm,B,lm,la,J,y,y2,YA,YN]
   ·linarith only[A,K,D,S,M,F,YF,h.pay.floor,un,av,cm,B,f,lm,J,y,y2,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,K,D,P,C,n,M,F,YF,d,av,B,lm,la,J,g,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6193i (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F6193 z:=by
 have h:=pay ⟨3428715,2913207,-618553,922902,1617753,-2540515,-498243,0,55524,1532151,42881,252986,-985279,111713,97483,0,18700⟩ (71192) (0) ⟨by decide,by decide,by decide,jet76db324k9⟩
 dsimp only [F6193,holds,coords,R6193,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa55k0:EvenRules53 32 ⟨74195461,56656815,-54878766,29166712,15705198,25805064,-25961540,5128207,10256420,10,0,-10256407,120,0,0,0,0⟩:=by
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
  rcases cost with I|I|I
  ·rcases h.noGPay with P|⟨P,n⟩|P
   ·rcases h.ucJ with ⟨D,E⟩|⟨D,E⟩|⟨D,E,F,K⟩|⟨D,E,F,K⟩|⟨D,E,F,K⟩|⟨D,E,F,K⟩|⟨D,E,F,K⟩
    ·linarith only[C,A,B,M,h.q.hr,h.b0,G,R,Q,I,D]
    ·linarith only[C,A,B,h.q.hs,J,G,L,Q,f,I,D]
    ·linarith only[C,A,B,J,G,L,O,N,I,D,E,F]
    ·linarith only[C,A,B,J,G,L,O,N,I,D,E,F]
    ·linarith only[C,A,B,J,G,L,O,N,I,D,E,F]
    ·linarith only[C,A,B,J,G,L,O,N,I,D,E,F]
    ·linarith only[C,A,B,J,G,L,O,N,I,D,E,F]
   ·rcases ubS h.modT (by decide) (0) with D|D
    ·linarith only[C,A,B,J,W,j,R,O,N,I,P,D]
    ·linarith only[C,A,B,M,h.q.hr,h.b0,G,R,Q,I,D]
   ·linarith only[C,A,B,M,h.q.hr,J,G,h.pay.pole.1,V,Q,hz.hw]
  ·linarith only[C,A,B,J,L,V,Q,O,U,N,hz.hw,I]
  ·linarith only[C,A,B,M,h.q.hK,G,L,R,Q,S,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 D F hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,M,V,E,S,Q,K,U,N,C,R,P,f,W⟩:=h.basics
  have I:=h.q.hi
  have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (-1) with L|L
  ·linarith only[J,h.q.he.1,I,h.bi,h.so,h.pay.pole.1,M,K,C,D,F,L]
  ·rcases ubV hb0 (by decide) (0) with A|A
   ·rcases step53 e (0) with B|B
    ·linarith only[J,I,h.q.hv.1,h.q.hK,h.bi,h.so,E,K,C,D,F,hw]
    ·linarith only[J,I,h.q.hv.1,h.b0,h.so,O,E,N,C,D,A,B]
   ·linarith only[J,h.q.he.1,I,h.bi,h.so,E,Q,C,P,D,F,hw,A]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨W,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with P|P
  ·rcases ubS h.q.hp (by decide) (12) with K|K
   ·linarith only[B,U,L,un,R,x,Q,j,g,f,A,P,K]
   ·rcases step53 k (19) with J|J
    ·rcases ubV hb0 (by decide) (1) with E|E
     ·linarith only[B,U,L,un,R,x,Q,j,g,f,hw,A,E]
     ·linarith only[B,U,L,R,x,m,j,g,f,A,K,J,E]
    ·rcases h.cash67 with E|⟨E,YE⟩
     ·rcases ubS h.q.hp (by decide) (13) with I|I
      ·rcases h.vCases with F|⟨F,S,YD,YH,YG,YC⟩
       ·linarith only[C,D,M,R,Q,j,g,P,J,E,I,F]
       ·linarith only[D,M,L,s,Q,j,f,A,P,K,F,S,YC]
      ·rcases h.bucket g with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩
       ·linarith only[N,C,D,M,L,R,m,A,P,J,E,I,F]
       ·linarith only[B,U,L,R,Q,f,hw,A,la,P,E,F,S]
       ·linarith only[B,d,l,U,L,hw,A,P,F]
       ·linarith only[B,d,l,U,L,hw,A,P,F]
     ·rcases h.bucket g with I|⟨I,O⟩|⟨I,O⟩|⟨I,O⟩
      ·rcases h.fix with F|⟨F,S,YD⟩
       ·linarith only[E,F]
       ·linarith only[N,C,D,M,x,Q,m,A,P,J,E,I,S]
      ·linarith only[B,U,L,un,x,Q,f,hw,A,P,E,I,O]
      ·linarith only[B,d,l,U,L,hw,A,P,I]
      ·linarith only[B,d,l,U,L,hw,A,P,I]
  ·rcases h.bucket g with K|⟨K,o⟩|⟨K,o⟩|⟨K,o⟩
   ·rcases h.vCases with J|⟨J,YB,YK,YJ,YI,YF⟩
    ·rcases h.cash67 with E|⟨E,YE⟩
     ·rcases h.ubv high.toHigh53 with ⟨I,O⟩|⟨I,O,V,n⟩|⟨I,O,V,n⟩|⟨I,O,V,n,YA⟩|⟨I,O,V,n,YA⟩
      ·linarith only[E,I]
      ·linarith only[N,D,l,M,R,Q,A,high.w2,P,K,J,E,O]
      ·linarith only[N,D,M,R,Q,m,A,W,P,K,J,E,O]
      ·rcases high.step66 (0) D C s with F|F|F
       ·linarith only[N,M,R,m,f,A,W,P,K,J,E,O,F]
       ·linarith only[B,f,A,W,O,F]
       ·linarith only[N,C,D,M,R,m,A,high.w5,P,K,J,E,F]
      ·linarith only[N,C,D,M,R,m,A,W,P,K,J,E,O]
     ·rcases h.uCases with I|⟨I,O,V,n,YA⟩
      ·linarith only[N,C,D,M,Q,m,A,W,P,K,J,E,I]
      ·linarith only[N,C,D,M,um,m,A,W,P,K,J,E,V]
    ·linarith only[N,D,M,s,Q,f,A,high.w2,P,K,J,YB,YF]
   ·linarith only[C,D,B,M,L,R,x,Q,A,W,la,K,o]
   ·rcases h.cash67 with J|⟨J,YB⟩
    ·rcases ubV hb0 (by decide) (7) with E|E
     ·linarith only[C,D,B,U,L,R,Q,ya,j,A,K,J,E]
     ·linarith only[C,D,B,M,L,R,Q,j,A,high.w2,W,K,J]
    ·linarith only[C,D,B,M,L,x,Q,j,A,W,la,K,J]
   ·linarith only[C,D,B,M,L,R,x,Q,j,A,W,la,o]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6235 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F6235 z:=by
 have h:=pay ⟨74195461,56656815,-54878766,29166712,15705198,25805064,-25961540,5128207,10256420,10,0,-10256407,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xa55k0⟩⟩
 dsimp only [F6235,holds,coords,R6235,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa683k0:Rules53 .f 128 ⟨83097793,60977082,-217902358,36650963,72300341,-31239422,-29711218,-8367578,31226592,120274888,0,29662110,-31226462,4000000002,2758578,0,675254⟩:=by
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
  rcases cost with ⟨E,B,d,Q⟩|⟨E,B⟩|⟨tn71,B⟩
  ·rcases h.vCases with N|⟨N,n,YD,YC,YB,YA⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with G|G
    ·linarith only[C,h.q.hr,h.q.hs,K,h.so,J,f,S,M,O,B,Q,N,G]
    ·rcases ubS h.q.hp (by decide) (0) with m|m
     ·linarith only[C,K,h.so,J,f,D,l,R,M,O,E,B,Q,N,G]
     ·linarith only[C,A,h.q.hi,K,h.so,J,D,j,g,R,E,B,Q,N,m]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with G|G
    ·linarith only[C,A,F,K,J,f,S,M,x,E,B,Q,N,G]
    ·linarith only[R,n,G]
  ·rcases h.noGPay with N|⟨N,n⟩|N
   ·linarith only[A,h.q.hv.1,F,h.b0,h.so,az,hz.hw,E,N]
   ·linarith only[C,I,A,K,J,D,S,U,R,o,M,O,E,B,N]
   ·rcases h.ucJ with ⟨G,P⟩|⟨G,P⟩|⟨G,P,W,V⟩|⟨G,P,W,V⟩|⟨G,P,W,V⟩|⟨G,P,W,V⟩|⟨G,P,W,V⟩
    ·linarith only[C,I,A,K,J,D,S,U,R,o,M,O,E,B,G]
    ·linarith only[C,I,A,K,J,D,S,j,U,R,o,M,E,B,P]
    ·linarith only[C,I,A,F,K,J,D,S,j,U,R,M,O,E,B]
    ·linarith only[C,I,A,F,K,J,D,S,j,U,R,M,O,E,B]
    ·linarith only[C,I,A,F,K,J,D,S,j,U,R,M,O,E,B]
    ·linarith only[C,I,A,F,K,J,D,S,j,U,R,M,O,E,B]
    ·linarith only[C,I,A,F,K,J,D,S,j,U,R,M,O,E,B]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   linarith only[C,I,h.q.hi,F,K,J,D,j,U,R,o,x,s,B,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 D F hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨U,M,R,J,K,O,N,Q,S,P,E,W,I,V⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside D hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,A⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,h.limit,M,N,E,I,D,F,A,C]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,J,O,E,I,D,F,B,A,C]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.limit,J,K,E,I,D,F,ef,gr,her,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,E⟩|⟨B,E,U,O⟩|⟨B,E,U,O⟩|⟨B,E,U⟩
   ·rcases nu with D|D
    ·linarith only[F,o,C,N,J,K,A,V,j,Q,S,R,hs,hL,B,E,D]
    ·linarith only[F,C,n,N,J,K,A,P,W,Q,S,R,hs,hL,B,E,D]
   ·rcases nu with D|D
    ·linarith only[F,o,C,N,J,K,A,V,j,Q,S,R,hs,B,E,O,D]
    ·linarith only[F,C,n,N,J,K,A,P,W,Q,S,R,hs,B,E,O,D]
   ·rcases nu with D|D
    ·linarith only[F,o,C,N,J,K,A,V,j,Q,S,R,hs,B,E,O,D]
    ·linarith only[F,C,n,N,J,K,A,P,W,Q,S,R,hs,B,E,O,D]
   ·linarith only[F,C,N,J,K,A,P,V,f,Q,R,hs,rv,I,B,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[C,h.q.hr,h.q.ha,N,J,K,A,f,Q,m,R,hs,rv,lmu,I,y,B]
   ·linarith only[C,h.q.hr,N,J,K,A,P,f,Q,m,R,hs,rv,lmu,I,y,B]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,E,J,j⟩|⟨B,E,J⟩|⟨B,E,J⟩|⟨B,E⟩|⟨B,E,J,j⟩|⟨B,E,J⟩|⟨B,E,J,_⟩|⟨B,E⟩
   ·linarith only[Q,h.q.hv.2,h.q.ha,n,W,x,hw,A,B]
   ·linarith only[Q,h.q.hv.2,h.q.ha,n,W,x,hw,A,B]
   ·linarith only[D,Q,n,W,K,C,un,s,V,x,f,hw,A,B,E,J]
   ·linarith only[D,R,I,M,n,W,K,C,un,s,V,x,f,A,B,E]
   ·rcases ubS h.q.hp (by decide) (51) with O|O
    ·rcases step53 i (0) with N|N
     ·linarith only[D,Q,n,K,C,un,s,V,x,A,la,B,E,j,O,N]
     ·linarith only[D,Q,n,W,K,m,s,V,x,f,A,la,B,E,j,N]
    ·rcases h.vCases with N|⟨N,U,g,d,YB,YC⟩
     ·linarith only[D,I,M,n,W,K,m,s,V,A,F,B,E,j,O,N]
     ·linarith only[D,M,S,K,C,V,f,A,F,B,E,j,O,N,U,YC]
   ·rcases ubS h.q.hp (by decide) (44) with O|O
    ·linarith only[D,R,Q,n,W,K,C,un,s,V,x,f,A,B,J,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[D,R,I,M,n,W,K,m,s,f,A,F,B,J,O,N]
     ·linarith only[D,R,I,M,n,W,K,m,s,V,x,f,A,B,J,N]
   ·rcases h.vCases with O|⟨O,l,YG,YF,YE,YD⟩
    ·rcases h.ubv high with ⟨N,U⟩|⟨N,U,g,d⟩|⟨N,U,g,d⟩|⟨N,U,g,d,YB⟩|⟨N,U,g,d,YB⟩
     ·linarith only[D,I,S,K,s,V,f,A,P,lm,F,B,E,J,O,N]
     ·rcases ubS h.q.hp (by decide) (42) with YA|YA
      ·linarith only[D,Q,h.q.ha,S,K,m,V,f,A,P,F,B,E,J,N,YA]
      ·linarith only[D,I,M,S,K,m,V,A,F,B,E,J,O,N,U,YA]
     ·linarith only[D,M,h.q.ha,S,K,m,V,A,lm,F,B,E,J,O,N,U]
     ·linarith only[D,I,S,K,m,V,f,A,lm,F,B,E,J,O,N,U]
     ·linarith only[D,I,S,K,m,V,f,A,lm,F,B,E,J,O,N,U]
    ·linarith only[D,M,S,K,C,V,f,A,P,F,B,E,J,O,l,YD]
   ·rcases se F B with ⟨O,l⟩|O
    ·simp only at l
     linarith only[D,R,M,S,K,m,uv,V,f,A,P,high.w5,lm,F,B,l]
    ·linarith only[D,R,M,S,K,m,uv,V,f,A,P,high.w5,lm,F,E,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,I,M,S,W,K,C,m,s,V,f,A,P,F,o,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,I,M,S,W,K,C,m,s,V,cm,f,A,P,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,I,M,S,W,K,C,m,s,V,f,A,P,F,o,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6240 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F6240 z:=by
 have h:=pay ⟨83097793,60977082,-217902358,36650963,72300341,-31239422,-29711218,-8367578,31226592,120274888,0,29662110,-31226462,4000000002,2758578,0,675254⟩ ⟨by decide,by decide,by decide,cast76xa683k0⟩
 dsimp only [F6240,holds,coords,R6240,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt40k254:EvenRules53 128 ⟨53328075,52436730,-82683141,26356070,17759288,-41341555,-25380608,4847728,6645980,195489717,0,-9695448,120,0,0,0,0⟩:=by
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
  rcases cost with L|L|L
  ·rcases h.cash67 with N|⟨N,YL⟩
   ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,M,n⟩|⟨D,K,M,n⟩|⟨D,K,M,n⟩|⟨D,K,M,n⟩|⟨D,K,M,n⟩
    ·linarith only[N,D]
    ·rcases step53 i (0) with B|B
     ·rcases ubS h.q.hp (by decide) (0) with C|C
      ·linarith only[A,W,o,J,O,m,j,Q,L,N,C]
      ·linarith only[A,G,J,O,I,m,P,U,L,N,K,C]
     ·rcases step53 k (-1) with C|C
      ·linarith only[A,W,o,J,I,h.pay.pole.1,x,P,U,K,B,C]
      ·linarith only[A,F,O,m,j,P,U,L,N,K,B,C]
    ·rcases ubS h.q.hp (by decide) (0) with B|B
     ·linarith only[G,L,K,M,B]
     ·linarith only[A,S,J,I,m,P,U,f,L,N,M,B]
    ·rcases ubS h.q.hp (by decide) (0) with B|B
     ·linarith only[G,L,K,M,B]
     ·linarith only[A,S,J,I,m,P,Q,f,L,N,M,B]
    ·linarith only[A,S,O,I,m,P,Q,f,L,N,K,M]
    ·rcases ubS h.q.hp (by decide) (0) with B|B
     ·linarith only[G,L,K,M,B]
     ·linarith only[A,S,J,I,m,P,Q,f,L,N,M,B]
    ·rcases ubS h.q.hp (by decide) (0) with B|B
     ·linarith only[G,L,K,M,B]
     ·linarith only[A,S,J,I,m,P,Q,f,L,N,M,B]
   ·rcases ubS h.modT (by decide) (0) with D|D
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with B|B
     ·rcases step53 i (0) with C|C
      ·linarith only[A,J,O,g,x,P,s,f,L,N,D,B]
      ·linarith only[A,F,I,av,x,P,U,f,L,N,D,C]
     ·linarith only[A,G,S,J,I,g,x,L,N,D,B]
    ·rcases step53 i (0) with B|B
     ·rcases h.uCases with C|⟨C,YK,YJ,YI,d⟩
      ·rcases ubS h.q.hp (by decide) (0) with E|E
       ·linarith only[A,W,o,J,O,j,Q,L,D,C,E]
       ·linarith only[A,J,O,I,j,P,U,Q,f,D,C,E]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with E|E
       ·linarith only[A,J,O,g,P,s,f,L,D,C,d,E]
       ·linarith only[A,G,J,O,I,g,L,D,C,d,E]
     ·rcases ubS h.modT (by decide) (8) with C|C
      ·rcases h.uCases with E|⟨E,YH,YC,YG,YB⟩
       ·rcases step53 k (-1) with R|R
        ·linarith only[A,W,o,J,I,j,U,D,B,E,R]
        ·rcases ubS h.q.hp (by decide) (0) with V|V
         ·linarith only[A,F,O,j,U,L,D,B,E,R,V]
         ·linarith only[A,F,O,P,U,f,L,D,B,E,R,V]
       ·linarith only[A,F,I,um,P,U,f,L,D,B,YC,YB]
      ·rcases step53 k (-1) with E|E
       ·linarith only[A,W,o,J,I,x,j,U,B,C,E]
       ·rcases h.uCases with R|⟨R,YF,YA,YE,YD⟩
        ·rcases ubS h.q.hp (by decide) (0) with V|V
         ·linarith only[A,F,O,j,U,L,B,C,E,R,V]
         ·linarith only[A,F,O,P,U,f,L,B,C,E,R,V]
        ·linarith only[A,F,I,um,P,U,f,L,B,C,E,YA]
  ·linarith only[A,h.q.he.1,O,m,ur,j,P,s,Q,f,hz.hw,L]
  ·linarith only[A,G,S,J,I,m,x,j,U,l,L]
 ·intro k r e w a H G c b v i p T u h lev hb0 E D hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨U,P,Q,F,O,L,R,J,S,C,N,K,W,V⟩:=h.basics
  have I:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with B|B
  ·rcases h.cash67 with A|⟨A,M⟩
   ·linarith only[h.q.hc,I,h.q.hi,h.q.hr,h.q.hs,h.bi,F,C,E,D,B,A]
   ·linarith only[h.q.hc,I,h.q.hi,h.q.hr,h.b0,h.so,J,C,E,D,B,A]
  ·linarith only[h.q.hc,I,h.q.hi,h.b0,h.so,F,L,C,K,E,D,hw,B]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with Q|Q
  ·rcases h.cash67 with N|⟨N,d⟩
   ·rcases ubS h.q.hp (by decide) (51) with I|I
    ·rcases step53 i (0) with F|F
     ·rcases step53 e (0) with C|C
      ·linarith only[B,O,L,K,f,A,Q,I,F,C]
      ·linarith only[L,K,m,n,l,f,A,la,Q,N,I,F,C]
     ·rcases ubS h.q.hp (by decide) (50) with C|C
      ·linarith only[W,B,M,O,L,K,f,A,Q,C]
      ·linarith only[B,L,K,m,n,j,l,V,A,Q,N,F,C]
    ·rcases h.bucket f with F|⟨F,s⟩|⟨F,s⟩|⟨F,s⟩
     ·rcases ubV hb0 (by decide) (1) with C|C
      ·linarith only[E,B,O,L,K,m,n,f,V,hw,A,N,C]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
       ·linarith only[E,D,J,S,m,j,V,A,N,I,F,C,P]
       ·rcases step53 k (77) with U|U
        ·linarith only[E,B,L,K,m,j,V,A,N,I,F,C,U]
        ·linarith only[E,D,J,S,m,j,V,A,Q,N,F,P,U]
     ·linarith only[B,O,L,K,m,n,V,hw,A,Q,N,F,s]
     ·linarith only[B,M,O,L,K,hw,A,Q,F]
     ·linarith only[B,M,O,L,K,hw,A,Q,F]
   ·rcases h.uCases with I|⟨I,YE,x,YI,YH⟩
    ·rcases ubS h.q.hp (by decide) (51) with F|F
     ·rcases ubS h.q.hp (by decide) (50) with C|C
      ·linarith only[W,B,M,O,L,K,f,A,Q,C]
      ·rcases ubS h.modT (by decide) (0) with P|P
       ·linarith only[N,I,P]
       ·rcases step53 i (0) with U|U
        ·rcases step53 e (0) with R|R
         ·linarith only[B,O,L,K,f,A,Q,F,U,R]
         ·linarith only[L,K,n,l,f,A,la,Q,I,F,P,U,R]
        ·rcases h.bucket f with R|⟨R,YD⟩|⟨R,YD⟩|⟨R,YD⟩
         ·linarith only[E,B,L,K,j,V,A,Q,I,C,P,U,R]
         ·linarith only[W,B,M,O,h.q.hs,A,Q,F,R]
         ·linarith only[W,B,M,O,h.q.hs,A,Q,F,R]
         ·linarith only[W,B,M,O,h.q.hs,A,Q,F,R]
     ·rcases h.bucket f with C|⟨C,o⟩|⟨C,o⟩|⟨C,o⟩
      ·rcases ubV hb0 (by decide) (1) with P|P
       ·linarith only[E,B,L,K,n,f,V,hw,A,la,N,I,P]
       ·rcases ubS h.modT (by decide) (0) with U|U
        ·linarith only[N,I,U]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
         ·linarith only[E,D,J,S,j,V,A,I,F,C,P,U,R]
         ·rcases step53 k (77) with YB|YB
          ·linarith only[E,B,L,K,j,V,A,I,F,C,P,U,YB]
          ·linarith only[E,D,J,S,j,V,A,Q,I,C,U,R,YB]
      ·linarith only[B,L,K,n,V,hw,A,la,Q,N,I,C,o]
      ·linarith only[B,M,O,L,K,hw,A,Q,C]
      ·linarith only[B,M,O,L,K,hw,A,Q,C]
    ·rcases ubS h.q.hp (by decide) (52) with F|F
     ·rcases step53 i (0) with C|C
      ·linarith only[B,L,K,uv,j,l,f,A,Q,N,x,F,C]
      ·linarith only[B,L,K,um,j,l,f,V,A,Q,N,x,C]
     ·rcases h.bucket f with C|⟨C,o⟩|⟨C,o⟩|⟨C,o⟩
      ·linarith only[E,D,J,L,K,uv,j,A,Q,N,I,F,C]
      ·linarith only[B,M,L,K,hw,A,Q,x,C]
      ·linarith only[B,M,L,K,hw,A,Q,x,C]
      ·linarith only[B,M,L,K,hw,A,Q,x,C]
  ·rcases h.bucket f with N|⟨N,d⟩|⟨N,d⟩|⟨N,d⟩
   ·rcases h.cash67 with I|⟨I,YE⟩
    ·rcases high.step66 (0) J D h.pay.pole.1 with F|F|F
     ·rcases ubS h.q.hp (by decide) (42) with C|C
      ·linarith only[E,B,O,S,m,n,f,V,A,high.w2,Q,I,C]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
       ·linarith only[E,D,J,S,m,j,V,A,Q,N,I,C,P]
       ·linarith only[E,D,J,S,m,ya,V,A,Q,N,I,F,P]
     ·rcases ubS h.q.hp (by decide) (42) with C|C
      ·linarith only[E,B,M,S,un,m,av,n,f,A,g,Q,C]
      ·linarith only[E,D,J,S,un,m,av,n,A,Q,N,F,C]
     ·rcases ubS h.q.hp (by decide) (43) with C|C
      ·linarith only[E,W,S,m,j,f,V,A,YC,Q,I,F,C]
      ·linarith only[E,D,J,S,m,j,V,A,YC,Q,N,I,C]
    ·rcases h.uCases with F|⟨F,s,YA,YG,YF⟩
     ·rcases ubS h.q.hp (by decide) (42) with C|C
      ·linarith only[E,W,O,S,n,f,V,A,g,Q,I,F,C]
      ·rcases ubS h.modT (by decide) (0) with P|P
       ·linarith only[I,F,P]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
        ·linarith only[E,D,J,S,j,V,A,Q,N,F,C,P,U]
        ·rcases ubS h.q.hp (by decide) (43) with R|R
         ·linarith only[E,S,ya,f,V,A,high.w2,g,Q,F,P,U,R]
         ·linarith only[E,D,J,S,j,V,A,YC,Q,N,F,P,R]
     ·rcases ubS h.q.hp (by decide) (43) with C|C
      ·linarith only[E,S,uv,j,f,V,A,g,Q,I,F,YA,C]
      ·linarith only[E,D,J,S,uv,j,A,YC,Q,N,I,F,C]
   ·linarith only[D,J,L,K,m,av,n,V,A,g,la,N,d]
   ·rcases h.cash67 with I|⟨I,YE⟩
    ·linarith only[D,J,L,K,m,n,l,V,A,high.w2,g,N,I]
    ·rcases h.uCases with F|⟨F,s,YA,YG,YF⟩
     ·rcases ubS h.modT (by decide) (0) with C|C
      ·linarith only[I,F,C]
      ·linarith only[D,J,O,L,K,n,l,V,A,g,N,F,C]
     ·rcases ubV hb0 (by decide) (8) with C|C
      ·linarith only[D,B,L,K,uv,j,l,V,A,N,I,YA,C]
      ·linarith only[D,J,S,uv,j,l,A,g,N,I,F,YA,C]
   ·rcases ubV hb0 (by decide) (13) with I|I
    ·linarith only[D,J,L,K,m,av,n,V,A,g,la,d,I]
    ·linarith only[D,J,L,K,m,av,n,l,V,A,g,la,I]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6260 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F6260 z:=by
 have h:=pay ⟨53328075,52436730,-82683141,26356070,17759288,-41341555,-25380608,4847728,6645980,195489717,0,-9695448,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xt40k254⟩⟩
 dsimp only [F6260,holds,coords,R6260,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
