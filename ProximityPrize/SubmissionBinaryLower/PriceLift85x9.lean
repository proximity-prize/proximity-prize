import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85CaseGPay32x72p0
import ProximityPrize.SubmissionBinaryLower.Rates85CaseGPay32x72p3
import ProximityPrize.SubmissionBinaryLower.Rates85CompanionHaX64
import ProximityPrize.SubmissionBinaryLower.Rates85JoinRow71x781h32
import ProximityPrize.SubmissionBinaryLower.Rates85JoinRow71x887h128
import ProximityPrize.SubmissionBinaryLower.Rates85JoinRow71x887h256
import ProximityPrize.SubmissionBinaryLower.Rates85JoinRow71x887h512
import ProximityPrize.SubmissionBinaryLower.Rates85LocalE64At64x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalJointG256Price72D
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofE6463x98
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG12863x217
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71PriceProofG25663x262
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71ScoreCaseP32x60x824
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay71ScoreCaseP32x60x828p2r0
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x259
import ProximityPrize.SubmissionBinaryLower.Rates85PXFirstPart2N71
import ProximityPrize.SubmissionBinaryLower.Rates85PointE6463
import ProximityPrize.SubmissionBinaryLower.Rates85PointP6463
import ProximityPrize.SubmissionBinaryLower.Rates85PriceCaseP32y60
import ProximityPrize.SubmissionBinaryLower.Rates85PriceH70Other128
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive1x80q0N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLiveA64x89q3N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteG128y60
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteP64y60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseF128x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreEarly60Part0N71
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreGRange70
import ProximityPrize.SubmissionBinaryLower.Rates85UnitTickets72x9
import ProximityPrize.SubmissionBinaryLower.SpRateF73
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
theorem uAgK (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):F836 z:=
 let d:Line53:=⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjm (P:=256) (by decide))⟩)
theorem uAyY (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):F837 z:=
 let d:Line53:=⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjm (P:=512) (by decide))⟩)
theorem uCLr (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F838 z:=
 let d:Line53:=⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgW⟩)
theorem uCLs (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):VGy z:=
 let d:Line53:=⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRF⟩⟩)
theorem uCLt (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):VGy z:=
 let d:Line53:=⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRG⟩⟩)
theorem uCLu (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):VGy z:=
 let d:Line53:=⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRH⟩⟩)
theorem uAyZ (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F840 z:=
 let d:Line53:=⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgd⟩⟩)
theorem uAya (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):F841 z:=
 let d:Line53:=⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgc⟩⟩)
theorem uAyb (z:wb9) (pay:∀ (d:Line53),ub6 .p 16 d -> 0<=T0 16 z d):F842 z:=
 let d:Line53:=⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgO⟩)
theorem Fl3 (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):jIx z:=
 let d:Line53:=⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCRf⟩)
theorem uCLv (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):VQp z:=
 let d:Line53:=⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCRe⟩)
theorem FSc (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):xVH z:=
 let d:Line53:=⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgp⟩)
theorem uAyc (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):F846 z:=
 let d:Line53:=⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgz⟩⟩)
theorem Xm9 (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):jz3 z:=
 let d:Line53:=⟨11601606892,799835369,-10142051567,2499618374,2571409309,6642918915,-1117701023,785945816,682660580,120,0,200,-1919878594,10,195527790,0,37925588⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgn⟩)
theorem VTf (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0<=T0 16 z d+C*z.mix):F848 z:=
 let d:Line53:=⟨3592193596,3592193596,-9999999700,2576237525,2886862715,-5025968972,-1015955791,0,1238394327,6896875887,0,0,-2279354613,633772968,112256041,0,27322006⟩
 _lC 1 d 105628828 (by decide +kernel) (pay d 105628828 ⟨by decide,by decide,by decide,uB7s⟩)
theorem uAyd (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):F849 z:=
 let d:Line53:=⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDCA (P:=256) (by decide))⟩⟩)
theorem uAgN (z:wb9) (pay:∀ (d:Line53),ub6 .f 16 d -> 0<=T0 16 z d):F850 z:=
 let d:Line53:=⟨8665986809,7729226918,-7259613170,2234746599,3763566188,-5998296786,-1233505709,0,988963578,3848003699,109129969,865469566,-2368878315,100,180152921,0,54942421⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChV⟩)
theorem uCLw (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F851 z:=
 let d:Line53:=⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uD1j⟩)
theorem xCk (z:wb9) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):qUj z:=
 let d:Line53:=⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDBJ⟩)
theorem uCLx (z:wb9) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):F853 z:=
 let d:Line53:=⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDBI⟩)
theorem uAgO (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):xQ6 z:=
 let d:Line53:=⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjo (P:=128) (by decide))⟩)
theorem uAgP (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):F855 z:=
 let d:Line53:=⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjo (P:=256) (by decide))⟩)
theorem uAgQ (z:wb9) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0<=T0 1024 z d):F856 z:=
 let d:Line53:=⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAjo (P:=1024) (by decide))⟩)
theorem uCLy (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):jzH z:=
 let d:Line53:=⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRd⟩⟩)
theorem uCLz (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F858 z:=
 let d:Line53:=⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uD1i⟩⟩)
theorem uAgR (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):xQ2 z:=
 let d:Line53:=⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAHW (P:=128) (by decide))⟩)
theorem Xn7 (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):VRv z:=
 let d:Line53:=⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAHW (P:=256) (by decide))⟩)
theorem uAgS (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):F861 z:=
 let d:Line53:=⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAHW (P:=512) (by decide))⟩)
theorem uAgT (z:wb9) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0<=T0 1024 z d):F862 z:=
 let d:Line53:=⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAHW (P:=1024) (by decide))⟩)
theorem Xie (z:wb9) (pay:∀ (d:Line53),ub6 .f 2048 d -> 0<=T0 2048 z d):F863 z:=
 let d:Line53:=⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAHW (P:=2048) (by decide))⟩)
theorem uCL0 (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):F864 z:=
 let d:Line53:=⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uDB8 (P:=2048) (by decide))⟩)
theorem jUV (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):xz7 z:=
 let d:Line53:=⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDCC⟩)
theorem Xd2 (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):F866 z:=
 let d:Line53:=⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uBFd (P:=128) (by decide))⟩)
theorem FbJ (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):Vnb z:=
 let d:Line53:=⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uBFd (P:=256) (by decide))⟩)
theorem FcO (z:wb9) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):F868 z:=
 let d:Line53:=⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDCD⟩)
theorem uAyj (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):F869 z:=
 let d:Line53:=⟨10000003000,9790651988,-9398112841,3384421588,4291782581,-7171101552,-4544333489,0,1409638232,120,139567346,158883565,1883518,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgw⟩⟩)
theorem uAyk (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):F870 z:=
 let d:Line53:=⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgZ⟩⟩)
theorem uCL1 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):F871 z:=
 let d:Line53:=⟨8658779960,9789476684,-12777894290,2058638848,5660659798,-7719298246,-1524769892,0,197588616,9194488871,140982461,40000000200,-3040205477,10,299493573,0,49435939⟩
 _lC 1 d 232884655 (by decide +kernel) (pay d 232884655 ⟨by decide,by decide,by decide,uChR⟩)
theorem uAgU (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F872 z:=
 let d:Line53:=⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAWd (P:=64) (by decide))⟩)
theorem uAyl (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F873 z:=
 let d:Line53:=⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAWd (P:=128) (by decide))⟩)
theorem uAym (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):F874 z:=
 let d:Line53:=⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAWd (P:=512) (by decide))⟩)
theorem uAyn (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):F875 z:=
 let d:Line53:=⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAWd (P:=1024) (by decide))⟩)
theorem qCO (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):qjD z:=
 let d:Line53:=⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChL⟩)
theorem uAgV (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):F877 z:=
 let d:Line53:=⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCgb⟩⟩)
theorem uAyo (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):F878 z:=
 let d:Line53:=⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uCga (P:=2048) (by decide))⟩⟩)
theorem uAyp (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=T0 128 z d+C*z.mix):F879 z:=
 let d:Line53:=⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uCBM⟩)
theorem uCL2 (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F880 z:=
 let d:Line53:=⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCRE⟩⟩)
theorem u2E (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):zTc z:=
 let d:Line53:=⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDCE⟩)
theorem FmD (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):xqr z:=
 let d:Line53:=⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDCB⟩)
theorem uAgX (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F883 z:=
 let d:Line53:=⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgP⟩)
theorem uAyq (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):Fye z:=
 let d:Line53:=⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDCI⟩)
theorem uAgY (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):F885 z:=
 let d:Line53:=⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCgo⟩)
theorem XlU (z:wb9) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):F886 z:=
 let d:Line53:=⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDBH⟩)
theorem VhE (z:wb9) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):xSp z:=
 let d:Line53:=⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDBG⟩)
theorem Ffj (z:wb9) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):xGi z:=
 let d:Line53:=⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uA2k (P:=128) (by decide))⟩)
end uga.Frame
section
namespace ube.ubf
theorem zWx:Rules53 .f 64 ⟨11234468,11234468,-14822845,2503150,9397309,-11900318,-565019,0,4292385,20732576,305411,597584,-6718484,0,441467,0,165090⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,S,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hL
  have C:=h.q.hv.1
  have E:=h.limit
  have F:=h.q.hr
  have I:=h.q.he.1
  have N:=h.q.hv.2
  have R:=h.pay.pos
  have U:=h.q.hi
  have n:=h.pay.pole.1
  have o:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,V,O,kz,YE,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨G,D,YO,g⟩|⟨G,D⟩|⟨tn71,D⟩:=cost
  obtain j|⟨j,YG,YN,YM,YL,YF⟩:=h.vCases;obtain K|⟨K,f⟩:=h.cash67;obtain ⟨P,s⟩|⟨P,s⟩|⟨P,s,YA,YC⟩|⟨P,s,YA,YC⟩|⟨P,s,YA,YC⟩|⟨P,s,YA,YC⟩|⟨P,s,YA,YC⟩:=h.ucJ;exact yk 8 K P;obtain M|M:=step53 i (0);exact Zsp 26 h.q.hK G O re g R D S K A h.bi h.b0 j;exact Zsp 21 g h.q.hs R D h.q.hK m N S K A F M;exact Zcd 18 G s YA O g R D S K A U o j;exact Zcd 18 G s YA O g R D S K A U o j;exact Zcd 18 G s YA O g R D S K A U o j;exact Zcd 25 YA YC s G O g D m j o S K A;exact Zcd 26 YA YC s G O g D m o C S K A
  exact Zsp 19 F G O ue V re g R D K A j;exact Zsp 20 g R D n G V m kz A U l j;obtain j|⟨j,YG⟩|j:=h.noGPay;exact Zco 11 az D j G O B R S A um m I C;obtain K|⟨K,f⟩:=h.cash67;exact yk 6 j K;exact Zco 4 f h.pay.floor D B G O N av V F A I C;obtain ⟨K,f⟩|⟨K,f⟩|⟨K,f,YD,W⟩|⟨K,f,YD,W⟩|⟨K,f,YD,W⟩|⟨K,f,YD,W⟩|⟨K,f,YD,W⟩:=h.ucJ;obtain P|⟨P,s⟩:=h.cash67;exact yk 6 K P;exact Zco 8 s j D B G O N av V F A I C;exact ZaN 21 G D j f E V m N B S C A l;obtain P|P|P|P|⟨P,s⟩|P|P|P:=h.ucM;exact yk 8 K P;exact gk 0 f P
  exact Zcd 24 m W O D B G YD S K P A C F;exact ZaN 26 D P B G E O F m S K A I C;exact ZaN 4 s D P G hz.hw E V I B S F A l;exact ZaN 1 O D P G YD hz.hw N V B S K I A;exact Zcd 27 O P D G E hz.hw V B S N C A l;exact ZaN 0 O P D E G V hz.hw B S N C A l;obtain P|P|P|⟨P,s⟩|P|P|P:=h.zero67;exact yk 8 K P;exact gk 0 f P;obtain M|M|M|M|⟨M,d⟩|M|M|M:=h.ucM;exact yk 8 K M;exact gk 0 f M;exact Zco 24 W D P G O B C M A I S K F;exact ZaN 24 D M B G E O V S K m A I C;exact ZaN 22 D d B S G E O V l m A I C
  exact Zco 20 W M D B G O m V I S K A F;exact ZaN 7 M D B S G E A O V l m I C;exact ZaN 15 M D B E S G A O V l m I C;obtain M|M|M|M|⟨M,d⟩|M|M|M:=h.ucM;exact yk 8 K M;exact gk 0 f M;exact Zco 23 W D s G hz.hw B S V C F M A l;exact ZaN 24 D M B G E O V S K m A I C;exact ZaN 22 D d B S G E O V l m A I C;exact Zco 21 W M D B G hz.hw m V I S C A l;exact ZaN 7 M D B S G E A O V l m I C;exact ZaN 0 O M D E G V hz.hw B S N C A l;exact Zco 22 W P D B G hz.hw m V I S C A l;obtain M|M|M|M|⟨M,d⟩|M|M|M:=h.ucM
  exact yk 8 K M;exact gk 0 f M;exact ZaN 12 P W D G hz.hw B S V C M F A l;exact ZaN 24 D M B G E O V S K m A I C;exact ZaN 22 D d B S G E O V l m A I C;exact Zco 21 W M D B G hz.hw m V I S C A l;exact ZaN 7 M D B S G E A O V l m I C;exact ZaN 0 O M D E G V hz.hw B S N C A l;obtain M|M|M|M|⟨M,d⟩|M|M|M:=h.ucM;exact yk 8 K M;exact gk 0 f M;exact ZaN 20 P W D G hz.hw B S V C M F A l;exact ZaN 24 D M B G E O V S K m A I C;exact ZaN 2 O D d G E V hz.hw B S N C l A;exact ZaN 3 O W M D G V hz.hw B S N C A l
  exact Zcd 27 O M D G E hz.hw V B S N C A l;exact ZaN 0 O M D E G V hz.hw B S N C A l;exact Zco 2 D W B G YD O m re C F S K A;obtain P|⟨P,s,YA,YC,YQ,YP⟩:=h.vCases;obtain M|⟨M,d⟩:=h.neg hz;obtain Q|Q|Q|⟨Q,YB⟩|Q|Q|Q:=h.zero67;exact yk 8 K Q;exact gk 0 f Q;obtain J|J|J|J|⟨J,x⟩|J|J|J:=h.ucM;exact yk 8 K J;exact gk 0 f J;exact Zco 15 W D Q G O B C J A I S K F;exact ZaN 25 D J B G E O N F S K A I C;exact ZaN 23 D x G E O N C B re S K A F;exact Zco 13 W J D B G O I N C A F S K
  exact ZaN 9 J D G E O N C B re A F S K;exact ZaN 14 J D B E G hz.hw re m N A S K P;obtain J|J|J|J|⟨J,x⟩|J|J|J:=h.ucM;exact yk 8 K J;exact gk 0 f J;exact ZaN 6 Q D YB G O B re J A S K P F;exact ZaN 25 D J B G E O N F S K A I C;exact ZaN 5 J x D G E O m B A S K P F;exact Zco 12 W J D B G O m C A I F S K;exact ZaN 8 J D G E O m C B I A S K F;exact ZaN 13 J D B E G O m C A I S K F;exact Zcd 21 m W Q D G O hz.hw B A F S K P;obtain J|J|J|J|⟨J,x⟩|J|J|J:=h.ucM;exact yk 8 K J;exact gk 0 f J
  exact Zco 14 W Q D G O B A re S K J F P;exact ZaN 25 D J B G E O N F S K A I C;exact ZaN 5 J x D G E O m B A S K P F;exact Zcd 20 m W J D G O hz.hw B A F S K P;exact Zco 25 hz.hw J D G E O m B A S K P F;exact Zcd 19 m J D E G O hz.hw B A S K P F;obtain J|J|J|J|⟨J,x⟩|J|J|J:=h.ucM;exact yk 8 K J;exact gk 0 f J;exact ZaN 18 Q W D G O B re S K J A F P;exact ZaN 27 D J B G E hz.hw re m N S K A P;exact ZaN 5 J x D G E O m B A S K P F;exact Zcd 20 m W J D G O hz.hw B A F S K P;exact Zco 25 hz.hw J D G E O m B A S K P F
  exact Zcd 19 m J D E G O hz.hw B A S K P F;obtain Q|Q|Q|⟨Q,YB⟩|Q|Q|Q:=h.zero67;exact yk 8 K Q;exact gk 0 f Q;exact Zco 1 D Q B G E S K A re U F M P;exact Zco 0 D YB B G E U S K A re F M P;exact ZdX 3 D Q B ue U G S K A F yn ya P M;exact ZaN 10 Q D B G E A U re F S K M P;exact ZaN 17 Q D B E G ue re S K A F M P;exact Zco 9 j D W G B n A U V I s l P;obtain P|⟨P,s⟩:=h.neg hz;obtain M|⟨M,d,YK,YJ,YI,YH⟩:=h.vCases;obtain Q|Q|Q|⟨Q,YB⟩|Q|Q|Q:=h.zero67;exact yk 8 K Q;exact gk 0 f Q
  obtain J|J|J|J|⟨J,x⟩|J|J|J:=h.ucM;exact yk 8 K J;exact gk 0 f J;exact Zco 19 W D Q G O B C J A I S K F;exact ZaN 25 D J B G E O N F S K A I C;exact ZaN 23 D x G E O N C B re S K A F;exact Zco 17 W J D B G O I N C A F S K;exact ZaN 9 J D G E O N C B re A F S K;exact ZaN 16 J D G O I B E N C A S K F;obtain J|J|J|J|⟨J,x⟩|J|J|J:=h.ucM;exact yk 8 K J;exact gk 0 f J;exact Zco 18 W D YB G O B re J A S K M F;exact ZaN 25 D J B G E O N F S K A I C;exact ZaN 5 J x D G E O m B A S K M F
  exact Zco 16 W J D B G O m C A I F S K;exact ZaN 8 J D G E O m C B I A S K F;exact ZaN 13 J D B E G O m C A I S K F;exact Zcd 23 m W Q D G O hz.hw B A F S K M;obtain J|J|J|J|⟨J,x⟩|J|J|J:=h.ucM;exact yk 8 K J;exact gk 0 f J;exact ZaN 11 Q W D G O B A re S K J F M;exact ZaN 25 D J B G E O N F S K A I C;exact ZaN 5 J x D G E O m B A S K M F;exact Zcd 22 m W J D G O hz.hw B A F S K M;exact Zco 25 hz.hw J D G E O m B A S K M F;exact Zcd 19 m J D E G O hz.hw B A S K M F;obtain J|J|J|J|⟨J,x⟩|J|J|J:=h.ucM
  exact yk 8 K J;exact gk 0 f J;exact ZaN 19 Q W D G O B A re S K M J F;exact ZaN 25 D J B G E O N F S K A I C;exact ZaN 5 J x D G E O m B A S K M F;exact Zco 17 W J D B G O I N C A F S K;exact Zco 25 hz.hw J D G E O m B A S K M F;exact Zcd 19 m J D E G O hz.hw B A S K M F;exact Zco 3 D W B n G P A U V I d M l;obtain M|⟨M,d,YK,YJ,YI,YH⟩:=h.vCases;obtain Q|Q|Q|⟨Q,YB⟩|Q|Q|Q:=h.zero67;exact yk 8 K Q;exact gk 0 f Q;exact Zco 1 D Q B G E S K A re U F P M;exact Zco 0 D YB B G E U S K A re F P M
  exact ZdX 4 D Q B G S K A U re F yn ya P M;exact ZaN 10 Q D B G E A U re F S K P M;exact ZaN 17 Q D B E G ue re S K A F P M;exact Zco 10 j W D G B n A U d V I l M
  have tf:4*(k-r+w)<= -64:=(by omega);obtain j|⟨j,YG,YN,YM,YL,YF⟩:=h.vCases;obtain K|K:=ubS h.q.hp (by decide) (7);exact Zai 2 C tf YE m K;obtain P|⟨P,s⟩:=h.neg hz;obtain M|M:=ubV hb0 (by decide) (-2);exact Zsp 23 D B R n M uk h.q.hK m A o j P;obtain Q|⟨Q,YB⟩:=h.cash67;exact Zsp 17 h.so D M B R h.b0 K o S Q A U j;exact Zco 7 YB D av M uk R Q B A K o U j;obtain M|⟨M,d⟩:=h.cash67;obtain Q|Q:=ubV hb0 (by decide) (-2);exact Zsp 25 D B R Q YE m P S M A o j;exact Zsp 18 YE D Q K B R P S M A U j
  obtain Q|Q:=ubV hb0 (by decide) (-2);exact Zco 6 d R D B Q YE U av A um o j P;exact Zco 5 d R D B av K Q A um YE U j P;obtain K|⟨K,f⟩:=h.neg hz;exact Zsp 22 D B R n tf A m kz U YF K j;obtain P|P:=ubS h.q.hp (by decide) (8);exact Zad 25 U tf f m P j;exact Zsp 24 D B R n f kz P A m j YF U
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M Q hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,V,U,j,W,g,x,l,R,S,ay,N,rb⟩:=h.basics
  have A:=h.pay.pos
  have E:=h.pay.pole.1
  have F:=h.q.hL
  have J:=h.q.hi
  have K:=h.q.he.1
  have O:=h.so
  have P:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨D,B⟩|⟨D,B⟩:=cost
  obtain I|I:=hf;obtain C|C:=more (by omega);exact ZiR 23 O B C F A E W R S Q I J P N K M;exact ZkC 15 D B C O F A P U Q j J V N M;obtain C|C:=more (by omega);exact ZiR 24 O B D C W h.q.hv.1 F A E J P R S N K M;exact ZkC 15 D B C O F A P U Q j J V N M;obtain I|⟨I,s,o,n,m,f⟩:=h.vCases;obtain C|C:=hf;exact ZkC 14 D O B F A P U C Q K V N I M;exact ZhY 2 hw O C B A F E P W R S N K J M I;exact ZkC 13 D O B F A P E N gr her Q I f J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W U hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,l,o,uk,ur,ue,d,g,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have F:=h.q.hi
  have P:=h.so
  have Q:=h.b0
  have S:=h.q.hv.1
  have m:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step W
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨I,J⟩|⟨I,J,j,N⟩|⟨I,J,j,N⟩|⟨I,J,j⟩:=eqn;obtain E|E:=nu;exact ZjZ 6 E hk P o S J A hL D I B F Q d g C W;exact Zsq 8 hk P J A hL Q n l U E F B C I W;obtain E|E:=nu;exact ZjZ 7 E hk P o S N A J D I B F Q d g C W;exact Zsq 9 hk P N A J Q n l U E F B C I W;obtain E|E:=nu;exact ZjZ 8 E hk P o S N A J D I B F Q d g C W;obtain V|V:=step53 k (10);obtain O|O:=ubS h.q.hp (by decide) (15);obtain R|⟨R,f⟩:=h.cash67
  exact Zsq 10 hk P N A J Q n R B U E O m I W;obtain x|x:=ubS h.modT (by decide) (0);obtain s|s:=step53 k (9);exact ZbE 7 S I E hk P h.q.hv.2 Q W s;exact ZiR 27 N J f o B hk l x R E O m I s W;exact Zsq 11 hk O P U E N A J Q x l um B I W;exact ZkC 12 P hk U O N A J n B um K Q V S;obtain O|O:=ubS h.q.hp (by decide) (15);obtain R|⟨R,f⟩:=h.cash67;exact Zkq 0 N A J hk V n R B U E I O m W;exact ZhY 1 f A N J o hk B um U E I V O m W;obtain R|⟨R,f⟩:=h.cash67;exact ZkC 16 N A J hk U O C V n R B K F
  exact Zkq 6 f A N J o hk O U C B um K V F;obtain E|E:=nu;exact ZjZ 4 hk lmu E P j A U C D Q d g B ur un K F;exact ZkC 17 h.q.hs hk j ue h.q.hr A I D U C B K F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain I|I:=nu;exact ZjZ 5 y A lmu D P Q I hs ur o U F d g C cm K;obtain E|⟨E,YA⟩:=uca nuq;exact Zsq 7 hk P y A lmu Q n l U I F E cm K C;exact Zkq 7 h.q.hs hk y I U rv ur h.q.hr A E D cm K F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.q.he.1
  have F:=h.pay.pos
  have J:=h.q.hL
  have N:=h.q.hi
  have V:=h.q.he.2
  have W:=h.b0
  have f:=high.w2
  have j:=h.pay.pole.1
  have n:=h.q.hv.2
  have s:=h.so
  have YC:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have x:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,K,M,YG⟩|⟨D,K,M⟩|⟨D,K,M⟩|⟨D,K⟩|⟨D,K,M,YG⟩|⟨D,K,M⟩|⟨D,K,M,_⟩|⟨D,K⟩:=one;exact Zaa 7 B YC D A s n hw W hg;exact Zaa 14 B YC D A s n hw W hg;exact Zsq 17 s D g av la A hw x M F K C hg W B;obtain Q|Q:=ubS h.q.hp (by decide) (28);exact Zsq 4 D la x Q A K J F j C av un B W hg;obtain O|⟨O,S⟩:=h.cash67;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain P|P:=step53 k (35);exact ZaH 1 B s D x A Q W R ay I P
  exact Zsq 2 D A av Q x K J F g un I C P N;exact ZiR 17 D s A K F J W x C E N g R ya hg O;obtain R|⟨R,YM,YR,Yd,Yx⟩:=h.uCases;obtain P|P:=ubS h.modT (by decide) (0);exact Zac 2 O P R;exact ZkC 7 D s K J F W P C x Q E I R N;exact Zsq 3 D s A K F J O N W C uv B hg YR E;obtain Q|Q:=ubS h.q.hp (by decide) (25);exact Zsq 5 D la x Q A YG F K j C av un B W hg;exact Zsq 6 D g s av A YG F K I W C x Q E N;obtain Q|Q:=ubS h.q.hp (by decide) (22);obtain O|⟨O,S,d,m,YE,Yg⟩:=h.vCases;obtain R|R:=step53 i (0)
  exact ZiR 19 D la A Q M F J g av C yn ya B W R hg;obtain P|⟨P,l⟩:=h.cash67;obtain U|U:=ubS h.q.hp (by decide) (21);exact Zah 23 V D s W A U n YC B hg;exact ZkC 11 D s M J F W g P C U x B I R;obtain U|U:=ubS h.q.hp (by decide) (21);exact Zah 23 V D s W A U n YC B hg;obtain o|⟨o,Yn,YO,Ym,Yj⟩:=h.uCases;exact ZkC 9 D s M J F W P C U x B I o R;exact Zay 19 V D s W A Q n YO B hg;exact Zal 2 V D m A Q S hg;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain R|⟨R,YM⟩:=h.cash67
  obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZiR 26 M J F D A P ay g R C x Q E I N;obtain U|⟨U,YL,YK,YQ,YP,Yo⟩:=h.vCases;exact ZkC 10 D s M J F W g R C N I Q U E;exact Zac 3 ya P YL;obtain P|⟨P,l,YI,YH,Ys⟩:=h.uCases;exact ZkC 8 D s M J F W R C x Q E I P N;obtain U|U:=ubS h.q.hp (by decide) (23);exact Zsq 19 x s D U A M J F R C W uv B hg YI;exact ZhY 0 YM F M J D C uv P A O ay N I U E;exact ZiR 18 D s A M F J g W x C E N O ya hg um;obtain Q|⟨Q,YB,Yq,Yl,YT,YS⟩:=h.vCases
  obtain ⟨O,S⟩|⟨O,S,d,m⟩|⟨O,S,d,m⟩|⟨O,S,d,m,YE⟩|⟨O,S,d,m,YE⟩:=h.ubv high;obtain R|R:=ubS h.q.hp (by decide) (21);obtain P|⟨P,l⟩:=h.cash67;exact yk 6 O P;obtain U|U:=ubS h.modT (by decide) (23);obtain o|o:=step53 i (0);exact ZiR 22 lm l h.pay.floor D A R M I K av C yn ya Q o;exact Zkq 9 f l U av D A lm M K C x B I o;obtain o|o:=ubS h.q.hp (by decide) (20);exact Zaj 6 V lm o n B YC hg;obtain YA|⟨YA,Yf,YN,YW,YV⟩:=h.uCases;obtain YJ|YJ:=step53 i (0)
  exact ZiR 21 lm h.pay.floor D A R M K U C hg yn ya YA Q YJ;exact Zkq 5 l h.pay.floor M K D C A lm o x B YA I YJ;exact Zal 17 V lm R n B YN hg;obtain P|⟨P,l⟩:=h.cash67;exact yk 6 O P;obtain U|⟨U,YL,YK,YQ,YP⟩:=h.uCases;exact Zkq 3 l h.pay.floor M D A lm N K C R U E I Q;exact Zkq 4 l h.pay.floor M K D C A lm x YK um E I Q;obtain R|R:=ubS h.q.hp (by decide) (21);obtain P|P:=step53 i (0);obtain U|U:=step53 p (194);exact Zaq 22 B m U D d R YC P;exact ZiR 20 A D d R M K U g O C B yn ya hg P
  obtain U|U:=ubS h.q.hp (by decide) (20);exact Zaj 6 V lm U n B YC hg;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YA|YA:=step53 p (158);exact Zug 2 V m YA D S A o ay n B I;exact ZiR 25 M K YA D A o ay g O C U x B I P;exact Zal 5 V A S R o ya hg;obtain ⟨P,l⟩|P|⟨P,l,YI,YH⟩|⟨P,l,YI,YH⟩:=h.ueM high;exact yk 8 O P;exact Zsq 22 M m K D g O C N A P Q R E I;exact Zsq 13 A YH D S M K E g O C N l I Q;exact Zsq 12 A YI YH D S R M K g O C N I Q;obtain R|R:=ubS h.q.hp (by decide) (20)
  exact Zaj 25 V n S lm R YC hg;obtain P|P:=step53 i (0);obtain U|U:=ubS h.q.hp (by decide) (21);obtain o|o:=step53 e (0);exact Zap 0 N lm d f S hg U o;obtain YA|YA:=step53 k (53);exact Zak 1 A D lm o I P YA;exact Zsq 23 M m K A D I g O R C o h.bi W YA Q;exact Zsq 24 M m K A D high.w5 C U S h.bi W g O I Q;exact gk 8 V S Q P;exact Zkq 1 S m D A lm M K C g O x E B I;exact Zkq 1 S m D A lm M K C g O x E B I;obtain ⟨O,S⟩|⟨O,S,d,m⟩|⟨O,S,d,m⟩|⟨O,S,d,m,YE⟩|⟨O,S,d,m,YE⟩:=h.ubv high;exact yk 8 YT O
  exact Zsq 14 A m D f M K j YB C x N I YS Q;exact Zag 9 V d f N YB Q;exact Zad 0 x f S YB Q;exact Zad 0 x f S YB Q;obtain ⟨Q,YB⟩|Q:=se I D;simp only at YB;obtain ⟨O,S⟩|⟨O,S,d,m⟩|⟨O,S,d,m⟩|⟨O,S,d,m,YE⟩|⟨O,S,d,m,YE⟩:=h.ubv high;exact Zkq 8 f S h.pay.floor D av A lm YB J C x E B I;exact Zsq 21 S m A D f YB J x g O C E B I;exact Zsq 20 x high.w5 m lm D f S YB J N C g O I;exact Zkq 2 S m D A lm YB J C g O x E B I;exact Zkq 2 S m D A lm YB J C g O x E B I;exact Zsq 15 lm h.pay.floor g Q av A f K J C x E B I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsq 26 y F J j la A W lm av un x E YD I N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YF|⟨YF,YU,Z12⟩|YF:=hb3 I;exact Zsq 27 YF la A av g y F J x B j W cm E I;exact Zsq 18 s YF av lm f W B y F YU j cm I N E;exact Zsq 16 lm h.pay.floor g YF av A f y J cm I x E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsq 25 y F J j la A lm I W av un x E YD N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBw (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):qQv z:=by
 have h:=pay ⟨11234468,11234468,-14822845,2503150,9397309,-11900318,-565019,0,4292385,20732576,305411,597584,-6718484,0,441467,0,165090⟩ ⟨by decide,by decide,by decide,zWx⟩
 dsimp only [qQv,holds,coords,qRA,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qnM:JRulesB72 .e .psi 256 ⟨35754973,25124495,-31213099,4979577,20284177,-25263614,-4017997,0,1717909,25403293,621968,5683633,-11196715,4000000002,1087263,0,570758⟩ 49835 352984:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.q.he.1
  have G:=h.q.hL
  have I:=h.cz
  have J:=h.bi
  have K:=h.limit
  have M:=h.q.hr
  have N:=h.pay.pos
  have R:=h.q.he.2
  have V:=h.q.hi
  have YB:=h.q.hv.2
  have YE:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,m,S,kz,YM,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨D,F,YR,f⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩:=cost
  ·have U:0<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,P,YH,x⟩|⟨YD,P,YH,x,YQ⟩:=uqn (mix) D (by decide)
   ·obtain ⟨O,o⟩|⟨O,o⟩|⟨O,o,YG,YJ⟩|⟨O,o,YG,YJ⟩|⟨O,o,YG,YJ⟩|⟨O,o,YG,YJ⟩|⟨O,o,YG,YJ⟩:=h.ucJ
    ·obtain W|⟨W,YC,YI⟩:=h.fix
     ·exact yk 6 O W
     ·obtain s|s:=ubS h.modT (by decide) (0)
      ·exact ZqP 4 D h.so x N f U F B m R J s A V C O I
      ·exact ZqP 9 M re D S ue J x U N f B F s A un YC I
    ·obtain W|W:=ubS h.q.hp (by decide) (0)
     ·obtain s|s:=step53 i (0)
      ·obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact ZqP 8 M D S m re x U N f B F j un A J h.b0 I
       ·exact ZqQ 17 K g ya D S m re x U N f B F j un A J h.b0 I
      ·obtain g|g:=step53 k (-1)
       ·exact ZqP 11 x U N f B F YE h.so YD A uk n s M C g I
       ·exact ZqP 10 x U N f B F m n C D M YE A J g s I
     ·obtain s|⟨s,YN,YU,YT,YS,YP⟩:=h.vCases
      ·exact ZqP 5 D h.so x N f U F B j O W R J A V s I
      ·exact Zfi 3 D o x U N f B F YE A W E J YN YP YB V I
    ·exact Zfi 7 YG o D S x U N f B F n R j O A J V I
    ·exact Zfi 7 YG o D S x U N f B F n R j O A J V I
    ·obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact ZqQ 16 S YG n D o x U N f B F W ay j O A J V I
     ·exact ZqQ 15 D o S x U N f B F C j O R J V W ya A I
    ·exact Zfi 8 YG YJ o D S x U f B F J n C j O R A I
    ·exact Zfi 6 h.so YG YJ o D S n J x U f B F j O A C I
   ·exact ZqP 7 h.so D S m ue YQ U N f B F J V YE un A x
  ·have U:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,P⟩|⟨YD,P,YH⟩:=uhz (mix) D (by decide)
   ·obtain O|⟨O,o⟩:=h.cash67
    ·obtain W|W:=ubS h.q.hp (by decide) (42)
     ·obtain s|⟨s,YN⟩|s:=h.noGPay
      ·exact Zap 16 C n az s D W hz.hw YB
      ·exact yk 8 O s
      ·obtain ⟨g,YA⟩|⟨g,YA⟩|⟨g,YA,YK,l⟩|⟨g,YA,YK,l⟩|⟨g,YA,YK,l⟩|⟨g,YA,YK,l⟩|⟨g,YA,YK,l⟩:=h.ucJ
       ·exact yk 8 O g
       ·exact Zfi 4 D s YA P F U G J K m n C B R j A un I
       ·exact Zfi 23 P U l F B G D S E K M j O J YB A C I
       ·obtain Q|Q|Q|⟨Q,YL⟩|Q|Q|Q:=h.zero67
        ·exact yk 8 O Q
        ·exact gk 0 YA Q
        ·exact ZpN 7 l Q D S n K J P U F G B E j O M A I
        ·exact Zfi 10 YL l K D S J n m P U F B G j A C un I
        ·exact ZpN 6 l Q P U F B G D J S n E C j O A M I
        ·exact Zfi 25 P Q F U G B K j O D J S n C E M A I
        ·exact Zfi 14 Q P F U G K B j O D J S n E C M A I
       ·exact Zfi 22 P U l D YK J S n E F B G j O M A C I
       ·obtain Q|Q|Q|⟨Q,YL⟩|Q|Q|Q:=h.zero67
        ·exact yk 8 O Q
        ·exact gk 0 YA Q
        ·exact Zfi 21 P U Q F B G K D S M j O J n A E C I
        ·exact Zfi 11 Q D hz.hw J K YB P m M U C F B G j A un I
        ·exact ZpN 1 l Q P U F G B j O D J S n E C M A I
        ·exact Zfi 25 P Q F U G B K j O D J S n C E M A I
        ·exact Zfi 14 Q P F U G K B j O D J S n E C M A I
       ·obtain Q|Q|Q|⟨Q,YL⟩|Q|Q|Q:=h.zero67
        ·exact yk 8 O Q
        ·exact gk 0 YA Q
        ·obtain d|d|d|d|⟨d,YO⟩|d|d|d:=h.ucM
         ·exact yk 8 O d
         ·exact gk 0 YA d
         ·exact ZpN 4 l Q D J S P U G F B j O C d A E M I
         ·exact Zfi 20 P U d F B G K D S m j un J n A E C I
         ·exact Zfi 19 P U YO F B G K j D J S n A m E un C I
         ·exact ZpN 2 l d P U F G B j D J S n m A E un C I
         ·exact Zfi 24 P d F U G B K D J j S n m A E un C I
         ·exact Zfi 13 d P F U G K B D J j S n m A E un C I
        ·exact Zfi 12 Q YL K D S n J P F U G B E j O A M I
        ·exact ZpN 3 l Q P U F G B j O D J S n E C M A I
        ·exact Zfi 25 P Q F U G B K j O D J S n C E M A I
        ·exact Zfi 14 Q P F U G K B j O D J S n E C M A I
     ·exact Zfi 18 P U h.pay.floor az F B G D j O A J S n W E C I
    ·exact Zfi 26 P o S ue ur az D J hz.hw V U F B G M O A I
   ·exact ZqP 15 YH rb F U G j B D hz.hw m J n C E um A P
  ·have U:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,P⟩:=ugc (mix) D (by decide)
   obtain O|⟨O,o⟩|O:=h.noGPay
   ·exact Zae 14 E D O az h.so hz.hw h.b0 YB C
   ·exact Zfi 9 S o h.pay.floor az m D J n hz.hw P E U F B G M A I
   ·obtain ⟨W,YC⟩|⟨W,YC⟩|⟨W,YC,YI,YF⟩|⟨W,YC,YI,YF⟩|⟨W,YC,YI,YF⟩|⟨W,YC,YI,YF⟩|⟨W,YC,YI,YF⟩:=h.ucJ
    ·exact Zfi 15 P YC O az m D J hz.hw n C F U G B E M A I
    ·exact Zfi 5 D O YC P F U G J K m n C B R j A un I
    ·exact Zfi 17 P U YF F B G D S E K M j W J YB A C I
    ·exact ZpN 5 YF D S J K n P U F B G m R C j A un I
    ·exact Zfi 16 P U YF D YI J S n E F B G j W M A C I
    ·exact Zfi 27 O YF D P U F B G K m n R J V j A un I
    ·exact ZpN 0 O YF D P U F G B K m n R J V j A un I
  ·have U:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,P⟩:=ugT (mix) D (by decide)
   exact ZqP 12 P rb F U G j B D S m J um A n E C I
  ·have U:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,P,YH⟩|⟨YD,P,YH⟩|⟨YD,P⟩:=uqo (mix) D (by decide)
   ·exact ZqP 13 YH U N F B G D j uk YM kz n R A J V I
   ·exact ZqP 14 YH U N F B G D j uk YM kz n R A J V P
   ·exact ZqP 6 P U N F B G YD j uk YM kz n R A J V I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 n s hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,j,uk,ur,ue,d,g,ay,f,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pos
  have D:=h.pay.pole.1
  have E:=h.q.hL
  have I:=h.q.hi
  have K:=h.cz
  have M:=h.q.he.1
  have N:=h.bi
  have Q:=h.so
  have V:=h.q.hv.2
  have x:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside n hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have S:-1024<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨B,F⟩|⟨B,F⟩|⟨B,F,W⟩|⟨B,F,W⟩|⟨B,F⟩:=cost
  obtain ⟨R,P⟩|⟨R,P,O⟩:=ulh (ucN mix hp) B (by decide);obtain J|J:=hf;exact ZkB 25 lf P h.pay.floor F j S s E f m uk h.q.hK N J V I A n K;exact Zsr 2 B P F Q J M S C E j x f N D d g I A n K;obtain J|J:=hf;exact ZnL 2 I R F Q s N J O C S E f m A uv un n K;exact Zsr 1 B F Q J O M S C E j x f N D d g I A n K
  obtain ⟨R,P,O⟩:=uet (ucN mix hp) B (by decide);obtain J|J:=hf;exact ZnL 1 I B Q s N J O C F S E f m A uv un n K;obtain YA|YA:=h.far1 n more B;obtain l|l:=ubS h.q.hp (by decide) (140);exact Zsr 0 O C F S E Q h.b0 f j B D A x J d g l h.q.he.2 n K;obtain U|⟨U,o⟩|⟨U,o⟩|⟨U,o⟩:=h.bucket n;exact ZkB 6 B Q J j m O S C F h.q.hc E s l M N U A I K;exact ZqR 17 B Q J O M S C F E j x o N D d g I A U K;exact ZqR 19 B Q J O M S C F E j m D f N I d g A U K;exact ZqR 18 B Q J O M S C F E j m D o N I d g U A K
  exact ZqR 20 B Q J O M S C F E j m D f N I d g A YA K;obtain ⟨R,P,O⟩|⟨R,P⟩:=umh (ucN mix hp) B (by decide);exact ZnL 3 B W Q O C S P f m uv gr her s V N A I K;exact ZiS 0 P S h.pay.floor j W E f m uv R hw gr her s A N V I K
  obtain ⟨R,P⟩:=uqh (ucN mix hp) B (by decide);exact ZkB 27 P S h.pay.floor j W E f m uv B hw gr her s A V N h.b0 K
  obtain ⟨R,P⟩:=uqi (ucN mix hp) B (by decide);exact ZkB 26 P S h.pay.floor j F E f m uv B hw gr her s A V N h.b0 K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev W m hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,s,n,uk,x,ue,j,f,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have E:=h.q.hi
  have J:=h.q.he.1
  have K:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  have U:=h.q.hv.2
  have V:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step W
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain F|F:=nu;exact Zqz 18 F N hs wx3 J Q C wx1 n V hL K wx0 B j f P E W A O;exact ZiS 1 wx3 m C N hs wx1 Q hL K s U P F E B wx0 A W O;obtain F|F:=nu;exact Zqz 19 F N hs wx7 J Q C wx3 n V wx1 K wx0 B j f P E W A O
  exact ZiS 5 wx7 m C N hs wx3 Q wx1 K s U P F E B wx0 A W O;obtain F|F:=nu;exact Zqz 20 F N hs wx7 J Q C wx3 n V wx1 K wx0 B j f P E W A O;exact ZiS 6 wx7 m C N hs wx3 Q wx1 K s U P F E B wx0 A W O;obtain F|F:=nu;exact Zqz 16 n lmu F N hs x rv wx5 J C wx2 Q K I j f P E B A O;exact ZnL 4 wx5 J C N hs wx2 Q wx0 K rv x un P E B A I O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have Q:=rest3 (by omega);norm_num[urn,eSpec] at Q;obtain S|S:=nu;exact Zqz 17 S N hs w71 y71 lmu hL J Q C n V d B j f P E A I O;obtain F|⟨F,g⟩:=uca nuq;exact ZkB 22 w71 m C N hs y71 Q lmu s U P S E d F I B A O;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZkB 23 w71 J C N hs y71 Q F S rv x l d I B P E A O;exact Zqz 15 w71 m C N hs y71 Q F l x d g I rv h.limit o f P A E O
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have E:=h.q.hc
  have I:=h.q.he.1
  have J:=h.q.hL
  have M:=h.pay.pos
  have N:=h.cz
  have O:=h.q.hv.2
  have P:=h.bi
  have S:=high.w2
  have V:=h.q.he.2
  have j:=h.q.hi
  have l:=h.so
  have YF:=h.q.ha
  have YH:=h.b0
  have YI:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YA⟩|⟨F,YA⟩|⟨F,YA⟩:=h.bucket hg
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,R,U,YL⟩|⟨D,R,U⟩|⟨D,R,U⟩|⟨D,R⟩|⟨D,R,U,YL⟩|⟨D,R,U⟩|⟨D,R,U,_⟩|⟨D,R⟩:=one
   ·have o:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨g,n,s,YD⟩:=wcn (extra) D (by decide)
    exact Zaa 9 C YF D B l O hw YH hg
   ·have o:0<=yJ:=by clear*-jm D;omega
    obtain ⟨g,n,s⟩:=wco (extra) D (by decide)
    exact Zaa 16 C YF D B l O hw YH hg
   ·have o:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨g,n,s⟩:=uqj (extra) D (by decide)
    exact ZqR 27 hw ie l D B s M U o YH R E d av A C yn ya hg N
   ·have o:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨g,n⟩:=uqk (extra) D (by decide)
    obtain W|W:=ubS h.q.hp (by decide) (115)
    ·obtain K|K:=step53 i (0)
     ·obtain f|f:=step53 e (0)
      ·exact Zan 3 C l D YH B YF K hg W f
      ·obtain YC|YC:=ubS h.q.hp (by decide) (114)
       ·exact Zar 1 V D la B YC YF YH C hg K
       ·obtain YG|⟨YG,YQ,Yf,YP,YW,YV⟩:=h.vCases
        ·exact ZkB 8 D d av la B n M R o J E hg YC YG A P YH f N
        ·exact Zai 23 V D YP B W YQ hg
     ·exact ZqR 21 D la B n o J M R E d av YH yn ya ie C A hg K N
    ·exact ZkB 7 D l B av d n o M R E J ie W I P F A j N
   ·have o:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨g,n,s,YD⟩:=uql (extra) D (by decide)
    obtain W|W:=ubS h.q.hp (by decide) (102)
    ·obtain K|K:=step53 i (0)
     ·exact ZqR 23 D la W B YD o M YL E P R av yn ya YH YI A C hg N
     ·exact ZqR 22 D la B YD o M R YL E d av YH yn ya ie C A hg K N
    ·exact ZkB 9 D l B av d YD o M YL E ie W I R P F A j N
   ·have o:0<=yJ:=by clear*-jm D;omega
    obtain ⟨g,n,s⟩:=uqm (extra) D (by decide)
    obtain W|W:=ubS h.q.hp (by decide) (89)
    ·obtain K|K:=step53 i (0)
     ·exact Zar 7 V D la B W YF YH C hg K
     ·obtain f|f:=ubS h.q.hp (by decide) (88)
      ·exact Zah 24 V D l YH B f O YF C hg
      ·exact ZkB 24 l d av la D B s M U o J E hg f ie C A K N
    ·obtain ⟨K,Q⟩|K|⟨K,Q,x,m⟩|⟨K,Q,x,m⟩:=h.ueM high
     ·obtain f|⟨f,YJ,YN,YM,YR⟩:=h.uCases
      ·exact ZnL 0 D l s ie W I M U o J E P K A F f j N
      ·exact ZkB 11 D l B s I o M U J E P K j uv C hg YN A N
     ·obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain YC|⟨YC,Yj⟩:=h.cash67
       ·exact ZiS 7 s o M U E J D B ie W I d YC A P K F j N
       ·exact ZiS 8 s o M U E J D av YC A B ie W I P K F j N
      ·exact Zac 4 ya f K
     ·obtain f|⟨f,YJ,YN,YM,YR,Ym⟩:=h.vCases
      ·exact ZkB 10 D l B s I o M U J E d K P f j hg Q A N
      ·exact yk 5 Q YJ
     ·exact ZkB 13 B h.pay.floor x D l s o j U E J d K A YH V C hg N
   ·have o:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨g,n,s,_⟩:=uiO (extra) D (by decide)
    obtain W|⟨W,YE,Yo,Yn,YT,YS⟩:=h.vCases
    ·obtain ⟨K,Q⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m,YK⟩|⟨K,Q,x,m,YK⟩:=h.ubv high
     ·obtain f|⟨f,YJ⟩:=h.cash67
      ·exact yk 6 K f
      ·exact ZiS 19 S Q YJ av D B lm P s o U K E R W A I F N
     ·obtain f|f:=ubS h.q.hp (by decide) (85)
      ·obtain YC|YC:=step53 i (0)
       ·exact ZqR 26 B m D x f s o U E R d K A C P hg yn ya YC N
       ·obtain YG|YG:=ubS h.q.hp (by decide) (84)
        ·exact Zaj 7 V lm YG O C YF hg
        ·exact ZkB 19 B m D Q s o U E R d K A P YG ie O F YC N
      ·exact ZkB 18 B m D Q s o U E R d K A f I P j W F N
     ·obtain ⟨f,YJ⟩|f|⟨f,YJ,YN,YM⟩|⟨f,YJ,YN,YM⟩:=h.ueM high
      ·exact yk 8 K f
      ·obtain YC|YC:=ubS h.q.hp (by decide) (85)
       ·obtain YG|YG:=ubS h.q.hp (by decide) (84)
        ·exact Zaj 26 V O Q lm YG YF hg
        ·exact ZiS 4 s m U o R E d K D P B lm Q YG V A F W N
       ·exact ZaC 15 j Q x B YC F W f
      ·exact ZkB 17 B YM D YN s U o R E P Q j d K A YJ F W N
      ·exact ZiS 2 s o YM U E R D B lm YJ d K P Q A V F W N
     ·exact ZiS 9 Q m D B lm s U o R E d K P ie I A C F N
     ·obtain f|f:=ubS h.q.hp (by decide) (85)
      ·exact Zak 24 C B Q lm f ie O hg
      ·exact ZiS 3 s m D P B lm ie W o U E R d K A f I F N
    ·obtain ⟨K,Q⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m,YK⟩|⟨K,Q,x,m,YK⟩:=h.ubv high
     ·exact yk 8 YT K
     ·exact ZkB 20 B m D S s ie o U E R P O YE YI A YS F W N
     ·exact Zag 9 V x S j YE W
     ·exact Zad 0 ie S Q YE W
     ·exact Zad 0 ie S Q YE W
   ·have o:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨g,n⟩:=ued (extra) D (by decide)
    obtain ⟨W,YE⟩|W:=se F D
    ·simp only at YE
     obtain ⟨K,Q⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m,YK⟩|⟨K,Q,x,m,YK⟩:=h.ubv high
     ·exact ZiS 16 S Q h.pay.floor av D B lm n YE o J E P ie O C A F N
     ·exact ZiS 13 x m Q D B S n YE o J E P O d K A C F N
     ·exact ZkB 14 B high.w5 m lm D S O P n o YE E J V d K A F N
     ·exact ZiS 10 Q m D B lm n YE o J E d K P ie I A C F N
     ·exact ZiS 10 Q m D B lm n YE o J E d K P ie I A C F N
    ·obtain ⟨K,Q⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m⟩|⟨K,Q,x,m,YK⟩|⟨K,Q,x,m,YK⟩:=h.ubv high
     ·exact ZiS 17 S Q h.pay.floor av W B lm n R o J E P ie O C A F N
     ·exact ZiS 14 x m Q W B S n R o J E P O d K A C F N
     ·exact ZkB 15 B high.w5 m lm W S O P n o R E J V d K A F N
     ·exact ZiS 11 Q m W B lm n R o J E d K P ie I A C F N
     ·exact ZiS 11 Q m W B lm n R o J E d K P ie I A C F N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   obtain YB|⟨YB,YO⟩|YB:=hb2 F
   ·exact Zsr 3 YB l B y2 I o M y J YA P d av un j yn ya A F N
   ·exact ZqR 24 YB l B y2 I o M y YO YA P d av un j yn ya A F N
   ·obtain ⟨g,n⟩|⟨g,n,s,YD⟩|⟨g,n,s,YD⟩|⟨g,n,s,YD,YU⟩|⟨g,n,s,YD,YU⟩:=h.ubv high
    ·exact ZiS 18 S n h.pay.floor av YB B lm y2 y o J YA P ie O C A F N
    ·exact ZiS 15 s YD n YB B S y2 y o J P O YA d g A F C N
    ·exact ZkB 16 B high.w5 YD lm YB S O P y2 o y J YA V d g A F N
    ·exact ZiS 12 n YD YB B lm y2 y o J YA d g P ie I A C F N
    ·exact ZiS 12 n YD YB B lm y2 y o J YA d g P ie I A C F N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   obtain YB|⟨YB,YO,Ys⟩|YB:=hb3 F
   ·exact Zsr 4 YB l B y2 I o M y J cm P d av un j yn ya A F N
   ·exact ZkB 12 B YB S y2 I M y o av d YI YO cm F P A j C N
   ·exact ZkB 21 lm h.pay.floor d av YB B S y2 y o J cm ie P O A F C N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   exact ZqR 25 B l S y2 I av yn ya F M y o J YA P YI A j C N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zYv (z:wb9) (J:ℚ) (b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jEX z:=by
 have h:=pay ⟨35754973,25124495,-31213099,4979577,20284177,-25263614,-4017997,0,1717909,25403293,621968,5683633,-11196715,4000000002,1087263,0,570758⟩ (49835) (352984) ⟨by decide,by decide,by decide,qnM⟩
 dsimp only [jEX,holds,coords,qKW,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1411936:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qmv:JRulesB72 .e .psi 1024 ⟨97895237,97895237,-95070155,20159908,57033189,-77192957,-14852571,0,4000000010,270831893,1409826,21090278,-30912384,2197354,2869359,0,1734361⟩ 0 956452:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.q.hi
  have F:=h.q.hv.1
  have G:=h.q.hL
  have I:=h.cz
  have J:=h.q.he.2
  have K:=h.pay.pos
  have M:=h.limit
  have Q:=h.q.he.1
  have W:=h.q.hr
  have s:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,R,N,kz,YA,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨C,D,YF,f⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  ·have S:0<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨g,x,YC,YD⟩|⟨g,x,YC,YD,YG⟩:=uqn (mix) C (by decide)
   ·obtain ⟨O,m⟩|⟨O,m⟩|⟨O,m,d,YB⟩|⟨O,m,d,YB⟩|⟨O,m,d,YB⟩|⟨O,m,d,YB⟩|⟨O,m,d,YB⟩:=h.ucJ
    ·exact Zqh 1 YA C N R ue S K f I D l E O A B
    ·obtain P|P:=ubS h.q.hp (by decide) (0)
     ·obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact Zqh 3 YA C N R re S K f I D n l A E B
      ·exact Zqi 12 M j ya C N R re S K f I D n l A E B
     ·exact Zqh 0 R N kz ez P S K f I D n l A E B
    ·exact Zen 19 C O n m d N S K f I D ez J A E B
    ·obtain P|P:=ubS h.q.hp (by decide) (1)
     ·exact Zen 19 C O n m d N S K f I D ez J A E B
     ·exact Zdn 27 C h.so S I K f D h.b0 n A P ez uv l E B
    ·exact Zen 19 C O n m d N S K f I D ez J A E B
    ·exact Zgl 5 O d n YB m C N S f F I D J E A B
    ·exact Zgl 6 O d n YB m C N S f I D E J F A B
   ·exact Zqh 2 YA C N R ue S K f D YD l E h.pay.pole.1 A B
  ·have S:-2048<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨g,x⟩|⟨g,x,YC⟩:=uhz (mix) C (by decide)
   ·obtain O|⟨O,m⟩|O:=h.noGPay
    ·exact Zae 11 Q C O az h.so hz.hw h.b0 s F
    ·exact Zen 25 m h.pay.floor D S G I av R C N W s A Q F B
    ·obtain ⟨P,V⟩|⟨P,V⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩:=h.ucJ
     ·exact Zen 22 ez V O av R C N hz.hw S I D G W A F B
     ·exact Zen 20 C O V S D G I M R ez J n A E l B
     ·exact Zgl 9 P n S U D G C N Q I M E W A F B
     ·obtain j|j|j|⟨j,YE⟩|j|j|j:=h.zero67
      ·exact yk 8 P j
      ·exact gk 0 V j
      ·exact Zgl 8 P n S j D G I M C N E W A Q F B
      ·exact Zgl 0 S YE D G C N F I M ue E n l W A B
      ·exact Zqi 11 P U n j C N S D G I yn ya E F W A B
      ·exact Zgl 2 j S D G C N F I M ue E n l W A B
      ·exact Zgl 10 P n j C N Q S D G I M E F W A B
     ·exact Zqi 9 yn ya U C o N ue R S D G I F n l A B
     ·exact Zgl 3 O U C D S G I M R ez J n A E l B
     ·exact Zgl 1 S U D G I C N M R ez J n A E l B
   ·exact Zqh 4 Q rb C N R n um S D G x A s F B
  ·have S:-4096<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨g,x⟩:=ugc (mix) C (by decide)
   obtain O|⟨O,m⟩|O:=h.noGPay
   ·exact Zae 16 Q C O az h.so hz.hw h.b0 s F
   ·exact Zen 24 m h.pay.floor D S G I av R C N W s A Q F B
   ·obtain ⟨P,V⟩|⟨P,V⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩|⟨P,V,o,U⟩:=h.ucJ
    ·exact Zen 23 ez V O av R C N hz.hw S I D G W A F B
    ·exact Zen 21 C O V S D G I M R ez J n A E l B
    ·exact Zgl 7 P n S U D G C N Q I M E W A F B
    ·exact Zen 27 S U D G I C M N R J E F n A l B
    ·exact Zqi 10 yn ya U C o N ue R S D G I F n l A B
    ·exact Zgl 4 O U C D S G I M R ez J n A E l B
    ·exact Zen 26 S U D G I C N M R ez J n A E l B
  ·have S:-4096<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨g,x⟩:=ugT (mix) C (by decide)
   exact Zqh 5 Q rb C N R n um S D G I A s F B
  ·have S:-4096<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨g,x,YC⟩|⟨g,x,YC⟩|⟨g,x⟩:=uqo (mix) C (by decide)
   ·exact Zqh 6 uk n S K D G I C YA kz ez A J E B
   ·exact Zqh 8 uk n S K D G x C YA kz ez A J E B
   ·exact Zqh 7 uk n S K D G I g YA kz ez A J E B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 Q U hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,l,W,n,V,x,d,ue,j,m,ay,S,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.he.1
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.pay.pos
  have O:=h.cz
  have o:=h.b0
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-4096<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,E⟩|⟨C,E⟩|⟨C,E,P⟩|⟨C,E,P⟩|⟨C,E⟩:=cost
  obtain ⟨M,N⟩|⟨M,N,f⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zss 7 lf h.pay.floor E R V I O x h.q.hK B A K U F D S Q;exact ZmN 11 C E h.so K J R I O V s o B j m A F D S Q;obtain K|K:=hf;exact ZhW 9 n M E h.so W R O J I o A U K F D S Q;exact ZmN 11 C E h.so K J R I O V s o B j m A F D S Q
  obtain ⟨M,N,f⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZhW 8 n C h.so W R O J E I o A U K F D S Q;exact ZmN 2 C h.so K J R I O E V s o B j m A F D S Q;obtain ⟨M,N,f⟩|⟨M,N⟩:=umh (ucN mix hp) C (by decide);exact ZhW 10 n C P ef W R J O N o A U gr F D S Q;exact Zss 12 R h.pay.floor V P I O W B M A hw gr U D F S Q
  obtain ⟨M,N⟩:=uqh (ucN mix hp) C (by decide);exact Zss 11 R h.pay.floor V P I O W B C A hw gr U D F S Q
  obtain ⟨M,N⟩:=uqi (ucN mix hp) C (by decide);exact Zss 10 R h.pay.floor V E I O W B C A hw gr U D F S Q
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V W hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,m,j,uv,n,uk,x,ue,o,s,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have F:=h.q.hi
  have J:=h.q.hc
  have N:=h.cz
  have P:=h.so
  have Q:=h.b0
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain K|K:=h.step V
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 K;simp only[ubq,psiSpec] at eqn2;specialize eqn3 K;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain I|I:=nu;exact Zqj 18 hs P I B O N hL wx1 n S Q wx0 E o s A F V C J;exact Zss 17 m j O N B P hs wx1 hL Q A I wx0 W F V C J;obtain I|I:=nu;exact Zqj 19 hs P I B O N wx1 wx3 n S Q wx0 E o s A F V C J
  exact Zss 19 m j O N B P hs wx3 wx1 Q A I wx0 W F V C J;obtain I|I:=nu;exact Zqj 20 hs P I B O N wx1 wx3 n S Q wx0 E o s A F V C J;obtain U|U:=step53 k (170);exact Zss 6 P m j hk I W O B wx3 N wx1 A Q wx0 V U S J;exact Zss 18 m j O B wx3 N wx1 hk I wx0 A V U W C F J;obtain I|I:=nu;exact ZmN 7 P h.q.hs lmu I n x hs rv O Q N B wx2 K A E F C J;obtain U|⟨U,l⟩:=uca nuq;exact Zss 20 m j O N B P hs wx2 wx0 Q A I U K W F C J;exact ZhW 11 O N B P hs wx2 wx0 Q E x A h.q.hr K W C F J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-3072+3*U67<=yT:=Zaf 1 y um67
  have w71:-2048+2*U67<=yW:=Zaf 3 y2 ur67
  have O:=rest3 (by omega);norm_num[urn,eSpec] at O;obtain f|f:=nu;exact Zqj 21 h.q.hs y71 lmu P f hs O N B n S Q E o s A F C d K;exact Zss 13 O N B P hs y71 lmu Q f E A x g W F C d K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.he.1
  have E:=h.q.hc
  have I:=h.q.hv.1
  have J:=h.q.hi
  have M:=h.cz
  have N:=h.pay.pos
  have O:=h.q.hL
  have S:=high.w2
  have U:=h.pay.pole.1
  have n:=h.so
  have o:=h.b0
  have YK:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YD⟩|⟨F,YD⟩|⟨F,YD⟩:=h.bucket hg
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,eSpec] at jm
   obtain ⟨C,K,R,YC⟩|⟨C,K,R⟩|⟨C,K,R⟩|⟨C,K⟩|⟨C,K,R,YC⟩|⟨C,K,R⟩|⟨C,K,R,_⟩|⟨C,K⟩:=one
   ·have V:-4096<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,YA,YE,YN⟩:=wcn (extra) C (by decide)
    exact Zaa 11 I h.q.ha C B n h.q.hv.2 hw o hg
   ·have V:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,YA,YE⟩:=wco (extra) C (by decide)
    exact Zaa 18 I h.q.ha C B n h.q.hv.2 hw o hg
   ·have V:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,YA,YE⟩:=uqj (extra) C (by decide)
    exact ZmN 6 B m n C hw V M N R K U av A yn ya o hg I E
   ·have V:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,YA⟩:=uqk (extra) C (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (460)
    ·exact ZmN 3 C n m B Q V N K O M av U A o yn ya I hg E
    ·exact Zss 8 av C B n s N K V O M o A m F Q J D E
   ·have V:-4096<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,YA,YE,YN⟩:=uql (extra) C (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (410)
    ·obtain P|P:=ubS h.q.hp (by decide) (409)
     ·exact ZmN 4 C n m B P V N YC M K av U A o yn ya I hg E
     ·exact Zss 9 av C B n s N YC V M K o A m F P J D E
    ·exact ZhW 12 um C n s V M N YC K o A F m Q J D E
   ·have V:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,YA,YE⟩:=uqm (extra) C (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (358)
    ·exact ZmN 5 C n m B Q V N R O M av U A o yn ya I hg E
    ·obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact ZmN 9 av s V M N R O C A B P ay m F Q D J E
     ·obtain d|d:=ubS h.q.hp (by decide) (359)
      ·exact ZmN 10 av s V M N R O n C B d A J o P ya hg D E
      ·exact ZhW 13 um C n s V M N R O o A F m d J D E
   ·have V:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,YA,YE,_⟩:=uiO (extra) C (by decide)
    obtain ⟨Q,f⟩|⟨Q,f,YJ,x⟩|⟨Q,f,YJ,x⟩|⟨Q,f,YJ,x,YM⟩|⟨Q,f,YJ,x,YM⟩:=h.ubv high
    ·exact Zss 21 S f h.pay.floor av C B g V M R K A m J F D E
    ·obtain P|P:=ubS h.q.hp (by decide) (341)
     ·exact ZmN 8 m Q s x C S B P V R M K A yn ya hg I E
     ·obtain d|d:=step53 p (3399)
      ·obtain ⟨YF,YH⟩|YF|⟨YF,YH,YL,YG⟩|⟨YF,YH,YL,YG⟩:=h.ueM high
       ·exact Zar 17 h.q.he.2 f d YH C B P un Q F
       ·exact ZhV 3 Q x s C m B P V R M K A d E I YF F
       ·exact Zss 24 Q f s YG C B V R M K A P m D F J E
       ·exact Zss 5 B Q YL s YG C f P m V R M K A F J E
      ·exact Zss 4 B Q s C f V R d M K A F P m D J E
    ·exact Zss 14 YK Q f s x g C S m V M R K A F J E
    ·exact ZhV 0 Q f s x C B g V M R m I K A F D E
    ·obtain P|P:=ubS h.q.hp (by decide) (343)
     ·exact ZhV 0 Q f s x C B g V M R m I K A F D E
     ·exact Zss 27 Q s V x M K R B C YK A m J P F D E
   ·have V:-4096<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,YA⟩:=ued (extra) C (by decide)
    obtain ⟨Q,f⟩|Q:=se F C
    ·simp only at f
     obtain ⟨P,W⟩|⟨P,W,l,j⟩|⟨P,W,l,j⟩|⟨P,W,l,j,YI⟩|⟨P,W,l,j,YI⟩:=h.ubv high
     ·exact Zss 22 S W h.pay.floor av C B g V M f O A m J F D E
     ·exact Zss 25 P W s j B C S V M f O A J I F D E
     ·exact Zss 15 YK P W s j g C S m V M f O A F J E
     ·exact ZhV 1 P W s j C B g V M f O m I A F D E
     ·exact ZhV 1 P W s j C B g V M f O m I A F D E
    ·obtain ⟨P,W⟩|⟨P,W,l,j⟩|⟨P,W,l,j⟩|⟨P,W,l,j,YI⟩|⟨P,W,l,j,YI⟩:=h.ubv high
     ·exact Zss 23 S W h.pay.floor av Q B g V M K O A m J F D E
     ·exact Zss 26 P W s j B Q S V M K O A J I F D E
     ·exact Zss 16 YK P W s j g Q S m V M K O A F J E
     ·exact ZhV 2 P W s j Q B g V M K O m I A F D E
     ·exact ZhV 2 P W s j Q B g V M K O m I A F D E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   exact Zss 1 B n S g av V M N y O o U A J un D YD F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   exact Zss 2 B n S g av V M N y O o U A J un D cm F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   exact Zss 3 B n S g av F V M N y O o U A J un D YD
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem jKg (z:wb9) (J:ℚ) (b:J+4096<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 1024 d C E -> 0<=d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jAa z:=by
 have h:=pay ⟨97895237,97895237,-95070155,20159908,57033189,-77192957,-14852571,0,4000000010,270831893,1409826,21090278,-30912384,2197354,2869359,0,1734361⟩ (0) (956452) ⟨by decide,by decide,by decide,qmv⟩
 dsimp only [jAa,holds,coords,jwd,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (3825808:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xUw (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):jja z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xWW (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):jmZ z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem qah:weh .a 64 ⟨4000000500,2342844529,-3999999980,963834718,1036165397,-1999999975,-405855341,176042865,261898152,2000000010,0,139112135,-952831874,10416669,238207999,0,0⟩ 3637408501:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,um,U,uv,l,uk,ur,ue,S,ya,x,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have E:=h.bi
  have K:=h.cz
  have O:=h.q.he.2
  have Q:=h.pay.pole.1
  have W:=h.q.hL
  have d:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,V,I,g,m,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨C,D,f,M⟩|⟨C,D,f,M,YB⟩|⟨C,D⟩|⟨C,D,f⟩|⟨C,D⟩|⟨C,D,f⟩|⟨C,D,f⟩|⟨C,D⟩:=cost
  obtain F|⟨F,N,P,n,YD,YC⟩:=h.vCases;obtain ⟨G,J⟩|⟨G,J⟩|⟨G,J,R,s⟩|⟨G,J,R,s⟩|⟨G,J,R,s⟩|⟨G,J,R,s⟩|⟨G,J,R,s⟩:=h.ucJ;exact Zdb 4 h.q.hs ue V C I S K B D G E A F;obtain YA|YA:=ubS h.q.hp (by decide) (0);exact Zdb 3 h.q.hK G S U C I re K B D E A F;exact ZbR 21 h.so G U J C K B x D YA O E A F;exact ZbR 15 C G U J R I K B x D O E A F;exact ZbR 15 C G U J R I K B x D O E A F;exact ZbR 15 C G U J R I K B x D O E A F;exact ZbR 15 C G U J R I K B x D O E A F;exact ZbR 15 C G U J R I K B x D O E A F
  exact ZbR 27 S K B D Q C V j E o g F A;obtain ⟨F,N⟩|⟨F,N⟩|⟨F,N,P,n⟩|⟨F,N,P,n⟩|⟨F,N,P,n⟩|⟨F,N,P,n⟩|⟨F,N,P,n⟩:=h.ucJ;exact ZbR 16 V g m I C S M B D j F E A;exact ZbR 18 h.so V m I C S M B D U E A j;exact ZbR 17 h.so V N P I C S M B D U E A j;exact ZbR 24 P N I M S l B D U o uv E A j;exact ZbR 25 P N I M S l B U j D o d E A;exact ZbR 26 P S I N l g o M B D U j E A;exact ZbR 26 P S I N l g o M B D U j E A;exact Zdb 0 d h.q.hr C I V S K B W Q j E A;exact Zdb 1 d h.q.hr C I V S D B W Q j E A
  exact Zdb 2 d h.q.hr C I V S K B W Q j E A;obtain F|F:=ubS h.q.hp (by decide) (7);exact Zad 8 h.q.hv.1 C m o F;obtain G|⟨G,J⟩:=h.neg hz;exact ZbR 22 l x C S U h.so F o K W B G E A;exact ZbR 23 l x F S U C o J K B W G E A;exact ZbR 19 h.so uk S U C m g o D B W E A;exact ZbR 20 h.so uk S U C m g o K B W E A
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 N J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,I,R,P,F,j,S,Q,U,E,O,f,K,W⟩:=h.basics
  have B:=h.pay.pole.1
  have M:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨A,C⟩|⟨A,C,D⟩|⟨A,C,D⟩|⟨A,C⟩:=ucN cost hp
  exact Zlk 13 A E h.so sB h.cz h.b0 h.q.hL K B gr her J F I M;exact Zlk 14 C E h.so sB h.cz h.b0 h.q.hL K B gr her J F I M;exact Zrl 22 A E h.so sB h.cz h.b0 K C B gr her J F I M;exact Zlk 9 E h.cz h.q.hL K A B gr h.bi sB hw her J M F I
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev R P hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,Q,x,f,S,U,d,s,m,O,o,n,j,l⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hc
  have I:=h.q.he.2
  have J:=h.q.hi
  have K:=h.cz
  have N:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain E|E:=h.step R
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,F⟩|⟨B,F,V,W⟩|⟨B,F,V,W⟩|⟨B,F,V⟩:=eqn;obtain C|C:=nu;exact ZgR 19 C P hk sB hs K O D hL A N J B U S R Q;exact ZgR 16 O K D hL h.so A N sB hs C P I B S Q R;obtain C|C:=nu;exact ZgR 20 C P hk sB hs K O D F A N J B U S R Q;exact ZgR 17 O K D F h.so A N sB hs C P I B S Q R;obtain C|C:=nu;exact ZgR 21 C P hk sB hs K O D F A N J B U S R Q;exact ZgR 18 O K D F h.so A N sB hs C P I B S Q R;exact Zlk 10 A m P O f hk hs rv K D B N J E sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact ZgR 22 sB lmu B hk hs K O j A U P I N J Q E sn;exact ZgR 15 U n O f K j lmu B E hk hs rv P I N J sn
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,x,uk,ur,ue,m,ya,g,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hi
  have C:=h.pay.pole.1
  have F:=h.q.hc
  have J:=h.cz
  have K:=h.q.hL
  have O:=high.w2
  have Q:=h.bi
  have V:=h.q.he.2
  have f:=h.so
  have n:=h.b0
  have d:=h.q.hv.2
  have YB:=h.q.hv.1
  have YC:=h.q.he.1
  have YD:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have W:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,P,o,YF⟩|⟨E,P,o⟩|⟨E,P,o⟩|⟨E,P⟩|⟨E,P,o,YF⟩|⟨E,P,o⟩|⟨E,P,o,_⟩|⟨E,P⟩:=one;exact Zaa 7 YB YD E A f d hw n hg;exact Zaa 14 YB YD E A f d hw n hg;exact Zlk 6 hw W sB f E A J m F P x YB C n un hg;exact Zrl 23 E W f sB A J m F K C n B x uv hg un;obtain N|N:=ubS h.q.hp (by decide) (25);exact Zlk 7 la m sB f E x A J F P C N V n un hg;exact Zrl 24 E A f sB J Q g F P s D uv N W d B;obtain N|N:=ubS h.q.hp (by decide) (22)
  obtain I|I:=ubS h.q.hp (by decide) (21);exact Zah 23 V E f n A I d YD YB hg;exact Zlk 8 la m sB f E x A J F K C N V n un hg;obtain I|⟨I,M,R,S,l,YG⟩:=h.vCases;exact Zrl 25 E s sB x A f J g F K n hg N YC B I;exact Zlk 11 J F K m E C Q sB A N W d M YG D B;obtain N|⟨N,YA,YK,YJ,YI,YH⟩:=h.vCases;obtain ⟨I,M⟩|⟨I,M,R,S⟩|⟨I,M,R,S⟩|⟨I,M,R,S,l⟩|⟨I,M,R,S,l⟩:=h.ubv high;exact Zlk 20 sB m E x A lm J F P I YC Q B D sn N;exact Zlk 1 lm I s E M A J m F P YD Q B D sn N;exact Zlk 12 J F m E P sB A lm M YD Q D s I B N
  exact Zlk 18 M E sB A lm J F g P Q D s I W YC N;exact Zlk 18 M E sB A lm J F g P Q D s I W YC N;obtain ⟨I,M⟩|⟨I,M,R,S⟩|⟨I,M,R,S⟩|⟨I,M,R,S,l⟩|⟨I,M,R,S,l⟩:=h.ubv high;exact yk 8 YI I;exact Zrl 27 A W E O J F m P YA C N YH Q B D sn;exact Zag 9 V R O B YA N;exact Zad 0 W O M YA N;exact Zad 0 W O M YA N;obtain ⟨N,YA⟩|N:=se D E;simp only at YA;exact Zlk 3 x m lm A E O W s J g F K Q B D sn;obtain ⟨I,M⟩|⟨I,M,R,S⟩|⟨I,M,R,S⟩|⟨I,M,R,S,l⟩|⟨I,M,R,S,l⟩:=h.ubv high;exact Zlk 0 A N O lm x W uv J K g F I Q B D sn
  exact Zlk 22 I R M N O A s J m g F K Q B D sn;exact Zlk 17 high.w5 lm I A N O M s J g F K Q B D sn;exact Zlk 19 M R N sB A lm W J F K g Q D s I B;exact Zlk 19 M R N sB A lm W J F K g Q D s I B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain U|⟨U,YE⟩|U:=hb2 D;exact Zlk 15 U W f sB A J m K j C n B x uv D un;exact Zrl 26 U la sB A J m j YE C x uv W V B n D;exact Zlk 4 x m lm A U O W s J g K j Q B D sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain U|⟨U,YE,YL⟩|U:=hb3 D;exact Zlk 16 U W f sB A J m K cm C n B x uv D un;exact Zlk 2 x W A U la f O m s J cm YE D Q B sn;exact Zlk 5 x m lm A U O W s J g K cm Q B D sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zlk 21 O A la J x s C g cm j K W V Q B sn
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FNY (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .a 64 d E -> 0<=T0 64 z d+E*z.x23):jd6 z:=by
 have h:=pay ⟨4000000500,2342844529,-3999999980,963834718,1036165397,-1999999975,-405855341,176042865,261898152,2000000010,0,139112135,-952831874,10416669,238207999,0,0⟩ (3637408501) (by decide) (by decide) (by decide) qah
 dsimp only [jd6,holds,coords,jcf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qap:weh .g 1024 ⟨4000000500,4000000500,-3999999980,998556935,1001443180,-1999999975,-379781391,0,368555049,-3999999990,0,2238492050,-987771115,0,248407654,0,0⟩ 3855322384:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,O,um,S,n,av,uk,d,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have E:=h.q.hL
  have I:=h.q.he.1
  have M:=h.q.he.2
  have P:=h.pay.pole.1
  have V:=h.so
  have W:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,U,J,x,o,g,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,F,YA,l⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩:=cost
  obtain D|⟨D,G,N,f,YC,YB⟩:=h.vCases;obtain ⟨R,K⟩|⟨R,K⟩|⟨R,K,Q,j⟩|⟨R,K,Q,j⟩|⟨R,K,Q,j⟩|⟨R,K,Q,j⟩|⟨R,K,Q,j⟩:=h.ucJ;exact ZtW 3 h.q.hs O ue C J F B A D R;obtain s|s:=ubS h.q.hp (by decide) (0);exact ZtW 2 h.q.hK C J re F B D A S O;exact Ziq 21 C V F B W s M A S D O;exact ZaX 23 C K Q J F B M D A S O;exact ZaX 23 C K Q J F B M D A S O;exact ZaX 23 C K Q J F B M D A S O;exact ZaX 23 C K Q J F B M D A S O;exact ZaX 23 C K Q J F B M D A S O;exact ZtW 1 F B C U O m x D A P;obtain D|⟨D,G⟩|D:=h.noGPay
  exact Zae 11 I C D g V hz.hw W h.q.hv.2 h.q.hv.1;exact Ziq 24 I h.q.hr C J U E B O A D;exact Ziq 27 I d C J U E B O A P;obtain D|⟨D,G⟩|D:=h.noGPay;exact Zae 16 I C D g V hz.hw W h.q.hv.2 h.q.hv.1;exact Ziq 25 I h.q.hr C J U E B O A D;exact ZtW 0 I d C J U E B O A P;exact Ziq 26 I h.q.hr C J U E B O A P;obtain ⟨D,G⟩|⟨D,G⟩|⟨D,G,N,f⟩|⟨D,G,N,f⟩|⟨D,G,N,f⟩|⟨D,G,N,f⟩|⟨D,G,N,f⟩:=h.ucJ;exact Ziq 23 n C uk o x m E B D A;exact Ziq 22 V C o x m E B W A S O;exact ZaX 24 C N G V m n E B W S A O;exact ZaX 24 C N G V m n E B W S A O
  exact ZaX 24 C N G V m n E B W S A O;exact ZaX 24 C N G V m n E B W S A O;exact ZaX 24 C N G V m n E B W S A O
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 N j hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,R,S,J,I,n,U,Q,V,O,P,m,K,f⟩:=h.basics
  have B:=h.q.hv.2
  have C:=h.q.he.2
  have E:=h.q.hi
  have F:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨A,D⟩|⟨A,D⟩|⟨A,D,M⟩|⟨A,D,M⟩|⟨A,D⟩:=cost
  exact ZmH 17 I A h.so sB J F K gr her C h.b0 B E;exact ZmH 13 I A h.so sB J F K gr her C h.b0 B E;exact ZmH 16 I J sB F ef h.b0 K gr hw her C B E;exact ZmH 14 I J sB F A K gr hw her C B E;exact ZmH 15 I J sB F A K gr hw her C B E
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev P O hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,S,s,Q,V,U,x,o,j,m,n,l,f,g⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have F:=h.q.hc
  have K:=h.so
  have N:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step P
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,J⟩|⟨C,J,R,W⟩|⟨C,J,R,W⟩|⟨C,J,R⟩:=eqn;obtain E|E:=nu;exact ZkW 18 E sB hk K F hL C N B U O D S P A;exact Zfp 15 K V Q sB hk hL F N E C O D P A;obtain E|E:=nu;exact ZkW 19 E sB hk K F J C N B U O D S P A;exact Zfp 16 K V Q sB hk J F N E C O D P A;obtain E|E:=nu;exact ZkW 20 E sB hk K F J C N B U O D S P A;exact Zfp 17 K V Q sB hk J F N E C O D P A;exact ZmH 18 j hk K rv Q C F N I D B sn A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact ZkW 21 sB lmu C hk K f U h.q.hv.2 N S I D B sn A;exact Zfp 11 hk K Q lmu C N f rv I O B D sn A
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,m,uv,o,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.2
  have F:=h.q.hv.2
  have J:=h.q.hi
  have K:=h.q.hc
  have N:=high.w2
  have Q:=h.q.hL
  have V:=h.so
  have W:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have g:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩:=h.bucket n
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,I,S,l⟩|⟨D,I,S⟩|⟨D,I,S⟩|⟨D,I⟩|⟨D,I,S,l⟩|⟨D,I,S⟩|⟨D,I,S,_⟩|⟨D,I⟩:=one;exact Zaa 11 h.q.hv.1 h.q.ha D B V F hw W n;exact Zaa 18 h.q.hv.1 h.q.ha D B V F hw W n;exact Zfp 19 hw la sB V D B o I K A W C x n;exact Zfp 9 D V sB B K Q W A C o F J x n;exact Zfp 10 D V sB B K I W A C o F J x n;obtain M|M:=ubS h.q.hp (by decide) (358);exact Zfp 20 la sB V D o B K Q A M W C x n;exact ZmH 12 D V sB Q M g K E W A uv F J
  obtain M|⟨M,j,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨O,P⟩|⟨O,P,R,U⟩|⟨O,P,R,U⟩|⟨O,P,R,U,s⟩|⟨O,P,R,U,s⟩:=h.ubv high;exact ZkW 16 D I K sB o B d yn ya E O C J M;exact ZkW 17 d O m sB D R B K I E J yn ya M;exact ZkW 22 O m sB D I K B d yn ya E C J M;exact Zfp 21 O P m sB D B d I K g h.q.he.1 E M;exact Zfp 21 O P m sB D B d I K g h.q.he.1 E M;obtain ⟨O,P⟩|⟨O,P,R,U⟩|⟨O,P,R,U⟩|⟨O,P,R,U,s⟩|⟨O,P,R,U,s⟩:=h.ubv high;exact yk 8 YB O;exact Zfp 12 B D N I j K M YA A E J sn C;exact Zag 9 C R N J j M;exact Zad 0 g N P j M
  exact Zad 0 g N P j M;obtain ⟨M,j⟩|M:=se E D;simp only at j;exact ZmH 19 high.w5 D N Q m K F A E J sn C;exact ZmH 20 high.w5 M N Q m K F A E J sn C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zfp 13 B V N Q f E o F W x J A sn C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zfp 14 B V N Q cm E o F W x J A sn C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zfp 18 V la B N Q cm f m F W A J sn C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zTU (z:wb9) {sel:FifthJet.Trial} (pay:∀ (d:Line53) (C E:ℤ),uiA sel 1024 d C E -> 0<=T0 1024 z d+C*z.mix+E*z.x23):qjK z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,998556935,1001443180,-1999999975,-379781391,0,368555049,-3999999990,0,2238492050,-987771115,0,248407654,0,0⟩ (0) (3855322384) ⟨by decide,by decide,by decide,qgY qap⟩
 dsimp only [qjK,holds,coords,qg8,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qcC:EvenRules53 512 ⟨754226989,623211120,-624904727,349716883,259329975,-233703958,-347854142,-28327753,86578557,568249246,0,56655514,55448,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,J,n,j,f,l,Q,m,o,W,M,U,g,s⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.q.hi
  have F:=h.limit
  have L:=h.so
  have P:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,V,K,x,O,S,ar⟩:=h.noG hz
  obtain I|I|I:=cost
  obtain N|N:=ubS h.q.hp (by decide) (9);obtain G|G:=ubS h.q.hp (by decide) (0);obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZhK 2 R A D K hz.hw L h.q.hK E C J B;exact ZhK 1 h.bi A L I K F G D M C J B;obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zcj 27 A G I L S E h.b0 C B D U J;exact Zcj 25 I A L F E M C h.b0 G P J B;exact Zcj 26 I A L F E M C h.b0 N P J B;exact ZhK 3 hz.hw A F K I L h.b0 E M C J B;exact ZhK 0 A F I L O Q E h.b0 M C P J
 ·intro k r e w a H G c b v i p T u h lev hb0 E I hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,D,P,N,M,W,F,O,Q,L,C,V,U,S⟩:=h.basics
  have A:=h.pay.pole.1
  have K:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain J|J:=ubV hb0 (by decide) (0)
  obtain B|B:=ubV hb0 (by decide) (-1);exact ZpI 4 A E h.limit B h.so h.b0 C I h.q.hc F h.q.hi K D;exact ZpI 3 A E h.limit h.so hw h.q.hr F h.q.hi h.b0 C h.q.hc D K;exact ZpI 6 J A h.limit h.so hw E h.b0 C I h.q.hc h.q.hi D K
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,K,f,V,U,x,j,W,m,S,J,s,N,o⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.hv.1
  have E:=h.q.he.1
  have Q:=h.so
  have R:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have P:=high.hi
  have L:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨M,la,lb⟩:=h.peak high.toHigh53
  obtain O|O:=ubV hb0 (by decide) (2)
  obtain D|D:=ubV hb0 (by decide) (1);exact ZpI 0 Q B A la D hw L J N K R P C;obtain F|F:=ubS h.q.hp (by decide) (204);exact ZpI 1 Q O A la B F L J N K R P C;exact ZpI 5 O A B Q h.q.hi J N R K P F C E;obtain D|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩:=h.bucket P;obtain F|F:=ubS h.q.hp (by decide) (170);exact ZpI 7 high.w2 A h.bi L M O B F J h.q.ha h.q.hc K D;exact ZpI 2 E M A B O high.w5 L J h.q.hc h.bi K h.q.hi D;exact ZnM 25 M A B la Q L J I D R C K E;exact ZnM 26 M A B la Q L J N D R C K E
  exact ZnM 27 M A B la Q L J N I R C K E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qj3 (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):qsd z:=by
 have h:=pay ⟨754226989,623211120,-624904727,349716883,259329975,-233703958,-347854142,-28327753,86578557,568249246,0,56655514,55448,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qcC⟩⟩
 dsimp only [qsd,holds,coords,qqf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qjl:EvenRules53 128 ⟨71590294,52524514,-75980580,25585438,18218463,-30080617,-25079967,3430788,38351296,102216285,0,-6861569,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,x,d,K,U,av,S,V,g,P,s,N,cm,l⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have G:=h.bi
  have L:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,R,F,kz,Q,M,ar⟩:=h.noG hz
  obtain I|I|I:=cost
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩:=h.ucJ;obtain O|⟨O,o,n,m,j⟩:=h.uCases;exact Zcw 27 W C O P F I L G A h.q.hv.1 B;exact Zcw 22 R C M I G S A N h.q.he.2 B U O;exact Zcw 26 h.q.hs K C P F I L G A h.q.hv.1 B;exact Zcw 23 E K C F L I D M G A N B;exact Zcw 23 E K C F L I D M G A N B;exact Zcw 23 E K C F L I D M G A N B;exact Zcw 23 E K C F L I D M G A N B;exact Zcw 23 E K C F L I D M G A N B;exact Zcw 25 P K V M I F hz.hw G A N h.q.he.1 B
  exact Zcw 24 Q K S P I L G f h.q.he.2 A B
 ·intro k r e w a H G c b v i p T u h lev hb0 D C hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,F,M,K,J,S,B,L,N,A,I,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain E|E:=ubV hb0 (by decide) (-1)
  exact Zst 6 h.pay.pole.1 D A E h.so h.bi C h.q.he.1 B F h.q.hc h.q.hi;exact Zst 7 h.pay.pole.1 B D A h.so hw h.q.hr h.bi C h.q.hc h.q.he.1 h.q.hi
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,S,U,J,Q,L,V,R,W,I,P,K,F,j⟩:=h.basics
  have C:=high.eq
  have N:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have E:=high.hi
  have D:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨M,la,lb⟩:=h.peak high.toHigh53
  obtain B|B:=ubV hb0 (by decide) (2)
  obtain A|A:=ubS h.q.hp (by decide) (51);exact Zst 9 B J L la C D A I h.q.ha h.b0 F h.q.hv.1 E;exact Zst 8 B J L C h.so h.bi K D A h.q.hi F E N;obtain A|⟨A,O⟩:=h.cash67;exact Zst 5 I E J A B C M F K D N h.bi h.q.hi;exact Zst 4 I E A L B C M F K D N h.bi h.q.hi
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FX6 (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):ji5 z:=by
 have h:=pay ⟨71590294,52524514,-75980580,25585438,18218463,-30080617,-25079967,3430788,38351296,102216285,0,-6861569,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qjl⟩⟩
 dsimp only [ji5,holds,coords,jlK,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zWB:EvenRules53 2048 ⟨142895090,125000500,-249999980,71473553,53526562,-89210796,-71421084,0,107192796,285614438,0,0,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  obtain ⟨x,M,n,j,Q,av,o,m,s,W,f,ay,g,d⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.he.1
  have E:=h.q.hi
  have G:=h.so
  have I:=h.bi
  have N:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨P,S,F,O,R,l,ar⟩:=h.noG hz
  obtain J|J|J:=cost
  obtain C|⟨C,D,L,K,V,U⟩:=h.vCases;linarith only[lev,A,h.q.hs,h.b0,I,G,M,F,J,C];linarith only[lev,A,E,I,G,M,P,O,J,C];obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩:=h.ucJ;linarith only[lev,A,B,E,I,G,M,F,hz.hw,J];exact ZtW 10 G J D h.limit lev A P I h.b0 Q M;linarith only[lev,A,B,E,N,I,G,M,F,J];linarith only[lev,A,B,N,h.b0,I,G,M,F,J];linarith only[lev,A,B,E,N,I,G,M,F,J];linarith only[lev,A,B,E,I,G,M,F,hz.hw,J];linarith only[lev,A,B,E,I,G,M,F,hz.hw,J]
  linarith only[lev,A,h.q.he.2,E,N,I,G,M,O,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 D C hw
  norm_num[ubJ] at lev
  obtain ⟨O,B,M,K,J,S,N,L,E,F,I,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain A|A:=ubV hb0 (by omega) (0)
  exact Zel 25 h.q.hs h.so D lev A E C h.bi B h.q.hc h.q.hi;linarith only[lev,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,B,D,C,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  obtain ⟨Q,B,N,L,K,U,O,M,P,F,I,S,E,R⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have D:=high.hi
  have C:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨J,la,lb⟩:=h.peak high.toHigh53
  obtain A|A:=ubV hb0 (by omega) (2)
  exact Zub 1 lev high.eq A h.so E D C h.q.hi B F I h.b0 h.q.he.1;linarith only[lev,h.q.he.1,h.q.hi,h.bi,B,E,D,C,high.eq,high.w5,J,A]
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zSn (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):qmy z:=by
 have h:=pay ⟨142895090,125000500,-249999980,71473553,53526562,-89210796,-71421084,0,107192796,285614438,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zWB⟩⟩
 dsimp only [qmy,holds,coords,qhT,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qmW:Rules53 .f 128 ⟨51356130,50936406,-48536977,18128879,21907239,-40035978,-7052557,0,9764742,73718396,0,990311,-15875314,0,1152110,0,375566⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,j,um,S,g,av,s,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have D:=h.q.hi
  have I:=h.q.he.2
  have J:=h.bi
  have M:=h.q.hL
  have m:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,P,N,d,o,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨E,C,l,K⟩|⟨E,C⟩|⟨tn71,C⟩:=cost
  obtain ⟨G,O⟩|⟨G,O⟩|⟨G,O,Q,f⟩|⟨G,O,Q,f⟩|⟨G,O,Q,f⟩|⟨G,O,Q,f⟩|⟨G,O,Q,f⟩:=h.ucJ;obtain F|⟨F,R,W,V,YA⟩:=h.uCases;obtain U|U:=ubS h.modT (by decide) (0);exact Zac 2 G U F;exact Zbj 26 h.q.hs E N x J K U A C B F D;exact ZcL 0 J K G C E B P I s D g F;obtain F|F:=step53 k (-1);exact Zbj 21 h.so K C h.q.hs S G B x n d F A;obtain U|U:=step53 i (0);exact Zbj 19 h.so E N P K S C B A J h.b0 j;exact Zbj 27 J K C S E G B n h.q.hv.2 h.q.hr F U;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 I Q F E O
  exact Zbj 20 h.so K E N F I A C S G B D;exact ZaE 7 E O Q N J K A C S G B I D;exact ZaE 7 E O Q N J K A C S G B I D;exact ZaE 7 E O Q N J K A C S G B I D;exact ZaE 7 E O Q N J K A C S G B I D;obtain G|⟨G,O⟩|G:=h.noGPay;exact Zaq 4 m E G az h.so hz.hw h.b0 h.q.hv.2 A;exact Zbj 25 ur C E P N x J G M B A D;obtain ⟨F,R⟩|⟨F,R⟩|⟨F,R,W,V⟩|⟨F,R,W,V⟩|⟨F,R,W,V⟩|⟨F,R,W,V⟩|⟨F,R,W,V⟩:=h.ucJ;exact Zbj 23 h.q.hr C E N P J F M B j D A;exact ZaE 8 E C R J S M h.limit P n I B j D;exact Zbj 24 m C E N P J S M B D A j
  exact Zbj 24 m C E N P J S M B D A j;exact Zbj 24 m C E N P J S M B D A j;exact ZcL 2 hz.hw C E N P J S M B D A j;exact ZcL 2 hz.hw C E N P J S M B D A j
  have tf:4*(k-r+w)<= -128:=(by omega);obtain G|G:=ubS h.q.hp (by decide) (15);exact Zai 1 A tf o n G;obtain F|F:=ubV hb0 (by decide) (-2);exact ZcL 1 J C S M F B s o d n I D;exact Zbj 22 g h.so C S F s d G n M B D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 I O hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,U,V,N,M,R,W,S,f,P,Q,n,J,m⟩:=h.basics
  have D:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,A⟩|⟨B,A⟩:=cost
  obtain K|K:=hf;obtain C|C:=more (by omega);exact Zbg 3 h.so A C h.pay.pole.1 F R h.q.hv.1 P Q K E h.b0 J D I;exact Zif 23 B A C h.so N F M O E h.b0 J D I;obtain C|C:=more (by omega);exact Zbg 4 h.so A B C h.pay.pole.1 F R h.q.hv.1 E h.b0 P Q J D I;exact Zif 23 B A C h.so N F M O E h.b0 J D I;exact Zif 20 B h.so A N F M O h.b0 J D E gr I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev P W hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,o,V,S,x,Q,d,U,g,j,m,ay,f,rb⟩:=h.basics
  have A:=h.q.he.1
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have I:=h.q.hc
  have J:=h.bi
  have n:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step P
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,K⟩|⟨E,K,O,N⟩|⟨E,K,O,N⟩|⟨E,K,O⟩:=eqn;obtain D|D:=nu;exact ZpL 9 D hk hs J K B hL E Q n I C j m P A;exact Zll 22 J K S hL I V hk hs W D E A C P;obtain D|D:=nu;exact ZpL 10 D hk hs J N B K E Q n I C j m P A;exact Zll 23 J N S K I V hk hs W D E A C P;obtain D|D:=nu;exact ZpL 11 D hk hs J N B K E Q n I C j m P A;exact Zll 24 J N S K I V hk hs W D E A C P;obtain D|D:=nu;exact Zbg 6 h.q.hs lmu D Q U hk hs rv J O B F I A C
  exact Zif 24 h.q.hs hk hs U rv O J B E I C F A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact Zbg 5 h.q.hs y lmu E hk hs rv Q J B f C o F A;obtain D|⟨D,s⟩:=uca nuq;exact Zll 19 J y S lmu f hk hs E D F V W A C;obtain R|R:=ubS h.modT (by decide) (89);exact Zll 18 h.q.hs y E hk hs U rv J B D f F C A;exact Zll 17 h.q.hs y R E U hk hs rv J D f F C A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have D:=h.q.hi
  have E:=h.q.hc
  have F:=h.q.hv.1
  have K:=h.pay.pole.1
  have O:=h.q.hL
  have R:=h.b0
  have S:=high.w2
  have U:=h.so
  have V:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩:=h.bucket g
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,J,M,n⟩|⟨C,J,M⟩|⟨C,J,M⟩|⟨C,J⟩|⟨C,J,M,n⟩|⟨C,J,M⟩|⟨C,J,M,_⟩|⟨C,J⟩:=one;exact Zaa 8 F h.q.ha C A U h.q.hv.2 hw R g;exact Zaa 15 F h.q.ha C A U h.q.hv.2 hw R g;exact Zll 7 A m U C hw M K J E s R g un F;exact Zll 8 U C A la s J K O D F E g R B;obtain N|⟨N,YA⟩:=h.cash67;exact Zbg 1 C U A n J F x N E D R g yn ya B;obtain Q|⟨Q,W,o,l,YC⟩:=h.uCases;obtain P|P:=ubS h.q.hp (by decide) (51);exact Zbg 2 C la m A P n N J E yn ya Q F R g
  exact Zif 18 C U n N J R E m I Q P B D;exact Zll 3 C U A n J N E D R g uv F o B;obtain N|N:=ubS h.q.hp (by decide) (44);exact Zll 5 C la m A N M K O E s un F R g;obtain Q|Q:=step53 k (83);obtain P|⟨P,YF⟩:=h.cash67;exact Zif 19 C U N m M O x P E I R Q F;exact Zll 4 C s A U m N M O P E I R Q F;obtain P|P:=ubS h.q.hp (by decide) (45);obtain YB|⟨YB,YE⟩:=h.cash67;exact Zif 21 B C N m V M O x YB E I Q D;exact Zll 10 U s A C N m M R YB O I E Q D;exact Zif 22 B C P m V M x O E um I Q D
  obtain N|⟨N,YA⟩:=h.cash67;obtain ⟨Q,W⟩|⟨Q,W,o,l⟩|⟨Q,W,o,l⟩|⟨Q,W,o,l,YC⟩|⟨Q,W,o,l,YC⟩:=h.ubv high;exact yk 8 N Q;obtain P|P:=ubS h.q.hp (by decide) (42);exact Zbg 8 V M J x C N E S A yn ya P h.q.he.2 g F;exact Zll 14 B A C W P m V M J x N E I D;obtain P|P:=ubS h.q.hp (by decide) (190);exact Zll 15 high.w5 d C A S W V M J x N E I D;exact ZaB 8 h.q.he.2 C U W P hw R F;exact Zll 16 W C A d V M J E x N m B D I;exact Zll 16 W C A d V M J E x N m B D I;obtain Q|⟨Q,W,o,l,YC⟩:=h.uCases
  obtain P|P:=ubS h.q.hp (by decide) (42);exact Zbg 7 V M J N C S A d P h.q.he.2 E g Q yn ya;exact Zll 21 V M N J C E A d P m B Q I D;exact Zll 20 V M J N C E A d o D B I uv Q;obtain ⟨N,YA⟩|N:=se I C;simp only at YA;exact Zll 25 S x s C A d V YA O E m B D I;exact Zll 26 S x s N A d V J O E m B D I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain f|⟨f,YD⟩|f:=hb2 I;exact Zll 12 U f A la s y K O D F j R I B;exact Zll 9 U f A la s y K YD D F j R I B;exact Zll 27 S x s f A d V y O j m B I D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain f|⟨f,YD,YG⟩|f:=hb3 I;exact Zll 13 U f A la s y K O D F cm R I B;exact Zll 6 f U S d s y K YD R cm I D un B;exact ZrQ 0 S x s f A d V y O cm m B I D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zll 11 U s la A S y O K I j D F R B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBO (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):qM3 z:=by
 have h:=pay ⟨51356130,50936406,-48536977,18128879,21907239,-40035978,-7052557,0,9764742,73718396,0,990311,-15875314,0,1152110,0,375566⟩ ⟨by decide,by decide,by decide,qmW⟩
 dsimp only [qM3,holds,coords,qLP,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zW2:Rules53 .a 64 ⟨26533635,20274335,-15252106,6701819,9724155,-16425834,-1075039,0,3553362,10,403131,1289857,-8537338,1442438,652170,989219,197407⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.q.hL
  have E:=h.q.hX
  have I:=h.q.hr
  have J:=h.bi
  have M:=h.cz
  have N:=h.limit
  have P:=h.q.hv.2
  have Q:=h.pay.pos
  have R:=h.q.hi
  have f:=h.q.he.2
  have YA:=h.so
  have YM:=h.pay.pole.1
  have YN:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,g,S,kz,YO,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨F,G,W,s⟩|⟨F,G,W,s,YC⟩|⟨F,G⟩|⟨F,G,W⟩|⟨F,G⟩|⟨F,G,W⟩|⟨F,G,W⟩|⟨F,G⟩:=cost
  obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain O|⟨O,n⟩:=h.neg hz;obtain U|⟨U,YD⟩:=h.cash67;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨V,l⟩|⟨V,l⟩|⟨V,l,YG,YK⟩|⟨V,l,YG,YK⟩|⟨V,l,YG,YK⟩|⟨V,l,YG,YK⟩|⟨V,l,YG,YK⟩:=h.ucJ;exact yk 8 U V;obtain YF|YF:=step53 i (0);exact Zlm 11 YA F S g s Q G W M j B J YN un A;exact Zlm 6 F YA s Q G W M B J j U d A I YF;exact Zgd 4 YG F l s Q G W d f M B j U J K ay R;exact Zgd 4 YG F l s Q G W d f M B j U J K ay R
  exact Zgd 4 YG F l s Q G W d f M B j U J K ay R;exact Zgd 5 YG YK F l d f s G W M B j U J K ay R;exact Zgd 6 YG YK F l d f s G W M B j U J K ay R;exact Zgd 15 N K ya F S ue s A Q G W M j B J R un;exact Zlm 13 ue S F kz s A Q G W M U B J R;exact Zlm 21 n g F ue s Q G W M YM B J O R un;exact Zgd 1 F YA s Q G W M j B J N um m ya d f R;obtain ⟨m,YB⟩|⟨m,YB⟩|⟨m,YB,YI,YL⟩|⟨m,YB,YI,YL⟩|⟨m,YB,YI,YL⟩|⟨m,YB,YI,YL⟩|⟨m,YB,YI,YL⟩:=h.ucJ;exact Zlm 12 YA un F S ue YC A Q G W s m B J R;obtain O|⟨O,n⟩|O:=h.noGPay
  exact Zlm 20 kz F S ue YC A Q G W j s B J R un;exact yk 8 m O;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zlm 20 kz F S ue YC A Q G W j s B J R un;exact Zgd 16 N U ya F S ue YC A Q G W j s B J R un;exact ZdO 16 F YB YI S YC A Q G W s B j m J f R;exact ZdO 16 F YB YI S YC A Q G W s B j m J f R;exact ZdO 16 F YB YI S YC A Q G W s B j m J f R;exact Zaz 13 R YI YL YB F S J YC G W s B f j m A;exact ZdO 25 YA YI YL YB F S d J YC G W s B j m A;obtain m|⟨m,YB⟩|m:=h.noGPay
  exact ZdJ 5 az m F S G Q D E M j B J um d C A;obtain O|⟨O,n⟩:=h.cash67;exact yk 6 m O;exact Zgd 12 n h.pay.floor G D F S ur av E yn ya M B J R C A;obtain ⟨O,n⟩|⟨O,n⟩|⟨O,n,YE,x⟩|⟨O,n,YE,x⟩|⟨O,n,YE,x⟩|⟨O,n,YE,x⟩|⟨O,n,YE,x⟩:=h.ucJ;obtain U|⟨U,YD⟩:=h.cash67;exact yk 6 O U;exact Zgd 14 az YD m F S ur J yn ya G D E M B un C A;exact ZdO 21 F m n J N d g A G D E M j B un f;obtain U|U|U|U|⟨U,YD⟩|U|U|U:=h.ucM;exact yk 8 O U;exact gk 0 n U;exact Zaz 18 R x F J S G D E M U B j O C I A
  obtain K|K:=ubS h.q.hp (by decide) (5);obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (10);exact Zaz 26 G U D E N F S I J P M B j O C A;exact Zgd 10 G U F S N V ya D E M B J d j O C A;exact Zaz 21 G h.pay.floor az D E M B F S K C j O J P A;exact Zaz 1 U YD F S d N J G D E M B j O A I;exact ZdO 22 d U F YE J S hz.hw G D E I M B C j O;exact ZdO 23 d U N F S hz.hw J G D E M B A j O I;exact ZdO 24 d U N F J S hz.hw G D E M B A j O I;obtain U|U|U|⟨U,YD⟩|U|U|U:=h.zero67;exact yk 8 O U;exact gk 0 n U
  obtain K|K|K|K|⟨K,o⟩|K|K|K:=h.ucM;exact yk 8 O K;exact gk 0 n K;exact Zaz 16 R U F J S G D E M K B j O I C A;exact Zaz 26 G K D E N F S I J P M B j O C A;exact Zaz 1 K o F S d N J G D E M B j O A I;exact ZdJ 19 x K YE J F S G D E C M j O B I A;exact Zaz 4 K G D E M N F J S d B C j O I A;exact Zaz 10 K G D E N M F J S d B j O C I A;obtain K|K|K|K|⟨K,o⟩|K|K|K:=h.ucM;exact yk 8 O K;exact gk 0 n K;exact Zaz 14 R YD F S hz.hw J G D E M K B j O A I;exact Zaz 25 G K D E N F S I M J d B j O C A
  exact Zaz 2 K o J N F S G D g j O E M B A I;exact Zaz 3 U K YE J F S G D E M j O B C I A;exact Zaz 5 K G D E N F J S P M B C j O I A;exact Zaz 8 K G D E N F J S P M B C j O I A;exact Zaz 19 R x U F J S G D E C M B j O A I;obtain K|K|K|K|⟨K,o⟩|K|K|K:=h.ucM;exact yk 8 O K;exact gk 0 n K;exact ZdJ 20 x U F J S G D E C M K B j O A I;exact Zaz 25 G K D E N F S I M J d B j O C A;exact Zaz 2 K o J N F S G D g j O E M B A I;exact ZdJ 19 x K YE J F S G D E C M j O B I A;exact Zaz 5 K G D E N F J S P M B C j O I A
  exact Zaz 10 K G D E N M F J S d B j O C I A;obtain K|K|K|K|⟨K,o⟩|K|K|K:=h.ucM;exact yk 8 O K;exact gk 0 n K;exact Zaz 12 U x F J S G D E C M K B j O A I;exact Zaz 25 G K D E N F S I M J d B j O C A;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zgd 8 R o F J S G D E C M V ay B j O A I;exact Zgd 7 o K F J S N g G D E M j V ya B A un;exact ZdJ 19 x K YE J F S G D E C M j O B I A;exact Zaz 4 K G D E M N F J S d B C j O I A;exact Zaz 10 K G D E N M F J S d B j O C I A
  obtain U|U|U|⟨U,YD⟩|U|U|U:=h.zero67;exact yk 8 O U;exact gk 0 n U;exact ZdJ 2 G x F YE J S d C D E I M B j O A;exact Zaz 17 R x U F J S G D E M g j O B I A;exact ZdJ 2 G x F YE J S d C D E I M B j O A;exact ZdJ 12 x U G D E M F J S d j O B C I A;exact ZdJ 13 x U G D E M J F S P j O B C I A;obtain U|⟨U,YD⟩:=h.neg hz;obtain K|K|K|⟨K,o⟩|K|K|K:=h.zero67;exact yk 8 O K;exact gk 0 n K;obtain V|V|V|V|⟨V,l⟩|V|V|V:=h.ucM;exact yk 8 O V;exact gk 0 n V;exact Zaz 16 R K F J S G D E M V B j O I C A
  exact Zaz 26 G V D E N F S I J P M B j O C A;exact Zaz 22 G l D E F S C N J P M B j O I A;exact ZdJ 7 x V G D E F J S P M j O B C I A;exact Zaz 4 V G D E M N F J S d B C j O I A;exact Zaz 10 V G D E N M F J S d B j O C I A;obtain V|V|V|V|⟨V,l⟩|V|V|V:=h.ucM;exact yk 8 O V;exact gk 0 n V;exact Zaz 15 R o F J S G D E C M V B j O A I;exact Zaz 26 G V D E N F S I J P M B j O C A;exact Zaz 22 G l D E F S C N J P M B j O I A;exact ZdJ 8 x V G D E M F J S d j O B C I A;exact Zaz 5 V G D E N F J S P M B C j O I A
  exact Zaz 9 V G D E N F J S P M j B g un C A;exact ZdJ 9 x K G D E F J S P M j O B C I A;obtain V|V|V|V|⟨V,l⟩|V|V|V:=h.ucM;exact yk 8 O V;exact gk 0 n V;exact ZdJ 10 x K F J S G D E C M V B j O A I;exact Zaz 25 G V D E N F S I M J d B j O C A;exact Zaz 22 G l D E F S C N J P M B j O I A;exact ZdJ 7 x V G D E F J S P M j O B C I A;exact Zaz 4 V G D E M N F J S d B C j O I A;exact Zaz 9 V G D E N F J S P M j B g un C A;obtain V|V|V|V|⟨V,l⟩|V|V|V:=h.ucM;exact yk 8 O V;exact gk 0 n V
  exact ZdJ 11 x K F S hz.hw J G D E M V B j O A I;exact Zaz 25 G V D E N F S I M J d B j O C A;exact Zaz 24 G l D E N F J S P M j B g un C A;exact ZdJ 6 x V G D E F J S P M j B g un C A;exact Zaz 6 V G D E N F J S P M j B g un C A;exact Zaz 9 V G D E N F J S P M j B g un C A;obtain K|K|K|⟨K,o⟩|K|K|K:=h.zero67;exact yk 8 O K;exact gk 0 n K;exact ZdJ 0 G K D E M N j B g C F J I un R U;exact Zaz 27 G o D E N F J g ue R M j B C U un;exact Zgd 11 G K D E g C M j B F I J yn ya R un U
  exact Zaz 7 K G D E M N j g ue B F J R I un U;exact Zaz 11 K G D E N M j B g A F I J R un U;obtain U|U|U|⟨U,YD⟩|U|U|U:=h.zero67;exact yk 8 O U;exact gk 0 n U;obtain K|K|K|K|⟨K,o⟩|K|K|K:=h.ucM;exact yk 8 O K;exact gk 0 n K;exact Zaz 16 R U F J S G D E M K B j O I C A;exact Zaz 26 G K D E N F S I J P M B j O C A;exact Zaz 22 G o D E F S C N J P M B j O I A;exact ZdJ 14 x K G D E M J F S d j O B I C A;exact Zaz 5 K G D E N F J S P M B C j O I A;exact Zaz 8 K G D E N F J S P M B C j O I A
  obtain K|K|K|K|⟨K,o⟩|K|K|K:=h.ucM;exact yk 8 O K;exact gk 0 n K;exact Zaz 15 R YD F J S G D E C M K B j O A I;exact Zaz 26 G K D E N F S I J P M B j O C A;exact Zaz 22 G o D E F S C N J P M B j O I A;exact ZdJ 15 x K G D E M J F S P j O B C I A;exact Zaz 5 K G D E N F J S P M B C j O I A;exact Zaz 10 K G D E N M F J S d B j O C I A;exact ZdJ 16 x U G D E M J F S P j O B C I A;obtain K|K|K|K|⟨K,o⟩|K|K|K:=h.ucM;exact yk 8 O K;exact gk 0 n K;exact ZdJ 17 x U F J S G D E C M K B j O A I
  exact Zaz 26 G K D E N F S I J P M B j O C A;exact Zaz 22 G o D E F S C N J P M B j O I A;exact ZdJ 15 x K G D E M J F S P j O B C I A;exact Zaz 5 K G D E N F J S P M B C j O I A;exact Zaz 10 K G D E N M F J S d B j O C I A;obtain K|K|K|K|⟨K,o⟩|K|K|K:=h.ucM;exact yk 8 O K;exact gk 0 n K;exact ZdJ 18 x U F J S G D E C M K B j O A I;exact Zaz 26 G K D E N F S I J P M B j O C A;exact Zaz 23 G o D E M N F J S d B C j O I A;exact ZdJ 15 x K G D E M J F S P j O B C I A;exact Zaz 5 K G D E N F J S P M B C j O I A
  exact Zaz 8 K G D E N F J S P M B C j O I A;obtain m|⟨m,YB⟩|m:=h.noGPay;exact ZdJ 4 az m F S W Q D E j G B J um d C A;exact ZdO 27 YB W h.pay.floor D av E G B g F S I J d C A;exact Zaz 20 W m D E F S g av j YM G B J d C A;obtain m|⟨m,YB⟩|m:=h.noGPay;exact Zaq 8 C F m az YA hz.hw YN P A;exact ZdO 26 YB G h.pay.floor D av E M B g F S I J d C A;exact Zaz 0 S m F hz.hw g J d G D E av j YM M B A;obtain m|m:=ubS h.q.hp (by decide) (7);exact Zad 8 A F YO d m;obtain O|⟨O,n⟩:=h.cash67
  obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (16);obtain ⟨K,o⟩|⟨K,o⟩|⟨K,o,YH,YJ⟩|⟨K,o,YH,YJ⟩|⟨K,o,YH,YJ⟩|⟨K,o,YH,YJ⟩|⟨K,o,YH,YJ⟩:=h.ucJ;exact yk 8 O K;obtain V|⟨V,l⟩:=h.neg hz;obtain YF|YF:=step53 k (0);exact Zlm 18 W Q D G m F YA YN M B R j O A YF;exact Zlm 17 W Q D G d f M B F j O J V YF R;exact Zlm 9 F l d m W Q D G M B j O J V R;exact ZdO 17 F YH o YA W Q D G M B J j O d f R;exact ZdO 20 F YJ YH o YA W D G M B J d j O R f;exact ZdO 17 F YH o YA W Q D G M B J j O d f R
  exact ZdO 18 F YJ YH o YA W A D G M B J R j O f;exact ZdO 19 F YJ YH o YA W D G J M B R A j O f;obtain K|K:=step53 i (0);obtain V|V:=step53 k (0);exact Zae 7 A F YA N U ya YN K V;exact Zgd 9 W h.pay.floor U ya D F G M B m d kz j O J YN V;exact Zlm 8 F YA W m d A Q D G M B J j O K;obtain U|⟨U,YD,YQ,YS,YR⟩:=h.uCases;obtain K|K:=ubS h.modT (by decide) (0);exact Zac 2 O K U;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain YF|YF:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Zgd 2 F YA d m az YF ay W Q D G M K B J U R;obtain YP|YP:=step53 k (0);exact Zlm 19 W Q D G m F YA YN M K B R U A YP;exact Zgd 13 n Q W D G M YF ya F m d kz B J U YP R;exact Zgd 3 F n YA Q W D G M V ya B m f YN U R A;obtain K|K:=ubS h.modT (by decide) (2);exact ZdJ 1 W n K D G F m M YQ B J uk R f uv U;exact Zlm 16 W Q F D G M K B m f J uk R uv U;obtain m|m:=ubS h.q.hp (by decide) (7);exact Zad 8 A F YO d m;obtain O|⟨O,n⟩:=h.cash67;obtain U|U:=step53 k (0)
  exact Zlm 15 W Q D E m F YA YN G B R j O A U;exact Zlm 14 W Q F D E G B m d kz j O U J R;obtain U|⟨U,YD,YQ,YS,YR⟩:=h.uCases;obtain K|K:=ubS h.modT (by decide) (0);exact Zac 2 O K U;exact Zlm 7 F YA W d m f Q D E G K B J U R;exact ZdJ 3 n Q W D E F G YQ B m J f uk R uv U;exact Zlm 10 G Q D E M j F uk YO kz B d f J R
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 U d hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,o,f,n,W,s,g,l,j,m,ay,V,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hX
  have N:=h.q.hv.1
  have O:=h.cz
  have P:=h.bi
  have Q:=h.so
  have R:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨I,D⟩|⟨I,D,M⟩|⟨I,D,M⟩|⟨I,D⟩:=ucN cost hp
  obtain J|J:=hf;obtain K|K:=ubV hb0 (by decide) (-55);exact ZnN 15 lf h.pay.floor W D R F K s h.q.hK J P h.q.hv.2 E O V U A;exact Zsu 4 D C R F Q O B P s J E V n x A U;exact Zsv 4 I Q J D C R F P O B W j m V N U A E;obtain J|J:=hf;exact Zsu 5 I Q M C R F O f n o P J E V A U;obtain K|K:=ubS h.q.hp (by decide) (34);exact Zar 26 A D Q h.b0 J K h.q.hv.2 h.q.ha N U;exact ZnN 26 D Q J V M R C W f F N B O P K A E;obtain J|J:=hf;exact Zrb 25 I Q M C F D O f n o P J E V A U
  obtain K|⟨K,S⟩|⟨K,S⟩|⟨K,S⟩:=h.bucket U;exact Zgf 22 I Q W J f B M C F D O h.q.hc P her K A E;exact Zgg 15 I Q J M C F D P O B W j m S N K A E;exact Zgg 17 I Q J M C F D P O B W j m V N K A E;exact Zgg 16 I Q J M C F D P O B W j m S N K A E;exact ZnN 21 D h.pay.floor W R F O f V I gr hw her P n d A E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev l ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,d,av,uk,ur,g,yn,s,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.q.hi
  have D:=h.q.hc
  have E:=h.pay.pole.1
  have I:=h.cz
  have J:=h.bi
  have O:=h.so
  have Q:=h.q.hv.1
  have YA:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step l
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨N,P⟩|⟨N,P,R,o⟩|⟨N,P,R,o⟩|⟨N,P,R⟩:=eqn;obtain K|K:=nu;exact Zpt 15 K hk O P A hL hX J I E N D av yn s Q l B C;exact ZnN 1 hk O P A hL hX I m d um D J K C N B l;obtain K|K:=nu;exact Zpt 16 K hk O o A P R J I E N D av yn s Q l B C;obtain U|U:=ubS h.q.hp (by decide) (31);exact ZnN 2 hk O o A P R I m D J um ie K N U B l;exact Zsu 1 hk O o A P R I m d um D J U B C F;obtain K|K:=nu;exact Zpt 17 K hk O o A P R J I E N D av yn s Q l B C
  exact ZnN 3 hk O o A P R I m d um D J K C N B l;obtain K|K:=nu;exact Zpt 12 hk lmu xmu K O R A g J I E D av Q yn s l C B;obtain U|⟨U,YM⟩:=uca nuq;exact ZnN 4 hk O R A N P I m d um D J K C U B F;obtain V|V:=step53 e (0);obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zsu 6 R A hs N E P I D ur h.q.hr h.q.hK J F ie C V;exact Zsv 2 m uk O hs R A N P I D J YA W s ie F C V;obtain W|W:=step53 k (4);obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  obtain f|f:=step53 k (0);obtain S|⟨S,x⟩:=h.cash67;exact Zsu 7 R A N P I O hk re V D h.b0 m S F Q f;exact Zsu 8 J O uk R A N P hk re B I S D Q F f;obtain S|⟨S,x,YE,YD,YC,YB⟩:=h.vCases;exact Zsu 3 hk g R A N P I E D B J f C F S;exact Zsu 2 hk O R A N P I E D J B C rv F YB S;obtain f|⟨f,YF⟩:=h.cash67;obtain S|⟨S,x,YE,YD,YC,YB⟩:=h.vCases;exact Zgg 20 hk O R A N P I D J m f YA j s S B C F;exact Zac 6 s j x;obtain S|⟨S,x,YE,YD,YC⟩:=h.uCases;exact Zsv 5 YF O hk R A N I P f J D YA j s C F S B
  exact Zsv 6 YF A R N P I j s D hk ur J uk C B d F S;exact ZnN 17 g h.pay.floor av m d hk rv R N P I D J h.b0 B F W
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain N|N:=nu;exact Zpt 14 N hk O y A lmu xmu hX J I E av yn s cm Q F B C;obtain K|⟨K,n⟩:=uca nuq;exact Zgf 27 hk O y A lmu xmu I m d um J N C cm K F B;obtain U|U:=step53 k (0);obtain V|⟨V,YL⟩:=h.cash67;exact ZnN 18 g O hk re y A xmu K h.b0 I n m V cm F Q U;exact ZnO 3 J O g y A xmu K hk re B I n V cm F Q U;obtain V|V:=step53 k (3);obtain W|⟨W,YK,YJ,YI,YH,YG⟩:=h.vCases;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  exact ZnN 10 y A xmu K I m hk n g un cm F B J U C W;exact Zpt 13 y A xmu K I m hk g YA j s n cm F J U B C W;exact ZnN 0 hk O y A xmu K I E n J cm F B C rv YG W;exact Zgg 26 g h.pay.floor av m d hk rv y xmu K I n cm F J C B V
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.2
  have C:=h.q.hv.1
  have D:=h.pay.pos
  have E:=h.q.hc
  have J:=h.q.hX
  have M:=h.q.hv.2
  have N:=h.cz
  have P:=h.q.hi
  have S:=h.q.hL
  have U:=h.bi
  have j:=h.b0
  have m:=h.pay.pole.1
  have n:=h.so
  have o:=high.w2
  have YD:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YH⟩|⟨I,YH⟩|⟨I,YH⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,K,R,YA⟩|⟨F,K,R⟩|⟨F,K,R⟩|⟨F,K⟩|⟨F,K,R,YA⟩|⟨F,K,R⟩|⟨F,K,R,_⟩|⟨F,K⟩:=one;exact Zaa 7 C YD F A n M hw j hg;exact Zaa 14 C YD F A n M hw j hg;exact ZnN 13 n s av la F A hw R D J K N E j hg B C;obtain Q|Q:=ubS h.q.hp (by decide) (28);exact Zsv 1 K S D J m N la F av A yn ya E j Q B C hg;obtain O|⟨O,d⟩:=h.cash67;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zrb 26 F n K D S J uv s O N E U Q B P I
  exact Zgg 24 n F K D S J N A I E U V ya s O Q B P;obtain V|⟨V,YF,YL,YI,YU⟩:=h.uCases;exact ZnO 1 d A n F K D S J O N E Q B U I V P;obtain f|f:=ubS h.q.hp (by decide) (29);exact ZnN 25 K D S J N O E n j F uv C A hg YL f B;exact Zgf 23 F d A n D K S J f B j N E uv P I C;obtain Q|Q:=ubS h.q.hp (by decide) (25);exact Zsv 3 YA D K m R N la F av A yn ya E j Q B C hg;obtain ⟨O,d⟩|O|⟨O,d,YG,YB⟩|⟨O,d,YG,YB⟩:=h.ueM high;exact Zgf 24 F n av A YA D K C N R O E U I Q B P
  exact ZnN 16 av F uv ie A Q YA D K R N m E U O P I;exact ZnN 11 n F YA D K R N A I E U s O d Q B P;exact ZnN 5 A h.pay.floor YG F n YA K R P N E s O j C hg B;obtain Q|Q:=ubS h.q.hp (by decide) (22);obtain O|⟨O,d⟩:=h.cash67;obtain V|V:=ubS h.q.hp (by decide) (21);exact Zah 23 B F n j A V M YD C hg;obtain f|f:=step53 i (0);exact Zgf 26 F la A R C D S I K N E s O V B U j;exact Zrb 27 F n R D S K N E U s O V B M I f;obtain V|V:=ubS h.q.hp (by decide) (21);exact Zah 23 B F n j A V M YD C hg
  exact Zgf 25 F av la A R S D K O N Q E P j C hg B;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zgg 25 av F uv ie A Q R D S K N m E U O ay P I;exact Zsu 0 F n R D S K N s uv um E U Q B P I;obtain ⟨Q,W⟩|⟨Q,W,l,g⟩|⟨Q,W,l,g⟩|⟨Q,W,l,g,YM⟩|⟨Q,W,l,g,YM⟩:=h.ubv high;obtain O|O:=ubS h.q.hp (by decide) (21);obtain V|⟨V,YF⟩:=h.cash67;exact yk 6 Q V;exact ZnO 2 YF h.pay.floor R K J N av o F A lm O E U P B I;obtain V|⟨V,YF⟩:=h.cash67;exact yk 6 Q V
  exact ZnO 6 o YF h.pay.floor A uv ie F high.w5 O R K J N E U P I;obtain O|O:=ubS h.q.hp (by decide) (20);exact Zaj 6 B lm O M C YD hg;obtain V|V:=step53 i (0);obtain f|f:=step53 p (194);obtain x|x:=ubS h.q.hp (by decide) (21);exact Zaq 22 C g f F l x YD V;exact ZnN 19 W l g F A ie x R J K N E s Q U j I;exact Zgg 22 A F l B R K f J s av yn ya N E U j I un;obtain f|f:=step53 p (158);exact ZnN 8 A g F W R J K N E s Q U f B M C I;obtain x|x:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Zsv 0 R f J K N F E s Q A O ie M U x ay I V;exact Zgg 21 A F W R K f J N E s Q U x ya I M B V;obtain O|O:=ubS h.q.hp (by decide) (21);obtain V|V:=ubS h.q.hp (by decide) (20);exact Zaj 25 B M W lm V YD hg;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain x|x:=step53 i (0);obtain YE|YE:=step53 k (53);exact Zae 4 A o O W lm F I x YE;exact ZnN 22 R g J K N s E av A F U j O B un hg YE;exact gk 9 B W M x;exact ZaB 26 B M W lm O f ya hg
  obtain ⟨V,YF⟩|V|⟨V,YF,YL,YI⟩|⟨V,YF,YL,YI⟩:=h.ueM high;exact yk 8 Q V;exact ZaC 24 P o W l A O I V;exact ZnN 20 W YL YI F A ie O R J K N E s Q U P I;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zgg 27 W YI F ie A O R J K N E s Q U f ay P I;obtain x|x:=step53 i (0);obtain YE|YE:=step53 k (53);exact Zay 5 ya o f lm W high.w5 F I x YE;obtain YN|⟨YN,YO,YT,YS,YR,YQ⟩:=h.vCases;exact Zgg 18 F YI A R f ya J K N E I s Q B U j YE YN;exact Zac 6 ya f YO;exact gk 9 B W M x
  exact ZnN 27 W g F A lm R K J N E s Q U ie M C I;exact ZnN 27 W g F A lm R K J N E s Q U ie M C I;obtain ⟨Q,W⟩|Q:=se I F;simp only at W;obtain ⟨O,d⟩|⟨O,d,YG,YB⟩|⟨O,d,YG,YB⟩|⟨O,d,YG,YB,YP⟩|⟨O,d,YG,YB,YP⟩:=h.ubv high;exact Zsv 7 o d h.pay.floor av F M U lm A K S yn ya J N E B I;exact ZnN 9 A YB F YG o K S J U M N E s O B C I;exact ZnO 7 o YB A F high.w5 K S J U M uv N s O E B I;exact ZnO 0 d YB F A lm K S J N E s O U ie M C I;exact ZnO 0 d YB F A lm K S J N E s O U ie M C I
  exact ZnO 4 o h.pay.floor s av Q A lm K S J N E U ie C B I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZnN 23 y la j D A lm av s S J C m N YH I B P
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YC|⟨YC,YK,YJ⟩|YC:=hb3 I;exact ZnN 14 n YC la A s av y D S J N j C cm B P I;obtain ⟨Q,W⟩|⟨Q,W,l,g⟩|⟨Q,W,l,g⟩|⟨Q,W,l,g,YM⟩|⟨Q,W,l,g,YM⟩:=h.ubv high;exact ZnN 12 n av la YC A lm U y D YK N YJ Q cm I B P;exact Zgg 23 A YC l B y D YK s av yn ya YJ N U P cm I un;exact Zgg 19 YC la A y D YK N YJ yn ya s Q C j cm B P I;exact ZnN 6 A n YC W lm y D YK YJ N cm s Q ie M I C;exact ZnN 7 A n YC W lm y D YK YJ N cm s Q ie B I C
  exact ZnO 5 o h.pay.floor s av YC A lm y S J N cm U ie C I B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZnN 24 y la j D A lm av s S J C m I N YH B P
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xNP (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):xDC z:=by
 have h:=pay ⟨26533635,20274335,-15252106,6701819,9724155,-16425834,-1075039,0,3553362,10,403131,1289857,-8537338,1442438,652170,989219,197407⟩ ⟨by decide,by decide,by decide,zW2⟩
 dsimp only [xDC,holds,coords,xu6,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qnA:JRulesB72 .z .psi 2048 ⟨3312928692,4000000500,-3999999980,1065478609,4000000070,-3999999975,609410138,0,2621768966,4000000010,143733666,2304705073,-3749039123,116656096,535755007,118020124,20049870⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.q.hv.1
  have F:=h.pay.pos
  have G:=h.q.hv.2
  have I:=h.b0
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.q.hX
  have N:=h.q.hi
  have O:=h.q.he.2
  have S:=h.pay.pole.1
  have l:=h.limit
  have YE:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,R,d,kz,YB,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,E,Q,P⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩:=cost
  obtain ⟨s,f,YD,YF⟩|⟨s,f,YD,YF,YH⟩:=uqn (mix) C (by omega);obtain W|W:=ubS h.q.hp (by omega) (1);obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by omega) (2);obtain ⟨U,V⟩|⟨U,V⟩|⟨U,V,m,YA⟩|⟨U,V,m,YA⟩|⟨U,V,m,YA⟩|⟨U,V,m,YA⟩|⟨U,V,m,YA⟩:=h.ucJ;exact Zmx 19 h.q.hs C P K F Q R ur re h.q.hr I E B N U A;exact Zmx 18 h.q.hs C YB R P K F Q I E B N j A D un;exact ZeO 21 C U V m d j P K Q F x O E I A B N;exact ZeO 21 C U V m d j P K Q F x O E I A B N;exact ZeO 21 C U V m d j P K Q F x O E I A B N
  exact ZqJ 1 U m YA V C d j P K Q x O E I D A B;exact ZqJ 2 U m YA j V C d x P F K Q E I D A B;exact ZgS 0 R j P K Q F C d x O E I A B l N o ya;exact Zmx 17 h.so C P K F Q uv j E W YE I B N S A;exact ZeO 25 ur YB uk R re P Q YF lev D F E I A B N S;obtain ⟨s,f⟩|⟨s,f,YD⟩:=uhz (mix) C (by omega);obtain W|⟨W,YG⟩|W:=h.noGPay;exact Zan 27 lev YE W az C h.so hz.hw I G D;exact ZgS 1 YG h.pay.floor E M K J C lev I av R d h.q.hr A B YE G D
  obtain ⟨o,g⟩|⟨o,g⟩|⟨o,g,YC,n⟩|⟨o,g,YC,n⟩|⟨o,g,YC,n⟩|⟨o,g,YC,n⟩|⟨o,g,YC,n⟩:=h.ucJ;exact ZgS 2 g W E M K J av R C lev d h.q.hr I A B YE G D;exact ZfW 27 C W g E M K J I l R x lev A B G j D un;exact ZgS 3 E M K n J C lev l hz.hw R x G D I A B j un;exact ZgS 7 W n C E M J lev K l R h.q.hr I B G j A D un;exact ZgS 4 E M n J C lev K YC hz.hw R x G I A B D j un;exact ZgS 5 W n C E M J lev K I l R x A B G j D un;exact ZgS 6 W n C E M J lev K l R x I A B G j D un;exact ZeO 24 E rb M f J C lev hz.hw R j S I A B x G D
  obtain ⟨s,f⟩:=ugc (mix) C (by omega);exact ZeO 23 E rb M K J C hz.hw R j S I lev A B x G D
  obtain ⟨s,f⟩:=ugT (mix) C (by omega);exact ZeO 22 E rb M K J C hz.hw R j S I lev A B x G D;obtain ⟨s,f,YD⟩|⟨s,f,YD⟩|⟨s,f⟩:=uqo (mix) C (by omega);exact ZeO 26 uk j E K f F J C YB kz lev x O I N A B;exact ZqJ 0 uk j E M f F J C YB kz lev x O I N A B;exact ZeO 27 uk j E M K F J s YB kz x O I N lev A B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 m R hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨re,g,j,O,s,W,x,d,l,n,o,ay,V,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hX
  have E:=h.pay.pole.1
  have I:=h.q.hi
  have J:=h.q.hL
  have N:=h.pay.pos
  have P:=h.cz
  have Q:=h.b0
  have S:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩:=cost
  obtain ⟨F,K⟩|⟨F,K,f⟩:=ulh (ucN mix hp) B (by omega);obtain U|U:=hf;exact Zpq 15 h.pay.floor C lf D J U m lev W P x O E Q A S R h.q.hv.1 h.q.he.2;exact ZjT 23 I W h.q.he.1 O C h.so B U D P N J h.q.hv.1 m lev S Q n o A;exact Zsw 1 h.so j gr lev C F O D J V her R P N S Q A I
  obtain ⟨F,K,f⟩:=uet (ucN mix hp) B (by omega);exact Zsw 0 h.so j B O C D P N R her gr V S J lev Q A I;obtain ⟨F,K,f⟩|⟨F,K⟩:=umh (ucN mix hp) B (by omega);exact Zsw 3 j ef M B O D P R her gr V S N K Q lev A I;exact Zpq 22 M D P h.pay.floor W O E J F V gr hw her lev R h.q.hv.2 Q A I
  obtain ⟨F,K⟩:=uqh (ucN mix hp) B (by omega);exact Zpq 21 M D P h.pay.floor W O E J B V gr hw her R h.q.hv.2 Q lev A I
  obtain ⟨F,K⟩:=uqi (ucN mix hp) B (by omega);exact Zpq 20 C D P h.pay.floor W J Q B V gr hw her R s O E I lev A
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q j hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨g,s,x,O,f,W,o,n,d,U,V,ay,m,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have F:=h.q.he.1
  have I:=h.q.hi
  have J:=h.q.hc
  have K:=h.cz
  have N:=h.b0
  have P:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain D|D:=h.step Q
  specialize eqn D;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 D;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by omega)
  have lh:=(logs rfl D).1 hL;obtain E|E:=nu;exact ZtX 14 I F hk hs E wx1 K B hX N wx0 lh W U V J P C Q lev A;exact Zpq 16 h.so hk wx1 K B hX lh N E j f O C J h.q.he.2 wx0 A Q lev;obtain E|E:=nu;exact ZtX 12 I W F hk hs E O wx3 K B xmu P N wx0 wx1 Q lev J U V A;exact Zpq 17 h.so hk wx3 K B xmu wx1 N E j f O C J h.q.he.2 wx0 Q lev A;obtain E|E:=nu;exact ZtX 13 I W F hk hs E O wx3 xmu lmu wx0 K B P N Q lev J U V A;exact Zpq 18 h.so f j hk O wx3 xmu lmu E wx0 Q lev K B N J h.q.hv.2 I A
  have lz:=(logs rfl D).2 wx0;exact Zsw 2 lev F wx2 wx1 lz D K B hk o O C N rv A J I h.q.hr
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:(-3*H)+3*U67<=yT:=ZtV 1 y um67
  have w71:(-2*H)+2*U67<=yW:=ZtV 2 y2 ur67;obtain S|S:=nu;exact ZtX 11 W hk F y71 xmu lmu S hs O h.q.hK I K B P N U V m D lev A;exact Zpq 19 F y71 xmu lmu S m D lev K hk h.q.hK rv n I B N O C A
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,x,uk,ur,ue,g,l,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=high.eq
  have D:=h.q.hv.1
  have I:=h.q.hX
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.pay.pos
  have N:=h.b0
  have O:=h.pay.pole.1
  have Q:=h.cz
  have R:=h.q.he.1
  have U:=high.w2
  have m:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY E;simp only[Main,ubq,psiSpec] at extra;obtain ⟨B,F,P,YB⟩|⟨B,F,P⟩|⟨B,F,P⟩|⟨B,F⟩|⟨B,F,P,YB⟩|⟨B,F,P⟩|⟨B,F,P,_⟩|⟨B,F⟩:=one
  have lz:=(logs rfl E).1 F
  obtain ⟨j,f,d,YE⟩:=wcn (extra) B (by omega);exact Zan 15 D h.q.ha B C h.so h.q.hv.2 hw N hg lev
  obtain ⟨j,f,d⟩:=wco (extra) B (by omega);exact Zan 16 D h.q.ha B C hg lev h.so h.q.hv.2 hw N
  have lz:=(logs rfl E).1 F
  obtain ⟨j,f,d⟩:=uqj (extra) B (by omega);exact ZjT 21 x s hw la ut B C P I Q M lz J D g l hg lev A N
  obtain ⟨j,f⟩:=uqk (extra) B (by omega);exact ZjT 25 R x s la ut B C F I Q M K hg lev J D g l A N
  have lz:=(logs rfl E).1 F
  obtain ⟨j,f,d,YE⟩:=uql (extra) B (by omega);exact ZjT 22 h.q.hi x R ut h.so B C YB Q M P D lz J N g l hg lev A
  obtain ⟨j,f,d⟩:=uqm (extra) B (by omega);exact ZjT 24 R s lev la B C K hg P Q M F x g l J O A D N
  have lz:=(logs rfl E).1 F
  obtain ⟨j,f,d,_⟩:=uiO (extra) B (by omega);exact ZjT 20 x C ut h.pay.floor B U P I Q N lz g l J E lev A s m D
  obtain ⟨j,f⟩:=ued (extra) B (by omega);obtain ⟨YC,o⟩|YC:=se E B;simp only at o;obtain ⟨W,S⟩|⟨W,S,YA,V⟩|⟨W,S,YA,V⟩|⟨W,S,YA,V,YD⟩|⟨W,S,YA,V,YD⟩:=h.ubv high;exact Zpq 23 U S h.pay.floor x B C lm o I Q K N E lev A J s m D;exact ZjT 19 C W S ut V B YA s o I Q K N E lev J A D g l;exact Zpq 24 U V B C lm x S o I Q ut un K N E lev A J m;exact Zpq 26 W S ut V B C lm o I Q K s m N E lev J A D;exact Zpq 25 W S ut V B C lm o I Q K s h.q.hv.2 N J E lev A D;exact Zpq 14 C h.pay.floor YC U F I Q K N x ut O E lev J A s m D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZjT 27 U la x s lm C y I Q M K R g l N O n E A lev
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZpP 0 U la x s lm C y I Q M K R g l N O cm E A lev
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZjT 26 y I h.so x s C lm R Q M K h.q.hi E N g l O n A lev
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qiG (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 2048 d C E -> 0<=d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jBQ z:=by
 have h:=pay ⟨3312928692,4000000500,-3999999980,1065478609,4000000070,-3999999975,609410138,0,2621768966,4000000010,143733666,2304705073,-3749039123,116656096,535755007,118020124,20049870⟩ (0) (0) ⟨by decide,by decide,by decide,qnA⟩
 dsimp only [jBQ,holds,coords,qwZ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qac:EvenRules53 1024 ⟨500,500,20,45,70,25,-2,0,10,-153750971,0,0,150267,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,O,G,N,M,j,I,D,P,K,L,f,V,R⟩:=h.basics
  have E:=h.q.hv.1
  have F:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,J,C,S,A,W,m⟩:=h.noG hz
  obtain B|B|B:=cost
  exact ZaL 13 h.q.hs A h.q.hc E F D h.q.hr h.q.hi;exact ZaL 9 h.q.hc B D C h.q.hr F E h.q.hi;exact ZaL 5 h.q.hc F E B A I G h.q.hi
 ·intro k r e w a H G c b v i p T u h lev hb0 D O hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨M,A,L,J,I,R,B,K,C,E,F,Q,P,N⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact ZbG 0 h.so h.b0 h.q.hc h.q.hv.1 B C A h.q.hi D h.q.he.2
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨P,L,M,J,I,F,N,K,O,A,B,S,E,Q⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have D:=high.hi
  have R:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨C,la,lb⟩:=h.peak high.toHigh53
  exact Zrk 5 A B la high.eq C F E h.b0 h.q.hv.1 h.q.hi D h.q.he.2
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zDS (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):zOM z:=by
 have h:=pay ⟨500,500,20,45,70,25,-2,0,10,-153750971,0,0,150267,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qac⟩⟩
 dsimp only [zOM,holds,coords,zOk,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zxX:JRulesB72 .d .psi 64 ⟨38943477,6250500,-99999980,24801541,25198574,-49999975,-14141483,0,1502313,93750010,0,10897662,-14460651,308002,1365943,0,435847⟩ 831384 43027:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.q.hv.2
  have F:=h.pay.pole.1
  have G:=h.bi
  have I:=h.cz
  have J:=h.q.hv.1
  have M:=h.q.hL
  have V:=h.so
  have x:=h.q.hr
  have YF:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,o,O,kz,YE,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,dSpec] at jet
  obtain ⟨C,D,YI,K⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  ·have S:0<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨s,Q,YC,R⟩|⟨s,Q,YC,R,l⟩:=uqn (mix) C (by decide)
   ·obtain N|⟨N,m,g,YD,YL,YK⟩:=h.vCases
    ·obtain ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩:=h.ucJ
     ·exact Zci 9 C V O G f o S I K D R B P J j
     ·obtain YG|YG:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain YB|YB:=step53 i (0)
       ·exact Zci 22 h.q.hK C O re S I K R B D n j G N YB
       ·obtain YA|YA:=step53 k (-1)
        ·exact Zci 21 S I K R B D F uk V f E s x J YA
        ·exact Zci 20 S I K R B D C x n j G f E YA YB
      ·obtain YB|YB:=step53 i (0)
       ·exact ZpS 6 h.limit YG ya C O re S I K R B D n j G N YB
       ·obtain YA|YA:=step53 k (-1)
        ·exact Zci 21 S I K R B D F uk V f E s x J YA
        ·exact Zci 20 S I K R B D C x n j G f E YA YB
     ·exact ZcY 2 V W U C O G f S I K R B D N n j
     ·exact ZcY 2 V W U C O G f S I K R B D N n j
     ·exact ZcY 2 V W U C O G f S I K R B D N n j
     ·exact ZcY 2 V W U C O G f S I K R B D N n j
     ·exact ZcY 2 V W U C O G f S I K R B D N n j
    ·obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zci 19 S I K R B D C o G f kz YF F j N
     ·exact Zac 3 ya P m
   ·obtain ⟨N,m⟩|⟨N,m⟩|⟨N,m,g,YD⟩|⟨N,m,g,YD⟩|⟨N,m,g,YD⟩|⟨N,m,g,YD⟩|⟨N,m,g,YD⟩:=h.ucJ
    ·exact Zci 10 C V O G f o S R K D l B N J j
    ·obtain P|P:=step53 i (0)
     ·exact Zci 17 J V o O C S K R l B D n G j P
     ·exact Zci 11 C V S K R l B f J D n j x G P
    ·exact ZcY 3 O C g m V kz f G S R K D l B n j
    ·exact ZcY 1 V C m g O f E G S R K D l B n j
    ·exact ZcY 1 V C m g O f E G S R K D l B n j
    ·exact ZcY 3 O C g m V kz f G S R K D l B n j
    ·exact ZcY 3 O C g m V kz f G S R K D l B n j
  ·have S:-128<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨s,Q⟩|⟨s,Q,YC⟩:=uhz (mix) C (by decide)
   ·obtain N|⟨N,m⟩|N:=h.noGPay
    ·exact ZcY 4 az N C O hz.hw S I D Q B M n F G E J
    ·exact Zci 23 hz.hw C O o f E G S I D Q B M j N
    ·obtain ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩|⟨P,U,W,d⟩:=h.ucJ
     ·exact Zci 23 hz.hw C O o f E G S I D Q B M j P
     ·exact ZcY 0 C U S I D Q B M h.limit o G f YF n uv j
     ·exact Zci 25 hz.hw C O o S I D Q B M n G E J j
     ·exact Zci 12 S I D Q B M C O f G E J x n j
     ·exact Zci 12 S I D Q B M C O f G E J x n j
     ·exact Zci 25 hz.hw C O o S I D Q B M n G E J j
     ·exact Zci 25 hz.hw C O o S I D Q B M n G E J j
   ·exact Zci 24 hz.hw C O o f E G S D Q YC B M F j
  ·have S:-128<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨s,Q⟩:=ugc (mix) C (by decide)
   exact Zci 26 hz.hw C O re f E G S I D Q B M n F
  ·have S:-128<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨s,Q⟩:=ugT (mix) C (by decide)
   exact Zci 18 x C O o S I D Q B M F j G E J
  ·have S:-128<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨s,Q,YC⟩|⟨s,Q,YC⟩|⟨s,Q⟩:=uqo (mix) C (by decide)
   ·exact Zci 14 S I D YC B M C f V YE uk G YF n F
   ·exact Zci 15 S D Q YC B M C f V YE uk G YF n F
   ·obtain N|N:=ubS h.q.hp (by decide) (15)
    ·exact Zai 7 J s YE f N
    ·obtain P|⟨P,U,W,d,YJ,YH⟩:=h.vCases
     ·exact Zci 16 YE D Q V uk S I B M N G f h.q.he.2 F P
     ·exact Zci 13 S I D Q B M s N G f kz YF F YH P
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 V S hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,W,d,m,x,g,ue,f,j,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hL
  have J:=h.q.hv.2
  have M:=h.q.hi
  have O:=h.cz
  have P:=h.bi
  have n:=h.so
  have o:=h.q.hv.1
  have s:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside V hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-128<=yJ:=by norm_num[urn,dSpec] at jet;exact jet
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,Q⟩|⟨C,D,Q⟩|⟨C,D⟩:=cost
  obtain ⟨K,F⟩|⟨K,F,N⟩:=ulh (ucN mix hp) C (by decide);obtain I|I:=hf;exact ZpC 2 R O D F E U n x h.q.hK B I P V S J M;exact ZiQ 8 C D F n I R O E U m P S o B f j s V;obtain I|I:=hf;exact ZpC 4 K D n R O N E U S J P I M W B V;exact ZiQ 9 C D n I R O N E U m P S o B f j s V
  obtain ⟨K,F,N⟩:=uet (ucN mix hp) C (by decide);obtain I|I:=hf;exact Zsx 25 C n R O D N E U S J P I M W B V;exact ZiQ 0 C n I R O D N E U m P S o B f j s V;obtain ⟨K,F,N⟩|⟨K,F⟩:=umh (ucN mix hp) C (by decide);exact ZpC 5 C Q ef R O U S her gr V N F W B P M;exact ZpC 8 ef Q U K gr hw R O F E W B P S J M
  obtain ⟨K,F⟩:=uqh (ucN mix hp) C (by decide);exact ZpC 9 ef U C gr hw R O Q F E W B P S J M
  obtain ⟨K,F⟩:=uqi (ucN mix hp) C (by decide);exact ZpC 10 ef U C gr hw R O D F E W B P S J M
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V Q hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,S,l,g,uk,o,ue,m,n,ay,x,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hc
  have I:=h.q.he.1
  have J:=h.so
  have K:=h.cz
  have O:=h.bi
  have P:=h.q.hv.1
  have W:=h.q.hi
  have d:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain C|C:=h.step V
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 C;simp only[ubq,psiSpec] at eqn2;specialize eqn3 C;simp only[urn,dSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩:=wxF eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain F|F:=nu;obtain U|U:=ubS h.q.hp (by decide) (33);exact ZpF 16 hk J F O U Q N K wx1 wx3 E hL S B wx0 P m n V;obtain f|f:=step53 k (22);exact ZpC 0 hk J U Q N K wx1 wx3 E hL h.b0 S s C f P
  exact ZpC 1 hk J U Q N K wx1 wx3 E hL S B f O C W;exact ZnP 15 hk J N K wx1 wx3 E hL Q d F O W S B wx0 V;obtain F|F:=nu;exact ZpF 19 F hk J N K O Q P wx3 wx7 E wx1 S B wx0 I m n V;exact ZnP 16 hk J N K wx3 wx7 E wx1 Q d F O W S B wx0 V;obtain F|F:=nu;exact ZpF 20 F hk J N K O Q P wx3 wx7 E wx1 S B wx0 I m n V;exact ZnP 17 hk J N K wx3 wx7 E wx1 Q d F O W S B wx0 V;obtain F|F:=nu;exact ZpF 17 hk lmu F J N K wx2 wx5 E O o Q W I m n C B s;exact ZpC 7 h.q.hs hk J O Q rv N K wx2 wx5 E wx0 S B C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-192+3*U67<=yT:=Zaf 13 y um67
  have w71:-128+2*U67<=yW:=Zaf 15 y2 ur67
  have N:=rest3 (by omega);norm_num[urn,dSpec] at N;obtain j|j:=nu;exact ZpF 18 j hk J N K y71 w71 lmu hL x g O Q P B m n I C;exact ZiT 2 h.q.hs y71 J hs w71 lmu o j rv O Q N K x I C B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.pay.pole.1
  have F:=h.q.hv.1
  have I:=h.q.he.1
  have J:=h.q.hc
  have K:=h.cz
  have M:=h.bi
  have O:=h.q.hL
  have R:=h.q.hi
  have W:=high.w2
  have o:=h.so
  have YA:=h.q.hv.2
  have YB:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩:=h.bucket hg
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   specialize jm E
   simp only[Main,urn,dSpec] at jm
   obtain ⟨D,N,P,YC⟩|⟨D,N,P⟩|⟨D,N,P⟩|⟨D,N⟩|⟨D,N,P,YC⟩|⟨D,N,P⟩|⟨D,N,P,_⟩|⟨D,N⟩:=one
   ·have S:128<=yJ:=by clear*-jm D;omega
    obtain ⟨n,V,Q,l⟩:=wcn (extra) D (by decide)
    exact Zaa 7 F h.q.ha D B o YA hw h.b0 hg
   ·have S:0<=yJ:=by clear*-jm D;omega
    obtain ⟨n,V,Q⟩:=wco (extra) D (by decide)
    exact Zaa 14 F h.q.ha D B o YA hw h.b0 hg
   ·have S:-128<=yJ:=by clear*-jm D;omega
    obtain ⟨n,V,Q⟩:=uqj (extra) D (by decide)
    exact ZiQ 6 hw la o D B s S K P Q J N av C yn ya hg F
   ·have S:256<=yJ:=by clear*-jm D;omega
    have ineq:=ex rfl rfl E D
    obtain ⟨n,V⟩:=uqk (extra) D (by decide)
    exact ZnP 12 D av B la o S K N ineq J O M s F C I hg
   ·have S:128<=yJ:=by clear*-jm D;omega
    obtain ⟨n,V,Q,l⟩:=uql (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (25)
    ·exact ZnP 22 o la D B U s S K YC l J N C av un F hg
    ·exact Zsx 26 D o S K YC l J N g C E U s I M R
   ·have S:0<=yJ:=by clear*-jm D;omega
    obtain ⟨n,V,Q⟩:=uqm (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (22)
    ·obtain m|m:=step53 i (0)
     ·exact ZiQ 2 D la B U S K P Q J O g C F yn ya h.b0 hg m
     ·obtain x|x:=ubS h.q.hp (by decide) (21)
      ·exact Zah 23 h.q.he.2 D o h.b0 B x YA h.q.ha F hg
      ·exact Zsx 27 D o S K P Q J O g un E x s F M m
    ·obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact ZiQ 7 S K P Q J O g C D B s U I M m ay R E
     ·exact ZiQ 1 D o B S K M s F P Q J O g C I m ya hg
   ·have S:-128<=yJ:=by clear*-jm D;omega
    obtain ⟨n,V,Q,_⟩:=uiO (extra) D (by decide)
    obtain U|⟨U,YE,YO,YN,YM,YK⟩:=h.vCases
    ·obtain ⟨m,d⟩|⟨m,d,YD,YH⟩|⟨m,d,YD,YH⟩|⟨m,d,YD,YH,YJ⟩|⟨m,d,YD,YH,YJ⟩:=h.ubv high
     ·exact ZiT 3 W av D B lm S K P Q J N m M s I E U
     ·obtain x|x:=ubS h.q.hp (by decide) (20)
      ·exact Zaj 6 h.q.he.2 lm x YA F h.q.ha hg
      ·obtain YG|YG:=ubS h.q.hp (by decide) (21)
       ·obtain YF|YF:=step53 i (0)
        ·exact ZiQ 3 B D YD YG S K P Q J N g un F M yn ya hg YF
        ·exact ZnP 18 B D d S K P Q J N g un M x s YA E YF
       ·exact ZnP 19 B D d S K P Q J N M R g un YG I E U
     ·obtain x|x:=ubS h.q.hp (by decide) (21)
      ·exact ZiQ 5 lm M d x D B S K P Q J N yn ya g un E U
      ·exact ZpC 3 S K P Q J N D g un YB x d M R E U
     ·exact ZiT 0 d D B lm S K P Q J N g un M s I E U
     ·exact ZiT 0 d D B lm S K P Q J N g un M s I E U
    ·exact ZnP 20 B D W S K P Q J N C YE YK M s R E U
   ·have S:-128<=yJ:=by clear*-jm D;omega
    obtain ⟨n,V⟩:=ued (extra) D (by decide)
    obtain ⟨U,YE⟩|U:=se E D
    ·simp only at YE
     exact ZnP 25 YB lm D B W s S K YE V J O g C M R E
    ·exact ZnP 26 YB lm U B W s S K N V J O g C M R E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have S:=jr (by omega)
   norm_num[urn,dSpec] at S
   obtain j|⟨j,YI⟩|j:=hb2 E
   ·exact ZnP 23 j av B la o S K y y2 O f M s F C I E
   ·exact ZnP 13 j av B la o S K y y2 f YI M s F C I E
   ·obtain ⟨n,V⟩|⟨n,V,Q,l⟩|⟨n,V,Q,l⟩|⟨n,V,Q,l,YL⟩|⟨n,V,Q,l,YL⟩:=h.ubv high
    ·exact ZiT 4 W j B lm av uv s S K y y2 O f n M R E
    ·exact ZnP 21 B j V W S K y y2 O f M s R I g un E
    ·exact ZpC 6 YB V j W s S K y y2 O f M R g un E
    ·exact ZiT 1 V Q j B lm s S K y y2 O f g un M R E
    ·exact ZiT 1 V Q j B lm s S K y y2 O f g un M R E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have S:=jr (by omega)
   norm_num[urn,dSpec] at S
   obtain j|⟨j,YI,YP⟩|j:=hb3 E
   ·exact ZnP 24 j av B la o S K y y2 O cm M s F C I E
   ·exact ZnP 14 j av B la o S K y y2 cm YI M s F C I E
   ·exact ZnP 27 YB lm j B W s S K y y2 O cm g C M R E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have S:=jr (by omega)
   norm_num[urn,dSpec] at S
   exact ZiQ 4 B W o E S K y O y2 f av yn ya C M s I F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xPc (z:wb9) (J:ℚ) (b:J+128<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jCi z:=by
 have h:=pay ⟨38943477,6250500,-99999980,24801541,25198574,-49999975,-14141483,0,1502313,93750010,0,10897662,-14460651,308002,1365943,0,435847⟩ (831384) (43027) ⟨by decide,by decide,by decide,zxX⟩
 dsimp only [jCi,holds,coords,xvF,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (172108:ℚ)/2*b
theorem xYB (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):jfv z:=by
 have h:=pay ⟨38943477,6250500,-99999980,24801541,25198574,-49999975,-14141483,0,1502313,93750010,0,10897662,-14460651,308002,1365943,0,435847⟩ (831384) (43027) ⟨by decide,by decide,by decide,zxX⟩
 dsimp only [jfv,holds,coords,jw4,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zW4:JRulesB72 .e .psi 256 ⟨26671914,24827299,-30931941,4904365,20128027,-25032252,-3928021,0,1687530,10,617761,6437179,-11072678,0,1070897,0,557562⟩ 64156 346551:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hL
  have F:=h.q.hr
  have I:=h.q.hv.2
  have J:=h.q.he.1
  have K:=h.bi
  have M:=h.limit
  have R:=h.pay.pos
  have W:=h.q.he.2
  have s:=h.q.hi
  have l:=h.pay.pole.1
  have YF:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,n,P,kz,YI,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨E,G,YK,d⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩:=cost
  ·have j:0<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,Q,g,YA⟩|⟨YB,Q,g,YA,YJ⟩:=uqn (mix) E (by decide)
   ·obtain f|⟨f,YC⟩:=h.cash67
    ·obtain ⟨N,S⟩|⟨N,S⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩:=h.ucJ
     ·exact yk 8 f N
     ·obtain U|U:=ubS h.q.hp (by decide) (0)
      ·obtain O|O:=step53 i (0)
       ·obtain YD|YD:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·exact ZdJ 25 F E P n re YA j R d C G m A K h.b0 un
        ·exact ZoP 12 M YD ya E P n re YA j R d C G m A K h.b0 un
       ·obtain YD|YD:=step53 b (0)
        ·obtain YH|YH:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
         ·exact ZdJ 26 YA j R d C G YD n x B E hz.hw F l A O
         ·exact ZdJ 26 YA j R d C G YD n x B E hz.hw F l A O
        ·obtain YH|YH:=step53 k (-1)
         ·exact Zad 17 B YF I E F YD YH
         ·exact ZdJ 27 YA j R d C K G n x B E F l A YH O
      ·exact ZgT 1 YA j R d C K G P m U x kz uv un A s
     ·exact Zgd 22 o S E P YA j R d C K G m f x W A s
     ·exact Zgd 22 o S E P YA j R d C K G m f x W A s
     ·exact Zgd 22 o S E P YA j R d C K G m f x W A s
     ·exact Zgd 23 o V S E P YA j d C K G m f x B W A
     ·exact Zgd 20 YF o V S E P K x YA j d C G m f A B
    ·obtain N|N:=ubS h.modT (by decide) (0)
     ·exact ZgT 0 YA j R d C K G P n W uk A s B N f
     ·exact ZdJ 21 YF E P n ue YA j R d C K G s N A un
   ·exact ZdJ 22 YF E P n ue YJ j R d C K G s l un A
  ·have j:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,Q⟩|⟨YB,Q,g⟩:=uhz (mix) E (by decide)
   ·obtain f|⟨f,YC⟩|f:=h.noGPay
    ·exact Zae 9 J E f az YF hz.hw h.b0 I B
    ·obtain N|⟨N,S⟩:=h.cash67
     ·exact yk 6 f N
     ·exact Zgd 21 YC S K P ue ur az E hz.hw Q j G D C F f A
    ·obtain ⟨N,S⟩|⟨N,S⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩:=h.ucJ
     ·exact Zgd 27 P S f av n x I K E hz.hw Q G j D C F A
     ·exact Zgd 17 E f S Q j G D C K M n x W B m A un
     ·exact ZdK 20 Q j V G C D K m N E P J M F I A B
     ·obtain U|U|U|⟨U,YE⟩|U|U|U:=h.zero67
      ·exact yk 8 N U
      ·exact gk 0 S U
      ·obtain O|O|O|O|⟨O,YG⟩|O|O|O:=h.ucM
       ·exact yk 8 N O
       ·exact gk 0 S O
       ·exact ZgU 14 V U K E P Q j G D m N C B O J A F
       ·exact ZdK 2 P O K M E hz.hw n x Q j G C D m un A J
       ·exact ZdK 13 Q j YG E P n G m N C D K M I B A F
       ·exact ZgU 12 V O Q j G C D K E P x J m N B A F
       ·exact ZdK 22 Q O E P J j G D C K M m N I B F A
       ·exact ZdK 7 O Q j G D M C K m N E P x J B F A
      ·exact ZdK 17 Q j YE E P x G C D K m N M I B A F
      ·exact ZgU 13 V U Q j G C D K E P x I m N B A F
      ·exact ZdK 24 Q U E P J j G D C K M m N I B F A
      ·exact ZdK 8 U Q j G D M C E P J K m N I B F A
     ·exact ZdK 19 Q j V K E o P x I G C D m N F A B
     ·obtain U|U|U|⟨U,YE⟩|U|U|U:=h.zero67
      ·exact yk 8 N U
      ·exact gk 0 S U
      ·exact ZdK 18 Q j U G C D K m N M E P F I A J B
      ·exact ZdK 17 Q j YE E P x G C D K m N M I B A F
      ·exact ZgU 6 V U Q j G D C K m N E P J I B F A
      ·exact ZdK 24 Q U E P J j G D C K M m N I B F A
      ·exact ZdK 8 U Q j G D M C E P J K m N I B F A
     ·obtain U|U|U|⟨U,YE⟩|U|U|U:=h.zero67
      ·exact yk 8 N U
      ·exact gk 0 S U
      ·obtain O|O|O|O|⟨O,YG⟩|O|O|O:=h.ucM
       ·exact yk 8 N O
       ·exact gk 0 S O
       ·exact ZgU 11 V U K E P Q G j D C m N B O A J F
       ·exact ZdK 16 Q j O G C D K m N M E P F I A J B
       ·exact ZdK 21 Q O K E P M x j n B G C D F m A un
       ·exact ZgU 8 V O Q j G D m N C K E P x J B F A
       ·exact ZdK 23 Q O j G D C K M m N E P x B J F A
       ·exact ZdK 7 O Q j G D M C K m N E P x J B F A
      ·exact ZdK 17 Q j YE E P x G C D K m N M I B A F
      ·exact ZgU 10 V U Q j G D m N C K E P J I B F A
      ·obtain O|O|O|O|⟨O,YG⟩|O|O|O:=h.ucM
       ·exact yk 8 N O
       ·exact gk 0 S O
       ·exact ZdK 5 U V K E P Q j G D n re C m un O A F
       ·exact ZdK 15 Q j O G C D K m N M E P F x A J B
       ·exact ZdK 14 Q j YG E P x G C D K m N M I B A F
       ·exact ZgU 9 V O Q j G D m N C K E P J I B F A
       ·exact ZdK 22 Q O E P J j G D C K M m N I B F A
       ·exact ZdK 6 O Q j G D M C E P J K m N I B F A
      ·exact ZdK 8 U Q j G D M C E P J K m N I B F A
   ·obtain f|⟨f,YC⟩|f:=h.noGPay
    ·exact Zae 9 J E f az YF hz.hw h.b0 I B
    ·exact Zgd 24 P YC h.pay.floor K av n E x hz.hw g B j G C D F A
    ·obtain ⟨N,S⟩|⟨N,S⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩:=h.ucJ
     ·exact ZdK 0 P S f av n x I K E hz.hw g G j D C F A
     ·exact Zgd 18 E f S g j G D C K M n x W B m A un
     ·exact ZdK 27 g j V G C D K m N E P J M F I A B
     ·exact ZgU 1 g V K E P M x j G C D n W B m A un
     ·exact ZdK 26 g j V K E o P x I G C D m N F A B
     ·obtain U|⟨U,YE,YO,YN,YM,YL⟩:=h.vCases
      ·obtain O|O|O|⟨O,YG⟩|O|O|O:=h.zero67
       ·exact yk 8 N O
       ·exact gk 0 S O
       ·exact ZdK 25 g j O G C D K m N M E P F I A J B
       ·exact ZdK 4 O YG K E P x M g G j D C m N U A F
       ·exact ZgU 7 V O g j G D C K m N E P J I B F A
       ·exact ZgU 0 g O E P J j G D C K M m N I B F A
       ·exact ZdK 9 O g j G D M C E P J K m N I B F A
      ·exact ZgU 2 f V E g j G C D K l s A n J YE U un
     ·exact ZgU 4 f V E g j G D C M n x W K s m A un
  ·have j:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,Q⟩:=ugc (mix) E (by decide)
   obtain f|⟨f,YC⟩|f:=h.noGPay
   ·exact Zae 14 J E f az YF hz.hw h.b0 I B
   ·exact Zgd 25 P YC h.pay.floor K av n E x hz.hw Q B j G C D F A
   ·obtain ⟨N,S⟩|⟨N,S⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩|⟨N,S,o,V⟩:=h.ucJ
    ·exact ZdK 1 P S f av n x I K E hz.hw Q G j D C F A
    ·exact Zgd 19 E f S Q j G D C K M n x W B m A un
    ·exact ZdK 11 Q j V G C D K m N E P J M F I A B
    ·exact ZdK 12 Q V K E P M x j G C D n W B m A un
    ·exact ZdK 10 Q j V K E o P x I G C D m N F A B
    ·exact ZgU 3 f V E Q j G C D M n x W K s m A un
    ·exact ZgU 5 f V E Q j G D C M n x W K s m A un
  ·have j:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,Q⟩:=ugT (mix) E (by decide)
   obtain f|⟨f,YC⟩|f:=h.noGPay
   ·exact Zaq 15 J E f az YF hz.hw h.b0 I B
   ·exact Zgd 26 P YC h.pay.floor K av n E x hz.hw Q B j G C D F A
   ·exact ZdK 3 P f m av K az E hz.hw x Q j G D C B F A
  ·have j:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,Q,g⟩|⟨YB,Q,g⟩|⟨YB,Q⟩:=uqo (mix) E (by decide)
   ·exact ZdJ 23 YF G m uk E YI K g j R D C x W A s
   ·exact ZdJ 24 YF G m uk E YI K g j R D C x W A s
   ·obtain f|f:=ubS h.q.hp (by decide) (63)
    ·exact Zai 9 B YB YI x f
    ·exact ZgT 2 uk Q G m uv YI kz x f j R D C K A s
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 o ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,l,f,uk,ur,ue,yn,ya,ay,W,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.2
  have C:=h.q.hL
  have F:=h.q.hi
  have I:=h.pay.pos
  have N:=h.pay.pole.1
  have U:=h.q.hv.2
  have m:=h.q.hK
  have n:=h.bi
  have x:=h.so
  have d:=h.b0
  have g:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside o hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have P:-1024<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨D,E⟩|⟨D,E⟩|⟨D,E,j⟩|⟨D,E,j⟩|⟨D,E⟩:=cost
  obtain ⟨Q,K⟩|⟨Q,K,O⟩:=ulh (ucN mix hp) D (by decide);obtain J|J:=hf;obtain M|M:=ubV hb0 (by decide) (-49);exact Zsv 22 h.pay.floor K lf E M W J f P n V uk m ie g C A B;obtain S|S:=ubS h.q.hp (by decide) (255);exact ZiU 0 K h.pay.floor E M P f C n V uk W m ie J S A o B;obtain R|⟨R,s⟩|⟨R,s⟩|⟨R,s⟩:=h.bucket o;exact ZiU 2 K h.pay.floor E M P f h.q.hc C n V uk A S B m R U F;exact Zsv 26 K h.pay.floor E M P f C n V uk s m J U F A B R;exact ZiU 1 K h.pay.floor E M P f C n V uk W m J U F A B R
  exact Zsv 27 K h.pay.floor E M P f C n V uk s m J ie F A R B;exact Zpt 21 D K E x J P I C f g W F d N yn ya A B o;obtain J|J:=hf;exact ZnO 12 Q E x O P I C d W V l A U J F B o;exact Zpt 20 D E x J O P I C f V W F d N yn ya A B o
  obtain ⟨Q,K,O⟩:=uet (ucN mix hp) D (by decide);obtain J|J:=hf;exact ZnO 8 D x O P I E C d W V l A U J F B o;obtain M|M:=h.far1 o more D;obtain S|S:=ubS h.q.hp (by decide) (140);exact Zpt 19 O P I E C V f W x D g d J S A yn ya B o;exact Zsv 8 D x f J O E P C I W d N un o S A F B;exact Zpt 18 D x J O P I E C f g W F d N yn ya A B M;obtain ⟨Q,K,O⟩|⟨Q,K⟩:=umh (ucN mix hp) D (by decide);exact ZnO 14 D j x O P I d K W V gr her A B F l un;exact ZiU 9 K P h.pay.floor f j C n V l W Q hw gr her A ie B F
  obtain ⟨Q,K⟩:=uqh (ucN mix hp) D (by decide);exact ZiU 8 K P h.pay.floor f j C n V l W D hw gr her A ie B F
  obtain ⟨Q,K⟩:=uqi (ucN mix hp) D (by decide);exact ZiU 7 K P h.pay.floor f E C n V l W D hw gr her A ie B F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev j ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,m,um,ut,d,n,uk,ur,g,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.2
  have E:=h.pay.pole.1
  have J:=h.q.hv.2
  have K:=h.q.hi
  have N:=h.q.hc
  have O:=h.so
  have P:=h.b0
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain F|F:=h.step j
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;specialize eqn3 F;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain I|I:=nu;obtain U|U:=ubS h.q.hp (by decide) (133);exact Zud 3 C wx0 I hs U J h.q.ha S j;exact Zpt 22 I O hs n wx3 wx1 Q P B hL N wx0 E m j U A K C;exact ZiU 11 wx3 Q O P B hs wx1 hL N d J I K E wx0 A C j;obtain I|I:=nu
  exact Zpv 8 I O hs wx7 Q P B wx3 n S wx1 N wx0 K E yn ya j A C;exact ZiU 16 wx7 Q O P B hs wx3 wx1 N d J I K E wx0 A C j;obtain I|I:=nu;exact Zpv 9 I O hs wx7 Q P B wx3 n S wx1 N wx0 K E yn ya j A C;exact ZiU 17 wx7 Q O P B hs wx3 wx1 N d J I K E wx0 A C j;obtain I|I:=nu;exact Zpt 23 wx5 Q O P B wx2 lmu I N hs F n rv g m K E A C;obtain U|⟨U,YA⟩:=uca nuq;exact ZiU 18 wx5 Q O P B hs wx2 wx0 N d J I K E U F A C;obtain f|f:=step53 k (-1);exact Zap 17 S O hk l ie J P f;obtain W|⟨W,YC⟩:=h.cash67
  obtain o|⟨o,YH,YG,YF,YE,YB⟩:=h.vCases;obtain V|V:=step53 k (0);exact ZnO 17 h.bi O hs l hk wx5 Q B wx2 N wx0 ut W S A F V;exact ZnO 16 wx5 Q B wx2 N h.bi wx0 hk ut A g C K m F V o;obtain V|V:=ubS h.q.hp (by decide) (0);exact gk 12 C V rv o;exact ZnO 15 wx5 Q O P B hs wx2 wx0 N V C E F A J YB K;exact Zsv 13 hk YC O n wx5 B Q wx2 N wx0 g l C P m W A F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have Q:=rest3 (by omega);norm_num[urn,eSpec] at Q;obtain x|x:=nu;exact Zpv 7 hL w71 y71 lmu O x hs Q P B n S cm K E yn ya A C F;obtain I|⟨I,s⟩:=uca nuq;exact Zsv 25 w71 Q O P B hs y71 x J lmu cm I F ut A d m C;obtain U|⟨U,YA⟩:=h.cash67;obtain f|⟨f,YL,YK,YJ,YI,YD⟩:=h.vCases;exact Zsv 23 w71 Q O P B hs y71 g l I cm s F C ut A m f;obtain W|W:=ubS h.q.hp (by decide) (0);exact gk 12 C W rv f;exact Zsv 24 w71 Q O P B hs y71 I cm s F W C E A J YD K
  exact Zpt 24 YA O hs n w71 B Q y71 cm I s F g l C P m U A
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.2
  have C:=high.eq
  have D:=h.q.hv.2
  have F:=h.q.hv.1
  have I:=h.q.hc
  have K:=h.pay.pole.1
  have M:=h.pay.pos
  have N:=h.q.hL
  have S:=high.w2
  have f:=h.bi
  have m:=h.b0
  have d:=h.so
  have YC:=h.q.hi
  have YD:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YE⟩|⟨J,YE⟩|⟨J,YE⟩:=h.bucket hg
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,eSpec] at jm
   obtain ⟨E,P,R,YJ⟩|⟨E,P,R⟩|⟨E,P,R⟩|⟨E,P⟩|⟨E,P,R,YJ⟩|⟨E,P,R⟩|⟨E,P,R,_⟩|⟨E,P⟩:=one
   ·have V:-1024<=yJ:=by clear*-jm E;omega
    obtain ⟨YG,x,n,YM⟩:=wcn (extra) E (by decide)
    exact Zaa 9 F YD E C d D hw m hg
   ·have V:0<=yJ:=by clear*-jm E;omega
    obtain ⟨YG,x,n⟩:=wco (extra) E (by decide)
    exact Zaa 16 F YD E C d D hw m hg
   ·have V:-512<=yJ:=by clear*-jm E;omega
    obtain ⟨YG,x,n⟩:=uqj (extra) E (by decide)
    exact ZiU 3 d la E C n av l V M R F P I K m hg A B
   ·have V:-512<=yJ:=by clear*-jm E;omega
    obtain ⟨YG,x⟩:=uqk (extra) E (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (114)
    ·exact Zah 15 B E d m C Q D YD F hg
    ·obtain O|⟨O,U,g,j,YI,YL⟩:=h.vCases
     ·obtain W|⟨W,Yf⟩:=h.cash67
      ·exact ZnO 9 E d x V M P N m I l W Q B J A YC O
      ·exact Zsv 9 E d av C x J V M P N I m Q O W A B YC
     ·obtain W|W:=ubS h.q.hp (by decide) (115)
      ·exact Zai 23 B E j C W U hg
      ·exact ZiU 10 x V h.pay.floor P I N f E K A C W ie D U YL YC J
   ·have V:-1024<=yJ:=by clear*-jm E;omega
    obtain ⟨YG,x,n,YM⟩:=uql (extra) E (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (101)
    ·exact Zah 20 B E d m C Q D YD F hg
    ·obtain O|⟨O,U,g,j,YI,YL⟩:=h.vCases
     ·exact ZiU 14 YM la E C av F V M YJ Q I l P K A m hg B
     ·exact Zsv 10 E d C YM V M YJ P I D m K YC hg U A B YL
   ·have V:0<=yJ:=by clear*-jm E;omega
    obtain ⟨YG,x,n⟩:=uqm (extra) E (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (88)
    ·exact Zah 24 B E d m C Q D YD F hg
    ·obtain O|O:=step53 b (0)
     ·obtain W|W:=step53 i (0)
      ·obtain o|o:=ubS h.q.hp (by decide) (89)
       ·exact Zar 7 B E la C o YD m F hg W
       ·obtain YA|⟨YA,YP,YO,YT,YS,YR⟩:=h.vCases
        ·exact ZnO 11 E d n V M R N m I l um o B J A YC YA
        ·exact ZiU 15 n V M R I N E O K A C YP YR ie o B J YC
      ·obtain o|⟨o,YK⟩:=h.cash67
       ·obtain YA|YA:=step53 k (165)
        ·exact Zak 13 F E d Q ie D m YA
        ·exact ZnO 13 n V M E R I N O l o A Q B J YA D W
       ·obtain YA|⟨YA,YP,YO,YT,YS⟩:=h.uCases
        ·exact ZnO 10 E d n V M R N m I Q B J o A D YA W
        ·exact Zsv 12 E d C n V M R N I D m o hg W YO A B um
     ·exact Zsv 11 E C la n V D M R N av F l I K hg O A B
   ·have V:-512<=yJ:=by clear*-jm E;omega
    obtain ⟨YG,x,n,_⟩:=uiO (extra) E (by decide)
    obtain ⟨Q,s⟩|⟨Q,s,YH,YF⟩|⟨Q,s,YH,YF⟩|⟨Q,s,YH,YF,Yj⟩|⟨Q,s,YH,YF,Yj⟩:=h.ubv high
    ·obtain O|⟨O,U⟩:=h.cash67
     ·exact yk 6 Q O
     ·exact Zmz 0 S s U f E lm C av uv n R V P I Q A B J
    ·obtain O|O:=ubS h.q.hp (by decide) (84)
     ·exact Zaj 7 B lm O D F YD hg
     ·obtain W|W:=step53 p (798)
      ·exact ZiU 22 YH YF E C n V R P l Q I f W A ie D F J
      ·obtain o|⟨o,YK,YW,YV,YU,YQ⟩:=h.vCases
       ·exact Zsv 21 lm s YF f E YH C O n R V P I l Q A J o
       ·exact Zsv 18 C YF E S n V R I f P D YK K A YQ B J o
    ·obtain ⟨O,U⟩|O|⟨O,U,g,j⟩|⟨O,U,g,j⟩:=h.ueM high
     ·exact yk 8 Q O
     ·obtain W|⟨W,Yf,Ys,Yo,Yn,Ym⟩:=h.vCases
      ·obtain o|o:=ubS h.q.hp (by decide) (84)
       ·exact Zaj 26 B D s lm o YD hg
       ·obtain YA|YA:=step53 i (0)
        ·exact ZiU 13 n V YF R P I f l Q E C lm o YA A B J W
        ·exact gk 8 B s W YA
      ·exact Zag 10 B YH S YC O W
     ·exact Zsv 15 C s j E g f ie D n V R P I l Q A U J
     ·obtain W|W:=ubS h.q.hp (by decide) (85)
      ·exact Zaj 20 B D s lm W U hg
      ·obtain o|⟨o,YK,YW,YV,YU,YQ⟩:=h.vCases
       ·exact ZiU 12 n V j R P l Q I f C E high.w5 s W A B J o
       ·exact yk 5 U YK
    ·exact ZiU 19 s YF E C lm n V R P I f l Q A ie D F J
    ·exact ZiU 19 s YF E C lm n V R P I f l Q A ie D F J
   ·have V:-1024<=yJ:=by clear*-jm E;omega
    obtain ⟨YG,x⟩:=ued (extra) E (by decide)
    obtain ⟨Q,s⟩|Q:=se J E
    ·simp only at s
     obtain ⟨O,U⟩|⟨O,U,g,j⟩|⟨O,U,g,j⟩|⟨O,U,g,j,YI⟩|⟨O,U,g,j,YI⟩:=h.ubv high
     ·exact ZiU 26 S U h.pay.floor av E C lm x s V N I f D F A B J
     ·exact ZiU 23 g j C E S x V s I N f l O D A B F J
     ·exact Zsv 16 C high.w5 j lm E S f ie x V s I N l O A J B
     ·exact ZiU 20 U j E C lm x V s N I f l O A ie D F J
     ·exact ZiU 20 U j E C lm x V s N I f l O A ie D F J
    ·obtain ⟨O,U⟩|⟨O,U,g,j⟩|⟨O,U,g,j⟩|⟨O,U,g,j,YI⟩|⟨O,U,g,j,YI⟩:=h.ubv high
     ·exact ZiU 27 S U h.pay.floor av Q C lm x P V N I f D F A B J
     ·exact ZiU 24 g j C Q S x V P I N f l O D A B F J
     ·exact Zsv 17 C high.w5 j lm Q S f ie x V P I N l O A J B
     ·exact ZiU 21 U j Q C lm x V P N I f l O A ie D F J
     ·exact ZiU 21 U j Q C lm x V P N I f l O A ie D F J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   obtain YB|⟨YB,YN⟩|YB:=hb2 J
   ·exact ZiU 5 d la YB C y2 av l V M y N F YE K m A B J
   ·exact ZiU 4 d la YB C y2 av l V M y F YN YE K m A B J
   ·exact Zsv 19 lm h.pay.floor l av YB C S y2 V y N f YE D J A B F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   obtain YB|⟨YB,YN,Yx⟩|YB:=hb3 J
   ·exact ZiU 6 d la YB C y2 av l V M y N F cm K m A B J
   ·exact ZiU 25 S lm la YB C av y2 y V M l YN cm K A B m J
   ·exact Zsv 20 lm h.pay.floor l av YB C S y2 V y N f cm D J A B F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   exact Zsv 14 C la S lm av y2 J y V N M l YE m YC K A B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qCD (z:wb9) (J:ℚ) (b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jfJ z:=by
 have h:=pay ⟨26671914,24827299,-30931941,4904365,20128027,-25032252,-3928021,0,1687530,10,617761,6437179,-11072678,0,1070897,0,557562⟩ (64156) (346551) ⟨by decide,by decide,by decide,zW4⟩
 dsimp only [jfJ,holds,coords,qOT,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1386204:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qsn:JRulesB72 .d .psi 512 ⟨32739949,23294456,-31261003,5427302,18478084,-23905246,-3486397,0,4000000010,53967992,599157,7495812,-10949942,4000000002,1047692,4116,295205⟩ 681683 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.q.he.1
  have G:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  have N:=h.q.hr
  have O:=h.limit
  have P:=h.pay.pos
  have U:=h.q.he.2
  have V:=h.q.hi
  have W:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,o,S,kz,YG,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨E,F,x,s⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩:=cost
  obtain ⟨YD,Q,YE,YA⟩|⟨YD,Q,YE,YA,YI⟩:=uqn (mix) E (by decide);obtain ⟨M,g⟩|⟨M,g⟩|⟨M,g,YC,YF⟩|⟨M,g,YC,YF⟩|⟨M,g,YC,YF⟩|⟨M,g,YC,YF⟩|⟨M,g,YC,YF⟩:=h.ucJ;exact Zqw 8 YG E S o ue x s P F YA J V un M A B K;obtain m|⟨m,j⟩|m:=h.noGPay;obtain R|R:=ubS h.q.hp (by decide) (0);obtain d|d:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqw 15 h.q.hs E S o re x s P F YA n A J V un B K;exact Zqq 27 O d ya E S o re x s P F YA n A J V un B K;exact Zqw 12 x s P F YA S n R l kz uv un A J V B K;exact yk 8 M m
  obtain R|⟨R,YH⟩:=h.neg hz;exact Zqw 10 N o E S J x s P F YA n un A C R B K;exact Zqw 11 D E o x s P F YA n A C J R V un B K;exact Zib 25 M YC n g E S x s P F YA l U A J V B K;exact Zib 25 M YC n g E S x s P F YA l U A J V B K;exact Zib 25 M YC n g E S x s P F YA l U A J V B K;exact Zib 26 M YC n YF g E S x s F YA J l U C A B K;exact Zib 16 h.so M YC n YF g E S l J x s F YA A C B K;exact Zqw 9 YG E S o ue x s P F YI J V h.pay.pole.1 un A B YA;obtain ⟨YD,Q⟩|⟨YD,Q,YE⟩:=uhz (mix) E (by decide)
  obtain M|⟨M,g⟩:=h.cash67;obtain ⟨m,j⟩|⟨m,j⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩:=h.ucJ;exact yk 8 M m;exact Zib 14 E rb j I F G Q J O l o N D n M A B K;exact Zli 7 M n I F f G Q O E S N D J W A C B K;exact Zib 22 I F f G Q E S J O l o U C n A un B K;obtain R|R|R|⟨R,YH⟩|R|R|R:=h.zero67;exact yk 8 M R;exact gk 0 j R;exact Zli 10 M f R n I F G Q E J S W N A D C B K;exact Zli 9 M f R n I E J S l D F G Q C A N B K;exact Zli 6 M n I F f G Q E YB J S l D N A C B K
  exact Zib 27 M R f n I F Q G E J S l D C N A B K;exact Zli 0 M R f n I F Q G E J S l D C N A B K;obtain R|⟨R,YH⟩|R:=h.noGPay;exact Zae 10 D E R az h.so hz.hw h.b0 W C;exact yk 8 M R;obtain d|d|d|⟨d,YJ⟩|d|d|d:=h.zero67;exact yk 8 M d;exact gk 0 j d;exact Zli 5 M n I F d G Q O E S N J l A D C B K;exact Zib 19 I d E S J O W o D F G Q N n A un B K;exact Zli 8 M f d n I F Q G E S D J W C N A B K;exact Zli 1 M n I d F G Q O E J S l D C A N B K;exact Zli 2 M n I d F G O Q E J S l A D C N B K
  obtain R|R|R|⟨R,YH⟩|R|R|R:=h.zero67;exact yk 8 M R;exact gk 0 j R;exact Zib 21 I F R G Q O E S o n un J l A D C B K;exact Zib 19 I R E S J O W o D F G Q N n A un B K;exact Zli 11 M f R n I F Q G E S D J W C N A B K;exact Zli 1 M n I R F G Q O E J S l D C A N B K;exact Zli 2 M n I R F G O Q E J S l A D C N B K;exact Zqq 26 I F G g E S ue av yn ya Q J V M A D C B K;exact Zqw 14 I rb F G YE n E S o um A J l D C B Q
  obtain ⟨YD,Q⟩:=ugc (mix) E (by decide);obtain M|⟨M,g⟩|M:=h.noGPay;exact Zae 15 D E M az h.so hz.hw h.b0 W C;exact Zib 17 I g h.pay.floor F G Q av o E S N A D J W C B K;obtain ⟨m,j⟩|⟨m,j⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩|⟨m,j,YB,f⟩:=h.ucJ;exact Zib 18 I j M F Q G av o E S N J A D W C B K;exact Zib 15 E M j I J O o l V F G U Q n A un B K;exact Zli 4 m n I F f G Q O E S N D J W A C B K;exact Zib 20 I F f G Q E S J O l o U C n A un B K;exact Zli 3 m n I F f G Q E YB J S l D N A C B K
  exact Zib 23 M f E I O o l U F G Q J V n A un B K;exact Zib 24 M f E I O o l U F Q G J V n A un B K
  obtain ⟨YD,Q⟩:=ugT (mix) E (by decide);exact Zqw 13 I rb F G Q n E S o um A J l D C B K;obtain ⟨YD,Q,YE⟩|⟨YD,Q,YE⟩|⟨YD,Q⟩:=uqo (mix) E (by decide);exact Zqw 16 uk n Q F G P YE E A YG kz l U J V B K;exact Zqw 18 uk n I F G P YE E A YG kz l U J V B Q;exact Zqw 17 uk n I F G P Q YD A YG kz l U J V B K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 U W hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,g,n,d,f,l,ur,ue,s,x,ay,V,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.pay.pos
  have F:=h.q.hi
  have J:=h.q.hX
  have M:=h.q.hL
  have O:=h.cz
  have P:=h.bi
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨C,I⟩|⟨C,I⟩|⟨C,I,S⟩|⟨C,I,S⟩|⟨C,I⟩:=cost
  obtain ⟨R,N⟩|⟨R,N,Q⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZiV 3 lf h.pay.floor I N J f W h.q.hv.2 M l o P K F B A O V U;exact Zqx 22 C I N j K J f o M E P B s x A F D O V U;obtain K|K:=hf;exact Zqs 24 d R I j n J M E Q P A W D K F O V U;exact Zqx 23 C I j K J f o M E Q P B s x A F D O V U
  obtain ⟨R,N,Q⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZqS 0 g C j n J I M E Q P A W D K F O V U;obtain m|m:=h.far1 U more C;exact Zqx 11 C j K m f o I M E Q P B s x A F D O V U;exact Zqx 12 C j K J f o I M E Q P B s x A F D O V m;obtain ⟨R,N,Q⟩|⟨R,N⟩:=umh (ucN mix hp) C (by decide);obtain K|⟨K,YA⟩:=h.cash67;exact Zqs 26 C K S j n J E N Q P A W D gr F O V U;exact Zqs 25 C S j J E N Q P d W K A D F gr O V U;exact ZiV 9 D h.pay.floor f W J S M n B N R A P hw gr F O V U
  obtain ⟨R,N⟩:=uqh (ucN mix hp) C (by decide);exact ZiV 8 D h.pay.floor f W J S M n B N C A P hw gr F O V U
  obtain ⟨R,N⟩:=uqi (ucN mix hp) C (by decide);exact ZiV 7 D h.pay.floor f W J I M n B N C A P hw gr F O V U
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q P hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,x,n,f,s,j,d,m,g,V,W,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.q.hi
  have I:=h.q.hc
  have K:=h.cz
  have N:=h.so
  have O:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain J|J:=h.step Q
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain F|F:=nu;exact Zqz 3 hs N F hX j P wx1 B hL wx3 wx0 O E C V W A Q D I K;exact ZiV 17 n f hX N hs wx1 B hL wx3 O A P D F wx0 E Q I K;obtain F|F:=nu;exact Zqz 4 hs N F wx2 j P wx3 B wx1 wx7 wx0 O E C V W A Q D I K
  exact ZiV 18 n f wx2 N hs wx3 B wx1 wx7 O A P D F wx0 E Q I K;obtain F|F:=nu;exact Zqz 5 hs N F wx2 j P wx3 B wx1 wx7 wx0 O E C V W A Q D I K;obtain S|S:=step53 k (85);exact ZiV 2 N n f hk F P wx2 wx3 B wx1 wx7 h.b0 A wx0 S h.q.hv.1 Q I K;exact ZiV 6 s f wx2 P hs wx3 B wx1 wx7 hk F wx0 S A O Q E I K;obtain F|F:=nu;exact Zqz 6 xmu wx2 B wx5 lmu F N hs J m h.q.hr V W O C A P D E I K;exact Zqs 27 wx1 N hs wx2 B wx0 wx5 O C m A P D h.q.hr J E I K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67;obtain U|U:=nu;exact Zqz 2 hs N U hX j P y71 w71 lmu B hL O E C V W A D K o J;exact ZiV 16 xmu N hs y71 B lmu w71 U rv m f C O A E D K o J
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hc
  have E:=h.q.he.1
  have F:=h.q.hv.1
  have I:=h.q.hX
  have N:=h.cz
  have O:=h.q.hi
  have P:=h.pay.pos
  have Q:=h.q.hL
  have S:=h.bi
  have V:=high.w2
  have j:=h.pay.pole.1
  have x:=h.so
  have YB:=high.w5
  have YE:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YG⟩|⟨J,YG⟩|⟨J,YG⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY J;simp only[Main,ubq,psiSpec] at extra;obtain ⟨D,K,R,YF⟩|⟨D,K,R⟩|⟨D,K,R⟩|⟨D,K⟩|⟨D,K,R,YF⟩|⟨D,K,R⟩|⟨D,K,R,_⟩|⟨D,K⟩:=one
  obtain ⟨YD,s,W,YK⟩:=wcn (extra) D (by decide);exact Zaa 10 F h.q.ha D B x h.q.hv.2 hw YE hg
  obtain ⟨YD,s,W⟩:=wco (extra) D (by decide);exact Zaa 17 F h.q.ha D B x h.q.hv.2 hw YE hg
  obtain ⟨YD,s,W⟩:=uqj (extra) D (by decide);exact Zqx 15 B n x D hw I R P W K av j A YE yn ya hg F C N
  have ineq:=ex rfl rfl J D
  obtain ⟨YD,s⟩:=uqk (extra) D (by decide);obtain U|U:=ubS h.q.hp (by decide) (230);exact Zqx 18 n x D B U I K Q P ineq YE j av A F yn ya hg C N;exact ZiV 4 av D B x l I K Q P ineq S A J n U E O C N
  obtain ⟨YD,s,W,YK⟩:=uql (extra) D (by decide);obtain U|⟨U,f⟩:=h.cash67;exact Zqx 13 D U l x B R YF P K YK S n A O yn ya hg E C N;obtain M|M:=ubS h.q.hp (by decide) (204);exact Zqx 19 n x D B M R YF P K YK YE av U A F yn ya hg C N;exact Zgm 25 D x av B R YF P J K YK S n U A M E O C N
  obtain ⟨YD,s,W⟩:=uqm (extra) D (by decide);obtain U|U:=ubS h.q.hp (by decide) (179);obtain M|M:=step53 e (0);exact Zam 18 F D x n YE B h.q.ha hg U M;exact Zgm 26 D la av B K R P W U Q l YE O j A hg M C N;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqx 21 av l K R Q P W D A S B o ay n U E J O C N;obtain g|g:=step53 k (333);exact ZaH 8 F x D n B U YE M ay J g;exact ZiV 5 av B l K R Q P D W A U n E S J g O C N
  obtain o|⟨o,YH⟩:=h.cash67;exact Zqx 14 D o l x B K R Q P W S n A O M ya hg E C N;obtain g|g:=ubS h.q.hp (by decide) (180);exact Zqx 20 n x D B g K R Q P W YE o A um F M ya hg C N;exact Zgm 27 D YH B x K R Q W YE o A um O F J g E C N
  obtain ⟨YD,s,W,_⟩:=uiO (extra) D (by decide);obtain ⟨U,f⟩|⟨U,f,YI,YA⟩|⟨U,f,YI,YA⟩|⟨U,f,YI,YA,YO⟩|⟨U,f,YI,YA,YO⟩:=h.ubv high;obtain M|M:=ubS h.q.hp (by decide) (171);exact ZiV 19 V f h.pay.floor av D B lm I R W K S n F A E J C N;exact ZiV 11 I f h.pay.floor R W K B D S uv YB n O A M E J C N;obtain M|M:=ubS h.q.hp (by decide) (170);exact Zqx 16 B U l YA D S YI n M I R K W hg A F yn ya C N;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain g|g:=step53 p (1679)
  exact Zqx 25 U YA l I S D n B M R K W A g F o ay C N J;exact Zqx 24 U l I R K W g D A S B o ay n M E J O C N;exact Zqx 17 B U YI l YA D f n I R K W A S o ya O J C N;obtain M|M:=ubS h.q.hp (by decide) (170);exact ZaB 17 h.q.he.2 B V f lm M h.q.ha hg;obtain ⟨o,YH⟩|o|⟨o,YH,YN,YJ⟩|⟨o,YH,YN,YJ⟩:=h.ueM high;exact yk 8 U o;exact ZaC 27 O V f YI B M J o;exact ZiV 0 B U f l YJ D YN n I R K W A S YH O J C N;obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay g YH
  obtain YL|YL:=ubS h.q.hp (by decide) (171);exact ZiV 1 lm U l YJ D B V f YL I R K W S O A J C N;exact ZiV 24 U f l YJ B D YB YL n I R W K S A O J C N;obtain M|M:=ubS h.q.hp (by decide) (171);exact ZiV 26 U f l I YA D S B lm M n R K W A J F C N;exact ZiV 25 U l I YA B S D YB n O R W K A M J E C N;obtain M|M:=ubS h.q.hp (by decide) (171);exact ZiV 26 U f l I YA D S B lm M n R K W A J F C N;exact ZiV 25 U l I YA B S D YB n O R W K A M J E C N
  obtain ⟨YD,s⟩:=ued (extra) D (by decide);obtain ⟨U,f⟩|U:=se J D;simp only at f;obtain ⟨M,m⟩|⟨M,m,YC,d⟩|⟨M,m,YC,d⟩|⟨M,m,YC,d,YM⟩|⟨M,m,YC,d,YM⟩:=h.ubv high;exact ZiV 20 V m h.pay.floor av D B lm I f s Q S n F A E J C N;exact ZiV 22 M m l d B D V I f Q s S n A E F J C N;exact ZiV 14 YB M m l d lm D V n I f Q s A S O J C N;exact ZiV 27 M m l d D B lm I f Q s A S n F E J C N;exact ZiV 27 M m l d D B lm I f Q s A S n F E J C N;obtain ⟨M,m⟩|⟨M,m,YC,d⟩|⟨M,m,YC,d⟩|⟨M,m,YC,d,YM⟩|⟨M,m,YC,d,YM⟩:=h.ubv high
  exact ZiV 21 V m h.pay.floor av U B lm I K s Q S n F A E J C N;exact ZiV 23 M m l d B U V I K Q s S n A E F J C N;exact ZiV 15 YB M m l d lm U V n I K Q s A S O J C N;exact ZnQ 0 M m l d U B lm I K Q s A S n F E J C N;exact ZnQ 0 M m l d U B lm I K Q s A S n F E J C N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZiV 12 I y P y2 Q x V lm S j av un n A O E N YG J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZiV 13 I y P y2 Q x V lm S j av un n A O E N cm J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZiV 10 I x V lm J y P y2 Q S j av un n A O E N YG
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qzm (z:wb9) (J:ℚ) (b:J+1024<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jes z:=by
 have h:=pay ⟨32739949,23294456,-31261003,5427302,18478084,-23905246,-3486397,0,4000000010,53967992,599157,7495812,-10949942,4000000002,1047692,4116,295205⟩ (681683) (0) ⟨by decide,by decide,by decide,qsn⟩
 dsimp only [jes,holds,coords,qLH,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zX4:Rules53 .f 256 ⟨78873383,59375500,-249999980,57016313,67983802,-124999975,-21856617,0,34471556,225836872,0,23395954,-49549032,4000000002,3434211,0,1193743⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,V,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.cz
  have E:=h.pay.pole.1
  have F:=h.q.hv.2
  have G:=h.q.he.2
  have I:=h.bi
  have K:=h.q.hv.1
  have M:=h.q.hL
  have U:=h.q.hr
  have l:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,S,Q,kz,d,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨C,B,YA,N⟩|⟨C,B⟩|⟨tn71,B⟩:=cost
  obtain P|⟨P,x,YI,YH,YG,YF⟩:=h.vCases;obtain ⟨O,J⟩|⟨O,J⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩:=h.ucJ;exact ZiW 22 l I C Q j S N B K O A V D;obtain n|n:=ubS h.q.hp (by decide) (0);obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain m|m:=step53 i (0);exact ZiW 25 U C Q re f V N B I m A P D;obtain s|s:=step53 b (0);exact ZiW 27 N B S C hz.hw U E s A j F m D;exact ZiW 21 C l N S j K B s A E U m D;obtain m|m:=step53 i (0)
  exact Zcz 9 h.limit o ya C Q re f V N B I m A P D;exact ZgL 0 N B l S j F E C hz.hw A U m D;exact ZiW 24 h.q.hi l C f V N B h.b0 A n G P D;exact ZbC 5 C J R Q f V N B I j G A P D;exact ZbC 5 C J R Q f V N B I j G A P D;exact ZbC 5 C J R Q f V N B I j G A P D;exact ZbC 5 C J R Q f V N B I j G A P D;exact ZbC 5 C J R Q f V N B I j G A P D;exact ZgL 1 N B I E C A S j kz h.q.hi V P D;obtain P|⟨P,x⟩|P:=h.noGPay;exact Zaq 5 h.q.he.1 C P az l hz.hw h.b0 F K;exact ZiW 23 F B C I Q j S M U V P A D
  obtain ⟨O,J⟩|⟨O,J⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩|⟨O,J,R,W⟩:=h.ucJ;exact ZiW 23 F B C I Q j S M U V O A D;obtain n|⟨n,g,YE,YD,YC,YB⟩:=h.vCases;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (316);exact ZbC 7 C B J M I h.limit ue j G f A V n D;exact Zcz 8 C B J f V M I h.limit o ya A j G n D;exact ZbC 6 C B J M I E A h.q.hi S h.q.he.1 g n V D;exact ZiW 26 U B C Q S M I F K f A V D;exact ZiW 26 U B C Q S M I F K f A V D;exact ZiW 26 U B C Q S M I F K f A V D
  exact ZgL 4 hz.hw B C Q S M I F K f A V D;exact ZgL 4 hz.hw B C Q S M I F K f A V D
  have tf:4*(k-r+w)<= -256:=(by omega);obtain P|⟨P,x⟩:=h.neg hz;obtain O|O:=ubS h.q.hp (by decide) (31);exact Zai 0 K tf d j O;exact ZgL 2 uk B l j M f E h.b0 O A G P D;exact ZgL 3 G B tf j x f E M I A P h.q.hi D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 I J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,O,V,N,S,P,W,U,f,Q,R,n,K,m⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨C,B⟩|⟨C,B⟩:=cost
  obtain M|M:=hf;obtain D|D:=more (by omega);exact Zln 27 h.so B D F M P J E h.b0 A h.q.he.1 O K I h.cz;exact ZfI 7 C B D h.so N A F h.b0 J h.q.hv.2 K E I h.cz;obtain D|D:=more (by omega);exact Zsy 6 E h.so B C D P J F h.b0 A h.q.he.1 K O I h.cz;exact ZfI 7 C B D h.so N A F h.b0 J h.q.hv.2 K E I h.cz;exact ZfI 6 C h.so N A B F h.b0 K J her gr I E h.cz
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,V,x,W,s,U,d,f,g,n,o,ay,j,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have E:=h.q.he.1
  have F:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  have m:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step S
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,J⟩|⟨D,J,R,P⟩|⟨D,J,R,P⟩|⟨D,J,R⟩:=eqn;obtain C|C:=nu;exact Zpa 5 B hs C K U Q J hL O D A F E S V N;exact Zln 19 hk K W A J hL O F Q m C D B S N;obtain C|C:=nu;exact Zpa 6 B hs C K U Q P J O D A F E S V N;exact Zln 20 hk K W A P J O F Q m C D B S N;obtain C|C:=nu;exact Zpa 7 B hs C K U Q P J O D A F E S V N;exact Zln 21 hk K W A P J O F Q m C D B S N;obtain C|C:=nu;exact Zpa 2 hk lmu C K R U f rv Q B O I F A E N
  exact ZfI 5 hk K R D O F f rv Q B A E I N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zpa 4 B y lmu D K hs rv U Q O A j E V I N;exact Zln 18 hk K y lmu O D f rv Q E B A j I N
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.q.hc
  have J:=h.q.hi
  have K:=h.q.hv.1
  have N:=h.cz
  have O:=h.q.hL
  have S:=h.b0
  have U:=high.w2
  have V:=h.so
  have j:=h.q.hv.2
  have m:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩:=h.bucket g
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,M,I,YB⟩|⟨B,M,I⟩|⟨B,M,I⟩|⟨B,M⟩|⟨B,M,I,YB⟩|⟨B,M,I⟩|⟨B,M,I,_⟩|⟨B,M⟩:=one;exact Zaa 9 K h.q.ha B A V j hw S g;exact Zaa 16 K h.q.ha B A V j hw S g;exact Zsy 0 hw B V A f I M E S C av g K n N;exact Zsy 1 J B V A av f M O S C E D g n N;exact Zsy 2 J B V A av f YB M S C E D g n N;obtain R|R:=ubS h.q.hp (by decide) (89);obtain Q|Q:=step53 i (0);exact Zar 7 h.q.he.2 B la A R h.q.ha S K g Q;obtain P|P:=ubS h.q.hp (by decide) (88)
  exact Zah 24 h.q.he.2 B V S A P j h.q.ha K g;obtain x|x:=step53 b (0);obtain YC|YC:=step53 k (165);exact Zak 13 K B V P f j S YC;exact Zsy 7 I O av A B F P x E C f j YC Q N;exact Zln 17 B la A s n I O P g E f K x Q N;obtain ⟨Q,W⟩|Q|⟨Q,W,d,l⟩|⟨Q,W,d,l⟩:=h.ueM high;exact Zln 16 B av A V I O S F Q E R f D J N;exact Zsy 9 s C I O B m E A f R D Q F J N;obtain P|P:=ubS h.q.hp (by decide) (90);exact Zln 15 B V f A P s n I O K S E W g N;obtain x|x:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  exact Zpa 9 s n I O B m E A f P D x ay F J N;exact ZfI 4 B V s n I O S E P f D F J N;exact Zln 24 A d B V J s n I O E K S h.q.he.2 g N;obtain R|⟨R,YA,YH,YG,YF,YE⟩:=h.vCases;obtain ⟨Q,W⟩|⟨Q,W,d,l⟩|⟨Q,W,d,l⟩|⟨Q,W,d,l,YD⟩|⟨Q,W,d,l,YD⟩:=h.ubv high;exact Zsy 11 U av B A lm I M m E f Q F D R N;obtain P|P:=ubS h.q.hp (by decide) (85);exact Zpa 3 lm B m U f P s n I M yn ya F E K N;exact Zln 22 A B W s n I M m E J F P D R N;exact Zpa 8 s n I M B m A lm yn ya E W J F R N;obtain P|P:=ubS h.q.hp (by decide) (85)
  exact Zak 24 K A W lm P f j g;exact Zsy 8 s n I M m B A lm f E P D F R N;exact Zsy 10 W B A lm s n I M m E F f D R N;exact Zln 23 A B U I M YA m E C F YE f J R N;obtain ⟨R,YA⟩|R:=se F B;simp only at YA;exact Zln 25 lm B A U s C YA O m E f D J F N;exact Zln 26 lm R A U s C M O m E f D J F N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsy 3 J A V U av f y O S C n o F D N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsy 4 J A V U av f y O S C n cm F D N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsy 5 J A V U av f y O F S C n o D N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zmz (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):zAc z:=by
 have h:=pay ⟨78873383,59375500,-249999980,57016313,67983802,-124999975,-21856617,0,34471556,225836872,0,23395954,-49549032,4000000002,3434211,0,1193743⟩ ⟨by decide,by decide,by decide,zX4⟩
 dsimp only [zAc,holds,coords,zBG,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qhm:Rules53 .f 128 ⟨17223539,17223539,-18664493,2416580,14354775,-16771215,182479,0,6503999,18664523,516168,2803615,-10432959,0,732120,0,250152⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hL
  have F:=h.q.hv.2
  have J:=h.q.hi
  have K:=h.q.he.1
  have M:=h.q.hr
  have N:=h.pay.pole.1
  have O:=h.q.he.2
  have P:=h.pay.pos
  have Q:=h.limit
  have S:=h.q.hv.1
  have YE:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,o,f,kz,YA,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨E,C,YK,j⟩|⟨E,C⟩|⟨tn71,C⟩:=cost
  obtain U|⟨U,d,YO,YN,YH,YJ⟩:=h.vCases;obtain ⟨D,R⟩|⟨D,R⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩:=h.ucJ;obtain I|I:=ubS h.modT (by decide) (0);exact ZrK 10 E j P C o O uk A I J S D;exact ZrK 20 h.q.hs E f I o re j P C A U J;obtain I|I:=ubS h.q.hp (by decide) (0);obtain G|G:=step53 i (0);exact ZrK 12 M E f re j P C A m D h.bi YE U;exact ZrK 15 j P C N E hz.hw A o g S M G;exact ZrK 11 h.so E j P YE C I O m D A J U;exact ZgH 4 W R E f j P C A m D O J U;exact ZgH 4 W R E f j P C A m D O J U
  exact ZgH 4 W R E f j P C A m D O J U;exact ZgH 5 W V R E f j g C U A O m D;exact ZgH 6 W V R E f j C g O A S m D;obtain D|D:=step53 k (3);obtain I|⟨I,s⟩:=h.neg hz;exact ZrK 14 j I P C N o g kz A un J U;exact ZrK 13 K E o j P C N I A U J un;obtain I|⟨I,s⟩|I:=h.noGPay;obtain ⟨G,x⟩|⟨G,x⟩|⟨G,x,l,YB⟩|⟨G,x,l,YB⟩|⟨G,x,l,YB⟩|⟨G,x,l,YB⟩|⟨G,x,l,YB⟩:=h.ucJ;exact yk 8 YH G;exact Zad 11 K d I x D F U;exact Zak 7 K E I l d D F U;exact Zak 7 K E I l d D F U;exact Zak 7 K E I l d D F U;exact Zak 7 K E I l d D F U
  exact Zak 7 K E I l d D F U;exact yk 8 YH I;exact ZgH 19 j I C E o g U N d A YJ J D;obtain U|⟨U,d⟩|U:=h.noGPay;exact Zaq 4 K E U az h.so hz.hw YE F S;obtain D|⟨D,R⟩:=h.cash67;exact yk 6 U D;exact ZgH 26 C R B av ur U E f M A J K S;obtain ⟨D,R⟩|⟨D,R⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩:=h.ucJ;exact ZgH 3 R U C B E av o f M A K F S;exact ZgH 20 E C U R B Q o g F m A S un;exact ZgH 2 o C V E Q f hz.hw m D B F A S;obtain I|⟨I,s,YD,YC,YG,YF⟩:=h.vCases;obtain G|G|G|⟨G,x⟩|G|G|G:=h.zero67
  exact yk 8 D G;exact gk 0 R G;exact Zlo 12 V C G E f B Q F I A m D M;exact ZgH 23 C x E Q f F I B re A M m D;exact Zlo 11 V G C B E hz.hw F re M A m D I;exact ZgH 11 G C E f g Q F I B A m D M;exact ZgH 15 G C B E f K Q F S A m D M;exact Zlo 6 U C V E B N J s A o K un I;exact ZgH 27 C V B E W f g o M m D A S;obtain I|⟨I,s,YD,YC,YG,YF⟩:=h.vCases;obtain G|G|G|⟨G,x⟩|G|G|G:=h.zero67;exact yk 8 D G;exact gk 0 R G;exact ZgH 25 C G B E Q f F A M m D K S;exact ZgH 24 C x E Q hz.hw re M B F A m D I
  exact Zlo 8 V G C B E hz.hw F re M m D A I;exact ZgH 12 G C E Q f F I B re A m D M;obtain n|n|n|n|⟨n,YI⟩|n|n|n:=h.ucM;exact yk 8 D n;exact gk 0 R n;exact ZgH 17 G V C E f B re m D n A I M;exact ZgH 22 C n E Q hz.hw g re B M A m D I;exact ZgH 21 C YI E f g Q F I B A m D M;exact Zlo 7 V n C B E hz.hw F re M m D A I;exact ZgH 9 n C B E Q re hz.hw M F A m D I;exact ZgH 14 n C B Q E hz.hw g A re M m D I;obtain G|G|G|⟨G,x⟩|G|G|G:=h.zero67;exact yk 8 D G;exact gk 0 R G;exact ZgH 8 G C V E B N A J s o K un I
  exact Zlo 9 V x C E B N A J s o K un I;exact ZgH 7 G C V E B N A J s o K I un;exact ZgH 13 G V C E B N A J s o K I un;exact ZgH 18 G V C E B N A J s o K un I;obtain I|⟨I,s,YD,YC,YG,YF⟩:=h.vCases;obtain G|G|G|⟨G,x⟩|G|G|G:=h.zero67;exact yk 8 D G;exact gk 0 R G;exact ZgH 25 C G B E Q f F A M m D K S;exact ZgH 23 C x E Q f F I B re A M m D;exact Zlo 10 V G C B E re hz.hw M A F m D I;exact ZgH 10 G C B E Q hz.hw g A re M m D I;exact ZgH 16 G C B Q E hz.hw g A re M m D I;exact Zlo 5 U C V E B J N A o K s un I
  have tf:4*(k-r+w)<= -128:=(by omega);obtain U|⟨U,d⟩:=h.neg hz;obtain ⟨D,R⟩|⟨D,R⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩|⟨D,R,W,V⟩:=h.ucJ;obtain I|⟨I,s,YD⟩:=h.fix;exact yk 6 D I;exact ZrK 19 C tf uk YA J P B D A O U s;obtain I|⟨I,s,YD,YC,YG,YF⟩:=h.vCases;obtain G|G:=ubS h.q.hp (by decide) (15);exact Zai 1 S tf YA g G;exact ZrK 18 C P B h.q.hK J G A m D O U I;exact gk 5 U YC R s;exact Zlo 0 tf C h.pay.floor W R h.so B g J YE m D A O;exact Zlo 3 tf C V W R h.so B YE g O m D A J
  exact Zlo 0 tf C h.pay.floor W R h.so B g J YE m D A O;exact Zlo 1 tf C V W R h.so B YE m D A g O J;exact Zlo 2 tf C V W R h.so B g J YE m D A O;obtain D|D:=ubS h.q.hp (by decide) (16);obtain I|⟨I,s⟩:=h.cash67;obtain G|⟨G,x,l,YB,YM,YL⟩:=h.vCases;obtain n|n:=ubS h.q.hp (by decide) (15);exact Zai 1 S tf YA g n;exact ZrK 16 C P B YA J U n A m I O G;exact Zad 24 J tf d g D G;exact Zlo 4 C s av uv g d B tf I A YA J U;exact ZrK 17 C P B m d U D A g O um J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 I M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,U,V,O,N,R,W,S,f,P,Q,n,J,m⟩:=h.basics
  have B:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨C,A⟩|⟨C,A⟩:=cost
  obtain K|K:=hf;obtain D|D:=more (by omega);exact ZmA 10 h.so A D B F R M h.q.he.1 h.b0 h.pay.pole.1 P Q K E J I;exact Zny 16 C A D h.so B F h.b0 M O N h.q.hv.2 E J I;obtain D|D:=more (by omega);exact ZmA 11 h.so A C D B F h.q.he.1 R h.q.hv.1 h.b0 h.pay.pole.1 P Q E J I;exact Zny 16 C A D h.so B F h.b0 M O N h.q.hv.2 E J I;exact Zny 15 C h.so A B F h.b0 O N M her J gr I E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W V hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,n,s,uk,l,ue,d,g,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.hc
  have F:=h.q.he.1
  have N:=h.so
  have O:=h.b0
  have U:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step W
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨J,Q⟩|⟨J,Q,S,R⟩|⟨J,Q,S,R⟩|⟨J,Q,S⟩:=eqn;obtain D|D:=nu;exact ZjZ 27 N hk D Q A hL F s h.q.hv.1 O B d g J E C W;exact ZiX 21 N hk Q A O hL V f n U E D C J W;obtain D|D:=nu;exact ZeE 0 N hk D R A Q F s h.q.hv.1 O B d g J E C W;exact ZiX 22 N hk R A O Q V f n U E D C J W;obtain D|D:=nu;exact ZeE 1 N hk D R A Q F s h.q.hv.1 O B d g J E C W;obtain K|⟨K,j⟩:=h.cash67;obtain P|P:=ubS h.q.hp (by decide) (31)
  exact ZiX 24 N hk R A O Q f K E U D P h.q.he.2 J W;exact Zny 13 N hk R A O Q V P F f K E I C;exact ZiX 23 N hk R A n V F D C O Q K E J W;obtain D|D:=nu;obtain K|⟨K,j,YH,YG,YF,YB⟩:=h.vCases;exact ZeE 2 h.q.hs hk lmu D S A F l h.q.hr C B d g I E K;exact ZmA 9 hk lmu D N S A O V B I j E rv K C YB;obtain K|⟨K,j⟩:=uca nuq;exact ZiX 25 N hk S A O J V f n U E D C K I;obtain P|⟨P,x,YE,YD,YC,YA⟩:=h.vCases;exact Zny 17 h.q.hs hk S A J F B E l C h.q.hr I P;exact Zny 14 N hk S A O J V B E I C rv P YA
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain J|J:=nu;exact ZmA 20 h.q.hs y N lmu J hs s O A F h.q.hr B C un o I;obtain D|⟨D,m⟩:=uca nuq;exact ZiX 20 N hk y A O lmu V f n U o J D I C;obtain K|K:=ubS h.q.hp (by decide) (0);exact Zid 4 h.q.hs hk K l rv J y A D m B o I C;obtain P|⟨P,x⟩:=h.cash67;exact ZiX 19 N hk y A O D m V K F o I f P C;exact ZmA 18 x s hk uk n V K y A D m P o I C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.hc
  have F:=h.pay.pos
  have I:=h.q.he.1
  have J:=h.pay.pole.1
  have N:=h.q.hi
  have O:=h.q.hL
  have Q:=h.q.hv.2
  have S:=high.w2
  have j:=h.b0
  have YB:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,g⟩|⟨E,g⟩|⟨E,g⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,K,M,YE⟩|⟨D,K,M⟩|⟨D,K,M⟩|⟨D,K⟩|⟨D,K,M,YE⟩|⟨D,K,M⟩|⟨D,K,M,_⟩|⟨D,K⟩:=one;exact Zaa 8 B h.q.ha D A h.so Q hw j hg;exact Zaa 15 B h.q.ha D A h.so Q hw j hg;exact ZmA 13 hw l h.so D A M F K J av C j yn ya hg B;exact ZmA 5 D la A K F av yn ya O N B J C I j hg;obtain R|R:=ubS h.q.hp (by decide) (51);exact ZmA 12 l la D R A YE F K av yn ya J C B j hg;exact ZiX 12 D h.so x av A YE F K j l R I C E N;obtain R|⟨R,d,YS,YR,YQ,YO⟩:=h.vCases
  obtain P|P:=ubS h.q.hp (by decide) (44);exact ZmA 7 D la P A M F O Q x av yn ya C B j hg;obtain W|⟨W,U⟩:=h.cash67;obtain f|f:=step53 k (83);exact Zny 12 D h.so l P M F O C x W E j f B;exact ZmA 6 D A M F O I hg C x yn ya W f N R;exact ZiX 14 D h.so av A M O F E j W C R P I N;exact ZiX 13 D h.so A M O F l Q J C j N hg d YO;obtain R|⟨R,d⟩:=h.cash67;obtain P|⟨P,o,YC,YA,YL,YN⟩:=h.vCases;obtain ⟨W,U⟩|⟨W,U,s,n⟩|⟨W,U,s,n⟩|⟨W,U,s,n,YI⟩|⟨W,U,s,n,YI⟩:=h.ubv high;exact yk 8 R W
  obtain f|f:=ubS h.q.hp (by decide) (42);obtain V|V:=step53 p (373);exact ZbP 8 YB n f D U A V Q B E;exact ZmA 15 M D V K A x R C lm f YB hg yn ya P;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain m|m:=step53 p (399);exact ZmA 21 n D l A f M K C x R m B V ay E;exact ZmA 16 M m D K A V ay C x R E f I N P;obtain ⟨m,YJ⟩|m|⟨m,YJ,YM,YF⟩|⟨m,YJ,YM,YF⟩:=h.ueM high;exact yk 8 R m;exact Zac 4 ya V m;exact ZmA 19 s YF D U A M N K x R C V ya E P;exact ZmA 14 U YF D s A M N K x R C V ya E P
  obtain f|f:=ubS h.q.hp (by decide) (42);exact Zal 13 YB lm U P f h.q.ha hg;obtain ⟨V,YH⟩|V|⟨V,YH,YK,YG⟩|⟨V,YH,YK,YG⟩:=h.ueM high;exact yk 8 R V;exact ZaC 14 N U s A f E P V;exact ZiX 17 A YG D YK M U N K x R C YH E P;obtain m|m:=ubS h.q.hp (by decide) (52);exact Zid 0 high.w5 YG D A lm U f M K C x R E P;exact ZiX 26 M h.pay.floor A K D high.w5 C x R m U N E P;exact Zid 1 U n D A lm M K C l I x R B E;exact Zid 1 U n D A lm M K C l I x R B E
  obtain ⟨W,U⟩|⟨W,U,s,n⟩|⟨W,U,s,n⟩|⟨W,U,s,n,YI⟩|⟨W,U,s,n,YI⟩:=h.ubv high;exact yk 8 R W;exact ZiX 18 A n D S M o K l Q J C E YN P;exact Zag 9 YB s S N o P;exact Zad 0 l S U o P;exact Zad 0 l S U o P;exact Zid 8 S d av D A lm M K R l C I N E;obtain ⟨R,d⟩|R:=se E D;simp only at d;obtain ⟨P,o⟩|⟨P,o,YC,YA⟩|⟨P,o,YC,YA⟩|⟨P,o,YC,YA,YL⟩|⟨P,o,YC,YA,YL⟩:=h.ubv high;exact Zid 5 S o h.pay.floor av D A lm d O l Q C B E;exact Zid 3 YC YA A D S d O l Q C x P E B;exact ZiX 27 high.w5 lm YA D A S Q d O YB C x P E
  exact Zid 2 o YA D A lm d O C l I x P B E;exact Zid 2 o YA D A lm d O C l I x P B E;exact ZiX 15 A h.pay.floor x av lm R S K O l C Q E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YD|⟨YD,YP⟩|YD:=hb2 E;exact ZmA 17 YD la A y F av yn ya O N B J I j g E;exact ZmA 8 YD la A y F av yn ya YP N B J I j g E;exact ZiX 16 A h.pay.floor x av lm YD S y O g E l Q B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zid 6 S la A lm av y O F j J un I N cm E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zid 7 S la A y F av x O E j J I N B g
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xTw (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):xBw z:=by
 have h:=pay ⟨17223539,17223539,-18664493,2416580,14354775,-16771215,182479,0,6503999,18664523,516168,2803615,-10432959,0,732120,0,250152⟩ ⟨by decide,by decide,by decide,qhm⟩
 dsimp only [xBw,holds,coords,xFL,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qhh:Rules53 .f 128 ⟨97895237,97895237,-95070155,20774868,56418230,-77192957,-4953427,0,25929713,117201704,1409826,16789654,-41092965,0,2793550,0,997295⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,S,uv,av,uk,ur,l,yn,g,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hi
  have C:=h.q.hv.1
  have F:=h.q.hL
  have I:=h.limit
  have K:=h.pay.pos
  have M:=h.q.hr
  have Q:=h.q.he.1
  have V:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,P,J,kz,d,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨E,D,YA,R⟩|⟨E,D⟩|⟨tn71,D⟩:=cost
  obtain ⟨O,U⟩|⟨O,U⟩|⟨O,U,j,n⟩|⟨O,U,j,n⟩|⟨O,U,j,n⟩|⟨O,U,j,n⟩|⟨O,U,j,n⟩:=h.ucJ;exact Zql 6 h.b0 h.so E J P l R K D A m O B;obtain N|N:=ubS h.q.hp (by decide) (0);obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zql 7 h.b0 h.so E J P re R K D A S m B;exact Zcz 15 I G g E J P re R K D A S m B;exact Zql 9 Q E J P N R K D A S m B;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZaQ 8 j U E J R K D x V S O A B;exact Zcz 13 E U J R K D C S O A V N g B
  exact ZaQ 8 j U E J R K D x V S O A B;exact ZaQ 8 j U E J R K D x V S O A B;exact ZaQ 9 j n U E J R D x S O A V B;exact ZaQ 10 j n U E J R x D S O A V B;obtain O|⟨O,U⟩|O:=h.noGPay;exact Zaq 4 Q E O az h.so hz.hw h.b0 h.q.hv.2 C;exact ZaQ 6 U h.pay.floor D F E J h.q.hv.2 av P A Q M C;obtain ⟨N,W⟩|⟨N,W⟩|⟨N,W,s,f⟩|⟨N,W,s,f⟩|⟨N,W,s,f⟩|⟨N,W,s,f⟩|⟨N,W,s,f⟩:=h.ucJ;exact ZaQ 7 W O D F E J h.q.hv.2 av P M A Q C;exact ZaQ 15 E O D W F A I P x V B S m;exact ZaQ 5 P D f E I J hz.hw F A B S m C
  obtain G|G|G|⟨G,o⟩|G|G|G:=h.zero67;exact yk 8 N G;exact gk 0 W G;exact ZaQ 18 D G F E I S N A J Q B C M;exact ZaQ 17 D o F E I A J P Q B S C m;exact ZaQ 11 J f G D E hz.hw P F A B C S m;exact ZaQ 13 G D F E I A J P Q B S C m;exact ZaQ 14 G D E J P S m F I C A B M;exact Zcz 14 yn g D f E s J P re F S N A B;obtain G|G|G|⟨G,o⟩|G|G|G:=h.zero67;exact yk 8 N G;exact gk 0 W G;exact ZaQ 18 D G F E I S N A J Q B C M;exact ZaQ 16 D o F E I J P S m A B C M;exact ZaQ 19 f G D F E J P l S N A B M
  exact ZaQ 12 G D F E I J P C S m A B M;exact ZaQ 14 G D E J P S m F I C A B M;obtain G|G|G|⟨G,o⟩|G|G|G:=h.zero67;exact yk 8 N G;exact gk 0 W G;exact ZaQ 18 D G F E I S N A J Q B C M;exact ZaQ 16 D o F E I J P S m A B C M;exact ZaQ 20 f G D E J P F l S N A B M;exact ZaQ 12 G D F E I J P C S m A B M;exact ZaQ 14 G D E J P S m F I C A B M
  have tf:4*(k-r+w)<= -128:=(by omega);obtain O|O:=ubS h.q.hp (by decide) (15);exact Zai 1 C tf d x O;obtain N|N:=ubV hb0 (by decide) (-2);exact Zql 5 uv D N x kz S uk d F K A B;exact Zql 8 h.b0 h.so D N S uv kz x O K F A B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 I N hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,S,V,J,O,R,W,U,f,P,Q,n,K,m⟩:=h.basics
  have B:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨C,A⟩|⟨C,A⟩:=cost
  obtain M|M:=hf;obtain D|D:=more (by omega);exact Zqh 19 h.so A D B F J R N M h.q.he.1 h.b0 P Q K E I;exact ZfI 20 C A D h.so F B J O N h.q.he.2 h.b0 K E I;obtain D|D:=more (by omega);exact Zqh 20 h.so A C D B F R h.b0 J S P Q K h.q.he.1 E I;exact ZfI 20 C A D h.so F B J O N h.q.he.2 h.b0 K E I;exact ZfI 19 C h.so A F B J O N her h.b0 K gr I E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,W,g,R,m,n,l,o,x,j,V,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have F:=h.q.hc
  have K:=h.so
  have N:=h.b0
  have S:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step U
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,J⟩|⟨E,J,P,O⟩|⟨E,J,P,O⟩|⟨E,J,P⟩:=eqn;obtain D|D:=nu;exact Zdy 23 D hk K J A hL R n Q E F S N j V U C;exact Zsz 13 hk K J A Q m R B hL N F D E C U;obtain D|D:=nu;exact Zdy 21 D hk K A O J n E F N R W j V S C U;exact Zsz 14 hk K O A Q m R B J N F D E C U;obtain D|D:=nu;exact Zdy 22 D hk K A O J n E F N R W j V S C U;exact Zsz 15 hk K O A Q m R B J N F D E C U;obtain D|D:=nu;exact Zdy 20 hk lmu D K P A Q rv j V N B I F o W C
  obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZfI 21 h.q.hs hk P o Q rv h.q.hr A E B F I C;exact Zqh 17 hk K P A R x Q rv E N h.limit f V F I C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact Zqh 18 K y lmu E hs n A h.q.hr N h.q.hK B s S C W I;obtain D|⟨D,d⟩:=uca nuq;exact Zsz 12 hk K y A lmu R Q m W N E D s I C;exact ZnR 7 h.q.hs K hk y E o rv Q A D N B s I C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have C:=h.q.hv.1
  have F:=h.pay.pos
  have J:=h.q.hi
  have K:=h.q.he.1
  have N:=h.pay.pole.1
  have P:=h.q.hL
  have R:=high.w2
  have W:=h.b0
  have YA:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,YB⟩|⟨D,YB⟩|⟨D,YB⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,I,O,o⟩|⟨E,I,O⟩|⟨E,I,O⟩|⟨E,I⟩|⟨E,I,O,o⟩|⟨E,I,O⟩|⟨E,I,O,_⟩|⟨E,I⟩:=one;exact Zaa 8 C h.q.ha E A YA h.q.hv.2 hw W hg;exact Zaa 15 C h.q.ha E A YA h.q.hv.2 hw W hg;exact Zsz 23 la f YA V s E A hw O F I B W hg C;obtain M|M:=ubS h.q.hp (by decide) (57);exact Zsz 7 E la f A M I F P B N W s un C hg;exact Zsz 6 E YA A s V F I P W B D f M K J;obtain M|M:=ubS h.q.hp (by decide) (51);obtain Q|Q:=step53 e (0);exact Zam 16 C E YA f W A h.q.ha hg M Q
  obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zsz 8 E la A F o s C V I B J N W hg Q;exact Zqh 23 o F I V s YA E A M h.q.he.2 B C W S ya hg;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqh 22 o F I E V s B A Q ay f M K D J;obtain S|S:=step53 k (77);exact ZfI 18 E YA f M o F I B V um D W S C;exact Zsz 22 s A E V uv M f o F I B S D J;obtain M|M:=ubS h.q.hp (by decide) (44);exact Zsz 10 E la f A M O F P B N W s un C hg;obtain Q|Q:=step53 k (83)
  exact Zsz 11 E V s A YA f M O P F B D W Q C;obtain S|S:=step53 e (0);exact ZnR 0 O P F V s A E M f S B D Q J;exact Zsz 9 E YA A s V F O P W B D h.q.hv.2 M J S;obtain ⟨M,U⟩|⟨M,U,g,d⟩|⟨M,U,g,d⟩|⟨M,U,g,d,YI⟩|⟨M,U,g,d,YI⟩:=h.ubv high;exact ZnR 11 R U h.pay.floor s E A lm O I f J B K D;obtain Q|Q:=ubS h.q.hp (by decide) (42);exact Zqh 24 g d E R A Q O I V M B yn ya D C;obtain S|S:=step53 p (399);obtain ⟨j,n⟩|j|⟨j,n,YE,l⟩|⟨j,n,YE,l⟩:=h.ueM high;exact Zar 13 h.q.he.2 U S n E A Q un M D
  exact ZnR 8 d E f A Q O I V M B S j C D;exact ZnR 6 g f l E U A O I S V M B n D;exact Zsz 21 f l g E U A O I S V M B n D;obtain ⟨j,n⟩|j|⟨j,n,YE,l⟩|⟨j,n,YE,l⟩:=h.ueM high;exact yk 8 M j;obtain YG|YG:=step53 e (0);obtain YF|YF:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zsz 26 O S I E V M B A j Q f C D J;exact Zac 4 ya YF j;exact Zsz 27 O d I E B V A j J uv un Q D YG;exact Zsz 18 A U l E g f O I V M B D n J;exact Zsz 19 A U l E g f O I V M B D n J;obtain Q|⟨Q,m,YD,x,YH,YK⟩:=h.vCases
  exact Zqh 21 O d I E A lm yn ya V M U B J D Q;exact Zag 9 h.q.he.2 g R J m Q;exact ZnR 3 U d E A lm O I f C V M B K D;exact ZnR 3 U d E A lm O I f C V M B K D;obtain ⟨M,U⟩|M:=se D E;simp only at U;exact ZnR 9 R h.pay.floor E A lm f s U P V N B D K;obtain ⟨Q,m⟩|⟨Q,m,YD,x⟩|⟨Q,m,YD,x⟩|⟨Q,m,YD,x,YH⟩|⟨Q,m,YD,x,YH⟩:=h.ubv high;exact ZnR 12 R m h.pay.floor s M A lm I P f J B K D;exact Zsz 24 m x A M R I P V Q B J K C D;exact ZnR 2 high.w5 lm x A M R m I P V Q B J D;obtain S|S:=ubS h.q.hp (by decide) (43)
  exact ZnR 5 m x M A lm S f I P V Q B D C;exact Zsz 25 I x P A V Q B M high.w5 f J S K D;exact ZnR 4 m x M A lm I P f C V Q B K D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsz 17 A la R y F P s V N C W YB D K J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YC|⟨YC,YJ,YL⟩|YC:=hb3 D;exact ZnR 1 YC la A F y P s C V J N cm W K D;exact Zsz 16 A YC R lm s y F V cm D YJ N K J;exact ZnR 10 R h.pay.floor YC A lm f s y P V N cm D K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zsz 20 YA la s R A lm y P F D W N J YB K
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xSt (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):xF4 z:=by
 have h:=pay ⟨97895237,97895237,-95070155,20774868,56418230,-77192957,-4953427,0,25929713,117201704,1409826,16789654,-41092965,0,2793550,0,997295⟩ ⟨by decide,by decide,by decide,qhh⟩
 dsimp only [xF4,holds,coords,xBd,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qcG:Rules53 .p 512 ⟨35563611,24194248,-30864034,5972409,18959802,-24932071,-6081609,0,4000000010,83738032,627115,4256357,-8962075,14891,354062,643842,935737⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.q.hL
  have F:=h.q.hX
  have G:=h.bi
  have I:=h.q.he.1
  have J:=h.cz
  have K:=h.pay.pos
  have N:=h.limit
  have P:=h.q.hi
  have Q:=h.q.hv.2
  have U:=h.q.hr
  have s:=h.q.he.2
  have YA:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,m,R,kz,YC,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨C,D,O,f⟩|⟨C,D,O,f,YF⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D,O⟩|⟨C,D⟩:=cost
  obtain M|⟨M,l⟩:=h.cash67;obtain W|⟨W,YE,YM,YL,YK,YJ⟩:=h.vCases;obtain ⟨V,S⟩|⟨V,S⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩:=h.ucJ;exact yk 8 M V;obtain n|n:=step53 i (0);exact ZnS 12 h.q.hs C R re J D K O f x M W G h.b0 A;obtain YD|YD:=step53 k (-1);exact ZnS 7 J D K O f YA h.so C uk d n U B YD A;exact ZnS 8 J D K O f x M d Q C U G YD n A;exact ZnT 23 o S C R J D K O f x M W s G P A;exact ZnT 22 o S C R J D K O f x M d B G P A;exact ZnT 23 o S C R J D K O f x M W s G P A
  exact ZnT 24 o j S C R d G J K D O f x M B A;exact ZnT 21 h.so o j S C R d G J D O f x M B A;exact ZnS 6 J D K O f YA C G m un d kz P W A;exact ZnS 10 kz C R m ue J D K O f G P un M A;exact ZnS 11 kz C R m ue f D K O YF G P un YA A;obtain ⟨M,l⟩|⟨M,l⟩|⟨M,l,YB,g⟩|⟨M,l,YB,g⟩|⟨M,l,YB,g⟩|⟨M,l,YB,g⟩|⟨M,l,YB,g⟩:=h.ucJ;exact Zrw 26 J E l h.pay.floor F m C R U yn ya D G d I B A;exact ZnT 18 C rb l J N U E F D G d B I x M A;exact ZnT 19 m g N C R hz.hw J E F D x M G Q B A;exact ZiY 2 J E g F C R G N d m s D x B un A
  exact ZiY 1 J E g F D C YB R U x M G d I B A;obtain W|⟨W,YE⟩|W:=h.noGPay;exact Zae 10 I C W az h.so hz.hw h.b0 Q B;exact yk 8 M W;obtain V|⟨V,S,o,j,YI,YH⟩:=h.vCases;obtain n|n|n|⟨n,YG⟩|n|n|n:=h.zero67;exact yk 8 M n;exact gk 0 l n;exact ZnT 27 J E n N C R U F D x M G d I B A;exact ZnT 26 J E YG F D C R I N x M U G Q B A;exact ZiY 13 g n J E F D x M C R I G Q U B A;exact ZiY 4 J n E F D N x M C R I G Q U B A;exact ZiY 5 J n E F N D x M C R I G Q U B A;exact ZiY 8 W g C J E F D YA G P m I S un V A
  exact ZiY 12 rb g C J E F N m d uv D x G P un A;exact ZiY 6 D rb h.pay.floor az E F O C R m um G d I B A;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (515);obtain W|⟨W,YE⟩|W:=h.noGPay;exact ZbE 3 I ay M W az C hz.hw Q B;exact ZnT 25 J E YE h.pay.floor F av D m C R U G d I B A;obtain ⟨V,S⟩|⟨V,S⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩|⟨V,S,o,j⟩:=h.ucJ;exact ZiY 11 az S W av m C R J E F D I G Q B A;exact ZiY 7 C W S J E F N m G d P uv D x un A;exact ZnT 20 m j N C R hz.hw J E F D x V G Q B A
  exact ZiY 3 J E j F C R G N d m s D x B un A;exact ZiY 0 J E j F D C o R U x V G d I B A;exact ZiY 9 W j C J E F N m d uv D x G P un A;exact ZiY 10 W j C J E F N m d uv D x G P un A;exact Zrw 27 J E F h.pay.floor D h.so R G N d s x um B M ya A;exact ZnS 5 J E K D O x uk C YC kz d s G P A;exact ZnS 9 D E F K O x uk C YC kz d s G P A;obtain M|M:=ubS h.q.hp (by decide) (127);exact Zai 10 B C YC d M;exact ZnS 4 uv D C x uk kz d M J E F K G P A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M O hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,o,Q,P,m,R,j,n,s,W,f,g,N,d⟩:=h.basics
  have C:=h.q.he.1
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hX
  have K:=h.pay.pole.1
  have S:=h.cz
  have U:=h.bi
  have V:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩:=ucN cost hp
  obtain E|E:=hf;exact Zsx 2 S V A h.so j P K J D U E O I C N M;exact ZrM 11 B A h.so E S V J D R h.q.hv.1 U K W f I C N M;exact Zsx 4 A h.so S V J D F U P Q O I gr C N M;obtain E|E:=hf;exact Zsu 26 B h.so S A J D F U P Q O E I C N M;exact ZrL 16 B ef R E S A J D F U K gr O I C N M;exact ZiZ 2 S V J h.pay.floor R A P Q B U hw gr O C I N M
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U m hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,o,j,d,V,x,n,l,W,f,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.q.hc
  have O:=h.cz
  have P:=h.bi
  have R:=h.so
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step U
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,J⟩|⟨F,J,N,Q⟩|⟨F,J,N,Q⟩|⟨F,J,N⟩:=eqn;obtain E|E:=nu;exact ZpF 3 E R hs O hL A hX J V S F P D B W f U C I;exact ZiZ 3 O hL A R hs hX J P j o m E D F U C I;obtain E|E:=nu;exact ZpF 4 E R hs O J A N Q V S F P D B W f U C I;exact ZiZ 4 O J A R hs N Q P j o m E D F U C I;obtain E|E:=nu;exact ZpF 5 E R hs O J A N Q V S F P D B W f U C I;exact ZiZ 5 O J A R hs N Q P j o m E D F U C I;obtain E|E:=nu
  exact ZrM 10 n lmu xmu E V x h.q.hs hs rv O A K N P D B C I;exact Zsx 3 O F A h.q.hs hs J N B n h.q.hr P K m C D I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZpF 6 F R hs O lmu y xmu hX A V S P D B W f C s K;exact ZiZ 6 O lmu A R hs xmu y F rv n j B P D C s K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.he.1
  have I:=h.pay.pos
  have J:=h.q.hL
  have M:=h.q.hX
  have O:=h.cz
  have Q:=h.bi
  have S:=h.q.hi
  have W:=high.w2
  have f:=h.pay.pole.1
  have m:=h.so
  have s:=h.b0
  have YA:=h.q.hv.2
  have YD:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,YB⟩|⟨K,YB⟩|⟨K,YB⟩:=h.bucket hg
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,F,P,g⟩|⟨E,F,P⟩|⟨E,F,P⟩|⟨E,F⟩|⟨E,F,P,g⟩|⟨E,F,P⟩|⟨E,F,P,_⟩|⟨E,F⟩:=one;exact Zaa 10 B YD E A m YA hw s hg;exact Zaa 17 B YD E A m YA hw s hg;obtain U|U:=ubS h.q.hp (by decide) (255);exact Zah 10 h.q.he.2 E m s A U YA YD B hg;exact ZaC 0 B n E m YA U hw s;obtain U|U:=ubS h.q.hp (by decide) (230);exact ZrM 2 E m n A U O J M I F s f av yn ya B hg C;exact ZrL 17 E m A av d O J M I F Q K n U S D C;obtain U|U:=ubS h.q.hp (by decide) (204)
  exact ZrM 4 E m n A U O F I P g s f av yn ya B hg C;obtain N|⟨N,R⟩:=h.cash67;obtain V|V:=step53 k (307);exact Zsu 27 E m U n O F I P g d N K s V B C;exact ZrM 3 E A O F I P g hg d N yn ya Q n D V S C;exact ZrL 18 E m av A O I K F P g n N Q U S D C;obtain U|U:=ubS h.q.hp (by decide) (179);obtain N|N:=step53 i (0);obtain V|V:=step53 e (0);exact Zan 5 B m E s A YD N hg U V;exact ZrL 19 E A la O J I F av B P d f Q s hg V C;obtain V|V:=ubS h.q.hp (by decide) (178)
  exact Zah 25 h.q.he.2 E m s A V YA YD B hg;exact ZrL 20 E m A av d O J I F P Q K V n B N C;obtain N|⟨N,R⟩:=h.cash67;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZrM 7 O J I F P E d N Q A V ay n K U D S C;obtain x|x:=step53 k (333);exact Zsx 1 E m U n O J I F P d N K s x B C;exact ZrM 5 E A O J I F P hg d N V ya Q n D x S C;obtain V|⟨V,YG,YF,YI,YH⟩:=h.uCases;obtain x|x:=ubS h.modT (by decide) (0);exact Zac 2 N x V;exact Zsx 0 E m O J I F P Q x V n K S U D C
  obtain x|x:=ubS h.q.hp (by decide) (180);exact ZrL 21 E m n A x O J I F P s N uv B hg YF C;exact ZrL 22 E R A m O J F P N s uv S K x B D C;obtain U|⟨U,YE,YN,YM,YL,YJ⟩:=h.vCases;obtain ⟨N,R⟩|⟨N,R,o,j⟩|⟨N,R,o,j⟩|⟨N,R,o,j,YC⟩|⟨N,R,o,j,YC⟩:=h.ubv high;exact ZiZ 10 W R h.pay.floor av E A l O F M P Q n B K D C;exact ZiZ 0 R j E A W O M Q n F P d N B K D C;exact ZrM 8 O j E A l yn ya F M P d N Q R S K U C;exact ZiZ 7 R j E A l O M F P d N Q n B K D C;exact ZiZ 7 R j E A l O M F P d N Q n B K D C
  exact ZrL 23 A h.pay.floor E W O M F P YE f Q K YJ n S U C;obtain ⟨U,YE⟩|U:=se K E;simp only at YE;obtain ⟨N,R⟩|⟨N,R,o,j⟩|⟨N,R,o,j⟩|⟨N,R,o,j,YC⟩|⟨N,R,o,j,YC⟩:=h.ubv high;exact ZrM 12 W R h.pay.floor av E Q n l A O J M yn ya F K D C;obtain V|V:=ubS h.q.hp (by decide) (170);exact ZrM 6 l j E Q W n V O J M F hg d N yn ya B C;exact ZrL 27 A j E R O J M F d N Q n V D S K C;obtain V|⟨V,YG,YF,YI,YH,YK⟩:=h.vCases;exact ZrM 9 O j E A l yn ya J M F d N Q R S K V C;exact Zag 9 h.q.he.2 o W S YG V
  exact ZiZ 8 R j E A l O J M F d N Q n B K D C;exact ZiZ 8 R j E A l O J M F d N Q n B K D C;obtain ⟨N,R⟩|⟨N,R,o,j⟩|⟨N,R,o,j⟩|⟨N,R,o,j,YC⟩|⟨N,R,o,j,YC⟩:=h.ubv high;exact ZrM 13 W R h.pay.floor av U Q n l A O J M yn ya F K D C;exact ZiZ 1 R j U A W O J M Q n F d N B K D C;exact ZiZ 11 W R j l U high.w5 n O J M F d N Q S K C;exact ZiZ 9 R j U A l O J M F d N Q n B K D C;exact ZiZ 9 R j U A l O J M F d N Q n B K D C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrL 24 A m W l av O J M I y f Q S un D YB K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrL 25 A m W l av O J M I y f Q S un D cm K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrL 26 A m W l av O J cm M I y f Q S un D YB
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qzw (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):qIe z:=by
 have h:=pay ⟨35563611,24194248,-30864034,5972409,18959802,-24932071,-6081609,0,4000000010,83738032,627115,4256357,-8962075,14891,354062,643842,935737⟩ ⟨by decide,by decide,by decide,qcG⟩
 dsimp only [qIe,holds,coords,qFM,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qdo:EvenRules53 256 ⟨91179914,74523483,-114344306,32576208,24596070,-57172138,-32771126,5000571,8370095,65834332,0,20063341,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,O,um,N,uv,av,x,ur,ue,V,s,R,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.he.2
  have C:=h.q.hi
  have G:=h.pay.pole.1
  have K:=h.bi
  have P:=h.so
  have o:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,W,Q,d,m,U,ar⟩:=h.noG hz
  obtain J|J|J:=cost
  obtain I|⟨I,YB,YA,l,g,n⟩:=h.vCases;obtain ⟨M,F⟩|⟨M,F⟩|⟨M,F,L,S⟩|⟨M,F,L,S⟩|⟨M,F,L,S⟩|⟨M,F,L,S⟩|⟨M,F,L,S⟩:=h.ucJ;exact ZbJ 25 x I W Q J U V A R K C M;obtain D|D:=ubS h.q.hp (by decide) (0);obtain E|E:=step53 i (0);exact ZbJ 21 h.q.hr V J Q D A h.q.hv.1 K o N O;obtain f|f:=step53 k (-1);exact ZbJ 24 x A R F P J j h.q.hv.1 h.q.hK h.q.hr G E;exact ZbJ 19 V W A K J D G j h.q.hv.2 f E;exact ZbJ 14 J F P o R A D B C N I O;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 B L D J F
  obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZbJ 17 F J D A K U C N E R O I;exact ZbJ 16 F J P A o E s C I N B O;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 B L D J F;obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZbJ 17 F J D A K U C N E R O I;exact ZbJ 23 E P K A Q D I B C N O;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 B L D J F;obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZbJ 17 F J D A K U C N E R O I
  exact ZbJ 13 J E P o A D B C N I O;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 B L D J F;obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZbJ 17 F J D A K U C N E R O I;exact ZbJ 13 J E P o A D B C N I O;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 B L D J F;obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZbJ 17 F J D A K U C N E R O I;exact ZbJ 18 F P Q K E s I A C B N O;exact ZbJ 20 V n A J P K G j d I C;exact ZbJ 22 h.q.he.1 hz.hw Q J N U V R A K C G
  exact ZbJ 15 P V J m N o A j B C G
 ·intro k r e w a H G c b v i p T u h lev hb0 I J hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,U,V,N,S,s,W,O,f,F,R,o,n,m⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.hc
  have M:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain L|⟨L,d,Q,P,x,K⟩:=h.vCases
  obtain B|B:=ubV hb0 (by decide) (0);exact ZsA 19 B I F h.q.hs O h.q.hr D h.q.he.1 h.bi C A L;exact ZsA 5 h.so I F B hw N D h.q.he.1 h.bi C A L;obtain B|B:=ubV hb0 (by decide) (0);obtain E|E:=step53 k (1);exact ZsA 17 I F K D h.bi J A Q P E M C;exact ZsA 16 I F K D B h.so h.bi J A E M C;exact ZsA 6 h.so I F B hw K D h.bi J A M C
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,uv,av,uk,ur,ue,m,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.hc
  have E:=h.q.hi
  have I:=h.q.he.1
  have J:=h.bi
  have L:=h.q.hv.1
  have P:=h.q.hv.2
  have R:=h.q.ha
  have S:=h.so
  have W:=h.b0
  have f:=high.w2
  have s:=high.w5
  have l:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain V|⟨V,x,Z2,Z3,Z4,Z5⟩:=h.vCases
  obtain M|M:=ubV hb0 (by decide) (2);obtain D|D:=ubS h.q.hp (by decide) (102);obtain F|F:=step53 i (0);exact ZsA 20 M la B D m R U cm L A W F o;exact ZoZ 23 B m la M S j L U cm W o F A;obtain F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩:=h.bucket o;obtain K|K:=ubV hb0 (by decide) (1);exact ZsA 11 hw j S K B U m C R W L A o;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsA 25 U C J K A B N ay D I E V F;exact ZsA 21 M o N S U W C D I E A V;exact ZsA 12 hw j S M B U m g R W L A F
  exact Zaa 26 L R S B P M hw W F;exact Zaa 27 L R S B P M hw W F;obtain D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩:=h.bucket o;obtain F|F|F:=high.step66 (0) E I A;obtain K|K:=ubS h.q.hp (by decide) (85);obtain N|N:=step53 i (0);obtain Q|Q:=step53 e (0);exact Zab 6 R lm N o K Q;obtain O|O:=step53 k (213);exact Zak 3 B lm M Q D N O;exact ZsA 24 U m C B lm K D Q J W A O V;obtain Q|Q:=ubS h.q.hp (by decide) (84);exact Zaj 7 l lm Q P L R o;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact ZsA 15 C J M B Q j L U un O ay D N;exact ZaB 22 l lm K P L O ya o;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsA 26 U C J M B K j L A N ay D E;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain O|O:=step53 i (0);obtain d|d:=step53 k (213);exact Zaa 2 L j lm B M D O d;obtain YA|YA:=ubV hb0 (by decide) (3);exact ZoZ 25 B YA U N ay C D I A d J W V;exact ZsA 18 N U YA F A K C I J O D V;exact ZsA 27 U C J M B K j L A Q ay D O;obtain O|O:=step53 i (0)
  obtain d|d:=ubS h.q.hp (by decide) (86);exact Zql 3 s U M F B d C Q ya J O D V;exact ZsA 23 U B M F A ay C J O d I D V;exact Zql 2 U ay B C M s J K A j P D O;obtain K|K:=ubS h.q.hp (by decide) (85);obtain N|N:=step53 i (0);obtain Q|Q:=step53 e (0);exact Zab 6 R lm N o K Q;obtain O|O:=ubS h.q.hp (by decide) (84);exact Zab 20 l lm O R N o;exact ZsA 13 C m M A B J W av D O Q F un;exact ZsA 10 av m M B lm F C J A j P D N;exact ZsA 14 C m J M A B K I E av D F un
  obtain K|K:=ubS h.q.hp (by decide) (86);obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zac 14 ay N F;obtain Q|Q:=step53 i (0);obtain O|O:=step53 e (0);exact Zab 10 o lm F Q K O;exact ZsA 0 B M s U N F J W C A D O V;exact ZoZ 27 B M s U N F C J A j D P Q;obtain N|N|N:=high.step66 (1) E I A;exact ZsA 22 U B M N A ay C J K j E V D;exact Zql 0 U C ay J M A B N K I E V D;obtain Q|Q:=ubS h.q.hp (by decide) (87);exact ZsA 9 j J s M B Q U ay C A D N V
  exact Zql 1 U ay B C M s J E Q I A D V;exact ZsA 3 lm m B f S J U n D I V E A;exact ZsA 4 lm m B f S J U cm D I V E A;exact ZsA 8 S J av B lm cm n m R I E A V;obtain M|M:=ubV hb0 (by decide) (3);obtain D|D:=ubV hb0 (by decide) (2);obtain F|F:=ubS h.q.hp (by decide) (102);exact Zag 5 l Z3 D B F x o;obtain K|⟨K,YB⟩|⟨K,YB⟩|⟨K,YB⟩:=h.bucket o;exact ZsA 7 S J B F j V Z5 C m x A K E;exact Zab 0 hw B x D Z3 K;exact Zab 1 hw B x D Z3 K;exact Zab 2 hw B x D Z3 K;obtain F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩:=h.bucket o
  obtain K|K:=ubS h.q.hp (by decide) (85);exact Zch 10 l P f B x K o V;exact Zql 4 Z5 C m J D A B K j V x F E;exact ZoZ 24 B M S Z5 m j P W x g F E A;exact Zab 3 hw B x M Z3 F;exact Zab 4 hw B x M Z3 F;obtain D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩:=h.bucket o;exact ZsA 1 B M f Z5 m C j J E A x V D;exact ZoZ 21 B S f J m x Z5 n D j V E A;obtain F|F:=ubV hb0 (by decide) (7);exact ZoZ 26 B F S Z5 m j P W cm x D E A;exact ZsA 2 B F f Z5 m cm j J E A x D V;exact ZoZ 22 B S f J m x Z5 cm n j V E A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xQH (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):xMj z:=by
 have h:=pay ⟨91179914,74523483,-114344306,32576208,24596070,-57172138,-32771126,5000571,8370095,65834332,0,20063341,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qdo⟩⟩
 dsimp only [xMj,holds,coords,xxA,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zXb:Rules53 .p 512 ⟨31758742,25115104,-31204214,6376554,18879889,-25256303,-6073312,0,2169792,10,621835,3978689,-9069639,0,366086,733209,903666⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.pay.pos
  have E:=h.bi
  have F:=h.q.hL
  have G:=h.q.hv.1
  have I:=h.q.hX
  have J:=h.q.he.1
  have M:=h.pay.pole.1
  have N:=h.q.hi
  have P:=h.q.he.2
  have U:=h.q.hv.2
  have V:=h.q.hr
  have d:=h.limit
  have YE:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,s,S,kz,YF,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,C,K,f⟩|⟨B,C,K,f,l⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩:=cost
  obtain O|⟨O,o,YB,YD,YK,YJ⟩:=h.vCases;obtain ⟨R,j⟩|⟨R,j⟩|⟨R,j,YA,YC⟩|⟨R,j,YA,YC⟩|⟨R,j,YA,YC⟩|⟨R,j,YA,YC⟩|⟨R,j,YA,YC⟩:=h.ucJ;obtain Q|Q:=ubS h.modT (by decide) (0);exact Znk 23 C D K f A E B s O P uk N Q R;exact Znk 18 V re B S ue E C D K f A Q un O;obtain Q|Q:=step53 i (0);exact Znk 24 h.q.hK B S re C D K f A g R O E h.b0;obtain m|m:=step53 k (-1);exact Znk 20 C D YE B K f A M uk ez G V Q m;exact Znk 22 C D K f A g R ez U E B V m Q;exact Zeo 21 YA j B S C D K f A g R E O P N
  exact Zeo 21 YA j B S C D K f A g R E O P N;exact Zeo 21 YA j B S C D K f A g R E O P N;exact Zeo 23 YA YC j B S ez E D C K f A g R G;exact Zeo 17 YE YA YC j B S E ez C K f A g R G;exact Znk 21 C D K f A M E B s un ez kz N O;obtain ⟨O,o⟩|⟨O,o⟩|⟨O,o,YB,YD⟩|⟨O,o,YB,YD⟩|⟨O,o,YB,YD⟩|⟨O,o,YB,YD⟩|⟨O,o,YB,YD⟩:=h.ucJ;exact Znk 19 J B S s ue C D K l A E N un O;obtain R|R:=step53 i (0);exact Znk 14 YE B S s C D K l A g E h.b0 G un;exact Znk 13 B YE D C K l A E g O ez G V R;exact Zeo 22 YB o B S C D K l A g O ez P E N
  exact Zeo 22 YB o B S C D K l A g O ez P E N;exact Zeo 22 YB o B S C D K l A g O ez P E N;exact Zeo 24 YB YD o B S ez E D C K l A g O G;exact Zeo 18 YE YB YD o B S E ez C K l A g O G;obtain O|⟨O,o⟩|O:=h.noGPay;exact Zae 10 J B O az YE hz.hw h.b0 U G;exact Zeo 20 o F h.pay.floor I C av A s B S V E J U G;obtain R|⟨R,j,YA,YC,YH,YI⟩:=h.vCases;obtain ⟨Q,n⟩|⟨Q,n⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩:=h.ucJ;exact Zgp 9 az n O av s B S F I C A E J U G;exact Zeo 15 B O n F I C A E d re ez P g Q R
  exact Zgp 4 F W d B S V I C A g Q J E U G;exact Zgp 6 F W I C E B S d ez re P A g Q R;exact Zgp 1 F W I C B x S V ez A g Q E U G;obtain m|m|m|⟨m,YG⟩|m|m|m:=h.zero67;exact yk 8 Q m;exact gk 0 n m;exact Zgp 0 F m d B S V I C A g Q E U J G;exact Zeo 16 ez YG m E d S B F I C A g Q R V;exact Zeo 27 S W m B E ez hz.hw F I C A g Q V R;exact Zeo 25 S m d B E ez hz.hw F I C A g Q V R;exact Zeo 26 S m d B E ez hz.hw F I C A g Q V R;exact Zgp 12 W B S F I E d ue ez P C g un A R
  obtain ⟨Q,n⟩|⟨Q,n⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩|⟨Q,n,x,W⟩:=h.ucJ;exact yk 8 YH Q;exact Zeo 14 B O n F I C A M E N j s J un R;exact Zgp 3 F W I C A M E B x s J N j un R;exact Zgp 5 F W I C A M B x E N j s J R un;exact Zgp 2 F W I C A M E B x s J N j un R;exact Zgp 8 O W B F I C A E M N s J j un R;exact Zgp 11 W B x F I C A M E N s J j un R;exact Zgp 10 rb h.pay.floor az F I B S s J K A E um U G;obtain O|⟨O,o⟩|O:=h.noGPay;exact Zaq 11 J B O az YE hz.hw h.b0 U G
  exact Zeo 19 o F h.pay.floor I C av A s B S V E J U G;exact Zgp 7 O F B S J V I C A av g M E U G;exact Znk 16 YE g uk B YF F D C K A ez P E N;exact Znk 17 YE g uk B YF F D I K A ez P E N;exact Znk 15 YE C g uk B YF F D I A ez P E N
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 O ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,m,s,U,R,S,x,o,d,f,j,ay,N,l⟩:=h.basics
  have A:=h.q.he.2
  have C:=h.pay.pos
  have F:=h.q.hX
  have J:=h.q.hi
  have K:=h.q.hL
  have M:=h.pay.pole.1
  have Q:=h.so
  have W:=h.bi
  have n:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨E,B⟩|⟨E,B,I⟩|⟨E,B,I⟩|⟨E,B⟩:=ucN cost hp
  obtain D|D:=hf;exact Zrr 22 K F C B Q W M N h.q.hK R n D J A O;exact Ziw 20 E B Q D K F U S h.q.hv.1 h.b0 C N f j J O A;obtain D|⟨D,V⟩:=h.cash67;exact Zrr 25 B Q K C F I W N U R m gr her A J;obtain P|P:=hf;exact Zlp 12 B V Q S R W P J K F C I N D A O;exact Ziw 21 B Q P K F C h.b0 I S h.q.hv.1 N f j D J A O;obtain D|D:=hf;exact Zrr 19 E Q C B F I R n W D J N M A O;exact Zlq 22 E Q S D W B F C I N M m O her A J;exact Zlp 9 K F h.pay.floor S B U R N E gr hw her A n W h.b0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,g,um,d,W,f,uk,ur,o,m,n,ay,x,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hc
  have O:=h.so
  have P:=h.bi
  have R:=h.q.hv.2
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,K⟩|⟨E,K,N,Q⟩|⟨E,K,N,Q⟩|⟨E,K,N⟩:=eqn;obtain I|I:=nu;exact Zkt 16 I O hs hL B hX K F f S E P D A m n U C;exact Zlp 3 O hs W R P I D B hL hX K F A E C U;obtain I|I:=nu;exact Zkt 17 I O hs K B N Q F f S E P D A m n U C;exact Zlp 4 O hs W R P I D B K N Q F A E C U;obtain I|I:=nu;exact Zkt 18 I O hs K B N Q F f S E P D A m n U C;exact Zlp 5 O hs W R P I D B K N Q F A E C U;obtain I|I:=nu
  exact Ziw 24 lmu xmu I J B N F O P hs f rv o D A g C;obtain j|⟨j,YE⟩:=uca nuq;exact Zlp 6 O hs W R P I D B E K N F A j J C;obtain V|⟨V,YD,YC,YB,YA,s⟩:=h.vCases;exact Zrr 23 B E O hs K N F P o D A l C J V;exact Zrr 24 B E O hs K N F P A J D rv V s C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact Zkt 19 E O hs lmu y xmu hX B f S x P D A m n C J;exact Zlp 7 W lmu O hs xmu y d o E rv B x P J D C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have C:=h.q.hv.1
  have D:=h.q.hc
  have E:=h.q.hv.2
  have J:=h.q.hX
  have M:=h.q.hL
  have N:=h.pay.pos
  have O:=h.pay.pole.1
  have P:=high.w2
  have R:=h.bi
  have f:=h.q.hi
  have l:=h.b0
  have YI:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,YA⟩|⟨K,YA⟩|⟨K,YA⟩:=h.bucket hg
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨I,F,Q,YE⟩|⟨I,F,Q⟩|⟨I,F,Q⟩|⟨I,F⟩|⟨I,F,Q,YE⟩|⟨I,F,Q⟩|⟨I,F,Q,_⟩|⟨I,F⟩:=one;exact Zaa 10 C h.q.ha I B YI E hw l hg;exact Zaa 17 C h.q.ha I B YI E hw l hg;exact Zlp 8 hw la I B F J N Q av n O D C l hg A;exact Zlq 23 I B la M J N f av C n O F D l hg A;obtain U|U:=ubS h.q.hp (by decide) (204);exact Zlp 11 F N Q YE la I B av n U D C O l hg A;exact Zlp 2 YI av la I B F N Q YE D l O U f hg A;obtain U|U:=ubS h.q.hp (by decide) (178)
  exact Zah 25 A I YI l B U E h.q.ha C hg;obtain S|S:=ubS h.q.hp (by decide) (179);obtain W|⟨W,V,o,j,YG,YP⟩:=h.vCases;obtain YF|⟨YF,YO⟩:=h.cash67;obtain YJ|YJ:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zrr 21 I YI M N F Q D R n YF U A K f W;exact Ziw 19 M N F Q D n YF YI l I C B YJ ya S A hg;exact Zlq 24 I YI av B M N K R F Q D W YF U A f;exact Zal 3 A I j B S V hg;exact Zrr 20 I YI M N F Q D uv E R O S A K f;obtain ⟨U,s⟩|⟨U,s,YC,d⟩|⟨U,s,YC,d⟩|⟨U,s,YC,d,YL⟩|⟨U,s,YC,d,YL⟩:=h.ubv high
  exact Zlp 20 P s h.pay.floor av I B g F J Q D R E C A K;exact Zlp 18 YC d I B P F J Q D n U R E A C K;obtain S|⟨S,m,YB,x,YH,YK⟩:=h.vCases;exact Ziw 22 d I B g yn ya F J Q D n U R s A K S;exact Zag 9 A YC P f m S;exact Zlp 14 s d I B g F J Q D n U R ie E C K;exact Zlp 15 s d I B g F J Q D n U R ie C A K;obtain ⟨U,s⟩|U:=se K I;simp only at s;obtain S|⟨S,m,YB,x,YH,YK⟩:=h.vCases;obtain ⟨W,V⟩|⟨W,V,o,j⟩|⟨W,V,o,j⟩|⟨W,V,o,j,YG⟩|⟨W,V,o,j,YG⟩:=h.ubv high;exact Zlp 21 P V h.pay.floor av I B g M J F D R E C A K
  exact Zlp 10 V o j I B P R M J F D n W C A K;exact Ziw 23 j I B g yn ya M J F D n W R V A K S;exact Zlp 16 V j I B g M J F D n W R ie E C K;exact Zlp 16 V j I B g M J F D n W R ie E C K;obtain ⟨W,V⟩|⟨W,V,o,j⟩|⟨W,V,o,j⟩|⟨W,V,o,j,YG⟩|⟨W,V,o,j,YG⟩:=h.ubv high;exact yk 8 YH W;exact Zlp 0 B j I P M J F D R E O m YK A K S;exact Zag 9 A o P f m S;exact Zad 0 ie P V m S;exact Zad 0 ie P V m S;obtain ⟨S,m⟩|⟨S,m,YB,x⟩|⟨S,m,YB,x⟩|⟨S,m,YB,x,YH⟩|⟨S,m,YB,x,YH⟩:=h.ubv high
  exact Zlp 22 P m h.pay.floor av U B g M J F D R E C A K;exact Zlp 19 YB x U B P M J F D n S R E A C K;exact Zlp 23 P x B U high.w5 M R E uv n S J F D A K;exact Zlp 17 m x U B g M J F D n S R ie E C K;exact Zlp 17 m x U B g M J F D n S R ie E C K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zlq 26 B la P av g M R J N y n O YA K f A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YD|⟨YD,YN,YM⟩|YD:=hb3 K;exact Zlp 13 YD B la M J N f av C n O y cm l A K;exact Zlq 25 YD B la YN N YM f av C n O y cm l A K;exact Zlp 1 g h.pay.floor n av YD B P M J y cm R A E C K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zlq 27 B la P av g M R cm J N y YA n un f A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xM1 (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):xzZ z:=by
 have h:=pay ⟨31758742,25115104,-31204214,6376554,18879889,-25256303,-6073312,0,2169792,10,621835,3978689,-9069639,0,366086,733209,903666⟩ ⟨by decide,by decide,by decide,zXb⟩
 dsimp only [xzZ,holds,coords,xHf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zW1:Rules53 .f 64 ⟨30941550,23941187,-28879511,5220770,18197343,-23417973,-1292982,0,8334011,40322300,562162,1986871,-13000502,0,846118,0,320538⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hL
  have C:=h.q.hv.1
  have E:=h.bi
  have G:=h.limit
  have J:=h.q.hr
  have K:=h.q.hv.2
  have M:=h.q.he.1
  have Q:=h.pay.pos
  have S:=h.q.hi
  have f:=h.q.he.2
  have l:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,V,O,kz,YD,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨F,D,YI,o⟩|⟨F,D⟩|⟨tn71,D⟩:=cost
  obtain ⟨W,x⟩|⟨W,x⟩|⟨W,x,YB,YC⟩|⟨W,x,YB,YC⟩|⟨W,x,YB,YC⟩|⟨W,x,YB,YC⟩|⟨W,x,YB,YC⟩:=h.ucJ;exact ZnU 3 h.so F O V ue o Q D W A E un S;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain P|P:=step53 i (0);exact ZnU 13 h.q.hK F O V o Q D U A C E h.b0 un;obtain I|I:=step53 k (-1);exact ZnU 9 o Q D l A h.so F uk n P C J I;exact ZnU 7 o Q D F A n K E U W I J P;obtain P|P:=step53 e (0);exact ZeT 12 o Q D U O kz V un A E G N ya S P;exact ZnU 8 o Q D A E F O U W n re P S
  exact ZbW 13 F x YB O o Q D n f A E U W S;exact ZbW 13 F x YB O o Q D n f A E U W S;exact ZbW 13 F x YB O o Q D n f A E U W S;exact ZbW 16 YB YC x F O o D A n f E S U W;exact ZbW 17 YB YC x F O o D E n C A f U W;obtain W|⟨W,x⟩|W:=h.noGPay;exact ZcM 0 az D W F O B Q U A E um M K C;obtain N|⟨N,j⟩:=h.cash67;exact yk 6 W N;exact Zbc 25 j h.pay.floor D B az F E ur O S A J M C;obtain ⟨N,j⟩|⟨N,j⟩|⟨N,j,g,m⟩|⟨N,j,g,m⟩|⟨N,j,g,m⟩|⟨N,j,g,m⟩|⟨N,j,g,m⟩:=h.ucJ;obtain P|⟨P,d⟩:=h.cash67;exact yk 6 N P
  exact Zbc 24 ur d W D az F E ue O hz.hw B C J A;exact Zbc 14 F D W j B E G n V f C U A un;obtain P|P|P|P|⟨P,d⟩|P|P|P:=h.ucM;exact yk 8 N P;exact gk 0 j P;exact Zbc 9 S O D m F E hz.hw V B U P A C un;exact ZbW 23 O D P F G E hz.hw n V B U N A M;exact ZbW 21 O D d F G V hz.hw B U E K C A un;exact ZbW 20 O D P F E g hz.hw K V B U un M A;exact ZbW 18 O P D F G hz.hw V B E K C U A un;exact ZbW 19 O P D G F V hz.hw B E K C U A un;obtain P|⟨P,d,YM,YL,YK,YJ⟩:=h.vCases;obtain I|I|I|⟨I,s⟩|I|I|I:=h.zero67
  exact yk 8 N I;exact gk 0 j I;obtain R|R|R|R|⟨R,YA⟩|R|R|R:=h.ucM;exact yk 8 N R;exact gk 0 j R;exact Zbc 13 S D I F E O B R A U N M C J;exact Zbc 21 D R B F G E O K A J U N M C;exact Zbc 18 D YA B F G E O K P re A U N J;exact ZbW 25 O m R g D F E hz.hw re B U N A P;exact Zbc 1 R D B F G O re E K P A J U N;exact Zbc 7 R D F O re B G E K C A U N J;obtain R|R|R|R|⟨R,YA⟩|R|R|R:=h.ucM;exact yk 8 N R;exact gk 0 j R;exact Zbc 12 S D s F E O B re R A U N P J;exact Zbc 21 D R B F G E O K A J U N M C
  exact Zbc 17 D YA B F G E O K P A U N re M;exact ZbW 27 I R g D F E hz.hw B re M U N A P;exact Zbc 4 R D F G hz.hw re n E K B A U N P;exact Zbc 6 R D F O n B G E K C A U N J;exact Zbc 10 S O m I D F E hz.hw re B A U N P;obtain R|R|R|R|⟨R,YA⟩|R|R|R:=h.ucM;exact yk 8 N R;exact gk 0 j R;exact ZcM 7 m I D F E O B re R U N P A J;exact Zbc 21 D R B F G E O K A J U N M C;exact ZbW 22 O D YA F G E hz.hw n re B A U N P;exact ZbW 25 O m R g D F E hz.hw re B U N A P;exact Zbc 4 R D F G hz.hw re n E K B A U N P
  exact Zbc 6 R D F O n B G E K C A U N J;exact Zbc 8 I D F O n B G E K C A U N J;exact Zbc 23 D m F g B l A E V M S d un P;exact Zbc 22 D m B F E g O n C re J A U N;obtain P|P|P|⟨P,d⟩|P|P|P:=h.zero67;exact yk 8 N P;exact gk 0 j P;obtain I|I|I|I|⟨I,s⟩|I|I|I:=h.ucM;exact yk 8 N I;exact gk 0 j I;exact Zbc 13 S D P F E O B I A U N M C J;exact ZbW 23 O D I F G E hz.hw n V B U N A M;exact Zbc 19 D s B U F G E O n A V M un C;exact ZcM 2 m I D B F E O n C M A J U N;exact Zbc 2 I D B F G U E O n A V un M C
  exact Zbc 5 I D B G F E O n M C A U N J;obtain I|I|I|I|⟨I,s⟩|I|I|I:=h.ucM;exact yk 8 N I;exact gk 0 j I;exact Zbc 11 S D d F E O B V C U N I A J;exact Zbc 20 D I B F G O V U N E n A M C;exact Zbc 15 D s B F G E O n V M A U N J;exact ZcM 8 hz.hw m I D F O n E B M A J U N;exact Zbc 0 I D B F G O V E K C U N A J;exact Zbc 5 I D B G F E O n M C A U N J;exact ZcM 9 hz.hw m P D F O K E M B A J U N;obtain I|I|I|I|⟨I,s⟩|I|I|I:=h.ucM;exact yk 8 N I;exact gk 0 j I;exact ZcM 3 m P D F E O V M B U N I A J
  exact Zbc 20 D I B F G O V U N E n A M C;exact Zbc 16 D s B F G E O K V C U N A J;exact ZcM 1 m I D B F O M E K C A J U N;exact Zbc 0 I D B F G O V E K C U N A J;exact Zbc 6 I D F O n B G E K C A U N J;exact Zbc 8 P D F O n B G E K C A U N J;obtain P|P|P|⟨P,d⟩|P|P|P:=h.zero67;exact yk 8 N P;exact gk 0 j P;obtain I|I|I|I|⟨I,s⟩|I|I|I:=h.ucM;exact yk 8 N I;exact gk 0 j I;exact Zbc 13 S D P F E O B I A U N M C J;exact ZbW 23 O D I F G E hz.hw n V B U N A M;exact ZbW 26 I s D F G O E B V C U J un A
  exact ZbW 24 O m I D F E hz.hw n V B M U A un;exact Zbc 3 I D B F G E O K V re U N A J;exact Zbc 5 I D B G F E O n M C A U N J;obtain I|I|I|I|⟨I,s⟩|I|I|I:=h.ucM;exact yk 8 N I;exact gk 0 j I;exact Zbc 11 S D d F E O B V C U N I A J;exact ZbW 15 K D I F G E O hz.hw B A M J U N;exact Zbc 16 D s B F G E O K V C U N A J;exact ZbW 14 n m I D F O hz.hw E B M U N A J;exact Zbc 0 I D B F G O V E K C U N A J;exact Zbc 5 I D B G F E O n M C A U N J;exact ZcM 5 m P D F O hz.hw E K C B U N A J
  obtain I|I|I|I|⟨I,s⟩|I|I|I:=h.ucM;exact yk 8 N I;exact gk 0 j I;exact ZcM 6 m P D F E O V C B I U N A J;exact Zbc 21 D I B F G E O K A J U N M C;exact Zbc 16 D s B F G E O K V C U N A J;exact ZcM 4 m I D F O hz.hw E K C B U N A J;exact Zbc 0 I D B F G O V E K C U N A J;exact Zbc 6 I D F O n B G E K C A U N J;exact Zbc 8 P D F O n B G E K C A U N J
  have tf:4*(k-r+w)<= -64:=(by omega);obtain W|W:=ubS h.q.hp (by decide) (7);exact Zai 2 C tf YD n W;obtain N|⟨N,j⟩:=h.cash67;obtain P|P:=ubV hb0 (by decide) (-2);exact ZnU 4 h.so D P YD Q B n f A U N E h.b0;obtain I|⟨I,s⟩:=h.neg hz;obtain R|⟨R,YA,YF,YH,YG,YE⟩:=h.vCases;exact ZnU 5 h.so D P Q B W f E A U N S R;exact ZnU 10 D B Q tf l A E n kz S I YE R;obtain R|⟨R,YA,YF,YH,YG,YE⟩:=h.vCases;exact ZnU 6 YD D P W B Q A E U N I S R;exact ZnU 11 D B Q tf l A E s I n R YE S;obtain P|⟨P,d⟩:=h.neg hz
  obtain I|I:=ubV hb0 (by decide) (-2);exact ZnU 12 D B Q I N uk h.so E A n f S P;obtain R|⟨R,YA,YF⟩:=h.fix;exact yk 6 N R;exact Zbc 27 j D av I uk Q B N A W f E S YA;exact Zbc 26 j Q D B av W A E um d C f S P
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
  obtain K|K:=hf;obtain D|D:=more (by omega);exact ZsB 9 h.so A D B F h.bi h.pay.pole.1 S P Q M K E J U I;exact Zja 14 C A D h.so B F O h.bi M N R J E I;obtain D|D:=more (by omega);exact ZsB 10 h.so A C D F S h.q.hv.1 h.bi B h.pay.pole.1 P Q J E U I;exact Zja 14 C A D h.so B F O h.bi M N R J E I;exact Zja 13 C h.so A B F O h.bi N M U J gr I E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev V S hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,m,x,s,uk,n,l,o,f,ay,d,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.hc
  have I:=h.q.he.1
  have J:=h.so
  have N:=h.bi
  have W:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step V
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,O⟩|⟨F,O,U,R⟩|⟨F,O,U,R⟩|⟨F,O,U⟩:=eqn;obtain D|D:=nu;exact Zrw 10 D hk J O s W N A hL B F E o f C V I;exact ZnV 25 hk J O A hL m N E x S I D C F V;obtain D|D:=nu;exact Zrw 11 D hk J R s W N A O B F E o f C V I;exact ZnV 26 hk J R A O m N E x S I D C F V;obtain D|D:=nu;exact Zrw 12 D hk J R s W N A O B F E o f C V I;obtain P|⟨P,YB⟩:=h.cash67;obtain Q|⟨Q,YG,YF,YE,YD,YA⟩:=h.vCases;exact ZnV 27 hk J R N D C A O E m F P I Q V
  obtain j|j:=ubS h.q.hp (by decide) (15);exact Zag 13 h.q.he.2 F D j h.q.hv.2 Q V;exact Zja 11 hk J R A O B N E K j S Q YA C;obtain Q|Q:=step53 k (10);exact Zlr 6 J hk D S R h.b0 A O P E F Q W um V;exact ZsB 17 YB A R s x S J O hk D V F E N C Q;obtain D|D:=nu;exact Zrw 8 hk lmu D J U A S I B N o f E K n g C;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zja 12 hk J U A F B N S l E n h.q.hr K C;exact ZsB 3 hk J U A F m N S l n h.limit P f E K C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact Zrw 9 y A lmu B J F hs n s o f N C d g K I;obtain D|⟨D,YC⟩:=uca nuq;exact ZnV 24 hk J y A lmu m N S x d F D K um C;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZnV 23 hk J y A D B S rv F N d K n C g;exact Zrw 7 hk J y A D m YC N S l n h.limit P f d K C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.pay.pos
  have D:=h.q.he.1
  have E:=h.q.hc
  have J:=h.q.hi
  have K:=h.q.hL
  have N:=h.bi
  have U:=h.pay.pole.1
  have V:=h.so
  have f:=high.w2
  have m:=h.q.he.2
  have o:=h.q.hv.2
  have g:=h.b0
  have YO:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have x:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,O,R,YK⟩|⟨F,O,R⟩|⟨F,O,R⟩|⟨F,O⟩|⟨F,O,R,YK⟩|⟨F,O,R⟩|⟨F,O,R,_⟩|⟨F,O⟩:=one;exact Zaa 7 B YO F A V o hw g hg;exact Zaa 14 B YO F A V o hw g hg;exact ZsB 6 A x V F hw R C O U E g av yn ya hg B;obtain S|S:=ubS h.q.hp (by decide) (28);exact ZsB 13 O K C U V g F E A S m av B yn ya hg;obtain Q|⟨Q,d⟩:=h.cash67;obtain P|⟨P,l,YI,YS,YR,YV⟩:=h.vCases;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain j|j:=step53 k (35)
  exact ZaH 1 B V F x A S g M ay I j;exact Zja 8 F O K C E N s Q j I J S P D;exact ZsB 0 F V A O K N C E s Q P J M ya hg D;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zlr 10 O K C U F E N A l I S x P YV J;exact Zac 3 ya M l;obtain P|⟨P,l,YI,YS,YR⟩:=h.uCases;obtain M|M:=ubS h.modT (by decide) (0);exact Zac 2 Q M P;exact Zja 7 F V O C K M N E x S D I P J;exact ZnV 18 F V A O K N C Q E J uv B hg YI D;obtain S|S:=ubS h.q.hp (by decide) (25)
  exact ZsB 11 la V F A S YK C O U E g av B yn ya hg;exact ZnV 19 F V s av A YK C O N I E x S D J;obtain S|⟨S,W⟩:=h.cash67;obtain Q|Q:=ubS h.q.hp (by decide) (21);exact Zah 23 m F V g A Q o YO B hg;obtain P|P:=ubS h.q.hp (by decide) (22);obtain M|M:=step53 i (0);exact ZnV 21 F la A P R K C s E g M av B un hg;exact Zja 10 F V R C K N E s S Q x B I M;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsB 15 R K C F E N A M ay s S x P D I J;obtain j|⟨j,YJ,YP,YL,Yo,Yn⟩:=h.vCases
  exact ZsB 1 F V A R K N C E s S j J M ya hg D;exact Zac 3 ya M YJ;obtain Q|Q:=ubS h.q.hp (by decide) (22);obtain P|P:=ubS h.modT (by decide) (0);exact Zue 1 m F V g A Q o av hg P S B;exact ZsB 12 la V F Q A R C K P g av E B yn ya hg;obtain P|⟨P,l,YI,YS,YR⟩:=h.uCases;obtain M|M:=ubS h.modT (by decide) (0);exact Zac 2 S M P;exact Zja 9 F V R C K M N E x Q D I P J;obtain M|M:=ubS h.q.hp (by decide) (23);exact ZnV 20 F V A M R C K J g S E uv B YI hg;exact ZnV 22 F W A V C R K E g uv J B I M D
  obtain ⟨S,W⟩|⟨S,W,YG,YA⟩|⟨S,W,YG,YA⟩|⟨S,W,YG,YA,Yj⟩|⟨S,W,YG,YA,Yj⟩:=h.ubv high;obtain Q|Q:=ubS h.q.hp (by decide) (21);obtain P|⟨P,l⟩:=h.cash67;exact yk 6 S P;exact ZsB 8 lm l h.pay.floor N F f A Q R O av E yn ya I B;obtain P|⟨P,l,YI⟩:=h.fix;exact yk 6 S P;obtain M|⟨M,YH⟩:=h.cash67;exact yk 6 P M;exact Zlr 19 YH h.pay.floor R O N av F A lm J Q E l D I;obtain Q|Q:=ubS h.q.hp (by decide) (20);exact Zaj 6 m lm Q o B YO hg;obtain P|P:=ubS h.q.hp (by decide) (21);obtain M|M:=step53 i (0)
  exact ZsB 7 A YA F YG P R O E N s S B yn ya hg M;obtain j|j:=step53 p (158);exact ZbP 7 m YA P F W A j o B I;exact Zlr 0 A F W R O j E Q x B N s S I M;obtain M|⟨M,YH,YQ,YM,Ys,Yf⟩:=h.vCases;obtain ⟨j,YJ⟩|j|⟨j,YJ,YP,YL⟩|⟨j,YJ,YP,YL⟩:=h.ueM high;exact yk 8 S j;exact Zlr 13 R YA O F E N s S J A j M P D I;obtain YF|YF:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay YF YJ;obtain YE|YE:=step53 p (189);exact Zlr 8 W YL F A N x P R O YE E s S M I
  exact ZsB 4 A F W R YE O E D N s I S YF ya J M;exact Zlr 3 A YP YL F W P R O E N s S J I M;exact Zlr 14 R YA O U F E N A YH P x M Yf I J;obtain Q|⟨Q,d,YN,YD,YW,Yx⟩:=h.vCases;obtain P|P:=ubS h.q.hp (by decide) (21);obtain M|M:=step53 i (0);obtain j|j:=step53 e (0);exact Zap 0 J lm YG f W hg P j;obtain YF|YF:=ubS h.q.hp (by decide) (20);exact Zab 19 m lm YF YO M hg;obtain YE|YE:=step53 k (53);exact Zak 1 A F lm j I M YE;exact Zlr 15 R YA O A F E I s S YF j N g YE Q;exact gk 8 m W Q M
  obtain ⟨M,YH⟩|M|⟨M,YH,YQ,YM⟩|⟨M,YH,YQ,YM⟩:=h.ueM high;exact yk 8 S M;exact ZaC 8 J W YG A P I Q M;exact Zlr 4 A YM F YQ R O E N s S P W J I Q;exact Zlr 12 R YM O A F E N s high.w5 S P W J I Q;exact Zag 9 m YG f J d Q;obtain Q|Q:=ubS h.q.hp (by decide) (21);exact Zak 22 B A W lm Q x o hg;obtain P|⟨P,l,YI,YS,YR,YV⟩:=h.vCases;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zad 13 D A W Q M ay I;exact Zlr 11 R O YA N F A lm x P E s S Q D I;exact Zad 0 x f W l P
  exact Zlr 17 W YA F A lm R O E N s S x B D I;obtain ⟨S,W⟩|S:=se I F;simp only at W;obtain ⟨Q,d⟩|⟨Q,d,YN,YD⟩|⟨Q,d,YN,YD⟩|⟨Q,d,YN,YD,YW⟩|⟨Q,d,YN,YD,YW⟩:=h.ubv high;exact Zlr 21 f d h.pay.floor F av A lm W K E N x B D I;exact Zlr 9 d YD A F f N x W K E s Q D B I;exact Zlr 7 x high.w5 YD lm F f d W K E N J s Q I;exact Zlr 18 d YD F A lm W K E N s Q x B D I;exact Zlr 18 d YD F A lm W K E N s Q x B D I;exact Zlr 20 f h.pay.floor S av A lm O K U E N x B D I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain n|⟨n,YC⟩|n:=hb2 I;exact ZsB 16 n V A y K av B N C U yn ya YB J D I;exact ZsB 2 n V A y av B N C YC U yn ya YB J D I;exact Zlr 5 lm h.pay.floor s n av A f y K YB I N x D B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨n,YC⟩|⟨n,YC,YU,YT⟩|⟨n,YC,YU,YT⟩|⟨n,YC,YU,YT,Ym⟩|⟨n,YC,YU,YT,Ym⟩:=h.ubv high;exact Zlr 16 y C K V A n N lm av x D cm I J un;exact ZsB 14 y C K V A lm x D N s yn ya cm I n J;exact Zlr 2 A la f lm av YC y K C s un N cm I J;exact Zlr 1 A V YC lm y N x B C K s cm I n D;exact Zlr 1 A V YC lm y N x B C K s cm I n D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsB 5 A V f y C K av yn ya I U N B YB D J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FtF (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):jfa z:=by
 have h:=pay ⟨30941550,23941187,-28879511,5220770,18197343,-23417973,-1292982,0,8334011,40322300,562162,1986871,-13000502,0,846118,0,320538⟩ ⟨by decide,by decide,by decide,zW1⟩
 dsimp only [jfa,holds,coords,ja8,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
